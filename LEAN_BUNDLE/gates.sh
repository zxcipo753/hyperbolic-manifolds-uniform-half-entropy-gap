#!/usr/bin/env bash
set -euo pipefail
export PATH="$HOME/.elan/bin:$PATH"
export OMP_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 MKL_NUM_THREADS=1 LEAN_NUM_THREADS=6 LAKE_JOBS=6 RAYON_NUM_THREADS=6
mkdir -p logs
exec > >(tee logs/stages.log) 2>&1
run() {
  local name="$1"
  shift
  echo "$(date -u +%FT%TZ) $*"
  nice -n 15 "$@" >"logs/$name.log" 2>&1 || { tail -40 "logs/$name.log"; exit 1; }
  tail -2 "logs/$name.log"
}
if grep -Enw 'sorry|admit|axiom|opaque|native_decide|sorryAx|unsafe' Gap.lean Gap/*.lean; then exit 1; fi
python3 - <<'PY'
from pathlib import Path
import re
roots=[]
for p in sorted(Path("Gap").glob("*.lean")):
    roots.extend('Gap.'+r for r in re.findall(r'^(?:noncomputable )?(?:theorem|def|lemma|abbrev)\s+(\S+)', p.read_text(),re.M))
assert len(roots)==len(set(roots))>0
Path('roots.txt').write_text(''.join(r+'\n' for r in roots))
Path('Inspect.lean').write_text('module\nimport Gap\n'+''.join('#print axioms '+r+'\n#check '+r+'\n' for r in roots))
print(len(roots),'roots')
PY
run version lake env lean --version
rm -rf .lake/build
run build lake --wfail build
run check lake env leanchecker --verbose
for p in Gap/*.lean; do grep -Fxq "replaying Gap.$(basename "$p" .lean)" logs/check.log; done
run signatures lake env lean -j 6 Inspect.lean
echo "$(date -u +%FT%TZ) Export"
nice -n 15 lake env leanexport Gap -- $(cat roots.txt) > Gap.ndjson 2>logs/export.log
head -1 Gap.ndjson | tee logs/header.json
sha256sum Gap.ndjson > logs/export.sha256
run paranoid lake env leanchecker-paranoid --from-export Gap.ndjson
run nanoda lake env nanoda_bin nanoda_config.json
grep -Eq 'Checked [1-9][0-9]* declarations with no errors' logs/nanoda.log
nice -n 15 xz -T6 -2 -kf Gap.ndjson
run audit python3 audit.py
echo "$(date -u +%FT%TZ) PASS"
