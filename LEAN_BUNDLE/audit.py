"""Verify declaration coverage against the actual export and the replay logs."""
import hashlib, json, lzma, re
from pathlib import Path
sources = sorted(Path("Gap").glob("*.lean"))
logs = Path('logs')
meta = json.loads((logs/'header.json').read_text())['meta']
assert meta['exporter'] == {'name':'lean4export', 'version':'3.1.0'}
assert meta['lean']['version'] == '4.35.0'
expected = {}
for p in sources:
    for k, r in re.findall(r'^(?:noncomputable )?(theorem|lemma|def|abbrev)\s+(\S+)',p.read_text(),re.M):
        expected["Gap."+r] = "thm" if k in {"theorem","lemma"} else "def"
assert set(expected) == set(Path("roots.txt").read_text().splitlines())
names = {0:""}
actual, axioms, sha = {}, set(), hashlib.sha256()
with lzma.open("Gap.ndjson.xz","rb") as fp:
    for line in fp:
        sha.update(line)
        if line.startswith(b'{"in":'):
            if b'"str":' not in line: continue
            obj = json.loads(line)
            if 'str' in obj:
                v = obj['str']
                names[obj['in']] = (names.get(v['pre'],"?")+"."+v['str']).lstrip(".")
        elif line.startswith((b'{"thm":',b'{"def":',b'{"axiom":')):
            k, d = next(iter(json.loads(line).items()))
            name = names.get(d["name"])
            if k=="axiom": axioms.add(name)
            elif name in expected: actual[name] = k
assert sha.hexdigest() == (logs/"export.sha256").read_text().split()[0]
assert expected == actual, set(expected.items())-set(actual.items())
assert axioms == {"propext","Classical.choice","Quot.sound"}, axioms
sig = (logs/"signatures.log").read_text()
assert all("'"+r+"'" in sig for r in expected)
for group in re.findall(r'axioms: \[([^\]]*)\]',sig):
    assert set(group.split(", ")) <= axioms
checker = set((logs/"check.log").read_text().splitlines())
assert checker == {"replaying Gap."+s.stem for s in sources} | {"replaying Gap"}
print(sha.hexdigest(),"export SHA256")
print(len(sources),"source modules plus root,",len(actual),"named roots,",list(actual.values()).count('thm'),"theorems")
print("Axioms",sorted(axioms))
