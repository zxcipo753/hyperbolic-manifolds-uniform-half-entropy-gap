#!/usr/bin/env python3
"""Exact finite checks for the uniform half-entropy gap manuscript. Standard library only.

This script tests identities, finite models, and exponent arithmetic. It does
not verify the analytic theorem, the limiting arguments, or He's theorem.
"""
from fractions import Fraction as F
from itertools import product, combinations
from collections import Counter
from random import Random

checks = Counter()


def check(ok, group):
    if not ok:
        raise AssertionError(group)
    checks[group] += 1


def add(x, y):
    return tuple(a + b for a, b in zip(x, y))


def sub(x, y):
    return tuple(a - b for a, b in zip(x, y))


def scale(c, x):
    return tuple(c * a for a in x)


def dot(x, y):
    return sum(a * b for a, b in zip(x, y))


def unit(n, j):
    return tuple(F(i == j) for i in range(n))


def eye(n):
    return tuple(unit(n, j) for j in range(n))


def tr(A):
    return tuple(zip(*A))


def matvec(A, x):
    return tuple(dot(row, x) for row in A)


def mul(A, B):
    return tuple(tuple(dot(r, c) for c in tr(B)) for r in A)


def mscale(c, A):
    return tuple(scale(c, row) for row in A)


def msub(A, B):
    return tuple(sub(a, b) for a, b in zip(A, B))


def outer(x, y):
    return tuple(scale(a, y) for a in x)


def det(A):
    n = len(A)
    A = [list(map(F, row)) for row in A]
    d = F(1)
    for j in range(n):
        p = next((i for i in range(j, n) if A[i][j]), None)
        if p is None:
            return F(0)
        if j != p:
            A[j], A[p] = A[p], A[j]
            d *= -1
        d *= A[j][j]
        for i in range(j + 1, n):
            c = A[i][j] / A[j][j]
            if c:
                for a in range(j, n):
                    A[i][a] -= c * A[j][a]
    return d


def norm2(z):
    return dot(z, z)


def inv(z):
    return scale(F(1) / norm2(z), z)


def refl(z):
    return msub(eye(len(z)), mscale(F(2) / norm2(z), outer(z, z)))


def mixed(z):
    return mscale(-F(1) / norm2(z), refl(z))


def mobius(x, a, b):
    # t_x / |a-b|. Omitting the common length keeps all entries rational.
    v = sub(a, b)
    return matvec(refl(v), sub(inv(sub(x, b)), inv(v)))


def slope(x, a, b):
    u, z = sub(x, a), sub(x, b)
    return mscale(norm2(u) / norm2(z), mul(refl(u), refl(z)))


def sphere(x):
    r = norm2(x)
    return scale(F(1) / (1 + r), scale(2, x) + (r - 1,))


def check_geometry():
    rng = Random(1709)
    different_orders = 0
    for n in range(2, 10):
        for j in range(5):
            def vec():
                return tuple(F(rng.randint(-7, 7), 128) for _ in range(n))
            b = vec()
            a = add(b, scale(F(1, 2 ** (2 + 6*j)), unit(n, j % n)))
            x = add(unit(n, 0), vec())
            y = add(unit(n, 0), vec())
            v = sub(a, b)
            t, t0 = mobius(x, a, b), mobius(y, a, b)
            Lam, Lam0 = slope(x, a, b), slope(y, a, b)
            c = norm2(t) * norm2(v)
            c0 = norm2(t0) * norm2(v)
            check(c == norm2(sub(x, a)) / norm2(sub(x, b)), "inversion")
            check(norm2(sub(t, t0)) * norm2(sub(x, b)) * norm2(sub(y, b))
                  == norm2(sub(x, y)), "inversion")
            check(mul(mixed(sub(x, a)), Lam) == mixed(sub(x, b)), "mixed Hessian")
            check(Lam == mscale(c, mul(refl(t), refl(v))), "reflection order")
            inv0 = mscale(F(1) / (c0*c0), tr(Lam0))
            Z = mul(Lam, inv0)
            check(Z == mscale(c/c0, mul(refl(t), refl(t0))), "reflection order")
            check(mul(Z, Lam0) == Lam, "pivot order")
            if n >= 3 and mul(inv0, Lam) != Z:
                different_orders += 1
            u, w, A, B = vec(), vec(), vec(), vec()
            lhs = sub(u, matvec(Z, w))
            rhs = sub(sub(add(A, matvec(Lam, B)), sub(A, u)),
                      matvec(Z, add(matvec(Lam0, B), w)))
            check(lhs == rhs, "graph identity")
            check(norm2(sphere(x)) == 1, "stereographic")
            check(norm2(sub(sphere(x), sphere(y))) * (1+norm2(x)) * (1+norm2(y))
                  == 4*norm2(sub(x, y)), "stereographic")
            # The two one-variable factors drop out of the four-point ratio.
            def ratio(x1, x2, y1, y2):
                return (norm2(sub(x1, y1))*norm2(sub(x2, y2))
                        / (norm2(sub(x1, y2))*norm2(sub(x2, y1))))
            check(ratio(x, y, a, b) == ratio(*map(sphere, (x, y, a, b))),
                  "stereographic")
    check(different_orders >= 30, "noncommuting countertest")
    # An exact collinear case and a proper invariant normal space.
    for n in (3, 4, 7):
        e, f, g = unit(n, 0), unit(n, 1), unit(n, 2)
        zero = scale(0, e)
        check(slope(scale(3, e), e, zero) == mscale(F(4, 9), eye(n)), "collinear")
        O = mul(refl(add(e, f)), refl(e))
        check(matvec(O, g) == g and matvec(O, e) != e, "ambient reducibility")
        # Choosing unrelated tangents could make the compressed pairing vanish.
        check(dot(g, matvec(mixed(e), f)) == 0, "unrelated tangents")
        check(dot(f, matvec(mixed(e), f)) == -1, "common tangent")


def directions(k, t):
    e = unit(k, 0)
    return [e] + [add(scale((1-t*t)/(1+t*t), e),
                      scale(2*t/(1+t*t), unit(k, j))) for j in range(1, k)]


def check_actions():
    for k in range(2, 9):
        for t in [F(1, 7), F(1, 2**19)]:
            U = directions(k, t)
            e = U[0]
            sn = 2*t/(1+t*t)
            check(det(U) == sn**(k-1) != 0, "cap basis")
            columns = []
            for j, u in enumerate(U[1:], 1):
                check(norm2(u) == 1, "cap basis")
                O = mul(refl(u), refl(e))
                wedge = msub(outer(u, e), outer(e, u))
                check(msub(O, tr(O)) == mscale(4*dot(u, e), wedge), "skew identity")
                diff = msub(O, eye(k))
                target = tuple(scale(4*sn*sn if i in (0, j) else 0, unit(k, i))
                               for i in range(k))
                check(mul(diff, tr(diff)) == target, "two-plane singular values")
                columns.extend(tr(diff))
                emb = u + (F(0),)*k
                D = msub(mul(refl(emb), refl(unit(2*k, 0))), eye(2*k))
                check(all(not D[i][a] for i in range(2*k) for a in range(2*k)
                          if i >= k or a >= k), "normal annihilation")
                # Unequal dilation leaves a normal error equal to the mismatch.
                eps = F(1, 2**37)
                near = msub(mscale(1+eps, mul(refl(emb), refl(unit(2*k, 0)))),
                            eye(2*k))
                normal = unit(2*k, k)
                check(matvec(near, normal) == scale(eps, normal), "near dilation")
            gram = mul(tr(columns), tuple(columns))
            check(det(gram) == (k-1)*(4*sn*sn)**k > 0, "full tangent range")
            # A rational non-coordinate orthogonal projection.
            z = tuple(F(2*j+1) for j in range(k))
            D = mscale(F(1)/norm2(z), outer(z, z))
            for w in eye(k)[1:]:
                J = msub(outer(w, e), outer(e, w))
                lhs = matvec(msub(mul(D, J), mul(J, D)), e)
                rhs = add(sub(matvec(D, w), scale(dot(matvec(D, e), e), w)),
                          scale(dot(matvec(D, e), w), e))
                check(lhs == rhs, "commutator")
        check(det(directions(k, F(0))) == 0, "singular cap countertest")
        # Singular values of the compression can fail outside a common sheet.
        z = add(unit(2*k, 0), unit(2*k, k))
        check(det([r[:k] for r in mixed(z)[:k]]) == 0, "uncontrolled compression")
        for a in (F(0), F(1, 2**14)):
            z = add(unit(2*k, 0), scale(a, unit(2*k, k)))
            C = [r[:k] for r in mixed(z)[:k]]
            check(det(C) == (-1)**(k-1)*(1-a*a)/(1+a*a)**(k+1) != 0,
                  "tangential compression")
    # For k=1, all equal-radius reflection differences vanish.
    check(refl((F(1),)) == refl((F(-1),)), "one-dimensional exception")


def check_spheres():
    # Inversion about a point off a plane gives a round sphere. Recover a
    # (k+1)-dimensional affine span in S^n and the ideal points 0 and infinity.
    for k in range(1, 7):
        n = 2*k + 1
        b = scale(0, unit(n, 0))
        a = unit(n, k)
        pts = [b, a] + [inv(add(a, unit(n, j))) for j in range(k)]
        for x in pts:
            check(norm2(sub(x, scale(F(1, 2), a))) == F(1, 4), "round preimage")
            if x != b:
                check(all(t == 0 for t in mobius(x, a, b)[k:]), "linearized sphere")
        diffs = [sub(sphere(x), sphere(pts[0])) for x in pts[1:]]
        check(det(mul(diffs, tr(diffs))) > 0, "affine witnesses")
        extra = inv(add(a, scale(F(3, 11), unit(n, 0))))
        extended = diffs + [sub(sphere(extra), sphere(pts[0]))]
        check(det(mul(extended, tr(extended))) == 0, "affine witnesses")
        off = add(extra, scale(F(1, 10**8), unit(n, n-1)))
        moved = diffs + [sub(sphere(off), sphere(pts[0]))]
        check(det(mul(moved, tr(moved))) > 0, "transverse perturbation")


def check_paths():
    # Take the slopes of a periodic broken line, complementing after one
    # unit of time. Start inside each cell to test both endpoint derivatives.
    N = 16
    for n in (2, 3, 4, 5, 8):
        for base in ([F(n, 2)]*8,
                     [F(n)*F(j, 7) for j in (6, 1, 0, 4, 2, 5, 7, 2)]):
            values = base + [n-x for x in base]
            d = [v for v in values for _ in range(2)]
            starts = range(1, 2*N, 2)
            def path(i, sign):
                f = [F(0)]
                for j in range(N):
                    idx = i+j if sign == 1 else i-1-j
                    f.append(f[-1] + d[idx % (2*N)]/N)
                return tuple(f)
            paths = [path(i, 1) for i in starts]
            backs = [path(i, -1) for i in starts]
            check(Counter(backs) == Counter(tuple(v[-1]-t for t in v[::-1]) for v in paths),
                  "reversal")
            check(sum(f[-1] for f in paths)/len(paths) == F(n, 2), "mean")
            for f, g in zip(paths, backs):
                check(f[1] == g[1] and N*(f[1]+f[-1]-f[-2]) == n, "end derivatives")
                for j in range(N+1):
                    check(g[j] == F(n*j, N)-f[-1]+f[N-j], "coupled costs")
                # Integer logarithms of the dual branching counts in (12).
                for a, b in combinations(range(N+1), 2):
                    if b > 2*a or 2*b > N+a:
                        continue
                    check(f[b]-f[a]+g[N-a]-g[N-b] == F(n*(b-a), N),
                          "branching duality")
            for j in range(2, N//2, 2):
                check(Counter((f[j], g[j]) for f, g in zip(paths, backs))
                      == Counter((f[2*j]-f[j], f[j]) for f in paths),
                      "joint short law")
    # The asymmetric paths satisfy these identities despite differing
    # slopes. A rigidity input beyond the coupling is essential.
    check(len(set(d)) > 2, "variable-density countertest")


def check_sumsets():
    # Exact coarse fiber packing in an integer grid. No probabilistic rounding.
    for period in (1, 2, 4):
        for offset in (-1, 0, 1):
            U = [(x, y) for x in range(13) for y in range((2*x+offset)%5+1)]
            fibers = Counter(x//period for x, y in U)
            fiber = [v for v in U if v[0]//period == max(fibers, key=fibers.get)]
            check(len(fiber)*len(fibers) >= len(U), "heavy fiber")
            for c in (-2, 1, 3):
                pairs = {(x+c*z, y+v) for (x, y), (z, v) in product(U, U)}
                sums = {add(p, f) for p, f in product(pairs, U)}
                bycell = {(x//period): (x, y) for x, y in pairs}
                for color in range(5):
                    centers = [v for cell, v in bycell.items() if cell % 5 == color]
                    lev = [add(v, f) for v, f in product(centers, fiber)]
                    check(len(lev) == len(set(lev)) and set(lev) <= sums,
                          "coarse fiber packing")
                check(len(bycell)*len(fiber) <= 5*len(sums), "coarse fiber packing")
    # Exhaust all pairs of nonempty subsets of a small asymmetric grid.
    B = [(0, 0), (1, 0), (0, 1), (2, 1), (-1, 2)]
    sets = [set(U) for j in range(1, 6) for U in combinations(B, j)]
    for U, V in product(sets, repeat=2):
        sums = {add(u, v) for u, v in product(U, V)}
        diff = {sub(u, v) for u, v in product(U, repeat=2)}
        check(len(diff)*len(V) <= len(sums)**2, "walk triangle inequality")
    # A set with full tangential projection can have a large normal image.
    for N in (3, 5, 9):
        U = {(a, b, a, b) for a, b in product(range(N), repeat=2)}
        T = {(a, b, 0, 0) for a, b in product(range(N), repeat=2)}
        check(len({add(u, v) for u, v in product(U, T)}) == N**4,
              "normal translates")


def check_exponents():
    # Scan the first new cases and rational caps at and above the half bound.
    for n in range(2, 28):
        for j in range(8*n+1):
            q = F(n, 2)+F(j, 16)
            k = -(-q.numerator//q.denominator)
            check(1 <= k <= n and k-1 < q <= k, "cap rounding")
            if 2*k == n:
                check(q == F(n, 2), "critical case")
                c = q
            else:
                p = (q+max(k-1, F(n, 2)))/2 if j else q
                c = (n-k+p)/2
                check(n-k < c < p and p > k-1, "rich-start window")
                gamma = (k/c-1)/2
                check(gamma > 0 and k > c*(1+gamma), "continuation")
            for m in range(k, n+1):
                if m > q:
                    check(c > n-m, "positive projected exponent")
            if q == k and q > F(n, 2):
                check(n-q < F(n, 2), "endpoint contradiction")
    for ell in [F(1, 18), F(1, 37), F(1, 64), F(7, 200)]:
        theta = ell/16
        R, S, W = F(1, 2)-theta, F(1, 2)+theta, F(1, 2)+2*theta
        check(ell/4-2*theta >= theta and 3*R-1 > theta, "phase errors")
        check(R+ell/4 > S and W > S and R+S == 1, "tangent widths")
        for step in (ell/4, ell/8):
            a = 2*ell
            while True:
                b = a+ell
                check(a > ell and b < 2*a and a+2*ell <= 1, "admissible steps")
                check(2*(1-b)+a >= 1 and 1-b >= ell, "dual resolution")
                if a == R:
                    break
                t = min(a+step, R)
                check(a+ell >= t+ell/2, "tube renewal")
                if step == ell/8:
                    check(ell/2-(t-a)-ell/16 > ell/4, "line tilt")
                a = t
        for k in range(1, 20):
            exponent = k*(3*R/2 + S - W/2 - 2*R)
            check(exponent == k*theta/2 > 0, "Fourier gain")


def half_log_interval(r):
    """Bound log(r)/2 using the odd series for atanh, all arithmetic exact."""
    z = (r-1)/(r+1)
    if abs(z) >= 1:
        raise ValueError("expect a positive rational")
    mid = z + z**3/3 + z**5/5
    err = abs(z)**7/(7*(1-z*z))
    return mid-err, mid+err


def check_logarithmic_phase():
    # Test actual rectangular phase differences on very small final cubes.
    # ell=1/32, theta=1/512, alpha_0=3/8. Cross-ratios avoid subtracting
    # four nearly equal logarithms. The series tail encloses the true value.
    for k in (1, 2, 3, 5):
        n = 2*k
        for j in (1, 2, 3):
            a = F(1, 2**j)
            h, R, tilt = a**512, a**255, a**4
            v = add(unit(n, 0), scale(a**192/2, unit(n, k)))
            b = unit(n, k-1)
            dx = scale(R, add(add(scale(F(1, 3), unit(n, 0)), scale(F(1, 9), b)),
                              scale(tilt/3, unit(n, k))))
            dy = scale(R, add(add(scale(F(1, 4), unit(n, 0)), scale(F(-1, 11), b)),
                              scale(-tilt/5, unit(n, n-1))))
            ratio = (norm2(sub(add(v, dx), dy))*norm2(v)
                     / (norm2(add(v, dx))*norm2(sub(v, dy))))
            lo, hi = half_log_interval(ratio)
            block = [row[:k] for row in mixed(v)[:k]]
            main = dot(dx[:k], matvec(block, dy[:k]))
            err = max(abs(lo-main), abs(hi-main))
            check(err < R**2*tilt + R**3, "log phase remainder")
            check(err/h < 2*a*a, "rescaled log error")
            check(abs(main) > 2*err and hi-lo < h*a*a/1000, "nonzero main phase")


def check_fourier_model():
    # Exact orthogonality in a finite model. Vanishing follows by summing
    # a complete distribution of all residues (prime sizes only).
    for k, prime in [(1, 7), (2, 5), (3, 3), (4, 3)]:
        grid = list(product(range(prime), repeat=k))
        for diff in grid[1:]:
            v = tuple((-x if j == 0 else x) for j, x in enumerate(diff))
            residues = Counter(dot(x, v) % prime for x in grid)
            check(len(residues) == prime and set(residues.values()) == {prime**(k-1)},
                  "finite Fourier cancellation")


def main():
    check_geometry()
    check_actions()
    check_spheres()
    check_paths()
    check_sumsets()
    check_exponents()
    check_logarithmic_phase()
    check_fourier_model()
    for name, count in sorted(checks.items()):
        print(f"pass  {count:6d}  {name}")
    print(f"PASS  {sum(checks.values())} exact checks in {len(checks)} groups")
    print("Finite checks only. The entropy theorem and limiting arguments are analytic.")


if __name__ == "__main__":
    main()
