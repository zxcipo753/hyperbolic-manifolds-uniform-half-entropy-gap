# A uniform gap above half entropy for quantum limits on closed hyperbolic manifolds

**Qian Peng and Peiwei Wu**  
December 27, 2026  
Correspondence to [Qian Peng](mailto:qianpeng@student.unimelb.edu.au)

[Read the paper](main.pdf) · [LaTeX source](main.tex) · [Finite checks](verify.py)

## Main result

For each integer $d\ge 3$ there exists $\epsilon_d>0$ such that every semiclassical limit $\mu$ of normalized quasimodes on a closed real hyperbolic $d$-manifold of curvature $-1$ satisfies

$$
h_{\mathrm{KS}}(\mu)\ge \frac{d-1}{2}+\epsilon_d
$$

provided $\|(-h^2\Delta_M-1)u_h\|_2=o(h/|\log h|)$. This includes Laplace eigenfunctions. Entropy uses natural logarithms and the time-one map of the unit-speed geodesic flow.

Each realizing sequence stays on a fixed manifold. The gap depends only on dimension. The proof gives no explicit value and makes no claim of a common gap as dimension increases. The projected measure cannot give full mass to the image of a closed immersed totally geodesic $j$-manifold when $2j\le d+1$, including equality.

The paper addresses [Dyatlov's ICM Conjecture 9, p. 3715](https://ems.press/content/book-chapter-files/33266#page=12) for $d\ge3$. It extends the range to $d\ge4$ and includes an independent derivation of the bound in dimension three. The earlier three-dimensional result with an explicit constant is [Peiwei Wu and Qian Peng, *A uniform gap above half entropy for quantum limits on closed hyperbolic three-manifolds*](https://doi.org/10.5281/zenodo.25676373), Zenodo, December 27, 2026.

## Guide to the proof

- Sections 1–2 encode orbit costs and extract two limiting paths with a common initial slope. This is where uniformity over manifolds enters.
- Sections 3–5 pass from a paired fourth moment to a common set with small sums under many linear maps. Projection and matrix expansion force an integer maximal slope.
- Sections 6–7 place both boundary sets near a common sphere and rule out a maximal slope above half dimension.
- Sections 8–9 cancel the normal actions and obtain a power saving from tangential oscillation. Section 10 treats the exceptional line case and proves the immersion corollary.

## Reproduction

From this directory, run

```sh
tectonic main.tex
python3 -I -B verify.py
```

The bibliography is included in the source. The Python script uses only the standard library. A successful run prints `PASS  39215 exact checks in 54 groups` followed by a scope statement.

The checks cover finite rational examples of the reflection and pivot identities, matrix ranks, sphere incidence, path and covering relations, and scale inequalities. They also bound the logarithmic phase remainder on twelve rectangles and test four finite Fourier grids. The semiclassical estimates, limits of path laws, application of the expansion theorem, propagation across scales, and entropy conclusion are proved analytically in the paper.
