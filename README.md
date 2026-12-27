# A uniform gap above half entropy for quantum limits on closed hyperbolic manifolds

**Qian Peng and Peiwei Wu**  
December 27, 2026  
Correspondence to [Qian Peng](mailto:z5682221@gmail.com)

[Paper](main.pdf) · [LaTeX source](main.tex) · [Finite checks](verify.py) · [Citation](CITATION.cff)

## Theorem 1

For every integer $d\ge 3$, set $n=d-1$. On any closed real hyperbolic $d$-manifold of curvature $-1$, every semiclassical limit $\mu$ of normalized quasimodes satisfying $\|(-h^2\Delta_M-1)u_h\|_2=o(h/|\log h|)$ obeys

$$
h_{\mathrm{KS}}(\mu)\ge \frac{d-1}{2}+\epsilon_d,
\qquad
\epsilon_d=\frac{1}{2(2K)^N P^{84 C^5}}.
$$

Entropy uses natural logarithms and the time-one map of the unit-speed geodesic flow. For Laplace eigenfunctions this gives the strict inequality in [Dyatlov’s ICM Conjecture 9](https://ems.press/content/book-chapter-files/33266#page=12) in dimensions $d\ge3$. The [three-dimensional theorem of Wu and Peng](https://doi.org/10.5281/zenodo.25676373) gives a larger constant for $d=3$.

## Computing the rational gap

Formula (A) on page 2 uses only the dimension. Set $H=(10^6n)^{100}$, $J=128n^2$ and $b_*=2^J$. Compute

$$
W_0=16,\qquad W_{i+1}=2^{100}(J+1)^4 W_i^6\quad(0\le i<J),
$$

$$
P=(HW_J 2^{10b_*})^{100},\qquad C=P^{100(n+1)},\qquad \delta=P^{-4C^5},
$$

$$
K=(100n/\delta)^2,\qquad N=n^2\delta^{-10}.
$$

The denominator is an integer specified before choosing a manifold. Each realizing sequence lives on a fixed manifold. The proof still makes qualitative choices of charts, support pairs and energy fibers. It gives no common semiclassical threshold, no gap uniform in dimension and no extension to arbitrary fixed multiples of the logarithmic width.

## Reading the proof

- Sections 1–2 couple forward and backward orbit costs. A finite second-moment bound selects a common time window. In the balanced case a new pair works on the full interval.
- Sections 3–5 turn a paired fourth moment into projected sumset estimates. A Capelli polynomial gives the same invertible factor in all coordinate slots. Scalar elimination then yields the explicit exponent in (23).
- Sections 6–7 locate a common sphere and restart at successive minima. The accumulated error is independent of the chosen window length.
- Sections 8–9 control normal widths in the balanced case and obtain a power saving from tangential oscillation. Section 10 shows that the projected measure cannot give full mass to the image of a closed immersed totally geodesic $j$-manifold when $2j\le d+1$.

## Reproduction

The bibliography is included in the source. To build the paper and run the standalone checks with Python 3.9 or later, use

```sh
pdflatex -halt-on-error main.tex
pdflatex -halt-on-error main.tex
pdflatex -halt-on-error main.tex
python3 -I -B verify.py
python3 -I -B verify.py --dimension 4
```

The dimension option prints the exact symbolic expression and runs the same checks. In that output, `b`, `W` and `G` stand for $b_*$, $W_J$ and $\Gamma$. The script leaves the large powers unexpanded.

The tests use the standard library and exact arithmetic. They include finite geometry, path, matching and sumset examples, nine alternating slots in a three-dimensional matrix example, 16 phase rectangles, three Fourier grids and 31 monomial comparisons conditional on the stated base inequalities. The semiclassical estimates, limiting laws, projection theorem, iteration and entropy conclusion are proved analytically.


## Companion Lean 4 Formalization (`LEAN_BUNDLE/`)

A companion Lean 4 formalization (`LEAN_BUNDLE/`, full module scope in `LEAN_BUNDLE/SCOPE.md`) accompanies the v1.0.0 structural core across 15 modules (82 theorems and 17 definitions), formalizing the dimension-free algebraic, metric-combinatorial, reflection-geometry, path-continuation, and second-moment components. The main entropy bound (Theorem 1, including the v2.0.0 explicit computable rational formula for `epsilon_d`) and immersion corollary (Corollary 2) are proved analytically with companion Python verification script `verify.py`.
