module
public import Mathlib.Tactic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Gap.CoveringSumsets
public import Mathlib.Analysis.Complex.Basic

@[expose] public section

namespace Gap

open Finset Real


/-- Finite Schur's test (Section 2.2):
    if a matrix `K : Fin m → Fin n → ℂ` has row `ℓ¹`-sums `≤ R` and column `ℓ¹`-sums `≤ C`,
    then for any vectors `u : Fin m → ℂ`, `v : Fin n → ℂ`,
    `‖∑ i, ∑ j, u i * K i j * v j‖ ≤ √(R * C) * √(∑ i, ‖u i‖²) * √(∑ j, ‖v j‖²)`. -/
theorem finite_schur_test {m n : ℕ} (K : Fin m → Fin n → ℂ)
    (u : Fin m → ℂ) (v : Fin n → ℂ) {R C : ℝ} (hR : 0 ≤ R) (hC : 0 ≤ C)
    (hrow : ∀ i : Fin m, ∑ j : Fin n, ‖K i j‖ ≤ R)
    (hcol : ∀ j : Fin n, ∑ i : Fin m, ‖K i j‖ ≤ C) :
    ‖∑ i : Fin m, ∑ j : Fin n, u i * K i j * v j‖ ≤
      Real.sqrt (R * C) * Real.sqrt (∑ i : Fin m, ‖u i‖ ^ 2) *
        Real.sqrt (∑ j : Fin n, ‖v j‖ ^ 2) := by
  have htri : ‖∑ i : Fin m, ∑ j : Fin n, u i * K i j * v j‖ ≤
      ∑ p : Fin m × Fin n, (‖u p.1‖ * Real.sqrt ‖K p.1 p.2‖) * (‖v p.2‖ * Real.sqrt ‖K p.1 p.2‖) := by
    calc ‖∑ i : Fin m, ∑ j : Fin n, u i * K i j * v j‖
        ≤ ∑ i : Fin m, ‖∑ j : Fin n, u i * K i j * v j‖ := norm_sum_le _ _
      _ ≤ ∑ i : Fin m, ∑ j : Fin n, ‖u i * K i j * v j‖ :=
          Finset.sum_le_sum fun i _ => norm_sum_le _ _
      _ = ∑ p : Fin m × Fin n, ‖u p.1 * K p.1 p.2 * v p.2‖ := by
          rw [Fintype.sum_prod_type]
      _ = ∑ p : Fin m × Fin n,
            (‖u p.1‖ * Real.sqrt ‖K p.1 p.2‖) * (‖v p.2‖ * Real.sqrt ‖K p.1 p.2‖) := by
          refine Finset.sum_congr rfl fun p _ => ?_
          rw [norm_mul, norm_mul]
          have hsq : Real.sqrt ‖K p.1 p.2‖ * Real.sqrt ‖K p.1 p.2‖ = ‖K p.1 p.2‖ :=
            Real.mul_self_sqrt (norm_nonneg _)
          calc ‖u p.1‖ * ‖K p.1 p.2‖ * ‖v p.2‖
              = ‖u p.1‖ * (Real.sqrt ‖K p.1 p.2‖ * Real.sqrt ‖K p.1 p.2‖) * ‖v p.2‖ := by rw [hsq]
            _ = (‖u p.1‖ * Real.sqrt ‖K p.1 p.2‖) * (‖v p.2‖ * Real.sqrt ‖K p.1 p.2‖) := by ring
  have hcs := Real.sum_mul_le_sqrt_mul_sqrt (Finset.univ : Finset (Fin m × Fin n))
    (fun p => ‖u p.1‖ * Real.sqrt ‖K p.1 p.2‖) (fun p => ‖v p.2‖ * Real.sqrt ‖K p.1 p.2‖)
  have h1 : ∑ p : Fin m × Fin n, (‖u p.1‖ * Real.sqrt ‖K p.1 p.2‖) ^ 2 ≤
      R * ∑ i : Fin m, ‖u i‖ ^ 2 := by
    rw [Fintype.sum_prod_type]
    have hpt : ∀ i : Fin m,
        ∑ j : Fin n, (‖u i‖ * Real.sqrt ‖K i j‖) ^ 2 ≤ R * ‖u i‖ ^ 2 := by
      intro i
      calc ∑ j : Fin n, (‖u i‖ * Real.sqrt ‖K i j‖) ^ 2
          = ∑ j : Fin n, ‖u i‖ ^ 2 * ‖K i j‖ := by
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [mul_pow, Real.sq_sqrt (norm_nonneg _)]
        _ = ‖u i‖ ^ 2 * ∑ j : Fin n, ‖K i j‖ := (Finset.mul_sum _ _ _).symm
        _ ≤ ‖u i‖ ^ 2 * R := mul_le_mul_of_nonneg_left (hrow i) (sq_nonneg _)
        _ = R * ‖u i‖ ^ 2 := mul_comm _ _
    calc ∑ i : Fin m, ∑ j : Fin n, (‖u i‖ * Real.sqrt ‖K i j‖) ^ 2
        ≤ ∑ i : Fin m, R * ‖u i‖ ^ 2 := Finset.sum_le_sum fun i _ => hpt i
      _ = R * ∑ i : Fin m, ‖u i‖ ^ 2 := (Finset.mul_sum _ _ _).symm
  have h2 : ∑ p : Fin m × Fin n, (‖v p.2‖ * Real.sqrt ‖K p.1 p.2‖) ^ 2 ≤
      C * ∑ j : Fin n, ‖v j‖ ^ 2 := by
    rw [Fintype.sum_prod_type, Finset.sum_comm]
    have hpt : ∀ j : Fin n,
        ∑ i : Fin m, (‖v j‖ * Real.sqrt ‖K i j‖) ^ 2 ≤ C * ‖v j‖ ^ 2 := by
      intro j
      calc ∑ i : Fin m, (‖v j‖ * Real.sqrt ‖K i j‖) ^ 2
          = ∑ i : Fin m, ‖v j‖ ^ 2 * ‖K i j‖ := by
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [mul_pow, Real.sq_sqrt (norm_nonneg _)]
        _ = ‖v j‖ ^ 2 * ∑ i : Fin m, ‖K i j‖ := (Finset.mul_sum _ _ _).symm
        _ ≤ ‖v j‖ ^ 2 * C := mul_le_mul_of_nonneg_left (hcol j) (sq_nonneg _)
        _ = C * ‖v j‖ ^ 2 := mul_comm _ _
    calc ∑ j : Fin n, ∑ i : Fin m, (‖v j‖ * Real.sqrt ‖K i j‖) ^ 2
        ≤ ∑ j : Fin n, C * ‖v j‖ ^ 2 := Finset.sum_le_sum fun j _ => hpt j
      _ = C * ∑ j : Fin n, ‖v j‖ ^ 2 := (Finset.mul_sum _ _ _).symm
  calc ‖∑ i : Fin m, ∑ j : Fin n, u i * K i j * v j‖
      ≤ Real.sqrt (∑ p : Fin m × Fin n, (‖u p.1‖ * Real.sqrt ‖K p.1 p.2‖) ^ 2) *
        Real.sqrt (∑ p : Fin m × Fin n, (‖v p.2‖ * Real.sqrt ‖K p.1 p.2‖) ^ 2) := htri.trans hcs
    _ ≤ Real.sqrt (R * ∑ i : Fin m, ‖u i‖ ^ 2) * Real.sqrt (C * ∑ j : Fin n, ‖v j‖ ^ 2) :=
        mul_le_mul (Real.sqrt_le_sqrt h1) (Real.sqrt_le_sqrt h2) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    _ = (Real.sqrt R * Real.sqrt (∑ i : Fin m, ‖u i‖ ^ 2)) *
        (Real.sqrt C * Real.sqrt (∑ j : Fin n, ‖v j‖ ^ 2)) := by
        rw [Real.sqrt_mul hR, Real.sqrt_mul hC]
    _ = (Real.sqrt R * Real.sqrt C) * Real.sqrt (∑ i : Fin m, ‖u i‖ ^ 2) *
        Real.sqrt (∑ j : Fin n, ‖v j‖ ^ 2) := by ring
    _ = Real.sqrt (R * C) * Real.sqrt (∑ i : Fin m, ‖u i‖ ^ 2) *
        Real.sqrt (∑ j : Fin n, ‖v j‖ ^ 2) := by rw [← Real.sqrt_mul hR]


/-- Section 3.1 truncation inequality:
    for a discrete unit vector `u : α → ℂ` (`∑ ‖u x‖² ≤ 1`), truncating coordinates with
    `‖u x‖ > T` gives `∑_{‖u x‖ > T} ‖u x‖ ≤ T⁻¹`. -/
theorem unit_vector_tail_l1 {α : Type*} [DecidableEq α] (X : Finset α) (u : α → ℂ) {T : ℝ}
    (hT : 0 < T) (hunit : ∑ x ∈ X, ‖u x‖ ^ 2 ≤ 1) :
    letI := Classical.decPred fun x : α => T < ‖u x‖
    ∑ x ∈ X.filter (fun x => T < ‖u x‖), ‖u x‖ ≤ T⁻¹ := by
  classical
  let Xhi := X.filter (fun x => T < ‖u x‖)
  have h1 : T * ∑ x ∈ Xhi, ‖u x‖ ≤ ∑ x ∈ Xhi, ‖u x‖ ^ 2 := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro x hx
    have hgt : T < ‖u x‖ := (Finset.mem_filter.mp hx).2
    nlinarith [norm_nonneg (u x)]
  have h2 : ∑ x ∈ Xhi, ‖u x‖ ^ 2 ≤ ∑ x ∈ X, ‖u x‖ ^ 2 :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => sq_nonneg _
  have h3 : T * ∑ x ∈ Xhi, ‖u x‖ ≤ 1 := h1.trans (h2.trans hunit)
  calc ∑ x ∈ Xhi, ‖u x‖ = T⁻¹ * (T * ∑ x ∈ Xhi, ‖u x‖) := by field_simp [ne_of_gt hT]
    _ ≤ T⁻¹ * 1 := mul_le_mul_of_nonneg_left h3 (inv_nonneg.mpr (le_of_lt hT))
    _ = T⁻¹ := mul_one _


/-- Section 3.2 Step 1 (Heavy rows & separated parent pair):
    given a bipartite incidence matrix `H : X → Parents → ℝ` with `0 ≤ H x I ≤ D²`,
    `|Parents| ≤ D² A`, `∑_{x ∈ X, I ∈ Parents} H x I ≥ D⁻¹ A N_X`, and `|X| ≤ D N_X`,
    deleting terms `< D⁻⁸` and rows with `< D⁻⁶ A` large incidences leaves at least
    `(D⁻⁴ - D⁻⁵) N_X / D²` heavy rows (for `D ≥ 4`). -/
theorem two_square_heavy_rows {α β : Type*} [DecidableEq α] [DecidableEq β]
    (X : Finset α) (Parents : Finset β) (H : α → β → ℝ) {D A NX : ℝ}
    (hD : 4 ≤ D) (hA : 0 < A) (hNX : 0 < NX)
    (hX : (X.card : ℝ) ≤ D * NX) (hP : (Parents.card : ℝ) ≤ D ^ 2 * A)
    (_hH0 : ∀ x ∈ X, ∀ I ∈ Parents, 0 ≤ H x I)
    (hHmax : ∀ x ∈ X, ∀ I ∈ Parents, H x I ≤ D ^ 2)
    (hsum : D⁻¹ * A * NX ≤ ∑ x ∈ X, ∑ I ∈ Parents, H x I) :
    letI := Classical.decPred fun p : α × β => D⁻¹ ^ 8 ≤ H p.1 p.2
    letI := Classical.decPred fun x : α =>
      D⁻¹ ^ 6 * A ≤ ((Parents.filter (fun I => D⁻¹ ^ 8 ≤ H x I)).card : ℝ)
    (D⁻¹ ^ 4 - D⁻¹ ^ 5) * NX / D ^ 2 ≤
      ((X.filter (fun x => D⁻¹ ^ 6 * A ≤ ((Parents.filter (fun I => D⁻¹ ^ 8 ≤ H x I)).card : ℝ))).card : ℝ) := by
  classical
  have hDpos : 0 < D := by linarith
  let deg : α → ℕ := fun x => (Parents.filter (fun I => D⁻¹ ^ 8 ≤ H x I)).card
  let Xheavy := X.filter (fun x => D⁻¹ ^ 6 * A ≤ (deg x : ℝ))
  -- Split `∑_{x, I} H x I` into small terms (`< D⁻⁸`), light rows, and heavy rows:
  have hsmall_row : ∀ x ∈ X,
      ∑ I ∈ Parents, H x I ≤ (deg x : ℝ) * D ^ 2 + (Parents.card : ℝ) * D⁻¹ ^ 8 := by
    intro x hx
    let Plarge := Parents.filter (fun I => D⁻¹ ^ 8 ≤ H x I)
    let Psmall := Parents \ Plarge
    have hsplit_P : ∑ I ∈ Parents, H x I = ∑ I ∈ Plarge, H x I + ∑ I ∈ Psmall, H x I := by
      rw [← Finset.sum_union Finset.disjoint_sdiff,
        Finset.union_sdiff_of_subset (Finset.filter_subset _ _)]
    rw [hsplit_P]
    have h1 : ∑ I ∈ Plarge, H x I ≤ (Plarge.card : ℝ) * D ^ 2 := by
      calc ∑ I ∈ Plarge, H x I ≤ ∑ _I ∈ Plarge, D ^ 2 :=
            Finset.sum_le_sum fun I hI => hHmax x hx I (Finset.filter_subset _ _ hI)
        _ = (Plarge.card : ℝ) * D ^ 2 := by rw [Finset.sum_const, nsmul_eq_mul]
    have h2 : ∑ I ∈ Psmall, H x I ≤ (Parents.card : ℝ) * D⁻¹ ^ 8 := by
      calc ∑ I ∈ Psmall, H x I ≤ ∑ _I ∈ Psmall, D⁻¹ ^ 8 :=
            Finset.sum_le_sum fun I hI => le_of_lt (not_le.mp (fun hge =>
              (Finset.mem_sdiff.mp hI).2 (Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hI).1, hge⟩)))
        _ = (Psmall.card : ℝ) * D⁻¹ ^ 8 := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (Parents.card : ℝ) * D⁻¹ ^ 8 :=
            mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Finset.card_le_card Finset.sdiff_subset)) (by positivity)
    exact add_le_add h1 h2
  -- Total large incidences `∑_{x ∈ X} deg x ≥ D⁻⁴ A N_X`:
  have hinc_lb : D⁻¹ ^ 4 * A * NX ≤ ∑ x ∈ X, (deg x : ℝ) := by
    have h1 : D⁻¹ * A * NX ≤ (∑ x ∈ X, (deg x : ℝ)) * D ^ 2 +
        (X.card : ℝ) * ((Parents.card : ℝ) * D⁻¹ ^ 8) := by
      calc D⁻¹ * A * NX ≤ ∑ x ∈ X, ∑ I ∈ Parents, H x I := hsum
        _ ≤ ∑ x ∈ X, ((deg x : ℝ) * D ^ 2 + (Parents.card : ℝ) * D⁻¹ ^ 8) :=
            Finset.sum_le_sum hsmall_row
        _ = (∑ x ∈ X, (deg x : ℝ)) * D ^ 2 + (X.card : ℝ) * ((Parents.card : ℝ) * D⁻¹ ^ 8) := by
            rw [Finset.sum_add_distrib, ← Finset.sum_mul, Finset.sum_const, nsmul_eq_mul]
    have hsmall_tot : (X.card : ℝ) * ((Parents.card : ℝ) * D⁻¹ ^ 8) ≤ D⁻¹ ^ 5 * A * NX := by
      calc (X.card : ℝ) * ((Parents.card : ℝ) * D⁻¹ ^ 8)
          ≤ (D * NX) * ((D ^ 2 * A) * D⁻¹ ^ 8) :=
            mul_le_mul hX (mul_le_mul_of_nonneg_right hP (by positivity)) (by positivity) (by positivity)
        _ = D⁻¹ ^ 5 * A * NX := by field_simp [ne_of_gt hDpos]
    have hD_gap : D⁻¹ ^ 2 * A * NX + D⁻¹ ^ 5 * A * NX ≤ D⁻¹ * A * NX := by
      have h5 : D⁻¹ ^ 5 ≤ D⁻¹ ^ 2 :=
        pow_le_pow_of_le_one (by positivity) (inv_le_one_of_one_le₀ (by linarith)) (by norm_num)
      have h2 : 2 * D⁻¹ ^ 2 ≤ D⁻¹ := by
        rw [inv_pow, mul_inv_le_iff₀ (by positivity)]
        have : (2 : ℝ) * D ≤ D ^ 2 := by nlinarith
        field_simp [ne_of_gt hDpos]
        linarith
      nlinarith [mul_pos hA hNX]
    have hmul : D⁻¹ ^ 2 * A * NX ≤ (∑ x ∈ X, (deg x : ℝ)) * D ^ 2 := by linarith
    have hdiv := (div_le_iff₀ (by positivity : 0 < D ^ 2)).mpr hmul
    have hsimp : D⁻¹ ^ 2 * A * NX / D ^ 2 = D⁻¹ ^ 4 * A * NX := by
      field_simp [ne_of_gt hDpos]
    rwa [hsimp] at hdiv
  -- Subtract light rows (`deg x < D⁻⁶ A`, total `≤ D⁻⁵ A N_X`):
  have hlight : ∑ x ∈ X \ Xheavy, (deg x : ℝ) ≤ D⁻¹ ^ 5 * A * NX := by
    calc ∑ x ∈ X \ Xheavy, (deg x : ℝ)
        ≤ ∑ _x ∈ X \ Xheavy, (D⁻¹ ^ 6 * A) := Finset.sum_le_sum fun x hx =>
          le_of_lt (not_le.mp (fun hge =>
            (Finset.mem_sdiff.mp hx).2 (Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hx).1, hge⟩)))
      _ = ((X \ Xheavy).card : ℝ) * (D⁻¹ ^ 6 * A) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (D * NX) * (D⁻¹ ^ 6 * A) :=
          mul_le_mul_of_nonneg_right ((Nat.cast_le.mpr (Finset.card_le_card Finset.sdiff_subset)).trans hX) (by positivity)
      _ = D⁻¹ ^ 5 * A * NX := by field_simp [ne_of_gt hDpos]
  have hheavy_ub : ∑ x ∈ Xheavy, (deg x : ℝ) ≤ (Xheavy.card : ℝ) * (D ^ 2 * A) := by
    calc ∑ x ∈ Xheavy, (deg x : ℝ)
        ≤ ∑ _x ∈ Xheavy, (D ^ 2 * A) := Finset.sum_le_sum fun x _ =>
          (Nat.cast_le.mpr (Finset.card_filter_le _ _)).trans hP
      _ = (Xheavy.card : ℝ) * (D ^ 2 * A) := by rw [Finset.sum_const, nsmul_eq_mul]
  have hsplit : ∑ x ∈ X, (deg x : ℝ) = ∑ x ∈ Xheavy, (deg x : ℝ) + ∑ x ∈ X \ Xheavy, (deg x : ℝ) := by
    rw [← Finset.sum_union Finset.disjoint_sdiff,
      Finset.union_sdiff_of_subset (Finset.filter_subset _ _)]
  have hmain : (D⁻¹ ^ 4 - D⁻¹ ^ 5) * A * NX ≤ (Xheavy.card : ℝ) * (D ^ 2 * A) := by linarith
  have hdiv := (div_le_iff₀ (by positivity : 0 < D ^ 2 * A)).mpr hmain
  have hsimp : (D⁻¹ ^ 4 - D⁻¹ ^ 5) * A * NX / (D ^ 2 * A) = (D⁻¹ ^ 4 - D⁻¹ ^ 5) * NX / D ^ 2 := by
    field_simp [ne_of_gt hA, ne_of_gt hDpos]
  rwa [hsimp] at hdiv

/-- Section 3.2 Step 2 (Good-bump extraction):
    if `≤ D² Q` bumps have total integral `≥ D⁻⁹² Q d² / M` and each bump has integral
    `≤ D¹² d² / M`, then at least `D⁻¹⁰⁶ Q` bumps have integral `≥ D⁻¹⁰⁵ d² / M` (for `D ≥ 2`). -/
theorem two_square_good_bumps {ι : Type*} [DecidableEq ι] (Bumps : Finset ι)
    (val : ι → ℝ) {D Q d M : ℝ}
    (hD : 2 ≤ D) (hQ : 0 < Q) (hd : 0 < d) (hM : 0 < M)
    (hBcard : (Bumps.card : ℝ) ≤ D ^ 2 * Q)
    (hval_ub : ∀ b ∈ Bumps, val b ≤ D ^ 12 * d ^ 2 / M)
    (hsum : D⁻¹ ^ 92 * Q * d ^ 2 / M ≤ ∑ b ∈ Bumps, val b) :
    letI := Classical.decPred fun b : ι => D⁻¹ ^ 105 * d ^ 2 / M ≤ val b
    D⁻¹ ^ 106 * Q ≤ ((Bumps.filter (fun b => D⁻¹ ^ 105 * d ^ 2 / M ≤ val b)).card : ℝ) := by
  classical
  have hDpos : 0 < D := by linarith
  let good := Bumps.filter (fun b => D⁻¹ ^ 105 * d ^ 2 / M ≤ val b)
  have hbad : ∑ b ∈ Bumps \ good, val b ≤ D⁻¹ ^ 103 * Q * d ^ 2 / M := by
    calc ∑ b ∈ Bumps \ good, val b
        ≤ ∑ _b ∈ Bumps \ good, (D⁻¹ ^ 105 * d ^ 2 / M) := Finset.sum_le_sum fun b hb =>
          le_of_lt (not_le.mp (fun hge =>
            (Finset.mem_sdiff.mp hb).2 (Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hb).1, hge⟩)))
      _ = ((Bumps \ good).card : ℝ) * (D⁻¹ ^ 105 * d ^ 2 / M) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (D ^ 2 * Q) * (D⁻¹ ^ 105 * d ^ 2 / M) :=
          mul_le_mul_of_nonneg_right ((Nat.cast_le.mpr (Finset.card_le_card Finset.sdiff_subset)).trans hBcard) (by positivity)
      _ = D⁻¹ ^ 103 * Q * d ^ 2 / M := by field_simp [ne_of_gt hDpos, ne_of_gt hM]
  have hgood_ub : ∑ b ∈ good, val b ≤ (good.card : ℝ) * (D ^ 12 * d ^ 2 / M) := by
    calc ∑ b ∈ good, val b ≤ ∑ _b ∈ good, (D ^ 12 * d ^ 2 / M) :=
          Finset.sum_le_sum fun b hb => hval_ub b (Finset.filter_subset _ _ hb)
      _ = (good.card : ℝ) * (D ^ 12 * d ^ 2 / M) := by rw [Finset.sum_const, nsmul_eq_mul]
  have hsplit : ∑ b ∈ Bumps, val b = ∑ b ∈ good, val b + ∑ b ∈ Bumps \ good, val b := by
    rw [← Finset.sum_union Finset.disjoint_sdiff,
      Finset.union_sdiff_of_subset (Finset.filter_subset _ _)]
  have hslack : D⁻¹ ^ 103 + D⁻¹ ^ 94 ≤ D⁻¹ ^ 92 := by
    have h1 : D⁻¹ ^ 103 ≤ D⁻¹ ^ 94 :=
      pow_le_pow_of_le_one (by positivity) (inv_le_one_of_one_le₀ (by linarith)) (by norm_num)
    have h2 : 2 * D⁻¹ ^ 94 ≤ D⁻¹ ^ 92 := by
      have : (2 : ℝ) ≤ D ^ 2 := by nlinarith
      rw [inv_pow, inv_pow, mul_inv_le_iff₀ (by positivity)]
      field_simp [ne_of_gt hDpos]
      nlinarith [pow_pos hDpos 92]
    linarith
  have hpos_fac : 0 < Q * d ^ 2 / M := by positivity
  have hgood_lb : D⁻¹ ^ 94 * Q * d ^ 2 / M ≤ (good.card : ℝ) * (D ^ 12 * d ^ 2 / M) := by
    have hmul : (D⁻¹ ^ 103 + D⁻¹ ^ 94) * (Q * d ^ 2 / M) ≤ D⁻¹ ^ 92 * (Q * d ^ 2 / M) :=
      mul_le_mul_of_nonneg_right hslack (le_of_lt hpos_fac)
    have hr1 : D⁻¹ ^ 103 * Q * d ^ 2 / M = D⁻¹ ^ 103 * (Q * d ^ 2 / M) := by ring
    have hr2 : D⁻¹ ^ 94 * Q * d ^ 2 / M = D⁻¹ ^ 94 * (Q * d ^ 2 / M) := by ring
    have hr3 : D⁻¹ ^ 92 * Q * d ^ 2 / M = D⁻¹ ^ 92 * (Q * d ^ 2 / M) := by ring
    linarith
  have hdiv := (div_le_iff₀ (by positivity : 0 < D ^ 12 * d ^ 2 / M)).mpr hgood_lb
  have hsimp : (D⁻¹ ^ 94 * Q * d ^ 2 / M) / (D ^ 12 * d ^ 2 / M) = D⁻¹ ^ 106 * Q := by
    field_simp [ne_of_gt hDpos, ne_of_gt hd, ne_of_gt hM]
  rwa [hsimp] at hdiv

/-- Section 3.2 Step 3 (Partner-graph extraction & disjoint-partner packing):
    given a set `Pairs` (`|Pairs| ≤ D⁴ M²`) with partner sets `Partner p ⊆ Pairs` satisfying
    `|Partner p| ≤ D⁶ M` and total quadruple count `∑_{p ∈ Pairs} |Partner p| ≥ D⁻¹²⁰ M³`,
    retaining `G = {p ∈ Pairs | |Partner p| ≥ D⁻¹³⁰ M}` yields `|G| ≥ D⁻¹⁴⁰ M²` edges
    (for `D ≥ 2`), AND any subset `S ⊆ G` whose partner sets are pairwise disjoint has
    `|S| ≤ D¹³⁴ M`! -/
theorem two_square_partner_graph {α : Type*} [DecidableEq α] (Pairs : Finset α)
    (Partner : α → Finset α) {D M : ℝ}
    (hD : 2 ≤ D) (hM : 0 < M)
    (hPcard : (Pairs.card : ℝ) ≤ D ^ 4 * M ^ 2)
    (hPsub : ∀ p ∈ Pairs, Partner p ⊆ Pairs)
    (hPub : ∀ p ∈ Pairs, ((Partner p).card : ℝ) ≤ D ^ 6 * M)
    (hquad : D⁻¹ ^ 120 * M ^ 3 ≤ ∑ p ∈ Pairs, ((Partner p).card : ℝ)) :
    letI := Classical.decPred fun p : α => D⁻¹ ^ 130 * M ≤ ((Partner p).card : ℝ)
    let G := Pairs.filter (fun p => D⁻¹ ^ 130 * M ≤ ((Partner p).card : ℝ))
    D⁻¹ ^ 140 * M ^ 2 ≤ (G.card : ℝ) ∧
    ∀ S : Finset α, S ⊆ G →
      (∀ p₁ ∈ S, ∀ p₂ ∈ S, p₁ ≠ p₂ → Disjoint (Partner p₁) (Partner p₂)) →
      (S.card : ℝ) ≤ D ^ 134 * M := by
  classical
  have hDpos : 0 < D := by linarith
  let G := Pairs.filter (fun p => D⁻¹ ^ 130 * M ≤ ((Partner p).card : ℝ))
  constructor
  · have hbad : ∑ p ∈ Pairs \ G, ((Partner p).card : ℝ) ≤ D⁻¹ ^ 126 * M ^ 3 := by
      calc ∑ p ∈ Pairs \ G, ((Partner p).card : ℝ)
          ≤ ∑ _p ∈ Pairs \ G, (D⁻¹ ^ 130 * M) := Finset.sum_le_sum fun p hp =>
            le_of_lt (not_le.mp (fun hge =>
              (Finset.mem_sdiff.mp hp).2 (Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hp).1, hge⟩)))
        _ = ((Pairs \ G).card : ℝ) * (D⁻¹ ^ 130 * M) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (D ^ 4 * M ^ 2) * (D⁻¹ ^ 130 * M) :=
            mul_le_mul_of_nonneg_right ((Nat.cast_le.mpr (Finset.card_le_card Finset.sdiff_subset)).trans hPcard) (by positivity)
        _ = D⁻¹ ^ 126 * M ^ 3 := by field_simp [ne_of_gt hDpos]
    have hG_ub : ∑ p ∈ G, ((Partner p).card : ℝ) ≤ (G.card : ℝ) * (D ^ 6 * M) := by
      calc ∑ p ∈ G, ((Partner p).card : ℝ) ≤ ∑ _p ∈ G, (D ^ 6 * M) :=
            Finset.sum_le_sum fun p hp => hPub p (Finset.filter_subset _ _ hp)
        _ = (G.card : ℝ) * (D ^ 6 * M) := by rw [Finset.sum_const, nsmul_eq_mul]
    have hsplit : ∑ p ∈ Pairs, ((Partner p).card : ℝ) =
        ∑ p ∈ G, ((Partner p).card : ℝ) + ∑ p ∈ Pairs \ G, ((Partner p).card : ℝ) := by
      rw [← Finset.sum_union Finset.disjoint_sdiff,
        Finset.union_sdiff_of_subset (Finset.filter_subset _ _)]
    have hslack : D⁻¹ ^ 126 + D⁻¹ ^ 134 ≤ D⁻¹ ^ 120 := by
      have h1 : D⁻¹ ^ 134 ≤ D⁻¹ ^ 126 :=
        pow_le_pow_of_le_one (by positivity) (inv_le_one_of_one_le₀ (by linarith)) (by norm_num)
      have h2 : 2 * D⁻¹ ^ 126 ≤ D⁻¹ ^ 120 := by
        have : (2 : ℝ) ≤ D ^ 6 := by
          calc (2 : ℝ) ≤ D := hD
            _ = D ^ 1 := (pow_one D).symm
            _ ≤ D ^ 6 := pow_le_pow_right₀ (by linarith) (by norm_num)
        rw [inv_pow, inv_pow, mul_inv_le_iff₀ (by positivity)]
        field_simp [ne_of_gt hDpos]
        nlinarith [pow_pos hDpos 120]
      linarith
    have hG_lb : D⁻¹ ^ 134 * M ^ 3 ≤ (G.card : ℝ) * (D ^ 6 * M) := by
      have hmul : (D⁻¹ ^ 126 + D⁻¹ ^ 134) * M ^ 3 ≤ D⁻¹ ^ 120 * M ^ 3 :=
        mul_le_mul_of_nonneg_right hslack (by positivity)
      linarith
    have hdiv := (div_le_iff₀ (by positivity : 0 < D ^ 6 * M)).mpr hG_lb
    have hsimp : D⁻¹ ^ 134 * M ^ 3 / (D ^ 6 * M) = D⁻¹ ^ 140 * M ^ 2 := by
      field_simp [ne_of_gt hDpos, ne_of_gt hM]
    rwa [hsimp] at hdiv
  · intro S hSG hdisj
    have hsub : S.biUnion Partner ⊆ Pairs := by
      intro q hq
      rcases Finset.mem_biUnion.mp hq with ⟨p, hpS, hqp⟩
      exact hPsub p (Finset.filter_subset _ _ (hSG hpS)) hqp
    have hcard_disj : (S.biUnion Partner).card = ∑ p ∈ S, (Partner p).card :=
      Finset.card_biUnion fun p₁ hp₁ p₂ hp₂ hne => hdisj p₁ hp₁ p₂ hp₂ hne
    have hlb : (S.card : ℝ) * (D⁻¹ ^ 130 * M) ≤ (Pairs.card : ℝ) := by
      calc (S.card : ℝ) * (D⁻¹ ^ 130 * M)
          = ∑ _p ∈ S, (D⁻¹ ^ 130 * M) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ p ∈ S, ((Partner p).card : ℝ) :=
            Finset.sum_le_sum fun p hp => (Finset.mem_filter.mp (hSG hp)).2
        _ = ((S.biUnion Partner).card : ℝ) := by rw [hcard_disj, Nat.cast_sum]
        _ ≤ (Pairs.card : ℝ) := Nat.cast_le.mpr (Finset.card_le_card hsub)
    have hle : (S.card : ℝ) * (D⁻¹ ^ 130 * M) ≤ D ^ 4 * M ^ 2 := hlb.trans hPcard
    have hdiv := (le_div_iff₀ (by positivity : 0 < D⁻¹ ^ 130 * M)).mpr hle
    have hsimp : D ^ 4 * M ^ 2 / (D⁻¹ ^ 130 * M) = D ^ 134 * M := by
      field_simp [ne_of_gt hDpos, ne_of_gt hM]
    rwa [hsimp] at hdiv

/-- Section 4.1 walk-count to covering-number lemma:
    if a finite set `Outputs` has at least `W_min` walks per output, each walk maps to a
    triple in `F ×ˢ F ×ˢ F`, and every triple `(f₁, f₂, f₃)` has at most `C_mult` preimage
    walks across all outputs, then `|Outputs| ≤ C_mult * |F|³ / W_min`. -/
theorem walk_count_to_packing {α β γ : Type*} [DecidableEq α] [DecidableEq β] [DecidableEq γ]
    (Outputs : Finset α) (Walks : α → Finset β) (F : Finset γ) (φ : α × β → γ × γ × γ)
    {Wmin Cmult : ℝ} (hW : 0 < Wmin)
    (hwalks : ∀ o ∈ Outputs, Wmin ≤ ((Walks o).card : ℝ))
    (hmaps : ∀ o ∈ Outputs, ∀ w ∈ Walks o, φ (o, w) ∈ F ×ˢ (F ×ˢ F))
    (hfib : ∀ t ∈ F ×ˢ (F ×ˢ F),
      (((Outputs.sigma Walks).filter (fun p => φ (p.1, p.2) = t)).card : ℝ) ≤ Cmult) :
    (Outputs.card : ℝ) ≤ Cmult * (F.card : ℝ) ^ 3 / Wmin := by
  classical
  let AllWalks := Outputs.sigma Walks
  have hlb : (Outputs.card : ℝ) * Wmin ≤ (AllWalks.card : ℝ) := by
    have hcard : AllWalks.card = ∑ o ∈ Outputs, (Walks o).card := Finset.card_sigma Outputs Walks
    rw [hcard, Nat.cast_sum]
    calc (Outputs.card : ℝ) * Wmin = ∑ _o ∈ Outputs, Wmin := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ o ∈ Outputs, ((Walks o).card : ℝ) := Finset.sum_le_sum hwalks
  have hub : (AllWalks.card : ℝ) ≤ Cmult * (F.card : ℝ) ^ 3 := by
    have hpart : AllWalks.card =
        ∑ t ∈ F ×ˢ (F ×ˢ F), (AllWalks.filter (fun p => φ (p.1, p.2) = t)).card := by
      have hbi : AllWalks = (F ×ˢ (F ×ˢ F)).biUnion (fun t => AllWalks.filter (fun p => φ (p.1, p.2) = t)) := by
        ext ⟨o, w⟩
        simp only [Finset.mem_biUnion, Finset.mem_filter, AllWalks, Finset.mem_sigma]
        constructor
        · rintro ⟨ho, hw⟩
          exact ⟨φ (o, w), hmaps o ho w hw, ⟨ho, hw⟩, rfl⟩
        · rintro ⟨_, _, h, _⟩; exact h
      conv_lhs => rw [hbi]
      rw [Finset.card_biUnion]
      intro t₁ _ t₂ _ hne
      exact Finset.disjoint_left.mpr fun p h1 h2 =>
        hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
    rw [hpart, Nat.cast_sum]
    calc ∑ t ∈ F ×ˢ (F ×ˢ F), ((AllWalks.filter (fun p => φ (p.1, p.2) = t)).card : ℝ)
        ≤ ∑ _t ∈ F ×ˢ (F ×ˢ F), Cmult := Finset.sum_le_sum hfib
      _ = ((F ×ˢ (F ×ˢ F)).card : ℝ) * Cmult := by rw [Finset.sum_const, nsmul_eq_mul]
      _ = Cmult * (F.card : ℝ) ^ 3 := by
          rw [Finset.card_product, Finset.card_product, Nat.cast_mul, Nat.cast_mul]; ring
  exact (le_div_iff₀ hW).mpr (hlb.trans hub)

end Gap
