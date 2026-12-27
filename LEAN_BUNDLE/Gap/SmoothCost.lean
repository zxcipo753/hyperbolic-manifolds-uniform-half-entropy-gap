module
public import Mathlib.Tactic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Set

@[expose] public section

namespace Gap

open Finset Real MeasureTheory


/-- Logarithmic coding cost of an atom of mass `p` at time scale `T`: `log(2/p)/(T)`. -/
noncomputable def labelCost (T p : ℝ) : ℝ := Real.log (2 / p) / T

/-- Supplementary cover cost for `N` supplementary sets at time scale `T`: `log(2N)/(T)`. -/
noncomputable def suppCost (T : ℝ) (N : ℕ) : ℝ := Real.log (2 * (N : ℝ)) / T

/-- Smooth bump-lowered cost `a_T(z) = c_* - ∑_i η_i(z) (c_* - c_i)_+`. -/
noncomputable def smoothCost {ι α : Type*} [Fintype ι] (T : ℝ) (N : ℕ)
    (p : ι → ℝ) (η : ι → α → ℝ) (z : α) : ℝ :=
  suppCost T N - ∑ i : ι, η i z * max 0 (suppCost T N - labelCost T (p i))

theorem labelCost_nonneg {T p : ℝ} (hT : 0 < T) (hp0 : 0 < p) (hp1 : p ≤ 1) :
    0 ≤ labelCost T p := by
  unfold labelCost
  apply div_nonneg
  · apply Real.log_nonneg
    rw [le_div_iff₀ hp0]
    linarith
  · linarith

theorem suppCost_nonneg {T : ℝ} {N : ℕ} (hT : 0 < T) (hN : 1 ≤ N) :
    0 ≤ suppCost T N := by
  unfold suppCost
  apply div_nonneg
  · apply Real.log_nonneg
    have hN' : (1 : ℝ) ≤ (N : ℝ) := Nat.one_le_cast.mpr hN
    linarith
  · linarith

theorem smoothCost_le_suppCost {ι α : Type*} [Fintype ι] {T : ℝ} {N : ℕ}
    {p : ι → ℝ} {η : ι → α → ℝ} (hη0 : ∀ i z, 0 ≤ η i z) (z : α) :
    smoothCost T N p η z ≤ suppCost T N := by
  unfold smoothCost
  have hsum : 0 ≤ ∑ i : ι, η i z * max 0 (suppCost T N - labelCost T (p i)) :=
    Finset.sum_nonneg fun i _ => mul_nonneg (hη0 i z) (le_max_left _ _)
  linarith

theorem smoothCost_nonneg {ι α : Type*} [Fintype ι] {T : ℝ} {N : ℕ}
    {p : ι → ℝ} {η : ι → α → ℝ}
    (hT : 0 < T) (hN : 1 ≤ N)
    (hp0 : ∀ i, 0 < p i) (hp1 : ∀ i, p i ≤ 1)
    (_hη0 : ∀ i z, 0 ≤ η i z) (hη1 : ∀ i z, η i z ≤ 1)
    (hdisj : ∀ z i j, η i z ≠ 0 → η j z ≠ 0 → i = j) (z : α) :
    0 ≤ smoothCost T N p η z := by
  unfold smoothCost
  by_cases hex : ∃ i : ι, η i z ≠ 0
  · obtain ⟨i₀, hi₀⟩ := hex
    have hsum : ∑ i : ι, η i z * max 0 (suppCost T N - labelCost T (p i)) =
        η i₀ z * max 0 (suppCost T N - labelCost T (p i₀)) := by
      rw [Finset.sum_eq_single i₀]
      · intro j _ hji
        have hj0 : η j z = 0 := by
          by_contra hne
          exact hji (hdisj z j i₀ hne hi₀)
        simp [hj0]
      · intro habs
        exact absurd (Finset.mem_univ i₀) habs
    rw [hsum]
    have hm_nonneg : 0 ≤ max 0 (suppCost T N - labelCost T (p i₀)) := le_max_left _ _
    have h1 : η i₀ z * max 0 (suppCost T N - labelCost T (p i₀)) ≤
        max 0 (suppCost T N - labelCost T (p i₀)) := by
      simpa using mul_le_mul_of_nonneg_right (hη1 i₀ z) hm_nonneg
    have hc : 0 ≤ suppCost T N := suppCost_nonneg hT hN
    have hl : 0 ≤ labelCost T (p i₀) := labelCost_nonneg hT (hp0 i₀) (hp1 i₀)
    have h2 : max 0 (suppCost T N - labelCost T (p i₀)) ≤ suppCost T N :=
      max_le hc (by linarith)
    linarith
  · push Not at hex
    have hsum : ∑ i : ι, η i z * max 0 (suppCost T N - labelCost T (p i)) = 0 := by
      apply Finset.sum_eq_zero
      intro i _
      simp [hex i]
    rw [hsum, sub_zero]
    exact suppCost_nonneg hT hN

/-- Where `a_T(z) < c_*`, some atom bump is active and its label cost is at most `a_T(z)`;
    otherwise a supplementary label of probability `1/(2N)` satisfies `-log(1/(2N)) = T a_T(z)`. -/
theorem smoothCost_label_admissibility {ι α : Type*} [Fintype ι] {T : ℝ} {N : ℕ}
    {p : ι → ℝ} {η : ι → α → ℝ}
    (hT : 0 < T) (_hN : 1 ≤ N)
    (hη0 : ∀ i z, 0 ≤ η i z) (hη1 : ∀ i z, η i z ≤ 1)
    (hdisj : ∀ z i j, η i z ≠ 0 → η j z ≠ 0 → i = j) (z : α) :
    (∃ i : ι, 0 < η i z ∧ -Real.log (p i / 2) ≤ T * smoothCost T N p η z) ∨
    (-Real.log (1 / (2 * (N : ℝ))) ≤ T * smoothCost T N p η z) := by
  by_cases hlt : smoothCost T N p η z < suppCost T N
  · left
    have hex : ∃ i : ι, η i z ≠ 0 := by
      by_contra hno
      push Not at hno
      have hzero : smoothCost T N p η z = suppCost T N := by
        unfold smoothCost
        simp [hno]
      linarith
    obtain ⟨i₀, hi₀⟩ := hex
    have hpos : 0 < η i₀ z := lt_of_le_of_ne (hη0 i₀ z) (Ne.symm hi₀)
    have hsum : ∑ i : ι, η i z * max 0 (suppCost T N - labelCost T (p i)) =
        η i₀ z * max 0 (suppCost T N - labelCost T (p i₀)) := by
      rw [Finset.sum_eq_single i₀]
      · intro j _ hji
        have hj0 : η j z = 0 := by
          by_contra hne
          exact hji (hdisj z j i₀ hne hi₀)
        simp [hj0]
      · intro habs
        exact absurd (Finset.mem_univ i₀) habs
    have hcost_lt : labelCost T (p i₀) < suppCost T N := by
      by_contra hge
      push Not at hge
      have hmax0 : max 0 (suppCost T N - labelCost T (p i₀)) = 0 :=
        max_eq_left (by linarith)
      have heq : smoothCost T N p η z = suppCost T N := by
        unfold smoothCost
        rw [hsum, hmax0, mul_zero, sub_zero]
      linarith
    refine ⟨i₀, hpos, ?_⟩
    have hmax : max 0 (suppCost T N - labelCost T (p i₀)) =
        suppCost T N - labelCost T (p i₀) := max_eq_right (by linarith)
    have hle : labelCost T (p i₀) ≤ smoothCost T N p η z := by
      unfold smoothCost
      rw [hsum, hmax]
      have h1 : η i₀ z * (suppCost T N - labelCost T (p i₀)) ≤
          1 * (suppCost T N - labelCost T (p i₀)) :=
        mul_le_mul_of_nonneg_right (hη1 i₀ z) (by linarith)
      linarith
    have hlog : -Real.log (p i₀ / 2) = Real.log (2 / p i₀) := by
      rw [← Real.log_inv, inv_div]
    rw [hlog]

    unfold labelCost at hle
    rw [mul_comm T]
    exact (div_le_iff₀ hT).mp hle
  · right
    push Not at hlt
    have hlog : -Real.log (1 / (2 * (N : ℝ))) = Real.log (2 * (N : ℝ)) := by
      rw [one_div, Real.log_inv, neg_neg]
    rw [hlog]

    unfold suppCost at hlt
    rw [mul_comm T]
    exact (div_le_iff₀ hT).mp hlt

/-- Integral bound of Section 1.1: if compact cores `K i ⊆ A i` have `η i = 1` on `K i`,
    `μ (A i) = p i`, and the omitted mass is at most `1/T`, then
    `∫ a_T dμ ≤ (∑ p_i (-log p_i) + log 2) / T + c_* / T`. -/
theorem smoothCost_integral_bound {ι α : Type*} [Fintype ι] [MeasurableSpace α]
    (μ : Measure α) [IsProbabilityMeasure μ]
    {T : ℝ} {N : ℕ} {p : ι → ℝ} {η : ι → α → ℝ} {K : ι → Set α}
    (hT : 0 < T) (hN : 1 ≤ N)
    (hp0 : ∀ i, 0 < p i) (hp1 : ∀ i, p i ≤ 1) (hpsum : ∑ i, p i = 1)
    (hη0 : ∀ i z, 0 ≤ η i z) (_hη1 : ∀ i z, η i z ≤ 1)
    (hdisj : ∀ z i j, η i z ≠ 0 → η j z ≠ 0 → i = j)
    (hKmeas : ∀ i, MeasurableSet (K i))
    (hKdisj : Pairwise (fun i j => Disjoint (K i) (K j)))
    (hKcore : ∀ i z, z ∈ K i → η i z = 1)
    (hKmass : ∀ i, (μ (K i)).toReal ≤ p i)
    (homit : (μ (Set.univ \ ⋃ i, K i)).toReal ≤ 1 / T)
    (hint : Integrable (smoothCost T N p η) μ) :
    ∫ z, smoothCost T N p η z ∂μ ≤
      ((∑ i : ι, p i * (-Real.log (p i))) + Real.log 2) / T + suppCost T N / T := by
  let U : Set α := ⋃ i, K i
  have hUmeas : MeasurableSet U := MeasurableSet.iUnion hKmeas
  have hcompl_meas : MeasurableSet (Set.univ \ U) := MeasurableSet.univ.diff hUmeas
  have hsplit : ∫ z, smoothCost T N p η z ∂μ =
      (∫ z in U, smoothCost T N p η z ∂μ) + (∫ z in Set.univ \ U, smoothCost T N p η z ∂μ) := by
    have hunion : U ∪ (Set.univ \ U) = Set.univ := Set.union_sdiff_self.trans (by simp)
    have hdisjU : Disjoint U (Set.univ \ U) := disjoint_sdiff_self_right
    conv_lhs => rw [← setIntegral_univ, ← hunion]
    exact setIntegral_union hdisjU hcompl_meas hint.integrableOn hint.integrableOn
  rw [hsplit]
  have hU_int : ∫ z in U, smoothCost T N p η z ∂μ =
      ∑ i : ι, ∫ z in K i, smoothCost T N p η z ∂μ := by
    exact integral_iUnion_fintype hKmeas hKdisj (fun _ => hint.integrableOn)
  have hKi_bound : ∀ i : ι,
      ∫ z in K i, smoothCost T N p η z ∂μ ≤ p i * labelCost T (p i) := by
    intro i
    have hpoint : ∀ z ∈ K i, smoothCost T N p η z ≤ labelCost T (p i) := by
      intro z hz
      have h1 : η i z = 1 := hKcore i z hz
      have hsum : ∑ j : ι, η j z * max 0 (suppCost T N - labelCost T (p j)) =
          1 * max 0 (suppCost T N - labelCost T (p i)) := by
        rw [Finset.sum_eq_single i]
        · rw [h1]
        · intro j _ hji
          have hj0 : η j z = 0 := by
            by_contra hne
            have hi1 : η i z ≠ 0 := by linarith
            exact hji (hdisj z j i hne hi1)
          simp [hj0]
        · intro habs
          exact absurd (Finset.mem_univ i) habs
      unfold smoothCost
      rw [hsum, one_mul]
      have hle := le_max_right (0 : ℝ) (suppCost T N - labelCost T (p i))
      linarith
    have hle1 : ∫ z in K i, smoothCost T N p η z ∂μ ≤
        ∫ _ in K i, labelCost T (p i) ∂μ := by
      apply setIntegral_mono_on hint.integrableOn (integrableOn_const (hs := measure_ne_top μ _))
        (hKmeas i) hpoint
    rw [setIntegral_const, smul_eq_mul] at hle1
    have hlc : 0 ≤ labelCost T (p i) := labelCost_nonneg hT (hp0 i) (hp1 i)
    have hreal : μ.real (K i) ≤ p i := by
      simpa [Measure.real] using hKmass i
    exact hle1.trans (mul_le_mul_of_nonneg_right hreal hlc)
  have homit_bound : ∫ z in Set.univ \ U, smoothCost T N p η z ∂μ ≤ suppCost T N / T := by
    have hle1 : ∫ z in Set.univ \ U, smoothCost T N p η z ∂μ ≤
        ∫ _ in Set.univ \ U, suppCost T N ∂μ := by
      apply setIntegral_mono_on hint.integrableOn (integrableOn_const (hs := measure_ne_top μ _))
        hcompl_meas (fun z _ => smoothCost_le_suppCost hη0 z)
    rw [setIntegral_const, smul_eq_mul] at hle1
    have hsc : 0 ≤ suppCost T N := suppCost_nonneg hT hN
    have hreal : μ.real (Set.univ \ U) ≤ 1 / T := by
      simpa [Measure.real] using homit
    calc ∫ z in Set.univ \ U, smoothCost T N p η z ∂μ
        ≤ μ.real (Set.univ \ U) * suppCost T N := hle1
      _ ≤ (1 / T) * suppCost T N := mul_le_mul_of_nonneg_right hreal hsc
      _ = suppCost T N / T := by ring
  have hsum_id : ∑ i : ι, p i * labelCost T (p i) =
      ((∑ i : ι, p i * (-Real.log (p i))) + Real.log 2) / T := by
    have hterm : ∀ i : ι,
        p i * labelCost T (p i) = (p i * (-Real.log (p i)) + p i * Real.log 2) / T := by
      intro i
      unfold labelCost
      rw [Real.log_div (by norm_num) (ne_of_gt (hp0 i))]
      ring
    simp_rw [hterm, ← Finset.sum_div, Finset.sum_add_distrib, ← Finset.sum_mul, hpsum, one_mul]
  rw [hU_int]
  have hU_sum : ∑ i : ι, ∫ z in K i, smoothCost T N p η z ∂μ ≤
      ∑ i : ι, p i * labelCost T (p i) := Finset.sum_le_sum fun i _ => hKi_bound i
  linarith [hU_sum, homit_bound, hsum_id]


/-- Any finite collection of label strings with total probability at most `1` and
    individual coding cost `-log(prob w) ≤ B` has cardinality at most `exp B`. -/
theorem kraft_string_count {W : Type*} [Fintype W] (prob : W → ℝ) (S : Finset W) (B : ℝ)
    (hnonneg : ∀ w, 0 ≤ prob w)
    (hsum : ∑ w : W, prob w ≤ 1)
    (hpos : ∀ w ∈ S, 0 < prob w)
    (hcost : ∀ w ∈ S, -Real.log (prob w) ≤ B) :
    (S.card : ℝ) ≤ Real.exp B := by
  have hexp : ∀ w ∈ S, Real.exp (-B) ≤ prob w := by
    intro w hw
    have h1 : -B ≤ Real.log (prob w) := by linarith [hcost w hw]
    calc Real.exp (-B) ≤ Real.exp (Real.log (prob w)) := Real.exp_le_exp.mpr h1
      _ = prob w := Real.exp_log (hpos w hw)
  have hS_le : (S.card : ℝ) * Real.exp (-B) ≤ ∑ w ∈ S, prob w := by
    calc (S.card : ℝ) * Real.exp (-B) = ∑ _w ∈ S, Real.exp (-B) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ w ∈ S, prob w := Finset.sum_le_sum hexp
  have hS_sub : ∑ w ∈ S, prob w ≤ ∑ w : W, prob w :=
    Finset.sum_le_univ_sum_of_nonneg hnonneg
  have hmul : (S.card : ℝ) * Real.exp (-B) ≤ 1 := hS_le.trans (hS_sub.trans hsum)
  have hpos_exp : 0 < Real.exp B := Real.exp_pos B
  calc (S.card : ℝ) = (S.card : ℝ) * Real.exp (-B) * Real.exp B := by
        rw [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
    _ ≤ 1 * Real.exp B := mul_le_mul_of_nonneg_right hmul (le_of_lt hpos_exp)
    _ = Real.exp B := one_mul _

/-- Product probability over `m` blocks sums to at most `1`, bounding the number of
    low-cost block label strings by `exp B`. -/
theorem block_product_kraft_count {ι : Type*} [Fintype ι] {m : ℕ}
    (p : Fin m → ι → ℝ) (S : Finset (Fin m → ι)) (B : ℝ)
    (hnonneg : ∀ k i, 0 ≤ p k i)
    (hsum1 : ∀ k, ∑ i : ι, p k i ≤ 1)
    (hpos : ∀ w ∈ S, ∀ k, 0 < p k (w k))
    (hcost : ∀ w ∈ S, ∑ k : Fin m, -Real.log (p k (w k)) ≤ B) :
    (S.card : ℝ) ≤ Real.exp B := by
  let prob : (Fin m → ι) → ℝ := fun w => ∏ k : Fin m, p k (w k)
  apply kraft_string_count prob S B
  · intro w
    exact Finset.prod_nonneg fun k _ => hnonneg k (w k)
  · have hprod : ∑ w : Fin m → ι, ∏ k : Fin m, p k (w k) =
        ∏ k : Fin m, ∑ i : ι, p k i := (Fintype.prod_sum p).symm
    rw [show ∑ w : Fin m → ι, prob w = ∑ w : Fin m → ι, ∏ k : Fin m, p k (w k) from rfl, hprod]
    have hle1 : ∀ (s : Finset (Fin m)), ∏ k ∈ s, (∑ i : ι, p k i) ≤ 1 := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp
      | insert k s hk ih =>
        rw [Finset.prod_insert hk]
        have hk0 : 0 ≤ ∑ i : ι, p k i := Finset.sum_nonneg fun i _ => hnonneg k i
        have hs0 : 0 ≤ ∏ j ∈ s, ∑ i : ι, p j i :=
          Finset.prod_nonneg fun j _ => Finset.sum_nonneg fun i _ => hnonneg j i
        calc (∑ i : ι, p k i) * ∏ j ∈ s, ∑ i : ι, p j i
            ≤ 1 * 1 := mul_le_mul (hsum1 k) ih hs0 (by norm_num)
          _ = 1 := one_mul 1
    exact hle1 Finset.univ
  · intro w hw
    exact Finset.prod_pos fun k _ => hpos w hw k
  · intro w hw
    have hlog : Real.log (prob w) = ∑ k : Fin m, Real.log (p k (w k)) :=
      Real.log_prod fun k _ => ne_of_gt (hpos w hw k)
    rw [hlog, ← Finset.sum_neg_distrib]
    exact hcost w hw

/-- Discrete block-sum vs integrated cost comparison (Section 1.1):
    summing `T a_j` over blocks `j ∈ [j0, j1]` covering `[uL, vL]` differs from
    `L (F_h(v) - F_h(u))` by at most `2 T M_a` (two boundary blocks). -/
theorem block_cost_vs_integral {a : ℤ → ℝ} {T M_a : ℝ} {j0 j1 : ℤ}
    (hT : 0 < T) (hj : j0 ≤ j1)
    (ha0 : ∀ j, 0 ≤ a j) (haM : ∀ j, a j ≤ M_a)
    {frac0 frac1 : ℝ} (hf0 : 0 ≤ frac0 ∧ frac0 ≤ 1) (hf1 : 0 ≤ frac1 ∧ frac1 ≤ 1) :
    T * (∑ j ∈ Finset.Icc j0 j1, a j) ≤
      T * (∑ j ∈ Finset.Ioo j0 j1, a j + frac0 * a j0 + frac1 * a j1) + 2 * T * M_a := by
  have hM0 : 0 ≤ M_a := (ha0 j0).trans (haM j0)
  have hsub : ∑ j ∈ Finset.Icc j0 j1, a j ≤
      ∑ j ∈ Finset.Ioo j0 j1, a j + a j0 + a j1 := by
    by_cases heq : j0 = j1
    · subst heq
      simp only [Finset.Icc_self, Finset.sum_singleton, Finset.Ioo_self, Finset.sum_empty, zero_add]
      linarith [ha0 j0]
    · have hlt : j0 < j1 := lt_of_le_of_ne hj heq
      have hdecomp : Finset.Icc j0 j1 = insert j0 (insert j1 (Finset.Ioo j0 j1)) := by
        ext x
        simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_Ioo]
        omega
      have hj0_not : j0 ∉ insert j1 (Finset.Ioo j0 j1) := by
        simp only [Finset.mem_insert, Finset.mem_Ioo]
        omega
      have hj1_not : j1 ∉ Finset.Ioo j0 j1 := by
        simp only [Finset.mem_Ioo]
        omega
      rw [hdecomp, Finset.sum_insert hj0_not, Finset.sum_insert hj1_not]
      linarith
  have htail0 : a j0 ≤ frac0 * a j0 + M_a := by nlinarith [ha0 j0, haM j0, hf0.1]
  have htail1 : a j1 ≤ frac1 * a j1 + M_a := by nlinarith [ha0 j1, haM j1, hf1.1]
  nlinarith [hT, hsub, htail0, htail1]


/-- From the hyperbolic law of sines `sinh(d/2) = sinh(t) * sin(α/2)`, bounded
    distance `d` at time `t ≥ 1` forces angular separation `sin(α/2) ≤ 2 exp(d/2 - t)`. -/
theorem hyperbolic_ray_angle_decay {d t α : ℝ}
    (ht : 1 ≤ t) (hsep : Real.sinh (d / 2) = Real.sinh t * Real.sin (α / 2))
    (hsin : 0 ≤ Real.sin (α / 2)) :
    Real.sin (α / 2) ≤ 2 * Real.exp (d / 2 - t) := by
  have hsinh_lb : Real.exp t / 4 ≤ Real.sinh t := by
    rw [Real.sinh_eq]
    have h1 : Real.exp (-t) ≤ Real.exp t / 2 := by
      have h2t : Real.log 2 ≤ 2 * t := by
        have hlog2 : Real.log 2 < 1 := by
          have : (2 : ℝ) < Real.exp 1 := by
            have := Real.add_one_lt_exp (by norm_num : (1 : ℝ) ≠ 0)
            linarith
          exact (Real.log_lt_iff_lt_exp (by norm_num)).mpr this
        linarith
      have hmul : 2 * Real.exp (-t) ≤ Real.exp t := by
        have hpos : 0 < Real.exp t := Real.exp_pos t
        rw [Real.exp_neg]
        have h2 : (2 : ℝ) ≤ Real.exp (2 * t) := by
          calc (2 : ℝ) = Real.exp (Real.log 2) := (Real.exp_log (by norm_num)).symm
            _ ≤ Real.exp (2 * t) := Real.exp_le_exp.mpr h2t
        have hsq : Real.exp (2 * t) = Real.exp t * Real.exp t := by
          rw [two_mul, Real.exp_add]
        rw [hsq] at h2
        calc 2 * (Real.exp t)⁻¹ ≤ (Real.exp t * Real.exp t) * (Real.exp t)⁻¹ :=
              mul_le_mul_of_nonneg_right h2 (inv_nonneg.mpr (le_of_lt hpos))
          _ = Real.exp t := by field_simp
      linarith
    linarith
  have hsinh_ub : Real.sinh (d / 2) ≤ Real.exp (d / 2) / 2 := by
    rw [Real.sinh_eq]
    have hneg : 0 < Real.exp (-(d / 2)) := Real.exp_pos _
    linarith
  have hmul : (Real.exp t / 4) * Real.sin (α / 2) ≤ Real.exp (d / 2) / 2 := by
    calc (Real.exp t / 4) * Real.sin (α / 2)
        ≤ Real.sinh t * Real.sin (α / 2) := mul_le_mul_of_nonneg_right hsinh_lb hsin
      _ = Real.sinh (d / 2) := hsep.symm
      _ ≤ Real.exp (d / 2) / 2 := hsinh_ub
  have hexpt : 0 < Real.exp t := Real.exp_pos t
  rw [Real.exp_sub]
  have h4 : Real.exp t * Real.sin (α / 2) ≤ 2 * Real.exp (d / 2) := by linarith
  have h5 : Real.sin (α / 2) * Real.exp t ≤ 2 * Real.exp (d / 2) := by linarith
  calc Real.sin (α / 2) = (Real.sin (α / 2) * Real.exp t) / Real.exp t := by field_simp
    _ ≤ (2 * Real.exp (d / 2)) / Real.exp t := div_le_div_of_nonneg_right h5 (le_of_lt hexpt)
    _ = 2 * (Real.exp (d / 2) / Real.exp t) := by ring

/-- Exact square-root identity of Section 1.2: `|√x - 1| = |x - 1| / (√x + 1)`. -/
theorem sqrt_sub_one_abs {x : ℝ} (hx : 0 ≤ x) :
    |Real.sqrt x - 1| = |x - 1| / (Real.sqrt x + 1) := by
  have hpos : 0 < Real.sqrt x + 1 := by positivity
  have hsq : (Real.sqrt x - 1) * (Real.sqrt x + 1) = x - 1 := by
    have := Real.mul_self_sqrt hx
    nlinarith
  rw [eq_div_iff (ne_of_gt hpos)]
  rw [← abs_of_pos hpos, ← abs_mul, hsq]

theorem sqrt_sub_one_abs_le {x : ℝ} (hx : 0 ≤ x) :
    |Real.sqrt x - 1| ≤ |x - 1| := by
  rw [sqrt_sub_one_abs hx]
  have hge1 : 1 ≤ Real.sqrt x + 1 := by linarith [Real.sqrt_nonneg x]
  exact div_le_self (abs_nonneg _) hge1

/-- Unitary Duhamel quasimode estimate (Section 1.2):
    if `t ↦ w(t)` is differentiable with `w'(t) = (-i/h) * r(t)` and `‖r(t)‖ ≤ R`,
    then `‖w(t) - w(0)‖ ≤ (|t| / h) * R`. In particular, for `w(t) = e^{it/h} U(t) u`,
    `‖U(t) u - e^{-it/h} u‖ ≤ (|t| / h) ‖(P_h - 1) u‖`. -/
theorem quasimode_propagation_bound {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]
    {U : ℝ → H} {r : ℝ → H} {h R : ℝ} (hh : 0 < h) (_hR : 0 ≤ R)
    (hderiv : ∀ t : ℝ, HasDerivAt (fun s : ℝ => Complex.exp (Complex.I * (s : ℂ) / (h : ℂ)) • U s)
      ((-(Complex.I / (h : ℂ))) • r t) t)
    (hr : ∀ t : ℝ, ‖r t‖ ≤ R) (t : ℝ) :
    ‖U t - Complex.exp (-(Complex.I * (t : ℂ) / (h : ℂ))) • U 0‖ ≤ (|t| / h) * R := by
  let f : ℝ → H := fun s => Complex.exp (Complex.I * (s : ℂ) / (h : ℂ)) • U s
  have hnorm_deriv : ∀ s ∈ Set.univ, ‖(-(Complex.I / (h : ℂ))) • r s‖ ≤ R / h := by
    intro s _
    rw [norm_smul, norm_neg, norm_div, Complex.norm_I, Complex.norm_real, Real.norm_of_nonneg (le_of_lt hh)]
    calc (1 / h) * ‖r s‖ ≤ (1 / h) * R := mul_le_mul_of_nonneg_left (hr s) (by positivity)
      _ = R / h := by ring
  have hmv := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f := f)
    (f' := fun s => (-(Complex.I / (h : ℂ))) • r s)
    (fun s _ => (hderiv s).hasDerivWithinAt) hnorm_deriv convex_univ (Set.mem_univ 0) (Set.mem_univ t)
  have hf0 : f 0 = U 0 := by simp [f]
  have hft : ‖f t - f 0‖ = ‖U t - Complex.exp (-(Complex.I * (t : ℂ) / (h : ℂ))) • U 0‖ := by
    rw [hf0]
    let z : ℂ := Complex.exp (Complex.I * (t : ℂ) / (h : ℂ))
    have hz_norm : ‖z‖ = 1 := by
      have harg : Complex.I * (t : ℂ) / (h : ℂ) = ((t / h : ℝ) : ℂ) * Complex.I := by
        push_cast; ring
      rw [show z = Complex.exp (((t / h : ℝ) : ℂ) * Complex.I) by simp [z, harg]]
      exact Complex.norm_exp_ofReal_mul_I (t / h)
    have hfactor : f t - U 0 = z • (U t - Complex.exp (-(Complex.I * (t : ℂ) / (h : ℂ))) • U 0) := by
      simp only [f, z, smul_sub, smul_smul, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero, one_smul]
    rw [hfactor, norm_smul, hz_norm, one_mul]
  rw [← hft]
  calc ‖f t - f 0‖ ≤ (R / h) * ‖t - 0‖ := hmv
    _ = (|t| / h) * R := by rw [sub_zero, Real.norm_eq_abs]; ring

end Gap
