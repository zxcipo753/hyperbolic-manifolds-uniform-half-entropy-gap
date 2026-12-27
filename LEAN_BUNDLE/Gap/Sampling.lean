module
public import Mathlib.Tactic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Function.L2Space
@[expose] public section
namespace Gap
open Set Filter Topology

open Finset ComplexConjugate MeasureTheory
variable {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [Fintype ι]

/-- A cutoff can be included in μ. The summands include the coefficients.
The only oscillatory input here is a row bound for integrated correlations. -/
theorem cutoff_moment (F : ι → Ω → ℂ) {B : ℝ}
    (hi : ∀ i j, Integrable (fun t => F i t * conj (F j t)) μ)
    (hrow : ∀ i, ∑ j, ‖∫ t, F i t * conj (F j t) ∂μ‖ ≤ B) :
    (∫ t, ‖∑ i, F i t‖^2 ∂μ) ≤ Fintype.card ι * B := by
  have expand (t : Ω) : (↑(‖∑ i, F i t‖^2) : ℂ) = ∑ i, ∑ j, F i t * conj (F j t) := by
    rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj, map_sum, sum_mul_sum]
  have pos : 0 ≤ ∫ t, ‖∑ i, F i t‖^2 ∂μ := integral_nonneg fun _ => sq_nonneg _
  calc
    _ = ‖(↑(∫ t, ‖∑ i, F i t‖^2 ∂μ) : ℂ)‖ := by rw [Complex.norm_real,Real.norm_of_nonneg pos]
    _ = ‖∑ i, ∑ j, ∫ t, F i t * conj (F j t) ∂μ‖ := by
      rw [← integral_complex_ofReal]
      simp_rw [expand]
      rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ => hi i j))]
      simp_rw [show ∀ i, (∫ t, ∑ j, F i t * conj (F j t) ∂μ) =
        ∑ j, ∫ t, F i t * conj (F j t) ∂μ from
          fun i => integral_finsetSum _ (fun j _ => hi i j)]
    _ ≤ ∑ _i : ι, B := (norm_sum_le _ _).trans (sum_le_sum fun i _ =>
      (norm_sum_le _ _).trans (hrow i))
    _ = _ := by rw [sum_const,card_univ,nsmul_eq_mul]

theorem averaged_bound (F : ι → Ω → ℂ) (w : Ω → ℂ) {B A M : ℝ}
    (hi : ∀ i j, Integrable (fun t => F i t * conj (F j t)) μ)
    (hrow : ∀ i, ∑ j, ‖∫ t, F i t * conj (F j t) ∂μ‖ ≤ B)
    (hw : Integrable w μ) (hM : 0 ≤ M) (hm : ∀ᵐ t ∂μ, ‖w t‖ ≤ M)
    (hA : ∫ t, ‖w t‖ ∂μ ≤ A) (hf : MemLp (fun t => ∑ i, F i t) 2 μ) :
    ‖∫ t, w t * (∑ i, F i t) ∂μ‖ ≤
      Real.sqrt (M*A) * Real.sqrt (Fintype.card ι * B) := by
  have hle : (fun t => ‖w t‖^2) ≤ᵐ[μ] (fun t => M * ‖w t‖) := by
    filter_upwards [hm] with t ht
    rw [sq]; exact mul_le_mul_of_nonneg_right ht (norm_nonneg _)
  have hiw : Integrable (fun t => ‖w t‖^2) μ :=
    (hw.norm.const_mul M).mono' (hw.norm.aestronglyMeasurable.pow 2) (by
      filter_upwards [hle] with t ht
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact ht)
  have hww := (memLp_two_iff_integrable_sq hw.norm.aestronglyMeasurable).mpr hiw
  have cs := integral_mul_le_Lp_mul_Lq_of_nonneg Real.HolderConjugate.two_two
    (Eventually.of_forall fun t => norm_nonneg (w t))
    (Eventually.of_forall fun t => norm_nonneg (∑ i, F i t))
    (by simpa using hww) (by simpa using hf.norm) (μ := μ)
  simp only [Real.rpow_two, ← Real.sqrt_eq_rpow] at cs
  have hmass := integral_mono_ae hiw (hw.norm.const_mul M) hle
  rw [integral_const_mul] at hmass
  refine (norm_integral_le_integral_norm _).trans ?_
  simp only [norm_mul]
  exact cs.trans (mul_le_mul (Real.sqrt_le_sqrt
    (hmass.trans (mul_le_mul_of_nonneg_left hA hM)))
    (Real.sqrt_le_sqrt (cutoff_moment F hi hrow)) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))

end Gap
