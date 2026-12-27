module
public import Mathlib.Tactic
public import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
@[expose] public noncomputable section
namespace Gap
open RealInnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Tangential compression with a = squared length of the normal component.
The scalar w/(‖u‖²+a)² has been removed. -/
def block (u : E) (a : ℝ) (x : E) := (2*⟪u,x⟫) • u - (⟪u,u⟫ + a) • x

theorem block_along (u : E) (a : ℝ) :
    block u a u = (⟪u,u⟫-a) • u := by unfold block; module

theorem block_across (u x : E) (a : ℝ) (h : ⟪u,x⟫ = 0) :
    block u a x = (-(⟪u,u⟫+a)) • x := by rw [block,h,mul_zero,zero_smul,zero_sub,neg_smul]

theorem compression_energy (u x : E) (a : ℝ) :
    ‖block u a x‖^2 = (‖u‖^2+a)^2 * ‖x‖^2 - 4*a*⟪u,x⟫^2 := by
  rw [← real_inner_self_eq_norm_sq]
  simp only [block,inner_sub_left,inner_sub_right,real_inner_smul_left,real_inner_smul_right,
    real_inner_self_eq_norm_sq,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs]
  rw [real_inner_comm u x]
  ring

theorem compression_lower (u x : E) {a : ℝ} (ha : 0 ≤ a) :
    |‖u‖^2-a| * ‖x‖ ≤ ‖block u a x‖ := by
  have cs : ⟪u,x⟫^2 ≤ ‖u‖^2 * ‖x‖^2 := by
    rw [← sq_abs, ← mul_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm u x) 2
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [compression_energy,mul_pow,sq_abs]
  nlinarith [mul_le_mul_of_nonneg_left cs ha]

/-- Inverse stereographic chart as a vector and a last coordinate. -/
def sphere (x : E) : E × ℝ :=
  ((2/(1+‖x‖^2)) • x, (‖x‖^2-1)/(1+‖x‖^2))

theorem on_sphere (x : E) : ‖(sphere x).1‖^2 + (sphere x).2^2 = 1 := by
  simp only [sphere,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs]
  field_simp
  ring

theorem chord (x y : E) :
    ‖(sphere x).1 - (sphere y).1‖^2 + ((sphere x).2-(sphere y).2)^2 =
      4*‖x-y‖^2/((1+‖x‖^2)*(1+‖y‖^2)) := by
  simp only [sphere,norm_sub_sq_real,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs,
    real_inner_smul_left,real_inner_smul_right]
  field_simp
  ring

theorem phase_chart (x y : E) (hxy : x ≠ y) :
    Real.log (‖(sphere x).1 - (sphere y).1‖^2 + ((sphere x).2-(sphere y).2)^2) =
      Real.log 4 + 2*Real.log ‖x-y‖ - (Real.log (1+‖x‖^2) + Real.log (1+‖y‖^2)) := by
  have h : 0 < ‖x-y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hxy)
  rw [chord,Real.log_div (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
    Real.log_pow]
  norm_num

end Gap
