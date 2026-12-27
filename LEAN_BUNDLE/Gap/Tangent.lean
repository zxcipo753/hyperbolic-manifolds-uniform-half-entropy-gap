module
public import Mathlib.Tactic
public import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
@[expose] public noncomputable section
namespace Gap
open RealInnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Householder map with a unit normal. -/
def refl (u : E) : E →ₗ[ℝ] E where
  toFun x := x - (2 * ⟪u,x⟫) • u
  map_add' x y := by simp only [inner_add_right, mul_add, add_smul]; abel
  map_smul' a x := by
    simp only [real_inner_smul_right, RingHom.id_apply, smul_sub, smul_smul]
    rw [mul_left_comm]

theorem refl_apply (u x : E) : refl u x = x - (2 * ⟪u,x⟫) • u := rfl

theorem refl_twice {u : E} (hu : ⟪u,u⟫ = 1) (x : E) : refl u (refl u x) = x := by
  simp only [refl_apply, inner_sub_right, real_inner_smul_right, hu]
  module

theorem refl_symm (u x y : E) : ⟪refl u x,y⟫ = ⟪x,refl u y⟫ := by
  simp only [refl_apply, inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right]
  rw [real_inner_comm u x]
  ring

theorem refl_iso {u : E} (hu : ⟪u,u⟫ = 1) (x : E) : ‖refl u x‖ = ‖x‖ := by
  have h := refl_symm u x (refl u x)
  rw [refl_twice hu, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq] at h
  nlinarith [norm_nonneg x, norm_nonneg (refl u x)]

theorem skew (u e x : E) :
    refl u (refl e x) - refl e (refl u x) =
      (4 * ⟪u,e⟫) • (⟪e,x⟫ • u - ⟪u,x⟫ • e) := by
  simp only [refl_apply, inner_sub_right, real_inner_smul_right]
  rw [real_inner_comm u e]
  module

/-- The adjoint of the ordered, equal-dilation difference in (36). -/
def row (c : ℝ) (u v e : E) : E →ₗ[ℝ] E := c • ((refl e).comp (refl u - refl v))

theorem row_energy (c : ℝ) {u v e : E} (hu : ⟪u,u⟫ = 1) (hv : ⟪v,v⟫ = 1)
    (he : ⟪e,e⟫ = 1) (x : E) :
    ‖row c u v e x‖ ^ 2 = 4*c^2 * ((1-⟪u,v⟫^2)*⟪u,x⟫^2 +
      (⟪v,x⟫-⟪u,v⟫*⟪u,x⟫)^2) := by
  change ‖c • refl e (refl u x - refl v x)‖ ^ 2 = _
  rw [norm_smul, refl_iso he, mul_pow, Real.norm_eq_abs, sq_abs,
    ← real_inner_self_eq_norm_sq]
  simp only [refl_apply, inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right,
    hu, hv]
  rw [real_inner_comm u v, real_inner_comm u x, real_inner_comm v x]
  ring

theorem normal_error (a b : ℝ) {u v e x : E}
    (hu : ⟪u,x⟫ = 0) (hv : ⟪v,x⟫ = 0) (he : ⟪e,x⟫ = 0) :
    a • refl u (refl e x) - b • refl v (refl e x) = (a-b) • x := by
  simp [refl_apply, he, hu, hv, sub_smul]

variable {ι : Type*} [Fintype ι]

def joint (c : ℝ) (u : ι → E) (v e : E) : (ι → E) →ₗ[ℝ] E where
  toFun z := ∑ i, c • (refl (u i) (refl e (z i)) - refl v (refl e (z i)))
  map_add' z w := by
    simp only [Pi.add_apply, map_add, add_sub_add_comm, smul_add, Finset.sum_add_distrib]
  map_smul' a z := by
    simp only [Pi.smul_apply, map_smul, ← smul_sub, RingHom.id_apply, Finset.smul_sum]
    exact Finset.sum_congr rfl fun i _ => smul_comm _ _ _

theorem joint_pairing (c : ℝ) (u : ι → E) (v e : E) (z : ι → E) (x : E) :
    ⟪joint c u v e z,x⟫ = ∑ i, ⟪z i,row c (u i) v e x⟫ := by
  change ⟪∑ i, c • (refl (u i) (refl e (z i)) - refl v (refl e (z i))),x⟫ = _
  rw [sum_inner]
  refine Finset.sum_congr rfl fun i _ => ?_
  change _ = ⟪z i,c • refl e (refl (u i) x - refl v x)⟫
  rw [real_inner_smul_left, real_inner_smul_right, inner_sub_left, refl_symm, refl_symm v,
    ← inner_sub_right, refl_symm]

/-- Joint lower frame estimate. The cap need not be orthogonal. -/
theorem joint_bound (c : ℝ) {u : ι → E} {v e : E} (hu : ∀ i, ⟪u i,u i⟫ = 1)
    (hv : ⟪v,v⟫ = 1) (he : ⟪e,e⟫ = 1) {s : ℝ} (hs : ∀ i, s ≤ 1-⟪u i,v⟫^2)
    (x : E) :
    4*c^2*s * (∑ i, ⟪u i,x⟫^2) ≤ ∑ i, ‖row c (u i) v e x‖^2 := by
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [row_energy c (hu i) hv he, mul_assoc]
  exact mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_right (hs i)
    (sq_nonneg _)).trans (le_add_of_nonneg_right (sq_nonneg _))) (by positivity)

/-- Full range for k-1 independent inputs, k ≥ 2. -/
theorem joint_onto [FiniteDimensional ℝ E] [Nonempty ι] (b : Module.Basis (Option ι) ℝ E)
    (hb : ∀ i, ⟪b i,b i⟫ = 1) {e : E} (he : ⟪e,e⟫ = 1) {c : ℝ} (hc : c ≠ 0)
    (hs : ∀ i, ⟪b (some i),b none⟫^2 < 1) :
    Function.Surjective (joint c (fun i => b (some i)) (b none) e) := by
  rw [← LinearMap.range_eq_top, ← Submodule.orthogonal_eq_bot_iff]
  apply eq_bot_iff.mpr
  intro x hx
  let u := fun i => b (some i)
  let z := fun i => row c (u i) (b none) e x
  have h := (Submodule.mem_orthogonal _ _).mp hx _ ⟨z,rfl⟩
  rw [joint_pairing] at h
  change ∑ i, ⟪z i,z i⟫ = 0 at h
  simp only [real_inner_self_eq_norm_sq] at h
  have hp (i : ι) : ⟪b (some i),x⟫ = 0 ∧ ⟪b none,x⟫ = 0 := by
    have hi := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => sq_nonneg ‖z i‖)).mp h i
      (Finset.mem_univ i)
    dsimp [z, u] at hi
    rw [row_energy c (hb _) (hb _) he] at hi
    have hh := (mul_eq_zero.mp hi).resolve_left (by positivity)
    have hpos := sub_pos.mpr (hs i)
    have hu : ⟪b (some i),x⟫ = 0 := by
      by_contra hn
      exact (ne_of_gt (add_pos_of_pos_of_nonneg (mul_pos hpos (sq_pos_of_ne_zero hn))
        (sq_nonneg _))) hh
    simp [hu] at hh
    exact ⟨hu,hh⟩
  have hall (j : Option ι) : ⟪b j,x⟫ = 0 := by
    cases j with
    | none => exact (hp (Classical.arbitrary ι)).2
    | some i => exact (hp i).1
  change x = 0
  apply (inner_self_eq_zero (𝕜 := ℝ)).mp
  calc ⟪x,x⟫ = ⟪∑ j, b.repr x j • b j,x⟫ := by rw [b.sum_repr]
       _ = 0 := by rw [sum_inner]; simp only [real_inner_smul_left, hall, mul_zero, Finset.sum_const_zero]

/-- A unit basis alone suffices. No separation or invertibility premise
on the differences is required. -/
theorem basis_onto [FiniteDimensional ℝ E] [Nonempty ι] (b : Module.Basis (Option ι) ℝ E)
    (hb : ∀ i, ⟪b i,b i⟫ = 1) {e : E} (he : ⟪e,e⟫ = 1) {c : ℝ} (hc : c ≠ 0) :
    Function.Surjective (joint c (fun i => b (some i)) (b none) e) := by
  classical
  apply joint_onto b hb he hc
  intro i
  let r := ⟪b (some i),b none⟫
  let z := b (some i) - r • b none
  have hn : z ≠ 0 := by
    intro hz
    have hz' := congrArg (fun v => b.repr v (some i)) hz
    simp [z] at hz'
  have h : 0 < ⟪z,z⟫ := by
    rw [real_inner_self_eq_norm_sq]
    exact sq_pos_of_pos (norm_pos_iff.mpr hn)
  simp only [z,inner_sub_left,inner_sub_right,real_inner_smul_left,real_inner_smul_right,hb] at h
  rw [real_inner_comm (b (some i)) (b none)] at h
  unfold r at h
  linarith

end Gap
