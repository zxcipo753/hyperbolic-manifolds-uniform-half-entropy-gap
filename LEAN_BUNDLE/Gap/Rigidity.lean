module
public import Gap.Tangent
public import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
@[expose] public noncomputable section
namespace Gap
open RealInnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The skew commutator applied to the pivot. -/
def comm (D : E →ₗ[ℝ] E) (e : E) : E →ₗ[ℝ] E where
  toFun u := D u - ⟪u,e⟫ • D e - ⟪e,D e⟫ • u + ⟪u,D e⟫ • e
  map_add' x y := by simp only [map_add,inner_add_left,add_smul,smul_add]; abel
  map_smul' r x := by simp only [map_smul,real_inner_smul_left,RingHom.id_apply]; module

theorem comm_factor (D : E →ₗ[ℝ] E) {e : E} (he : ⟪e,e⟫ = 1) (u : E) :
    (D (refl u (refl e e)) - refl u (refl e (D e))) -
      (D (refl e (refl u e)) - refl e (refl u (D e))) =
      (4*⟪u,e⟫) • comm D e u := by
  rw [sub_sub_sub_comm, ← map_sub, skew, skew,he,one_smul,map_smul,map_sub,map_smul]
  change _ = _ • (D u - ⟪u,e⟫ • D e - ⟪e,D e⟫ • u + ⟪u,D e⟫ • e)
  module

/-- Test a linear map on one unit eigenvector. The two commutator
terms cancel exactly in the Rayleigh quotient, without a perpendicularity assumption. -/
theorem rayleigh_comm (D : E →ₗ[ℝ] E) (e x : E)
    (hx : ‖x‖ = 1) (eigen : ℝ) (heigen : D x = eigen • x) :
    |eigen - ⟪e,D e⟫| ≤ ‖comm D e x‖ := by
  have hi : ⟪comm D e x,x⟫ = eigen - ⟪e,D e⟫ := by
    change ⟪D x - ⟪x,e⟫ • D e - ⟪e,D e⟫ • x + ⟪x,D e⟫ • e,x⟫ = _
    simp only [inner_add_left,inner_sub_left,real_inner_smul_left,real_inner_self_eq_norm_sq,
      hx,heigen]
    rw [real_inner_comm x e,real_inner_comm x (D e)]
    ring
  rw [← hi]
  simpa [hx] using abs_real_inner_le_norm (comm D e x) x

variable {ι : Type*} [Fintype ι]

/-- Quantitative form of the skew step in (21). M bounds the coordinate
one-norm of just two witnesses, one on each side of the projection. -/
theorem leakage (D : E →ₗ[ℝ] E) {e : E} (he : ⟪e,e⟫ = 1)
    (b : Module.Basis ι ℝ E) {x y : E} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1)
    (hDx : D x = x) (hDy : D y = 0) {M η κ : ℝ} (hk : 0 < κ)
    (cap : ∀ i, κ ≤ ⟪b i,e⟫)
    (cx : ∑ i, |b.repr x i| ≤ M) (cy : ∑ i, |b.repr y i| ≤ M)
    (forward : ∀ i, ‖D (refl (b i) (refl e e)) - refl (b i) (refl e (D e))‖ ≤ η)
    (backward : ∀ i, ‖D (refl e (refl (b i) e)) - refl e (refl (b i) (D e))‖ ≤ η) :
    κ ≤ M*η := by
  have single (i : ι) : 2*κ*‖comm D e (b i)‖ ≤ η := by
    have h := (norm_sub_le _ _).trans (add_le_add (forward i) (backward i))
    rw [comm_factor D he, norm_smul, Real.norm_of_nonneg (by linarith [cap i] :
      0 ≤ 4*⟪b i,e⟫)] at h
    nlinarith [mul_le_mul_of_nonneg_right (cap i) (norm_nonneg (comm D e (b i)))]
  have hη : 0 ≤ η := by
    by_contra! h
    have empty : IsEmpty ι := ⟨fun i => (not_lt_of_ge ((norm_nonneg _).trans (forward i))) h⟩
    have hz := b.sum_repr x
    simp at hz
    simp [← hz] at hx
  have allv (z : E) (hz : ∑ i, |b.repr z i| ≤ M) :
      2*κ*‖comm D e z‖ ≤ M*η := by
    have repr : comm D e z = ∑ i, b.repr z i • comm D e (b i) := by
      conv_lhs => rw [← b.sum_repr z, map_sum]
      simp only [map_smul]
    rw [repr]
    refine (mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity : 0 ≤ 2*κ)).trans ?_
    rw [Finset.mul_sum]
    refine le_trans ?_ (mul_le_mul_of_nonneg_right hz hη)
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [norm_smul,Real.norm_eq_abs, mul_left_comm]
    exact mul_le_mul_of_nonneg_left (single i) (abs_nonneg _)
  have ha := (mul_le_mul_of_nonneg_left
    (rayleigh_comm D e x hx 1 (by simpa using hDx)) (by positivity : 0 ≤ 2*κ)).trans (allv x cx)
  have hb := (mul_le_mul_of_nonneg_left
    (rayleigh_comm D e y hy 0 (by simpa using hDy)) (by positivity : 0 ≤ 2*κ)).trans (allv y cy)
  have h : 1 ≤ |1-⟪e,D e⟫| + |0-⟪e,D e⟫| := by
    linarith [le_abs_self (1-⟪e,D e⟫),neg_le_abs (0-⟪e,D e⟫)]
  linarith [mul_le_mul_of_nonneg_left h hk.le]

end Gap
