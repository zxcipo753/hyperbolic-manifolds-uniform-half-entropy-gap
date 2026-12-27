module
public import Mathlib.Tactic
public import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
@[expose] public noncomputable section
namespace Gap
open RealInnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def mirror (v : E) : E →ₗ[ℝ] E where
  toFun x := x - (2 * ⟪v,x⟫ / ⟪v,v⟫) • v
  map_add' x y := by simp only [inner_add_right, mul_add, add_div, add_smul]; abel
  map_smul' a x := by
    simp only [real_inner_smul_right, RingHom.id_apply, smul_sub, smul_smul]
    rw [mul_left_comm, mul_div_assoc]

theorem mirror_eq (v x : E) : mirror v x = x - (2 * ⟪v,x⟫ / ⟪v,v⟫) • v := rfl

theorem mirror_invol {v : E} (hv : ⟪v,v⟫ ≠ 0) (x : E) : mirror v (mirror v x) = x := by
  simp only [mirror_eq,inner_sub_right,real_inner_smul_right]
  match_scalars <;> field_simp
  ring

theorem mirror_dot {v : E} (hv : ⟪v,v⟫ ≠ 0) (x y : E) :
    ⟪mirror v x,mirror v y⟫ = ⟪x,y⟫ := by
  simp only [mirror_eq,inner_sub_right,inner_sub_left,real_inner_smul_right,real_inner_smul_left]
  rw [real_inner_comm v x]
  field_simp
  ring

def invert (v : E) := ⟪v,v⟫⁻¹ • v

theorem invert_dist {z v : E} (hz : ⟪z,z⟫ ≠ 0) (hv : ⟪v,v⟫ ≠ 0) :
    ⟪invert z - invert v,invert z - invert v⟫ = ⟪z-v,z-v⟫ / (⟪z,z⟫ * ⟪v,v⟫) := by
  simp only [invert,inner_sub_right,inner_sub_left,real_inner_smul_right,real_inner_smul_left]
  field_simp
  ring

/-- The coordinates of (18) divided by the common distance ‖v‖. -/
def coord (z v : E) := mirror v (invert z - invert v)

theorem coord_scale {z v : E} (hz : ⟪z,z⟫ ≠ 0) (hv : ⟪v,v⟫ ≠ 0) :
    ⟪coord z v,coord z v⟫ * ⟪v,v⟫ = ⟪z-v,z-v⟫ / ⟪z,z⟫ := by
  unfold coord
  rw [mirror_dot hv, invert_dist hz hv]
  field_simp

theorem coord_distance {z w v : E} (hz : ⟪z,z⟫ ≠ 0) (hw : ⟪w,w⟫ ≠ 0)
    (hv : ⟪v,v⟫ ≠ 0) : ‖coord z v - coord w v‖^2 = ‖z-w‖^2 / (‖z‖^2 * ‖w‖^2) := by
  simp only [coord, ← map_sub, sub_sub_sub_cancel_right, ← real_inner_self_eq_norm_sq,
    mirror_dot hv, invert_dist hz hw]

set_option maxHeartbeats 1000000 in
theorem ordered_mirrors {z v : E} (hz : ⟪z,z⟫ ≠ 0) (hv : ⟪v,v⟫ ≠ 0)
    (hd : ⟪z-v,z-v⟫ ≠ 0) (x : E) :
    mirror (z-v) (mirror z x) = mirror (coord z v) (mirror v x) := by
  let T := invert z - invert v
  have trans : mirror (coord z v) (mirror v x) = mirror v (mirror T x) := by
    change mirror (mirror v T) (mirror v x) = _
    rw [mirror_eq (mirror v T), mirror_dot hv, mirror_dot hv, mirror_eq T]
    conv_rhs => rw [map_sub, map_smul]
  rw [trans]
  have ht : ⟪T,T⟫ = ⟪z-v,z-v⟫ / (⟪z,z⟫ * ⟪v,v⟫) := invert_dist hz hv
  simp only [mirror_eq, ht]
  simp only [T,invert,inner_sub_right,inner_sub_left,real_inner_smul_right,real_inner_smul_left,
    real_inner_comm v z] at hd ⊢
  match_scalars <;> field_simp <;> ring

def slope (z v : E) : E →ₗ[ℝ] E :=
  (⟪z-v,z-v⟫ / ⟪z,z⟫) • ((mirror (z-v)).comp (mirror z))

def mixed (w : ℝ) (v : E) : E →ₗ[ℝ] E := (-w / ⟪v,v⟫) • mirror v

theorem mixed_slope (w : ℝ) {z v : E} (hd : ⟪z-v,z-v⟫ ≠ 0) (x : E) :
    mixed w (z-v) (slope z v x) = mixed w z x := by
  simp only [mixed,slope,LinearMap.smul_apply,LinearMap.comp_apply,map_smul,mirror_invol hd,
    smul_smul]
  congr 1
  rw [div_mul_div_comm]
  field_simp

def pivot (a b : E) : E →ₗ[ℝ] E := (⟪a,a⟫ / ⟪b,b⟫) • ((mirror a).comp (mirror b))

theorem pivot_order {z w v : E} (hz : ⟪z,z⟫ ≠ 0) (hw : ⟪w,w⟫ ≠ 0) (hv : ⟪v,v⟫ ≠ 0)
    (hd : ⟪z-v,z-v⟫ ≠ 0) (hf : ⟪w-v,w-v⟫ ≠ 0) (x : E) :
    pivot (coord z v) (coord w v) (slope w v x) = slope z v x := by
  have h : ⟪coord w v,coord w v⟫ ≠ 0 := by
    intro he
    have hh := coord_scale hw hv
    rw [he, zero_mul] at hh
    exact div_ne_zero hf hw hh.symm
  simp only [pivot,slope,LinearMap.smul_apply,LinearMap.comp_apply,ordered_mirrors hw hv hf,
    ordered_mirrors hz hv hd, map_smul, mirror_invol h, smul_smul]
  rw [← coord_scale hw hv, ← coord_scale hz hv, mul_comm (_ * _), ← mul_assoc, div_mul_cancel₀ _ h]

theorem return_walk (L M Z : E →ₗ[ℝ] E) (u v a b : E) (hz : Z (M b) = L b) :
    u - Z v = (a + L b) - (a-u) - Z (M b + v) := by
  rw [map_add,hz]
  abel

end Gap
