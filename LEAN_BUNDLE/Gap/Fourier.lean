module
public import Mathlib.Tactic
public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
public import Mathlib.Analysis.Fourier.FiniteAbelian.Orthogonality
@[expose] public section
namespace Gap
open Set Filter Topology

open Finset ComplexConjugate
variable {G ι : Type*} [AddCommGroup G] [Fintype G] [Fintype ι]

theorem off_diagonal {χ ψ : AddChar G ℂ} (h : χ ≠ ψ) :
    ∑ x, χ x * conj (ψ x) = 0 := by
  have hh : χ / ψ ≠ 1 := div_ne_one.mpr h
  simpa only [AddChar.div_apply, AddChar.map_neg_eq_inv, AddChar.inv_apply_eq_conj] using
    AddChar.sum_eq_zero_of_ne_one hh

/-- Finite analogue of the cutoff second moment on a full group.
Distinct frequencies may occupy an arbitrary subset of the dual. -/
theorem character_energy (χ : ι → AddChar G ℂ) (hinj : Function.Injective χ)
    (b : ι → ℂ) :
    (∑ x : G, ‖∑ i, b i * χ i x‖^2) = Fintype.card G * (∑ i, ‖b i‖^2) := by
  classical
  have ns (z : ℂ) : (↑(‖z‖^2) : ℂ) = z * conj z := by
    rw [Complex.mul_conj,Complex.normSq_eq_norm_sq]
  have diag (i j : ι) :
      (∑ x : G, b i * χ i x * conj (b j * χ j x)) =
        if i = j then (Fintype.card G : ℂ) * ↑(‖b i‖^2) else 0 := by
    split_ifs with h
    · subst j
      simp_rw [← ns,norm_mul,AddChar.norm_apply,mul_one]
      rw [sum_const,card_univ,nsmul_eq_mul]
    · calc
        _ = (b i * conj (b j)) * ∑ x, χ i x * conj (χ j x) := by
          rw [mul_sum]
          exact sum_congr rfl fun x _ => by rw [map_mul]; ring
        _ = 0 := by rw [off_diagonal (hinj.ne h),mul_zero]
  apply Complex.ofReal_injective
  rw [Complex.ofReal_sum,Complex.ofReal_mul,Complex.ofReal_natCast,Complex.ofReal_sum]
  simp_rw [ns (∑ i, _),map_sum,sum_mul_sum]
  rw [sum_comm]
  simp_rw [show ∀ i, (∑ x : G, ∑ j, b i * χ i x * conj (b j * χ j x)) =
    ∑ j, ∑ x : G, b i * χ i x * conj (b j * χ j x) from fun _ => sum_comm,diag]
  simp [mul_sum]

theorem character_cancellation (χ : ι → AddChar G ℂ) (hinj : Function.Injective χ)
    (a : G → ℂ) (b : ι → ℂ) :
    ‖∑ x, a x * (∑ i, b i * χ i x)‖^2 ≤
      (∑ x, ‖a x‖^2) * (Fintype.card G * (∑ i, ‖b i‖^2)) := by
  rw [← character_energy χ hinj]
  refine le_trans (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2) ?_
  simp_rw [norm_mul]
  exact sum_mul_sq_le_sq_mul_sq _ _ _

theorem scale_ledger {l : ℝ} (hl : 0 < l) (hu : l < 1/16)
    {k : ℕ} (hk : 1 ≤ k) :
    let θ := l/16
    let R := 1/2-θ
    let S := 1/2+θ
    let W := S+θ
    R+S = 1 ∧ R+l/4 > S ∧ l/4-2*θ = 2*θ ∧ 3*R-1 > θ ∧
    (k:ℝ)*(3*R/2 + S - W/2 - 2*R) = k*θ/2 ∧ 0 < min θ (k*θ/2) := by
  dsimp only
  have hk' : 0 < (k:ℝ) := by exact_mod_cast hk
  refine ⟨by ring,by linarith,by ring,by linarith,by ring,?_⟩
  exact lt_min (by positivity) (by positivity)

/-- Equation (39) is incompatible with a subpower lower bound even
with arbitrary subpower loss. The parameter can follow a subsequence. -/
theorem no_subpower {h X K : ℕ → ℝ} {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hh : Tendsto h atTop (𝓝 0)) (hpos : ∀ᶠ j in atTop, 0 < h j)
    (loss : ∀ ε : ℝ, 0 < ε → ∀ᶠ j in atTop, K j ≤ h j ^ (-ε))
    (lower : ∀ ε : ℝ, 0 < ε → ∀ᶠ j in atTop, h j ^ ε ≤ X j) :
    ∃ᶠ j in atTop, K j * (h j ^ a + h j ^ b) < X j := by
  let ε := min a b / 3
  have he : 0 < ε := by unfold ε; positivity
  have small : Tendsto (fun j => h j ^ ε) atTop (𝓝 0) := by
    exact hh.rpow_const_nhds_zero he
  apply Eventually.frequently
  filter_upwards [hpos,hh.eventually (gt_mem_nhds zero_lt_one),
    small.eventually (gt_mem_nhds (show (0:ℝ) < 1/2 by norm_num)),loss ε he,lower ε he]
    with j hj hj1 hs hl hu
  have ub {w : ℝ} (hw : 3*ε ≤ w) := Real.rpow_le_rpow_of_exponent_ge hj hj1.le hw
  have ia : 3*ε ≤ a := by unfold ε; linarith [min_le_left a b]
  have ib : 3*ε ≤ b := by unfold ε; linarith [min_le_right a b]
  calc
    _ ≤ h j ^ (-ε) * (h j ^ (3*ε) + h j ^ (3*ε)) :=
      mul_le_mul hl (add_le_add (ub ia) (ub ib)) (by positivity) (by positivity)
    _ = 2 * (h j ^ ε)^2 := by
      rw [mul_add,← Real.rpow_add hj,show -ε+3*ε = ε+ε by ring,Real.rpow_add hj]
      ring
    _ < h j ^ ε := by nlinarith [Real.rpow_pos_of_pos hj ε]
    _ ≤ _ := hu

end Gap
