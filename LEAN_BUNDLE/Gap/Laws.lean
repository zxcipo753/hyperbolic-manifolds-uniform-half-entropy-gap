module
public import Mathlib.Tactic
public import Mathlib.MeasureTheory.Measure.Support
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
@[expose] public section
namespace Gap
open Set Filter Topology

open MeasureTheory
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

theorem long_support [TopologicalSpace Ω] {f g : Ω → ℝ → ℝ} {n : ℝ}
    (hf : Continuous fun x => f x 1) (hg : Continuous fun x => g x 1)
    (hi : Integrable (fun x => f x 1) μ) (hj : Integrable (fun x => g x 1) μ)
    (hm : (∫ x, f x 1 ∂μ) + (∫ x, g x 1 ∂μ) ≤ n)
    (h0 : ∀ x ∈ μ.support, f x 0 = 0)
    (ha : ∀ x ∈ μ.support, ∀ t ∈ Icc (0:ℝ) 1, n*t ≤ g x t + f x 1 - f x (1-t))
    (hb : ∀ x ∈ μ.support, ∀ t ∈ Icc (0:ℝ) 1, n*t ≤ f x t + g x 1 - g x (1-t))
    [HereditarilyLindelofSpace Ω] :
    ∀ x ∈ μ.support, f x 1 + g x 1 = n ∧
      ∀ t ∈ Icc (0:ℝ) 1, g x t = n*t - f x 1 + f x (1-t) := by
  let D := fun x => f x 1 + g x 1 - n
  have hn : 0 ≤ᵐ[μ] D := by
    filter_upwards [Measure.support_mem_ae (μ := μ)] with x hx
    have h := ha x hx 1 ⟨zero_le_one,le_rfl⟩
    rw [sub_self,h0 x hx] at h
    change 0 ≤ f x 1 + g x 1 - n
    linarith
  have hz : ∫ x, D x ∂μ = 0 := by
    refine le_antisymm ?_ (integral_nonneg_of_ae hn)
    unfold D
    rw [integral_sub (f := fun x => f x 1 + g x 1) (hi.add hj : Integrable (fun x => f x 1+g x 1) μ) (integrable_const n),integral_add hi hj]
    simpa using sub_nonpos.mpr hm
  have hae := (integral_eq_zero_iff_of_nonneg_ae hn
    ((hi.add hj).sub (integrable_const n))).mp hz
  have hs : μ.support ⊆ {x | D x = 0} := Measure.support_subset_of_isClosed
    (isClosed_eq ((hf.add hg).sub continuous_const) continuous_const) hae
  intro x hx
  have he : f x 1 + g x 1 = n := sub_eq_zero.mp (hs hx)
  refine ⟨he,fun t ht => ?_⟩
  have h := hb x hx (1-t) ⟨by linarith [ht.2],by linarith [ht.1]⟩
  rw [sub_sub_cancel] at h
  linarith [ha x hx t ht]

theorem branching {f g : ℝ → ℝ} {n a b : ℝ}
    (h : ∀ t ∈ Icc (0:ℝ) 1, g t = n*t - f 1 + f (1-t))
    (ha : a ∈ Icc (0:ℝ) 1) (hb : b ∈ Icc (0:ℝ) 1) :
    f b - f a + g (1-a) - g (1-b) = n*(b-a) := by
  rw [h (1-a) ⟨by linarith [ha.2],by linarith [ha.1]⟩,
    h (1-b) ⟨by linarith [hb.2],by linarith [hb.1]⟩,sub_sub_cancel,sub_sub_cancel]
  ring

/-- At scale j, A and B are the initial and final increments divided by t.
H and J are the initial quotients at t and 2t. Each coupling can live on a
different probability space. Only one moment of the ordered law is used. -/
theorem endpoint_sum {n : ℝ} (hn : 0 ≤ n) (A B H J : ℕ → Ω → ℝ)
    (p q : Ω → ℝ) (hp : Integrable p μ) (hq : Integrable q μ)
    (hm : (∫ x, p x ∂μ) + (∫ x, q x ∂μ) = n)
    (lim : ∀ᵐ x ∂μ, Tendsto (fun j => A j x) atTop (𝓝 (p x)) ∧
      Tendsto (fun j => B j x) atTop (𝓝 (q x)) ∧
      Tendsto (fun j => H j x - J j x) atTop (𝓝 0))
    (bd : ∀ j, ∀ᵐ x ∂μ, 0 ≤ A j x + B j x ∧ |H j x-J j x| ≤ n)
    (iD : ∀ j, Integrable (fun x => max (n - (A j x + B j x)) 0) μ)
    (iE : ∀ j, Integrable (fun x => 2*|H j x-J j x|) μ)
    {Y : ℕ → Type*} [∀ j, MeasurableSpace (Y j)] (ν : ∀ j, Measure (Y j))
    (U V W : ∀ j, Y j → ℝ)
    (edge : ∀ j, ∀ᵐ y ∂ν j, n ≤ W j y + V j y)
    (idom : ∀ j, Integrable (fun y => max (n-(U j y+W j y)) 0) (ν j))
    (ierr : ∀ j, Integrable (fun y => |V j y-U j y|) (ν j))
    (marg : ∀ j, (∫ x, max (n-(A j x+B j x)) 0 ∂μ) =
      ∫ y, max (n-(U j y+W j y)) 0 ∂ν j)
    (law : ∀ j, (∫ y, |V j y-U j y| ∂ν j) = ∫ x, 2*|H j x-J j x| ∂μ) :
    ∀ᵐ x ∂μ, p x + q x = n := by
  have d := tendsto_integral_of_dominated_convergence (μ := μ)
    (F := fun j x => max (n-(A j x+B j x)) 0)
    (f := fun x => max (n-(p x+q x)) 0) (fun _ => n)
    (fun j => (iD j).aestronglyMeasurable) (integrable_const _) (by
      intro j
      filter_upwards [bd j] with x hx
      rw [Real.norm_of_nonneg (le_max_right _ _)]
      exact max_le (by linarith [hx.1]) hn) (by
      filter_upwards [lim] with x hx
      exact (tendsto_const_nhds.sub (hx.1.add hx.2.1)).max tendsto_const_nhds)
  have e := tendsto_integral_of_dominated_convergence (μ := μ)
    (F := fun j x => 2*|H j x-J j x|) (f := fun _ => (0:ℝ)) (fun _ => 2*n)
    (fun j => (iE j).aestronglyMeasurable) (integrable_const _) (by
      intro j
      filter_upwards [bd j] with x hx
      rw [Real.norm_of_nonneg (by positivity : 0 ≤ 2*|H j x-J j x|)]
      linarith [hx.2]) (by
      filter_upwards [lim] with x hx
      simpa using (hx.2.2.abs.const_mul 2))
  have cmp := le_of_tendsto_of_tendsto d e (Eventually.of_forall fun j => by
    dsimp only
    rw [marg, ← law]
    refine integral_mono_ae (idom j) (ierr j) ?_
    filter_upwards [edge j] with y hy
    exact max_le (by linarith [le_abs_self (V j y-U j y)]) (abs_nonneg _))
  rw [integral_zero] at cmp
  have ih : Integrable (fun x => max (n-(p x+q x)) 0) μ :=
    ((integrable_const n).sub (hp.add hq)).pos_part
  have hzero := (integral_eq_zero_iff_of_nonneg (fun _ => le_max_right _ _) ih).mp
    (le_antisymm cmp (integral_nonneg fun _ => le_max_right _ _))
  have hs : 0 ≤ᵐ[μ] fun x => p x + q x - n := by
    filter_upwards [hzero] with x hx
    change max (n-(p x+q x)) 0 = 0 at hx
    change 0 ≤ p x + q x - n
    linarith [le_max_left (n-(p x+q x)) 0]
  have hi := (hp.add hq).sub (integrable_const n)
  have hz := (integral_eq_zero_iff_of_nonneg_ae hs hi).mp (by
    change (∫ x, p x+q x-n ∂μ) = 0
    rw [integral_sub (f := fun x => p x + q x) (hp.add hq : Integrable (fun x => p x+q x) μ) (integrable_const n), integral_add hp hq,hm]
    simp)
  filter_upwards [hz] with x hx
  exact sub_eq_zero.mp hx

end Gap
