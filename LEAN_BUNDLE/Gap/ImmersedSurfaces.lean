module
public import Mathlib.Tactic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.Topology.MetricSpace.Basic

@[expose] public section

namespace Gap

open MeasureTheory Topology

/-- Elementary finite-cover Baire lemma (Section 10):
    if `[a, b]` (`a < b`) is covered by finitely many closed subsets `F : Fin m → Set ℝ`,
    then some `F i` contains a nonempty open subinterval `(c, d) ⊆ (a, b)`. -/
theorem finite_closed_cover_exists_open_interval {m : ℕ} {a b : ℝ} (hab : a < b)
    (F : Fin m → Set ℝ) (hclosed : ∀ i : Fin m, IsClosed (F i))
    (hcov : Set.Icc a b ⊆ ⋃ i : Fin m, F i) :
    ∃ i : Fin m, ∃ c d : ℝ, a ≤ c ∧ c < d ∧ d ≤ b ∧ Set.Ioo c d ⊆ F i := by
  induction m generalizing a b with
  | zero =>
    have ha : a ∈ Set.Icc a b := ⟨le_rfl, le_of_lt hab⟩
    have hmem := hcov ha
    simp at hmem
  | succ m ih =>
    by_cases hsub0 : Set.Ioo a b ⊆ F 0
    · exact ⟨0, a, b, le_rfl, hab, le_rfl, hsub0⟩
    · rw [Set.not_subset] at hsub0
      obtain ⟨x, hxIoo, hxnot⟩ := hsub0
      have hopen : IsOpen ((F 0)ᶜ ∩ Set.Ioo a b) := (hclosed 0).isOpen_compl.inter isOpen_Ioo
      obtain ⟨ε, hεpos, hball⟩ := Metric.isOpen_iff.mp hopen x ⟨hxnot, hxIoo⟩
      let a' := x - ε / 2
      let b' := x + ε / 2
      have ha'b' : a' < b' := by simp only [a', b']; linarith
      have hsub_ball : Set.Icc a' b' ⊆ Metric.ball x ε := by
        intro y hy
        rw [Metric.mem_ball, Real.dist_eq]
        have hy1 : x - ε / 2 ≤ y := hy.1
        have hy2 : y ≤ x + ε / 2 := hy.2
        exact abs_lt.mpr ⟨by linarith, by linarith⟩
      have hsub_compl : Set.Icc a' b' ⊆ (F 0)ᶜ ∩ Set.Ioo a b := hsub_ball.trans hball
      have ha_le : a ≤ a' := le_of_lt (hsub_compl ⟨le_rfl, le_of_lt ha'b'⟩).2.1
      have hb_le : b' ≤ b := le_of_lt (hsub_compl ⟨le_of_lt ha'b', le_rfl⟩).2.2
      have hcov' : Set.Icc a' b' ⊆ ⋃ j : Fin m, F j.succ := by
        intro y hy
        have hyIcc : y ∈ Set.Icc a b := ⟨ha_le.trans hy.1, hy.2.trans hb_le⟩
        obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (hcov hyIcc)
        refine Fin.cases ?_ (fun j hij => Set.mem_iUnion.mpr ⟨j, hij⟩) i hi
        intro hy0
        exact absurd hy0 (hsub_compl hy).1
      obtain ⟨j, c, d, hac, hcd, hdb, hsubF⟩ := ih ha'b' (fun j => F j.succ)
        (fun j => hclosed j.succ) hcov'
      exact ⟨j.succ, c, d, ha_le.trans hac, hcd, hdb.trans hb_le, hsubF⟩

/-- Topological support property of a flow-invariant probability measure:
    if `K` is the support of `μ` (closed, `μ Kᶜ = 0`, and every open set meeting `K` has
    positive measure) and `μ` is invariant under the continuous flow `φ`, then `K` is
    `φ`-invariant and any closed set `S` with `π_* μ(S) = 1` contains `π(φ_t z)` for all
    `z ∈ K` and `t ∈ ℝ`. -/
theorem invariant_support_orbit_in_closed {X M : Type*}
    [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
    [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
    (φ : ℝ → X → X) (π : X → M) (μ : Measure X) [IsProbabilityMeasure μ]
    (K : Set X) (S : Set M)
    (hφ_cont : ∀ t, Continuous (φ t))
    (hπ_cont : Continuous π)
    (hS_closed : IsClosed S)
    (hK_closed : IsClosed K)
    (hK_full : μ Kᶜ = 0)
    (hK_supp : ∀ U : Set X, IsOpen U → (U ∩ K).Nonempty → 0 < μ U)
    (hinv : ∀ t, Measure.map (φ t) μ = μ)
    (hfull : Measure.map π μ S = 1) :
    (∀ z ∈ K, ∀ t : ℝ, φ t z ∈ K) ∧ (∀ z ∈ K, ∀ t : ℝ, π (φ t z) ∈ S) := by
  -- First show `K ⊆ π ⁻¹' S`:
  have hK_sub_S : ∀ z ∈ K, π z ∈ S := by
    intro z hz
    by_contra hnot
    let U : Set X := (π ⁻¹' S)ᶜ
    have hU_open : IsOpen U := (hS_closed.preimage hπ_cont).isOpen_compl
    have hU_pos : 0 < μ U := hK_supp U hU_open ⟨z, hnot, hz⟩
    have hπS_meas : MeasurableSet S := hS_closed.measurableSet
    have hμS : μ (π ⁻¹' S) = 1 := by
      rw [← Measure.map_apply hπ_cont.measurable hπS_meas, hfull]
    have hcompl0 : μ U = 0 := by
      have hadd := measure_add_measure_compl (μ := μ) (s := π ⁻¹' S) (hS_closed.preimage hπ_cont).measurableSet
      rw [hμS, measure_univ] at hadd
      exact ENNReal.add_right_inj (by simp : (1 : ENNReal) ≠ ⊤) |>.mp (by simpa [U] using hadd)
    exact ne_of_gt hU_pos hcompl0
  -- Next show `K` is `φ`-invariant:
  have hK_inv : ∀ z ∈ K, ∀ t : ℝ, φ t z ∈ K := by
    intro z hz t
    by_contra hnot
    let V : Set X := (φ t) ⁻¹' Kᶜ
    have hV_open : IsOpen V := hK_closed.isOpen_compl.preimage (hφ_cont t)
    have hV_pos : 0 < μ V := hK_supp V hV_open ⟨z, hnot, hz⟩
    have hV_zero : μ V = 0 := by
      have := Measure.map_apply (hφ_cont t).measurable hK_closed.isOpen_compl.measurableSet (μ := μ)
      rw [hinv t, hK_full] at this
      exact this.symm
    exact ne_of_gt hV_pos hV_zero
  exact ⟨hK_inv, fun z hz t => hK_sub_S (φ t z) (hK_inv z hz t)⟩

end Gap
