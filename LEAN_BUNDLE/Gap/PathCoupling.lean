module
public import Mathlib.Tactic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Topology.Compactness.Compact
public import Mathlib.Topology.Order.Compact
public import Mathlib.Topology.Instances.Real.Lemmas

@[expose] public section

namespace Gap

open Finset Real MeasureTheory Filter Topology


/-- Dual norm bound for an operator column: if `∑_j ‖B_j x‖^2 ≤ C_B ‖x‖^2` for all `x`,
    then `‖∑_{j ∈ J} B_j^* v_j‖ ≤ √C_B * √(∑_{j ∈ J} ‖v_j‖^2)`. -/
theorem column_adjoint_norm_le {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {n : ℕ} (B : Fin n → H →L[ℂ] H) {C_B : ℝ} (hCB : 0 ≤ C_B)
    (hB : ∀ x : H, ∑ j : Fin n, ‖B j x‖ ^ 2 ≤ C_B * ‖x‖ ^ 2)
    (J : Finset (Fin n)) (v : Fin n → H) :
    ‖∑ j ∈ J, (B j).adjoint (v j)‖ ≤ Real.sqrt C_B * Real.sqrt (∑ j ∈ J, ‖v j‖ ^ 2) := by
  let w : H := ∑ j ∈ J, (B j).adjoint (v j)
  by_cases hw0 : w = 0
  · simp only [w] at hw0
    rw [hw0, norm_zero]
    positivity
  · have hw_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw0
    have hsq : ‖w‖ ^ 2 = ∑ j ∈ J, RCLike.re (inner ℂ (B j w) (v j)) := by
      have h1 : (‖w‖ ^ 2 : ℝ) = RCLike.re (inner ℂ w w) := by
        rw [inner_self_eq_norm_sq]
      rw [h1]
      have h2 : inner ℂ w w = inner ℂ w (∑ j ∈ J, (B j).adjoint (v j)) := rfl
      rw [h2, inner_sum, map_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [ContinuousLinearMap.adjoint_inner_right]
    have hcs : ∑ j ∈ J, RCLike.re (inner ℂ (B j w) (v j)) ≤
        Real.sqrt (∑ j ∈ J, ‖B j w‖ ^ 2) * Real.sqrt (∑ j ∈ J, ‖v j‖ ^ 2) := by
      have h1 : ∑ j ∈ J, RCLike.re (inner ℂ (B j w) (v j)) ≤ ∑ j ∈ J, ‖B j w‖ * ‖v j‖ :=
        Finset.sum_le_sum fun j _ =>
          (RCLike.re_le_norm _).trans (norm_inner_le_norm (B j w) (v j))
      have h2 := Real.sum_mul_le_sqrt_mul_sqrt J (fun j => ‖B j w‖) (fun j => ‖v j‖)
      exact h1.trans h2
    have hBw : Real.sqrt (∑ j ∈ J, ‖B j w‖ ^ 2) ≤ Real.sqrt C_B * ‖w‖ := by
      have hsub : ∑ j ∈ J, ‖B j w‖ ^ 2 ≤ ∑ j : Fin n, ‖B j w‖ ^ 2 :=
        Finset.sum_le_univ_sum_of_nonneg fun j => sq_nonneg _
      have hle : ∑ j ∈ J, ‖B j w‖ ^ 2 ≤ C_B * ‖w‖ ^ 2 := hsub.trans (hB w)
      calc Real.sqrt (∑ j ∈ J, ‖B j w‖ ^ 2)
          ≤ Real.sqrt (C_B * ‖w‖ ^ 2) := Real.sqrt_le_sqrt hle
        _ = Real.sqrt C_B * Real.sqrt (‖w‖ ^ 2) := Real.sqrt_mul hCB _
        _ = Real.sqrt C_B * ‖w‖ := by rw [Real.sqrt_sq (norm_nonneg w)]
    have hprod : ‖w‖ * ‖w‖ ≤ (Real.sqrt C_B * Real.sqrt (∑ j ∈ J, ‖v j‖ ^ 2)) * ‖w‖ := by
      calc ‖w‖ * ‖w‖ = ‖w‖ ^ 2 := (sq ‖w‖).symm
        _ = ∑ j ∈ J, RCLike.re (inner ℂ (B j w) (v j)) := hsq
        _ ≤ Real.sqrt (∑ j ∈ J, ‖B j w‖ ^ 2) * Real.sqrt (∑ j ∈ J, ‖v j‖ ^ 2) := hcs
        _ ≤ (Real.sqrt C_B * ‖w‖) * Real.sqrt (∑ j ∈ J, ‖v j‖ ^ 2) :=
            mul_le_mul_of_nonneg_right hBw (Real.sqrt_nonneg _)
        _ = (Real.sqrt C_B * Real.sqrt (∑ j ∈ J, ‖v j‖ ^ 2)) * ‖w‖ := by ring
    exact le_of_mul_le_mul_right hprod hw_pos

/-- Quantitative Hilbert-space block inequality (Section 2.1):
    `√(∑_{i ∈ I} ‖A_i u‖^2) ≤ √(C_A C_B) √(∑_{j ∈ J} ‖B_j u‖^2) +
      √(∑_{i ∈ I, j ∉ J} ‖A_i B_j^*‖^2) √C_B ‖u‖ + √C_A ε`. -/
theorem operator_column_hall_quantitative {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {m n : ℕ}
    (A : Fin m → H →L[ℂ] H) (B : Fin n → H →L[ℂ] H) (u : H)
    {C_A C_B ε : ℝ} (hCA : 0 ≤ C_A) (hCB : 0 ≤ C_B) (_hε : 0 ≤ ε)
    (hA : ∀ x : H, ∑ i : Fin m, ‖A i x‖ ^ 2 ≤ C_A * ‖x‖ ^ 2)
    (hB : ∀ x : H, ∑ j : Fin n, ‖B j x‖ ^ 2 ≤ C_B * ‖x‖ ^ 2)
    (hBu : ‖(∑ j : Fin n, (B j).adjoint (B j u)) - u‖ ≤ ε)
    (I : Finset (Fin m)) (J : Finset (Fin n)) :
    Real.sqrt (∑ i ∈ I, ‖A i u‖ ^ 2) ≤
      Real.sqrt (C_A * C_B) * Real.sqrt (∑ j ∈ J, ‖B j u‖ ^ 2) +
      Real.sqrt (∑ i ∈ I, ∑ j ∈ Jᶜ, ‖(A i).comp (B j).adjoint‖ ^ 2) * Real.sqrt C_B * ‖u‖ +
      Real.sqrt C_A * ε := by
  let w₁ : H := ∑ j ∈ J, (B j).adjoint (B j u)
  let w₂ : H := ∑ j ∈ Jᶜ, (B j).adjoint (B j u)
  let w₃ : H := u - ∑ j : Fin n, (B j).adjoint (B j u)
  have hu_split : u = w₁ + w₂ + w₃ := by
    have hsum : w₁ + w₂ = ∑ j : Fin n, (B j).adjoint (B j u) :=
      Finset.sum_add_sum_compl J (fun j => (B j).adjoint (B j u))
    have hw3_eq : w₃ = u - (w₁ + w₂) := by
      change u - ∑ j : Fin n, (B j).adjoint (B j u) = u - (w₁ + w₂)
      rw [hsum]
    rw [hw3_eq]
    abel
  -- Minkowski triangle inequality for `ℓ²(I)` applied to `‖A_i u‖ ≤ ‖A_i w₁‖ + ‖A_i w₂‖ + ‖A_i w₃‖`:
  have hmink : ∀ (a b : Fin m → ℝ), (∀ i, 0 ≤ a i) → (∀ i, 0 ≤ b i) →
      Real.sqrt (∑ i ∈ I, (a i + b i) ^ 2) ≤
        Real.sqrt (∑ i ∈ I, (a i) ^ 2) + Real.sqrt (∑ i ∈ I, (b i) ^ 2) := by
    intro a b _ha _hb
    have hsq_le : ∑ i ∈ I, (a i + b i) ^ 2 ≤
        (Real.sqrt (∑ i ∈ I, (a i) ^ 2) + Real.sqrt (∑ i ∈ I, (b i) ^ 2)) ^ 2 := by
      have hexp : ∑ i ∈ I, (a i + b i) ^ 2 =
          (∑ i ∈ I, (a i) ^ 2) + 2 * (∑ i ∈ I, a i * b i) + (∑ i ∈ I, (b i) ^ 2) := by
        calc ∑ i ∈ I, (a i + b i) ^ 2
            = ∑ i ∈ I, ((a i) ^ 2 + 2 * (a i * b i) + (b i) ^ 2) :=
              Finset.sum_congr rfl fun i _ => by ring
          _ = (∑ i ∈ I, (a i) ^ 2) + (∑ i ∈ I, 2 * (a i * b i)) + (∑ i ∈ I, (b i) ^ 2) := by
              rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
          _ = (∑ i ∈ I, (a i) ^ 2) + 2 * (∑ i ∈ I, a i * b i) + (∑ i ∈ I, (b i) ^ 2) := by
              rw [← Finset.mul_sum]
      have hcs := Real.sum_mul_le_sqrt_mul_sqrt I a b
      rw [hexp, add_sq, Real.sq_sqrt (Finset.sum_nonneg fun i _ => sq_nonneg _),
        Real.sq_sqrt (Finset.sum_nonneg fun i _ => sq_nonneg _)]
      linarith
    exact (Real.sqrt_le_sqrt hsq_le).trans (by
      rw [Real.sqrt_sq (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))])
  have htri : Real.sqrt (∑ i ∈ I, ‖A i u‖ ^ 2) ≤
      Real.sqrt (∑ i ∈ I, ‖A i w₁‖ ^ 2) +
      Real.sqrt (∑ i ∈ I, ‖A i w₂‖ ^ 2) +
      Real.sqrt (∑ i ∈ I, ‖A i w₃‖ ^ 2) := by
    have hpt : ∀ i ∈ I, ‖A i u‖ ^ 2 ≤ ((‖A i w₁‖ + ‖A i w₂‖) + ‖A i w₃‖) ^ 2 := by
      intro i _
      have h1 : ‖A i u‖ ≤ (‖A i w₁‖ + ‖A i w₂‖) + ‖A i w₃‖ := by
        rw [hu_split, map_add, map_add]
        exact (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
      exact pow_le_pow_left₀ (norm_nonneg _) h1 2
    have hstep1 := Real.sqrt_le_sqrt (Finset.sum_le_sum hpt)
    have hstep2 := hmink (fun i => ‖A i w₁‖ + ‖A i w₂‖) (fun i => ‖A i w₃‖)
      (fun i => add_nonneg (norm_nonneg _) (norm_nonneg _)) (fun i => norm_nonneg _)
    have hstep3 := hmink (fun i => ‖A i w₁‖) (fun i => ‖A i w₂‖)
      (fun i => norm_nonneg _) (fun i => norm_nonneg _)
    linarith
  -- Term 1: `√(∑_{i ∈ I} ‖A_i w₁‖^2) ≤ √(C_A C_B) √(∑_{j ∈ J} ‖B_j u‖^2)`
  have ht1 : Real.sqrt (∑ i ∈ I, ‖A i w₁‖ ^ 2) ≤
      Real.sqrt (C_A * C_B) * Real.sqrt (∑ j ∈ J, ‖B j u‖ ^ 2) := by
    have hsub : ∑ i ∈ I, ‖A i w₁‖ ^ 2 ≤ C_A * ‖w₁‖ ^ 2 :=
      (Finset.sum_le_univ_sum_of_nonneg fun i => sq_nonneg _).trans (hA w₁)
    have hw1 := column_adjoint_norm_le B hCB hB J (fun j => B j u)
    calc Real.sqrt (∑ i ∈ I, ‖A i w₁‖ ^ 2)
        ≤ Real.sqrt (C_A * ‖w₁‖ ^ 2) := Real.sqrt_le_sqrt hsub
      _ = Real.sqrt C_A * ‖w₁‖ := by rw [Real.sqrt_mul hCA, Real.sqrt_sq (norm_nonneg w₁)]
      _ ≤ Real.sqrt C_A * (Real.sqrt C_B * Real.sqrt (∑ j ∈ J, ‖B j u‖ ^ 2)) :=
          mul_le_mul_of_nonneg_left hw1 (Real.sqrt_nonneg _)
      _ = Real.sqrt (C_A * C_B) * Real.sqrt (∑ j ∈ J, ‖B j u‖ ^ 2) := by
          rw [← mul_assoc, ← Real.sqrt_mul hCA]
  -- Term 2: `√(∑_{i ∈ I} ‖A_i w₂‖^2) ≤ √(∑_{i ∈ I, j ∉ J} ‖A_i B_j^*‖^2) √C_B ‖u‖`
  have ht2 : Real.sqrt (∑ i ∈ I, ‖A i w₂‖ ^ 2) ≤
      Real.sqrt (∑ i ∈ I, ∑ j ∈ Jᶜ, ‖(A i).comp (B j).adjoint‖ ^ 2) * Real.sqrt C_B * ‖u‖ := by
    have hpt2 : ∀ i ∈ I, ‖A i w₂‖ ^ 2 ≤
        (∑ j ∈ Jᶜ, ‖(A i).comp (B j).adjoint‖ ^ 2) * (∑ j ∈ Jᶜ, ‖B j u‖ ^ 2) := by
      intro i _
      have hmap : A i w₂ = ∑ j ∈ Jᶜ, ((A i).comp (B j).adjoint) (B j u) := by
        simp only [w₂, map_sum, ContinuousLinearMap.comp_apply]
      have hle : ‖A i w₂‖ ≤ ∑ j ∈ Jᶜ, ‖(A i).comp (B j).adjoint‖ * ‖B j u‖ := by
        rw [hmap]
        exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ =>
          ContinuousLinearMap.le_opNorm _ _)
      have hcs := Real.sum_mul_le_sqrt_mul_sqrt Jᶜ
        (fun j => ‖(A i).comp (B j).adjoint‖) (fun j => ‖B j u‖)
      have hcomb := hle.trans hcs
      calc ‖A i w₂‖ ^ 2
          ≤ (Real.sqrt (∑ j ∈ Jᶜ, ‖(A i).comp (B j).adjoint‖ ^ 2) *
             Real.sqrt (∑ j ∈ Jᶜ, ‖B j u‖ ^ 2)) ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg _) hcomb 2
        _ = (∑ j ∈ Jᶜ, ‖(A i).comp (B j).adjoint‖ ^ 2) * (∑ j ∈ Jᶜ, ‖B j u‖ ^ 2) := by
            rw [mul_pow, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _),
              Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
    have hsum2 : ∑ i ∈ I, ‖A i w₂‖ ^ 2 ≤
        (∑ i ∈ I, ∑ j ∈ Jᶜ, ‖(A i).comp (B j).adjoint‖ ^ 2) * (C_B * ‖u‖ ^ 2) := by
      calc ∑ i ∈ I, ‖A i w₂‖ ^ 2
          ≤ ∑ i ∈ I, (∑ j ∈ Jᶜ, ‖(A i).comp (B j).adjoint‖ ^ 2) * (∑ j ∈ Jᶜ, ‖B j u‖ ^ 2) :=
            Finset.sum_le_sum hpt2
        _ = (∑ i ∈ I, ∑ j ∈ Jᶜ, ‖(A i).comp (B j).adjoint‖ ^ 2) * (∑ j ∈ Jᶜ, ‖B j u‖ ^ 2) :=
            (Finset.sum_mul _ _ _).symm
        _ ≤ (∑ i ∈ I, ∑ j ∈ Jᶜ, ‖(A i).comp (B j).adjoint‖ ^ 2) * (C_B * ‖u‖ ^ 2) := by
            apply mul_le_mul_of_nonneg_left
            · exact (Finset.sum_le_univ_sum_of_nonneg fun _ => sq_nonneg _).trans (hB u)
            · exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
    calc Real.sqrt (∑ i ∈ I, ‖A i w₂‖ ^ 2)
        ≤ Real.sqrt ((∑ i ∈ I, ∑ j ∈ Jᶜ, ‖(A i).comp (B j).adjoint‖ ^ 2) * (C_B * ‖u‖ ^ 2)) :=
          Real.sqrt_le_sqrt hsum2
      _ = Real.sqrt (∑ i ∈ I, ∑ j ∈ Jᶜ, ‖(A i).comp (B j).adjoint‖ ^ 2) *
          Real.sqrt (C_B * ‖u‖ ^ 2) :=
          Real.sqrt_mul (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) _
      _ = Real.sqrt (∑ i ∈ I, ∑ j ∈ Jᶜ, ‖(A i).comp (B j).adjoint‖ ^ 2) * Real.sqrt C_B * ‖u‖ := by
          rw [Real.sqrt_mul hCB, Real.sqrt_sq (norm_nonneg u), mul_assoc]
  -- Term 3: `√(∑_{i ∈ I} ‖A_i w₃‖^2) ≤ √C_A * ε`
  have ht3 : Real.sqrt (∑ i ∈ I, ‖A i w₃‖ ^ 2) ≤ Real.sqrt C_A * ε := by
    have hw3 : ‖w₃‖ ≤ ε := by
      have : w₃ = -((∑ j : Fin n, (B j).adjoint (B j u)) - u) := by simp [w₃]
      rw [this, norm_neg]
      exact hBu
    have hsub : ∑ i ∈ I, ‖A i w₃‖ ^ 2 ≤ C_A * ‖w₃‖ ^ 2 :=
      (Finset.sum_le_univ_sum_of_nonneg fun i => sq_nonneg _).trans (hA w₃)
    calc Real.sqrt (∑ i ∈ I, ‖A i w₃‖ ^ 2)
        ≤ Real.sqrt (C_A * ‖w₃‖ ^ 2) := Real.sqrt_le_sqrt hsub
      _ = Real.sqrt C_A * ‖w₃‖ := by rw [Real.sqrt_mul hCA, Real.sqrt_sq (norm_nonneg w₃)]
      _ ≤ Real.sqrt C_A * ε := mul_le_mul_of_nonneg_left hw3 (Real.sqrt_nonneg _)
  linarith

/-- Finite max-flow / min-cut coupling theorem (Section 2.1):
    given nonnegative row and column marginals `μ, ν` of equal total mass and a bipartite
    edge relation `E`, if the weighted Hall inequalities `∑_{i ∈ I} μ i ≤ ∑_{j ∈ N(I)} ν j`
    hold for every row subset `I`, then there exists an edge-supported coupling `W ≥ 0`
    matching `μ` and `ν`. -/
theorem weighted_hall_coupling {m n : ℕ} (E : Fin m → Fin n → Prop) [DecidableRel E]
    (μ : Fin m → ℝ) (ν : Fin n → ℝ)
    (hμ0 : ∀ i, 0 ≤ μ i) (hν0 : ∀ j, 0 ≤ ν j)
    (htot : ∑ i : Fin m, μ i = ∑ j : Fin n, ν j)
    (hHall : ∀ I : Finset (Fin m),
      ∑ i ∈ I, μ i ≤ ∑ j ∈ Finset.univ.filter (fun j => ∃ i ∈ I, E i j), ν j) :
    ∃ W : Fin m → Fin n → ℝ,
      (∀ i j, 0 ≤ W i j) ∧
      (∀ i j, ¬ E i j → W i j = 0) ∧
      (∀ i, ∑ j : Fin n, W i j = μ i) ∧
      (∀ j, ∑ i : Fin m, W i j = ν j) := by
  classical
  let P : Set (Fin m → Fin n → ℝ) :=
    { W | (∀ i j, 0 ≤ W i j) ∧ (∀ i j, ¬ E i j → W i j = 0) ∧
          (∀ i, ∑ j : Fin n, W i j ≤ μ i) ∧ (∀ j, ∑ i : Fin m, W i j ≤ ν j) }
  have hP_ne : P.Nonempty := by
    refine ⟨fun _ _ => 0, fun _ _ => le_rfl, fun _ _ _ => rfl, ?_, ?_⟩
    · intro i; simpa using hμ0 i
    · intro j; simpa using hν0 j
  -- `P` is a closed subset of the compact box `∏ i, ∏ j, [0, μ i]`, hence compact:
  have hP_compact : IsCompact P := by
    let box : Set (Fin m → Fin n → ℝ) := Set.pi Set.univ fun i => Set.pi Set.univ fun _ => Set.Icc 0 (μ i)
    have hbox_cpt : IsCompact box :=
      isCompact_univ_pi fun i => isCompact_univ_pi fun _ => isCompact_Icc
    have hP_sub : P ⊆ box := by
      intro W hW i _ j _
      refine ⟨hW.1 i j, ?_⟩
      have hle : W i j ≤ ∑ j' : Fin n, W i j' :=
        Finset.single_le_sum (fun j' _ => hW.1 i j') (Finset.mem_univ j)
      exact hle.trans (hW.2.2.1 i)
    have hP_closed : IsClosed P := by
      have hcont_ij : ∀ (i : Fin m) (j : Fin n),
          Continuous (fun W : Fin m → Fin n → ℝ => W i j) :=
        fun i j => (continuous_apply j).comp (continuous_apply i)
      have h1 : IsClosed { W : Fin m → Fin n → ℝ | ∀ i j, 0 ≤ W i j } := by
        have heq : { W : Fin m → Fin n → ℝ | ∀ i j, 0 ≤ W i j } =
            ⋂ i : Fin m, ⋂ j : Fin n, { W : Fin m → Fin n → ℝ | 0 ≤ W i j } := by
          ext W; simp
        rw [heq]
        exact isClosed_iInter fun i => isClosed_iInter fun j =>
          isClosed_le continuous_const (hcont_ij i j)
      have h2 : IsClosed { W : Fin m → Fin n → ℝ | ∀ i j, ¬ E i j → W i j = 0 } := by
        have heq : { W : Fin m → Fin n → ℝ | ∀ i j, ¬ E i j → W i j = 0 } =
            ⋂ i : Fin m, ⋂ j : Fin n, ⋂ (_ : ¬ E i j), { W : Fin m → Fin n → ℝ | W i j = 0 } := by
          ext W; simp
        rw [heq]
        exact isClosed_iInter fun i => isClosed_iInter fun j => isClosed_iInter fun _ =>
          isClosed_eq (hcont_ij i j) continuous_const
      have h3 : IsClosed { W : Fin m → Fin n → ℝ | ∀ i, ∑ j : Fin n, W i j ≤ μ i } := by
        have heq : { W : Fin m → Fin n → ℝ | ∀ i, ∑ j : Fin n, W i j ≤ μ i } =
            ⋂ i : Fin m, { W : Fin m → Fin n → ℝ | ∑ j : Fin n, W i j ≤ μ i } := by
          ext W; simp
        rw [heq]
        exact isClosed_iInter fun i =>
          isClosed_le (continuous_finsetSum _ fun j _ => hcont_ij i j) continuous_const
      have h4 : IsClosed { W : Fin m → Fin n → ℝ | ∀ j, ∑ i : Fin m, W i j ≤ ν j } := by
        have heq : { W : Fin m → Fin n → ℝ | ∀ j, ∑ i : Fin m, W i j ≤ ν j } =
            ⋂ j : Fin n, { W : Fin m → Fin n → ℝ | ∑ i : Fin m, W i j ≤ ν j } := by
          ext W; simp
        rw [heq]
        exact isClosed_iInter fun j =>
          isClosed_le (continuous_finsetSum _ fun i _ => hcont_ij i j) continuous_const
      exact h1.inter (h2.inter (h3.inter h4))
    exact hbox_cpt.of_isClosed_subset hP_closed hP_sub
  let obj : (Fin m → Fin n → ℝ) → ℝ := fun W => ∑ i : Fin m, ∑ j : Fin n, W i j
  have hobj_cont : Continuous obj :=
    continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ =>
      (continuous_apply j).comp (continuous_apply i)
  obtain ⟨W, hWP, hWmax⟩ := hP_compact.exists_isMaxOn hP_ne hobj_cont.continuousOn
  -- Show `obj W = ∑ i, μ i`, which immediately forces all row and column equalities!
  have hobj_eq : obj W = ∑ i : Fin m, μ i := by
    by_contra hne
    have hobj_le : obj W ≤ ∑ i : Fin m, μ i := Finset.sum_le_sum fun i _ => hWP.2.2.1 i
    have hobj_lt : obj W < ∑ i : Fin m, μ i := lt_of_le_of_ne hobj_le hne
    -- Define alternating-path reachability from unsaturated rows, parameterized by `V`:
    let stepR : (Fin m → Fin n → ℝ) → Finset (Fin m) → Finset (Fin m) := fun V R =>
      R ∪ Finset.univ.filter (fun i => ∃ i' ∈ R, ∃ j : Fin n, E i' j ∧ 0 < V i j)
    let R0 : (Fin m → Fin n → ℝ) → Finset (Fin m) := fun V =>
      Finset.univ.filter (fun i => ∑ j : Fin n, V i j < μ i)
    let Rseq : (Fin m → Fin n → ℝ) → ℕ → Finset (Fin m) := fun V k => (stepR V)^[k] (R0 V)
    have hR_mono_pos : ∀ (V₁ V₂ : Fin m → Fin n → ℝ),
        (∀ i, ∑ j : Fin n, V₁ i j = ∑ j : Fin n, V₂ i j) →
        (∀ i j, 0 < V₁ i j → 0 < V₂ i j) →
        ∀ k, Rseq V₁ k ⊆ Rseq V₂ k := by
      intro V₁ V₂ hrow hpos k
      induction k with
      | zero =>
        intro i hi
        simp only [Rseq, Function.iterate_zero, id_eq, R0, Finset.mem_filter, Finset.mem_univ,
          true_and] at hi ⊢
        rwa [← hrow i]
      | succ k ih =>
        intro i hi
        simp only [Rseq, Function.iterate_succ_apply', stepR, Finset.mem_union, Finset.mem_filter,
          Finset.mem_univ, true_and] at hi ⊢
        rcases hi with hi_old | ⟨i', hi', j, hEi'j, hV1pos⟩
        · exact Or.inl (ih hi_old)
        · exact Or.inr ⟨i', ih hi', j, hEi'j, hpos i j hV1pos⟩
    -- Key induction: for ANY maximizer `V ∈ P`, every column reachable from `Rseq V k` is saturated!
    have hJ_sat : ∀ (k : ℕ) (V : Fin m → Fin n → ℝ), V ∈ P → (∀ V' ∈ P, obj V' ≤ obj V) →
        ∀ i ∈ Rseq V k, ∀ j : Fin n, E i j → ∑ i' : Fin m, V i' j = ν j := by
      intro k
      induction k with
      | zero =>
        intro V hVP hVmax i hi j hEij
        simp only [Rseq, Function.iterate_zero, id_eq, R0, Finset.mem_filter, Finset.mem_univ,
          true_and] at hi
        by_contra hjsat
        have hj_unsat : ∑ i' : Fin m, V i' j < ν j := lt_of_le_of_ne (hVP.2.2.2 j) hjsat
        let δ : ℝ := min (μ i - ∑ j' : Fin n, V i j') (ν j - ∑ i' : Fin m, V i' j)
        have hδ_pos : 0 < δ := lt_min (by linarith) (by linarith)
        let V' : Fin m → Fin n → ℝ := fun i' j' => V i' j' + if i' = i ∧ j' = j then δ else 0
        have hV'P : V' ∈ P := by
          refine ⟨fun i' j' => ?_, fun i' j' hne => ?_, fun i' => ?_, fun j' => ?_⟩
          · dsimp only [V']; split_ifs <;> linarith [hVP.1 i' j']
          · dsimp only [V']; split_ifs with h
            · exact absurd (h.1 ▸ h.2 ▸ hEij) hne
            · rw [hVP.2.1 i' j' hne, add_zero]
          · dsimp only [V']
            rw [Finset.sum_add_distrib]
            by_cases hi' : i' = i
            · subst hi'
              simp only [true_and, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
              have hδ1 : δ ≤ μ i' - ∑ j' : Fin n, V i' j' := min_le_left _ _
              linarith
            · simp only [hi', false_and, ↓reduceIte, Finset.sum_const_zero, add_zero]
              exact hVP.2.2.1 i'
          · dsimp only [V']
            rw [Finset.sum_add_distrib]
            by_cases hj' : j' = j
            · subst hj'
              simp only [and_true, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
              have hδ2 : δ ≤ ν j' - ∑ i' : Fin m, V i' j' := min_le_right _ _
              linarith
            · simp only [hj', and_false, ↓reduceIte, Finset.sum_const_zero, add_zero]
              exact hVP.2.2.2 j'
        have hV'obj : obj V' = obj V + δ := by
          simp only [obj, V', Finset.sum_add_distrib]
          have hsingle : ∑ i' : Fin m, ∑ j' : Fin n, (if i' = i ∧ j' = j then δ else 0) = δ := by
            rw [Finset.sum_eq_single i]
            · simp
            · intro i' _ hi'; simp [hi']
            · intro h; exact absurd (Finset.mem_univ i) h
          rw [hsingle]
        have hle_max := hVmax V' hV'P
        linarith
      | succ k ih =>
        intro V hVP hVmax i hi j hEij
        simp only [Rseq, Function.iterate_succ_apply', stepR, Finset.mem_union, Finset.mem_filter,
          Finset.mem_univ, true_and] at hi
        rcases hi with hi_old | ⟨i', hi', j', hEi'j', hVij'_pos⟩
        · exact ih V hVP hVmax i hi_old j hEij
        · by_cases hjj' : j' = j
          · subst hjj'
            exact ih V hVP hVmax i' hi' j' hEi'j'
          · by_contra hjsat
            have hj_unsat : ∑ a : Fin m, V a j < ν j := lt_of_le_of_ne (hVP.2.2.2 j) hjsat
            let δ : ℝ := min (V i j' / 2) (ν j - ∑ a : Fin m, V a j)
            have hδ_pos : 0 < δ := lt_min (by linarith) (by linarith)
            have hδ_half : δ ≤ V i j' / 2 := min_le_left _ _
            have hδ_cap : δ ≤ ν j - ∑ a : Fin m, V a j := min_le_right _ _
            let V' : Fin m → Fin n → ℝ := fun a b =>
              V a b + (if a = i ∧ b = j then δ else 0) - (if a = i ∧ b = j' then δ else 0)
            have hV'_row : ∀ a : Fin m, ∑ b : Fin n, V' a b = ∑ b : Fin n, V a b := by
              intro a
              simp only [V', Finset.sum_sub_distrib, Finset.sum_add_distrib]
              by_cases ha : a = i
              · subst ha
                simp only [true_and, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
                ring
              · simp [ha]
            have hV'_pos : ∀ a b, 0 < V a b → 0 < V' a b := by
              intro a b hab
              dsimp only [V']
              by_cases h1 : a = i ∧ b = j <;> by_cases h2 : a = i ∧ b = j'
              · exact absurd (h2.2.symm.trans h1.2) hjj'
              · have t1 : (if a = i ∧ b = j then δ else 0) = δ := by simp [h1]
                have t2 : (if a = i ∧ b = j' then δ else 0) = 0 := by simp [h2]
                rw [t1, t2]; linarith
              · have t1 : (if a = i ∧ b = j then δ else 0) = 0 := by simp [h1]
                have t2 : (if a = i ∧ b = j' then δ else 0) = δ := by simp [h2]
                rw [t1, t2]
                rcases h2 with ⟨rfl, rfl⟩
                linarith
              · have t1 : (if a = i ∧ b = j then δ else 0) = 0 := by simp [h1]
                have t2 : (if a = i ∧ b = j' then δ else 0) = 0 := by simp [h2]
                rw [t1, t2]; linarith
            have hV'_col_j : ∑ a : Fin m, V' a j = (∑ a : Fin m, V a j) + δ := by
              simp only [V', Finset.sum_sub_distrib, Finset.sum_add_distrib]
              have hne : j ≠ j' := Ne.symm hjj'
              simp [hne]
            have hV'_col_j' : ∑ a : Fin m, V' a j' = (∑ a : Fin m, V a j') - δ := by
              simp only [V', Finset.sum_sub_distrib, Finset.sum_add_distrib]
              simp [hjj']
            have hV'P : V' ∈ P := by
              refine ⟨fun a b => ?_, fun a b hnotE => ?_, fun a => ?_, fun b => ?_⟩
              · dsimp only [V']
                by_cases h1 : a = i ∧ b = j <;> by_cases h2 : a = i ∧ b = j'
                · exact absurd (h2.2.symm.trans h1.2) hjj'
                · have t1 : (if a = i ∧ b = j then δ else 0) = δ := by simp [h1]
                  have t2 : (if a = i ∧ b = j' then δ else 0) = 0 := by simp [h2]
                  rw [t1, t2]; linarith [hVP.1 a b]
                · have t1 : (if a = i ∧ b = j then δ else 0) = 0 := by simp [h1]
                  have t2 : (if a = i ∧ b = j' then δ else 0) = δ := by simp [h2]
                  rw [t1, t2]
                  rcases h2 with ⟨rfl, rfl⟩
                  linarith
                · have t1 : (if a = i ∧ b = j then δ else 0) = 0 := by simp [h1]
                  have t2 : (if a = i ∧ b = j' then δ else 0) = 0 := by simp [h2]
                  rw [t1, t2]; linarith [hVP.1 a b]
              · dsimp only [V']
                by_cases h1 : a = i ∧ b = j <;> by_cases h2 : a = i ∧ b = j'
                · exact absurd (h1.1 ▸ h1.2 ▸ hEij) hnotE
                · exact absurd (h1.1 ▸ h1.2 ▸ hEij) hnotE
                · rcases h2 with ⟨rfl, rfl⟩
                  have h0 := hVP.2.1 a b hnotE
                  linarith
                · have t1 : (if a = i ∧ b = j then δ else 0) = 0 := by simp [h1]
                  have t2 : (if a = i ∧ b = j' then δ else 0) = 0 := by simp [h2]
                  rw [t1, t2, hVP.2.1 a b hnotE]; ring
              · rw [hV'_row a]; exact hVP.2.2.1 a
              · by_cases hb1 : b = j
                · subst hb1; rw [hV'_col_j]; linarith
                · by_cases hb2 : b = j'
                  · subst hb2; rw [hV'_col_j']; linarith [hVP.2.2.2 b]
                  · have hsame : ∑ a : Fin m, V' a b = ∑ a : Fin m, V a b := by
                      simp only [V', hb1, hb2, and_false, ↓reduceIte, add_zero, sub_zero]
                    rw [hsame]; exact hVP.2.2.2 b
            have hV'_obj : obj V' = obj V := by
              simp only [obj]
              exact Finset.sum_congr rfl fun a _ => hV'_row a
            have hV'max : ∀ V'' ∈ P, obj V'' ≤ obj V' := fun V'' hV'' => by
              rw [hV'_obj]; exact hVmax V'' hV''
            have hi'_mem : i' ∈ Rseq V' k := hR_mono_pos V V' (fun a => (hV'_row a).symm) hV'_pos k hi'
            have hsat_j' := ih V' hV'P hV'max i' hi'_mem j' hEi'j'
            rw [hV'_col_j'] at hsat_j'
            linarith [hVP.2.2.2 j']
    -- Now fix `W` and take the fixed point `I = Rseq W k0`:
    have hR0_ne : (R0 W).Nonempty := by
      by_contra hempty
      rw [Finset.not_nonempty_iff_eq_empty] at hempty
      have hge : ∀ i, μ i ≤ ∑ j : Fin n, W i j := by
        intro i
        by_contra hlt
        push Not at hlt
        have : i ∈ R0 W := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hlt⟩
        rw [hempty] at this
        exact Finset.notMem_empty i this
      have : ∑ i : Fin m, μ i ≤ obj W := Finset.sum_le_sum fun i _ => hge i
      linarith
    have hR_mono : ∀ k, Rseq W k ⊆ Rseq W (k + 1) := fun k => by
      simp only [Rseq, Function.iterate_succ_apply', stepR]
      exact Finset.subset_union_left
    have hR0_sub : ∀ k, R0 W ⊆ Rseq W k := fun k => by
      induction k with
      | zero => exact Subset.rfl
      | succ k ih => exact ih.trans (hR_mono k)
    have hex_fp : ∃ k ≤ m, Rseq W (k + 1) = Rseq W k := by
      by_contra hno
      push Not at hno
      have hstrict : ∀ k ≤ m + 1, k ≤ (Rseq W k).card := by
        intro k hk
        induction k with
        | zero => omega
        | succ k ih =>
          have hlt : Rseq W k ⊂ Rseq W (k + 1) :=
            Finset.ssubset_iff_subset_ne.mpr ⟨hR_mono k, (hno k (by omega)).symm⟩
          have hcard := Finset.card_lt_card hlt
          have := ih (by omega)
          omega
      have hbig := hstrict (m + 1) le_rfl
      have hle_m : (Rseq W (m + 1)).card ≤ m := by
        simpa [Fintype.card_fin] using Finset.card_le_univ (Rseq W (m + 1))
      omega
    obtain ⟨k0, _, hfp⟩ := hex_fp
    let I : Finset (Fin m) := Rseq W k0
    let J : Finset (Fin n) := Finset.univ.filter (fun j => ∃ i ∈ I, E i j)
    have hJ_all_sat : ∀ j ∈ J, ∑ i : Fin m, W i j = ν j := by
      intro j hj
      obtain ⟨i, hiI, hEij⟩ := (Finset.mem_filter.mp hj).2
      exact hJ_sat k0 W hWP hWmax i hiI j hEij
    have houtside_zero : ∀ i : Fin m, i ∉ I → ∀ j ∈ J, W i j = 0 := by
      intro i hiI j hjJ
      by_contra hne0
      have hpos : 0 < W i j := lt_of_le_of_ne (hWP.1 i j) (Ne.symm hne0)
      obtain ⟨i', hi'I, hEi'j⟩ := (Finset.mem_filter.mp hjJ).2
      have hmem : i ∈ Rseq W (k0 + 1) := by
        simp only [Rseq, Function.iterate_succ_apply', stepR, Finset.mem_union, Finset.mem_filter,
          Finset.mem_univ, true_and]
        exact Or.inr ⟨i', hi'I, j, hEi'j, hpos⟩
      rw [hfp] at hmem
      exact hiI hmem
    have hJ_sum : ∑ j ∈ J, ν j = ∑ i ∈ I, ∑ j ∈ J, W i j := by
      calc ∑ j ∈ J, ν j = ∑ j ∈ J, ∑ i : Fin m, W i j :=
            Finset.sum_congr rfl fun j hj => (hJ_all_sat j hj).symm
        _ = ∑ j ∈ J, ∑ i ∈ I, W i j := by
            refine Finset.sum_congr rfl fun j hj => ?_
            rw [← Finset.sum_subset (Finset.subset_univ I)]
            intro i _ hiI
            exact houtside_zero i hiI j hj
        _ = ∑ i ∈ I, ∑ j ∈ J, W i j := Finset.sum_comm
    have hI_le : ∑ i ∈ I, ∑ j ∈ J, W i j ≤ ∑ i ∈ I, ∑ j : Fin n, W i j :=
      Finset.sum_le_sum fun i _ =>
        Finset.sum_le_univ_sum_of_nonneg fun j => hWP.1 i j
    obtain ⟨i0, hi0⟩ := hR0_ne
    have hi0_I : i0 ∈ I := hR0_sub k0 hi0
    have hi0_lt : ∑ j : Fin n, W i0 j < μ i0 := (Finset.mem_filter.mp hi0).2
    have hI_strict : ∑ i ∈ I, ∑ j : Fin n, W i j < ∑ i ∈ I, μ i :=
      Finset.sum_lt_sum (fun i _ => hWP.2.2.1 i) ⟨i0, hi0_I, hi0_lt⟩
    have hHallI := hHall I
    linarith
  -- Deduce row and column equalities from `obj W = ∑ i, μ i`:
  have hrow : ∀ i : Fin m, ∑ j : Fin n, W i j = μ i := by
    intro i
    by_contra hne
    have hlt : ∑ j : Fin n, W i j < μ i := lt_of_le_of_ne (hWP.2.2.1 i) hne
    have hsum_lt : obj W < ∑ i' : Fin m, μ i' :=
      Finset.sum_lt_sum (fun i' _ => hWP.2.2.1 i') ⟨i, Finset.mem_univ i, hlt⟩
    linarith
  have hcol : ∀ j : Fin n, ∑ i : Fin m, W i j = ν j := by
    intro j
    by_contra hne
    have hlt : ∑ i : Fin m, W i j < ν j := lt_of_le_of_ne (hWP.2.2.2 j) hne
    have hswap : obj W = ∑ j' : Fin n, ∑ i : Fin m, W i j' := Finset.sum_comm
    have hsum_lt : obj W < ∑ j' : Fin n, ν j' := by
      rw [hswap]
      exact Finset.sum_lt_sum (fun j' _ => hWP.2.2.2 j') ⟨j, Finset.mem_univ j, hlt⟩
    linarith
  exact ⟨W, hWP.1, hWP.2.1, hrow, hcol⟩

end Gap
