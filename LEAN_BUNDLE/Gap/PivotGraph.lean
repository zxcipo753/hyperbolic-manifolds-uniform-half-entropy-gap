module
public import Gap.CoveringSumsets
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Tactic

@[expose] public section

namespace Gap

open Finset


variable {Vtx : Type*} [DecidableEq Vtx]

/-- Edge occurrence probability under a finite parameter distribution `w : Ω → ℝ`. -/
def edgeProb {Ω α : Type*} [Fintype Ω] [DecidableEq α]
    (w : Ω → ℝ) (E : Ω → Finset α) (e : α) : ℝ :=
  ∑ ω : Ω, if e ∈ E ω then w ω else 0

/-- Popular edges occurring with probability at least `K^(-4)`. -/
noncomputable def popularEdges {Ω α : Type*} [Fintype Ω] [DecidableEq α]
    (U_prod : Finset α) (w : Ω → ℝ) (E : Ω → Finset α) (K : ℝ) : Finset α :=
  letI := Classical.decPred fun e => K⁻¹ ^ 4 ≤ edgeProb w E e
  U_prod.filter (fun e => K⁻¹ ^ 4 ≤ edgeProb w E e)

/-- Section 4.1 Step 1 (Pivot selection):
    if `|U ×ˢ V| ≤ K^2 M^2`, every parameter graph `E ω ⊆ U ×ˢ V` has at least `M^2 / K` edges,
    and `K ≥ 2`, then there exists a pivot `ω₀` whose graph contains at least `M^2 / (2 K)`
    popular edges (edges of probability `≥ K^(-4)`). -/
theorem exists_pivot_popular_edges {Ω : Type*} [Fintype Ω] [Nonempty Ω]
    {U V : Finset Vtx} {w : Ω → ℝ} {E : Ω → Finset (Vtx × Vtx)} {K M : ℝ}
    (hK : 2 ≤ K) (hM : 0 < M)
    (hw0 : ∀ ω, 0 ≤ w ω) (hw1 : ∑ ω : Ω, w ω = 1)
    (hsub : ∀ ω, E ω ⊆ U ×ˢ V)
    (hU : (U.card : ℝ) ≤ K * M) (hV : (V.card : ℝ) ≤ K * M)
    (hdense : ∀ ω, M ^ 2 / K ≤ ((E ω).card : ℝ)) :
    ∃ ω₀ : Ω, M ^ 2 / (2 * K) ≤ ((E ω₀ ∩ popularEdges (U ×ˢ V) w E K).card : ℝ) := by
  classical
  have hKpos : 0 < K := by linarith
  let pop := popularEdges (U ×ˢ V) w E K
  let nonpop := (U ×ˢ V) \ pop
  -- Expected total edges = `∑_{e ∈ U ×ˢ V} edgeProb w E e ≥ M^2 / K`:
  have hexp_eq : ∀ S : Finset (Vtx × Vtx), S ⊆ U ×ˢ V →
      ∑ ω : Ω, w ω * ((E ω ∩ S).card : ℝ) = ∑ e ∈ S, edgeProb w E e := by
    intro S _
    calc ∑ ω : Ω, w ω * ((E ω ∩ S).card : ℝ)
        = ∑ ω : Ω, ∑ e ∈ S, if e ∈ E ω then w ω else 0 := by
          refine Finset.sum_congr rfl fun ω _ => ?_
          rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
          congr 1
          have hfeq : S.filter (fun e => e ∈ E ω) = E ω ∩ S := by
            ext e; simp [and_comm]
          rw [hfeq]
      _ = ∑ e ∈ S, edgeProb w E e := Finset.sum_comm
  have htot : M ^ 2 / K ≤ ∑ ω : Ω, w ω * ((E ω).card : ℝ) := by
    calc M ^ 2 / K = (∑ ω : Ω, w ω) * (M ^ 2 / K) := by rw [hw1, one_mul]
      _ = ∑ ω : Ω, w ω * (M ^ 2 / K) := Finset.sum_mul _ _ _
      _ ≤ ∑ ω : Ω, w ω * ((E ω).card : ℝ) :=
          Finset.sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left (hdense ω) (hw0 ω)
  have hsplit : ∀ ω, ((E ω).card : ℝ) =
      ((E ω ∩ pop).card : ℝ) + ((E ω ∩ nonpop).card : ℝ) := by
    intro ω
    have hdisj : Disjoint (E ω ∩ pop) (E ω ∩ nonpop) :=
      Finset.disjoint_left.mpr fun e h1 h2 =>
        (Finset.mem_sdiff.mp (Finset.mem_inter.mp h2).2).2 (Finset.mem_inter.mp h1).2
    have hunion : (E ω ∩ pop) ∪ (E ω ∩ nonpop) = E ω := by
      ext e
      simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff, nonpop]
      constructor
      · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
      · intro he
        by_cases hp : e ∈ pop
        · exact Or.inl ⟨he, hp⟩
        · exact Or.inr ⟨he, hsub ω he, hp⟩
    have hcard : (E ω).card = (E ω ∩ pop).card + (E ω ∩ nonpop).card := by
      rw [← Finset.card_union_of_disjoint hdisj, hunion]
    exact_mod_cast hcard
  have hnonpop_exp : ∑ ω : Ω, w ω * ((E ω ∩ nonpop).card : ℝ) ≤ M ^ 2 / K ^ 2 := by
    rw [hexp_eq nonpop Finset.sdiff_subset]
    have hpt : ∀ e ∈ nonpop, edgeProb w E e ≤ K⁻¹ ^ 4 := by
      intro e he
      have h1 := Finset.mem_sdiff.mp he
      have hnot : ¬ (K⁻¹ ^ 4 ≤ edgeProb w E e) := by
        intro hge
        apply h1.2
        unfold pop popularEdges
        exact Finset.mem_filter.mpr ⟨h1.1, hge⟩
      linarith
    have hsum_le : ∑ e ∈ nonpop, edgeProb w E e ≤ (nonpop.card : ℝ) * K⁻¹ ^ 4 := by
      calc ∑ e ∈ nonpop, edgeProb w E e ≤ ∑ _e ∈ nonpop, K⁻¹ ^ 4 := Finset.sum_le_sum hpt
        _ = (nonpop.card : ℝ) * K⁻¹ ^ 4 := by rw [Finset.sum_const, nsmul_eq_mul]
    have hcard_le : (nonpop.card : ℝ) ≤ K ^ 2 * M ^ 2 := by
      have h1 : nonpop.card ≤ (U ×ˢ V).card := Finset.card_le_card Finset.sdiff_subset
      have h2 : ((U ×ˢ V).card : ℝ) = (U.card : ℝ) * (V.card : ℝ) := by
        rw [Finset.card_product]; push_cast; rfl
      have h3 : (nonpop.card : ℝ) ≤ (U.card : ℝ) * (V.card : ℝ) := by
        rw [← h2]; exact_mod_cast h1
      calc (nonpop.card : ℝ) ≤ (U.card : ℝ) * (V.card : ℝ) := h3
        _ ≤ (K * M) * (K * M) := mul_le_mul hU hV (by positivity) (by positivity)
        _ = K ^ 2 * M ^ 2 := by ring
    calc ∑ e ∈ nonpop, edgeProb w E e
        ≤ (nonpop.card : ℝ) * K⁻¹ ^ 4 := hsum_le
      _ ≤ (K ^ 2 * M ^ 2) * K⁻¹ ^ 4 := mul_le_mul_of_nonneg_right hcard_le (by positivity)
      _ = M ^ 2 / K ^ 2 := by field_simp [ne_of_gt hKpos]
  have hpop_exp : M ^ 2 / (2 * K) ≤ ∑ ω : Ω, w ω * ((E ω ∩ pop).card : ℝ) := by
    have hsum_split : ∑ ω : Ω, w ω * ((E ω).card : ℝ) =
        (∑ ω : Ω, w ω * ((E ω ∩ pop).card : ℝ)) + (∑ ω : Ω, w ω * ((E ω ∩ nonpop).card : ℝ)) := by
      simp_rw [hsplit, mul_add, Finset.sum_add_distrib]
    have hK2 : M ^ 2 / K ^ 2 ≤ M ^ 2 / (2 * K) := by
      apply div_le_div_of_nonneg_left (sq_nonneg M) (by positivity)
      nlinarith
    have hhalf : M ^ 2 / K - M ^ 2 / (2 * K) = M ^ 2 / (2 * K) := by ring
    linarith
  -- By averaging, some `ω₀` attains at least the expectation:
  by_contra hno
  push Not at hno
  have hlt : ∑ ω : Ω, w ω * ((E ω ∩ pop).card : ℝ) < M ^ 2 / (2 * K) := by
    have hex_pos : ∃ ω : Ω, 0 < w ω := by
      by_contra hall
      push Not at hall
      have hzero : ∑ ω : Ω, w ω = 0 :=
        Finset.sum_eq_zero fun ω _ => le_antisymm (hall ω) (hw0 ω)
      linarith
    obtain ⟨ω₁, hω₁⟩ := hex_pos
    have hstrict : ∑ ω : Ω, w ω * ((E ω ∩ pop).card : ℝ) < ∑ ω : Ω, w ω * (M ^ 2 / (2 * K)) :=
      Finset.sum_lt_sum (fun ω _ => mul_le_mul_of_nonneg_left (le_of_lt (hno ω)) (hw0 ω))
        ⟨ω₁, Finset.mem_univ ω₁, mul_lt_mul_of_pos_left (hno ω₁) hω₁⟩
    rw [← Finset.sum_mul, hw1, one_mul] at hstrict
    exact hstrict
  linarith

/-- Row-degree pruning (Section 4.1 Step 2):
    deleting rows of degree `< M / K^3` from a graph `Γ₀ ⊆ U ×ˢ V` with `|Γ₀| ≥ M^2 / (2K)`
    and `|U| ≤ K M` (`K ≥ 6`) leaves a subgraph `Γ ⊆ Γ₀` with `|Γ| ≥ M^2 / (3K)`
    where every surviving row has degree `≥ M / K^3`. -/
theorem prune_low_degree_rows {U V : Finset Vtx} {Γ₀ : Finset (Vtx × Vtx)} {K M : ℝ}
    (hK : 6 ≤ K) (hM : 0 < M)
    (hsub : Γ₀ ⊆ U ×ˢ V) (hU : (U.card : ℝ) ≤ K * M)
    (hcard : M ^ 2 / (2 * K) ≤ (Γ₀.card : ℝ)) :
    ∃ Γ : Finset (Vtx × Vtx), Γ ⊆ Γ₀ ∧
      M ^ 2 / (3 * K) ≤ (Γ.card : ℝ) ∧
      ∀ e ∈ Γ, M / K ^ 3 ≤ ((Γ.filter (fun e' => e'.1 = e.1)).card : ℝ) := by
  classical
  let deg : Vtx → ℕ := fun u => (Γ₀.filter (fun e => e.1 = u)).card
  let Γ : Finset (Vtx × Vtx) := Γ₀.filter (fun e => M / K ^ 3 ≤ (deg e.1 : ℝ))
  let bad : Finset (Vtx × Vtx) := Γ₀.filter (fun e => ¬ (M / K ^ 3 ≤ (deg e.1 : ℝ)))
  have hKpos : 0 < K := by linarith
  have hbad_card : (bad.card : ℝ) ≤ M ^ 2 / K ^ 2 := by
    have hpart : bad.card = ∑ u ∈ U.filter (fun u => ¬ (M / K ^ 3 ≤ (deg u : ℝ))), deg u := by
      have hdisj : (U.filter (fun u => ¬ (M / K ^ 3 ≤ (deg u : ℝ)))).biUnion
          (fun u => Γ₀.filter (fun e => e.1 = u)) = bad := by
        ext e
        simp only [Finset.mem_biUnion, Finset.mem_filter, bad]
        constructor
        · rintro ⟨u, ⟨_, hu⟩, he, rfl⟩
          exact ⟨he, hu⟩
        · rintro ⟨he, hdeg⟩
          exact ⟨e.1, ⟨(Finset.mem_product.mp (hsub he)).1, hdeg⟩, he, rfl⟩
      rw [← hdisj, Finset.card_biUnion]
      intro u₁ _ u₂ _ hne
      exact Finset.disjoint_left.mpr fun e h1 h2 =>
        hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
    have hle : (bad.card : ℝ) ≤
        ((U.filter (fun u => ¬ (M / K ^ 3 ≤ (deg u : ℝ)))).card : ℝ) * (M / K ^ 3) := by
      rw [hpart, Nat.cast_sum]
      calc ∑ u ∈ U.filter (fun u => ¬ (M / K ^ 3 ≤ (deg u : ℝ))), (deg u : ℝ)
          ≤ ∑ _u ∈ U.filter (fun u => ¬ (M / K ^ 3 ≤ (deg u : ℝ))), (M / K ^ 3) :=
            Finset.sum_le_sum fun u hu => le_of_lt (not_le.mp (Finset.mem_filter.mp hu).2)
        _ = ((U.filter (fun u => ¬ (M / K ^ 3 ≤ (deg u : ℝ)))).card : ℝ) * (M / K ^ 3) := by
            rw [Finset.sum_const, nsmul_eq_mul]
    have hUflt : ((U.filter (fun u => ¬ (M / K ^ 3 ≤ (deg u : ℝ)))).card : ℝ) ≤ K * M :=
      (Nat.cast_le.mpr (Finset.card_filter_le _ _)).trans hU
    calc (bad.card : ℝ) ≤ (K * M) * (M / K ^ 3) :=
          hle.trans (mul_le_mul_of_nonneg_right hUflt (by positivity))
      _ = M ^ 2 / K ^ 2 := by field_simp [ne_of_gt hKpos]
  have hsplit : Γ₀.card = Γ.card + bad.card :=
    (Finset.card_filter_add_card_filter_not _).symm
  have hΓ_card : M ^ 2 / (3 * K) ≤ (Γ.card : ℝ) := by
    have hsplitR : (Γ₀.card : ℝ) = (Γ.card : ℝ) + (bad.card : ℝ) := by exact_mod_cast hsplit
    have hK6 : M ^ 2 / K ^ 2 ≤ M ^ 2 / (6 * K) := by
      apply div_le_div_of_nonneg_left (sq_nonneg M) (by positivity)
      nlinarith
    have hsub3 : M ^ 2 / (2 * K) - M ^ 2 / (6 * K) = M ^ 2 / (3 * K) := by
      field_simp [ne_of_gt hKpos]; ring
    linarith
  refine ⟨Γ, Finset.filter_subset _ _, hΓ_card, fun e he => ?_⟩
  have hdeg_eq : Γ.filter (fun e' => e'.1 = e.1) = Γ₀.filter (fun e' => e'.1 = e.1) := by
    ext e'
    simp only [Finset.mem_filter, Γ]
    constructor
    · rintro ⟨⟨h1, _⟩, h2⟩; exact ⟨h1, h2⟩
    · rintro ⟨h1, h2⟩
      refine ⟨⟨h1, ?_⟩, h2⟩
      rw [h2]
      exact (Finset.mem_filter.mp he).2
  rw [hdeg_eq]
  exact (Finset.mem_filter.mp he).2

/-- Section 4.1 Steps 3–4 (Good-pair neighborhood `U₀`, `V₀`, and three-edge walk lower bound):
    given a bipartite graph `Γ ⊆ U ×ˢ V` with `|U|, |V| ≤ K M`, `|Γ| ≥ M^2 / (3 K)`,
    every surviving row of degree `≥ M / K^3`, and `K ≥ 16`, there exist `U₀ ⊆ U` and `V₀ ⊆ V`
    with `|U₀| ≥ M / K^4`, `|V₀| ≥ M / K^9`, `|Γ ∩ (U₀ ×ˢ V₀)| ≥ M^2 / K^8`, such that
    EVERY pair `(u, v) ∈ U₀ ×ˢ V₀` is joined by at least `M^2 / (2 K^49)` three-edge walks
    `(u, v₁, u₁, v)` in `Γ` (with `(u, v₁), (u₁, v₁), (u₁, v) ∈ Γ`). -/
theorem extract_pivot_three_edge_walks {U V : Finset Vtx} {Γ : Finset (Vtx × Vtx)} {K M : ℝ}
    (hK : 16 ≤ K) (hM : 0 < M)
    (hsub : Γ ⊆ U ×ˢ V)
    (hU : (U.card : ℝ) ≤ K * M) (hV : (V.card : ℝ) ≤ K * M)
    (hΓ : M ^ 2 / (3 * K) ≤ (Γ.card : ℝ))
    (hrow_deg : ∀ e ∈ Γ, M / K ^ 3 ≤ ((Γ.filter (fun e' => e'.1 = e.1)).card : ℝ)) :
    ∃ U₀ V₀ : Finset Vtx, U₀ ⊆ U ∧ V₀ ⊆ V ∧
      M / K ^ 4 ≤ (U₀.card : ℝ) ∧
      M / K ^ 9 ≤ (V₀.card : ℝ) ∧
      M ^ 2 / K ^ 8 ≤ ((Γ ∩ (U₀ ×ˢ V₀)).card : ℝ) ∧
      ∀ u ∈ U₀, ∀ v ∈ V₀,
        M ^ 2 / (2 * K ^ 49) ≤
          (((V ×ˢ U₀).filter (fun p => (u, p.1) ∈ Γ ∧ (p.2, p.1) ∈ Γ ∧ (p.2, v) ∈ Γ)).card : ℝ) := by
  classical
  have hKpos : 0 < K := by linarith
  let colN : Vtx → Finset Vtx := fun v => U.filter (fun u => (u, v) ∈ Γ)
  let rowN : Vtx → Finset Vtx := fun u => V.filter (fun v => (u, v) ∈ Γ)
  let commonN : Vtx × Vtx → Finset Vtx := fun p => V.filter (fun v => (p.1, v) ∈ Γ ∧ (p.2, v) ∈ Γ)
  let badPairs : Finset (Vtx × Vtx) := (U ×ˢ U).filter (fun p => ((commonN p).card : ℝ) < M / K ^ 40)
  -- Step A: `V_heavy` = columns of degree `≥ M / K^3` has size `≥ M / (4 K^2)`:
  let V_heavy : Finset Vtx := V.filter (fun v => M / K ^ 3 ≤ ((colN v).card : ℝ))
  have hsum_colN : ∑ v ∈ V, (colN v).card = Γ.card := by
    have hbi : Γ = V.biUnion (fun v => (colN v).image (fun u => (u, v))) := by
      ext ⟨u, v⟩
      simp only [Finset.mem_biUnion, Finset.mem_image, Finset.mem_filter, colN, Prod.mk.injEq]
      constructor
      · intro h
        exact ⟨v, (Finset.mem_product.mp (hsub h)).2, u, ⟨(Finset.mem_product.mp (hsub h)).1, h⟩, rfl, rfl⟩
      · rintro ⟨v', _, u', ⟨_, h⟩, rfl, rfl⟩
        exact h
    rw [hbi, Finset.card_biUnion]
    · refine Finset.sum_congr rfl fun v _ => ?_
      rw [Finset.card_image_of_injective _ (fun a b h => (Prod.mk.inj h).1)]
    · intro v₁ _ v₂ _ hne
      exact Finset.disjoint_left.mpr fun p h1 h2 => by
        rcases Finset.mem_image.mp h1 with ⟨_, _, rfl⟩
        rcases Finset.mem_image.mp h2 with ⟨_, _, heq⟩
        exact hne (Prod.mk.inj heq).2.symm
  have hVheavy_card : M / (4 * K ^ 2) ≤ (V_heavy.card : ℝ) := by
    have hsplit : (Γ.card : ℝ) =
        (∑ v ∈ V_heavy, ((colN v).card : ℝ)) + (∑ v ∈ V \ V_heavy, ((colN v).card : ℝ)) := by
      have h1 : Γ.card = ∑ v ∈ V_heavy, (colN v).card + ∑ v ∈ V \ V_heavy, (colN v).card := by
        rw [← hsum_colN, ← Finset.sum_union Finset.disjoint_sdiff,
          Finset.union_sdiff_of_subset (Finset.filter_subset _ _)]
      exact_mod_cast h1
    have hlight : ∑ v ∈ V \ V_heavy, ((colN v).card : ℝ) ≤ M ^ 2 / K ^ 2 := by
      calc ∑ v ∈ V \ V_heavy, ((colN v).card : ℝ)
          ≤ ∑ _v ∈ V \ V_heavy, (M / K ^ 3) :=
            Finset.sum_le_sum fun v hv => le_of_lt (not_le.mp (fun hge =>
              (Finset.mem_sdiff.mp hv).2 (Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hv).1, hge⟩)))
        _ = ((V \ V_heavy).card : ℝ) * (M / K ^ 3) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (K * M) * (M / K ^ 3) := mul_le_mul_of_nonneg_right
            ((Nat.cast_le.mpr (Finset.card_le_card Finset.sdiff_subset)).trans hV) (by positivity)
        _ = M ^ 2 / K ^ 2 := by field_simp [ne_of_gt hKpos]
    have hheavy_ub : ∑ v ∈ V_heavy, ((colN v).card : ℝ) ≤ (V_heavy.card : ℝ) * (K * M) := by
      calc ∑ v ∈ V_heavy, ((colN v).card : ℝ)
          ≤ ∑ _v ∈ V_heavy, (K * M) := Finset.sum_le_sum fun v _ =>
            (Nat.cast_le.mpr (Finset.card_filter_le _ _)).trans hU
        _ = (V_heavy.card : ℝ) * (K * M) := by rw [Finset.sum_const, nsmul_eq_mul]
    have hK_gap : M ^ 2 / K ^ 2 ≤ M ^ 2 / (12 * K) := by
      apply div_le_div_of_nonneg_left (sq_nonneg M) (by positivity)
      nlinarith
    have hdiff : M ^ 2 / (4 * K) ≤ (V_heavy.card : ℝ) * (K * M) := by
      have : M ^ 2 / (3 * K) - M ^ 2 / (12 * K) = M ^ 2 / (4 * K) := by
        field_simp [ne_of_gt hKpos]; ring
      linarith
    have hKM_pos : 0 < K * M := by positivity
    have hdiv : (M ^ 2 / (4 * K)) / (K * M) ≤ (V_heavy.card : ℝ) :=
      (div_le_iff₀ hKM_pos).mpr hdiff
    have hsimp : (M ^ 2 / (4 * K)) / (K * M) = M / (4 * K ^ 2) := by
      field_simp [ne_of_gt hKpos, ne_of_gt hM]
    rwa [hsimp] at hdiv
  -- Step B: Double-count bad pairs across column neighborhoods:
  have hbad_double : ∑ v ∈ V, (((colN v ×ˢ colN v) ∩ badPairs).card : ℝ) ≤ M ^ 3 / K ^ 38 := by
    have heq : ∑ v ∈ V, ((colN v ×ˢ colN v) ∩ badPairs).card =
        ∑ p ∈ badPairs, (commonN p).card := by
      calc ∑ v ∈ V, ((colN v ×ˢ colN v) ∩ badPairs).card
          = ∑ v ∈ V, ∑ p ∈ badPairs, if p ∈ colN v ×ˢ colN v then 1 else 0 := by
            refine Finset.sum_congr rfl fun v _ => ?_
            rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one]
            congr 1; ext p; simp [and_comm]
        _ = ∑ p ∈ badPairs, ∑ v ∈ V, if p ∈ colN v ×ˢ colN v then 1 else 0 := Finset.sum_comm
        _ = ∑ p ∈ badPairs, (commonN p).card := by
            refine Finset.sum_congr rfl fun p hp => ?_
            rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one]
            congr 1; ext v
            have hpU := Finset.mem_product.mp (Finset.mem_filter.mp hp).1
            simp only [Finset.mem_filter, Finset.mem_product, colN, commonN]
            tauto
    have hsumR : ∑ v ∈ V, (((colN v ×ˢ colN v) ∩ badPairs).card : ℝ) =
        ∑ p ∈ badPairs, ((commonN p).card : ℝ) := by exact_mod_cast heq
    rw [hsumR]
    calc ∑ p ∈ badPairs, ((commonN p).card : ℝ)
        ≤ ∑ _p ∈ badPairs, (M / K ^ 40) :=
          Finset.sum_le_sum fun p hp => le_of_lt (Finset.mem_filter.mp hp).2
      _ = (badPairs.card : ℝ) * (M / K ^ 40) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (K ^ 2 * M ^ 2) * (M / K ^ 40) := by
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          have h1 : (badPairs.card : ℝ) ≤ ((U ×ˢ U).card : ℝ) :=
            Nat.cast_le.mpr (Finset.card_filter_le _ _)
          have h2 : ((U ×ˢ U).card : ℝ) = (U.card : ℝ) * (U.card : ℝ) := by
            rw [Finset.card_product]; push_cast; rfl
          rw [h2] at h1
          calc (badPairs.card : ℝ) ≤ (U.card : ℝ) * (U.card : ℝ) := h1
            _ ≤ (K * M) * (K * M) := mul_le_mul hU hU (by positivity) (by positivity)
            _ = K ^ 2 * M ^ 2 := by ring
      _ = M ^ 3 / K ^ 38 := by field_simp [ne_of_gt hKpos]
  -- Pick `v* ∈ V_heavy` minimizing bad pairs in `colN v*`:
  have hVh_ne : V_heavy.Nonempty := by
    by_contra hempty
    rw [Finset.not_nonempty_iff_eq_empty] at hempty
    rw [hempty, Finset.card_empty, Nat.cast_zero] at hVheavy_card
    have : 0 < M / (4 * K ^ 2) := by positivity
    linarith
  have hex_vstar : ∃ vstar ∈ V_heavy,
      (((colN vstar ×ˢ colN vstar) ∩ badPairs).card : ℝ) ≤ M ^ 2 / K ^ 30 := by
    by_contra hno
    push Not at hno
    have hlo : (V_heavy.card : ℝ) * (M ^ 2 / K ^ 30) <
        ∑ v ∈ V_heavy, (((colN v ×ˢ colN v) ∩ badPairs).card : ℝ) := by
      have : (V_heavy.card : ℝ) * (M ^ 2 / K ^ 30) = ∑ _v ∈ V_heavy, (M ^ 2 / K ^ 30) := by
        rw [Finset.sum_const, nsmul_eq_mul]
      rw [this]
      exact Finset.sum_lt_sum_of_nonempty hVh_ne hno
    have hsubV : ∑ v ∈ V_heavy, (((colN v ×ˢ colN v) ∩ badPairs).card : ℝ) ≤
        ∑ v ∈ V, (((colN v ×ˢ colN v) ∩ badPairs).card : ℝ) :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => by positivity
    have hcmp : M ^ 3 / K ^ 38 ≤ (M / (4 * K ^ 2)) * (M ^ 2 / K ^ 30) := by
      have h1 : (M / (4 * K ^ 2)) * (M ^ 2 / K ^ 30) = M ^ 3 / (4 * K ^ 32) := by ring
      rw [h1]
      apply div_le_div_of_nonneg_left (by positivity) (by positivity)
      have hK6 : 4 ≤ K ^ 6 := by
        calc (4 : ℝ) ≤ 16 := by norm_num
          _ ≤ K := hK
          _ = K ^ 1 := (pow_one K).symm
          _ ≤ K ^ 6 := pow_le_pow_right₀ (by linarith) (by norm_num)
      calc 4 * K ^ 32 ≤ K ^ 6 * K ^ 32 := mul_le_mul_of_nonneg_right hK6 (by positivity)
        _ = K ^ 38 := by rw [← pow_add]
    have hlo2 : (M / (4 * K ^ 2)) * (M ^ 2 / K ^ 30) ≤ (V_heavy.card : ℝ) * (M ^ 2 / K ^ 30) :=
      mul_le_mul_of_nonneg_right hVheavy_card (by positivity)
    linarith
  obtain ⟨vstar, hvstar, hvstar_bad⟩ := hex_vstar
  let U₁ : Finset Vtx := colN vstar
  have hU₁_sub : U₁ ⊆ U := Finset.filter_subset _ _
  have hU₁_card : M / K ^ 3 ≤ (U₁.card : ℝ) := (Finset.mem_filter.mp hvstar).2
  -- Step C: Delete rows in `U₁` with `> M / K^10` bad partners in `U₁` to get `U₀`:
  let badPartnerCount : Vtx → ℕ := fun u => (U₁.filter (fun u' => (u, u') ∈ badPairs)).card
  let U₀ : Finset Vtx := U₁.filter (fun u => (badPartnerCount u : ℝ) ≤ M / K ^ 10)
  let U₁_del : Finset Vtx := U₁ \ U₀
  have hU₁_del_card : (U₁_del.card : ℝ) ≤ M / K ^ 20 := by
    have hsum_bp : ∑ u ∈ U₁, badPartnerCount u = ((U₁ ×ˢ U₁) ∩ badPairs).card := by
      have hbi : (U₁ ×ˢ U₁) ∩ badPairs =
          U₁.biUnion (fun u => (U₁.filter (fun u' => (u, u') ∈ badPairs)).image (fun u' => (u, u'))) := by
        ext ⟨a, b⟩
        simp only [Finset.mem_inter, Finset.mem_product, Finset.mem_biUnion, Finset.mem_image,
          Finset.mem_filter, Prod.mk.injEq]
        constructor
        · rintro ⟨⟨ha, hb⟩, hab⟩
          exact ⟨a, ha, b, ⟨hb, hab⟩, rfl, rfl⟩
        · rintro ⟨a', ha', b', ⟨hb', hab⟩, rfl, rfl⟩
          exact ⟨⟨ha', hb'⟩, hab⟩
      rw [hbi, Finset.card_biUnion]
      · refine Finset.sum_congr rfl fun u _ => ?_
        rw [Finset.card_image_of_injective _ (fun a b h => (Prod.mk.inj h).2)]
      · intro u₁ _ u₂ _ hne
        exact Finset.disjoint_left.mpr fun p h1 h2 => by
          rcases Finset.mem_image.mp h1 with ⟨_, _, rfl⟩
          rcases Finset.mem_image.mp h2 with ⟨_, _, heq⟩
          exact hne (Prod.mk.inj heq).1.symm
    have h1 : (U₁_del.card : ℝ) * (M / K ^ 10) ≤ ∑ u ∈ U₁_del, (badPartnerCount u : ℝ) := by
      rw [← nsmul_eq_mul, ← Finset.sum_const]
      apply Finset.sum_le_sum
      intro u hu
      have hnot : ¬ ((badPartnerCount u : ℝ) ≤ M / K ^ 10) := fun hle =>
        (Finset.mem_sdiff.mp hu).2 (Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hu).1, hle⟩)
      exact le_of_lt (not_le.mp hnot)
    have h2 : ∑ u ∈ U₁_del, (badPartnerCount u : ℝ) ≤ M ^ 2 / K ^ 30 := by
      have hsub_sum : ∑ u ∈ U₁_del, (badPartnerCount u : ℝ) ≤ ∑ u ∈ U₁, (badPartnerCount u : ℝ) :=
        Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset fun _ _ _ => by positivity
      have heqR : ∑ u ∈ U₁, (badPartnerCount u : ℝ) = (((U₁ ×ˢ U₁) ∩ badPairs).card : ℝ) := by
        exact_mod_cast hsum_bp
      linarith
    have hpos10 : 0 < M / K ^ 10 := by positivity
    rw [le_div_iff₀ (by positivity : 0 < K ^ 20)]
    have hmul : (U₁_del.card : ℝ) * (M / K ^ 10) ≤ M ^ 2 / K ^ 30 := h1.trans h2
    have hdiv : (U₁_del.card : ℝ) ≤ (M ^ 2 / K ^ 30) / (M / K ^ 10) :=
      (le_div_iff₀ hpos10).mpr hmul
    have hsimp : (M ^ 2 / K ^ 30) / (M / K ^ 10) = M / K ^ 20 := by
      field_simp [ne_of_gt hKpos, ne_of_gt hM]
    rw [hsimp] at hdiv
    exact (le_div_iff₀ (by positivity : 0 < K ^ 20)).mp hdiv
  have hU₀_card : M / K ^ 4 ≤ (U₀.card : ℝ) := by
    have hsplit : (U₁.card : ℝ) = (U₀.card : ℝ) + (U₁_del.card : ℝ) := by
      have : U₁.card = U₀.card + U₁_del.card := by
        rw [← Finset.card_union_of_disjoint Finset.disjoint_sdiff,
          Finset.union_sdiff_of_subset (Finset.filter_subset _ _)]
      exact_mod_cast this
    have hK_diff : M / K ^ 4 + M / K ^ 20 ≤ M / K ^ 3 := by
      have h1 : M / K ^ 20 ≤ M / K ^ 4 := by
        apply div_le_div_of_nonneg_left (le_of_lt hM) (by positivity)
        exact pow_le_pow_right₀ (by linarith) (by norm_num)
      have h2 : 2 * (M / K ^ 4) ≤ M / K ^ 3 := by
        rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by positivity)]
        have : 2 * M * K ^ 3 ≤ M * K ^ 4 := by
          have : (2 : ℝ) ≤ K := by linarith
          calc 2 * M * K ^ 3 = M * K ^ 3 * 2 := by ring
            _ ≤ M * K ^ 3 * K := mul_le_mul_of_nonneg_left this (by positivity)
            _ = M * K ^ 4 := by ring
        linarith
      linarith
    linarith
  -- Step D: Define `V₀` = columns with `≥ M / K^9` neighbors in `U₁`:
  let V₀ : Finset Vtx := V.filter (fun v => M / K ^ 9 ≤ ((colN v ∩ U₁).card : ℝ))
  have hU₁_edges : M ^ 2 / K ^ 6 ≤ ((Γ ∩ (U₁ ×ˢ V)).card : ℝ) := by
    have hpart : (Γ ∩ (U₁ ×ˢ V)).card = ∑ u ∈ U₁, (Γ.filter (fun e => e.1 = u)).card := by
      have hbi : Γ ∩ (U₁ ×ˢ V) = U₁.biUnion (fun u => Γ.filter (fun e => e.1 = u)) := by
        ext ⟨a, b⟩
        simp only [Finset.mem_inter, Finset.mem_product, Finset.mem_biUnion, Finset.mem_filter]
        constructor
        · rintro ⟨hΓab, ha, _⟩; exact ⟨a, ha, hΓab, rfl⟩
        · rintro ⟨u, hu, hΓab, rfl⟩; exact ⟨hΓab, hu, (Finset.mem_product.mp (hsub hΓab)).2⟩
      rw [hbi, Finset.card_biUnion]
      intro u₁ _ u₂ _ hne
      exact Finset.disjoint_left.mpr fun e h1 h2 =>
        hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
    have hpartR : ((Γ ∩ (U₁ ×ˢ V)).card : ℝ) = ∑ u ∈ U₁, ((Γ.filter (fun e => e.1 = u)).card : ℝ) := by
      exact_mod_cast hpart
    rw [hpartR]
    have hdegU₁ : ∀ u ∈ U₁, M / K ^ 3 ≤ ((Γ.filter (fun e => e.1 = u)).card : ℝ) := by
      intro u hu
      exact hrow_deg (u, vstar) (Finset.mem_filter.mp hu).2
    calc M ^ 2 / K ^ 6 = (M / K ^ 3) * (M / K ^ 3) := by ring
      _ ≤ (U₁.card : ℝ) * (M / K ^ 3) := mul_le_mul_of_nonneg_right hU₁_card (by positivity)
      _ = ∑ _u ∈ U₁, (M / K ^ 3) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ u ∈ U₁, ((Γ.filter (fun e => e.1 = u)).card : ℝ) := Finset.sum_le_sum hdegU₁
  have hU₀V₀_edges : M ^ 2 / K ^ 8 ≤ ((Γ ∩ (U₀ ×ˢ V₀)).card : ℝ) := by
    have hcover : Γ ∩ (U₁ ×ˢ V) ⊆ (Γ ∩ (U₀ ×ˢ V₀)) ∪ (U₁_del ×ˢ V) ∪ (Γ ∩ (U₁ ×ˢ (V \ V₀))) := by
      intro ⟨u, v⟩ h
      rcases Finset.mem_inter.mp h with ⟨hΓuv, huv⟩
      rcases Finset.mem_product.mp huv with ⟨huU₁, hvV⟩
      by_cases hu0 : u ∈ U₀
      · by_cases hv0 : v ∈ V₀
        · exact Finset.mem_union_left _ (Finset.mem_union_left _
            (Finset.mem_inter.mpr ⟨hΓuv, Finset.mem_product.mpr ⟨hu0, hv0⟩⟩))
        · exact Finset.mem_union_right _
            (Finset.mem_inter.mpr ⟨hΓuv, Finset.mem_product.mpr ⟨huU₁, Finset.mem_sdiff.mpr ⟨hvV, hv0⟩⟩⟩)
      · exact Finset.mem_union_left _ (Finset.mem_union_right _
          (Finset.mem_product.mpr ⟨Finset.mem_sdiff.mpr ⟨huU₁, hu0⟩, hvV⟩))
    have hcard_cov : ((Γ ∩ (U₁ ×ˢ V)).card : ℝ) ≤
        ((Γ ∩ (U₀ ×ˢ V₀)).card : ℝ) + ((U₁_del ×ˢ V).card : ℝ) +
        ((Γ ∩ (U₁ ×ˢ (V \ V₀))).card : ℝ) := by
      have h1 : (Γ ∩ (U₁ ×ˢ V)).card ≤
          (Γ ∩ (U₀ ×ˢ V₀)).card + (U₁_del ×ˢ V).card + (Γ ∩ (U₁ ×ˢ (V \ V₀))).card :=
        (Finset.card_le_card hcover).trans ((Finset.card_union_le _ _).trans
          (Nat.add_le_add_right (Finset.card_union_le _ _) _))
      exact_mod_cast h1
    have hdel1 : ((U₁_del ×ˢ V).card : ℝ) ≤ M ^ 2 / K ^ 19 := by
      rw [Finset.card_product, Nat.cast_mul]
      calc (U₁_del.card : ℝ) * (V.card : ℝ)
          ≤ (M / K ^ 20) * (K * M) := mul_le_mul hU₁_del_card hV (by positivity) (by positivity)
        _ = M ^ 2 / K ^ 19 := by field_simp [ne_of_gt hKpos]
    have hdel2 : ((Γ ∩ (U₁ ×ˢ (V \ V₀))).card : ℝ) ≤ M ^ 2 / K ^ 8 := by
      have hpart : (Γ ∩ (U₁ ×ˢ (V \ V₀))).card = ∑ v ∈ V \ V₀, (colN v ∩ U₁).card := by
        have hbi : Γ ∩ (U₁ ×ˢ (V \ V₀)) =
            (V \ V₀).biUnion (fun v => (colN v ∩ U₁).image (fun u => (u, v))) := by
          ext ⟨a, b⟩
          simp only [Finset.mem_inter, Finset.mem_product, Finset.mem_biUnion, Finset.mem_image,
            Finset.mem_filter, colN, Prod.mk.injEq]
          constructor
          · rintro ⟨hΓab, haU₁, hb⟩
            exact ⟨b, hb, a, ⟨⟨hU₁_sub haU₁, hΓab⟩, haU₁⟩, rfl, rfl⟩
          · rintro ⟨b', hb', a', ⟨⟨_, hΓab⟩, ha'U₁⟩, rfl, rfl⟩
            exact ⟨hΓab, ha'U₁, hb'⟩
        rw [hbi, Finset.card_biUnion]
        · refine Finset.sum_congr rfl fun v _ => ?_
          rw [Finset.card_image_of_injective _ (fun a b h => (Prod.mk.inj h).1)]
        · intro v₁ _ v₂ _ hne
          exact Finset.disjoint_left.mpr fun p h1 h2 => by
            rcases Finset.mem_image.mp h1 with ⟨_, _, rfl⟩
            rcases Finset.mem_image.mp h2 with ⟨_, _, heq⟩
            exact hne (Prod.mk.inj heq).2.symm
      rw [show ((Γ ∩ (U₁ ×ˢ (V \ V₀))).card : ℝ) = ∑ v ∈ V \ V₀, ((colN v ∩ U₁).card : ℝ) by exact_mod_cast hpart]
      calc ∑ v ∈ V \ V₀, ((colN v ∩ U₁).card : ℝ)
          ≤ ∑ _v ∈ V \ V₀, (M / K ^ 9) := Finset.sum_le_sum fun v hv =>
            le_of_lt (not_le.mp (fun hge =>
              (Finset.mem_sdiff.mp hv).2 (Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hv).1, hge⟩)))
        _ = ((V \ V₀).card : ℝ) * (M / K ^ 9) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (K * M) * (M / K ^ 9) := mul_le_mul_of_nonneg_right
            ((Nat.cast_le.mpr (Finset.card_le_card Finset.sdiff_subset)).trans hV) (by positivity)
        _ = M ^ 2 / K ^ 8 := by field_simp [ne_of_gt hKpos]
    have hK_slack : 2 * (M ^ 2 / K ^ 8) + M ^ 2 / K ^ 19 ≤ M ^ 2 / K ^ 6 := by
      have h1 : M ^ 2 / K ^ 19 ≤ M ^ 2 / K ^ 8 := by
        apply div_le_div_of_nonneg_left (sq_nonneg M) (by positivity)
        exact pow_le_pow_right₀ (by linarith) (by norm_num)
      have h2 : 3 * (M ^ 2 / K ^ 8) ≤ M ^ 2 / K ^ 6 := by
        rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by positivity)]
        have h3K2 : 3 ≤ K ^ 2 := by nlinarith
        calc 3 * M ^ 2 * K ^ 6 = M ^ 2 * K ^ 6 * 3 := by ring
          _ ≤ M ^ 2 * K ^ 6 * K ^ 2 := mul_le_mul_of_nonneg_left h3K2 (by positivity)
          _ = M ^ 2 * K ^ 8 := by ring
      linarith
    linarith
  have hV₀_card : M / K ^ 9 ≤ (V₀.card : ℝ) := by
    have hle : ((Γ ∩ (U₀ ×ˢ V₀)).card : ℝ) ≤ (K * M) * (V₀.card : ℝ) := by
      have h1 : (Γ ∩ (U₀ ×ˢ V₀)).card ≤ (U₀ ×ˢ V₀).card := Finset.card_le_card Finset.inter_subset_right
      have h2 : ((U₀ ×ˢ V₀).card : ℝ) = (U₀.card : ℝ) * (V₀.card : ℝ) := by
        rw [Finset.card_product, Nat.cast_mul]
      have hU₀_le : (U₀.card : ℝ) ≤ K * M :=
        (Nat.cast_le.mpr (Finset.card_le_card ((Finset.filter_subset _ _).trans hU₁_sub))).trans hU
      calc ((Γ ∩ (U₀ ×ˢ V₀)).card : ℝ) ≤ (U₀.card : ℝ) * (V₀.card : ℝ) := by rw [← h2]; exact_mod_cast h1
        _ ≤ (K * M) * (V₀.card : ℝ) := mul_le_mul_of_nonneg_right hU₀_le (by positivity)
    rw [div_le_iff₀ (by positivity : 0 < K ^ 9)]
    have hmul : M ^ 2 / K ^ 8 ≤ K * M * (V₀.card : ℝ) := hU₀V₀_edges.trans hle
    have hKM_pos : 0 < K * M := by positivity
    have hdiv : (M ^ 2 / K ^ 8) / (K * M) ≤ (V₀.card : ℝ) := (div_le_iff₀' hKM_pos).mpr hmul
    have hsimp : (M ^ 2 / K ^ 8) / (K * M) = M / K ^ 9 := by
      field_simp [ne_of_gt hKpos, ne_of_gt hM]
    rw [hsimp] at hdiv
    exact (div_le_iff₀ (by positivity : 0 < K ^ 9)).mp hdiv
  -- Step E: Count three-edge walks for every `(u, v) ∈ U₀ × V₀`:
  refine ⟨U₀, V₀, (Finset.filter_subset _ _).trans hU₁_sub, Finset.filter_subset _ _,
    hU₀_card, hV₀_card, hU₀V₀_edges, fun u hu v hv => ?_⟩
  let goodU₁ : Finset Vtx := (colN v ∩ U₀).filter (fun u₁ => (u, u₁) ∉ badPairs)
  have hgood_card : M / (2 * K ^ 9) ≤ (goodU₁.card : ℝ) := by
    have hcov : colN v ∩ U₁ ⊆ goodU₁ ∪ U₁_del ∪ U₁.filter (fun u₁ => (u, u₁) ∈ badPairs) := by
      intro u₁ hu₁
      rcases Finset.mem_inter.mp hu₁ with ⟨hcol, hU₁⟩
      by_cases hu0 : u₁ ∈ U₀
      · by_cases hbad : (u, u₁) ∈ badPairs
        · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hU₁, hbad⟩)
        · exact Finset.mem_union_left _ (Finset.mem_union_left _
            (Finset.mem_filter.mpr ⟨Finset.mem_inter.mpr ⟨hcol, hu0⟩, hbad⟩))
      · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hU₁, hu0⟩))
    have hcard_le : ((colN v ∩ U₁).card : ℝ) ≤
        (goodU₁.card : ℝ) + (U₁_del.card : ℝ) + (badPartnerCount u : ℝ) := by
      have h1 : (colN v ∩ U₁).card ≤ goodU₁.card + U₁_del.card + badPartnerCount u :=
        (Finset.card_le_card hcov).trans ((Finset.card_union_le _ _).trans
          (Nat.add_le_add_right (Finset.card_union_le _ _) _))
      exact_mod_cast h1
    have hv_deg : M / K ^ 9 ≤ ((colN v ∩ U₁).card : ℝ) := (Finset.mem_filter.mp hv).2
    have hu_bp : (badPartnerCount u : ℝ) ≤ M / K ^ 10 := (Finset.mem_filter.mp hu).2
    have hK_half : M / K ^ 10 + M / K ^ 20 ≤ M / (2 * K ^ 9) := by
      have h1 : M / K ^ 20 ≤ M / K ^ 10 := by
        apply div_le_div_of_nonneg_left (le_of_lt hM) (by positivity)
        exact pow_le_pow_right₀ (by linarith) (by norm_num)
      have h2 : 2 * (M / K ^ 10) ≤ M / (2 * K ^ 9) := by
        rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by positivity)]
        have h4K : (4 : ℝ) ≤ K := by linarith
        calc 2 * M * (2 * K ^ 9) = M * K ^ 9 * 4 := by ring
          _ ≤ M * K ^ 9 * K := mul_le_mul_of_nonneg_left h4K (by positivity)
          _ = M * K ^ 10 := by ring
      linarith
    have hsplit_half : M / K ^ 9 - M / (2 * K ^ 9) = M / (2 * K ^ 9) := by ring
    linarith
  -- For each `u₁ ∈ goodU₁`, `(u, u₁) ∉ badPairs` and `u, u₁ ∈ U`, so `|commonN (u, u₁)| ≥ M / K^40`:
  have hwalks_sub : goodU₁.biUnion (fun u₁ => (commonN (u, u₁)).image (fun v₁ => (v₁, u₁))) ⊆
      (V ×ˢ U₀).filter (fun p => (u, p.1) ∈ Γ ∧ (p.2, p.1) ∈ Γ ∧ (p.2, v) ∈ Γ) := by
    intro ⟨v₁, u₁⟩ h
    rcases Finset.mem_biUnion.mp h with ⟨u₁', hu₁', himg⟩
    rcases Finset.mem_image.mp himg with ⟨v₁', hv₁', heq⟩
    rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
    have hv₁_mem := Finset.mem_filter.mp hv₁'
    have hu₁_mem := Finset.mem_inter.mp (Finset.mem_filter.mp hu₁').1
    exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hv₁_mem.1, hu₁_mem.2⟩,
      hv₁_mem.2.1, hv₁_mem.2.2, (Finset.mem_filter.mp hu₁_mem.1).2⟩
  have hbi_card : (goodU₁.biUnion (fun u₁ => (commonN (u, u₁)).image (fun v₁ => (v₁, u₁)))).card =
      ∑ u₁ ∈ goodU₁, (commonN (u, u₁)).card := by
    rw [Finset.card_biUnion]
    · refine Finset.sum_congr rfl fun u₁ _ => ?_
      rw [Finset.card_image_of_injective _ (fun a b h => (Prod.mk.inj h).1)]
    · intro a _ b _ hne
      exact Finset.disjoint_left.mpr fun p h1 h2 => by
        rcases Finset.mem_image.mp h1 with ⟨_, _, rfl⟩
        rcases Finset.mem_image.mp h2 with ⟨_, _, heq⟩
        exact hne (Prod.mk.inj heq).2.symm
  have hsum_walks : M ^ 2 / (2 * K ^ 49) ≤ ∑ u₁ ∈ goodU₁, ((commonN (u, u₁)).card : ℝ) := by
    have hge40 : ∀ u₁ ∈ goodU₁, M / K ^ 40 ≤ ((commonN (u, u₁)).card : ℝ) := by
      intro u₁ hu₁
      have huU : u ∈ U := hU₁_sub (Finset.filter_subset _ _ hu)
      have hu₁U : u₁ ∈ U := hU₁_sub (Finset.filter_subset _ _ (Finset.mem_inter.mp (Finset.mem_filter.mp hu₁).1).2)
      have hnot : (u, u₁) ∉ badPairs := (Finset.mem_filter.mp hu₁).2
      by_contra hlt
      push Not at hlt
      exact hnot (Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨huU, hu₁U⟩, hlt⟩)
    calc M ^ 2 / (2 * K ^ 49) = (M / (2 * K ^ 9)) * (M / K ^ 40) := by ring
      _ ≤ (goodU₁.card : ℝ) * (M / K ^ 40) := mul_le_mul_of_nonneg_right hgood_card (by positivity)
      _ = ∑ _u₁ ∈ goodU₁, (M / K ^ 40) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ u₁ ∈ goodU₁, ((commonN (u, u₁)).card : ℝ) := Finset.sum_le_sum hge40
  have hle_final : ∑ u₁ ∈ goodU₁, ((commonN (u, u₁)).card : ℝ) ≤
      (((V ×ˢ U₀).filter (fun p => (u, p.1) ∈ Γ ∧ (p.2, p.1) ∈ Γ ∧ (p.2, v) ∈ Γ)).card : ℝ) := by
    have h1 := Finset.card_le_card hwalks_sub
    rw [hbi_card] at h1
    exact_mod_cast h1
  exact hsum_walks.trans hle_final


/-- Section 4.1: if a subset `E₀ ⊆ U₀ ×ˢ V₀` of popular edges has size `≥ M^2 / K^8`,
    each popular edge has probability `≥ K^(-4)`, and every parameter has `≤ K^2 M^2` edges
    in `U₀ ×ˢ V₀`, then the event `Z = {ω | |E ω ∩ (U₀ ×ˢ V₀)| ≥ M^2 / K^20}` has
    probability at least `K^(-15)` (for `K ≥ 2`). -/
theorem retained_parameter_prob {Ω : Type*} [Fintype Ω]
    {U₀ V₀ : Finset Vtx} {E₀ : Finset (Vtx × Vtx)} {w : Ω → ℝ} {E : Ω → Finset (Vtx × Vtx)} {K M : ℝ}
    (hK : 2 ≤ K) (hM : 0 < M)
    (hw0 : ∀ ω, 0 ≤ w ω) (hw1 : ∑ ω : Ω, w ω = 1)
    (hE₀_sub : E₀ ⊆ U₀ ×ˢ V₀)
    (hE₀_card : M ^ 2 / K ^ 8 ≤ (E₀.card : ℝ))
    (hpop : ∀ e ∈ E₀, K⁻¹ ^ 4 ≤ edgeProb w E e)
    (hmax : ∀ ω, ((E ω ∩ (U₀ ×ˢ V₀)).card : ℝ) ≤ K ^ 2 * M ^ 2) :
    K⁻¹ ^ 15 ≤ ∑ ω ∈ Finset.univ.filter (fun ω => M ^ 2 / K ^ 20 ≤ ((E ω ∩ (U₀ ×ˢ V₀)).card : ℝ)), w ω := by
  classical
  have hKpos : 0 < K := by linarith
  let Z := Finset.univ.filter (fun ω : Ω => M ^ 2 / K ^ 20 ≤ ((E ω ∩ (U₀ ×ˢ V₀)).card : ℝ))
  -- Expected size of `E ω ∩ (U₀ ×ˢ V₀)` is at least `|E₀| * K^(-4) ≥ M^2 / K^12`:
  have hexp_ge : M ^ 2 / K ^ 12 ≤ ∑ ω : Ω, w ω * ((E ω ∩ (U₀ ×ˢ V₀)).card : ℝ) := by
    have hle1 : ∑ ω : Ω, w ω * ((E ω ∩ E₀).card : ℝ) ≤
        ∑ ω : Ω, w ω * ((E ω ∩ (U₀ ×ˢ V₀)).card : ℝ) :=
      Finset.sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left
        (Nat.cast_le.mpr (Finset.card_le_card (Finset.inter_subset_inter_left hE₀_sub))) (hw0 ω)
    have heq : ∑ ω : Ω, w ω * ((E ω ∩ E₀).card : ℝ) = ∑ e ∈ E₀, edgeProb w E e := by
      calc ∑ ω : Ω, w ω * ((E ω ∩ E₀).card : ℝ)
          = ∑ ω : Ω, ∑ e ∈ E₀, if e ∈ E ω then w ω else 0 := by
            refine Finset.sum_congr rfl fun ω _ => ?_
            rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
            have hfeq : E₀.filter (fun e => e ∈ E ω) = E ω ∩ E₀ := by
              ext e; simp [and_comm]
            rw [hfeq]
        _ = ∑ e ∈ E₀, edgeProb w E e := Finset.sum_comm
    have hE₀_lb : M ^ 2 / K ^ 12 ≤ ∑ e ∈ E₀, edgeProb w E e := by
      calc M ^ 2 / K ^ 12 = (M ^ 2 / K ^ 8) * K⁻¹ ^ 4 := by field_simp [ne_of_gt hKpos]
        _ ≤ (E₀.card : ℝ) * K⁻¹ ^ 4 := mul_le_mul_of_nonneg_right hE₀_card (by positivity)
        _ = ∑ _e ∈ E₀, K⁻¹ ^ 4 := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ e ∈ E₀, edgeProb w E e := Finset.sum_le_sum hpop
    linarith
  -- Upper bound by splitting into `Z` and `Zᶜ`:
  have hexp_ub : ∑ ω : Ω, w ω * ((E ω ∩ (U₀ ×ˢ V₀)).card : ℝ) ≤
      (∑ ω ∈ Z, w ω) * (K ^ 2 * M ^ 2) + M ^ 2 / K ^ 20 := by
    rw [← Finset.sum_add_sum_compl Z]
    have hZ : ∑ ω ∈ Z, w ω * ((E ω ∩ (U₀ ×ˢ V₀)).card : ℝ) ≤ (∑ ω ∈ Z, w ω) * (K ^ 2 * M ^ 2) := by
      rw [Finset.sum_mul]
      exact Finset.sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left (hmax ω) (hw0 ω)
    have hZc : ∑ ω ∈ Zᶜ, w ω * ((E ω ∩ (U₀ ×ˢ V₀)).card : ℝ) ≤ M ^ 2 / K ^ 20 := by
      calc ∑ ω ∈ Zᶜ, w ω * ((E ω ∩ (U₀ ×ˢ V₀)).card : ℝ)
          ≤ ∑ ω ∈ Zᶜ, w ω * (M ^ 2 / K ^ 20) := Finset.sum_le_sum fun ω hω => by
            have hnot : ¬ (M ^ 2 / K ^ 20 ≤ ((E ω ∩ (U₀ ×ˢ V₀)).card : ℝ)) := by
              intro hle
              exact (Finset.mem_compl.mp hω) (Finset.mem_filter.mpr ⟨Finset.mem_univ ω, hle⟩)
            exact mul_le_mul_of_nonneg_left (le_of_lt (not_le.mp hnot)) (hw0 ω)
        _ = (∑ ω ∈ Zᶜ, w ω) * (M ^ 2 / K ^ 20) := (Finset.sum_mul _ _ _).symm
        _ ≤ 1 * (M ^ 2 / K ^ 20) := mul_le_mul_of_nonneg_right
            (by rw [← hw1]; exact Finset.sum_le_univ_sum_of_nonneg hw0) (by positivity)
        _ = M ^ 2 / K ^ 20 := one_mul _
    linarith
  -- Deduce `(∑ ω ∈ Z, w ω) ≥ K^(-15)`:
  have hslack : M ^ 2 / K ^ 20 + K⁻¹ ^ 15 * (K ^ 2 * M ^ 2) ≤ M ^ 2 / K ^ 12 := by
    have h1 : K⁻¹ ^ 15 * (K ^ 2 * M ^ 2) = M ^ 2 / K ^ 13 := by
      field_simp [ne_of_gt hKpos]
    rw [h1]
    have h2 : M ^ 2 / K ^ 20 ≤ M ^ 2 / K ^ 13 := by
      apply div_le_div_of_nonneg_left (sq_nonneg M) (by positivity)
      exact pow_le_pow_right₀ (by linarith) (by norm_num)
    have h3 : 2 * (M ^ 2 / K ^ 13) ≤ M ^ 2 / K ^ 12 := by
      rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by positivity)]
      calc 2 * M ^ 2 * K ^ 12 = M ^ 2 * K ^ 12 * 2 := by ring
        _ ≤ M ^ 2 * K ^ 12 * K := mul_le_mul_of_nonneg_left hK (by positivity)
        _ = M ^ 2 * K ^ 13 := by ring
    linarith
  have hKM2 : 0 < K ^ 2 * M ^ 2 := by positivity
  nlinarith

end Gap
