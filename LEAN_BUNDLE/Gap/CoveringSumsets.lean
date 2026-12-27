module
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.Group.Pointwise.Finset.Basic
public import Mathlib.Algebra.Group.Pointwise.Finset.BigOperators
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Data.Int.Basic
public import Mathlib.Tactic

@[expose] public section

namespace Gap

open Finset Pointwise


/-- Exact Ruzsa triangle inequality in any commutative group:
    `|A - C| * |B| ≤ |A - B| * |B - C|`. -/
theorem ruzsa_triangle {G : Type*} [AddCommGroup G] [DecidableEq G]
    (A B C : Finset G) :
    (A - C).card * B.card ≤ (A - B).card * (B - C).card := by
  classical
  have hrep : ∀ d ∈ A - C, ∃ a ∈ A, ∃ c ∈ C, a - c = d := by
    intro d hd
    rcases Finset.mem_sub.mp hd with ⟨a, ha, c, hc, rfl⟩
    exact ⟨a, ha, c, hc, rfl⟩
  choose aRep haRep cRep hcRep hdiff using hrep
  let φ : (A - C) × B → (A - B) × (B - C) := fun p =>
    (⟨aRep p.1.1 p.1.2 - p.2.1, Finset.sub_mem_sub (haRep p.1.1 p.1.2) p.2.2⟩,
     ⟨p.2.1 - cRep p.1.1 p.1.2, Finset.sub_mem_sub p.2.2 (hcRep p.1.1 p.1.2)⟩)
  have hinj : Function.Injective φ := by
    rintro ⟨⟨d₁, hd₁⟩, ⟨b₁, hb₁⟩⟩ ⟨⟨d₂, hd₂⟩, ⟨b₂, hb₂⟩⟩ heq
    have h1 : aRep d₁ hd₁ - b₁ = aRep d₂ hd₂ - b₂ := by
      have := congrArg (fun x => x.1.1) heq
      simpa [φ] using this
    have h2 : b₁ - cRep d₁ hd₁ = b₂ - cRep d₂ hd₂ := by
      have := congrArg (fun x => x.2.1) heq
      simpa [φ] using this
    have hd : d₁ = d₂ := by
      calc d₁ = aRep d₁ hd₁ - cRep d₁ hd₁ := (hdiff d₁ hd₁).symm
        _ = (aRep d₁ hd₁ - b₁) + (b₁ - cRep d₁ hd₁) := by abel
        _ = (aRep d₂ hd₂ - b₂) + (b₂ - cRep d₂ hd₂) := by rw [h1, h2]
        _ = aRep d₂ hd₂ - cRep d₂ hd₂ := by abel
        _ = d₂ := hdiff d₂ hd₂
    subst hd
    have hb : b₁ = b₂ := by
      have : aRep d₁ hd₁ - b₁ = aRep d₁ hd₁ - b₂ := h1
      exact sub_right_inj.mp this
    subst hb
    rfl
  have hcard := Fintype.card_le_of_injective φ hinj
  simpa [Fintype.card_prod, Fintype.card_coe] using hcard

/-- Petridis lemma (Section 4.2): if nonempty `A' ⊆ A` minimizes `|A' + B| / |A'|`,
    then for every finite `C`, `|A' + B + C| * |A'| ≤ |A' + B| * |A' + C|`. -/
theorem petridis_lemma {G : Type*} [AddCommGroup G] [DecidableEq G]
    (A' B C : Finset G) (_hA' : A'.Nonempty)
    (hmin : ∀ X : Finset G, X.Nonempty → X ⊆ A' →
      (A' + B).card * X.card ≤ (X + B).card * A'.card) :
    (A' + B + C).card * A'.card ≤ (A' + B).card * (A' + C).card := by
  classical
  induction C using Finset.induction_on with
  | empty =>
    simp
  | insert c C hc ih =>
    let E : Finset G := A'.filter (fun a => a + c ∈ A' + C)
    let F : Finset G := A'.filter (fun a => a + c ∉ A' + C)
    have hEF_disj : Disjoint E F := Finset.disjoint_filter.mpr (fun _ _ h1 h2 => h2 h1)
    have hEF_union : E ∪ F = A' := Finset.filter_union_filter_not_eq _ A'
    have hcard_EF : E.card + F.card = A'.card := by
      rw [← Finset.card_union_of_disjoint hEF_disj, hEF_union]
    have hAC_eq : A' + insert c C = (A' + C) ∪ (F + {c}) := by
      ext x
      simp only [Finset.mem_add, Finset.mem_insert, Finset.mem_union, Finset.mem_singleton,
        Finset.mem_filter, F]
      constructor
      · rintro ⟨a, ha, y, hy, rfl⟩
        rcases hy with hyc | hc'
        · subst hyc
          by_cases hmem : a + y ∈ A' + C
          · left; exact Finset.mem_add.mp hmem
          · right; exact ⟨a, ⟨ha, fun h => hmem (Finset.mem_add.mpr h)⟩, y, rfl, rfl⟩
        · left; exact ⟨a, ha, y, hc', rfl⟩
      · rintro (⟨a, ha, y, hy, rfl⟩ | ⟨a, ⟨ha, _⟩, y, hy, rfl⟩)
        · exact ⟨a, ha, y, Or.inr hy, rfl⟩
        · exact ⟨a, ha, y, Or.inl hy, rfl⟩
    have hAC_disj : Disjoint (A' + C) (F + {c}) := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      rcases Finset.mem_add.mp hx2 with ⟨a, ha, y, hy, rfl⟩
      have hyc : y = c := Finset.mem_singleton.mp hy
      subst hyc
      exact (Finset.mem_filter.mp ha).2 hx1
    have hadd_sing : ∀ (S : Finset G) (g : G), (S + {g}).card = S.card := by
      intro S g
      have heq : S + {g} = S.image (· + g) := by
        ext x
        simp only [Finset.mem_add, Finset.mem_singleton, Finset.mem_image]
        constructor
        · rintro ⟨y, hy, z, rfl, rfl⟩; exact ⟨y, hy, rfl⟩
        · rintro ⟨y, hy, rfl⟩; exact ⟨y, hy, g, rfl, rfl⟩
      rw [heq, Finset.card_image_of_injective _ (add_left_injective g)]
    have hFc_card : (F + {c}).card = F.card := hadd_sing F c
    have hAC_card : (A' + insert c C).card = (A' + C).card + F.card := by
      rw [hAC_eq, Finset.card_union_of_disjoint hAC_disj, hFc_card]
    -- Inclusion for `A' + B + insert c C`:
    have hABC_sub : A' + B + insert c C ⊆ (A' + B + C) ∪ (((A' + B) \ (E + B)) + {c}) := by
      intro x hx
      rcases Finset.mem_add.mp hx with ⟨y, hy, z, hz, rfl⟩
      rcases Finset.mem_insert.mp hz with rfl | hzC
      · by_cases hyEB : y ∈ E + B
        · apply Finset.mem_union_left
          rcases Finset.mem_add.mp hyEB with ⟨a, haE, b, hb, rfl⟩
          have hac : a + z ∈ A' + C := (Finset.mem_filter.mp haE).2
          rcases Finset.mem_add.mp hac with ⟨a', ha', c', hc', heq⟩
          rw [show a + b + z = (a' + b) + c' by
            calc a + b + z = (a + z) + b := by abel
              _ = (a' + c') + b := by rw [← heq]
              _ = (a' + b) + c' := by abel]
          exact Finset.add_mem_add (Finset.add_mem_add ha' hb) hc'
        · apply Finset.mem_union_right
          exact Finset.add_mem_add (Finset.mem_sdiff.mpr ⟨hy, hyEB⟩) (Finset.mem_singleton_self z)
      · apply Finset.mem_union_left
        exact Finset.add_mem_add hy hzC
    have hEB_sub : E + B ⊆ A' + B := Finset.add_subset_add_right (Finset.filter_subset _ _)
    have hnew_card : (((A' + B) \ (E + B)) + {c}).card = (A' + B).card - (E + B).card := by
      rw [hadd_sing, Finset.card_sdiff_of_subset hEB_sub]
    have hstep_card : (A' + B + insert c C).card ≤
        (A' + B + C).card + ((A' + B).card - (E + B).card) := by
      calc (A' + B + insert c C).card
          ≤ ((A' + B + C) ∪ (((A' + B) \ (E + B)) + {c})).card := Finset.card_le_card hABC_sub
        _ ≤ (A' + B + C).card + (((A' + B) \ (E + B)) + {c}).card := Finset.card_union_le _ _
        _ = (A' + B + C).card + ((A' + B).card - (E + B).card) := by rw [hnew_card]
    have hdiff_bound : ((A' + B).card - (E + B).card) * A'.card ≤ (A' + B).card * F.card := by
      by_cases hEne : E.Nonempty
      · have hminE := hmin E hEne (Finset.filter_subset _ _)
        have hle_EB : (E + B).card ≤ (A' + B).card := Finset.card_le_card hEB_sub
        zify [hle_EB] at hminE ⊢
        have hEFz : (E.card : ℤ) + (F.card : ℤ) = (A'.card : ℤ) := by exact_mod_cast hcard_EF
        nlinarith
      · rw [Finset.not_nonempty_iff_eq_empty] at hEne
        have hE0 : E.card = 0 := by simp [hEne]
        have hEB0 : (E + B).card = 0 := by simp [hEne]
        rw [hEB0, Nat.sub_zero]
        have hFA : F.card = A'.card := by omega
        rw [hFA]
    rw [hAC_card, mul_add]
    calc (A' + B + insert c C).card * A'.card
        ≤ ((A' + B + C).card + ((A' + B).card - (E + B).card)) * A'.card :=
          Nat.mul_le_mul_right _ hstep_card
      _ = (A' + B + C).card * A'.card + ((A' + B).card - (E + B).card) * A'.card := by ring
      _ ≤ (A' + B).card * (A' + C).card + (A' + B).card * F.card := Nat.add_le_add ih hdiff_bound

/-- Existence of a nonempty minimizer `A' ⊆ A` of `|A' + B| / |A'|`. -/
theorem exists_petridis_minimizer {G : Type*} [AddCommGroup G] [DecidableEq G]
    (A B : Finset G) (hA : A.Nonempty) :
    ∃ A' : Finset G, A'.Nonempty ∧ A' ⊆ A ∧
      ∀ X : Finset G, X.Nonempty → X ⊆ A →
        (A' + B).card * X.card ≤ (X + B).card * A'.card := by
  classical
  let S : Finset (Finset G) := (A.powerset).filter Finset.Nonempty
  have hSne : S.Nonempty := ⟨A, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr Subset.rfl, hA⟩⟩
  let f : Finset G → ℚ := fun X => ((X + B).card : ℚ) / (X.card : ℚ)
  obtain ⟨A', hA'S, hA'min⟩ := Finset.exists_min_image S f hSne
  have hA'sub : A' ⊆ A := Finset.mem_powerset.mp (Finset.mem_filter.mp hA'S).1
  have hA'ne : A'.Nonempty := (Finset.mem_filter.mp hA'S).2
  refine ⟨A', hA'ne, hA'sub, fun X hXne hXsub => ?_⟩
  have hXS : X ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hXsub, hXne⟩
  have hq := hA'min X hXS
  have hA'pos : (0 : ℚ) < (A'.card : ℚ) := Nat.cast_pos.mpr hA'ne.card_pos
  have hXpos : (0 : ℚ) < (X.card : ℚ) := Nat.cast_pos.mpr hXne.card_pos
  have hmul : ((A' + B).card : ℚ) * (X.card : ℚ) ≤ ((X + B).card : ℚ) * (A'.card : ℚ) := by
    exact (div_le_div_iff₀ hA'pos hXpos).mp hq
  exact_mod_cast hmul

/-- Iterated Petridis bound: `|A' + k·B| * |A'|^k ≤ |A' + B|^k * |A'|` (written over `ℝ`). -/
theorem petridis_iterated {G : Type*} [AddCommGroup G] [DecidableEq G]
    (A' B : Finset G) (hA' : A'.Nonempty)
    (hmin : ∀ X : Finset G, X.Nonempty → X ⊆ A' →
      (A' + B).card * X.card ≤ (X + B).card * A'.card) :
    ∀ k : ℕ, ((A' + k • B).card : ℝ) ≤
      (((A' + B).card : ℝ) / (A'.card : ℝ)) ^ k * (A'.card : ℝ) := by
  intro k
  induction k with
  | zero =>
    have h0 : A' + (0 : ℕ) • B = A' := by simp
    rw [h0, pow_zero, one_mul]
  | succ k ih =>
    have hpos : (0 : ℝ) < (A'.card : ℝ) := Nat.cast_pos.mpr hA'.card_pos
    have hsucc : A' + (k + 1) • B = A' + B + k • B := by
      rw [succ_nsmul, add_comm (k • B) B, ← add_assoc]
    rw [hsucc]
    have hpet : ((A' + B + k • B).card : ℝ) * (A'.card : ℝ) ≤
        ((A' + B).card : ℝ) * ((A' + k • B).card : ℝ) := by
      exact_mod_cast petridis_lemma A' B (k • B) hA' hmin
    have hdiv : ((A' + B + k • B).card : ℝ) ≤
        (((A' + B).card : ℝ) / (A'.card : ℝ)) * ((A' + k • B).card : ℝ) := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hpos]
      exact hpet
    calc ((A' + B + k • B).card : ℝ)
        ≤ (((A' + B).card : ℝ) / (A'.card : ℝ)) * ((A' + k • B).card : ℝ) := hdiv
      _ ≤ (((A' + B).card : ℝ) / (A'.card : ℝ)) *
          ((((A' + B).card : ℝ) / (A'.card : ℝ)) ^ k * (A'.card : ℝ)) := by
            apply mul_le_mul_of_nonneg_left ih
            positivity
      _ = (((A' + B).card : ℝ) / (A'.card : ℝ)) ^ (k + 1) * (A'.card : ℝ) := by
            rw [pow_succ', mul_assoc]

/-- Plünnecke–Ruzsa multiple-sum inequality (Section 4.2):
    for nonempty `A` and `k` finite sets `B_1, ..., B_k` with `|A + B_j| ≤ K_max`,
    `|∑_{j=1}^k B_j| ≤ |A| * (k * K_max / |A|)^k`. -/
theorem plunnecke_ruzsa_multi {G : Type*} [AddCommGroup G] [DecidableEq G]
    {k : ℕ} (A : Finset G) (B : Fin k → Finset G) (K_max : ℝ)
    (hA : A.Nonempty) (hK : 0 ≤ K_max)
    (hB : ∀ j : Fin k, ((A + B j).card : ℝ) ≤ K_max) :
    ((Finset.univ.sum B).card : ℝ) ≤
      (A.card : ℝ) * ((k : ℝ) * K_max / (A.card : ℝ)) ^ k := by
  classical
  let Bunion : Finset G := Finset.univ.biUnion B
  obtain ⟨A', hA'ne, hA'sub, hA'min⟩ := exists_petridis_minimizer A Bunion hA
  have hmin' : ∀ X : Finset G, X.Nonempty → X ⊆ A' →
      (A' + Bunion).card * X.card ≤ (X + Bunion).card * A'.card :=
    fun X hXne hXsub => hA'min X hXne (hXsub.trans hA'sub)
  have hiter := petridis_iterated A' Bunion hA'ne hmin' k
  -- First show `|∑ B_j| ≤ |A' + k • Bunion|`:
  have hsum_sub : Finset.univ.sum B ⊆ k • Bunion := by
    have haux : ∀ (s : Finset (Fin k)), s.sum B ⊆ s.card • Bunion := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp
      | insert j s hj ih =>
        rw [Finset.sum_insert hj, Finset.card_insert_of_notMem hj, succ_nsmul']
        have hBj : B j ⊆ Bunion := Finset.subset_biUnion_of_mem B (Finset.mem_univ j)
        exact Finset.add_subset_add hBj ih
    simpa using haux Finset.univ
  have hle_A' : ((Finset.univ.sum B).card : ℝ) ≤ ((A' + k • Bunion).card : ℝ) := by
    obtain ⟨a0, ha0⟩ := hA'ne
    have htrans : ({a0} + Finset.univ.sum B) ⊆ A' + k • Bunion :=
      Finset.add_subset_add (Finset.singleton_subset_iff.mpr ha0) hsum_sub
    have hcard_eq : ({a0} + Finset.univ.sum B).card = (Finset.univ.sum B).card := by
      have heq : {a0} + Finset.univ.sum B = (Finset.univ.sum B).image (a0 + ·) := by
        ext x
        simp only [Finset.mem_add, Finset.mem_singleton, Finset.mem_image]
        constructor
        · rintro ⟨y, rfl, z, hz, rfl⟩; exact ⟨z, hz, rfl⟩
        · rintro ⟨z, hz, rfl⟩; exact ⟨a0, rfl, z, hz, rfl⟩
      rw [heq, Finset.card_image_of_injective _ (add_right_injective a0)]
    exact_mod_cast (hcard_eq ▸ Finset.card_le_card htrans)
  -- Bound `|A' + Bunion| / |A'| ≤ k * K_max / |A|`:
  have hratio : ((A' + Bunion).card : ℝ) / (A'.card : ℝ) ≤
      (k : ℝ) * K_max / (A.card : ℝ) := by
    have hA'pos : (0 : ℝ) < (A'.card : ℝ) := Nat.cast_pos.mpr hA'ne.card_pos
    have hApos : (0 : ℝ) < (A.card : ℝ) := Nat.cast_pos.mpr hA.card_pos
    have hleA : ((A' + Bunion).card : ℝ) / (A'.card : ℝ) ≤
        ((A + Bunion).card : ℝ) / (A.card : ℝ) := by
      rw [div_le_div_iff₀ hA'pos hApos]
      exact_mod_cast hA'min A hA Subset.rfl
    have hAB_sub : A + Bunion ⊆ Finset.univ.biUnion (fun j : Fin k => A + B j) := by
      intro x hx
      rcases Finset.mem_add.mp hx with ⟨a, ha, b, hb, rfl⟩
      rcases Finset.mem_biUnion.mp hb with ⟨j, _, hbj⟩
      exact Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ j, Finset.add_mem_add ha hbj⟩
    have hAB_card : ((A + Bunion).card : ℝ) ≤ (k : ℝ) * K_max := by
      have h1 : (A + Bunion).card ≤ ∑ j : Fin k, (A + B j).card :=
        (Finset.card_le_card hAB_sub).trans Finset.card_biUnion_le
      have h2 : ((A + Bunion).card : ℝ) ≤ ∑ j : Fin k, ((A + B j).card : ℝ) := by exact_mod_cast h1
      have h3 : ∑ j : Fin k, ((A + B j).card : ℝ) ≤ ∑ _j : Fin k, K_max :=
        Finset.sum_le_sum fun j _ => hB j
      simpa using h2.trans h3
    exact hleA.trans (div_le_div_of_nonneg_right hAB_card (le_of_lt hApos))
  have hA'leA : (A'.card : ℝ) ≤ (A.card : ℝ) := by exact_mod_cast Finset.card_le_card hA'sub
  have hratio_nn : 0 ≤ ((A' + Bunion).card : ℝ) / (A'.card : ℝ) := by positivity
  calc ((Finset.univ.sum B).card : ℝ)
      ≤ ((A' + k • Bunion).card : ℝ) := hle_A'
    _ ≤ (((A' + Bunion).card : ℝ) / (A'.card : ℝ)) ^ k * (A'.card : ℝ) := hiter
    _ ≤ ((k : ℝ) * K_max / (A.card : ℝ)) ^ k * (A.card : ℝ) :=
        mul_le_mul (pow_le_pow_left₀ hratio_nn hratio k) hA'leA (by positivity) (by positivity)
    _ = (A.card : ℝ) * ((k : ℝ) * K_max / (A.card : ℝ)) ^ k := mul_comm _ _

/-- Exact sign-switch inequality (Section 4.2):
    `|A - B| * |A| * |B| ≤ 4 * |A + B|^3` (using `k = 2` Plünnecke–Ruzsa + Ruzsa triangle). -/
theorem finite_sign_switch {G : Type*} [AddCommGroup G] [DecidableEq G]
    (A B : Finset G) (hA : A.Nonempty) (hB : B.Nonempty) :
    ((A - B).card : ℝ) * (A.card : ℝ) * (B.card : ℝ) ≤ 4 * ((A + B).card : ℝ) ^ 3 := by
  classical
  -- First bound `|B + B| ≤ |A| * (2 * |A + B| / |A|)^2 = 4 * |A + B|^2 / |A|`:
  have hBB : ((B + B).card : ℝ) ≤ 4 * ((A + B).card : ℝ) ^ 2 / (A.card : ℝ) := by
    have hpr := plunnecke_ruzsa_multi (k := 2) A (fun _ => B) ((A + B).card : ℝ) hA (by positivity)
      (fun _ => le_rfl)
    have hsum2 : Finset.univ.sum (fun _ : Fin 2 => B) = B + B := by
      rw [Fin.sum_univ_two]
    rw [hsum2] at hpr
    have hApos : (A.card : ℝ) ≠ 0 := ne_of_gt (Nat.cast_pos.mpr hA.card_pos)
    calc ((B + B).card : ℝ)
        ≤ (A.card : ℝ) * ((2 : ℝ) * ((A + B).card : ℝ) / (A.card : ℝ)) ^ 2 := hpr
      _ = 4 * ((A + B).card : ℝ) ^ 2 / (A.card : ℝ) := by field_simp; ring
  -- Apply Ruzsa triangle to `A, -B, B`: `|A - B| * |-B| ≤ |A - (-B)| * |-B - B|`
  have htri := ruzsa_triangle A (-B) B
  have hnegB_card : (-B).card = B.card := Finset.card_neg B
  have hA_sub_negB : A - (-B) = A + B := by
    ext x
    simp only [Finset.mem_sub, Finset.mem_neg, Finset.mem_add]
    constructor
    · rintro ⟨a, ha, _, ⟨b, hb, rfl⟩, rfl⟩
      exact ⟨a, ha, b, hb, by abel⟩
    · rintro ⟨a, ha, b, hb, rfl⟩
      exact ⟨a, ha, -b, ⟨b, hb, rfl⟩, by abel⟩
  have hnegB_sub_B : (-B) - B = -(B + B) := by
    ext x
    simp only [Finset.mem_sub, Finset.mem_neg, Finset.mem_add]
    constructor
    · rintro ⟨_, ⟨b1, hb1, rfl⟩, b2, hb2, rfl⟩
      exact ⟨b1 + b2, ⟨b1, hb1, b2, hb2, rfl⟩, by abel⟩
    · rintro ⟨_, ⟨b1, hb1, b2, hb2, rfl⟩, rfl⟩
      exact ⟨-b1, ⟨b1, hb1, rfl⟩, b2, hb2, by abel⟩
  rw [hnegB_card, hA_sub_negB, hnegB_sub_B, Finset.card_neg] at htri
  have htriR : ((A - B).card : ℝ) * (B.card : ℝ) ≤ ((A + B).card : ℝ) * ((B + B).card : ℝ) := by
    exact_mod_cast htri
  have hApos : (0 : ℝ) < (A.card : ℝ) := Nat.cast_pos.mpr hA.card_pos
  have hBpos : (0 : ℝ) < (B.card : ℝ) := Nat.cast_pos.mpr hB.card_pos
  calc ((A - B).card : ℝ) * (A.card : ℝ) * (B.card : ℝ)
      = ((A - B).card : ℝ) * (B.card : ℝ) * (A.card : ℝ) := by ring
    _ ≤ ((A + B).card : ℝ) * ((B + B).card : ℝ) * (A.card : ℝ) :=
        mul_le_mul_of_nonneg_right htriR (le_of_lt hApos)
    _ ≤ ((A + B).card : ℝ) * (4 * ((A + B).card : ℝ) ^ 2 / (A.card : ℝ)) * (A.card : ℝ) := by
        apply mul_le_mul_of_nonneg_right
        · exact mul_le_mul_of_nonneg_left hBB (by positivity)
        · exact le_of_lt hApos
    _ = 4 * ((A + B).card : ℝ) ^ 3 := by
        field_simp [ne_of_gt hApos]

end Gap
