module
public import Mathlib.Tactic
public import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
@[expose] public noncomputable section
namespace Gap
open RealInnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

open Finset
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
variable {ι : Type*}

/-- Disjoint translates counted directly against any fine cover. -/
theorem separated_translates (P : E →ₗ[ℝ] F) (contract : ∀ z, ‖P z‖ ≤ ‖z‖)
    (L : Finset ι) (B C : Finset E) (base : ι → E) (out : ι → F)
    (p : F) (s r δ : ℝ)
    (err : ∀ i ∈ L, ‖P (base i) - out i‖ ≤ δ)
    (tube : ∀ x ∈ B, ‖P x - p‖ ≤ r)
    (sep : ∀ i ∈ L, ∀ j ∈ L, i ≠ j → 2*(s+r+δ) < ‖out i - out j‖)
    (fine : ∀ x ∈ B, ∀ y ∈ B, x ≠ y → 2*s < ‖x-y‖)
    (cov : ∀ i ∈ L, ∀ x ∈ B, ∃ z ∈ C, ‖base i+x-z‖ ≤ s) :
    L.card * B.card ≤ C.card := by
  classical
  let D := L ×ˢ B
  have hw (q : ι × E) (hq : q ∈ D) : ∃ z ∈ C, ‖base q.1+q.2-z‖ ≤ s :=
    cov _ (mem_product.mp hq).1 _ (mem_product.mp hq).2
  choose! c hc hnear using hw
  have coarse (i : ι) (x : E) (h : (i,x) ∈ D) :
      ‖out i+p-P (c (i,x))‖ ≤ s+r+δ := by
    obtain ⟨hi,hx⟩ := mem_product.mp h
    have h1 := (contract _).trans (hnear (i,x) h)
    simp only [map_sub,map_add] at h1
    have h2 := err i hi
    have h3 := tube x hx
    rw [norm_sub_rev] at h2 h3
    calc
      _ = ‖(P (base i)+P x-P (c (i,x))) + (p-P x) + (out i-P (base i))‖ := by
        congr 1; abel
      _ ≤ _ := (norm_add_le _ _).trans (add_le_add
        ((norm_add_le _ _).trans (add_le_add h1 h3)) h2)
  rw [← card_product]
  refine card_le_card_of_injOn c (fun q h => hc q h) ?_
  rintro ⟨i,x⟩ hx ⟨j,y⟩ hy h
  obtain ⟨hi,hx'⟩ := mem_product.mp hx
  obtain ⟨hj,hy'⟩ := mem_product.mp hy
  have hco := coarse i x hx
  rw [h] at hco
  have hij : i = j := by
    by_contra hn
    have hh := (norm_sub_le _ _).trans (add_le_add hco (coarse j y hy))
    rw [sub_sub_sub_cancel_right,add_sub_add_right_eq_sub] at hh
    linarith [sep i hi j hj hn]
  subst j
  have hf := hnear (i,x) hx
  rw [h] at hf
  have hh := (norm_sub_le _ _).trans (add_le_add hf (hnear (i,y) hy))
  simp only [sub_sub_sub_cancel_right,add_sub_add_left_eq_sub] at hh
  have : x = y := by
    by_contra hn
    linarith [fine x hx' y hy' hn]
  exact Prod.ext rfl this

/-- Scale change in (17). The projected cover has centers D. The fine
cover C contains every translate of U by a lifted output representative. -/
theorem coarse_projection (P : E →ₗ[ℝ] F) (contract : ∀ z, ‖P z‖ ≤ ‖z‖)
    (L : Finset ι) (U C : Finset E) (D : Finset F) (base : ι → E) (out : ι → F)
    (s r δ : ℝ) (hu : U.Nonempty)
    (proj : ∀ x ∈ U, ∃ p ∈ D, ‖P x-p‖ ≤ r)
    (err : ∀ i ∈ L, ‖P (base i)-out i‖ ≤ δ)
    (sep : ∀ i ∈ L, ∀ j ∈ L, i ≠ j → 2*(s+r+δ) < ‖out i-out j‖)
    (fine : ∀ x ∈ U, ∀ y ∈ U, x ≠ y → 2*s < ‖x-y‖)
    (cov : ∀ i ∈ L, ∀ x ∈ U, ∃ z ∈ C, ‖base i+x-z‖ ≤ s) :
    L.card * U.card ≤ D.card * C.card := by
  classical
  choose! label hd ht using proj
  obtain ⟨x,hx⟩ := hu
  let B := fun p => U.filter (fun y => label y = p)
  obtain ⟨p,hp,hmax⟩ := D.exists_max_image (fun p => (B p).card) ⟨_,hd x hx⟩
  have heavy : U.card ≤ D.card * (B p).card := by
    calc U.card = ∑ y ∈ D, (B y).card := card_eq_sum_card_fiberwise hd
         _ ≤ ∑ _y ∈ D, (B p).card := sum_le_sum hmax
         _ = _ := by simp
  have sub : B p ⊆ U := filter_subset _ _
  have count := separated_translates P contract L (B p) C base out p s r δ err
    (by
      intro y hy
      rw [← (mem_filter.mp hy).2]
      exact ht y (sub hy)) sep
    (fun y hy z hz => fine y (sub hy) z (sub hz)) (fun i hi y hy => cov i hi y (sub hy))
  calc
    _ ≤ L.card * (D.card * (B p).card) := Nat.mul_le_mul_left _ heavy
    _ = D.card * (L.card * (B p).card) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ count

/-- Normal translates in (37). No projected multiplicity is lost. -/
theorem normal_count (P : E →ₗ[ℝ] F) (contract : ∀ z, ‖P z‖ ≤ ‖z‖)
    (U T C : Finset E) (s : ℝ) (ht : ∀ x ∈ T, P x = 0)
    (sep : ∀ x ∈ U, ∀ y ∈ U, x ≠ y → 2*s < ‖P x-P y‖)
    (fine : ∀ x ∈ T, ∀ y ∈ T, x ≠ y → 2*s < ‖x-y‖)
    (cov : ∀ x ∈ U, ∀ y ∈ T, ∃ z ∈ C, ‖x+y-z‖ ≤ s) :
    U.card * T.card ≤ C.card := by
  exact separated_translates P contract U T C id P 0 s 0 0 (by simp)
    (by intro x hx; simp [ht x hx]) (by simpa using sep) fine cov

end Gap
