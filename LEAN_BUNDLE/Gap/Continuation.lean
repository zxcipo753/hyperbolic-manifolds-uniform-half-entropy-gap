module
public import Mathlib.Tactic
@[expose] public section
namespace Gap
open Set Filter Topology

/-- Section 7. Only positive starts and strictly admissible intervals are tested. -/
theorem continuation {f : ℝ → ℝ} {c k α : ℝ}
    (hcont : Continuous f) (hmono : MonotoneOn f (Icc 0 1))
    (hcap : ∀ a b, 0 ≤ a → a ≤ b → b ≤ 1 → f b - f a ≤ k*(b-a))
    (hc : 0 < c) (hck : c < k) (hα : 0 < α)
    (localGain : ∀ a l, 0 < l → l < a → l < α → a + 2*l < 1 →
      (∀ t ∈ Icc 0 l, c*t ≤ f (a+t) - f a) → k*l ≤ f (a+l) - f a)
    {r t : ℝ} (hr : 0 < r) (hrt : r < t) (ht : t < 1)
    (hstart : f r - c*r < f t - c*t) :
    ∃ a ∈ Ico r t, ∀ y ∈ Icc a 1, f y - f a = k*(y-a) := by
  obtain ⟨a, ha, hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr hrt.le)
    (hcont.sub (continuous_const.mul continuous_id) : Continuous (fun x => f x - c*x)).continuousOn
  have hr' : f a - c*a ≤ f r - c*r := hmin (left_mem_Icc.mpr hrt.le)
  have hat : a < t := lt_of_le_of_ne ha.2 (by intro h; subst a; linarith)
  have ha0 := hr.trans_le ha.1
  obtain ⟨l, hl0, hla, hlα, hlt, hl1⟩ :
      ∃ l : ℝ, 0 < l ∧ l < a ∧ l < α ∧ a+l < t ∧ a+2*l < 1 := by
    obtain ⟨l, hl, h⟩ := exists_between (show 0 < min a (min α (min (t-a) ((1-a)/2))) by
      simp only [lt_min_iff]; exact ⟨ha0,hα,by linarith,by linarith⟩)
    simp only [lt_min_iff] at h
    exact ⟨l,hl,h.1,h.2.1,by linarith [h.2.2.1],by linarith [h.2.2.2]⟩
  have first := localGain a l hl0 hla hlα hl1 (by
    intro s hs
    have he : f a - c*a ≤ f (a+s) - c*(a+s) :=
      hmin (show a+s ∈ Icc r t from ⟨by linarith [ha.1,hs.1],by linarith [hs.2]⟩)
    linarith)
  let S := Icc (a+l) 1 ∩ {y | f y - f a = k*(y-a)}
  have compact : IsCompact S := isCompact_Icc.inter_right
    (isClosed_eq (hcont.sub continuous_const) (continuous_const.mul (continuous_id.sub continuous_const)))
  have init : a+l ∈ S :=
    ⟨⟨le_rfl,by linarith⟩,by
      change f (a+l) - f a = k*(a+l-a)
      linarith [hcap a (a+l) ha0.le (by linarith) (by linarith)]⟩
  obtain ⟨b,hb,bmax⟩ := compact.exists_isMaxOn ⟨_,init⟩ continuous_id.continuousOn
  have hab := hb.1.1
  have hb1 := hb.1.2
  have eqb : f b - f a = k*(b-a) := hb.2
  have linear (x : ℝ) (hx : x ∈ Icc a b) : f x - f a = k*(x-a) := by
    linarith [hcap a x ha0.le hx.1 (hx.2.trans hb1),
      hcap x b (ha0.le.trans hx.1) hx.2 hb1]
  refine ⟨a,⟨ha.1,hat⟩,?_⟩
  suffices b = 1 by rw [← this]; exact linear
  by_contra hne
  have hlt1 := lt_of_le_of_ne hb1 hne
  obtain ⟨u,hu,hu'⟩ := exists_between (show 0 < min l (min (a/2) (min (α/2) ((1-b)/4))) by
    simp only [lt_min_iff]; exact ⟨hl0,by linarith,by linarith,by linarith⟩)
  simp only [lt_min_iff] at hu'
  obtain ⟨hul,hua,huα,hub⟩ := hu'
  obtain ⟨v,hv,hv'⟩ := exists_between (show 0 < min u ((k-c)*u/c) by
    exact lt_min hu (div_pos (mul_pos (sub_pos.mpr hck) hu) hc))
  have hvu := (lt_min_iff.mp hv').1
  have slack := (lt_div_iff₀ hc).mp (lt_min_iff.mp hv').2
  have left := linear (b-u) ⟨by linarith,by linarith⟩
  have step := localGain (b-u) (u+v) (by linarith) (by linarith) (by linarith) (by linarith)
    (by
      intro s hs
      obtain ⟨hs0,hs1⟩ := hs
      by_cases h : s ≤ u
      · linarith [linear (b-u+s) ⟨by linarith,by linarith⟩,
          mul_le_mul_of_nonneg_right hck.le hs0]
      · have hm := hmono (show b ∈ Icc 0 1 from ⟨by linarith,hb1⟩)
          (show b-u+s ∈ Icc 0 1 from ⟨by linarith,by linarith⟩) (by linarith)
        linarith [mul_le_mul_of_nonneg_left hs1 hc.le])
  rw [show b-u+(u+v) = b+v by ring] at step
  have hmem : b+v ∈ S := ⟨⟨by linarith,by linarith⟩,by
    change f (b+v) - f a = k*(b+v-a)
    linarith [hcap a (b+v) ha0.le (by linarith) (by linarith)]⟩
  have hfinal : b+v ≤ b := bmax hmem
  linarith

/-- The endpoints and caps force both paths to be linear at the critical slope. -/
theorem critical_pair {f g : ℝ → ℝ} {n : ℝ} (hf : f 0 = 0) (hg : g 0 = 0)
    (cap : ∀ p ∈ ({f,g} : Set (ℝ → ℝ)), ∀ x y, 0 ≤ x → x ≤ y → y ≤ 1 →
      p y - p x ≤ n/2*(y-x)) (h : n ≤ f 1 + g 1) (t : ℝ) (ht : t ∈ Icc 0 1) :
    f t = n/2*t ∧ g t = n/2*t := by
  have F := cap f (by simp)
  have G := cap g (by simp)
  constructor <;> linarith [F 0 t le_rfl ht.1 ht.2, G 0 t le_rfl ht.1 ht.2,
    F t 1 ht.1 ht.2 le_rfl, G t 1 ht.1 ht.2 le_rfl]

theorem active_dimension {n q p c : ℝ} {m k : ℕ} (hk : q ≤ k)
    (hp : (k:ℝ)-1 < p) (hvol : p ≤ m)
    (hproj : n - k < c ∨ (2*q = n ∧ c = q))
    (hexpand : 0 < c-n+m → (m:ℝ) ≤ q) :
    m = k ∧ q = k := by
  have hkm : k ≤ m := by
    by_contra! h
    have h' : (m:ℝ)+1 ≤ k := by exact_mod_cast h
    linarith
  have hkm' : (k:ℝ) ≤ m := by exact_mod_cast hkm
  have hmq : (m:ℝ) ≤ q := by
    by_contra! h
    exact (not_le.mpr h) (hexpand (by rcases hproj with h'|⟨h',h''⟩ <;> linarith))
  have heq : (m:ℝ) = k := by linarith
  exact ⟨by exact_mod_cast heq,by linarith⟩

/-- Combine the dimension test, rich start, propagation and endpoint
relation. The expansion input is requested only on supercritical intervals. -/
theorem rigid_paths {f g : ℝ → ℝ} {n q p c α : ℝ} {m k : ℕ}
    (hq : n/2 ≤ q) (hk : q ≤ k)
    (hp : (k:ℝ)-1 < p) (hvol : p ≤ m)
    (hproj : n - k < c ∨ (2*q = n ∧ c = q))
    (hexpand : 0 < c-n+m → (m:ℝ) ≤ q)
    (hcont : Continuous f) (hmono : MonotoneOn f (Icc 0 1))
    (hf : f 0 = 0) (hg : g 0 = 0) (hpair : n ≤ f 1 + g 1)
    (cap : ∀ u ∈ ({f,g} : Set (ℝ → ℝ)), ∀ x y, 0 ≤ x → x ≤ y → y ≤ 1 →
      u y - u x ≤ q*(y-x))
    (hinit : Tendsto (fun t => f t / t) (𝓝[>] 0) (𝓝 p))
    (hend : Tendsto (fun t => (f 1 - f (1-t))/t) (𝓝[>] 0) (𝓝 (n-p)))
    (hα : 0 < α)
    (gain : n/2 < q → 0 < c ∧ c < p ∧ c < q ∧
      ∀ a l, 0 < l → l < a → l < α → a + 2*l < 1 →
        (∀ t ∈ Icc 0 l, c*t ≤ f (a+t) - f a) → q*l ≤ f (a+l) - f a) :
    m = k ∧ q = k ∧ n = 2*(k:ℝ) ∧
      ∀ t ∈ Icc (0:ℝ) 1, f t = n/2*t ∧ g t = n/2*t := by
  obtain ⟨hm,hqk⟩ := active_dimension hk hp hvol hproj hexpand
  have he : q = n/2 := by
    by_contra h
    obtain ⟨hc,hcp,hcq,step⟩ := gain (lt_of_le_of_ne hq (Ne.symm h))
    have pos : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t := self_mem_nhdsWithin
    obtain ⟨t,ht,ht1,htc⟩ := (pos.and ((eventually_nhdsWithin_of_eventually_nhds
      (gt_mem_nhds (show (0:ℝ) < 1 by norm_num))).and
      (hinit.eventually (lt_mem_nhds hcp)))).exists
    have ht' : f 0 - c*0 < f t - c*t := by
      rw [hf]
      linarith [(lt_div_iff₀ ht).mp htc]
    have small : Tendsto (fun r => f r - c*r) (𝓝[>] 0) (𝓝 (f 0 - c*0)) :=
      (hcont.sub (continuous_const.mul continuous_id)).continuousWithinAt
    obtain ⟨r,hr,hrt,hstart⟩ := (pos.and ((eventually_nhdsWithin_of_eventually_nhds
      (gt_mem_nhds ht)).and (small.eventually (gt_mem_nhds ht')))).exists
    obtain ⟨a,ha,hlin⟩ := continuation hcont hmono (cap f (by simp)) hc hcq hα step hr hrt ht1 hstart
    have ha1 := ha.2.trans ht1
    have eq : (fun t => (f 1 - f (1-t))/t) =ᶠ[𝓝[>] 0] fun _ => q := by
      filter_upwards [pos,eventually_nhdsWithin_of_eventually_nhds
        (gt_mem_nhds (show 0 < 1-a by linarith))] with u hu hu'
      apply (div_eq_iff hu.ne').mpr
      linarith [hlin 1 ⟨ha1.le,le_rfl⟩,hlin (1-u) ⟨by linarith,by linarith⟩]
    have hdual : n-p = q := tendsto_nhds_unique (hend.congr' eq) tendsto_const_nhds
    rcases hproj with hc'|⟨h',_⟩ <;> linarith
  refine ⟨hm,hqk,by linarith,?_⟩
  rw [he] at cap
  exact critical_pair hf hg cap hpair

end Gap
