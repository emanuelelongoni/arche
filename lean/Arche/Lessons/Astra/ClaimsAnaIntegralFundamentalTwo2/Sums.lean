import Arche.Lessons.RiemannIntegral.Rules

namespace Arche.Lessons.Astra.ClaimsAnaIntegralFundamentalTwo2.Sums
open Arche.Lessons.RiemannIntegral Defs
open Set

variable {F f : ℝ → ℝ} {a b : ℝ}

lemma squeeze (hc : ContinuousOn F (Icc a b))
    (hd : ∀ t ∈ Ioo a b, HasDerivAt F (f t) t)
    (hb : Bounded f a b) (p : Defs.Partition a b) :
    lower f p ≤ F b - F a ∧ F b - F a ≤ upper f p := by
  induction p with
  | @one x y h =>
    obtain ⟨t,ht,e⟩ := exists_hasDerivAt_eq_slope F f h hc hd
    have hpos := sub_nonneg.mpr h.le
    obtain ⟨l,r⟩ := hb.bounds (Ioo_subset_Icc_self ht)
    rw [← (eq_div_iff (ne_of_gt (sub_pos.mpr h))).mp e]
    exact ⟨mul_le_mul_of_nonneg_right l hpos, mul_le_mul_of_nonneg_right r hpos⟩
  | join p q ih jh =>
    obtain ⟨l,r⟩ := ih (hc.mono (Icc_subset_Icc le_rfl q.lt.le))
      (fun t ht => hd t (Ioo_subset_Ioo le_rfl q.lt.le ht)) (hb.sub le_rfl q.lt.le)
    obtain ⟨l',r'⟩ := jh (hc.mono (Icc_subset_Icc p.lt.le le_rfl))
      (fun t ht => hd t (Ioo_subset_Ioo p.lt.le le_rfl ht)) (hb.sub p.lt.le le_rfl)
    change lower f p + lower f q ≤ _ ∧ _ ≤ upper f p + upper f q
    constructor <;> linarith

/-- Both integral conventions, each with its own integrability hypothesis. -/
def change (F f : ℝ → ℝ) (a b : ℝ) : Prop :=
  (Defs.Integrable f a b → integral f a b = F b - F a) ∧
  (IntervalIntegrable f MeasureTheory.volume a b → (∫ t in a..b, f t) = F b - F a)

lemma regular (hab : a ≤ b) (hc : ContinuousOn F (Icc a b))
    (hd : ∀ t ∈ Ioo a b, HasDerivAt F (f t) t) : change F f a b :=
  ⟨fun h => h.unique (squeeze hc hd h.1),
    intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab hc hd⟩

theorem between (hab : a ≤ b) (hc : ContinuousOn F (Icc a b))
    (hd : ∀ t ∈ Ioo a b, HasDerivAt F (f t) t)
    (hb : ∃ M : ℝ, ∀ t ∈ Ioo a b, |f t| ≤ M) :
    (∀ p : Defs.Partition a b, lower f p ≤ F b - F a ∧ F b - F a ≤ upper f p) ∧
    change F f a b := by
  refine ⟨squeeze hc hd ?_, regular hab hc hd⟩
  obtain ⟨M,hM⟩ := hb
  refine ⟨max |f a| (max |f b| M), ?_⟩
  rintro t ⟨ha,hb⟩
  rcases ha.eq_or_lt with h|h
  · rw [← h]; exact le_max_left _ _
  apply le_max_of_le_right
  rcases hb.eq_or_lt with e|e
  · rw [e]; exact le_max_left _ _
  exact le_max_of_le_right (hM t ⟨h,e⟩)

lemma splice {c : ℝ} (l : a < c) (r : c < b)
    (hl : change F f a c) (hr : change F f c b) : change F f a b := by
  constructor
  · intro h
    obtain ⟨split,add⟩ := Rules.splitAtPoint l r h.1
    rw [add h, hl.1 (split.mp h).1, hr.1 (split.mp h).2]
    ring
  · intro h
    have h1 := h.mono_set (c := a) (d := c) (by
      rw [uIcc_of_le l.le, uIcc_of_le (l.trans r).le]; exact Icc_subset_Icc le_rfl r.le)
    have h2 := h.mono_set (c := c) (d := b) (by
      rw [uIcc_of_le r.le, uIcc_of_le (l.trans r).le]; exact Icc_subset_Icc l.le le_rfl)
    rw [← intervalIntegral.integral_add_adjacent_intervals h1 h2, hl.2 h1, hr.2 h2]
    ring

theorem inner (hab : a ≤ b) (hc : ContinuousOn F (Icc a b)) (s : Finset ℝ)
    (hd : ∀ t ∈ Ioo a b, t ∉ s → HasDerivAt F (f t) t) :
    change F f a b := by
  induction s using Finset.induction_on generalizing a b with
  | empty => exact regular hab hc (fun t ht => hd t ht (by simp))
  | @insert c s _ ih =>
    by_cases h : c ∈ Ioo a b
    · refine splice h.1 h.2
        (ih h.1.le (hc.mono (Icc_subset_Icc le_rfl h.2.le)) ?_)
        (ih h.2.le (hc.mono (Icc_subset_Icc h.1.le le_rfl)) ?_)
      · intro t ht hs
        exact hd t (Ioo_subset_Ioo le_rfl h.2.le ht) (by simp [hs,ht.2.ne])
      · intro t ht hs
        exact hd t (Ioo_subset_Ioo h.1.le le_rfl ht) (by simp [hs,ht.1.ne'])
    · exact ih hab hc fun t ht hs => hd t ht (by
        have hne : t ≠ c := fun e => h (e ▸ ht)
        simp [hs,hne])

end Arche.Lessons.Astra.ClaimsAnaIntegralFundamentalTwo2.Sums
