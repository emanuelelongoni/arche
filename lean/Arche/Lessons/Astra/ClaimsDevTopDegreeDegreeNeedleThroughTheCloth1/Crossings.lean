import Mathlib

namespace Arche.Lessons.Astra.ClaimsDevTopDegreeDegreeNeedleThroughTheCloth1.Crossings

open Set Topology Filter

noncomputable section

def sign (f : ℝ → ℝ) (x : ℝ) : ℤ := if 0 < deriv f x then 1 else -1

/-- At a crossing take the side immediately to its right. -/
private def above (f : ℝ → ℝ) (p x : ℝ) : ℤ :=
  if f x = p then (if 0 < deriv f x then 1 else 0) else (if p < f x then 1 else 0)

private def jump (f : ℝ → ℝ) (t y : ℝ) : ℤ := if t ≤ y then sign f t else 0

variable {f : ℝ → ℝ} {p a b x : ℝ}

private theorem atRoot (he : f x = p) (hd : DifferentiableAt ℝ f x) (hn : deriv f x ≠ 0) :
    ∀ᶠ y in 𝓝 x, above f p y - above f p x = jump f x y - jump f x x := by
  have ht := hd.hasDerivAt.tendsto_slope
  rcases hn.lt_or_gt with hn | hn
  · filter_upwards [eventually_nhdsWithin_iff.mp (ht.eventually (gt_mem_nhds hn))] with y hy
    by_cases e : y = x
    · simp [e]
    have hs : slope f x y < 0 := hy e
    rw [slope_def_field, he, div_neg_iff] at hs
    rcases hs with ⟨h,k⟩ | ⟨h,k⟩
    · have h1 := sub_pos.mp h
      have h2 := sub_neg.mp k
      simp [above, he, h1.ne', h1, hn.not_gt, jump, h2.not_ge, sign]
    · have h1 := sub_neg.mp h
      have h2 := sub_pos.mp k
      simp [above, he, h1.ne, h1.not_gt, hn.not_gt, jump, h2.le, sign]
  · filter_upwards [eventually_nhdsWithin_iff.mp (ht.eventually (lt_mem_nhds hn))] with y hy
    by_cases e : y = x
    · simp [e]
    have hs : 0 < slope f x y := hy e
    rw [slope_def_field, he, div_pos_iff] at hs
    rcases hs with ⟨h,k⟩ | ⟨h,k⟩
    · have h1 := sub_pos.mp h
      have h2 := sub_pos.mp k
      simp [above, he, h1.ne', h1, hn, jump, h2.le, sign]
    · have h1 := sub_neg.mp h
      have h2 := sub_neg.mp k
      simp [above, he, h1.ne, h1.not_gt, hn, jump, h2.not_ge, sign]

private theorem offRoot (he : f x ≠ p) (hc : ContinuousWithinAt f (Icc a b) x) :
    ∀ᶠ y in 𝓝[Icc a b] x, above f p y = above f p x := by
  rcases he.lt_or_gt with h | h
  · filter_upwards [hc.eventually (gt_mem_nhds h)] with y hy
    have h' : f y < p := hy
    simp [above, he, h'.ne, h'.not_gt, h.not_gt]
  · filter_upwards [hc.eventually (lt_mem_nhds h)] with y hy
    have h' : p < f y := hy
    simp [above, he, h'.ne', h', h]

private theorem other (f : ℝ → ℝ) (s : Finset ℝ) (x : ℝ) :
    ∀ᶠ y in 𝓝 x, ∀ t ∈ s, t ≠ x → jump f t y = jump f t x := by
  apply (eventually_all_finset s).mpr
  intro t _
  rcases lt_trichotomy t x with h | h | h
  · filter_upwards [lt_mem_nhds h] with y hy
    have h' : t < y := hy
    simp [jump, h.le, h'.le]
  · simp [h]
  · filter_upwards [gt_mem_nhds h] with y hy
    have h' : y < t := hy
    simp [jump, h.not_ge, h'.not_ge]

theorem m1 (f : ℝ → ℝ) (a b p : ℝ) (hab : a < b)
    (hc : ContinuousOn f (Icc a b)) (ha : f a ≠ p) (hb : f b ≠ p)
    (hd : ∀ x ∈ Ioo a b, f x = p → DifferentiableAt ℝ f x ∧ deriv f x ≠ 0) :
    ∃ s : Finset ℝ, (∀ x, x ∈ s ↔ x ∈ Ioo a b ∧ f x = p) ∧
      ∑ x ∈ s, sign f x =
        if f a < p ∧ p < f b then 1 else if f b < p ∧ p < f a then -1 else 0 := by
  let R := Icc a b ∩ f ⁻¹' {p}
  have mem (x : ℝ) : x ∈ R ↔ x ∈ Ioo a b ∧ f x = p := by
    constructor
    · rintro ⟨⟨h,k⟩, he⟩
      exact ⟨⟨h.lt_of_ne (fun e => ha (e.symm ▸ (show f x = p from he))),
        k.lt_of_ne (fun e => hb (e ▸ (show f x = p from he)))⟩, he⟩
    · exact fun h => ⟨Ioo_subset_Icc_self h.1, h.2⟩
  have compact : IsCompact R :=
    isCompact_Icc.of_isClosed_subset
      (hc.preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton) inter_subset_left
  have fin : R.Finite := by
    apply compact.finite
    rw [isDiscrete_iff_forall_mem_exists_isOpen]
    intro x hx
    obtain ⟨he, hn⟩ := hd x ((mem x).mp hx).1 ((mem x).mp hx).2
    have hn' := eventually_nhdsWithin_iff.mp (he.hasDerivAt.eventually_ne (c := p) hn)
    obtain ⟨U,hu,ho,hx'⟩ := mem_nhds_iff.mp hn'
    refine ⟨U,ho,Subset.antisymm ?_ (singleton_subset_iff.mpr ⟨hx', hx⟩)⟩
    intro y hy
    by_contra e
    exact hu hy.1 e ((mem y).mp hy.2).2
  let s := fin.toFinset
  have roots (x : ℝ) : x ∈ s ↔ x ∈ Ioo a b ∧ f x = p :=
    fin.mem_toFinset.trans (mem x)
  refine ⟨s, roots, ?_⟩
  let H := fun y => above f p y - ∑ t ∈ s, jump f t y
  have cont : ContinuousOn H (Icc a b) := by
    intro x hx
    apply (continuousWithinAt_const (b := H x)).congr_of_eventuallyEq _ rfl
    have ht := (other f s x).filter_mono (nhdsWithin_le_nhds (s := Icc a b))
    by_cases e : x ∈ s
    · obtain ⟨hx', he⟩ := (roots x).mp e
      obtain ⟨d,n⟩ := hd x hx' he
      filter_upwards [ht, (atRoot he d n).filter_mono nhdsWithin_le_nhds] with y hy hj
      change above f p y - _ = above f p x - _
      have hsum : (∑ t ∈ s, jump f t y) - (∑ t ∈ s, jump f t x) = jump f x y - jump f x x := by
        rw [← Finset.sum_sub_distrib, Finset.sum_eq_single_of_mem x e]
        exact fun t h h' => sub_eq_zero.mpr (hy t h h')
      omega
    · have he : f x ≠ p := fun h => e (fin.mem_toFinset.mpr ⟨hx,h⟩)
      filter_upwards [ht,offRoot he (hc x hx)] with y hy hj
      exact congrArg₂ (· - ·) hj (Finset.sum_congr rfl fun t h => hy t h (by rintro rfl; contradiction))
  have H0 := isPreconnected_Icc.constant cont (left_mem_Icc.mpr hab.le) (right_mem_Icc.mpr hab.le)
  have l : (∑ t ∈ s, jump f t a) = 0 :=
    Finset.sum_eq_zero fun t ht => ite_eq_right ((roots t).mp ht).1.1.not_ge
  have r : (∑ t ∈ s, jump f t b) = ∑ t ∈ s, sign f t :=
    Finset.sum_congr rfl fun t ht => ite_eq_left ((roots t).mp ht).1.2.le
  unfold H at H0
  rw [l,r,sub_zero] at H0
  rcases ha.lt_or_gt with u | u <;> rcases hb.lt_or_gt with v | v <;>
    simp [above, ha, hb, u, u.not_gt, v, v.not_gt] at H0 ⊢ <;> omega

end

end Arche.Lessons.Astra.ClaimsDevTopDegreeDegreeNeedleThroughTheCloth1.Crossings
