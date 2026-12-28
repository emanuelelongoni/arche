import Arche.Lessons.Astra.ClaimsPolytopes1.Scan

/-! A count for an ordered family of intervals with the sweep gap property.
Count first appearances as a left endpoint or a right endpoint. Each remaining
interval can be assigned its own interior vertex, which does not appear later. -/
namespace Arche.Lessons.Astra.ClaimsPolytopes1.Sweep
open Finset

variable {V E : Type*} (A : Scan.SweepData V E)

private def Hit (e : E) (v : V) := A.l e = v ∨ A.r e = v
private def Inside (e : E) (v : V) := A.b (A.l e) < A.b v ∧ A.b v < A.b (A.r e)

/-- A latest earlier interval touching an interior vertex. Both endpoints have
already appeared by then. -/
private structure Charge (e : E) (v : V) (k : E) : Prop where
  inside : Inside A e v
  touch : Hit A k v
  early : A.t k < A.t e
  latest : ∀ i, A.t i < A.t e → ∀ w, Inside A e w → Hit A i w → A.t i ≤ A.t k
  left : ∃ i, A.l i = A.l e ∧ A.t i ≤ A.t k
  right : ∃ j, A.r j = A.r e ∧ A.t j ≤ A.t k

/-- Of an earlier interval with the same left endpoint and one with the same
right endpoint, the later one has its other endpoint strictly inside. -/
private theorem seed {e i j : E} (hi : A.l i = A.l e) (ti : A.t i < A.t e)
    (hj : A.r j = A.r e) (tj : A.t j < A.t e) :
    ∃ k, A.t k < A.t e ∧ A.t i ≤ A.t k ∧ A.t j ≤ A.t k ∧
      ∃ v, Inside A e v ∧ Hit A k v := by
  rcases le_total (A.t i) (A.t j) with t|t
  · refine ⟨j,tj,t,le_rfl,A.l j,⟨?_,by rw [← hj]; exact A.ord j⟩,.inl rfl⟩
    rcases lt_trichotomy (A.b (A.l e)) (A.b (A.l j)) with h|h|h
    · exact h
    · exact False.elim (tj.ne (congrArg A.t (A.uniq j e (A.sep h.symm) hj)))
    · exact False.elim (A.gap j (A.l e) h (by rw [hj]; exact A.ord e)
        i e (.inl hi) (.inl rfl) t tj.le)
  · refine ⟨i,ti,le_rfl,t,A.r i,⟨by rw [← hi]; exact A.ord i,?_⟩,.inr rfl⟩
    rcases lt_trichotomy (A.b (A.r i)) (A.b (A.r e)) with h|h|h
    · exact h
    · exact False.elim (ti.ne (congrArg A.t (A.uniq i e hi (A.sep h))))
    · exact False.elim (A.gap i (A.r e) (by rw [hi]; exact A.ord e) h
        j e (.inr hj) (.inr rfl) t ti.le)

private theorem assign [Fintype E] {e i j : E} (hi : A.l i = A.l e) (ti : A.t i < A.t e)
    (hj : A.r j = A.r e) (tj : A.t j < A.t e) : ∃ v k, Charge A e v k := by
  classical
  let S := univ.filter fun k => A.t k < A.t e ∧ ∃ v, Inside A e v ∧ Hit A k v
  obtain ⟨u,hu,iu,ju,hv⟩ := seed A hi ti hj tj
  have m : u ∈ S := mem_filter.mpr ⟨mem_univ _,hu,hv⟩
  obtain ⟨k,hk,hm⟩ := S.exists_max_image A.t ⟨u,m⟩
  obtain ⟨ht,v,hv',hh⟩ := (mem_filter.mp hk).2
  exact ⟨v,k,hv',hh,ht,fun a ha w hw hit =>
    hm a (mem_filter.mpr ⟨mem_univ _,ha,w,hw,hit⟩),
    ⟨i,hi,iu.trans (hm u m)⟩,⟨j,hj,ju.trans (hm u m)⟩⟩

private theorem no_later {e v k} (h : Charge A e v k) {i} (hit : Hit A i v) :
    A.t i < A.t e :=
  lt_of_not_ge (A.gap e v h.inside.1 h.inside.2 k i h.touch hit h.early.le)

/-- If e precedes f and both try to use v, the endpoints of f cannot lie
inside e by the gap property. The endpoints of e cannot lie inside f by
maximality of the interval selected for f. Thus their endpoints coincide. -/
private theorem clash {e f v k m} (h : Charge A e v k) (g : Charge A f v m)
    (hef : A.t e < A.t f) : False := by
  have tm := no_later A h g.touch
  obtain ⟨i,hi,ti⟩ := g.left
  obtain ⟨j,hj,tj⟩ := g.right
  have left : A.l e = A.l f := by
    apply A.sep
    apply le_antisymm
    · exact le_of_not_gt fun a => tm.not_ge (g.latest e hef (A.l e)
        ⟨a,h.inside.1.trans g.inside.2⟩ (.inl rfl))
    · exact le_of_not_gt fun a => A.gap e (A.l f) a (g.inside.1.trans h.inside.2)
        i f (.inl hi) (.inl rfl) (ti.trans tm.le) hef.le
  have right : A.r e = A.r f := by
    apply A.sep
    apply le_antisymm
    · exact le_of_not_gt fun a => A.gap e (A.r f) (h.inside.1.trans g.inside.2) a
        j f (.inr hj) (.inr rfl) (tj.trans tm.le) hef.le
    · exact le_of_not_gt fun a => tm.not_ge (g.latest e hef (A.r e)
        ⟨g.inside.1.trans h.inside.2,a⟩ (.inr rfl))
  exact hef.ne (congrArg A.t (A.uniq e f left right))

variable [Fintype V] [Fintype E]

open scoped Classical in
private noncomputable def first (p : E → V) : Finset E :=
  univ.filter fun e => ∀ i, p i = p e → A.t e ≤ A.t i

private theorem first_card (p : E → V) (z : V) (hz : ∀ e, p e ≠ z) :
    (first A p).card + 1 ≤ Fintype.card V := by
  classical
  have h : (first A p).card ≤ (univ.erase z).card := by
    apply card_le_card_of_injOn p
    · exact fun e _ => mem_erase.mpr ⟨hz e,mem_univ _⟩
    · intro e he f hf h
      exact A.inj (le_antisymm ((mem_filter.mp he).2 f h.symm) ((mem_filter.mp hf).2 e h))
  exact (Nat.add_le_add_right h 1).trans_eq (by rw [card_erase_add_one (mem_univ z),card_univ])

omit [Fintype V] in
private theorem earlier (p : E → V) {e} (he : e ∉ first A p) :
    ∃ i, p i = p e ∧ A.t i < A.t e := by
  classical
  simp only [first,mem_filter,mem_univ,true_and] at he
  push Not at he
  exact he

/-- When the final interval touches a non-extremal vertex, at least three
vertices are unavailable for charges. -/
private theorem count (lo hi : V) (low : ∀ v, A.b lo ≤ A.b v) (high : ∀ v, A.b v ≤ A.b hi)
    (last : E) (endtime : ∀ i, A.t i ≤ A.t last)
    (w : V) (hw : Hit A last w) (hlo : w ≠ lo) (hhi : w ≠ hi) :
    Fintype.card E ≤ 3 * Fintype.card V - 6 := by
  classical
  let _ : Nonempty V := ⟨w⟩
  let _ : Nonempty E := ⟨last⟩
  have nl (e : E) : A.l e ≠ hi := by
    intro h
    have t := A.ord e
    rw [h] at t
    exact t.not_ge (high _)
  have nr (e : E) : A.r e ≠ lo := by
    intro h
    have t := A.ord e
    rw [h] at t
    exact t.not_ge (low _)
  have ne : lo ≠ hi := by
    intro h
    have t := low (A.l last)
    rw [h] at t
    exact (A.ord last).not_ge ((high _).trans t)
  let L := first A A.l
  let R := first A A.r
  have nL : L.card + 1 ≤ Fintype.card V := first_card A A.l hi nl
  have nR : R.card + 1 ≤ Fintype.card V := first_card A A.r lo nr
  have both : 0 < (L ∩ R).card := by
    obtain ⟨e,he,hm⟩ := univ.exists_min_image A.t ⟨last,mem_univ _⟩
    exact card_pos.mpr ⟨e,mem_inter.mpr
      ⟨mem_filter.mpr ⟨he,fun i _ => hm i (mem_univ _)⟩,
        mem_filter.mpr ⟨he,fun i _ => hm i (mem_univ _)⟩⟩⟩
  let T := univ \ (L ∪ R)
  have charged (e : E) (he : e ∈ T) : ∃ v k, Charge A e v k := by
    have h := (mem_sdiff.mp he).2
    obtain ⟨i,hi,ti⟩ := earlier A A.l (e := e) fun a => h (mem_union_left _ a)
    obtain ⟨j,hj,tj⟩ := earlier A A.r (e := e) fun a => h (mem_union_right _ a)
    exact assign A hi ti hj tj
  choose! v k hc using charged
  let B : Finset V := {w,lo,hi}
  have size : B.card = 3 := by simp [B,hlo,hhi,ne]
  have nT : T.card ≤ (univ \ B).card := by
    apply card_le_card_of_injOn v
    · intro e he
      have c := hc e he
      refine mem_sdiff.mpr ⟨mem_univ _,?_⟩
      simp only [B,mem_insert,mem_singleton]
      rintro (h|h|h)
      · exact (no_later A c (show Hit A last (v e) by rw [h]; exact hw)).not_ge (endtime e)
      · have t := c.inside.1
        rw [h] at t
        exact t.not_ge (low _)
      · have t := c.inside.2
        rw [h] at t
        exact t.not_ge (high _)
    · intro e he f hf eq
      have c := hc e he
      have c' := hc f hf
      rw [eq] at c
      rcases lt_trichotomy (A.t e) (A.t f) with h|h|h
      · exact False.elim (clash A c c' h)
      · exact A.inj h
      · exact False.elim (clash A c' c h)
  have tr : T.card + (L ∪ R).card = Fintype.card E :=
    (card_sdiff_add_card_eq_card (subset_univ _)).trans card_univ
  have br : (univ \ B).card + B.card = Fintype.card V :=
    (card_sdiff_add_card_eq_card (subset_univ _)).trans card_univ
  have unionCount := card_union_add_card_inter L R
  omega

private def reverse : Scan.SweepData V E where
  b := A.b
  l := A.l
  r := A.r
  t i := -A.t i
  sep := A.sep
  ord := A.ord
  uniq := A.uniq
  inj := fun _ _ h => A.inj (neg_injective h)
  gap := fun e v h₁ h₂ i j hi hj ti tj =>
    A.gap e v h₁ h₂ j i hj hi (neg_le_neg_iff.mp tj) (neg_le_neg_iff.mp ti)

private theorem outer (lo hi : V) (low : ∀ v, A.b lo ≤ A.b v) (high : ∀ v, A.b v ≤ A.b hi)
    (last : E) (endtime : ∀ i, A.t i ≤ A.t last)
    (bad : ¬ Fintype.card E ≤ 3 * Fintype.card V - 6) :
    A.l last = lo ∧ A.r last = hi := by
  constructor
  · by_contra h
    apply bad
    refine count A lo hi low high last endtime (A.l last) (.inl rfl) h ?_
    intro eq
    have t := A.ord last
    rw [eq] at t
    exact t.not_ge (high _)
  · by_contra h
    apply bad
    refine count A lo hi low high last endtime (A.r last) (.inr rfl) ?_ h
    intro eq
    have t := A.ord last
    rw [eq] at t
    exact t.not_ge (low _)

include A in
/-- There are at most 3n−6 intervals. If the last interval spans the two
extremes, reverse time. The first and last cannot both span them unless
there is only one interval. -/
theorem bound (hn : 3 ≤ Fintype.card V) : Fintype.card E ≤ 3 * Fintype.card V - 6 := by
  classical
  by_contra bad
  have vne : (univ : Finset V).Nonempty := card_pos.mp (by rw [card_univ]; omega)
  have ene : (univ : Finset E).Nonempty := card_pos.mp (by rw [card_univ]; omega)
  obtain ⟨lo,_,hlo⟩ := univ.exists_min_image A.b vne
  obtain ⟨hi,_,hhi⟩ := univ.exists_max_image A.b vne
  obtain ⟨i,_,he⟩ := univ.exists_min_image A.t ene
  obtain ⟨j,_,hl⟩ := univ.exists_max_image A.t ene
  have low := fun v => hlo v (mem_univ v)
  have high := fun v => hhi v (mem_univ v)
  have hj := outer A lo hi low high j (fun e => hl e (mem_univ _)) bad
  have hi' := outer (reverse A) lo hi low high i
    (fun e => neg_le_neg (he e (mem_univ _))) bad
  have eq := A.uniq i j (hi'.1.trans hj.1.symm) (hi'.2.trans hj.2.symm)
  subst j
  have one : (univ : Finset E) ⊆ {i} := fun e h =>
    mem_singleton.mpr (A.inj (le_antisymm (hl e h) (he e h)))
  have le := card_le_card one
  rw [card_univ,card_singleton] at le
  omega

end Arche.Lessons.Astra.ClaimsPolytopes1.Sweep
