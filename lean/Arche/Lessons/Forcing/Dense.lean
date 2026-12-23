import Arche.Lessons.Forcing.Shared

/-! The lemma of Rasiowa and Sikorski, and Cantor's theorem on countable dense linear orders. -/

namespace Arche.Lessons.Forcing.Dense

open Set

universe u v w

section Filter
variable {P : Type u} [Preorder P]

/-- Step 1. Go down through the dense sets one after the other, and take everything above. -/
theorem genericFilter (p : P) (D : ℕ → Set P) (hD : ∀ n, IsDense (D n)) :
    ∃ G : Set P, IsFilter G ∧ p ∈ G ∧ ∀ n, (G ∩ D n).Nonempty := by
  choose next mem below using hD
  let s : ℕ → P := fun n => Nat.rec p (fun n q => next n q) n
  have anti : Antitone s := antitone_nat_of_succ_le fun n => below n (s n)
  refine ⟨{q | ∃ n, s n ≤ q}, ⟨⟨p, 0, le_rfl⟩, ?_, ?_⟩, ⟨0, le_rfl⟩, ?_⟩
  · rintro q r ⟨n, hn⟩ hqr
    exact ⟨n, hn.trans hqr⟩
  · rintro q r ⟨m, hm⟩ ⟨n, hn⟩
    exact ⟨s (max m n), ⟨_, le_rfl⟩, (anti (le_max_left m n)).trans hm,
      (anti (le_max_right m n)).trans hn⟩
  · exact fun n => ⟨s (n + 1), ⟨n + 1, le_rfl⟩, mem n (s n)⟩

/-- The same for a family of dense sets with a countable index set. -/
theorem genericFilterCountable {ι : Type v} [Countable ι] (p : P) (D : ι → Set P)
    (hD : ∀ i, IsDense (D i)) :
    ∃ G : Set P, IsFilter G ∧ p ∈ G ∧ ∀ i, (G ∩ D i).Nonempty := by
  rcases isEmpty_or_nonempty ι with h | h
  · obtain ⟨G, hG, hp, -⟩ := genericFilter p (fun _ => univ) fun _ q => ⟨q, trivial, le_rfl⟩
    exact ⟨G, hG, hp, fun i => (h.false i).elim⟩
  · obtain ⟨e, he⟩ := exists_surjective_nat ι
    obtain ⟨G, hG, hp, hm⟩ := genericFilter p (fun n => D (e n)) fun n => hD _
    refine ⟨G, hG, hp, fun i => ?_⟩
    obtain ⟨n, rfl⟩ := he i
    exact hm n

end Filter

section Cantor

/-- The bijections between finite subsets of `X` and `Y` that preserve the order, as finite sets of
pairs: any two pairs compare in the same way in both coordinates. -/
structure PartialIso (X : Type v) (Y : Type w) [LinearOrder X] [LinearOrder Y] where
  graph : Set (X × Y)
  finite : graph.Finite
  eq_iff : ∀ a ∈ graph, ∀ b ∈ graph, (a.1 = b.1 ↔ a.2 = b.2)
  lt_iff : ∀ a ∈ graph, ∀ b ∈ graph, (a.1 < b.1 ↔ a.2 < b.2)

variable {X : Type v} {Y : Type w} [LinearOrder X] [LinearOrder Y]

/-- `q ≤ p` means that `q` extends `p`. -/
instance : PartialOrder (PartialIso X Y) where
  le q p := p.graph ⊆ q.graph
  le_refl _ := Subset.rfl
  le_trans _ _ _ h k := k.trans h
  le_antisymm p q h k := by
    cases p; cases q
    congr
    exact Subset.antisymm k h

/-- The empty condition. -/
def PartialIso.empty : PartialIso X Y := ⟨∅, finite_empty, by simp, by simp⟩

/-- The same condition read from `Y` to `X`. -/
def PartialIso.swap (f : PartialIso X Y) : PartialIso Y X where
  graph := Prod.swap ⁻¹' f.graph
  finite := f.finite.preimage Prod.swap_injective.injOn
  eq_iff _ ha _ hb := (f.eq_iff _ ha _ hb).symm
  lt_iff _ ha _ hb := (f.lt_iff _ ha _ hb).symm

/-- Between two finite sets, one below the other, there is room in a dense order without ends. -/
lemma room [Nonempty Y] [DenselyOrdered Y] [NoMinOrder Y] [NoMaxOrder Y] {L U : Set Y}
    (hL : L.Finite) (hU : U.Finite) (h : ∀ a ∈ L, ∀ b ∈ U, a < b) :
    ∃ y, (∀ a ∈ L, a < y) ∧ ∀ b ∈ U, y < b := by
  rcases L.eq_empty_or_nonempty with rfl | nL
  · rcases U.eq_empty_or_nonempty with rfl | nU
    · exact ⟨Classical.arbitrary Y, by simp, by simp⟩
    · obtain ⟨u, -, hu⟩ := exists_min_image U id hU nU
      obtain ⟨y, hy⟩ := exists_lt u
      exact ⟨y, by simp, fun b hb => hy.trans_le (hu b hb)⟩
  · obtain ⟨l, hl, hl'⟩ := exists_max_image L id hL nL
    rcases U.eq_empty_or_nonempty with rfl | nU
    · obtain ⟨y, hy⟩ := exists_gt l
      exact ⟨y, fun a ha => (hl' a ha).trans_lt hy, by simp⟩
    · obtain ⟨u, hu, hu'⟩ := exists_min_image U id hU nU
      obtain ⟨y, hy, hy'⟩ := exists_between (h l hl u hu)
      exact ⟨y, fun a ha => (hl' a ha).trans_lt hy, fun b hb => hy'.trans_le (hu' b hb)⟩

/-- Step 2, the extension at a point `x`: choose `y` in the same position. -/
lemma dense_left [Nonempty Y] [DenselyOrdered Y] [NoMinOrder Y] [NoMaxOrder Y] (x : X) :
    IsDense {f : PartialIso X Y | ∃ y, (x, y) ∈ f.graph} := by
  intro f
  by_cases hx : ∃ y, (x, y) ∈ f.graph
  · exact ⟨f, hx, le_rfl⟩
  have ne (a) (ha : a ∈ f.graph) : a.1 ≠ x := by
    rintro rfl
    exact hx ⟨a.2, ha⟩
  obtain ⟨y, lo, hi⟩ := room (L := Prod.snd '' {a ∈ f.graph | a.1 < x})
    (U := Prod.snd '' {a ∈ f.graph | x < a.1})
    ((f.finite.subset (sep_subset _ _)).image _) ((f.finite.subset (sep_subset _ _)).image _) (by
      rintro _ ⟨a, ⟨ha, hax⟩, rfl⟩ _ ⟨b, ⟨hb, hxb⟩, rfl⟩
      exact (f.lt_iff a ha b hb).mp (hax.trans hxb))
  have pos (a) (ha : a ∈ f.graph) : (a.1 < x ∧ a.2 < y) ∨ (x < a.1 ∧ y < a.2) := by
    rcases lt_or_gt_of_ne (ne a ha) with h | h
    · exact Or.inl ⟨h, lo _ ⟨a, ⟨ha, h⟩, rfl⟩⟩
    · exact Or.inr ⟨h, hi _ ⟨a, ⟨ha, h⟩, rfl⟩⟩
  refine ⟨⟨insert (x, y) f.graph, f.finite.insert _, ?_, ?_⟩, ⟨y, mem_insert _ _⟩,
    subset_insert _ _⟩
  · rintro a (rfl | ha) b (rfl | hb)
    · simp
    · rcases pos b hb with h | h
      · exact iff_of_false h.1.ne' h.2.ne'
      · exact iff_of_false h.1.ne h.2.ne
    · rcases pos a ha with h | h
      · exact iff_of_false h.1.ne h.2.ne
      · exact iff_of_false h.1.ne' h.2.ne'
    · exact f.eq_iff a ha b hb
  · rintro a (rfl | ha) b (rfl | hb)
    · simp
    · rcases pos b hb with h | h
      · exact iff_of_false h.1.not_gt h.2.not_gt
      · exact iff_of_true h.1 h.2
    · rcases pos a ha with h | h
      · exact iff_of_true h.1 h.2
      · exact iff_of_false h.1.not_gt h.2.not_gt
    · exact f.lt_iff a ha b hb

/-- Step 2 with `X` and `Y` exchanged. -/
lemma dense_right [Nonempty X] [DenselyOrdered X] [NoMinOrder X] [NoMaxOrder X] (y : Y) :
    IsDense {f : PartialIso X Y | ∃ x, (x, y) ∈ f.graph} := by
  intro f
  obtain ⟨g, ⟨x, hx⟩, hg⟩ := dense_left (Y := X) y f.swap
  exact ⟨g.swap, ⟨x, hx⟩, fun a ha => hg (show a.swap ∈ f.swap.graph from ha)⟩

/-- The union of a filter that meets all these dense sets is an isomorphism. -/
lemma unionIso {G : Set (PartialIso X Y)} (hG : IsFilter G)
    (hX : ∀ x, (G ∩ {f | ∃ y, (x, y) ∈ f.graph}).Nonempty)
    (hY : ∀ y, (G ∩ {f | ∃ x, (x, y) ∈ f.graph}).Nonempty) :
    ∃ e : X ≃o Y, {a : X × Y | e a.1 = a.2} = ⋃ f ∈ G, f.graph := by
  choose F hF y hy using hX
  choose F' hF' x hx using hY
  have both {f g : PartialIso X Y} (hf : f ∈ G) (hg : g ∈ G) {a b : X × Y} (ha : a ∈ f.graph)
      (hb : b ∈ g.graph) : (a.1 = b.1 ↔ a.2 = b.2) ∧ (a.1 < b.1 ↔ a.2 < b.2) := by
    obtain ⟨r, -, hrf, hrg⟩ := hG.down hf hg
    exact ⟨r.eq_iff a (hrf ha) b (hrg hb), r.lt_iff a (hrf ha) b (hrg hb)⟩
  have mono : StrictMono y := fun a b h => (both (hF a) (hF b) (hy a) (hy b)).2.mp h
  have onto : Function.Surjective y := fun b =>
    ⟨x b, (both (hF (x b)) (hF' b) (hy (x b)) (hx b)).1.mp rfl⟩
  refine ⟨mono.orderIsoOfSurjective y onto, ?_⟩
  ext ⟨a, b⟩
  simp only [mem_ofPred_eq, mem_iUnion, exists_prop, StrictMono.coe_orderIsoOfSurjective]
  constructor
  · rintro rfl
    exact ⟨F a, hF a, hy a⟩
  · rintro ⟨f, hf, h⟩
    exact (both (hF a) hf (hy a) h).1.mp rfl

end Cantor

/-- logic.forcing.dense.proof. The lemma of Rasiowa and Sikorski, and the example: the conditions
defined at `x` and those with the value `y` are dense, there is a filter that meets all of them,
the union of every such filter is an isomorphism, and so `X` and `Y` are isomorphic. -/
theorem dense :
    (∀ (P : Type u) [PartialOrder P] (p : P) (D : ℕ → Set P), (∀ n, IsDense (D n)) →
      ∃ G : Set P, IsFilter G ∧ p ∈ G ∧ ∀ n, (G ∩ D n).Nonempty) ∧
    ∀ (X : Type v) (Y : Type w) [LinearOrder X] [LinearOrder Y] [Nonempty X] [Nonempty Y]
      [Countable X] [Countable Y] [DenselyOrdered X] [DenselyOrdered Y] [NoMinOrder X]
      [NoMinOrder Y] [NoMaxOrder X] [NoMaxOrder Y],
      (∀ x : X, IsDense {f : PartialIso X Y | ∃ y, (x, y) ∈ f.graph}) ∧
      (∀ y : Y, IsDense {f : PartialIso X Y | ∃ x, (x, y) ∈ f.graph}) ∧
      (∃ G : Set (PartialIso X Y), IsFilter G ∧
        (∀ x, (G ∩ {f | ∃ y, (x, y) ∈ f.graph}).Nonempty) ∧
        ∀ y, (G ∩ {f | ∃ x, (x, y) ∈ f.graph}).Nonempty) ∧
      (∀ G : Set (PartialIso X Y), IsFilter G →
        (∀ x, (G ∩ {f | ∃ y, (x, y) ∈ f.graph}).Nonempty) →
        (∀ y, (G ∩ {f | ∃ x, (x, y) ∈ f.graph}).Nonempty) →
        ∃ e : X ≃o Y, {a : X × Y | e a.1 = a.2} = ⋃ f ∈ G, f.graph) ∧
      Nonempty (X ≃o Y) := by
  refine ⟨fun P _ p D hD => genericFilter p D hD, ?_⟩
  intro X Y _ _ _ _ _ _ _ _ _ _ _ _
  have hX := dense_left (X := X) (Y := Y)
  have hY := dense_right (X := X) (Y := Y)
  obtain ⟨G, hG, -, hm⟩ := genericFilterCountable PartialIso.empty
    (Sum.elim (fun x : X => {f : PartialIso X Y | ∃ y, (x, y) ∈ f.graph})
      fun y : Y => {f | ∃ x, (x, y) ∈ f.graph})
    (by rintro (x | y); exacts [hX x, hY y])
  obtain ⟨e, -⟩ := unionIso hG (fun x => hm (.inl x)) fun y => hm (.inr y)
  exact ⟨hX, hY, ⟨G, hG, fun x => hm (.inl x), fun y => hm (.inr y)⟩,
    fun G hG h k => unionIso hG h k, ⟨e⟩⟩

end Arche.Lessons.Forcing.Dense
