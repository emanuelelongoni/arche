import Arche.Lessons.GeneralMatchings.Petersen
import Mathlib.Combinatorics.Enumerative.DoubleCounting
import Mathlib.Order.Partition.Finpartition
import Mathlib.Tactic

/-! Triangles that are put together to pairs along common sides. -/

namespace Arche.Lessons.Next.N7Pairs.Triangles
open Finset SimpleGraph Arche.Lessons.GeneralMatchings.Shared

variable {V : Type*} [DecidableEq V] {T : Finset (Finset V)} {t t' r s : Finset V}

/-- The three sides of a triangle, that is, the pairs of its points. -/
def sides (t : Finset V) : Finset (Finset V) := t.powersetCard 2

omit [DecidableEq V] in
lemma mem_sides : s ∈ sides t ↔ s ⊆ t ∧ #s = 2 := mem_powersetCard

/-- Two different triangles with a common side. -/
def Joined (t t' : Finset V) : Prop := t ≠ t' ∧ ∃ s ∈ sides t, s ∈ sides t'

instance : DecidableRel (Joined (V := V)) := fun _ _ => inferInstanceAs (Decidable (_ ∧ _))

/-- `T` is divided into pairs, and the two triangles in each pair have a common side. -/
def IsPairing (P : Finpartition T) : Prop := ∀ K ∈ P.parts, ∃ t t', Joined t t' ∧ K = {t, t'}

/-- A partner for each triangle gives such a division. -/
def pairs (T : Finset (Finset V)) (p : Finset V → Finset V) (h1 : ∀ t ∈ T, p t ∈ T)
    (h2 : ∀ t ∈ T, p (p t) = t) : Finpartition T :=
  Finpartition.ofExistsUnique (T.image fun t => {t, p t})
    (by
      intro K hK
      obtain ⟨t, ht, rfl⟩ := mem_image.1 hK
      intro r hr
      rcases mem_insert.1 hr with rfl | hr
      · exact ht
      · exact mem_singleton.1 hr ▸ h1 t ht)
    (by
      intro t ht
      refine ⟨{t, p t}, ⟨mem_image_of_mem _ ht, mem_insert_self _ _⟩, ?_⟩
      rintro K ⟨hK, h⟩
      obtain ⟨r, hr, rfl⟩ := mem_image.1 hK
      rcases mem_insert.1 h with rfl | h
      · rfl
      · obtain rfl := mem_singleton.1 h
        rw [h2 r hr, pair_comm])
    (by
      intro h
      obtain ⟨t, -, h⟩ := mem_image.1 h
      exact (insert_nonempty _ _).ne_empty h)

lemma pairs_parts {p : Finset V → Finset V} (h1 h2) :
    (pairs T p h1 h2).parts = T.image fun t => {t, p t} := rfl

lemma pairs_isPairing {p : Finset V → Finset V} (h1 h2) (h : ∀ t ∈ T, Joined t (p t)) :
    IsPairing (pairs T p h1 h2) := by
  intro K hK
  obtain ⟨t, ht, rfl⟩ := mem_image.1 hK
  exact ⟨t, p t, h t ht, rfl⟩

/-! ### Closed surfaces -/

/-- `T` consists of triangles, and every side of a triangle in `T` is a side of exactly two. -/
structure IsClosed (T : Finset (Finset V)) : Prop where
  three : ∀ t ∈ T, #t = 3
  two : ∀ t ∈ T, ∀ s ∈ sides t, #{r ∈ T | s ∈ sides r} = 2

/-- The graph whose vertices are the triangles. -/
def graph (T : Finset (Finset V)) : SimpleGraph T where
  Adj t t' := Joined t.1 t'.1
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.imp fun _ => And.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

/-- Two different triangles have at most one common side, because two sides contain all three
points. -/
lemma one_side (ht : #t = 3) (ht' : #t' = 3) (hne : t ≠ t') {s s' : Finset V} (h1 : s ∈ sides t)
    (h2 : s ∈ sides t') (h3 : s' ∈ sides t) (h4 : s' ∈ sides t') : s = s' := by
  rw [mem_sides] at h1 h2 h3 h4
  by_contra h
  have h5 : #s < #(s ∪ s') := card_lt_card (Finset.ssubset_iff_subset_ne.2 ⟨subset_union_left,
    fun e => h (eq_of_subset_of_card_le (e ▸ subset_union_right) (by omega)).symm⟩)
  have h6 : s ∪ s' = t := eq_of_subset_of_card_le (union_subset h1.1 h3.1) (by omega)
  have h7 : s ∪ s' = t' := eq_of_subset_of_card_le (union_subset h2.1 h4.1) (by omega)
  exact hne (h6.symm.trans h7)

/-- The other triangle with the side `s`. -/
lemma other (hT : IsClosed T) (ht : t ∈ T) (hs : s ∈ sides t) :
    ∃ r ∈ T, r ≠ t ∧ s ∈ sides r ∧ ({r ∈ T | s ∈ sides r} : Finset _) = {t, r} := by
  obtain ⟨a, b, hab, e⟩ := card_eq_two.1 (hT.two t ht s hs)
  have h1 : t ∈ ({a, b} : Finset _) := e ▸ mem_filter.2 ⟨ht, hs⟩
  have ha := mem_filter.1 (e ▸ mem_insert_self a {b} : a ∈ ({r ∈ T | s ∈ sides r} : Finset _))
  have hb := mem_filter.1 (e ▸ mem_insert_of_mem (mem_singleton_self b) :
    b ∈ ({r ∈ T | s ∈ sides r} : Finset _))
  rcases mem_insert.1 h1 with rfl | h1
  · exact ⟨b, hb.1, hab.symm, hb.2, e⟩
  · obtain rfl := mem_singleton.1 h1
    exact ⟨a, ha.1, hab, ha.2, e.trans (pair_comm _ _)⟩

/-- Step 1. The three sides of a triangle lead to three different neighbours. -/
lemma degree (hT : IsClosed T) (t : T) : ((graph T).neighborSet t).ncard = 3 := by
  have h3 := hT.three _ t.2
  choose! o o1 o2 o3 _ using fun s (hs : s ∈ sides t.1) => other hT t.2 hs
  have e : Subtype.val '' (graph T).neighborSet t = ((sides t.1).image o : Set (Finset V)) := by
    ext r
    simp only [Set.mem_image, mem_neighborSet, coe_image, Finset.mem_coe]
    constructor
    · rintro ⟨r, ⟨hne, s, hs, hs'⟩, rfl⟩
      refine ⟨s, hs, ?_⟩
      obtain ⟨r', h1, h2, h3, h4⟩ := other hT t.2 hs
      have a : o s ∈ ({t.1, r'} : Finset _) := h4 ▸ mem_filter.2 ⟨o1 s hs, o3 s hs⟩
      have b : r.1 ∈ ({t.1, r'} : Finset _) := h4 ▸ mem_filter.2 ⟨r.2, hs'⟩
      have a := (mem_insert.1 a).resolve_left (o2 s hs)
      have b := (mem_insert.1 b).resolve_left hne.symm
      exact (mem_singleton.1 a).trans (mem_singleton.1 b).symm
    · rintro ⟨s, hs, rfl⟩
      exact ⟨⟨o s, o1 s hs⟩, ⟨(o2 s hs).symm, s, hs, o3 s hs⟩, rfl⟩
  rw [← Set.ncard_image_of_injective _ Subtype.val_injective, e, Set.ncard_coe_finset,
    card_image_of_injOn, sides, card_powersetCard, h3]
  · rfl
  · intro s hs s' hs' h
    have hs : s ∈ sides t.1 := hs
    have hs' : s' ∈ sides t.1 := hs'
    have h : o s = o s' := h
    exact one_side h3 (hT.three _ (o1 s hs)) (o2 s hs).symm hs (o3 s hs) hs' (h ▸ o3 s' hs')

/-- A triangle has two sides that contain a given one of its points, and none for other points. -/
lemma sides_at (ht : #t = 3) (u : V) : #{s ∈ sides t | u ∈ s} = if u ∈ t then 2 else 0 := by
  split_ifs with hu
  · have e : ({s ∈ sides t | u ∈ s} : Finset _) = (t.erase u).image fun w => {u, w} := by
      ext s
      simp only [mem_filter, mem_sides, mem_image, mem_erase]
      constructor
      · rintro ⟨⟨h1, h2⟩, h3⟩
        obtain ⟨w, hw⟩ := card_eq_one.1 (show #(s.erase u) = 1 by rw [card_erase_of_mem h3, h2])
        have hw' : w ∈ s.erase u := hw ▸ mem_singleton_self w
        exact ⟨w, ⟨(mem_erase.1 hw').1, h1 (mem_erase.1 hw').2⟩, by rw [← hw, insert_erase h3]⟩
      · rintro ⟨w, ⟨h1, h2⟩, rfl⟩
        exact ⟨⟨insert_subset hu (singleton_subset_iff.2 h2), card_pair h1.symm⟩,
          mem_insert_self _ _⟩
    rw [e, card_image_of_injOn, card_erase_of_mem hu, ht]
    intro w hw w' hw' h
    have hw := (mem_erase.1 (Finset.mem_coe.1 hw)).1
    have h : ({u, w} : Finset V) = {u, w'} := h
    have : w ∈ ({u, w'} : Finset V) := h ▸ mem_insert_of_mem (mem_singleton_self w)
    exact mem_singleton.1 ((mem_insert.1 this).resolve_left hw)
  · exact card_eq_zero.2 (filter_eq_empty_iff.2 fun s hs h => hu ((mem_sides.1 hs).1 h))

/-- Step 2. The graph has no bridge. -/
lemma no_bridge (hT : IsClosed T) (t t' : T) (h : (graph T).Adj t t') :
    ¬ (graph T).IsBridge s(t, t') := by
  classical
  intro hb
  rw [isBridge_iff] at hb
  set H := (graph T) \ fromEdgeSet {s(t, t')} with hH
  obtain ⟨hne, s₀, hs, hs'⟩ := h
  obtain ⟨u, hu⟩ : s₀.Nonempty := card_pos.1 (by rw [(mem_sides.1 hs).2]; omega)
  -- `K` is the set of the triangles in the component of `t` without the edge.
  let K : Finset (Finset V) := (univ.filter fun r : T => H.Reachable t r).image Subtype.val
  have memK : ∀ r (hr : r ∈ T), r ∈ K ↔ H.Reachable t ⟨r, hr⟩ := by
    intro r hr; simp [K, hr]
  have KT : ∀ r ∈ K, r ∈ T := by
    intro r hr; obtain ⟨r, -, rfl⟩ := mem_image.1 hr; exact r.2
  have tK : t.1 ∈ K := (memK _ t.2).2 (Reachable.refl _)
  have tK' : t'.1 ∉ K := fun h => hb ((memK _ t'.2).1 h)
  -- The side `s₀` belongs to exactly one triangle in `K`.
  have c0 : #{r ∈ K | s₀ ∈ sides r} = 1 := by
    obtain ⟨r, h1, h2, h3, h4⟩ := other hT t.2 hs
    have e : t'.1 ∈ ({t.1, r} : Finset _) := h4 ▸ mem_filter.2 ⟨t'.2, hs'⟩
    have e := mem_singleton.1 ((mem_insert.1 e).resolve_left hne.symm)
    refine card_eq_one.2 ⟨t.1, eq_singleton_iff_unique_mem.2 ⟨mem_filter.2 ⟨tK, hs⟩, ?_⟩⟩
    intro x hx
    obtain ⟨hx, hxs⟩ := mem_filter.1 hx
    have : x ∈ ({t.1, r} : Finset _) := h4 ▸ mem_filter.2 ⟨KT x hx, hxs⟩
    refine (mem_insert.1 this).resolve_right fun a => tK' ?_
    rw [e, ← mem_singleton.1 a]; exact hx
  -- Every other side belongs to two triangles in `K` or to none.
  have c1 : ∀ s, s ≠ s₀ → Even #{r ∈ K | s ∈ sides r} := by
    intro s hne'
    rcases eq_empty_or_nonempty ({r ∈ K | s ∈ sides r} : Finset _) with e | ⟨r, hr⟩
    · rw [e]; exact Even.zero
    obtain ⟨hr, hrs⟩ := mem_filter.1 hr
    have : ({x ∈ K | s ∈ sides x} : Finset _) = {x ∈ T | s ∈ sides x} := by
      ext x
      simp only [mem_filter]
      refine ⟨fun h => ⟨KT x h.1, h.2⟩, fun ⟨hx, hxs⟩ => ⟨?_, hxs⟩⟩
      by_cases hrx : r = x
      · exact hrx ▸ hr
      -- `x` is a neighbour of `r` by another edge.
      rw [memK x hx]
      refine ((memK r (KT r hr)).1 hr).trans (Adj.reachable ?_)
      rw [hH, sdiff_adj]
      refine ⟨⟨hrx, s, hrs, hxs⟩, ?_⟩
      rw [fromEdgeSet_adj]
      rintro ⟨h, -⟩
      have h := Set.mem_singleton_iff.1 h
      have key := fun s' => one_side (s' := s') (hT.three _ t.2) (hT.three _ t'.2) hne hs hs'
      rcases Sym2.eq_iff.1 h with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact hne' (key s (h1 ▸ hrs) (h2 ▸ hxs)).symm
      · exact hne' (key s (h2 ▸ hxs) (h1 ▸ hrs)).symm
    rw [this, hT.two r (KT r hr) s hrs]; exact even_two
  -- Count the pairs of a triangle in `K` and one of its sides that contains `u`.
  let Q : Finset (Finset V) := (K.biUnion sides).filter (u ∈ ·)
  have count := sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (s := K) (t := Q)
    fun r s => s ∈ sides r
  have left : Even (∑ r ∈ K, #(bipartiteAbove (fun r s => s ∈ sides r) Q r)) := by
    refine Finset.even_sum _ fun r hr => ?_
    have e : bipartiteAbove (fun r s => s ∈ sides r) Q r = {s ∈ sides r | u ∈ s} := by
      ext s
      simp only [bipartiteAbove, Q, mem_filter, mem_biUnion]
      exact ⟨fun h => ⟨h.2, h.1.2⟩, fun h => ⟨⟨⟨r, hr, h.1⟩, h.2⟩, h.1⟩⟩
    rw [e, sides_at (hT.three r (KT r hr))]
    split_ifs <;> decide
  have right : Odd (∑ s ∈ Q, #(bipartiteBelow (fun r s => s ∈ sides r) K s)) := by
    have hQ : s₀ ∈ Q := mem_filter.2 ⟨mem_biUnion.2 ⟨_, tK, hs⟩, hu⟩
    rw [← add_sum_erase _ _ hQ]
    exact (c0 ▸ odd_one : Odd #{r ∈ K | s₀ ∈ sides r}).add_even
      (Finset.even_sum _ fun s hs => c1 s (mem_erase.1 hs).1)
  rw [count] at left
  exact Nat.not_even_iff_odd.2 right left

/-- **`comb.pairs.triangles.proof`**. The triangles of a closed surface can be divided into pairs
with a common side. Step 3 is Petersen's theorem. -/
theorem triangles (T : Finset (Finset V)) (hT : IsClosed T) :
    ∃ P : Finpartition T, IsPairing P := by
  classical
  obtain ⟨M, hM, hc⟩ := Arche.Lessons.GeneralMatchings.Petersen.petersen (degree hT) (no_bridge hT)
  choose p hp using hc
  have pp : ∀ t, p (p t) = t := fun t => hM.unique (hp _) (hp t).symm
  let q : Finset V → Finset V := fun t => if h : t ∈ T then p ⟨t, h⟩ else t
  have hq : ∀ t (h : t ∈ T), q t = p ⟨t, h⟩ := fun t h => by simp [q, h]
  refine ⟨pairs T q (fun t ht => hq t ht ▸ (p _).2) (fun t ht => ?_),
    pairs_isPairing _ _ fun t ht => hq t ht ▸ hM.le (hp ⟨t, ht⟩)⟩
  rw [hq t ht, hq _ (p _).2, Subtype.coe_eta, pp]

/-! ### The octahedron -/

/-- A choice of three signs, that is, a corner of a cube. The first two signs give the place in the
bottom or in the top, and the third one says which of the two it is. -/
abbrev Corner := (Bool × Bool) × Bool

/-- The triangle with the points `s₁e₁`, `s₂e₂`, `s₃e₃`. The point `(i, s)` stands for `± eᵢ`. -/
def face (c : Corner) : Finset (Fin 3 × Bool) := {(0, c.1.1), (1, c.1.2), (2, c.2)}

def octahedron : Finset (Finset (Fin 3 × Bool)) := univ.image face

/-- Change one sign in the bottom or in the top. -/
def turn (i : Fin 3) (q : Bool × Bool) : Bool × Bool :=
  if i = 0 then (!q.1, q.2) else if i = 1 then (q.1, !q.2) else q

/-- Change the sign with the number `i`: go along an edge of the cube. -/
def flip (i : Fin 3) (c : Corner) : Corner := if i = 2 then (c.1, !c.2) else (turn i c.1, c.2)

lemma face_injective : Function.Injective face := by decide +kernel

/-- Two triangles have a common side exactly if they differ in one sign. -/
lemma face_joined : ∀ c c', Joined (face c) (face c') ↔ ∃ i, flip i c = c' := by decide +kernel

lemma flip_flip : ∀ i c, flip i (flip i c) = c := by decide
lemma flip_ne : ∀ i c, flip i c ≠ c := by decide
lemma flip_left : ∀ i j c, flip i c = flip j c → i = j := by decide

/-- A perfect matching of the cube: `d c` is the direction of the edge that is used at `c`. -/
def IsCube (d : Corner → Fin 3) : Prop := ∀ c, d (flip (d c) c) = d c

instance : DecidablePred IsCube := fun _ => inferInstanceAs (Decidable (∀ _, _))

lemma mem_oct (c : Corner) : face c ∈ octahedron := mem_image_of_mem _ (mem_univ c)

/-- The partner of a triangle. -/
noncomputable def mate (d : Corner → Fin 3) (t : Finset (Fin 3 × Bool)) : Finset (Fin 3 × Bool) :=
  Function.extend face (fun c => face (flip (d c) c)) id t

lemma mate_face (d : Corner → Fin 3) (c : Corner) : mate d (face c) = face (flip (d c) c) :=
  face_injective.extend_apply _ _ c

/-- The division that belongs to a perfect matching of the cube. -/
noncomputable def division (d : {d // IsCube d}) :
    {P : Finpartition octahedron // IsPairing P} :=
  ⟨pairs octahedron (mate d.1)
    (by intro t ht; obtain ⟨c, -, rfl⟩ := mem_image.1 ht; rw [mate_face]; exact mem_oct _)
    (by
      intro t ht; obtain ⟨c, -, rfl⟩ := mem_image.1 ht
      rw [mate_face, mate_face, d.2 c, flip_flip]),
  pairs_isPairing _ _ (by
    intro t ht; obtain ⟨c, -, rfl⟩ := mem_image.1 ht
    rw [mate_face]; exact (face_joined _ _).2 ⟨_, rfl⟩)⟩

lemma division_part (d : {d // IsCube d}) (c : Corner) :
    {face c, face (flip (d.1 c) c)} ∈ (division d).1.parts :=
  mem_image.2 ⟨face c, mem_oct c, by rw [mate_face]⟩

/-- Step 1. The divisions of the octahedron correspond to the perfect matchings of the cube. -/
lemma division_bijective : Function.Bijective division := by
  constructor
  · intro d d' h
    refine Subtype.ext (funext fun c => ?_)
    have h1 := division_part d c
    rw [h] at h1
    have h2 := (division d').1.eq_of_mem_parts h1 (division_part d' c) (mem_insert_self _ _)
      (mem_insert_self _ _)
    have h3 : face (flip (d.1 c) c) ∈ ({face c, face (flip (d'.1 c) c)} : Finset _) :=
      h2 ▸ mem_insert_of_mem (mem_singleton_self _)
    have h4 := (mem_insert.1 h3).resolve_left fun e => flip_ne _ _ (face_injective e)
    exact flip_left _ _ _ (face_injective (mem_singleton.1 h4))
  · rintro ⟨P, hP⟩
    -- The part that contains the triangle of `c` gives a direction.
    have : ∀ c, ∃ i, {face c, face (flip i c)} ∈ P.parts := by
      intro c
      obtain ⟨K, hK, hc⟩ := P.exists_mem (mem_oct c)
      obtain ⟨t, t', h, rfl⟩ := hP K hK
      have key : ∀ r, Joined (face c) r → r ∈ octahedron → ∃ i, r = face (flip i c) := by
        intro r hr hro
        obtain ⟨c', -, rfl⟩ := mem_image.1 hro
        obtain ⟨i, rfl⟩ := (face_joined _ _).1 hr
        exact ⟨i, rfl⟩
      have h1 : t ∈ octahedron := P.le hK (mem_insert_self _ _)
      have h2 : t' ∈ octahedron := P.le hK (mem_insert_of_mem (mem_singleton_self _))
      rcases mem_insert.1 hc with rfl | hc
      · obtain ⟨i, rfl⟩ := key _ h h2
        exact ⟨i, hK⟩
      · obtain rfl := mem_singleton.1 hc
        obtain ⟨i, rfl⟩ := key _ ⟨h.1.symm, h.2.imp fun _ => And.symm⟩ h1
        exact ⟨i, by rwa [pair_comm]⟩
    choose d hd using this
    have cube : IsCube d := by
      intro c
      have h1 := P.eq_of_mem_parts (hd (flip (d c) c)) (hd c) (mem_insert_self _ _)
        (mem_insert_of_mem (mem_singleton_self _))
      have h2 : face (flip (d (flip (d c) c)) (flip (d c) c)) ∈
          ({face c, face (flip (d c) c)} : Finset _) :=
        h1 ▸ mem_insert_of_mem (mem_singleton_self _)
      rcases mem_insert.1 h2 with h2 | h2
      · exact flip_left _ _ _ ((face_injective h2).trans (flip_flip _ _).symm)
      · exact (flip_ne _ _ (face_injective (mem_singleton.1 h2))).elim
    refine ⟨⟨d, cube⟩, Subtype.ext (Finpartition.ext (Finset.ext fun K => ⟨fun hK => ?_,
      fun hK => ?_⟩))⟩
    · obtain ⟨t, ht, rfl⟩ := mem_image.1 hK
      obtain ⟨c, -, rfl⟩ := mem_image.1 ht
      rw [mate_face]; exact hd c
    · obtain ⟨t, ht⟩ := P.nonempty_of_mem_parts hK
      obtain ⟨c, -, rfl⟩ := mem_image.1 (P.le hK ht)
      rw [P.eq_of_mem_parts hK (hd c) ht (mem_insert_self _ _)]
      exact division_part ⟨d, cube⟩ c

/-- The matchings in the bottom, or in the top, that cover all places except those of `U`. At the
places of `U` the vertical direction `2` is written. -/
def level (U : Finset (Bool × Bool)) : Finset (Bool × Bool → Fin 3) :=
  {b | (∀ q, b q = 2 ↔ q ∈ U) ∧ ∀ q, b (turn (b q) q) = b q}

/-- One way if all four vertical edges are used, two if none is, one if they stand at two
neighbours, and no way for two opposite places or an odd number. -/
lemma level_card : ∀ U, #(level U) = if U = univ then 1 else if U = ∅ then 2 else
    if #U = 2 ∧ ∃ q ∈ U, ∃ i, i ≠ 2 ∧ turn i q ∈ U then 1 else 0 := by decide +kernel

/-- There are four sets of two neighbours. -/
lemma neighbours_card : #{U : Finset (Bool × Bool) | #U = 2 ∧ ∃ q ∈ U, ∃ i, i ≠ 2 ∧ turn i q ∈ U} =
    4 := by decide +kernel

/-- Step 2. The cube has nine perfect matchings. -/
lemma cube_card : #{d | IsCube d} = 9 := by
  -- `U` is the set of the bottom vertices whose vertical edge is used.
  have h1 := card_eq_sum_card_fiberwise (s := ({d | IsCube d} : Finset _)) (t := univ)
    (f := fun d => ({q | d (q, false) = 2} : Finset (Bool × Bool))) (fun _ _ => mem_coe.2 (mem_univ _))
  -- The rest is a matching in the bottom and one in the top.
  have h2 : ∀ U : Finset (Bool × Bool), #{d ∈ ({d | IsCube d} : Finset (Corner → Fin 3)) |
      ({q | d (q, false) = 2} : Finset (Bool × Bool)) = U} = #(level U) * #(level U) := by
    intro U
    rw [← card_product]
    refine card_nbij' (fun d => (fun q => d (q, false), fun q => d (q, true)))
      (fun b c => if c.2 then b.2 c.1 else b.1 c.1) ?_ ?_ ?_ ?_
    · intro d hd
      simp only [coe_filter, mem_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hd
      obtain ⟨hd, rfl⟩ := hd
      have up : ∀ q z, d (q, z) = 2 → d (q, !z) = 2 := fun q z h => by
        have := hd (q, z); rwa [h] at this
      have side : ∀ z q, d (turn (d (q, z)) q, z) = d (q, z) := by
        intro z q
        by_cases h : d (q, z) = 2
        · rw [h]; exact h
        · have := hd (q, z); rwa [flip, ite_eq_right h] at this
      simp only [coe_product, Set.mem_prod, mem_coe, level, mem_filter, mem_univ, true_and]
      exact ⟨⟨fun _ => trivial, side false⟩, ⟨fun q => ⟨up q true, up q false⟩, side true⟩⟩
    · rintro ⟨b, t⟩ h
      simp only [coe_product, Set.mem_prod, mem_coe, level, mem_filter, mem_univ, true_and] at h
      obtain ⟨⟨b1, b2⟩, t1, t2⟩ := h
      simp only [coe_filter, mem_filter, mem_univ, true_and, Set.mem_ofPred_eq]
      refine ⟨?_, by ext q; simp [b1]⟩
      rintro ⟨q, z⟩
      cases z
      · by_cases h : b q = 2
        · simp [flip, h, (t1 q).2 ((b1 q).1 h)]
        · simp [flip, h, b2]
      · by_cases h : t q = 2
        · simp [flip, h, (b1 q).2 ((t1 q).1 h)]
        · simp [flip, h, t2]
    · intro d _
      funext ⟨q, z⟩
      cases z <;> simp
    · intro b _
      simp
  rw [h1, sum_congr rfl fun U _ => h2 U]
  have e : ∀ U : Finset (Bool × Bool), #(level U) * #(level U) = (if U = univ then 1 else 0) +
      (if U = ∅ then 2 * 2 else 0) +
      if #U = 2 ∧ ∃ q ∈ U, ∃ i, i ≠ 2 ∧ turn i q ∈ U then 1 else 0 := by
    intro U
    rw [level_card]
    by_cases h1 : U = univ
    · subst h1; decide
    by_cases h2 : U = ∅
    · subst h2; decide
    simp only [h1, h2, ite_false]
    split_ifs <;> rfl
  rw [sum_congr rfl fun U _ => e U, sum_add_distrib, sum_add_distrib, sum_ite_eq' univ, sum_ite_eq',
    sum_boole, neighbours_card]
  simp

/-- The triangle `abc` and the triangles `abx`, `bcy`, `caz`, with the points `a, b, c, x, y, z`
written as `0, …, 5`. -/
def star : Finset (Finset (Fin 6)) := {{0, 1, 2}, {0, 1, 3}, {1, 2, 4}, {2, 0, 5}}

/-- Each of the outer triangles has a common side only with `abc`. -/
lemma star_joined : ∀ t ∈ star, ∀ t' ∈ star, Joined t t' ↔ t ≠ t' ∧ (t = {0, 1, 2} ∨ t' = {0, 1, 2}) := by
  decide +kernel

/-- Step 3. There is no division into pairs. -/
lemma star_no (P : Finpartition star) : ¬ IsPairing P := by
  intro hP
  -- Each pair contains `abc`.
  have h1 : ∀ K ∈ P.parts, ({0, 1, 2} : Finset (Fin 6)) ∈ K := by
    intro K hK
    obtain ⟨t, t', h, rfl⟩ := hP K hK
    rcases ((star_joined t (P.le hK (mem_insert_self _ _)) t'
      (P.le hK (mem_insert_of_mem (mem_singleton_self _)))).1 h).2 with rfl | rfl
    exacts [mem_insert_self _ _, mem_insert_of_mem (mem_singleton_self _)]
  -- So there is only one pair, but there are four triangles.
  obtain ⟨K, hK, -⟩ := P.exists_mem (show ({0, 1, 2} : Finset (Fin 6)) ∈ star by decide)
  have h2 : star ⊆ K := by
    intro t ht
    obtain ⟨L, hL, h⟩ := P.exists_mem ht
    exact P.eq_of_mem_parts hL hK (h1 L hL) (h1 K hK) ▸ h
  obtain ⟨t, t', -, rfl⟩ := hP K hK
  have h3 := (card_le_card h2).trans card_le_two
  exact absurd h3 (by decide)

/-- **`x.comb.pairs.octahedron.solution`**. (a) The eight triangles of the octahedron can be divided
in nine ways into pairs with a common side. (b) The four triangles of `star` hang together along
common sides, each side belongs to at most two of them, and they cannot be divided so. -/
theorem octahedronPairs :
    (#octahedron = 8 ∧ IsClosed octahedron ∧
      Nat.card {P : Finpartition octahedron // IsPairing P} = 9) ∧
    #star = 4 ∧ (∀ t ∈ star, #t = 3) ∧ (graph star).Connected ∧
      (∀ s, #{t ∈ star | s ∈ sides t} ≤ 2) ∧ ¬ ∃ P : Finpartition star, IsPairing P := by
  refine ⟨⟨by decide +kernel, ⟨by decide +kernel, by decide +kernel⟩, ?_⟩, by decide, by decide,
    ?_, by decide +kernel, fun ⟨P, hP⟩ => star_no P hP⟩
  · rw [← Nat.card_congr (Equiv.ofBijective _ division_bijective), Nat.card_eq_fintype_card,
      Fintype.card_subtype, cube_card]
  · let m : star := ⟨{0, 1, 2}, by decide⟩
    have h : ∀ t : star, (graph star).Reachable m t := by
      intro t
      by_cases e : m = t
      · exact e ▸ Reachable.refl _
      · exact Adj.reachable (G := graph star) ((star_joined _ m.2 _ t.2).2
          ⟨fun h => e (Subtype.ext h), .inl rfl⟩)
    have : Nonempty star := ⟨m⟩
    exact ⟨fun a b => (h a).symm.trans (h b)⟩

end Arche.Lessons.Next.N7Pairs.Triangles
