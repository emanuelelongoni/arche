import Arche.Lessons.Astra.ClaimsDevCombLozengesTriangleNoOneArranged2.Shared

/-! A vertical segment has a triangle on each side, except on the boundary.
An occupied segment sends its right-hand triangle to the left-hand triangle at
the next position of the same walker. An empty segment pairs its own two. -/

/- Adapted from #3175, commit 48db35bdc2, to keep the drill proofs independent
of the as-yet unattached counting and variance lemmas on that branch. -/
namespace Arche.Lessons.Astra.ClaimsDevCombLozengesTriangleNoOneArranged2.Pairs

open Arche.Lessons.Astra.ClaimsDevCombLozengesTriangleNoOneArranged2.Shared
open Arche.Lessons.Tilings.Lozenges Arche.Lessons.Tilings.Lozenges.Tri Finset
open scoped Classical

noncomputable section

variable {a b c : ℕ}

theorem coordinates (a b c : ℕ) (t x : ℤ) :
    InHexagon a c b (t-b,x-t+b) ↔
      0 ≤ t ∧ t ≤ a+b ∧ 0 ≤ x ∧ x ≤ a+c ∧ -(b : ℤ) ≤ x-t ∧ x-t ≤ c := by
  simp only [InHexagon]
  omega

abbrev Site := ℕ × ℤ
def Slot (a b c : ℕ) (p : Site) : Prop :=
  p.1 ≤ a+b ∧ 0 ≤ p.2 ∧ p.2 < (a : ℤ)+c ∧
  -(b : ℤ) ≤ p.2-p.1 ∧ p.2-p.1 < c

def right (b : ℕ) (p : Site) := up (p.1-b) (p.2-p.1+b)
def left (b : ℕ) (p : Site) := down ((p.1 : ℤ)-b-1) (p.2-p.1+b)

theorem right_inside (p : Site) :
    Inside a c b (right b p) ↔ Slot a b c p ∧ p.1 < a+b := by
  simp only [right, Slot, inside_up]
  omega

theorem left_inside (p : Site) :
    Inside a c b (left b p) ↔ Slot a b c p ∧ 0 < p.1 := by
  simp only [left, Slot, inside_down]
  omega

theorem right_inj (b : ℕ) : Function.Injective (right b) := by
  rintro ⟨t,x⟩ ⟨u,y⟩ h
  simp only [right, Tri.up.injEq] at h
  exact Prod.ext (by dsimp; omega) (by dsimp; omega)

theorem left_inj (b : ℕ) : Function.Injective (left b) := by
  rintro ⟨t,x⟩ ⟨u,y⟩ h
  simp only [left, Tri.down.injEq] at h
  exact Prod.ext (by dsimp; omega) (by dsimp; omega)

def point (r : Family a b c) (t : ℕ) (i : Fin c) : Site :=
  (t,walk (packed 0 c) r.val t i)

theorem point_inj (r : Family a b c) {t : ℕ} (ht : t ≤ a+b) :
    Function.Injective (point r t) :=
  fun _ _ h => (r.property.1 _ ht).injective (congrArg Prod.snd h)

theorem point_slot (r : Family a b c) {t : ℕ} (ht : t ≤ a+b) (i : Fin c) :
    Slot a b c (point r t i) := by
  have e := walk_bounds (packed 0 c) r.val i (Nat.zero_le t) ht
  have f := walk_bounds (packed 0 c) r.val i ht le_rfl
  rw [walk_zero] at e
  rw [r.property.2] at f
  simp only [point, Slot, packed] at e f ⊢
  omega

theorem first_full (r : Family a b c) (p : Site) (hp : Slot a b c p) (h : p.1 = 0) :
    ∃ i, p = point r p.1 i := by
  unfold Slot at hp
  refine ⟨⟨p.2.toNat,by omega⟩,Prod.ext rfl ?_⟩
  simp only [point, h, walk_zero, packed]
  omega

theorem last_full (r : Family a b c) (p : Site) (hp : Slot a b c p) (h : p.1 = a+b) :
    ∃ i, p = point r p.1 i := by
  unfold Slot at hp
  refine ⟨⟨(p.2-a).toNat,by omega⟩,Prod.ext rfl ?_⟩
  simp only [point, h, r.property.2, packed]
  omega

inductive Pairing (r : Family a b c) : Site → Site → Prop where
  | step (t : ℕ) (ht : t < a+b) (i : Fin c) :
      Pairing r (point r t i) (point r (t+1) i)
  | hole (p : Site) (hp : Slot a b c p) (empty : ∀ i, p ≠ point r p.1 i) :
      Pairing r p p

variable {r : Family a b c} {p q : Site}

theorem Pairing.inside (e : Pairing r p q) :
    Inside a c b (right b p) ∧ Inside a c b (left b q) := by
  rw [right_inside, left_inside]
  cases e with
  | step t ht i =>
    exact ⟨⟨point_slot _ (by omega) _,ht⟩,point_slot _ ht _, Nat.succ_pos t⟩
  | hole p hp h =>
    refine ⟨⟨hp,lt_of_le_of_ne hp.1 ?_⟩,hp,Nat.pos_of_ne_zero ?_⟩
    · intro he
      obtain ⟨i,hi⟩ := last_full r p hp he
      exact h i hi
    · intro he
      obtain ⟨i,hi⟩ := first_full r p hp he
      exact h i hi

theorem Pairing.forward {q' : Site} (e : Pairing r p q) (e' : Pairing r p q') :
    q = q' := by
  cases e with
  | step t ht i =>
    generalize hp : point r t i = p at e'
    cases e' with
    | step u hu j =>
      have : t = u := congrArg Prod.fst hp
      subst u
      rw [point_inj r ht.le hp]
    | hole p _ he => exact (he i (by rw [← hp]; rfl)).elim
  | hole p _ he =>
    cases e' with
    | step _ _ i => exact (he i rfl).elim
    | hole => rfl

theorem Pairing.backward {p' : Site} (e : Pairing r p q) (e' : Pairing r p' q) :
    p = p' := by
  cases e with
  | step t ht i =>
    generalize hq : point r (t+1) i = q at e'
    cases e' with
    | step u hu j =>
      have : t + 1 = u + 1 := congrArg Prod.fst hq
      have et := Nat.succ.inj this
      subst u
      rw [point_inj r ht hq]
    | hole q _ he => exact (he i (by rw [← hq]; rfl)).elim
  | hole p _ he =>
    cases e' with
    | step _ _ i => exact (he i rfl).elim
    | hole => rfl

theorem outgoing (r : Family a b c) (p : Site) (h : Inside a c b (right b p)) :
    ∃ q, Pairing r p q := by
  obtain ⟨hp, ht⟩ := (right_inside _).mp h
  by_cases e : ∃ i, p = point r p.1 i
  · obtain ⟨i,hi⟩ := e
    exact ⟨_,hi.symm ▸ Pairing.step p.1 ht i⟩
  · exact ⟨_,.hole p hp (not_exists.mp e)⟩

theorem incoming (r : Family a b c) (q : Site) (h : Inside a c b (left b q)) :
    ∃ p, Pairing r p q := by
  obtain ⟨hq, ht⟩ := (left_inside _).mp h
  by_cases e : ∃ i, q = point r q.1 i
  · obtain ⟨i,hi⟩ := e
    have H := Pairing.step (r := r) (q.1-1) (by have := hq.1; omega) i
    rw [Nat.sub_add_cancel ht, ← hi] at H
    exact ⟨_,H⟩
  · exact ⟨_,.hole q hq (not_exists.mp e)⟩

def tile (b : ℕ) (p q : Site) : Finset Tri := {right b p, left b q}

theorem right_mem {p' : Site} :
    right b p' ∈ tile b p q ↔ p' = p := by
  rw [tile, mem_insert, mem_singleton, (right_inj b).eq_iff]
  simp [left, right]

theorem left_mem {q' : Site} :
    left b q' ∈ tile b p q ↔ q' = q := by
  rw [tile, mem_insert, mem_singleton, (left_inj b).eq_iff]
  simp [left, right]

theorem tile_hole (b : ℕ) (p : Site) :
    tile b p p = lozB (p.1-b) (p.2-p.1+b) := rfl

theorem tile_step (r : Family a b c) (t : ℕ) (ht : t < a+b) (i : Fin c) :
    tile b (point r t i) (point r (t+1) i) =
      let u : ℤ := (t : ℤ)-b
      let v := walk (packed 0 c) r.val t i - t + b
      if r.val ⟨t,ht⟩ i then lozC u v else lozA u v := by
  simp only [tile, point, right, left, walk_step _ _ _ ht, rise, lozC, lozA, Nat.cast_add,
    Nat.cast_one]
  split <;> congr 3 <;> omega

theorem Pairing.isLozenge (e : Pairing r p q) :
    Kind ea (tile b p q) ∨ Kind eb (tile b p q) ∨ Kind ec (tile b p q) := by
  rw [kindA,kindB,kindC]
  cases e with
  | hole p _ _ => exact .inr (.inl ⟨_,_,tile_hole b p⟩)
  | step t ht i =>
    rw [tile_step r t ht i]
    dsimp only
    split
    · exact .inr (.inr ⟨_,_,rfl⟩)
    · exact .inl ⟨_,_,rfl⟩

private def box (a b c : ℕ) : Finset Site :=
  range (a+b+1) ×ˢ Ico 0 ((a : ℤ)+c)

def tiles (r : Family a b c) : Finset (Finset Tri) :=
  (((box a b c) ×ˢ (box a b c)).filter fun z => Pairing r z.1 z.2).image
    fun z => tile b z.1 z.2

theorem mem_tiles {d : Finset Tri} :
    d ∈ tiles r ↔ ∃ p q, Pairing r p q ∧ tile b p q = d := by
  have inside_box (p : Site) (hp : Slot a b c p) : p ∈ box a b c :=
    mem_product.mpr ⟨mem_range.mpr (Nat.lt_succ_iff.mpr hp.1), mem_Ico.mpr ⟨hp.2.1,hp.2.2.1⟩⟩
  constructor
  · intro hd
    obtain ⟨⟨p,q⟩, h, e⟩ := mem_image.mp hd
    exact ⟨p,q,(mem_filter.mp h).2,e⟩
  · rintro ⟨p,q,h,rfl⟩
    exact mem_image.mpr ⟨(p,q),mem_filter.mpr ⟨mem_product.mpr
      ⟨inside_box p ((right_inside _).mp h.inside.1).1,inside_box q ((left_inside _).mp h.inside.2).1⟩,h⟩,rfl⟩

theorem covers (r : Family a b c) : IsTiling a c b (tiles r) where
  lozenge d hd := by
    obtain ⟨p,q,h,rfl⟩ := mem_tiles.mp hd
    exact h.isLozenge
  inside d hd z hz := by
    obtain ⟨p,q,h,rfl⟩ := mem_tiles.mp hd
    rw [tile,mem_insert,mem_singleton] at hz
    rcases hz with rfl | rfl
    · exact h.inside.1
    · exact h.inside.2
  cover z hz := by
    cases z with
    | up u v =>
      let p : Site := ((u+b).toNat,u+v)
      have e : up u v = right b p := by
        rw [inside_up] at hz
        simp only [right,p,Tri.up.injEq]
        omega
      rw [e] at hz ⊢
      obtain ⟨q,h⟩ := outgoing r p hz
      refine ⟨_,⟨mem_tiles.mpr ⟨p,q,h,rfl⟩,right_mem.mpr rfl⟩,?_⟩
      rintro d ⟨hd,hm⟩
      obtain ⟨p',q',h',rfl⟩ := mem_tiles.mp hd
      obtain rfl := right_mem.mp hm
      rw [h'.forward h]
    | down u v =>
      let q : Site := ((u+b+1).toNat,u+v+1)
      have e : down u v = left b q := by
        rw [inside_down] at hz
        simp only [left,q,Tri.down.injEq]
        omega
      rw [e] at hz ⊢
      obtain ⟨p,h⟩ := incoming r q hz
      refine ⟨_,⟨mem_tiles.mpr ⟨p,q,h,rfl⟩,left_mem.mpr rfl⟩,?_⟩
      rintro d ⟨hd,hm⟩
      obtain ⟨p',q',h',rfl⟩ := mem_tiles.mp hd
      obtain rfl := left_mem.mp hm
      rw [h'.backward h]

def place (r : Family a b c) : Tiling a b c := ⟨tiles r,covers r⟩

end

end Arche.Lessons.Astra.ClaimsDevCombLozengesTriangleNoOneArranged2.Pairs
