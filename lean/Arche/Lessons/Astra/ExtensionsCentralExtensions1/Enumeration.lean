import Arche.Lessons.Next.N9Extensions.EgEight

noncomputable section

namespace Arche.Lessons.Astra.ExtensionsCentralExtensions1.Enumeration

open Function Arche.Lessons.LowDegree.BaerSum Arche.Lessons.Next.N9Extensions
open SharedGroups AmongGroups EgEight

abbrev F := ZMod 2
abbrev Z := Z2 (Up V) F
abbrev B := B2 (Up V) F
abbrev a : V := (1, 0)
abbrev b : V := (0, 1)
abbrev c : V := (1, 1)

def normalized := {f : V → V → F // ∀ x, f 0 x = 0 ∧ f x 0 = 0}

theorem countTables : Nat.card normalized = 512 := by
  let X := {x : V // x ≠ 0}
  let e : normalized ≃ (X → X → F) := {
    toFun f x y := f.val x.val y.val
    invFun g := ⟨fun x y => if hx : x = 0 then 0 else
        if hy : y = 0 then 0 else g ⟨x,hx⟩ ⟨y,hy⟩, by simp⟩
    left_inv f := by
      apply Subtype.ext
      funext x y
      by_cases hx : x = 0
      · simp [hx, (f.property y).1]
      by_cases hy : y = 0
      · simp [hy, (f.property x).2]
      simp [hx, hy]
    right_inv g := by
      funext x y
      simp [x.property, y.property] }
  rw [Nat.card_congr e, Nat.card_fun, Nat.card_fun,
    show Nat.card X = 3 by rw [Nat.card_eq_fintype_card]; decide,
    show Nat.card F = 2 by rw [Nat.card_eq_fintype_card]; decide]
  decide

def entry (f : Z) (x y : V) := f.val (up x) (up y)

theorem left (f : Z) (x y : V) :
    entry f (x+y) y = entry f x y + entry f y y := by
  have h := cocycle_eq f (up x) (up y) (up y)
  rw [← up_add, ← up_add, show y + y = 0 from (by decide : ∀ t : V, t+t = 0) y,
    up_zero, (f.property.1 _).2, add_zero, add_comm (f.val (up x) (up y))] at h
  exact ((CharTwo.add_eq_iff_eq_add).mp h.symm).trans (add_comm _ _)

theorem right (f : Z) (x y : V) :
    entry f x (x+y) = entry f x y + entry f x x := by
  have h := cocycle_eq f (up x) (up x) (up y)
  rw [← up_add, ← up_add, show x + x = 0 from (by decide : ∀ t : V, t+t = 0) x,
    up_zero, (f.property.1 _).1, add_zero, add_comm (f.val (up x) (up y))] at h
  exact ((CharTwo.add_eq_iff_eq_add).mp h).trans (add_comm _ _)

def coeff (f : Z) : V × V :=
  ((entry f a a, entry f b b), (entry f a b, entry f b a))

theorem determines : Injective coeff := by
  intro f g h
  simp only [coeff, Prod.mk.injEq] at h
  obtain ⟨⟨aa,bb⟩,ab,ba⟩ := h
  have ac : entry f a c = entry g a c := by
    change entry f a (a+b) = entry g a (a+b)
    rw [right, right, ab, aa]
  have bc : entry f b c = entry g b c := by
    change entry f b (b+a) = entry g b (b+a)
    rw [right, right, ba, bb]
  have ca : entry f c a = entry g c a := by
    change entry f (b+a) a = entry g (b+a) a
    rw [left, left, ba, aa]
  have cb : entry f c b = entry g c b := by
    change entry f (a+b) b = entry g (a+b) b
    rw [left, left, ab, bb]
  have cc : entry f c c = entry g c c := by
    change entry f (a+c) c = entry g (a+c) c at bc
    rw [left, left, ac] at bc
    exact add_left_cancel bc
  apply Subtype.ext
  funext x y
  suffices ∀ x y : V, entry f x y = entry g x y from this x y
  intro u v
  have cases : ∀ x : V, x = 0 ∨ x = a ∨ x = b ∨ x = c := by decide
  obtain rfl|rfl|rfl|rfl := cases u
  · exact (f.property.1 (up v)).1.trans (g.property.1 _).1.symm
  all_goals obtain rfl|rfl|rfl|rfl := cases v
  all_goals first | assumption | exact (f.property.1 _).2.trans (g.property.1 _).2.symm

def matrix (m : V × V) : V →+ V →+ F :=
  AddMonoidHom.mk' (fun x => AddMonoidHom.mk'
    (fun y => m.1.1 * (x.1 * y.1) + m.1.2 * (x.2 * y.2) +
      m.2.1 * (x.1 * y.2) + m.2.2 * (x.2 * y.1))
    fun y z => by simp only [Prod.fst_add, Prod.snd_add]; ring)
    fun x y => AddMonoidHom.ext fun z => by
      simp only [AddMonoidHom.mk'_apply, AddMonoidHom.add_apply, Prod.fst_add, Prod.snd_add]
      ring

def build (m : V × V) : Z := bilinear (matrix m)

theorem read_build (m : V × V) : coeff (build m) = m := by
  simp [coeff, entry, build, bilinear, matrix, a, b, up]

def tables : Z ≃ V × V :=
  ⟨coeff, build, fun f => determines (read_build (coeff f)), read_build⟩

theorem cardZ : Nat.card Z = 16 := by
  rw [Nat.card_congr tables, Nat.card_eq_fintype_card]
  decide

theorem diagonal (m : V × V) :
    form (QuotientAddGroup.mk (build m)) = quad m.1.1 m.1.2 (m.2.1 + m.2.2) := by
  funext x
  change m.1.1 * (x.1 * x.1) + m.1.2 * (x.2 * x.2) +
    m.2.1 * (x.1 * x.2) + m.2.2 * (x.2 * x.1) = _
  rw [sq, sq, quad]
  ring


def C : AddSubgroup (V → F) where
  carrier := {u | u 0 = 0}
  zero_mem' := rfl
  add_mem' := by
    intro x y hx hy
    change x 0 = 0 at hx
    change y 0 = 0 at hy
    change x 0 + y 0 = 0
    rw [hx, hy, zero_add]
  neg_mem' := by
    intro x hx
    change x 0 = 0 at hx
    change -x 0 = 0
    rw [hx, neg_zero]

instance : DecidablePred (· ∈ C) := fun x => decidable_of_iff (x 0 = 0) Iff.rfl

def d : C →+ Z := AddMonoidHom.mk' (fun u =>
  ⟨fun x y => u.val x + u.val y - u.val (x*y), by
    have hu : u.val 0 = 0 := u.property
    constructor
    · intro x
      change V at x
      change u.val 0 + u.val x - u.val (0+x) = 0 ∧ u.val x + u.val 0 - u.val (x+0) = 0
      simp [hu]
    · intro x y z
      suffices ∀ x y z : V,
        u.val y + u.val z - u.val (y+z) + (u.val x + u.val (y+z) - u.val (x+(y+z))) =
        u.val x + u.val y - u.val (x+y) + (u.val (x+y) + u.val z - u.val ((x+y)+z)) from this x y z
      intro x y z
      rw [add_assoc x y z]
      abel⟩) (by
    intro u v
    apply Subtype.ext
    funext x y
    change (u.val x + v.val x) + (u.val y + v.val y) - (u.val (x*y) + v.val (x*y)) =
      (u.val x + u.val y - u.val (x*y)) + (v.val x + v.val y - v.val (x*y))
    abel)

theorem ker_d (u : C) : u ∈ d.ker ↔ ∀ x y : V, u.val x + u.val y = u.val (x+y) := by
  constructor
  · intro h x y
    exact sub_eq_zero.mp (congrArg (fun z : Z => entry z x y) (show d u = 0 from h))
  · intro h
    change d u = 0
    apply Subtype.ext
    funext x y
    exact sub_eq_zero.mpr (h x y)

theorem range_d : d.range = B := by
  ext f
  constructor
  · rintro ⟨u, rfl⟩
    exact ⟨u.val, u.property, fun _ _ => rfl⟩
  · rintro ⟨u, hu, eq⟩
    exact ⟨⟨u, hu⟩, Subtype.ext (funext fun x => funext fun y => (eq x y).symm)⟩

theorem cardC : Nat.card C = 8 := by
  rw [Nat.card_eq_fintype_card]
  decide +kernel

theorem cardKer : Nat.card d.ker = 4 := by
  let e : d.ker ≃ {u : C // ∀ x y : V, u.val x + u.val y = u.val (x+y)} :=
    Equiv.subtypeEquivRight ker_d
  rw [Nat.card_congr e, Nat.card_eq_fintype_card]
  decide +kernel

theorem cardB : Nat.card B = 2 := by
  have eq := AddSubgroup.card_ker_mul_card_range d
  rw [cardKer, range_d, cardC] at eq
  exact Nat.eq_of_mul_eq_mul_left (by decide : 0 < 4) eq

theorem cardH : Nat.card (H V F) = 8 := by
  have eq := B.card_mul_index
  rw [cardB, cardZ] at eq
  change B.index = 8
  omega


def cross : Z := build ((0,0), (1,1))

theorem cross_formula (x y : V) : entry cross x y = x.1 * y.2 + x.2 * y.1 := by
  simp [entry, cross, build, bilinear, matrix, up]

theorem cross_mem : cross ∈ B := by
  refine ⟨corner 1, rfl, ?_⟩
  suffices ∀ x y : V, entry cross x y = corner 1 x + corner 1 y - corner 1 (x+y) from
    fun x y => this x y
  simp only [cross_formula]
  decide

theorem zeroDiagonal (m : V × V) :
    form (QuotientAddGroup.mk (build m)) = 0 ↔
      m.1.1 = 0 ∧ m.1.2 = 0 ∧ m.2.1 = m.2.2 := by
  rw [diagonal]
  simp only [funext_iff, Pi.zero_apply]
  revert m
  decide +kernel

theorem coboundary (f : Z) :
    (f ∈ B ↔ f = 0 ∨ f = cross) ∧ (form (QuotientAddGroup.mk f) = 0 ↔ f ∈ B) := by
  have hz : f ∈ B → form (QuotientAddGroup.mk f) = 0 := fun h =>
    (congrArg form ((QuotientAddGroup.eq_zero_iff f).mpr h)).trans (map_zero _)
  have hc : f = 0 ∨ f = cross → f ∈ B := by
    rintro (rfl|rfl)
    · exact B.zero_mem
    · exact cross_mem
  have hd : form (QuotientAddGroup.mk f) = 0 → f = 0 ∨ f = cross := by
    obtain ⟨⟨⟨α,β⟩,p,r⟩, h⟩ := tables.symm.surjective f
    change build ((α,β),(p,r)) = f at h
    subst f
    intro h
    obtain ⟨rfl,rfl,rfl⟩ : α = 0 ∧ β = 0 ∧ p = r := (zeroDiagonal _).mp h
    rcases (by decide : ∀ t : F, t = 0 ∨ t = 1) p with rfl|rfl
    · left
      apply determines
      rw [read_build]
      rfl
    · exact Or.inr rfl
  exact ⟨⟨hd ∘ hz, hc⟩, ⟨hc ∘ hd, hz⟩⟩

theorem injective : Injective form := by
  refine (injective_iff_map_eq_zero _).mpr fun h hh => ?_
  obtain ⟨f, rfl⟩ := QuotientAddGroup.mk_surjective h
  exact (QuotientAddGroup.eq_zero_iff f).mpr ((coboundary f).2.mp hh)

def Result : Prop :=
  Nat.card normalized = 512 ∧ Nat.card Z = 16 ∧
  (∀ f : Z, ∃! m : V × V, build m = f) ∧
  (∀ f : Z, ∃ w : V →+ V →+ F, bilinear w = f) ∧
  Nat.card C = 8 ∧ Nat.card d.ker = 4 ∧ d.range = B ∧ Nat.card B = 2 ∧
  (∀ x y : V, entry cross x y = x.1 * y.2 + x.2 * y.1) ∧
  (∀ f : Z, (f ∈ B ↔ f = 0 ∨ f = cross) ∧ (form (QuotientAddGroup.mk f) = 0 ↔ f ∈ B)) ∧
  (∀ m : V × V, form (QuotientAddGroup.mk (build m)) = quad m.1.1 m.1.2 (m.2.1 + m.2.2)) ∧
  Injective form ∧ Nat.card (H V F) = 8

theorem enumeration : Result := by
  refine ⟨countTables, cardZ, ?_, ?_, cardC, cardKer, range_d, cardB, cross_formula,
    coboundary, diagonal, injective, cardH⟩
  · intro f
    exact ⟨coeff f, tables.left_inv f, fun m hm => by rw [← hm, read_build]⟩
  · exact fun f => ⟨matrix (coeff f), tables.left_inv f⟩

end Arche.Lessons.Astra.ExtensionsCentralExtensions1.Enumeration
