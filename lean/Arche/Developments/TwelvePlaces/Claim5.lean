import Arche.Lessons.Category.Universal
import Mathlib.Algebra.Category.Grp.Basic
import Mathlib.GroupTheory.Coprod.Basic
import Mathlib.GroupTheory.SpecificGroups.Dihedral
import Mathlib.SetTheory.Cardinal.Finite

set_option autoImplicit false

namespace Arche.Developments.TwelvePlaces.Claim5

/-!
Certificate for the claim `m5` of `dev.cat.product-examples.slice.twelve-places`, stated in "Groups the other
way round" and its pause. `GrpCat` and `CommGrpCat` are the categories of all groups and of the commutative
groups, with all homomorphisms. In Lean `f ≫ g` is first `f`, then `g`.
-/

open CategoryTheory
open Arche.Lessons.Category.Universal (Coproduct)

universe u v w

/-- If the values of `a` and `b` can always be exchanged, `(g, h) ↦ a(g) b(h)` is a homomorphism. -/
def together {G : Type u} {H : Type v} {K : Type w} [Group G] [Group H] [Group K] (a : G →* K) (b : H →* K)
    (h : ∀ x y, a x * b y = b y * a x) : G × H →* K where
  toFun z := a z.1 * b z.2
  map_one' := by simp
  map_mul' z z' := by
    simp only [Prod.fst_mul, Prod.snd_mul, map_mul]
    rw [mul_assoc, ← mul_assoc (a z'.1), h z'.1 z.2]
    simp only [mul_assoc]

/-- The first half of the claim, for groups in any universes. -/
theorem out_of_pairs {G : Type u} {H : Type v} {K : Type w} [Group G] [Group H] [Group K] (a : G →* K)
    (b : H →* K) :
    ((∃ f : G × H →* K, (∀ x, f (x, 1) = a x) ∧ ∀ y, f (1, y) = b y) ↔ ∀ x y, a x * b y = b y * a x) ∧
    ∀ f : G × H →* K, (∀ x, f (x, 1) = a x) → (∀ y, f (1, y) = b y) → ∀ x y, f (x, y) = a x * b y := by
  refine ⟨⟨?_, fun h => ⟨together a b h, fun x => ?_, fun y => ?_⟩⟩, fun f ha hb x y => ?_⟩
  · rintro ⟨f, ha, hb⟩ x y
    rw [← ha, ← hb, ← map_mul, ← map_mul]
    simp
  · simp [together]
  · simp [together]
  · rw [← ha, ← hb, ← map_mul]
    simp

/-- For an element `h` with `h² = 1`, the homomorphism from a group with two elements that sends the
neutral element to `1` and the other one to `h`. -/
theorem flip {G : Type u} {H : Type v} [Group G] [Group H] (two : Nat.card G = 2) (h : H) (hh : h * h = 1) :
    ∃ a : G →* H, ∀ g, g ≠ 1 → a g = h := by
  classical
  have : Finite G := Nat.finite_of_card_ne_zero (by omega)
  -- Two elements different from `1` are equal.
  have same : ∀ x y : G, x ≠ 1 → y ≠ 1 → x = y := fun x y hx hy =>
    ((Nat.card_eq_two_iff' 1).mp two).unique hx hy
  have square : ∀ x : G, x * x = 1 := fun x => by
    have := pow_card_eq_one' (x := x)
    rwa [two, pow_two] at this
  refine ⟨MonoidHom.mk' (fun g => if g = 1 then 1 else h) fun x y => ?_, fun g hg => by simp [hg]⟩
  by_cases hx : x = 1
  · simp [hx]
  by_cases hy : y = 1
  · simp [hy]
  obtain rfl := same x y hx hy
  simp [hx, square, hh]

/-- The commutative groups: `G × H` with `g ↦ (g, 1)` and `h ↦ (1, h)` is a sum. -/
theorem commutative (G H : CommGrpCat.{u}) :
    Coproduct (C := CommGrpCat.{u}) (P := CommGrpCat.of (G × H))
      (CommGrpCat.ofHom (MonoidHom.inl G H)) (CommGrpCat.ofHom (MonoidHom.inr G H)) := by
  intro S a b
  have h : ∀ x y, a.hom x * b.hom y = b.hom y * a.hom x := fun _ _ => mul_comm _ _
  refine ⟨CommGrpCat.ofHom (together a.hom b.hom h), ⟨?_, ?_⟩, ?_⟩
  · ext x
    simp [together]
  · ext y
    simp [together]
  · rintro f ⟨rfl, rfl⟩
    ext z
    exact (out_of_pairs _ _).2 f.hom (fun _ => rfl) (fun _ => rfl) z.1 z.2

/-- Among all groups the free product is a sum. -/
theorem free_product (G H : GrpCat.{u}) :
    Coproduct (C := GrpCat.{u}) (P := GrpCat.of (Monoid.Coprod G H))
      (GrpCat.ofHom Monoid.Coprod.inl) (GrpCat.ofHom Monoid.Coprod.inr) := by
  intro S a b
  refine ⟨GrpCat.ofHom (Monoid.Coprod.lift a.hom b.hom), ⟨?_, ?_⟩, ?_⟩
  · ext x
    simp
  · ext y
    simp
  · rintro f ⟨rfl, rfl⟩
    exact GrpCat.hom_ext (Monoid.Coprod.hom_ext (by ext; simp) (by ext; simp))

/-- A sum of two groups with two elements each is infinite: send the two elements different from `1` to two
neighbouring reflections of a line with the integers on it. After each other they are a translation. -/
theorem infinite {G H P : GrpCat.{u}} {i : G ⟶ P} {j : H ⟶ P} (h : Coproduct i j) (hG : Nat.card G = 2)
    (hH : Nat.card H = 2) : Infinite P := by
  let up : DihedralGroup 0 →* ULift.{u} (DihedralGroup 0) := MulEquiv.ulift.symm.toMonoidHom
  obtain ⟨a, ha⟩ := flip hG (DihedralGroup.sr 0 : DihedralGroup 0) (by simp)
  obtain ⟨b, hb⟩ := flip hH (DihedralGroup.sr 1 : DihedralGroup 0) (by simp)
  obtain ⟨f, ⟨one, two⟩, _⟩ := h (GrpCat.of (ULift.{u} (DihedralGroup 0))) (GrpCat.ofHom (up.comp a))
    (GrpCat.ofHom (up.comp b))
  have : Finite G := Nat.finite_of_card_ne_zero (by omega)
  have : Finite H := Nat.finite_of_card_ne_zero (by omega)
  have : Nontrivial G := Finite.one_lt_card_iff_nontrivial.mp (by omega)
  have : Nontrivial H := Finite.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨x, hx⟩ := exists_ne (1 : G)
  obtain ⟨y, hy⟩ := exists_ne (1 : H)
  have fx : (f.hom (i.hom x)).down = DihedralGroup.sr 0 := by
    have := congrArg (fun k : G ⟶ GrpCat.of (ULift.{u} (DihedralGroup 0)) => (k.hom x).down) one
    exact this.trans (ha x hx)
  have fy : (f.hom (j.hom y)).down = DihedralGroup.sr 1 := by
    have := congrArg (fun k : H ⟶ GrpCat.of (ULift.{u} (DihedralGroup 0)) => (k.hom y).down) two
    exact this.trans (hb y hy)
  have value (n : ℕ) : (f.hom ((i.hom x * j.hom y) ^ n)).down = DihedralGroup.r (n : ZMod 0) := by
    rw [map_pow, map_mul, ULift.pow_down, ULift.mul_down, fx, fy, DihedralGroup.sr_mul_sr, sub_zero,
      DihedralGroup.r_one_pow]
  refine Infinite.of_injective (fun n : ℕ => (i.hom x * j.hom y) ^ n) fun m n e => ?_
  have e : (i.hom x * j.hom y) ^ m = (i.hom x * j.hom y) ^ n := e
  have := (value m).symm.trans ((congrArg (fun z => (f.hom z).down) e).trans (value n))
  exact Int.ofNat_injective (DihedralGroup.r.inj this)

/-- Claim `m5`. For homomorphisms `a : G → K` and `b : H → K` there is a homomorphism on `G × H` that agrees
with `a` on the `(g, 1)` and with `b` on the `(1, h)` exactly if all `a(g)` and `b(h)` can be exchanged. It
can only be `(g, h) ↦ a(g) b(h)`. For commutative groups `G × H` is a sum among the commutative groups.
Among all groups, any two groups have a sum, the free product, and every sum of two groups with two elements
each is infinite. -/
theorem certificate :
    (∀ {G : Type u} {H : Type v} {K : Type w} [Group G] [Group H] [Group K] (a : G →* K) (b : H →* K),
      ((∃ f : G × H →* K, (∀ x, f (x, 1) = a x) ∧ ∀ y, f (1, y) = b y) ↔
        ∀ x y, a x * b y = b y * a x) ∧
      ∀ f : G × H →* K, (∀ x, f (x, 1) = a x) → (∀ y, f (1, y) = b y) → ∀ x y, f (x, y) = a x * b y) ∧
    (∀ G H : CommGrpCat.{u}, Coproduct (C := CommGrpCat.{u}) (P := CommGrpCat.of (G × H))
      (CommGrpCat.ofHom (MonoidHom.inl G H)) (CommGrpCat.ofHom (MonoidHom.inr G H))) ∧
    (∀ G H : GrpCat.{u}, Coproduct (C := GrpCat.{u}) (P := GrpCat.of (Monoid.Coprod G H))
      (GrpCat.ofHom Monoid.Coprod.inl) (GrpCat.ofHom Monoid.Coprod.inr)) ∧
    ∀ {G H P : GrpCat.{u}} {i : G ⟶ P} {j : H ⟶ P}, Coproduct i j → Nat.card G = 2 → Nat.card H = 2 →
      Infinite P :=
  ⟨out_of_pairs, commutative, free_product, infinite⟩

end Arche.Developments.TwelvePlaces.Claim5
