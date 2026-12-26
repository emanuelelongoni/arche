import Mathlib.Algebra.Exact.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic

/-! The subgroups of all doubles (`mod.lost.false-ends-enough`). -/

set_option autoImplicit false

namespace Arche.Lessons.Next.N9Lost.Doubles

open Function

/-- An additive construction: it assigns abelian groups to abelian groups and homomorphisms to
homomorphisms, and respects identities, compositions and sums. -/
structure Construction where
  obj : (A : Type) → [AddCommGroup A] → Type
  [group : ∀ (A : Type) [AddCommGroup A], AddCommGroup (obj A)]
  map : {A B : Type} → [AddCommGroup A] → [AddCommGroup B] → (A →+ B) → (obj A →+ obj B)
  map_id : ∀ (A : Type) [AddCommGroup A], map (AddMonoidHom.id A) = AddMonoidHom.id (obj A)
  map_comp : ∀ {A B C : Type} [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]
    (f : A →+ B) (g : B →+ C), map (g.comp f) = (map g).comp (map f)
  map_add : ∀ {A B : Type} [AddCommGroup A] [AddCommGroup B] (f f' : A →+ B),
    map (f + f') = map f + map f'

attribute [instance] Construction.group

/-- `0 → A → B → C → 0` is exact. -/
def Short {A B C : Type*} [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]
    (f : A →+ B) (g : B →+ C) : Prop := Injective f ∧ Exact f g ∧ Surjective g

namespace Construction

/-- `T` keeps injective maps injective. -/
def KeepsInjective (T : Construction) : Prop :=
  ∀ {A B : Type} [AddCommGroup A] [AddCommGroup B] (f : A →+ B), Injective f → Injective (T.map f)

/-- `T` keeps surjective maps surjective. -/
def KeepsSurjective (T : Construction) : Prop :=
  ∀ {A B : Type} [AddCommGroup A] [AddCommGroup B] (f : A →+ B), Surjective f → Surjective (T.map f)

/-- `T` carries short exact sequences to short exact sequences. -/
def KeepsShort (T : Construction) : Prop :=
  ∀ {A B C : Type} [AddCommGroup A] [AddCommGroup B] [AddCommGroup C] (f : A →+ B) (g : B →+ C),
    Short f g → Short (T.map f) (T.map g)

end Construction

/-- The claim of `mod.lost.false-ends-enough`. -/
def Claim : Prop := ∀ T : Construction, T.KeepsInjective → T.KeepsSurjective → T.KeepsShort

/-- `2A`, the subgroup of all doubles. -/
def twice (A : Type*) [AddCommGroup A] : AddSubgroup A := (nsmulAddMonoidHom (α := A) 2).range

/-- Step 1: a homomorphism carries `2a` to `2f(a)`; so it restricts to the doubles. -/
def restricted {A B : Type*} [AddCommGroup A] [AddCommGroup B] (f : A →+ B) :
    twice A →+ twice B :=
  (f.comp (twice A).subtype).codRestrict (twice B) (by
    rintro ⟨_, a, rfl⟩
    exact ⟨f a, (map_nsmul f 2 a).symm⟩)

/-- Step 1: the construction `T(A) = 2A`, with the restrictions. -/
abbrev T : Construction where
  obj A _ := twice A
  map f := restricted f
  map_id _ _ := rfl
  map_comp _ _ := rfl
  map_add _ _ := rfl

theorem T_injective : T.KeepsInjective := fun _ hf _ _ h =>
  Subtype.ext (hf (congrArg Subtype.val h))

theorem T_surjective : T.KeepsSurjective := fun f hf => by
  rintro ⟨_, b, rfl⟩
  obtain ⟨a, rfl⟩ := hf b
  exact ⟨⟨_, a, rfl⟩, Subtype.ext (map_nsmul f 2 a)⟩

/-- Multiplication by `2` on `ℤ`. -/
def double : ℤ →+ ℤ := AddMonoidHom.mulLeft 2

/-- The residue map `ℤ → ℤ/2`. -/
def residue : ℤ →+ ZMod 2 := Int.castAddHom (ZMod 2)

theorem input_short : Short double residue := by
  refine ⟨fun a b h => ?_, fun y => ?_, ZMod.intCast_surjective⟩
  · have : 2 * a = 2 * b := h
    omega
  · change (y : ZMod 2) = 0 ↔ _
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd]
    exact ⟨fun ⟨k, hk⟩ => ⟨k, hk.symm⟩, fun ⟨k, hk⟩ => ⟨k, hk.symm⟩⟩

/-- Step 2: `2(ℤ/2) = 0`. -/
theorem end_zero (z : twice (ZMod 2)) : z = 0 := by
  obtain ⟨_, a, rfl⟩ := z
  apply Subtype.ext
  change 2 • a = 0
  revert a
  decide

/-- Step 2: the kernel of the map to `0` is `2ℤ`. -/
theorem kernel_all : (T.map residue).ker = ⊤ :=
  (AddSubgroup.eq_top_iff' _).mpr fun _ => end_zero _

/-- Step 2: the image of the map before it is `4ℤ`. -/
theorem image_four (y : twice ℤ) : y ∈ (T.map double).range ↔ (4 : ℤ) ∣ y := by
  constructor
  · rintro ⟨⟨_, a, rfl⟩, rfl⟩
    refine ⟨a, ?_⟩
    change 2 * (2 • a) = 4 * a
    rw [nsmul_eq_mul]
    push_cast
    ring
  · rintro ⟨k, hk⟩
    refine ⟨⟨2 • k, k, rfl⟩, Subtype.ext ?_⟩
    rw [hk]
    change 2 * (2 • k) = 4 * k
    rw [nsmul_eq_mul]
    push_cast
    ring

/-- Step 2: the sequence is not exact in the middle. -/
theorem not_exact : ¬ Exact (T.map double) (T.map residue) := fun h => by
  have two : (2 : ℤ) ∈ twice ℤ := ⟨1, rfl⟩
  obtain ⟨x, hx⟩ := (h ⟨2, two⟩).mp (end_zero _)
  have : (4 : ℤ) ∣ 2 := (image_four ⟨2, two⟩).mp ⟨x, hx⟩
  omega

/-- What is true: cut `A → B → C` into `0 → ker f → A → im f → 0`, `0 → im f → B → im g → 0` and
`0 → im g → C → C/im g → 0`, and join the images of the short sequences. -/
theorem longer (T : Construction) (hT : T.KeepsShort) {A B C : Type} [AddCommGroup A]
    [AddCommGroup B] [AddCommGroup C] (f : A →+ B) (g : B →+ C) (h : Exact f g) :
    Exact (T.map f) (T.map g) := by
  have s1 : Short f.ker.subtype f.rangeRestrict :=
    ⟨Subtype.val_injective, fun a => ⟨fun ha => ⟨⟨a, congrArg Subtype.val ha⟩, rfl⟩,
      by rintro ⟨⟨a, ha⟩, rfl⟩; exact Subtype.ext ha⟩, f.rangeRestrict_surjective⟩
  have s2 : Short f.range.subtype g.rangeRestrict :=
    ⟨Subtype.val_injective, fun b => ⟨fun hb => ⟨⟨b, (h b).mp (congrArg Subtype.val hb)⟩, rfl⟩,
      by rintro ⟨⟨_, a, rfl⟩, rfl⟩; exact Subtype.ext ((h _).mpr ⟨a, rfl⟩)⟩,
      g.rangeRestrict_surjective⟩
  have s3 : Short g.range.subtype (QuotientAddGroup.mk' g.range) :=
    ⟨Subtype.val_injective, fun c => ⟨fun hc =>
      ⟨⟨c, (QuotientAddGroup.eq_zero_iff c).mp hc⟩, rfl⟩,
      by rintro ⟨c, rfl⟩; exact (QuotientAddGroup.eq_zero_iff c.1).mpr c.2⟩,
      QuotientAddGroup.mk'_surjective _⟩
  have hf : T.map f = (T.map f.range.subtype).comp (T.map f.rangeRestrict) := by
    rw [← T.map_comp]; rfl
  have hg : T.map g = (T.map g.range.subtype).comp (T.map g.rangeRestrict) := by
    rw [← T.map_comp]; rfl
  intro y
  rw [hf, hg, AddMonoidHom.comp_apply, map_eq_zero_iff _ (hT _ _ s3).1, (hT _ _ s2).2.1 y]
  constructor
  · rintro ⟨x, rfl⟩
    obtain ⟨a, rfl⟩ := (hT _ _ s1).2.2 x
    exact ⟨a, rfl⟩
  · rintro ⟨a, rfl⟩
    exact ⟨_, rfl⟩

/-- Certifies `mod.lost.false-ends-enough.witness`: the claim is false, by the doubles; and what is
true instead. -/
theorem false_ends_enough :
    -- the construction and the two hypotheses
    (∀ (A : Type) [AddCommGroup A] (x : A), x ∈ twice A ↔ ∃ a, x = 2 • a) ∧
    (∀ {A B : Type} [AddCommGroup A] [AddCommGroup B] (f : A →+ B) (x : twice A),
      ((T.map f x : twice B) : B) = f (x : A)) ∧
    T.KeepsInjective ∧ T.KeepsSurjective ∧
    -- the sequence, and what becomes of it
    Short double residue ∧ (∀ z : twice (ZMod 2), z = 0) ∧ (T.map residue).ker = ⊤ ∧
    (∀ y : twice ℤ, y ∈ (T.map double).range ↔ (4 : ℤ) ∣ y) ∧
    ¬ Exact (T.map double) (T.map residue) ∧ ¬ Claim ∧
    -- what is true
    (∀ T : Construction, T.KeepsShort → ∀ {A B C : Type} [AddCommGroup A] [AddCommGroup B]
      [AddCommGroup C] (f : A →+ B) (g : B →+ C), Exact f g → Exact (T.map f) (T.map g)) :=
  ⟨fun _ _ _ => ⟨fun ⟨a, h⟩ => ⟨a, h.symm⟩, fun ⟨a, h⟩ => ⟨a, h.symm⟩⟩, fun _ _ => rfl,
    T_injective, T_surjective, input_short, end_zero, kernel_all, image_four, not_exact,
    fun h => not_exact (h T T_injective T_surjective double residue input_short).2.1,
    fun T hT _ _ _ _ _ _ f g h => longer T hT f g h⟩

end Arche.Lessons.Next.N9Lost.Doubles
