import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.Algebra.Group.MinimalAxioms
import Mathlib.Algebra.Group.Subgroup.Ker
import Mathlib.Algebra.Group.TypeTags.Basic
import Mathlib.Algebra.Group.Int.Defs

/-! Words modulo free equivalence form a group that is free on the symbols. Nothing about reduced
words is used. From Mathlib's file on free groups only the removal step `FreeGroup.Red.Step` and
the formal inverse `FreeGroup.invRev` of a word are taken, not the group `FreeGroup`. -/

set_option autoImplicit false

namespace Arche.Lessons.GroupProofs.FreeWords1.ClassesOfWords

open Relation

universe u v

variable {X : Type u}

/-- Words: lists of letters; `(x, true)` is `x` and `(x, false)` its formal inverse. -/
abbrev Word (X : Type u) := List (X × Bool)

/-- `v` comes from `u` by deleting or by inserting one inverse pair. -/
def Move (u v : Word X) : Prop := FreeGroup.Red.Step u v ∨ FreeGroup.Red.Step v u

instance : Std.Symm (Move (X := X)) := ⟨fun _ _ h => Or.symm h⟩

/-- Free equivalence. -/
def freeSetoid (X : Type u) : Setoid (Word X) where
  r := ReflTransGen Move
  iseqv := ⟨fun _ => .refl, fun h => (ReflTransGen.stdSymm (r := Move)).symm _ _ h,
    fun h k => ReflTransGen.trans h k⟩

/-- The set `F'` of the classes. -/
def Classes (X : Type u) : Type u := Quotient (freeSetoid X)

/-- The class of a word. -/
def cls (w : Word X) : Classes X := Quotient.mk (freeSetoid X) w

theorem cls_eq {u v : Word X} (h : ReflTransGen Move u v) : cls u = cls v :=
  Quotient.sound (s := freeSetoid X) h

theorem cls_step {u v : Word X} (h : FreeGroup.Red.Step u v) : cls u = cls v :=
  cls_eq (.single (.inl h))

/-- The product does not depend on the representatives. -/
theorem append_congr {u u' v v' : Word X} (hu : ReflTransGen Move u u')
    (hv : ReflTransGen Move v v') : ReflTransGen Move (u ++ v) (u' ++ v') :=
  (ReflTransGen.lift (· ++ v) (fun _ _ s => s.imp (·.append_right) (·.append_right)) _ _ hu).trans
    (ReflTransGen.lift (u' ++ ·) (fun _ _ s => s.imp (·.append_left) (·.append_left)) _ _ hv)

instance : Mul (Classes X) :=
  ⟨Quotient.map₂ (· ++ ·) fun _ _ hu _ _ hv => append_congr hu hv⟩

instance : One (Classes X) := ⟨cls []⟩

theorem mul_cls (u v : Word X) : cls u * cls v = cls (u ++ v) := rfl

theorem one_cls : (1 : Classes X) = cls [] := rfl

/-- Deleting the middle pair again and again carries `u u⁻¹` to the empty word. -/
theorem cls_append_inv (u : Word X) : cls (u ++ FreeGroup.invRev u) = cls [] := by
  induction u using List.reverseRecOn with
  | nil => rfl
  | append_singleton u y ih =>
    obtain ⟨x, b⟩ := y
    rw [← ih]
    apply cls_step
    have e : u ++ [(x, b)] ++ FreeGroup.invRev (u ++ [(x, b)]) =
        u ++ (x, b) :: (x, !b) :: FreeGroup.invRev u := by simp [FreeGroup.invRev]
    rw [e]
    exact .not

theorem cls_inv_append (u : Word X) : cls (FreeGroup.invRev u ++ u) = cls [] := by
  have := cls_append_inv (FreeGroup.invRev u)
  rwa [FreeGroup.invRev_invRev] at this

/-- The inverse of the class of `u` is the class of `u⁻¹`; it does not depend on `u`. -/
instance : Inv (Classes X) := ⟨Quotient.map FreeGroup.invRev fun u v h => by
  refine ReflTransGen.lift FreeGroup.invRev (fun _ _ s => ?_) _ _ h
  exact s.imp (·.invRev) (·.invRev)⟩

theorem inv_cls (u : Word X) : (cls u)⁻¹ = cls (FreeGroup.invRev u) := rfl

instance : Group (Classes X) := Group.ofLeftAxioms
  (by
    rintro ⟨u⟩ ⟨v⟩ ⟨w⟩
    exact congrArg cls (List.append_assoc u v w))
  (by rintro ⟨u⟩; rfl)
  (by rintro ⟨u⟩; exact cls_inv_append u)

/-- The map from the symbols to the classes. -/
def incl (x : X) : Classes X := cls [(x, true)]

theorem incl_inv (x : X) : (incl x)⁻¹ = cls [(x, false)] := rfl

section Universal

variable {G : Type v} [Group G] (φ : X → G)

/-- The value of a letter and of a word under an assignment. -/
def letter (y : X × Bool) : G := if y.2 then φ y.1 else (φ y.1)⁻¹

@[inherit_doc letter]
def val (w : Word X) : G := (w.map (letter φ)).prod

theorem val_append (u v : Word X) : val φ (u ++ v) = val φ u * val φ v := by
  simp [val]

theorem val_step {u v : Word X} (h : FreeGroup.Red.Step u v) : val φ u = val φ v := by
  cases h with
  | @not p q x b => cases b <;> simp [val, letter]

theorem val_congr {u v : Word X} (h : ReflTransGen Move u v) : val φ u = val φ v := by
  induction h with
  | refl => rfl
  | tail _ s ih =>
    rcases s with s | s
    · rw [ih, val_step φ s]
    · rw [ih, val_step φ s]

/-- The homomorphism `[w] ↦ val w`. -/
def extend : Classes X →* G where
  toFun := Quotient.lift (val φ) fun _ _ h => val_congr φ h
  map_one' := rfl
  map_mul' := by rintro ⟨u⟩ ⟨v⟩; exact val_append φ u v

theorem extend_incl (x : X) : extend φ (incl x) = φ x := by
  change val φ [(x, true)] = φ x
  simp [val, letter]

end Universal

/-- The classes of the symbols generate. -/
theorem closure_incl : Subgroup.closure (Set.range (incl : X → Classes X)) = ⊤ := by
  rw [eq_top_iff]
  rintro ⟨w⟩ -
  change cls w ∈ _
  induction w with
  | nil => exact Subgroup.one_mem _
  | cons y w ih =>
    have e : cls (y :: w) = cls [y] * cls w := rfl
    rw [e]
    refine Subgroup.mul_mem _ ?_ ih
    obtain ⟨x, _ | _⟩ := y
    · rw [← incl_inv]
      exact Subgroup.inv_mem _ (Subgroup.subset_closure ⟨x, rfl⟩)
    · exact Subgroup.subset_closure ⟨x, rfl⟩

/-- Different symbols have different classes: an assignment in the integers tells them apart. -/
theorem incl_injective : Function.Injective (incl : X → Classes X) := by
  classical
  intro x x' h
  by_contra ne
  let φ : X → Multiplicative ℤ := fun z => if z = x then Multiplicative.ofAdd 1 else 1
  have := congrArg (extend φ) h
  rw [extend_incl, extend_incl] at this
  simp only [φ, ite_true, ite_eq_right (Ne.symm ne)] at this
  exact absurd (congrArg Multiplicative.toAdd this) (by decide)

/-- `grp.free.free-group-exists-without-normal-forms.proof-words-modulo-free-equivalence`: the
classes of words under free equivalence form a group (the instance above) with `[u][v] = [uv]`,
`1 = [ε]` and `[u]⁻¹ = [u⁻¹]`, and with `x ↦ [x]` this group is free on `X`: every map from `X` to a
group `G` extends to exactly one homomorphism. Different symbols have different classes. -/
theorem classes_free :
    (∀ u v : Word X, cls u * cls v = cls (u ++ v)) ∧ (1 : Classes X) = cls [] ∧
    (∀ u : Word X, (cls u)⁻¹ = cls (FreeGroup.invRev u)) ∧
    (∀ (G : Type v) [Group G] (φ : X → G), ∃! f : Classes X →* G, ∀ x, f (incl x) = φ x) ∧
    Function.Injective (incl : X → Classes X) := by
  refine ⟨mul_cls, rfl, inv_cls, fun G _ φ => ⟨extend φ, extend_incl φ, fun f hf => ?_⟩,
    incl_injective⟩
  refine MonoidHom.eq_of_eqOn_dense closure_incl ?_
  rintro _ ⟨x, rfl⟩
  exact (hf x).trans (extend_incl φ x).symm

end Arche.Lessons.GroupProofs.FreeWords1.ClassesOfWords
