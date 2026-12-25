import Mathlib.Logic.Equiv.Defs
import Mathlib.Basic.Finite.Defs
import Mathlib.Tactic
import Arche.Lessons.First.W1Maps.InheritedQuotients

/-!
Choice. Lean's type theory has a choice axiom, so the four formulations are stated here as
propositions about graphs, as in ZF, where a map is a total single-valued relation. The proofs
in this file do not use `Classical.choice`.
-/

set_option autoImplicit false

namespace Arche.Lessons.First.W1Maps.InheritedChoice

open Arche.Lessons.Order.Partitions InheritedQuotients

universe u v

/-! ### The four formulations -/

/-- (a) Every family of non-empty sets has a choice function. -/
def ChoiceFunctions : Prop :=
  ∀ (I A : Type u) (X : I → Set A), (∀ i, (X i).Nonempty) →
    ∃ x : I → A → Prop, IsMap x ∧ ∀ i a, x i a → a ∈ X i

/-- (b) Every set has a choice function on its non-empty subsets. -/
def SubsetChoice : Prop :=
  ∀ X : Type u, ∃ c : {A : Set X // A.Nonempty} → X → Prop, IsMap c ∧ ∀ A a, c A a → a ∈ A.val

/-- (c) Every surjective map `f : Y → X` has a right inverse `h`: the composite `f ∘ h` of the
graphs is the identity of `X`. -/
def RightInverses : Prop :=
  ∀ (Y X : Type u) (f : Y → X → Prop), IsMap f → (∀ x, ∃ y, f y x) →
    ∃ h : X → Y → Prop, IsMap h ∧ ∀ x x', (∃ y, h x y ∧ f y x') ↔ x = x'

/-- (d) Every equivalence relation has a transversal, a set that meets each class in exactly
one element. -/
def Transversals : Prop :=
  ∀ (X : Type u) (r : X → X → Prop), Equivalence r →
    ∃ T : Set X, ∀ C ∈ classes r, ∃! x, x ∈ T ∧ x ∈ C

/-- (a) gives (b): the family of all non-empty subsets, each its own index. -/
theorem subsets_of_families (a : ChoiceFunctions.{u}) : SubsetChoice.{u} := fun X =>
  a {A : Set X // A.Nonempty} X (fun A => A.val) fun A => A.2

/-- (b) gives (c): `h x` is the chosen point of the fibre over `x`. -/
theorem inverses_of_subsets (b : SubsetChoice.{u}) : RightInverses.{u} := by
  intro Y X f hf onto
  obtain ⟨c, hc, mem⟩ := b Y
  let fibre : X → {A : Set Y // A.Nonempty} := fun x => ⟨{y | f y x}, onto x⟩
  refine ⟨fun x y => c (fibre x) y, fun x => hc (fibre x), fun x x' => ⟨?_, ?_⟩⟩
  · rintro ⟨y, hy, fy⟩
    exact (hf y).unique (mem (fibre x) y hy) fy
  · rintro rfl
    obtain ⟨y, hy, _⟩ := hc (fibre x)
    exact ⟨y, hy, mem (fibre x) y hy⟩

/-- (c) gives (d): the image of a right inverse of the projection. -/
theorem transversals_of_inverses (c : RightInverses.{u}) : Transversals.{u} := by
  intro X r hr
  -- the graph of the projection is a surjective map
  obtain ⟨s, hs, inv⟩ := c X (Classes r) (fun x C => proj r x = C)
    (fun x => ⟨proj r x, rfl, fun _ e => e.symm⟩)
    (fun C => (proj_onto r C).elim fun x hx => ⟨x, hx.symm⟩)
  have back : ∀ C x, s C x → proj r x = C := fun C x h => by
    obtain ⟨y, hy, e⟩ := (inv C C).mpr rfl
    exact (hs C).unique hy h ▸ e
  refine ⟨{x | ∃ C, s C x}, fun C hC => ?_⟩
  obtain ⟨x, hx, only⟩ := hs ⟨C, hC⟩
  have xC : cls r x = C := congrArg Subtype.val (back _ x hx)
  refine ⟨x, ⟨⟨_, hx⟩, xC ▸ hr.refl x⟩, ?_⟩
  rintro y ⟨⟨D, hy⟩, yC⟩
  have xy : r x y := by
    rw [← xC] at yC
    exact yC
  have e : D = ⟨C, hC⟩ := by
    rw [← back D y hy]
    exact Subtype.ext (((class_test hr).mpr xy).symm.trans xC)
  exact only y (e ▸ hy)

/-- (d) gives (a): a transversal of "same first entry" on the set of pairs `(i, x)`, `x ∈ X i`. -/
theorem families_of_transversals (d : Transversals.{u}) : ChoiceFunctions.{u} := by
  intro I A X ne
  let r : {p : I × A // p.2 ∈ X p.1} → {p : I × A // p.2 ∈ X p.1} → Prop :=
    fun p q => p.val.1 = q.val.1
  have hr : Equivalence r := ⟨fun _ => rfl, fun h => Eq.symm h, fun h k => Eq.trans h k⟩
  -- the class of `(i, x)` is `{i} × X i`
  have cl : ∀ p q, q ∈ cls r p ↔ q.val.1 = p.val.1 := fun p q => ⟨Eq.symm, Eq.symm⟩
  obtain ⟨T, hT⟩ := d _ r hr
  refine ⟨fun i a => ∃ h : a ∈ X i, ⟨(i, a), h⟩ ∈ T, fun i => ?_, fun _ _ h => h.1⟩
  obtain ⟨b, hb⟩ := ne i
  obtain ⟨⟨⟨j, a⟩, ha⟩, ⟨inT, inC⟩, only⟩ := hT _ ⟨⟨(i, b), hb⟩, rfl⟩
  obtain rfl : j = i := (cl _ _).mp inC
  refine ⟨a, ⟨ha, inT⟩, ?_⟩
  rintro a' ⟨ha', inT'⟩
  have e := only ⟨(j, a'), ha'⟩ ⟨inT', (cl _ _).mpr rfl⟩
  exact congrArg (fun p => p.val.2) e

/-- grp.order.choice-formulations.proof-choose-from-the-fibres. The round of four implications,
without Lean's choice axiom. -/
theorem choice_formulations :
    (ChoiceFunctions.{u} ↔ SubsetChoice.{u}) ∧ (SubsetChoice.{u} ↔ RightInverses.{u}) ∧
      (RightInverses.{u} ↔ Transversals.{u}) ∧ (Transversals.{u} ↔ ChoiceFunctions.{u}) :=
  have ab := subsets_of_families.{u}
  have bc := inverses_of_subsets.{u}
  have cd := transversals_of_inverses.{u}
  have da := families_of_transversals.{u}
  ⟨⟨ab, fun h => da (cd (bc h))⟩, ⟨bc, fun h => ab (da (cd h))⟩,
    ⟨cd, fun h => bc (ab (da h))⟩, ⟨da, fun h => cd (bc (ab h))⟩⟩

/-! ### Finitely many choices -/

/-- Taking the point numbered `n` out of a set with `n + 1` elements leaves `n` elements. -/
def removeLast {I : Type u} {n : ℕ} (e : I ≃ Fin (n + 1)) :
    {i // i ≠ e.symm (Fin.last n)} ≃ Fin n where
  toFun j := ⟨(e j.val).val, by
    have h : (e j.val).val ≠ n := fun h =>
      j.2 ((e.symm_apply_apply j.val).symm.trans (congrArg e.symm (Fin.ext h)))
    exact Nat.lt_of_le_of_ne (Nat.le_of_lt_succ (e j.val).isLt) h⟩
  invFun m := ⟨e.symm m.castSucc, fun h =>
    Nat.ne_of_lt m.isLt (congrArg Fin.val (e.symm.injective h))⟩
  left_inv j := Subtype.ext (e.symm_apply_apply j.val)
  right_inv m := Fin.ext (show (e (e.symm m.castSucc)).val = m.castSucc.val from
    congrArg Fin.val (e.apply_symm_apply m.castSucc))

/-- The induction on the number `n` of indices. -/
theorem choice_by_number (n : ℕ) : ∀ (I : Type u) (_ : I ≃ Fin n) (X : I → Type v),
    (∀ i, Nonempty (X i)) → Nonempty (∀ i, X i) := by
  induction n with
  | zero => exact fun I e X _ => ⟨fun i => (e i).elim0⟩
  | succ n ih =>
    intro I e X ne
    let k : I := e.symm (Fin.last n)
    obtain ⟨x⟩ := ih {i // i ≠ k} (removeLast e) (fun j => X j.val) fun j => ne j.val
    obtain ⟨y⟩ := ne k
    have : DecidableEq I := e.injective.decidableEq
    exact ⟨fun i => if h : i = k then h ▸ y else x ⟨i, h⟩⟩

/-- grp.order.finite-choice.proof-induct-on-the-index-set. No use of Lean's choice axiom. -/
theorem finite_choice {I : Type u} [h : Finite I] {A : Type v} (X : I → Set A)
    (ne : ∀ i, (X i).Nonempty) : ∃ x : I → A, ∀ i, x i ∈ X i := by
  obtain ⟨e⟩ := h
  obtain ⟨x⟩ := choice_by_number _ I e (fun i => {a // a ∈ X i})
    fun i => (ne i).elim fun a ha => ⟨⟨a, ha⟩⟩
  exact ⟨fun i => (x i).val, fun i => (x i).2⟩

end Arche.Lessons.First.W1Maps.InheritedChoice
