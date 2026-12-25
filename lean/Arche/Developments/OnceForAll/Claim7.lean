import Arche.Lessons.First.W2Structures.Signatures
import Mathlib.Order.Setoid.Basic
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases

set_option autoImplicit false

namespace Arche.Developments.OnceForAll.Claim7
open Arche.Lessons.UniversalAlgebra.Free Arche.Lessons.First.W2Structures.Signatures
universe u v

/-!
Certificate for the claim `m7` of `dev.alg.structures.first.once-for-all`, the problem "No keys at
all". Mathlib calls an equivalence relation on `X` a `Setoid X`, and `Setoid.ker f` is the relation
`f x = f x'`. `α ≤ β` says that `β` contains `α`. `setAlg X` is the set `X` as an algebra without keys.
-/

/-- Five ways to put names on the elements 0, 1, 2: all alike, three ways in which exactly two are
alike, and all different. -/
def names : Fin 5 → Fin 3 → Fin 3 := ![![0, 0, 0], ![0, 0, 1], ![0, 1, 0], ![1, 0, 0], ![0, 1, 2]]

/-- Two different ways glue different pairs. -/
theorem names_differ : ∀ i j, (∀ a b, names i a = names i b ↔ names j a = names j b) → i = j := by
  unfold names; decide

/-- Every equivalence relation on 0, 1, 2 is one of the five. -/
theorem names_all (r : Setoid (Fin 3)) : ∃ i, Setoid.ker (names i) = r := by
  -- it is known from the pairs 0, 1 and 0, 2 and 1, 2
  have ext (i : Fin 5) (h1 : names i 0 = names i 1 ↔ r 0 1) (h2 : names i 0 = names i 2 ↔ r 0 2)
      (h3 : names i 1 = names i 2 ↔ r 1 2) : Setoid.ker (names i) = r := by
    refine Setoid.ext fun a b => ?_
    change names i a = names i b ↔ r a b
    fin_cases a <;> fin_cases b
    · exact iff_of_true rfl (r.refl _)
    · exact h1
    · exact h2
    · exact eq_comm.trans (h1.trans ⟨r.symm, r.symm⟩)
    · exact iff_of_true rfl (r.refl _)
    · exact h3
    · exact eq_comm.trans (h2.trans ⟨r.symm, r.symm⟩)
    · exact eq_comm.trans (h3.trans ⟨r.symm, r.symm⟩)
    · exact iff_of_true rfl (r.refl _)
  by_cases h1 : r 0 1 <;> by_cases h2 : r 0 2 <;> by_cases h3 : r 1 2
  · exact ⟨0, ext 0 (iff_of_true (by decide) h1) (iff_of_true (by decide) h2)
      (iff_of_true (by decide) h3)⟩
  · exact absurd (r.trans (r.symm h1) h2) h3
  · exact absurd (r.trans h1 h3) h2
  · exact ⟨1, ext 1 (iff_of_true (by decide) h1) (iff_of_false (by decide) h2)
      (iff_of_false (by decide) h3)⟩
  · exact absurd (r.trans h2 (r.symm h3)) h1
  · exact ⟨2, ext 2 (iff_of_false (by decide) h1) (iff_of_true (by decide) h2)
      (iff_of_false (by decide) h3)⟩
  · exact ⟨3, ext 3 (iff_of_false (by decide) h1) (iff_of_false (by decide) h2)
      (iff_of_true (by decide) h3)⟩
  · exact ⟨4, ext 4 (iff_of_false (by decide) h1) (iff_of_false (by decide) h2)
      (iff_of_false (by decide) h3)⟩

theorem names_bijective : Function.Bijective fun i => Setoid.ker (names i) :=
  ⟨fun i j h => names_differ i j fun a b =>
    Setoid.ext_iff.1 (show Setoid.ker (names i) = Setoid.ker (names j) from h) a b, names_all⟩

/-- A set with three elements has five equivalence relations. -/
theorem five {Q : Type u} (h : Nat.card Q = 3) : Nat.card (Setoid Q) = 5 := by
  have : Finite Q := Nat.finite_of_card_ne_zero (by omega)
  let e : Q ≃ Fin 3 := Finite.equivFinOfCardEq h
  let c : Setoid (Fin 3) ≃ Setoid Q :=
    { toFun := fun r => r.comap e
      invFun := fun r => r.comap e.symm
      left_inv := fun r => Setoid.ext fun a b => by simp [Setoid.comap_rel]
      right_inv := fun r => Setoid.ext fun a b => by simp [Setoid.comap_rel] }
  rw [← Nat.card_congr c, ← Nat.card_congr (Equiv.ofBijective _ names_bijective), Nat.card_fin]

/-- The claim `m7`. -/
theorem certificate :
    -- without keys every subset is a subalgebra, every map a homomorphism, and every equivalence
    -- relation a congruence
    (∀ (X : Type u) (Y : Type v),
      (∀ S : Set X, IsSub (setAlg X) S) ∧
      (∀ f : X → Y, ∃ g : Hom (setAlg X) (setAlg Y), g.toFun = f) ∧
      ∀ r : Setoid X, ∃ α : Cong (setAlg X), ∀ a b : X, α.rel a b ↔ r a b) ∧
    -- for a map `f` the class of `x` goes to `f x`: this matches the classes with the values, one to
    -- one, and `f` is the gathering into classes, then this bijection, then the inclusion
    (∀ (X : Type u) (Y : Type v) (f : X → Y),
      ∃ F : Quotient (Setoid.ker f) → Set.range f, Function.Bijective F ∧
        f = Subtype.val ∘ F ∘ Quotient.mk (Setoid.ker f)) ∧
    -- if `α` has exactly three classes, then exactly five equivalence relations contain `α`
    (∀ (X : Type u) (α : Setoid X), Nat.card (Quotient α) = 3 →
      Nat.card {β : Setoid X // α ≤ β} = 5) ∧
    -- they correspond to the equivalence relations on the set of classes, and on three elements these
    -- are, each once: all together, three ways to glue exactly two, and all apart
    (∀ (X : Type u) (α : Setoid X), ∃ F : {β : Setoid X // α ≤ β} → Setoid (Quotient α),
      Function.Bijective F ∧
        ∀ β a b, F β (Quotient.mk α a) (Quotient.mk α b) ↔ β.1 a b) ∧
    Function.Bijective (fun i => Setoid.ker (names i)) := by
  refine ⟨fun X Y => ⟨sub_set X, fun f => ⟨⟨f, fun c => c.elim⟩, rfl⟩,
    fun r => ⟨⟨r, r.iseqv, fun c => c.elim⟩, fun _ _ => Iff.rfl⟩⟩, fun X Y f => ?_,
    fun X α h => ?_, fun X α => ⟨Setoid.correspondence α, (Setoid.correspondence α).bijective,
      fun _ _ _ => Iff.rfl⟩, names_bijective⟩
  · refine ⟨Quotient.lift (fun x => ⟨f x, x, rfl⟩) fun a b h => Subtype.ext h, ⟨?_, ?_⟩, rfl⟩
    · rintro ⟨a⟩ ⟨b⟩ h
      exact Quotient.sound (congrArg Subtype.val h : f a = f b)
    · rintro ⟨_, x, rfl⟩
      exact ⟨Quotient.mk _ x, rfl⟩
  · rw [Nat.card_congr (Setoid.correspondence α).toEquiv]
    exact five h

end Arche.Developments.OnceForAll.Claim7
