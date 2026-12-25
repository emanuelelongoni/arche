import Arche.Developments.CountingThrough.Claim1

set_option autoImplicit false

namespace Arche.Developments.CountingThrough.Claim5

/-!
Certificate for the claim `m5` of `dev.cat.quotients.initial-iso.counting-through-everything`, stated in
the answer to "What a beginning of counting must look like". Systems and their arrows are those of
`Claim1`.
-/

open CategoryTheory
open Arche.Lessons.Category.Universal (Initial)
open Arche.Developments.CountingThrough.Claim1

universe u

/-- The three conditions: `s` is one-to-one, `x` is not a value of `s`, and every part of `X` that contains
`x` and with each `z` also `s z` is all of `X`. -/
def Peano {X : Type u} (x : X) (s : X → X) : Prop :=
  Function.Injective s ∧ (∀ z, s z ≠ x) ∧
    ∀ T : Set X, x ∈ T → (∀ z ∈ T, s z ∈ T) → T = Set.univ

/-- The argument of the text: under the three conditions `n ↦ s^n(x)` is a bijection. -/
theorem bijection {X : Type u} {x : X} {s : X → X} (h : Peano x s) :
    Function.Bijective fun n : ℕ => s^[n] x := by
  obtain ⟨inj, avoid, all⟩ := h
  have apart : ∀ m n : ℕ, m < n → s^[m] x ≠ s^[n] x := fun m n hmn e => by
    -- Take away `m` steps on both sides.
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_lt hmn
    rw [Nat.add_assoc, Function.iterate_add_apply] at e
    have := inj.iterate m e
    rw [Function.iterate_succ_apply'] at this
    exact avoid _ this.symm
  constructor
  · intro m n e
    rcases lt_trichotomy m n with h | h | h
    · exact (apart m n h e).elim
    · exact h
    · exact (apart n m h e.symm).elim
  · -- What is reached contains `x`, and with `z` also `s z`.
    have reached := all (Set.range fun n : ℕ => s^[n] x) ⟨0, rfl⟩ (by
      rintro _ ⟨n, rfl⟩
      exact ⟨n + 1, Function.iterate_succ_apply' s n x⟩)
    exact Set.range_eq_univ.mp reached

/-- If `n ↦ s^n(x)` is a bijection, the three conditions hold: they are carried over from the numbers. -/
theorem carried {X : Type u} {x : X} {s : X → X} (h : Function.Bijective fun n : ℕ => s^[n] x) :
    Peano x s := by
  have step (n : ℕ) : s (s^[n] x) = s^[n + 1] x := (Function.iterate_succ_apply' s n x).symm
  refine ⟨fun a b e => ?_, fun z e => ?_, fun T hx hs => Set.eq_univ_of_forall fun z => ?_⟩
  · obtain ⟨m, rfl⟩ := h.2 a
    obtain ⟨n, rfl⟩ := h.2 b
    have e : s (s^[m] x) = s (s^[n] x) := e
    rw [step, step] at e
    have : m + 1 = n + 1 := h.1 e
    rw [Nat.succ_injective this]
  · obtain ⟨m, rfl⟩ := h.2 z
    have e : s (s^[m] x) = x := e
    rw [step] at e
    have : m + 1 = 0 := h.1 e
    omega
  · obtain ⟨n, rfl⟩ := h.2 z
    induction n with
    | zero => exact hx
    | succ n ih =>
      have next : s (s^[n] x) ∈ T := hs _ ih
      rw [step] at next
      exact next

/-- A system is initial exactly if `n ↦ s^n(x)` is a bijection. -/
theorem initial_iff (A : System.{u}) :
    Initial A ↔ Function.Bijective fun n : ℕ => A.step^[n] A.start := by
  constructor
  · intro h
    obtain ⟨g, -⟩ := h numbersUp
    obtain ⟨f, onlyF⟩ := numbersUp_initial A
    obtain ⟨i, onlyI⟩ := h A
    obtain ⟨j, onlyJ⟩ := numbersUp_initial.{u} numbersUp
    -- There and back is the identity, on both sides.
    have one : g ≫ f = 𝟙 A := (onlyI _).trans (onlyI _).symm
    have two : f ≫ g = 𝟙 numbersUp := (onlyJ _).trans (onlyJ _).symm
    have value (n : ℕ) : f.1 ⟨n⟩ = A.step^[n] A.start := congrFun
      ((from_numbers A.start A.step fun k => f.1 ⟨k⟩).mp ⟨f.2.1, fun k => f.2.2 ⟨k⟩⟩) n
    constructor
    · intro m n e
      have e : f.1 ⟨m⟩ = f.1 ⟨n⟩ := (value m).trans (Eq.trans e (value n).symm)
      have back (k : ULift.{u} ℕ) : g.1 (f.1 k) = k := congrFun (congrArg Subtype.val two) k
      exact congrArg ULift.down ((back ⟨m⟩).symm.trans ((congrArg g.1 e).trans (back ⟨n⟩)))
    · intro z
      exact ⟨(g.1 z).down, (value _).symm.trans (congrFun (congrArg Subtype.val one) z)⟩
  · intro h B
    let e := Equiv.ofBijective _ h
    have he (n : ℕ) : e n = A.step^[n] A.start := rfl
    have start : e.symm A.start = 0 := e.symm_apply_eq.mpr rfl
    have next (z : A.X) : e.symm (A.step z) = e.symm z + 1 := by
      rw [e.symm_apply_eq, he, Function.iterate_succ_apply', ← he, e.apply_symm_apply]
    refine ⟨⟨fun z => B.step^[e.symm z] B.start, ?_, fun z => ?_⟩, fun g => Subtype.ext (funext fun z => ?_)⟩
    · change B.step^[e.symm A.start] B.start = _
      rw [start]
      rfl
    · change B.step^[e.symm (A.step z)] B.start = _
      rw [next, Function.iterate_succ_apply']
    · have := arrow_iterate g.2 (e.symm z)
      rwa [← he, e.apply_symm_apply] at this

/-- Claim `m5`, for every system: it is initial if and only if the three conditions hold, and in this case
`n ↦ s^n(x)` is a bijection from the numbers to `X`. -/
theorem certificate (X : Type u) (x : X) (s : X → X) :
    (Initial (⟨X, x, s⟩ : System.{u}) ↔
      Function.Injective s ∧ (∀ z, s z ≠ x) ∧
        ∀ T : Set X, x ∈ T → (∀ z ∈ T, s z ∈ T) → T = Set.univ) ∧
    (Initial (⟨X, x, s⟩ : System.{u}) → Function.Bijective fun n : ℕ => s^[n] x) :=
  ⟨(initial_iff _).trans ⟨carried, bijection⟩, (initial_iff _).mp⟩

end Arche.Developments.CountingThrough.Claim5
