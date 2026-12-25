import Arche.Developments.FingerOnTheCorner.Claim3
import Arche.Developments.StrokesAndDigits.Claim2
import Arche.Developments.StrokesAndDigits.Claim4

set_option autoImplicit false

/-!
Certificate for the claim `m3` of `dev.logic.objects.univalence.strokes-and-digits`, stated in the
section "And becomes or". A univalent universe is a `Reading` of `logic.typed.univalence` with the
hypothesis `Univalent`; see `Claim2` for the reason.
-/

namespace Arche.Developments.StrokesAndDigits.Claim3
open Arche.Lessons.First.W1Types CategoryTheory
open Univalence (Op Reading SmallSets.reading)
open Claim4 (World thing)
open FingerOnTheCorner.Claim3 (Decides)

universe u v w t

/-- An operation on the truth values, on a type `T` with exactly the elements `tt` and `ff` -/
def on {T : Type v} (b : Bool ≃ T) (m : Bool → Bool → Bool) : Op T := fun x =>
  b (m (b.symm x.1) (b.symm x.2))

/-- The official proof of an equation, made from what the deciding function has returned: if this is a
proof, take it; the other side is excluded by `q`. -/
def official {I : Type w} (s : I ⊕ (I → Empty)) (q : I) : I := Sum.elim (fun p => p) (fun n => (n q).elim) s

/-- It does not depend on `q`. -/
theorem official_const {I : Type w} (s : I ⊕ (I → Empty)) (q q' : I) : official s q = official s q' := by
  cases s with
  | inl p => rfl
  | inr n => exact (n q).elim

section
variable {R : Reading.{u, v, w, t}}

/-- The function `dec` belongs to the reading. What is used of this is one instance of the rule J, the
one in the proof of Hedberg's theorem: the rule may be applied to the statement "to go along the
official proof `k(A, A)` and then along `q` is to go along the official proof `k(A, B)`". -/
def Belongs (R : Reading.{u, v, w, t}) (dec : ∀ A B : R.U, R.Id A B ⊕ (R.Id A B → Empty)) : Prop :=
  R.Inv fun A B q => ∀ a, R.tr R.elFam q (R.tr R.elFam (official (dec A A) (R.refl A)) a) =
    R.tr R.elFam (official (dec A B) q) a

/-- Hedberg's argument: where a function decides, the transport does not depend on the proof. -/
theorem one_transport {dec : ∀ A B : R.U, R.Id A B ⊕ (R.Id A B → Empty)} (h : Belongs R dec)
    {A B : R.U} (p q : R.Id A B) (x : R.El A) : R.tr R.elFam p x = R.tr R.elFam q x := by
  have key {A B : R.U} (q : R.Id A B) :=
    R.J_stat h (fun A a => R.tr_refl R.elFam A _) q
  obtain ⟨a, rfl⟩ : ∃ a, R.tr R.elFam (official (dec A A) (R.refl A)) a = x :=
    ⟨_, by rw [← R.eqv_f]; exact (R.eqv _).fh x⟩
  rw [key p, key q, official_const _ p q]

theorem no_decision (ua : R.Univalent) (two : R.U) (b : Bool ≃ R.El two)
    (dec : ∀ A B : R.U, R.Id A B ⊕ (R.Id A B → Empty)) : ¬ Belongs R dec := by
  intro h
  obtain ⟨p, hp, _⟩ := Reading.step3 ua two b
  have := one_transport h p (R.refl two) (b true)
  rw [hp, R.tr_refl] at this
  exact Bool.noConfusion (b.injective this)

end

/-- In the small world: a function that decides and that all arrows respect belongs to the reading. -/
theorem belongs_small (dec : ∀ X Y : World, (X ⟶ Y) ⊕ ((X ⟶ Y) → Empty)) (hd : Decides dec) :
    Belongs SmallSets.reading dec := by
  have key : ∀ (X Y : World) (q : X ⟶ Y), official (dec X X) (𝟙 X) ≫ q = official (dec X Y) q := by
    intro X Y q
    have h1 : dec X X = .inl (official (dec X X) (𝟙 X)) := by
      cases h : dec X X with
      | inl p => rfl
      | inr n => exact (n (𝟙 X)).elim
    have h2 := hd (𝟙 X) q _ h1
    rw [h2]
    rfl
  intro A B A' B' q q' r s _ _ a
  exact congrArg (fun e : (show Set ℕ from A') ≃ (show Set ℕ from B') => e a) (key A' B' q')

/-- The claim `m3`. -/
theorem certificate :
    -- "and", carried along the exchange, is "or", and nothing else fits
    (∀ m' : Bool → Bool → Bool, (∀ a b, m' (!a) (!b) = !(a && b)) ↔ m' = or) ∧
    -- in a univalent universe with a type `two` that has exactly the elements `tt` and `ff`
    (∀ R : Reading.{u, v, w, t}, R.Univalent → ∀ (two : R.U) (b : Bool ≃ R.El two),
      -- there is `p : two = two` with `p_* tt = ff` and `p_* ff = tt`; along it "and" becomes "or",
      -- while along `refl` it stays "and"; and `p = refl` leads to an element of `𝟎`
      (∃ p : R.Id two two, R.tr R.elFam p (b true) = b false ∧ R.tr R.elFam p (b false) = b true ∧
        R.tr (R.opFam R.elFam) p (on b and) = on b or ∧
        R.tr (R.opFam R.elFam) (R.refl two) (on b and) = on b and ∧ on b and ≠ on b or ∧
        (p = R.refl two → False)) ∧
      (∀ p : R.Id two two, R.tr R.elFam p (b true) = b false → p ≠ R.refl two) ∧
      -- no function that belongs to the reading decides for all types whether they are equal
      ¬ ∃ dec : ∀ A B : R.U, R.Id A B ⊕ (R.Id A B → Empty), Belongs R dec) ∧
    -- the same with Hedberg's theorem for groupoids, in the small world, where the condition is that
    -- all arrows respect the function; this condition implies the one above
    ((¬ ∃ dec : ∀ X Y : World, (X ⟶ Y) ⊕ ((X ⟶ Y) → Empty), Decides dec) ∧
      ∀ dec : ∀ X Y : World, (X ⟶ Y) ⊕ ((X ⟶ Y) → Empty), Decides dec →
        Belongs SmallSets.reading dec) := by
  refine ⟨by decide, fun R ua two b => ⟨?_, fun p hp e => ?_, fun ⟨dec, h⟩ =>
    no_decision ua two b dec h⟩, ?_, belongs_small⟩
  · obtain ⟨p, hp⟩ := Reading.step1 ua (Reading.swap b)
    have h1 : R.tr R.elFam p (b true) = b false := by rw [hp]; simp [Reading.swap]
    have h2 : R.tr R.elFam p (b false) = b true := by rw [hp]; simp [Reading.swap]
    refine ⟨p, h1, h2, (Claim2.op_unique hp fun a a' => ?_).symm, R.tr_refl (R.opFam R.elFam) two _,
      fun h => ?_, fun e => ?_⟩
    · simp [on, Reading.swap]
    · have := b.injective (congrFun h (b true, b false))
      simp at this
    · rw [e, R.tr_refl] at h1
      exact Bool.noConfusion (b.injective h1)
  · rw [e, R.tr_refl] at hp
    exact Bool.noConfusion (b.injective hp)
  · obtain ⟨s, t, ne⟩ := Claim4.two_ways (A := ({0, 1} : Set ℕ)) (a := ⟨0, .inl rfl⟩)
      (b := ⟨1, .inr rfl⟩) (fun h => absurd (congrArg Subtype.val h) (by decide))
    exact FingerOnTheCorner.Claim3.certificate.{0, 0}.2.2.2.1 World (thing {0, 1}) (thing {0, 1})
      s t ne

end Arche.Developments.StrokesAndDigits.Claim3
