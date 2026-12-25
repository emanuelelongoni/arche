import Arche.Lessons.First.W2Laws.Reading

set_option autoImplicit false

namespace Arche.Developments.OpenPlaces.Claim2
open Arche.Lessons.UniversalAlgebra.Free Arche.Lessons.First.W2Laws.Reading
universe s x

/-!
Certificate for the claim `m2` of `dev.alg.laws.unique-reading.open-places`, stated in the proof from
memory.

A signature is a set of symbols with their numbers of places. A letter is a symbol or a variable, a
word is a list of letters, and `IsTerm w` says that the word `w` is a term in prefix form. Here the
counting of open places is defined as the page does it, and compared with the weights of the lesson
on unique reading. The other certificates of this reading use these definitions.
-/

variable {σ : Signature.{s}} {X : Type x}

/-- The number of places that a letter opens: `n` for a symbol with `n` places, none for a
variable. -/
def opens : Letter σ X → ℕ
  | .inl c => σ.places c
  | .inr _ => 0

/-- The number of open places after a word that is read while `k` places are open. Each letter closes
one place and opens its own. -/
def openAfter (k : ℤ) : List (Letter σ X) → ℤ
  | [] => k
  | l :: w => openAfter (k - 1 + opens l) w

/-- The numbers of open places after each letter of a word, if `k` places are open at the start. -/
def stairs (k : ℤ) : List (Letter σ X) → List ℤ
  | [] => []
  | l :: w => (k - 1 + opens l) :: stairs (k - 1 + opens l) w

/-- What the machine tests: at least one place is open before each letter, and none at the end. -/
def Passes (k : ℤ) : List (Letter σ X) → Prop
  | [] => k = 0
  | l :: w => 1 ≤ k ∧ Passes (k - 1 + opens l) w

theorem wt_eq (l : Letter σ X) : wt l = opens l - 1 := by
  cases l <;> simp [wt, opens]

/-- The count is the number at the start plus the weight of the word. -/
theorem openAfter_eq (k : ℤ) (w : List (Letter σ X)) : openAfter k w = k + d w := by
  induction w generalizing k with
  | nil => simp [openAfter]
  | cons l w ih => rw [openAfter, ih, d_cons, wt_eq]; ring

/-- The test says what it should say. -/
theorem passes_iff (k : ℤ) (w : List (Letter σ X)) :
    Passes k w ↔ openAfter k w = 0 ∧ ∀ u l v, w = u ++ l :: v → 1 ≤ openAfter k u := by
  induction w generalizing k with
  | nil => simp [Passes, openAfter]
  | cons a w ih =>
    rw [Passes, ih, openAfter]
    constructor
    · rintro ⟨hk, h0, h⟩
      refine ⟨h0, fun u l v e => ?_⟩
      cases u with
      | nil => exact hk
      | cons b u =>
        simp only [List.cons_append, List.cons.injEq] at e
        obtain ⟨rfl, e⟩ := e
        exact h u l v e
    · rintro ⟨h0, h⟩
      exact ⟨h [] a w rfl, h0, fun u l v e => h (a :: u) l v (by rw [e]; rfl)⟩

/-- The two parts of the claim that speak of one term. -/
theorem reads {t : List (Letter σ X)} (h : IsTerm t) (k : ℤ) :
    (∀ u l v, t = u ++ l :: v → k ≤ openAfter k u) ∧ openAfter k t = k - 1 := by
  refine ⟨fun u l v e => ?_, by rw [openAfter_eq, h.p.1]; ring⟩
  have := h.p.2 u ⟨l :: v, e.symm⟩ fun e' => by simp [e'] at e
  rw [openAfter_eq]
  omega

/-- A word is a term exactly when no place is open at its end and at least one before each of its
letters. -/
theorem isTerm_iff (w : List (Letter σ X)) : IsTerm w ↔ Passes 1 w := by
  rw [passes_iff]
  constructor
  · exact fun h => ⟨(reads h 1).2, (reads h 1).1⟩
  · rintro ⟨h0, h⟩
    rw [openAfter_eq] at h0
    refine P.isTerm (fun e => by simp [e] at h0) ⟨by omega, fun u hu ne => ?_⟩
    obtain ⟨v, rfl⟩ := hu
    cases v with
    | nil => simp at ne
    | cons l v =>
      have := h u l v rfl
      rw [openAfter_eq] at this
      omega

/-- The claim `m2`, for every signature and every set of variables. -/
theorem certificate (σ : Signature.{s}) (X : Type x) :
    -- a term `t` is read while `k ≥ 1` places are open
    (∀ t : List (Letter σ X), IsTerm t → ∀ k : ℤ, 1 ≤ k →
      -- before each letter `l` of `t` at least `k` places are open
      (∀ u l v, t = u ++ l :: v → k ≤ openAfter k u) ∧
      -- after the last one `k - 1` places are open
      openAfter k t = k - 1) ∧
    -- no term `t` is a proper beginning of a term `u`
    (∀ t u : List (Letter σ X), IsTerm t → IsTerm u → ¬ (t <+: u ∧ t ≠ u)) :=
  ⟨fun _ h k _ => reads h k, fun _ _ ht hu h => h.2 (hu.eq_of_prefix ht h.1)⟩

end Arche.Developments.OpenPlaces.Claim2
