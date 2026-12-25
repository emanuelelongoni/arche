import Arche.Lessons.First.W1Sentences.Symmetry

set_option autoImplicit false

namespace Arche.Developments.WhichHand.Claim6

open Arche.Lessons.First.W1Sentences Syntax Semantics Symmetry Function

/-!
Certificate for the claim `m6` of `dev.logic.sentences.symmetry.which-hand`: the problem "A symmetry says
no, with nothing in front of you", for one relation symbol with two places. The proof is the one of the
page, and does not use the general theorem on isomorphisms.
-/

universe u

/-- A set `M` with a relation `R` as a structure for the language with the one sign `<`. -/
def relStr {M : Type u} (R : M → M → Prop) : Str Ord M where
  fn f := f.elim
  rel | .lt => {m | R (m 0) (m 1)}

/-- In this language the only terms are variables. -/
theorem term_eq_var (t : Term Ord) : ∃ x, t = .var x := by
  cases t with
  | var x => exact ⟨x, rfl⟩
  | app f _ => exact f.elim

section
variable {M : Type u} {R : M → M → Prop} {h : M → M}

/-- The step for `∃`: only that `h` is surjective is used. -/
theorem step_ex (hs : Surjective h) {φ : Formula Ord}
    (ih : ∀ a : ℕ → M, φ.Holds (relStr R) a ↔ φ.Holds (relStr R) (h ∘ a)) (x : ℕ) (a : ℕ → M) :
    (Formula.ex x φ).Holds (relStr R) a ↔ (Formula.ex x φ).Holds (relStr R) (h ∘ a) := by
  constructor
  · rintro ⟨m, hm⟩
    refine ⟨h m, ?_⟩
    rw [← comp_update]
    exact (ih _).1 hm
  · rintro ⟨n, hn⟩
    obtain ⟨m, rfl⟩ := hs n
    refine ⟨m, (ih _).2 ?_⟩
    rwa [comp_update]

/-- `∀ x, φ` says the same as `¬ ∃ x, ¬ φ`. -/
theorem all_iff (S : Str Ord M) (φ : Formula Ord) (x : ℕ) (a : ℕ → M) :
    (Formula.all x φ).Holds S a ↔ (Formula.not (.ex x φ.not)).Holds S a := by
  simp only [Formula.not, Formula.Holds]
  exact ⟨fun H ⟨m, hm⟩ => hm (H m), fun H m => by_contra fun hm => H ⟨m, hm⟩⟩

theorem holds_image (hb : Bijective h) (hR : ∀ m m', R m m' ↔ R (h m) (h m')) (φ : Formula Ord)
    (a : ℕ → M) : φ.Holds (relStr R) a ↔ φ.Holds (relStr R) (h ∘ a) := by
  induction φ generalizing a with
  | bot => exact Iff.rfl
  | eq s t =>
    obtain ⟨x, rfl⟩ := term_eq_var s
    obtain ⟨y, rfl⟩ := term_eq_var t
    exact hb.injective.eq_iff.symm
  | rel r t =>
    cases r
    obtain ⟨x, hx⟩ := term_eq_var (t 0)
    obtain ⟨y, hy⟩ := term_eq_var (t 1)
    change R ((t 0).value _ a) ((t 1).value _ a) ↔ R ((t 0).value _ (h ∘ a)) ((t 1).value _ (h ∘ a))
    rw [hx, hy]
    exact hR _ _
  | and φ ψ ih₁ ih₂ => exact and_congr (ih₁ a) (ih₂ a)
  | or φ ψ ih₁ ih₂ => exact or_congr (ih₁ a) (ih₂ a)
  | imp φ ψ ih₁ ih₂ => exact imp_congr (ih₁ a) (ih₂ a)
  | all x φ ih =>
    rw [all_iff, all_iff]
    exact not_congr (step_ex hb.surjective (φ := φ.not) (fun b => not_congr (ih b)) x a)
  | ex x φ ih => exact step_ex hb.surjective ih x a

end

/-- The claim `m6`. -/
theorem certificate (M : Type u) (R : M → M → Prop) (h : M → M) :
    -- the simplest formulas are `x = y` and `x < y`
    (∀ t : Term Ord, ∃ x, t = .var x) ∧
    -- let `h` be bijective, and `m < m'` exactly if `h m < h m'`
    (Bijective h → (∀ m m', R m m' ↔ R (h m) (h m')) →
      -- 1. every formula is true for some elements exactly if it is true for their images
      (∀ (φ : Formula Ord) (a : ℕ → M), φ.Holds (relStr R) a ↔ φ.Holds (relStr R) (h ∘ a)) ∧
      -- 2. a definable subset contains `m` exactly if it contains `h m`
      ∀ D : Set M, DefinableSet (relStr R) D → ∀ m, m ∈ D ↔ h m ∈ D) ∧
    -- 3. for `x = y` it is used that `h` is injective, and this is just what is needed
    ((∀ (x y : ℕ) (a : ℕ → M), (Formula.eq (.var x) (.var y)).Holds (relStr R) a ↔
        (Formula.eq (.var x) (.var y)).Holds (relStr R) (h ∘ a)) ↔ Injective h) ∧
    -- and for the step from `φ` to `∃ x, φ` that `h` is surjective
    (Surjective h → ∀ φ : Formula Ord,
      (∀ a : ℕ → M, φ.Holds (relStr R) a ↔ φ.Holds (relStr R) (h ∘ a)) → ∀ (x : ℕ) (a : ℕ → M),
        (Formula.ex x φ).Holds (relStr R) a ↔ (Formula.ex x φ).Holds (relStr R) (h ∘ a)) := by
  refine ⟨term_eq_var, fun hb hR => ⟨holds_image hb hR, fun D hD m => ?_⟩, ⟨fun H m m' e => ?_,
    fun hi x y a => hi.eq_iff.symm⟩, fun hs φ ih => step_ex hs ih⟩
  · have : Nonempty M := ⟨m⟩
    obtain ⟨φ, x, -, H⟩ := (definableSet_iff _ _).1 hD
    exact (H fun _ => m).trans ((holds_image hb hR φ _).trans (H (h ∘ fun _ => m)).symm)
  · exact (H 0 1 fun n => if n = 0 then m else m').2 e

end Arche.Developments.WhichHand.Claim6
