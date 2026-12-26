import Arche.Lessons.Undecidable.Inseparable
import Arche.Lessons.Next.N13Procedures.Reducible

/-! Computable partial functions that no total computable function continues. -/
namespace Arche.Lessons.Next.N13Procedures.NoCompletion
open Computable
open Undecidable.Universal Undecidable.Halting Undecidable.Listable Undecidable.Inseparable

/-- `f` has the same values as `ψ` wherever `ψ` is defined. -/
def Completes (f : ℕ → ℕ) (ψ : ℕ →. ℕ) : Prop := ∀ x, ∀ y ∈ ψ x, f x = y

/-- The function of part (a): `ψ x = φ x x + 1`, defined where `φ x x` is defined. -/
def ψ : ℕ →. ℕ := fun x => (φ x x).map fun y => y + 1

theorem psi_partrec : Partrec ψ :=
  (universal.comp Computable.id Computable.id).map (Computable.succ.comp snd).to₂

/-- Step 1: a completion `f` has a number `e`, and `ψ e = f e + 1`. -/
theorem psi_no_completion {f : ℕ → ℕ} (hf : Computable f) : ¬ Completes f ψ := by
  intro h
  obtain ⟨e, he⟩ := indexOfPart hf.partrec
  have value : φ e e = Part.some (f e) := congrFun he e
  have next : f e + 1 ∈ ψ e := by simp [ψ, value]
  exact Nat.succ_ne_self (f e) (h e _ next).symm

/-- The function of part (b): it exchanges the values `0` and `1` of `φ x x`, and it is not defined
in all other cases. -/
def θ : ℕ →. ℕ := fun x => (φ x x).bind fun y =>
  cond (decide (y = 0)) (Part.some 1) (cond (decide (y = 1)) (Part.some 0) Part.none)

theorem theta_partrec : Partrec θ := by
  have is (b : ℕ) : Computable fun p : ℕ × ℕ => decide (p.2 = b) :=
    Primrec.eq.decide.to_comp.comp snd (Computable.const b)
  exact (universal.comp Computable.id Computable.id).bind
    (Partrec.cond (is 0) (Computable.const 1).partrec
      (Partrec.cond (is 1) (Computable.const 0).partrec Partrec.none)).to₂

theorem theta_spec (x z : ℕ) :
    z ∈ θ x ↔ (z = 1 ∧ 0 ∈ φ x x) ∨ (z = 0 ∧ 1 ∈ φ x x) := by
  simp only [θ, Part.mem_bind_iff]
  constructor
  · rintro ⟨y, hy, hz⟩
    by_cases h0 : y = 0
    · subst h0; exact Or.inl ⟨by simpa using hz, hy⟩
    · by_cases h1 : y = 1
      · subst h1; exact Or.inr ⟨by simpa using hz, hy⟩
      · simp [h0, h1] at hz
  · rintro (⟨rfl, h⟩ | ⟨rfl, h⟩)
    · exact ⟨0, h, by simp⟩
    · exact ⟨1, h, by simp⟩

/-- Step 2: the set `C` of all `x` with `f x = 1` would separate the two sets of
logic.diagonal.inseparable. -/
theorem theta_no_completion {f : ℕ → ℕ} (hf : Computable f) : ¬ Completes f θ := by
  intro h
  refine inseparable.2.2.2 ⟨{x | f x = 1}, ?_, fun x hx => ?_, Set.disjoint_left.mpr fun x hx => ?_⟩
  · exact (Primrec.eq.decide.to_comp.comp hf (Computable.const 1)).computablePred
  · exact h x 1 ((theta_spec x 1).mpr (Or.inl ⟨rfl, hx⟩))
  · have zero : f x = 0 := h x 0 ((theta_spec x 0).mpr (Or.inr ⟨rfl, hx⟩))
    simp [zero]

/-- logic.procedures.no-completion.proof. Parts (a) and (b). In (a) the function is described by its
domain and its values. -/
theorem no_completion :
    (∃ ψ : ℕ →. ℕ, (∀ x, ψ x = (φ x x).map (· + 1)) ∧ Partrec ψ ∧
      ¬ ∃ f : ℕ → ℕ, Computable f ∧ ∀ x, ∀ y ∈ ψ x, f x = y) ∧
    ∃ θ : ℕ →. ℕ, Partrec θ ∧ (∀ x, ∀ y ∈ θ x, y = 0 ∨ y = 1) ∧
      ¬ ∃ f : ℕ → ℕ, Computable f ∧ ∀ x, ∀ y ∈ θ x, f x = y := by
  refine ⟨⟨ψ, fun _ => rfl, psi_partrec, fun ⟨_, hf, h⟩ => psi_no_completion hf h⟩,
    θ, theta_partrec, fun x y hy => ?_, fun ⟨_, hf, h⟩ => theta_no_completion hf h⟩
  rcases (theta_spec x y).mp hy with h | h
  · exact Or.inr h.1
  · exact Or.inl h.1

end Arche.Lessons.Next.N13Procedures.NoCompletion
