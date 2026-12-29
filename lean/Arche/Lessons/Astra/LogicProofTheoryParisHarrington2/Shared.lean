import Arche.Lessons.Astra.LogicProofTheoryParisHarrington1.Shared
import Arche.Lessons.Next.N7Ramsey.Infinite

namespace Arche.Lessons.Astra.LogicProofTheoryParisHarrington2.Shared
noncomputable section
open Arche.Lessons.OrdinalsAndArithmetic.Shared
open Arche.Lessons.Astra.LogicProofTheoryParisHarrington1.Shared
open Arche.Lessons.Next.N7Ramsey.Infinite

/-- The order on the four slots is arity, number of colours, target
size, upper endpoint. The large set condition includes its minimum. -/
def Forces (r c m N : ℕ) := ∀ f : Finset ℕ → Fin c, Large r m N f

def Valid (r c m : ℕ) := 1 ≤ r ∧ 1 ≤ c ∧ r ≤ m

lemma exists_bound {r c m : ℕ} (h : Valid r c m) : ∃ N, Forces r c m N :=
  large_sets.1 r c m h.1 h.2.1 h.2.2

open Classical in
def R (r c m : ℕ) := if h : Valid r c m then Nat.find (exists_bound h) else 0

lemma least {r c m : ℕ} (h : Valid r c m) :
    Forces r c m (R r c m) ∧ ∀ y < R r c m, ¬ Forces r c m y := by
  classical
  rw [R,dite_eq_left h]
  exact ⟨Nat.find_spec (exists_bound h),fun _ lt => Nat.find_min _ lt⟩

/-- All choices of the primitive recursive symbol P are allowed. -/
def Describes (P : Sym 4) :=
  ∀ r c m N : ℕ, Valid r c m → (P.ev ![r,c,m,N] = 0 ↔ Forces r c m N)

def Often (q : Sym 4) := ∀ r c : ℕ, 1 ≤ r → 1 ≤ c →
  {m : ℕ | r ≤ m ∧ q.ev ![r,c,m,R r c m] = 0}.Infinite

def Vld {X : Type} (M : Str X) (r c m : X) :=
  ¬ M.lt r (M.succ M.zero) ∧ ¬ M.lt c (M.succ M.zero) ∧ ¬ M.lt m r

/-- A model of true arithmetic, the least endpoint and a proper
initial segment that is a PA model for the very same operations. -/
def Below (P q : Sym 4) :=
  ∃ (X : Type) (M : Str X) (ρ γ μ b : X) (I : Set X),
    (∀ A : Form 0, M.trueIn A ↔ standard.trueIn A) ∧ Vld M ρ γ μ ∧
    M.fn P ![ρ,γ,μ,b] = M.zero ∧
    (∀ y, M.lt y b → M.fn P ![ρ,γ,μ,y] ≠ M.zero) ∧
    M.fn q ![ρ,γ,μ,b] = M.zero ∧
    (∀ ⦃x y⦄, x ∈ I → M.lt y x → y ∈ I) ∧
    (∃ h : M.Closed I, (M.restrict h).ModelPA) ∧
    ρ ∈ I ∧ γ ∈ I ∧ μ ∈ I ∧ b ∉ I

end
end Arche.Lessons.Astra.LogicProofTheoryParisHarrington2.Shared
