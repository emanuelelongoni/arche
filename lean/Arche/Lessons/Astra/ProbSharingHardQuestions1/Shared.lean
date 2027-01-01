import Arche.Lessons.Astra.ProbSharingHardQuestions1.Gain

/-! Sample space for the construction in prob.sharing.every-rule. -/

namespace Arche.Lessons.Astra.ProbSharingHardQuestions1.Shared

open Arche.Lessons.FiniteChance Space Entropy Finset Gain
open scoped Classical
noncomputable section

/-- Lists with prescribed sum, indexed by a finite nonempty group of people. -/
abbrev Row (I : Type) [Fintype I] {G : Type} [AddCommGroup G] (s : G) :=
  {u : I → G // ∑ i, u i = s}

variable {P Ω G : Type} [Fintype P] [DecidableEq P] [Fintype Ω] [AddCommGroup G] [Fintype G]

def Smallest (Γ : Rule P) (A : Finset P) : Prop :=
  Γ.allowed A ∧ ∀ B, B ⊂ A → ¬ Γ.allowed B

abbrev GroupIndex (Γ : Rule P) := {A : Finset P // Smallest Γ A}
abbrev At (Γ : Rule P) (i : P) := {A : GroupIndex Γ // i ∈ A.val}
abbrev Share (Γ : Rule P) (G : Type) (i : P) := At Γ i → G

abbrev Table (Γ : Rule P) (s : G) :=
  (A : GroupIndex Γ) → Row (↥A.val) s

/-- An outcome keeps the original outcome and one row for each smallest allowed group. -/
abbrev Outcome (Γ : Rule P) (S : Ω → G) :=
  Σ ω : Ω, Table Γ (S ω)

variable {Γ : Rule P} {S : Ω → G}

/-- A person's share has one component for each incident row and no other data. -/
def shares (Γ : Rule P) (S : Ω → G) (i : P) (z : Outcome Γ S) : Share Γ G i :=
  fun A => (z.2 A.val).val ⟨i,A.property⟩

def secret (Γ : Rule P) (S : Ω → G) (z : Outcome Γ S) : G := S z.1

def rowMass {I : Type} [Fintype I] (s : G) (D : (I → G) → Prop) : ℝ :=
  ∑ r : Row I s, if D r.val then (Fintype.card (Row I s) : ℝ)⁻¹ else 0

def sampleWeight (Γ : Rule P) (p : Law Ω) (S : Ω → G) (z : Outcome Γ S) : ℝ :=
  p.w z.1 * ∏ A : GroupIndex Γ, (Fintype.card (Row (↥A.val) (S z.1)) : ℝ)⁻¹

abbrev Tests (Γ : Rule P) (G : Type) := (A : GroupIndex Γ) → (↥A.val → G) → Prop
abbrev Lists (Γ : Rule P) (G : Type) := (A : GroupIndex Γ) → ↥A.val → G

/-- All the specified tests on rows occur and the secret is s. -/
def jointMass (μ : Law (Outcome Γ S)) (s : G) (D : Tests Γ G) : ℝ :=
  ∑ z, if secret Γ S z = s ∧ ∀ A, D A (z.2 A).val then μ.w z else 0

def visible (B : Finset P) (y : Lists Γ G) : Tests Γ G :=
  fun A u => ∀ i : ↥A.val, i.val ∈ B → u i = y A i

end

end Arche.Lessons.Astra.ProbSharingHardQuestions1.Shared
