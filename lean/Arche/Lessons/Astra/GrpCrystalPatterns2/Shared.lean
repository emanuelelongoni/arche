import Mathlib

/-! Common coordinates for round lattices, integral conjugacy and the third theorem. -/

namespace Arche.Lessons.Astra.GrpCrystalPatterns2.Shared

open Matrix
open scoped Classical
noncomputable section

abbrev Vec (n : ℕ) := Fin n → ℝ
abbrev ZVec (n : ℕ) := Fin n → ℤ
abbrev OrthCoords (n : ℕ) := Vec n ≃ₗ[ℝ] EuclideanSpace ℝ (Fin n)
abbrev IntGL (n : ℕ) := GL (Fin n) ℤ

variable {n : ℕ}

def embedZ (v : ZVec n) : Vec n := fun i => (v i : ℝ)

def realMat (g : IntGL n) : Matrix (Fin n) (Fin n) ℝ :=
  (g : Matrix (Fin n) (Fin n) ℤ).map (Int.castRingHom ℝ)

def linAct (g : IntGL n) (x : Vec n) : Vec n := realMat g *ᵥ x

/-- The pullback of the Euclidean scalar product by an invertible linear map. -/
def sqLen (T : OrthCoords n) (x : Vec n) : ℝ := ‖T x‖ ^ 2

def unitPoints (T : OrthCoords n) : Set (Vec n) :=
  {x | (∃ z, embedZ z = x) ∧ sqLen T x = 1}

structure RoundForm (G : Subgroup (IntGL n)) (T : OrthCoords n) : Prop where
  invariant : ∀ g ∈ G, ∀ x, sqLen T (linAct g x) = sqLen T x
  lower : ∀ z : ZVec n, z ≠ 0 → 1 ≤ sqLen T (embedZ z)
  spans : Submodule.span ℝ (unitPoints T) = ⊤

def entryBound (n : ℕ) : ℝ :=
  (n.factorial : ℝ) * (n : ℝ) ^ ((3 : ℝ) * n / 2)

def Small (g : IntGL n) : Prop :=
  ∀ i j, |((g : Matrix (Fin n) (Fin n) ℤ) i j : ℝ)| ≤ entryBound n

def Catalogue (S : Set (Subgroup (IntGL n))) : Prop :=
  S.Finite ∧ (∀ H ∈ S, Finite H ∧ ∀ g ∈ H, Small g) ∧
  ∀ G : Subgroup (IntGL n), Finite G →
    ∃ H ∈ S, ∃ U : IntGL n, ∀ g, g ∈ G ↔ U⁻¹ * g * U ∈ H

end

end Arche.Lessons.Astra.GrpCrystalPatterns2.Shared
