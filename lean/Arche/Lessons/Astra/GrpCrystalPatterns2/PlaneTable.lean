import Arche.Lessons.Astra.GrpCrystalPatterns1.Models

/-! The twelve rows of the crystallographic table. A type includes the way
the reflections act on the lattice, even if the basis happens to be square. -/

namespace Arche.Lessons.Astra.GrpCrystalPatterns2.PlaneTable

open Arche.Lessons.Crystals Bieberbach PlaneGroups Rotations FewSymmetries
open Arche.Lessons.Next.N11Centres TurningHalf
open Arche.Lessons.Reflections.Crystal (allowed)
open Arche.Lessons.Astra.GrpCrystalPatterns1
open Arche.Lessons.Astra.GrpCrystalPatterns1.Shared
open Catalogue Rows Lattices Point
open scoped Classical
noncomputable section

open scoped RealInnerProductSpace

inductive Shape | anyGrid | rectangular | rhombic | square | hexagonal
  deriving DecidableEq, Fintype

def order : Kind → ℕ
  | .pos r => r.n
  | .mixed r => r.n
  | _ => 1

def reflected : Kind → Bool
  | .pos _ => false
  | _ => true

def shape : Kind → Shape
  | .pos .p1 | .pos .p2 => .anyGrid
  | .pm | .pg | .mixed .pmm | .mixed .pmg | .mixed .pgg => .rectangular
  | .cm | .mixed .cmm => .rhombic
  | .pos .p4 | .mixed .p4m | .mixed .p4g => .square
  | .pos .p3 | .pos .p6 | .mixed .p3m1 | .mixed .p31m | .mixed .p6m => .hexagonal

def row (k : Kind) := (reflected k,order k,shape k)

def count (d : Bool) (n : ℕ) (s : Shape) :=
  (Finset.univ.filter fun k : Kind => row k = (d,n,s)).card

def Counts : Prop :=
  Fintype.card Direct = 5 ∧ Fintype.card Row = 9 ∧ Fintype.card Kind = 17 ∧
  count false 1 .anyGrid = 1 ∧ count false 2 .anyGrid = 1 ∧
  count false 3 .hexagonal = 1 ∧ count false 4 .square = 1 ∧ count false 6 .hexagonal = 1 ∧
  count true 1 .rectangular = 2 ∧ count true 1 .rhombic = 1 ∧
  count true 2 .rectangular = 3 ∧ count true 2 .rhombic = 1 ∧
  count true 3 .hexagonal = 2 ∧ count true 4 .square = 2 ∧ count true 6 .hexagonal = 1

set_option maxRecDepth 8000 in
set_option maxHeartbeats 800000 in
lemma counts : Counts := by unfold Counts; decide

def BasisFor (Γ : Group2) (p q : ℂ) : Prop :=
  LinearIndependent ℝ ![p,q] ∧ (∀ z, z ∈ lattice Γ ↔ ∃ v, lc p q v = z)

def Rect (Γ : Group2) (p q : ℂ) : Prop :=
  ⟪p,q⟫ = 0 ∧ ∀ A ∈ pointGroup Γ, dt A = -1 →
    (A p = p ∧ A q = -q) ∨ (A p = -p ∧ A q = q)

def Rhomb (Γ : Group2) (p q : ℂ) : Prop :=
  ‖p‖ = ‖q‖ ∧ ∀ A ∈ pointGroup Γ, dt A = -1 →
    (A p = q ∧ A q = p) ∨ (A p = -q ∧ A q = -p)

def FitsShape (Γ : Group2) (p q : ℂ) : Shape → Prop
  | .anyGrid => True
  | .rectangular => Rect Γ p q
  | .rhombic => Rhomb Γ p q
  | .square => ‖p‖ = ‖q‖ ∧ ⟪p,q⟫ = 0
  | .hexagonal => ‖p‖ = ‖q‖ ∧ InnerProductGeometry.angle p q = Real.pi / 3

def HasShape (Γ : Group2) (s : Shape) := ∃ p q, BasisFor Γ p q ∧ FitsShape Γ p q s

def HasReflection (Γ : Group2) := ∃ A ∈ pointGroup Γ, dt A = -1

def CyclicData (Γ : Group2) (n : ℕ) : Prop :=
  pointGroup Γ = C n ∧ Nat.card (pointGroup Γ) = n ∧
  ∃ φ : Multiplicative (ZMod n) →* MulAut (Multiplicative (ℤ × ℤ)),
    ActsByRotations n φ ∧ Nonempty (Γ ≃* Multiplicative (ℤ × ℤ) ⋊[φ] Multiplicative (ZMod n))

def HasPoint (Γ : Group2) (k : Kind) : Prop :=
  allowed (order k) ∧ orderOf (R (order k)) = order k ∧
  pointGroup (half Γ) = C (order k) ∧ (HasReflection Γ ↔ reflected k = true) ∧
  if reflected k then PointData Γ (order k) else CyclicData Γ (order k)

def Matches (Γ : Group2) (k : Kind) := HasPoint Γ k ∧ HasShape Γ (shape k)

end

end Arche.Lessons.Astra.GrpCrystalPatterns2.PlaneTable
