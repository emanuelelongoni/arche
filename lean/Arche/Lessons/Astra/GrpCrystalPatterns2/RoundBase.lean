import Arche.Lessons.Astra.GrpCrystalPatterns2.Shared

/-! Integer vectors, lattice actions and finiteness inside a bounded ellipsoid. -/

namespace Arche.Lessons.Astra.GrpCrystalPatterns2.RoundBase

open Shared Matrix Module
open scoped Classical Topology

noncomputable section

variable {n : ℕ}

abbrev MetricVec (n : ℕ) := EuclideanSpace ℝ (Fin n)

def Invariant (G : Subgroup (IntGL n)) (T : OrthCoords n) : Prop :=
  ∀ g ∈ G, ∀ x, sqLen T (linAct g x) = sqLen T x

def Lower (T : OrthCoords n) : Prop :=
  ∀ z : ZVec n, z ≠ 0 → 1 ≤ sqLen T (embedZ z)

theorem embedZ_injective : Function.Injective (embedZ (n := n)) := by
  intro u v h
  funext i
  exact Int.cast_injective (α := ℝ) (congrFun h i)

theorem embedZ_zero : embedZ (0 : ZVec n) = 0 := by
  ext i
  simp [embedZ]

theorem linAct_one (x : Vec n) : linAct 1 x = x := by
  simp [linAct, realMat]

theorem linAct_mul (g k : IntGL n) (x : Vec n) :
    linAct (g * k) x = linAct g (linAct k x) := by
  simp only [linAct, realMat, Units.val_mul, Matrix.map_mul, Matrix.mulVec_mulVec]

theorem linAct_int (g : IntGL n) (z : ZVec n) :
    linAct g (embedZ z) = embedZ ((g : Matrix (Fin n) (Fin n) ℤ) *ᵥ z) := by
  ext i
  simp [embedZ, linAct, realMat, Matrix.mulVec, dotProduct]

theorem embedZ_mem (z : ZVec n) :
    embedZ z ∈ Submodule.span ℤ (Set.range (Pi.basisFun ℝ (Fin n))) := by
  refine (Submodule.mem_span_range_iff_exists_fun ℤ).mpr ⟨z, ?_⟩
  ext i
  simp [Finset.sum_apply, Pi.basisFun_apply, Pi.single_apply, embedZ]

theorem finite_ball (T : OrthCoords n) (r : ℝ) :
    {z : ZVec n | ‖T (embedZ z)‖ ≤ r}.Finite := by
  have hc : Continuous T.symm := T.symm.toLinearMap.continuous_of_finiteDimensional
  have h := ZSpan.setFinite_inter (Pi.basisFun ℝ (Fin n))
    (((isCompact_closedBall (0 : MetricVec n) r).image hc).isBounded)
  apply (h.preimage embedZ_injective.injOn).subset
  intro z hz
  exact ⟨⟨T (embedZ z), by simpa [Metric.mem_closedBall] using hz, T.symm_apply_apply _⟩,
    embedZ_mem z⟩

end

end Arche.Lessons.Astra.GrpCrystalPatterns2.RoundBase
