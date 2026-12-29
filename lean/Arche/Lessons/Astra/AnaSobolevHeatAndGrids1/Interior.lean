import Arche.Lessons.Astra.AnaSobolevHeatAndGrids1.ClassicalSolution
import Arche.Lessons.Multipliers.ManyDerivatives

/-! The smooth representative from many derivatives, applied after complexification. -/

noncomputable section
namespace Arche.Lessons.Astra.AnaSobolevHeatAndGrids1.Interior

open Set Metric Filter Topology
open _root_.MeasureTheory Arche.Lessons.SobolevSpaces.Basic
open Arche.Lessons.SobolevSpaces.Dirichlet Shared ClassicalSolution
open scoped Classical ContDiff Gradient RealInnerProductSpace ENNReal
set_option maxHeartbeats 650000


open Arche.Lessons.Multipliers.Weak Arche.Lessons.Multipliers.Interior
open Arche.Lessons.Multipliers.ManyDerivatives

variable {U : Set Plane} {F u : Scalar} {g : Vector}

lemma complex_loc (h : MemLp u 2 (volume.restrict U)) : Hloc 0 U (fun x => (u x : ℂ)) := by
  intro V hV
  have m : MemLp (fun x => (u x : ℂ)) 2 (volume.restrict V) :=
    (Complex.ofRealCLM.comp_memLp' h).mono_measure
      (Measure.restrict_mono (subset_closure.trans hV.sub) le_rfl)
  refine ⟨m, fun α hα => ⟨_, m, fun φ _ => ?_⟩⟩
  have z : α = 0 := funext fun i => by
    have := Finset.single_le_sum (f := α) (fun i _ => Nat.zero_le _) (Finset.mem_univ i)
    simp only [Pi.zero_apply]; omega
  have w : word (0 : Fin 2 → ℕ) = [] :=
    List.eq_nil_of_length_eq_zero (by rw [word_length]; simp)
  simp [z, pd, w, Dw]

lemma complex_eqn (e : Distr U F u) :
    Solves U (fun x => (u x : ℂ)) (fun x => (F x : ℂ)) := by
  intro φ t
  change - (∫ x in U, lap φ x • (u x : ℂ)) = ∫ x in U, φ x • (F x : ℂ)
  have a := congrArg Complex.ofReal (e φ ⟨t.smooth, t.compact, t.sub⟩)
  simpa only [Complex.ofReal_neg, Complex.ofReal_mul, ← integral_complex_ofReal,
    Complex.real_smul, mul_comm (↑(φ _) : ℂ), mul_comm (↑(lap φ _) : ℂ)] using a

theorem representative (o : IsOpen U) (t : IsTest U F) (hu : HasGrad0 U 2 u g)
    (e : WeakEq U F g) :
    ∃ w, ClassicalData U F w ∧ g =ᵐ[volume.restrict U] ∇ w := by
  obtain ⟨v, hv, a⟩ := (many_derivatives o).2.1 _ _ (complex_loc hu.fun_mem)
    (complex_eqn ((weak_iff_distr (t.memLp _) hu.toHasGrad).mp e))
    (Complex.ofRealCLM.contDiff.comp t.smooth).contDiffOn
  refine ⟨fun x => (v x).re, classical_of_ae o t hu e (fun x hx =>
    Complex.reCLM.contDiff.contDiffAt.comp x (hv.contDiffAt (o.mem_nhds hx))) ?_⟩
  filter_upwards [a] with x hx using congrArg Complex.re hx

end Arche.Lessons.Astra.AnaSobolevHeatAndGrids1.Interior
