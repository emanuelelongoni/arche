import Arche.Lessons.Astra.AnaPdeHeatAndGrids1.TestPowers
import Arche.Lessons.Astra.AnaPdeHeatAndGrids1.Approx
import Arche.Lessons.Astra.AnaPdeHeatAndGrids1.OperatorLimit

namespace Arche.Lessons.Astra.AnaPdeHeatAndGrids1.Extension
noncomputable section
open _root_.MeasureTheory Set Filter Topology Function Metric
open scoped Real
open Arche.Lessons.Astra.AnaPdeHeatAndGrids1.Shared
open scoped ContDiff RealInnerProductSpace
set_option maxHeartbeats 800000
open Arche.Lessons.Astra.AnaPdeHeatAndGrids1 Arche.Lessons.Astra.AnaPdeHeatAndGrids1.Regular
open Arche.Lessons.Astra.AnaPdeHeatAndGrids1.Linear Arche.Lessons.Astra.AnaPdeHeatAndGrids1.Uniform
open Arche.Lessons.Astra.AnaPdeHeatAndGrids1.Jet
open Arche.Lessons.Astra.AnaPdeHeatAndGrids1.TestPowers Arche.Lessons.Astra.AnaPdeHeatAndGrids1.Approx Arche.Lessons.Astra.AnaPdeHeatAndGrids1.OperatorLimit


variable {m l φ w : ℝ → ℝ} {n k i : ℕ} {a r c : ℝ}
variable {F H : ℕ → ℝ → ℝ} {R : ℝ}

def part (m : ℝ → ℝ) (x : ℝ) := (1/2:ℝ) * (m x + m (-x))

theorem smPart (h : Sm m) : Sm (part m) :=
  contDiff_const.mul (h.add (h.comp contDiff_id.neg))

theorem poly (hn : 2 ≤ n) (p : Polynomial ℝ) : Law n (part (evalP p)) := by
  induction p using Polynomial.induction_on' with
  | add p q a b =>
    have eq : part (evalP (p+q)) = fun x => part (evalP p) x + part (evalP q) x := by
      funext x;simp only [part,evalP,Polynomial.eval_add];ring
    rw [eq]
    exact add_law (smPart (polySm p)) (smPart (polySm q)) a b
  | monomial i a =>
    rcases Nat.even_or_odd i with h|h
    · obtain ⟨j,rfl⟩ := h
      have eq : part (evalP (Polynomial.monomial (j+j) a)) = fun x => a*x^(2*j) := by
        funext x;simp only [part,evalP,Polynomial.eval_monomial,← two_mul,
          (even_two_mul j).neg_pow];ring
      rw [eq];exact power_law hn j a
    · have eq : part (evalP (Polynomial.monomial i a)) = fun x => 0*x^(2*0:ℕ) := by
        funext x;simp [part,evalP,h.neg_pow]
      rw [eq];exact power_law hn 0 0

/-- Step 2. Integrate the approximants to the highest derivative
back from zero, then take their even parts. Reflection commutes with
this construction (with a minus sign at each differentiation). -/
theorem law (hn : 2 ≤ n) (h : Sm m) (ev : ∀ x, m (-x) = m x) : Law n m := by
  unfold Law
  funext r
  let R := |r|
  have rp : 0 ≤ R := abs_nonneg _
  obtain ⟨p,hp⟩ := approximate h rp (N n+2)
  let F (j : ℕ) := part (evalP (p j))
  have u : ∀ j, Sm (F j) := fun j => smPart (polySm _)
  have lim : Jets R (N n+2) F m := by
    have eq : part m = m := by funext x;rw [part,ev];ring
    have a : Jets R (N n+2) F (part m) :=
      scale (plus hp (Jet.flip hp) (fun j => polySm _) h
        (fun j => (polySm _).comp contDiff_id.neg) (h.comp contDiff_id.neg)) (1/2)
    rwa [eq] at a
  have al := jA n lim u h
  have ls := jL (k := 2) n (by rw [Nat.add_comm];exact lim) u h rp
  have l := point (val (down (down ls))) r le_rfl
  have b := jL (k := 0) n (by rw [Nat.zero_add];exact al)
    (fun j => smA n (u j)) (smA n h) rp
  have g := point (val b) r le_rfl
  apply tendsto_nhds_unique l
  exact g.congr' (Eventually.of_forall fun j => congrFun (show deriv (deriv (L n (F j))) = L n (A n (F j)) from poly hn (p j)).symm r)
end
end Arche.Lessons.Astra.AnaPdeHeatAndGrids1.Extension

