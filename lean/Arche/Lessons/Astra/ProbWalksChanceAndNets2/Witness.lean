import Arche.Lessons.Astra.ProbWalksChanceAndNets2.Comparison
import Arche.Lessons.Astra.ProbWalksChanceAndNets1.Comb

/-! The comb violates the proposed implication, although the mean is infinite. The final clause gives the corrected positive result. -/

noncomputable section
namespace Arche.Lessons.Astra.ProbWalksChanceAndNets2.Witness

open MeasureTheory ProbabilityTheory Filter Set
open scoped Classical ENNReal
open Arche.Lessons.Next.N12Walks.GraphWalk
open Arche.Lessons.Astra
open Arche.Lessons.Astra.ProbWalksChanceAndNets2 Arche.Lessons.Astra.ProbWalksChanceAndNets2.Shared


open ProbWalksChanceAndNets1 ProbWalksChanceAndNets1.Shared

theorem different : ¬ Comparison.alike comb := by
  intro h
  have d := ProbWalksChanceAndNets4.ProductWalk.regular (Comparison.iff_homogeneous.mp h)
    (0,0) (0,1)
  simp [degree] at d

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  {a : V} {X Y : ℕ → Ω → V}

theorem comes_home (hx : IsWalk comb a μ X) :
    (∀ᵐ ω ∂μ, ω ∈ returns X a) ∧ (∀ᵐ ω ∂μ, {n | X n ω = a}.Infinite) := by
  have h := (ProbWalksChanceAndNets1.Comb.certificate (μ := μ)).1 _ _ hx
  refine ⟨?_,h⟩
  filter_upwards [h] with ω inf
  obtain ⟨n,hn,ne⟩ := inf.exists_notMem_finite (finite_singleton 0)
  exact ⟨n,Nat.one_le_iff_ne_zero.mpr ne,hn⟩

theorem meetings (hx : IsWalk comb a μ X) (hy : IsWalk comb a μ Y)
    (ind : IndepFun (fun ω n => X n ω) (fun ω n => Y n ω) μ) :
    (∀ᵐ ω ∂μ, {n | X n ω = Y n ω}.Finite) ∧
    ¬ (∀ᵐ ω ∂μ, {n | X n ω = Y n ω}.Infinite) ∧
    (∫⁻ ω, ({n | X n ω = Y n ω}.encard : ℝ≥0∞) ∂μ) = ∞ := by
  have := hx.prob
  have h := ProbWalksChanceAndNets1.Comb.certificate (μ := μ)
  have f := h.2.1 a a X Y hx hy ind
  refine ⟨f,fun inf => ?_,h.2.2 _ _ _ hx hy ind⟩
  obtain ⟨ω,fin,i⟩ := (f.and inf).exists
  exact i fin

theorem realized (a : V) :
    ∃ (T : Type) (_ : MeasurableSpace T) (ν : Measure T) (U W : ℕ → T → V),
      IsWalk comb a ν U ∧ IsWalk comb a ν W ∧
      IndepFun (fun ω n => U n ω) (fun ω n => W n ω) ν ∧
      (∀ᵐ ω ∂ν, ω ∈ returns U a) ∧ ¬ (∀ᵐ ω ∂ν, {n | U n ω = W n ω}.Infinite) := by
  obtain ⟨T,m,ν,U,W,hu,hw,ind⟩ := pair_exists dpos a
  exact ⟨T,m,ν,U,W,hu,hw,ind,(comes_home hu).1,(meetings hu hw ind).2.1⟩

section
variable {S : Type*}
local instance : MeasurableSpace S := ⊤

/-- prob.walks.false-meet-again.witness. Realization, universal walk laws, and contrast with
graphs whose automorphisms act transitively. Time zero is counted in the mean. -/
theorem certificate :
    Infinite V ∧ comb.Connected ∧ LF comb ∧ ¬ Comparison.alike comb ∧
    (∀ v : V, deg comb v = if v.2 = 0 then 4 else 2) ∧
    (∀ v : V, ∃ (T : Type) (_ : MeasurableSpace T) (ν : Measure T) (U W : ℕ → T → V),
      IsWalk comb v ν U ∧ IsWalk comb v ν W ∧
      IndepFun (fun ω n => U n ω) (fun ω n => W n ω) ν ∧
      (∀ᵐ ω ∂ν, ω ∈ returns U v) ∧ ¬ (∀ᵐ ω ∂ν, {n | U n ω = W n ω}.Infinite)) ∧
    (∀ (v : V) (U : ℕ → Ω → V), IsWalk comb v μ U →
      (∀ᵐ ω ∂μ, ω ∈ returns U v) ∧ (∀ᵐ ω ∂μ, {n | U n ω = v}.Infinite)) ∧
    (∀ (v : V) (U W : ℕ → Ω → V), IsWalk comb v μ U → IsWalk comb v μ W →
      IndepFun (fun ω n => U n ω) (fun ω n => W n ω) μ →
      (∀ᵐ ω ∂μ, {n | U n ω = W n ω}.Finite) ∧
      ¬ (∀ᵐ ω ∂μ, {n | U n ω = W n ω}.Infinite) ∧
      (∫⁻ ω, ({n | U n ω = W n ω}.encard : ℝ≥0∞) ∂μ) = ∞) ∧
    (∀ [Infinite S] (G : SimpleGraph S) [LF G], G.Connected → Comparison.alike G →
      ∀ (v : S) (U W : ℕ → Ω → S), IsWalk G v μ U → IsWalk G v μ W →
      IndepFun (fun ω n => U n ω) (fun ω n => W n ω) μ →
      (∀ᵐ ω ∂μ, ω ∈ returns U v) → ∀ᵐ ω ∂μ, {n | U n ω = W n ω}.Infinite) :=
  ⟨inferInstance,Routes.conn,inferInstance,different,degree,realized,fun _ _ => comes_home,
    fun _ _ _ => meetings,by
      intro inst G lf conn h v U W hu hw ind recurs
      exact Comparison.positive conn h hu hw ind recurs⟩

end

end Arche.Lessons.Astra.ProbWalksChanceAndNets2.Witness
