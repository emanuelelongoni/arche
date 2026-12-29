import Mathlib
import Arche.Lessons.Next.N12Walks.GraphWalk

/-! Transport of the full walk law and construction of two independent copies on a product space. -/

noncomputable section
namespace Arche.Lessons.Astra.ProbWalksChanceAndNets2.Shared

open MeasureTheory ProbabilityTheory Filter Set
open scoped Classical ENNReal
open Arche.Lessons.Next.N12Walks.GraphWalk
open Arche.Lessons.Astra
open Arche.Lessons.Astra.ProbWalksChanceAndNets2


variable {S : Type} {G : SimpleGraph S} [LF G] {a : S}
  {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} {X : ℕ → Ω → S}

theorem transport {T : Type} [MeasurableSpace T] {ν : Measure T} [IsProbabilityMeasure ν]
    {f : T → Ω} (hf : MeasurePreserving f ν μ) (hx : IsWalk G a μ X) :
    IsWalk G a ν (fun n t => X n (f t)) := by
  refine ⟨inferInstance,fun n v => hf.measurable (hx.meas n v),
    hf.quasiMeasurePreserving.ae hx.start,?_⟩
  intro n x y hy
  have p := hx.meas_pre x n
  have k := p.inter (hx.meas (n+1) y)
  exact (hf.measureReal_preimage k.nullMeasurableSet).trans
    ((hx.step n x y hy).trans (congrArg (· / (deg G (x n) : ℝ))
      (hf.measureReal_preimage p.nullMeasurableSet).symm))

theorem copies [Countable S] [MeasurableSpace S] (hx : IsWalk G a μ X) :
    ∃ (T : Type) (_ : MeasurableSpace T) (ν : Measure T) (U W : ℕ → T → S),
      IsWalk G a ν U ∧ IsWalk G a ν W ∧
      IndepFun (fun ω n => U n ω) (fun ω n => W n ω) ν := by
  have := hx.prob
  have h : Measurable (fun ω n => X n ω) :=
    Measurable.of_eval fun n => measurable_to_countable' (hx.meas n)
  exact ⟨Ω × Ω,_,μ.prod μ,(fun n ω => X n ω.1),(fun n ω => X n ω.2),
    transport measurePreserving_fst hx,transport measurePreserving_snd hx,indepFun_prod h h⟩

theorem pair_exists [Countable S] [MeasurableSpace S] (pos : ∀ a, 0 < deg G a) (a : S) :
    ∃ (T : Type) (_ : MeasurableSpace T) (ν : Measure T) (U W : ℕ → T → S),
      IsWalk G a ν U ∧ IsWalk G a ν W ∧
      IndepFun (fun ω n => U n ω) (fun ω n => W n ω) ν := by
  obtain ⟨m,P,h⟩ := exists_walk G pos a
  exact copies h

end Arche.Lessons.Astra.ProbWalksChanceAndNets2.Shared
