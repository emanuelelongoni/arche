import Arche.Lessons.Astra.FldParametersLMissingAlgebra1.Action
import Arche.Lessons.RiemannSurfaces.PuncturesUnique

noncomputable section
namespace Arche.Lessons.Astra.FldParametersLMissingAlgebra1.Extend
open Filter Set Arche.Lessons.RiemannSurfaces.Shared Arche.Lessons.RiemannSurfaces.Functions
open Arche.Lessons.RiemannSurfaces.PuncturesUnique
open scoped Topology Manifold ContDiff
set_option linter.unusedSectionVars false

variable {X E : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) ω X]
  [T2Space X] [ConnectedSpace X] [CompactSpace X] [Infinite X] [TopologicalSpace E]
  {S : Set (OnePoint ℂ)} {p : E → ↥Sᶜ} {ι : E → X} {f : X → OnePoint ℂ}
  (h : Filled p ι f) (fin : ∀ y, Finite (p ⁻¹' {y}))

include h fin in
lemma cof : Tendsto (toC ∘ f) cofinite cofinite := by
  apply Tendsto.cofinite_of_finite_preimage_singleton
  intro z
  refine ((h.fibre fin (z : OnePoint ℂ)).union (h.fibre fin OnePoint.infty)).subset ?_
  intro x hx
  by_cases e : f x = OnePoint.infty
  · exact .inr e
  · change toC (f x) = z at hx
    exact .inl ((coe_toC e).symm.trans (congrArg (fun w : ℂ => (w : OnePoint ℂ)) hx))

include h in
lemma twisted (d : deck p) : Filled p (ι ∘ d.val) f where
  emb := h.emb.comp d.val.isOpenEmbedding
  cofinite := by
    rw [Set.range_comp, d.val.surjective.range_eq, Set.image_univ]
    exact h.cofinite
  holo := h.holo
  agrees e := (h.agrees (d • e)).trans (congrArg Subtype.val (deck.proj_smul d e))

include h fin in
lemma lifted :
    ∃ φ : deck p → X ≃ₜ X, (∀ d, Holo (φ d)) ∧ (∀ d e, φ d (ι e) = ι (d • e)) ∧
      (∀ d x, f (φ d x) = f x) ∧ (∀ x, φ 1 x = x) ∧
      ∀ a b x, φ (a*b) x = φ a (φ b x) := by
  choose φ good using fun d => (Arche.Lessons.RiemannSurfaces.PuncturesUnique.unique
    fin h (twisted h d)).1.exists
  have restrict (d : deck p) (e : E) : φ d (ι e) = ι (d • e) := (good d).2.2 e
  refine ⟨φ,fun d => (good d).1,restrict,?_,?_,?_⟩
  · intro d
    exact congrFun ((Arche.Lessons.RiemannSurfaces.PuncturesUnique.unique fin h
      (twisted h d)).2 (φ d) (restrict d))
  · exact congrFun ((Arche.Lessons.RiemannSurfaces.PuncturesUnique.dense h.cofinite).equalizer
      (φ 1).continuous continuous_id (by funext e;simp [restrict]))
  · intro a b
    exact congrFun ((Arche.Lessons.RiemannSurfaces.PuncturesUnique.dense h.cofinite).equalizer
      (φ (a*b)).continuous ((φ a).continuous.comp (φ b).continuous)
      (by funext e;simp [restrict,mul_smul]))

theorem certificate
    (sep : ∀ x y : X, x ≠ y → ∃ g : X → OnePoint ℂ, Holo g ∧ g x ≠ g y) :
    letI := (Shared.pull (toC ∘ f) (mero_toC h.holo) (cof h fin)).toAlgebra
    ∃ ρ : deck p →* Gal(Shared.M X / RatFunc ℂ), Function.Injective ρ := by
  obtain ⟨φ,hol,restrict,comm,h1,hm⟩ := lifted h fin
  let : MulAction (deck p) X := {smul := fun d x => φ d x, one_smul := h1, mul_smul := hm}
  have : FaithfulSMul (deck p) X := by
    constructor
    intro a b he
    apply Subtype.ext
    apply Homeomorph.ext
    intro e
    apply h.emb.injective
    exact (restrict a e).symm.trans ((he (ι e)).trans (restrict b e))
  exact Action.certificate (deck p) f h.holo (cof h fin) hol comm sep

end Arche.Lessons.Astra.FldParametersLMissingAlgebra1.Extend
