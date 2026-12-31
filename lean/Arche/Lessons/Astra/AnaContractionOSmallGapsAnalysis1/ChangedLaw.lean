import Arche.Lessons.Astra.AnaContractionOSmallGapsAnalysis1.Operator

namespace Arche.Lessons.Astra.AnaContractionOSmallGapsAnalysis1.ChangedLaw
noncomputable section
open _root_.MeasureTheory Set Filter Topology Function Metric
open Arche.Lessons.Contractions.Gronwall
open Arche.Lessons.Astra.AnaContractionOSmallGapsAnalysis1.Shared
open Arche.Lessons.Astra.AnaContractionOSmallGapsAnalysis1.Flow
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {a c s t : ℝ} {b ω : WithTop ℝ} {U K : Set E} {F : ℝ × E → E} {p : E}
  {x y : ℝ → E} {S : Set ℝ}

/-- Part (a) works on an arbitrary state set, with a Lipschitz bound only
for F. In part (b), matrices act as real endomorphisms in operator norm. -/
theorem changedLaw :
    (∀ (a c : ℝ) (U : Set E) (F G : ℝ × E → E) (L ε : ℝ), 0 ≤ L → 0 ≤ ε →
      ContinuousOn F (Icc a c ×ˢ U) → ContinuousOn G (Icc a c ×ˢ U) →
      (∀ s ∈ Icc a c, ∀ u ∈ U, ∀ v ∈ U, ‖F (s,u) - F (s,v)‖ ≤ L * ‖u-v‖) →
      (∀ s ∈ Icc a c, ∀ u ∈ U, ‖F (s,u) - G (s,u)‖ ≤ ε) →
      ∀ x y, Solves F U (Icc a c) x → Solves G U (Icc a c) y →
      ∀ t ∈ Icc a c, ‖x t-y t‖ ≤ (‖x a-y a‖+ε*(t-a))*Real.exp (L*(t-a))) ∧
    (∀ M : E →L[ℝ] E, IsGreatest ((fun v => ‖M v‖) '' closedBall 0 1) ‖M‖) ∧
    ∀ a c : ℝ, a ≤ c → ∀ A : ℝ → E →L[ℝ] E, ContinuousOn A (Icc a c) →
      (∃ X, Fundamental A a c X ∧ ∀ Y, Fundamental A a c Y → EqOn Y X (Icc a c)) ∧
      (∀ (B : ℝ → E →L[ℝ] E) (Λ ε : ℝ), ContinuousOn B (Icc a c) →
        (∀ t ∈ Icc a c, ‖A t‖ ≤ Λ) → (∀ t ∈ Icc a c, ‖A t - B t‖ ≤ ε) →
        ∀ X Y, Fundamental A a c X → Fundamental B a c Y →
        ‖X c - Y c‖ ≤ ε * (c-a) * Real.exp ((2*Λ+ε)*(c-a))) ∧
      (∀ η > 0, ∃ δ > 0, ∀ B : ℝ → E →L[ℝ] E, ContinuousOn B (Icc a c) →
        (∀ t ∈ Icc a c, ‖A t - B t‖ ≤ δ) → ∀ X Y,
        Fundamental A a c X → Fundamental B a c Y → ‖X c - Y c‖ < η) := by
  refine ⟨?_,Flow.largest,?_⟩
  · intro a c U F G L ε hl he cf cg lip ch x y hx hy t ht
    exact Perturb.estimate hl he cf cg lip ch hx hy ht
  intro a c ac A ca
  obtain ⟨X,hx⟩ := Flow.existsFlow ac ca
  exact ⟨⟨X,hx,fun _ hy => Operator.unique ca hx hy⟩,
    fun _ _ _ cb bl be _ _ h k => Operator.bound ac ca cb bl be h k,
    fun _ pos => Operator.continuity ac ca pos⟩
end
end Arche.Lessons.Astra.AnaContractionOSmallGapsAnalysis1.ChangedLaw

