import Arche.Lessons.Manifolds.Commuting

/-! Compositions of the flows of fields that commute near a point of a vector space: the times are
independent parameters. Used for `geo.manifolds.frobenius.proof`, step 4. -/

set_option linter.unusedSectionVars false
noncomputable section
open Set Filter Function VectorField TauCeti
open scoped Manifold ContDiff Topology
open Arche.Lessons.Manifolds.ChartFields Arche.Lessons.Manifolds.Commuting
namespace Arche.Lessons.Manifolds.FlowCoordinates

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {k : ℕ}

/-- A smooth field on the vector space `F`, seen as a field on a manifold. -/
abbrev fld (X : F → F) : (x : F) → TangentSpace 𝓘(ℝ, F) x := X

/-- The composition of the flows with the indices in `l`, at the times `θ`. -/
def run (X : Fin k → F → F) : List (Fin k) → (Fin k → ℝ) → F → F
  | [], _, y => y
  | i :: l, θ, y => flowOf (I := 𝓘(ℝ, F)) (fld (X i)) (θ i) (run X l θ y)

variable {X : Fin k → F → F}

lemma sm (hX : ∀ i, ContDiff ℝ ∞ (X i)) (i : Fin k) : Smooth 𝓘(ℝ, F) (fld (X i)) := fun _ =>
  contMDiffAt_vectorSpace_iff_contDiffAt.2 (hX i).contDiffAt

lemma run_zero (l : List (Fin k)) (y : F) : run X l 0 y = y := by
  induction l with
  | nil => rfl
  | cons i l ih => change flowOf _ 0 (run X l 0 y) = y; rw [ih, flowOf_zero]

/-- Near time zero the composition is smooth. -/
lemma run_smooth (hX : ∀ i, ContDiff ℝ ∞ (X i)) (l : List (Fin k)) (y₀ : F) :
    ∀ᶠ w : (Fin k → ℝ) × F in 𝓝 (0, y₀), ContDiffAt ℝ ∞ (fun w => run X l w.1 w.2) w := by
  induction l with
  | nil => exact Eventually.of_forall fun w => contDiffAt_snd
  | cons i l ih =>
    have c : ContinuousAt (fun w : (Fin k → ℝ) × F => (w.1 i, run X l w.1 w.2)) (0, y₀) :=
      ((continuous_apply i).comp continuous_fst).continuousAt.prodMk
        ih.self_of_nhds.continuousAt
    have hd : ∀ᶠ w : (Fin k → ℝ) × F in 𝓝 (0, y₀),
        (w.1 i, run X l w.1 w.2) ∈ flowDomain (I := 𝓘(ℝ, F)) (fld (X i)) :=
      c.preimage_mem_nhds ((isOpen_flowDomain (sm hX i).one).mem_nhds
        (mem_flowDomain_zero ((sm hX i).one _)))
    filter_upwards [ih, hd] with w h1 h2
    have h3 : ContDiffAt ℝ ∞ (fun w : (Fin k → ℝ) × F => w.1 i) w :=
      by fun_prop
    have h4 := ContMDiffAt.comp w (g := fun p : ℝ × F => flowOf (I := 𝓘(ℝ, F)) (fld (X i)) p.1 p.2)
      (flow_smooth (sm hX i) h2) (h3.contMDiffAt.prodMk h1.contMDiffAt)
    exact h4.contDiffAt

/-- Near time zero the composition stays in a given neighbourhood. -/
lemma run_mem (hX : ∀ i, ContDiff ℝ ∞ (X i)) (l : List (Fin k)) (y₀ : F) {W : Set F}
    (hW : W ∈ 𝓝 y₀) : ∀ᶠ w : (Fin k → ℝ) × F in 𝓝 (0, y₀), run X l w.1 w.2 ∈ W :=
  (run_smooth hX l y₀).self_of_nhds.continuousAt.preimage_mem_nhds (by simpa only [run_zero])

/-- The composition does not depend on the times that do not occur. -/
lemma run_update (l : List (Fin k)) {i : Fin k} (hi : i ∉ l) (θ : Fin k → ℝ) (a : ℝ) (y : F) :
    run X l (update θ i a) y = run X l θ y := by
  induction l with
  | nil => rfl
  | cons j l ih =>
    rw [List.mem_cons, not_or] at hi
    change flowOf _ (update θ i a j) (run X l (update θ i a) y) = flowOf _ (θ j) (run X l θ y)
    rw [ih hi.2, update_of_ne (Ne.symm hi.1)]

/-- The order of the flows does not matter for small times, so each flow may be written first. -/
lemma run_first (hX : ∀ i, ContDiff ℝ ∞ (X i)) (y₀ : F)
    (hb : ∀ i j, ∀ᶠ u in 𝓝 y₀, lieBracket ℝ (X i) (X j) u = 0) (l : List (Fin k)) (i : Fin k)
    (hi : i ∈ l) : ∀ᶠ w : (Fin k → ℝ) × F in 𝓝 (0, y₀),
      run X l w.1 w.2 =
        flowOf (I := 𝓘(ℝ, F)) (fld (X i)) (w.1 i) (run X (l.erase i) w.1 w.2) := by
  induction l with
  | nil => simp at hi
  | cons j l ih =>
    by_cases hij : j = i
    · subst hij; rw [List.erase_cons_head]; exact Eventually.of_forall fun w => rfl
    · have hil : i ∈ l := (List.mem_cons.1 hi).resolve_left (Ne.symm hij)
      rw [List.erase_cons_tail (by simpa using hij)]
      have hb' : ∀ᶠ u in 𝓝 y₀, mlieBracket 𝓘(ℝ, F) (fld (X j)) (fld (X i)) u = 0 := by
        filter_upwards [hb j i] with u hu
        rw [← mlieBracketWithin_univ, mlieBracketWithin_eq_lieBracketWithin]
        exact (congrFun lieBracketWithin_univ u).trans hu
      obtain ⟨W, hW, ε, hε, H⟩ := commute_near (sm hX j) (sm hX i) y₀ hb'
      have small : ∀ a, ∀ᶠ w : (Fin k → ℝ) × F in 𝓝 (0, y₀), w.1 a ∈ Ioo (-ε) ε := fun a =>
        ((continuous_apply a).comp continuous_fst).continuousAt.preimage_mem_nhds
          (isOpen_Ioo.mem_nhds (by constructor <;> simp [hε]))
      filter_upwards [ih hil, run_mem hX (l.erase i) y₀ hW, small i, small j] with w h1 h2 h3 h4
      change flowOf _ (w.1 j) (run X l w.1 w.2) = flowOf _ (w.1 i) (flowOf _ (w.1 j) _)
      rw [h1]
      exact (H _ h2 _ h3 _ h4).2.2

/-- The derivative of the composition in the direction of the `i`-th time is the `i`-th field. -/
lemma run_deriv (hX : ∀ i, ContDiff ℝ ∞ (X i)) (y₀ : F)
    (hb : ∀ i j, ∀ᶠ u in 𝓝 y₀, lieBracket ℝ (X i) (X j) u = 0) (l : List (Fin k)) (hl : l.Nodup)
    (i : Fin k) (hi : i ∈ l) : ∀ᶠ w : (Fin k → ℝ) × F in 𝓝 (0, y₀),
      fderiv ℝ (fun w : (Fin k → ℝ) × F => run X l w.1 w.2) w (Pi.single i 1, 0) =
        X i (run X l w.1 w.2) := by
  have hd : ∀ᶠ w : (Fin k → ℝ) × F in 𝓝 (0, y₀),
      (w.1 i, run X (l.erase i) w.1 w.2) ∈ flowDomain (I := 𝓘(ℝ, F)) (fld (X i)) := by
    have c : ContinuousAt (fun w : (Fin k → ℝ) × F => (w.1 i, run X (l.erase i) w.1 w.2))
        (0, y₀) := ((continuous_apply i).comp continuous_fst).continuousAt.prodMk
          (run_smooth hX _ y₀).self_of_nhds.continuousAt
    exact c.preimage_mem_nhds ((isOpen_flowDomain (sm hX i).one).mem_nhds
      (mem_flowDomain_zero ((sm hX i).one _)))
  filter_upwards [(run_first hX y₀ hb l i hi).eventually_nhds, run_smooth hX l y₀, hd]
    with w h1 h2 h3
  -- move only the `i`-th time
  have hc : HasDerivAt (fun a : ℝ => (update w.1 i a, w.2)) (Pi.single i 1, (0 : F)) (w.1 i) :=
    (hasDerivAt_pi.2 fun j => by
      rcases eq_or_ne j i with rfl | h
      · simpa using hasDerivAt_id' (w.1 j)
      · simpa [h] using hasDerivAt_const (w.1 i) (w.1 j)).prodMk (hasDerivAt_const _ _)
  have hw : (update w.1 i (w.1 i), w.2) = w := by rw [update_eq_self]
  have e1 := HasFDerivAt.comp_hasDerivAt (w.1 i)
    (by rw [hw]; exact (h2.differentiableAt (by simp)).hasFDerivAt) hc
  have ht : Tendsto (fun a : ℝ => (update w.1 i a, w.2)) (𝓝 (w.1 i)) (𝓝 w) := by
    have := hc.continuousAt.tendsto; rwa [hw] at this
  have e2 : HasDerivAt (fun a : ℝ => flowOf (I := 𝓘(ℝ, F)) (fld (X i)) a
      (run X (l.erase i) w.1 w.2)) (X i (run X l w.1 w.2)) (w.1 i) := by
    rw [h1.self_of_nhds]
    have h : HasFDerivAt (fun a : ℝ => flowOf (I := 𝓘(ℝ, F)) (fld (X i)) a
        (run X (l.erase i) w.1 w.2)) ((1 : ℝ →L[ℝ] ℝ).smulRight (X i (flowOf (I := 𝓘(ℝ, F))
          (fld (X i)) (w.1 i) (run X (l.erase i) w.1 w.2)))) (w.1 i) := hasMFDerivAt_iff_hasFDerivAt.1
      (isMIntegralCurveAt_flowOf (sm hX i).one h3).hasMFDerivAt
    exact h.hasDerivAt.congr_deriv (by simp)
  refine e1.unique (e2.congr_of_eventuallyEq ?_)
  filter_upwards [ht.eventually h1] with a ha
  change run X l (update w.1 i a) w.2 = _
  refine ha.trans ?_
  change flowOf _ (update w.1 i a i) (run X (l.erase i) (update w.1 i a) w.2) = _
  rw [run_update _ (List.Nodup.not_mem_erase hl), update_self]

end Arche.Lessons.Manifolds.FlowCoordinates
