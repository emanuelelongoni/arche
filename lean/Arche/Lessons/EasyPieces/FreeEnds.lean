import Mathlib

/-! Certificate of `x.ana.ends.free-ends.solution`. Written in River Pilot, set up with DeepSeek V4.1 Flash (the run does not record its model); read against the text by two Opus 5.6 sessions. -/

namespace Arche.Lessons.EasyPieces.FreeEnds

open Set MeasureTheory
open scoped Interval ContDiff Topology

namespace Exercise17

/-- `u` solves the Neumann problem `-u'' = f` on `[0,1]` with `u'(0) = u'(1) = 0`.
All derivatives are one-sided at the endpoints via `derivWithin _ (Icc 0 1)`. -/
def NeumannSolution (f u : ℝ → ℝ) : Prop :=
  ContDiffOn ℝ 2 u (Icc (0 : ℝ) 1) ∧
  (∀ x ∈ Icc (0 : ℝ) 1,
    -derivWithin (derivWithin u (Icc (0 : ℝ) 1)) (Icc (0 : ℝ) 1) x = f x) ∧
  derivWithin u (Icc (0 : ℝ) 1) 0 = 0 ∧
  derivWithin u (Icc (0 : ℝ) 1) 1 = 0

/-- (a) Existence of a Neumann solution is equivalent to vanishing total integral. -/
lemma solvable_iff_integral_zero (f : ℝ → ℝ) (hf : ContinuousOn f (Icc (0 : ℝ) 1)) :
    (∃ u, NeumannSolution f u) ↔ ∫ x in (0 : ℝ)..1, f x = 0 := by
  constructor
  · rintro ⟨u, hcd, heq, h0, h1⟩
    have hg : ContDiffOn ℝ 1 (derivWithin u (Icc (0 : ℝ) 1)) (Icc (0 : ℝ) 1) :=
      hcd.derivWithin (m := 1) uniqueDiffOn_Icc_zero_one (by norm_num)
    have hFTOC :
        ∫ x in (0 : ℝ)..1,
            derivWithin (derivWithin u (Icc (0 : ℝ) 1)) (Icc (0 : ℝ) 1) x =
          derivWithin u (Icc (0 : ℝ) 1) 1 - derivWithin u (Icc (0 : ℝ) 1) 0 :=
      intervalIntegral.integral_derivWithin_Icc_of_contDiffOn_Icc hg zero_le_one
    calc ∫ x in (0 : ℝ)..1, f x
        = ∫ x in (0 : ℝ)..1,
            -derivWithin (derivWithin u (Icc (0 : ℝ) 1)) (Icc (0 : ℝ) 1) x := by
          apply intervalIntegral.integral_congr
          intro x hx
          have hx' : x ∈ Icc (0 : ℝ) 1 := by
            simpa [Set.uIcc_of_le zero_le_one] using hx
          exact (heq x hx').symm
      _ = -∫ x in (0 : ℝ)..1,
            derivWithin (derivWithin u (Icc (0 : ℝ) 1)) (Icc (0 : ℝ) 1) x := by
          rw [intervalIntegral.integral_neg]
      _ = -(derivWithin u (Icc (0 : ℝ) 1) 1 -
            derivWithin u (Icc (0 : ℝ) 1) 0) := by
          rw [hFTOC]
      _ = 0 := by
          rw [h0, h1]
          norm_num
  · intro hInt
    let G : ℝ → ℝ := fun x => ∫ t in (0 : ℝ)..x, f t
    let u : ℝ → ℝ := fun x => -∫ t in (0 : ℝ)..x, G t
    have hGderiv : ∀ x ∈ Icc (0 : ℝ) 1,
        HasDerivWithinAt G (f x) (Icc (0 : ℝ) 1) x := by
      intro x hx
      have hsub : Icc (0 : ℝ) x ⊆ Icc (0 : ℝ) 1 := Set.Icc_subset_Icc le_rfl hx.2
      have hfint : IntervalIntegrable f volume 0 x :=
        (hf.mono hsub).intervalIntegrable_of_Icc hx.1
      have hmeas : StronglyMeasurableAtFilter f (𝓝[Icc (0 : ℝ) 1] x) volume :=
        hf.stronglyMeasurableAtFilter_nhdsWithin measurableSet_Icc x
      have hcont : ContinuousWithinAt f (Icc (0 : ℝ) 1) x := hf x hx
      haveI : Fact (x ∈ Icc (0 : ℝ) 1) := ⟨hx⟩
      change HasDerivWithinAt (fun y => ∫ t in (0 : ℝ)..y, f t) (f x)
        (Icc (0 : ℝ) 1) x
      exact intervalIntegral.integral_hasDerivWithinAt_right hfint hmeas hcont
    have hGderivWithin : ∀ x ∈ Icc (0 : ℝ) 1,
        derivWithin G (Icc (0 : ℝ) 1) x = f x := by
      intro x hx
      exact (hGderiv x hx).derivWithin (uniqueDiffOn_Icc_zero_one x hx)
    have hGcont : ContinuousOn G (Icc (0 : ℝ) 1) :=
      fun x hx => (hGderiv x hx).continuousWithinAt
    have hud : ∀ x ∈ Icc (0 : ℝ) 1,
        HasDerivWithinAt u (-G x) (Icc (0 : ℝ) 1) x := by
      intro x hx
      have hsub : Icc (0 : ℝ) x ⊆ Icc (0 : ℝ) 1 := Set.Icc_subset_Icc le_rfl hx.2
      have hGint : IntervalIntegrable G volume 0 x :=
        (hGcont.mono hsub).intervalIntegrable_of_Icc hx.1
      have hmeasG : StronglyMeasurableAtFilter G (𝓝[Icc (0 : ℝ) 1] x) volume :=
        hGcont.stronglyMeasurableAtFilter_nhdsWithin measurableSet_Icc x
      have hcontG : ContinuousWithinAt G (Icc (0 : ℝ) 1) x := hGcont x hx
      haveI : Fact (x ∈ Icc (0 : ℝ) 1) := ⟨hx⟩
      have hH : HasDerivWithinAt (fun y => ∫ t in (0 : ℝ)..y, G t) (G x)
          (Icc (0 : ℝ) 1) x :=
        intervalIntegral.integral_hasDerivWithinAt_right hGint hmeasG hcontG
      simpa [u, Pi.neg_def] using hH.neg
    have huDerivWithin : ∀ x ∈ Icc (0 : ℝ) 1,
        derivWithin u (Icc (0 : ℝ) 1) x = -G x := by
      intro x hx
      exact (hud x hx).derivWithin (uniqueDiffOn_Icc_zero_one x hx)
    have hud2 : ∀ x ∈ Icc (0 : ℝ) 1,
        HasDerivWithinAt (derivWithin u (Icc (0 : ℝ) 1)) (-f x)
          (Icc (0 : ℝ) 1) x := by
      intro x hx
      have h1 : HasDerivWithinAt (fun y => -G y) (-f x) (Icc (0 : ℝ) 1) x := by
        simpa [Pi.neg_def] using (hGderiv x hx).neg
      have hcongr : ∀ y ∈ Icc (0 : ℝ) 1,
          derivWithin u (Icc (0 : ℝ) 1) y = -G y := huDerivWithin
      exact h1.congr hcongr (hcongr x hx)
    have heq : ∀ x ∈ Icc (0 : ℝ) 1,
        -derivWithin (derivWithin u (Icc (0 : ℝ) 1)) (Icc (0 : ℝ) 1) x = f x := by
      intro x hx
      have h := (hud2 x hx).derivWithin (uniqueDiffOn_Icc_zero_one x hx)
      rw [h]
      simp
    have hb0 : derivWithin u (Icc (0 : ℝ) 1) 0 = 0 := by
      rw [huDerivWithin 0 (by simp)]
      simp [G]
    have hb1 : derivWithin u (Icc (0 : ℝ) 1) 1 = 0 := by
      rw [huDerivWithin 1 (by norm_num)]
      simp [G, hInt]
    have hC1 : ContDiffOn ℝ 1 (derivWithin u (Icc (0 : ℝ) 1)) (Icc (0 : ℝ) 1) := by
      rw [contDiffOn_one_iff_derivWithin uniqueDiffOn_Icc_zero_one]
      refine ⟨?_, ?_⟩
      · intro x hx
        exact (hud2 x hx).differentiableWithinAt
      · have hcontf : ContinuousOn (fun x => -f x) (Icc (0 : ℝ) 1) := hf.neg
        refine hcontf.congr ?_
        intro x hx
        exact (hud2 x hx).derivWithin (uniqueDiffOn_Icc_zero_one x hx)
    have hC2 : ContDiffOn ℝ 2 u (Icc (0 : ℝ) 1) := by
      have h2 : (2 : ℕ∞ω) = (1 : ℕ∞ω) + 1 := by norm_num
      rw [h2]
      exact (contDiffOn_succ_iff_derivWithin (n := 1) uniqueDiffOn_Icc_zero_one).2
        ⟨fun x hx => (hud x hx).differentiableWithinAt, by simp, hC1⟩
    exact ⟨u, hC2, heq, hb0, hb1⟩

/-- Adding a constant to a solution gives a solution. -/
lemma solution_add_const (f u : ℝ → ℝ) (hu : NeumannSolution f u) (c : ℝ) :
    NeumannSolution f (fun x => u x + c) := by
  rcases hu with ⟨hcd, heq, h0, h1⟩
  have hder : derivWithin (fun x => u x + c) (Icc (0 : ℝ) 1) =
      derivWithin u (Icc (0 : ℝ) 1) := by
    funext x
    exact derivWithin_add_const c
  refine ⟨?_, ?_, ?_, ?_⟩
  · simpa using hcd.add (contDiffOn_const (c := c))
  · intro x hx
    rw [hder]
    exact heq x hx
  · rw [hder, h0]
  · rw [hder, h1]

/-- Any two Neumann solutions differ by a constant on `[0,1]`. -/
lemma solution_unique_upto_const (f u v : ℝ → ℝ)
    (hu : NeumannSolution f u) (hv : NeumannSolution f v) :
    ∃ c : ℝ, ∀ x ∈ Icc (0 : ℝ) 1, v x = u x + c := by
  rcases hu with ⟨hucd, hueq, hu0, hu1⟩
  rcases hv with ⟨hvcd, hveq, hv0, hv1⟩
  have hdvC1 : ContDiffOn ℝ 1 (derivWithin v (Icc (0 : ℝ) 1)) (Icc (0 : ℝ) 1) :=
    hvcd.derivWithin (m := 1) uniqueDiffOn_Icc_zero_one (by norm_num)
  have hduC1 : ContDiffOn ℝ 1 (derivWithin u (Icc (0 : ℝ) 1)) (Icc (0 : ℝ) 1) :=
    hucd.derivWithin (m := 1) uniqueDiffOn_Icc_zero_one (by norm_num)
  have hdvDiff : DifferentiableOn ℝ (derivWithin v (Icc (0 : ℝ) 1)) (Icc (0 : ℝ) 1) :=
    hdvC1.differentiableOn one_ne_zero
  have hduDiff : DifferentiableOn ℝ (derivWithin u (Icc (0 : ℝ) 1)) (Icc (0 : ℝ) 1) :=
    hduC1.differentiableOn one_ne_zero
  have hvDiff : DifferentiableOn ℝ v (Icc (0 : ℝ) 1) :=
    hvcd.differentiableOn (by simp)
  have huDiff : DifferentiableOn ℝ u (Icc (0 : ℝ) 1) :=
    hucd.differentiableOn (by simp)
  -- first show that the two first derivatives agree on `[0,1]`
  have hderiv_eq : ∀ x ∈ Icc (0 : ℝ) 1,
      derivWithin v (Icc (0 : ℝ) 1) x = derivWithin u (Icc (0 : ℝ) 1) x := by
    let g : ℝ → ℝ := derivWithin v (Icc (0 : ℝ) 1) - derivWithin u (Icc (0 : ℝ) 1)
    have hgDiff : DifferentiableOn ℝ g (Icc (0 : ℝ) 1) := hdvDiff.sub hduDiff
    have hgZero : ∀ x ∈ Ico (0 : ℝ) 1, derivWithin g (Icc (0 : ℝ) 1) x = 0 := by
      intro x hx
      have hxs : x ∈ Icc (0 : ℝ) 1 := ⟨hx.1, hx.2.le⟩
      have hsub := derivWithin_sub (hdvDiff x hxs) (hduDiff x hxs)
      have hv2 : derivWithin (derivWithin v (Icc (0 : ℝ) 1)) (Icc (0 : ℝ) 1) x =
          -f x := by
        have := hveq x hxs
        linarith
      have hu2 : derivWithin (derivWithin u (Icc (0 : ℝ) 1)) (Icc (0 : ℝ) 1) x =
          -f x := by
        have := hueq x hxs
        linarith
      change derivWithin g (Icc (0 : ℝ) 1) x = 0
      rw [hsub]
      change derivWithin (derivWithin v (Icc (0 : ℝ) 1)) (Icc (0 : ℝ) 1) x -
          derivWithin (derivWithin u (Icc (0 : ℝ) 1)) (Icc (0 : ℝ) 1) x = 0
      rw [hv2, hu2]
      ring
    have hgConst := constant_of_derivWithin_zero hgDiff hgZero
    have hg0 : g 0 = 0 := by
      change derivWithin v (Icc (0 : ℝ) 1) 0 - derivWithin u (Icc (0 : ℝ) 1) 0 = 0
      rw [hv0, hu0]
      ring
    intro x hx
    have hxleg := hgConst x hx
    rw [hg0] at hxleg
    change derivWithin v (Icc (0 : ℝ) 1) x - derivWithin u (Icc (0 : ℝ) 1) x = 0 at hxleg
    linarith
  -- now the difference of the solutions has zero derivative, hence is constant
  let w : ℝ → ℝ := fun x => v x - u x
  have hwC2 : ContDiffOn ℝ 2 w (Icc (0 : ℝ) 1) := hvcd.sub hucd
  have hwDiff : DifferentiableOn ℝ w (Icc (0 : ℝ) 1) :=
    hwC2.differentiableOn (by simp)
  have hwZero : ∀ x ∈ Ico (0 : ℝ) 1, derivWithin w (Icc (0 : ℝ) 1) x = 0 := by
    intro x hx
    have hxs : x ∈ Icc (0 : ℝ) 1 := ⟨hx.1, hx.2.le⟩
    have hsub := derivWithin_sub (hvDiff x hxs) (huDiff x hxs)
    change derivWithin (v - u) (Icc (0 : ℝ) 1) x = 0
    rw [hsub]
    change derivWithin v (Icc (0 : ℝ) 1) x - derivWithin u (Icc (0 : ℝ) 1) x = 0
    rw [hderiv_eq x hxs]
    ring
  have hwConst := constant_of_derivWithin_zero hwDiff hwZero
  refine ⟨v 0 - u 0, ?_⟩
  intro x hx
  have hxw := hwConst x hx
  change w x = w 0 at hxw
  change v x = u x + (v 0 - u 0)
  simp only [w, Pi.sub_apply] at hxw
  linarith

/-- The zero function solves the homogeneous Neumann problem. -/
lemma zero_solution : NeumannSolution (fun _ : ℝ => 0) (fun _ : ℝ => 0) := by
  refine ⟨contDiffOn_const, ?_, ?_, ?_⟩
  · intro x _hx
    simp [derivWithin_const]
  · simp [derivWithin_const]
  · simp [derivWithin_const]

/-- The function `y = 1` solves the homogeneous Neumann problem. -/
lemma one_solution : NeumannSolution (fun _ : ℝ => 0) (fun _ : ℝ => 1) := by
  refine ⟨contDiffOn_const, ?_, ?_, ?_⟩
  · intro x _hx
    simp [derivWithin_const]
  · simp [derivWithin_const]
  · simp [derivWithin_const]

/-- The admissible solutions of `-u'' = 0` are the constants. -/
lemma homogeneous_solutions_const (u : ℝ → ℝ)
    (hu : NeumannSolution (fun _ : ℝ => 0) u) :
    ∀ x ∈ Icc (0 : ℝ) 1, u x = u 0 := by
  rcases solution_unique_upto_const (fun _ : ℝ => 0) (fun _ : ℝ => 0) u
      zero_solution hu with ⟨c, hc⟩
  intro x hx
  have hx' := hc x hx
  have h0' := hc 0 (by simp)
  simp only [Pi.zero_apply, zero_add] at hx' h0'
  linarith

/-- (b) If `f = 1` on `[0,1/2]` and a solution exists, then `∫_{1/2}^1 f = -1/2`. -/
lemma part_b_aux (f : ℝ → ℝ) (hf : ContinuousOn f (Icc (0 : ℝ) 1))
    (hfirst : ∀ x ∈ Icc (0 : ℝ) (1 / 2), f x = 1)
    (hsol : ∃ u, NeumannSolution f u) :
    ∫ x in (1 / 2 : ℝ)..1, f x = -(1 / 2 : ℝ) := by
  have htot : ∫ x in (0 : ℝ)..1, f x = 0 :=
    (solvable_iff_integral_zero f hf).mp hsol
  have hfi1 : IntervalIntegrable f volume 0 (1 / 2 : ℝ) :=
    (hf.mono (Set.Icc_subset_Icc le_rfl (by norm_num))).intervalIntegrable_of_Icc (by norm_num)
  have hfi2 : IntervalIntegrable f volume (1 / 2 : ℝ) 1 :=
    (hf.mono (Set.Icc_subset_Icc (by norm_num) le_rfl)).intervalIntegrable_of_Icc (by norm_num)
  have hadd := intervalIntegral.integral_add_adjacent_intervals hfi1 hfi2
  have hleft : ∫ x in (0 : ℝ)..(1 / 2 : ℝ), f x = 1 / 2 := by
    calc ∫ x in (0 : ℝ)..(1 / 2 : ℝ), f x
        = ∫ x in (0 : ℝ)..(1 / 2 : ℝ), (1 : ℝ) := by
          apply intervalIntegral.integral_congr
          intro x hx
          have hx' : x ∈ Icc (0 : ℝ) (1 / 2) := by
            simpa [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1 / 2)] using hx
          exact hfirst x hx'
      _ = 1 / 2 := by
          rw [intervalIntegral.integral_const]
          norm_num
  rw [hleft, htot] at hadd
  linarith

theorem main (f : ℝ → ℝ) (hf : ContinuousOn f (Icc (0 : ℝ) 1)) :
    -- (a) existence, uniqueness up to a constant, and constant shifts
    (((∃ u, NeumannSolution f u) ↔ ∫ x in (0 : ℝ)..1, f x = 0) ∧
     (∀ u v, NeumannSolution f u → NeumannSolution f v →
        ∃ c : ℝ, ∀ x ∈ Icc (0 : ℝ) 1, v x = u x + c) ∧
     (∀ u, NeumannSolution f u → ∀ c : ℝ,
        NeumannSolution f (fun x => u x + c))) ∧
    -- (b) the second-half integral is -1/2
    ((∀ x ∈ Icc (0 : ℝ) (1 / 2), f x = 1) →
       (∃ u, NeumannSolution f u) →
       ∫ x in (1 / 2 : ℝ)..1, f x = -(1 / 2 : ℝ)) ∧
    -- (c) equilibrium interpretation: zero endpoint slopes (frictionless rings), zero
    -- total sideways force for equilibrium, and translation along the rails
    ((∀ u, NeumannSolution f u →
        derivWithin u (Icc (0 : ℝ) 1) 0 = 0 ∧
        derivWithin u (Icc (0 : ℝ) 1) 1 = 0) ∧
     ((∃ u, NeumannSolution f u) ↔ ∫ x in (0 : ℝ)..1, f x = 0) ∧
     (∀ u v, NeumannSolution f u → NeumannSolution f v →
        ∃ c : ℝ, ∀ x ∈ Icc (0 : ℝ) 1, v x = u x + c)) ∧
    -- Step 1: homogeneous solutions of `-u'' = 0` are the constants, and `y = 1`
    ((∀ u, NeumannSolution (fun _ : ℝ => 0) u →
        ∀ x ∈ Icc (0 : ℝ) 1, u x = u 0) ∧
     NeumannSolution (fun _ : ℝ => 0) (fun _ : ℝ => 1)) := by
  have hex := solvable_iff_integral_zero f hf
  refine ⟨⟨hex, ?_, ?_⟩, ?_, ?_, ?_⟩
  · intro u v hu hv
    exact solution_unique_upto_const f u v hu hv
  · intro u hu c
    exact solution_add_const f u hu c
  · intro hfirst hsol
    exact part_b_aux f hf hfirst hsol
  · refine ⟨?_, hex, ?_⟩
    · intro u hu
      exact ⟨hu.2.2.1, hu.2.2.2⟩
    · intro u v hu hv
      exact solution_unique_upto_const f u v hu hv
  · exact ⟨homogeneous_solutions_const, one_solution⟩

end Exercise17

end Arche.Lessons.EasyPieces.FreeEnds
