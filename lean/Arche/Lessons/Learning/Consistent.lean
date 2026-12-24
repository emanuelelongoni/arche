import Arche.Lessons.Learning.EpsilonNet

/-! In a class of finite dimension agreement with the examples is enough:
`prob.learning.consistent`. The values `1` and `0` are `true` and `false`. -/

noncomputable section
open MeasureTheory ProbabilityTheory Finset Real
namespace Arche.Lessons.Learning.Consistent
open Shatter SharedB EpsilonNet

variable {X : Type*}

/-- The set where the hypothesis `h` is wrong. -/
def wrong (f h : X → Bool) : Set X := {x | h x ≠ f x}

/-- The class of all sets of errors. -/
def errors (H : Set (X → Bool)) (f : X → Bool) : Set (Set X) := wrong f '' H

/-- The trace of `wrong f h` is the symmetric difference of the trace of `{h = 1}` and `U`. -/
lemma trace_wrong (f h : X → Bool) (S : Set X) :
    wrong f h ∩ S = symmDiff ({x | h x = true} ∩ S) ({x | f x = true} ∩ S) := by
  ext x
  simp only [wrong, Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_symmDiff]
  cases h x <;> cases f x <;> simp

/-- Step 1. The sets of errors shatter the same finite sets as the hypotheses. -/
lemma shatters_iff (H : Set (X → Bool)) (f : X → Bool) (S : Finset X) :
    Shatters (errors H f) S ↔ Shatters (setsOf H) S := by
  set U : Set X := {x | f x = true} ∩ S
  have inside (B : Set X) (hB : B ⊆ S) : symmDiff B U ⊆ S := by
    intro x hx
    rcases (Set.mem_symmDiff ..).1 hx with h | h
    exacts [hB h.1, h.1.2]
  constructor
  · intro sh B hB
    obtain ⟨_, ⟨h, hh, rfl⟩, e⟩ := sh (symmDiff B U) (inside B hB)
    refine ⟨_, ⟨h, hh, rfl⟩, ?_⟩
    rw [trace_wrong] at e
    exact symmDiff_left_injective U e
  · intro sh B hB
    obtain ⟨_, ⟨h, hh, rfl⟩, e⟩ := sh (symmDiff B U) (inside B hB)
    refine ⟨_, ⟨h, hh, rfl⟩, ?_⟩
    rw [trace_wrong, e, symmDiff_symmDiff_cancel_right]

lemma dimEq_errors {H : Set (X → Bool)} (f : X → Bool) {d : ℕ} (h : DimEq (setsOf H) d) :
    DimEq (errors H f) d := by
  simpa only [DimEq, DimLE, shatters_iff] using h

/-- `prob.learning.consistent.proof`. With a probability of at least `1 - δ` each hypothesis that
fits the examples is wrong only on a set of a probability below `ε`. -/
theorem consistent [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ]
    (H : Set (X → Bool)) (_hne : H.Nonempty) (hc : H.Countable) (hm : ∀ h ∈ H, Measurable h)
    (d : ℕ) (hH : DimEq (setsOf H) d) (hd : 1 ≤ d) (f : X → Bool) (hf : Measurable f)
    (ε δ : ℝ) (hε : 0 < ε) (h1 : ε < 1) (hδ : 0 < δ) (_hδ' : δ < 1) (m : ℕ)
    (m1 : 4 / ε * logb 2 (2 / δ) ≤ m) (m2 : 8 * d / ε * logb 2 (13 / ε) ≤ m) :
    MeasurableSet {x : Fin m → X | ∀ h ∈ H, (∀ i, h (x i) = f (x i)) → μ.real {y | h y ≠ f y} < ε} ∧
    1 - δ ≤ (sample μ m).real
      {x | ∀ h ∈ H, (∀ i, h (x i) = f (x i)) → μ.real {y | h y ≠ f y} < ε} := by
  have hmD : ∀ A ∈ errors H f, MeasurableSet A := by
    rintro _ ⟨h, hh, rfl⟩
    exact (measurableSet_eq_fun (hm h hh) hf).compl
  have hcD : (errors H f).Countable := hc.image _
  have net := part_b μ hcD hmD ε δ hε h1 hδ d (dimEq_errors f hH) hd m1 m2
  have ms := measurable_miss (m := m) μ hcD hmD ε
  -- Step 2: the opposite event is that some large set of errors is missed
  have e : {x : Fin m → X | ∀ h ∈ H, (∀ i, h (x i) = f (x i)) → μ.real {y | h y ≠ f y} < ε} =
      {x | Miss μ (errors H f) ε x}ᶜ := by
    ext x
    constructor
    · rintro hx ⟨_, ⟨h, hh, rfl⟩, big, none⟩
      exact absurd (hx h hh fun i => not_not.1 (none i)) (not_lt.2 big)
    · intro hx h hh fit
      by_contra big
      exact hx ⟨_, ⟨h, hh, rfl⟩, not_lt.1 big, fun i => not_not.2 (fit i)⟩
  rw [e]
  refine ⟨ms.compl, ?_⟩
  rw [measureReal_compl ms, probReal_univ]
  linarith

end Arche.Lessons.Learning.Consistent
