import Arche.Lessons.Metrisation.Ultrafilters
import Mathlib.Topology.MetricSpace.Basic
import Mathlib.Topology.Sequences
import Mathlib.Tactic

/-! Sequences in the space of ultrafilters on the natural numbers. -/
namespace Arche.Lessons.Metrisation.NoLimits
open Set Topology Filter Ultrafilters

/-- Step 1. The function that is `true` on the terms with an odd index (counted from `0`) extends
to the whole space, and its values alternate along the sequence. -/
theorem noConvergence (n : ℕ → ℕ) (hn : Function.Injective n) (U : UF ℕ) :
    ¬ Tendsto (fun k => e (n k)) atTop (𝓝 U) := by
  classical
  intro lim
  let f : ℕ → Bool := fun m => decide (∃ k, n (2 * k + 1) = m)
  obtain ⟨g, hg, _⟩ := extension f
  have go : Tendsto (fun k => f (n k)) atTop (𝓝 (g U)) := by
    simpa only [Function.comp_def, hg] using (g.continuous.tendsto U).comp lim
  have ev : ∀ᶠ k in atTop, f (n k) = g U :=
    go.eventually ((isOpen_discrete {g U}).mem_nhds rfl)
  obtain ⟨N, hN⟩ := eventually_atTop.mp ev
  have odd : f (n (2 * N + 1)) = true := decide_eq_true ⟨N, rfl⟩
  have even : f (n (2 * N)) = false := decide_eq_false (by
    rintro ⟨k, hk⟩
    have := hn hk
    omega)
  have := (hN (2 * N + 1) (by omega)).trans (hN (2 * N) (by omega)).symm
  rw [odd, even] at this
  exact Bool.noConfusion this

/-- No subsequence converges either. -/
theorem noSubsequence (n : ℕ → ℕ) (hn : Function.Injective n) (φ : ℕ → ℕ) (hφ : StrictMono φ)
    (U : UF ℕ) : ¬ Tendsto (fun k => e (n (φ k))) atTop (𝓝 U) :=
  noConvergence (n ∘ φ) (hn.comp hφ.injective) U

/-- In a compact space whose topology comes from a metric every sequence has a convergent
subsequence. -/
lemma subsequence {Y : Type*} [t : TopologicalSpace Y] [CompactSpace Y] (m : MetricSpace Y)
    (hm : m.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace = t) (s : ℕ → Y) :
    ∃ (a : Y) (φ : ℕ → ℕ), StrictMono φ ∧ Tendsto (fun k => s (φ k)) atTop (𝓝 a) := by
  subst hm
  exact CompactSpace.tendsto_subseq s

/-- Step 2. In a compact metric space the sequence `e 0, e 1, …` would have a convergent
subsequence. -/
theorem notMetric : ¬ ∃ m : MetricSpace (UF ℕ),
    m.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace =
      (inferInstance : TopologicalSpace (UF ℕ)) := by
  rintro ⟨m, hm⟩
  obtain ⟨U, φ, hφ, h⟩ := subsequence m hm (fun k => e k)
  exact noSubsequence id Function.injective_id φ hφ U h

/-- `x.top.metrisation.no-limits.solution`. No convergence, no convergent subsequence,
compactness, and no metric. -/
theorem noLimits :
    (∀ n : ℕ → ℕ, Function.Injective n →
      (¬ ∃ U : UF ℕ, Tendsto (fun k => e (n k)) atTop (𝓝 U)) ∧
      ¬ ∃ (φ : ℕ → ℕ) (U : UF ℕ), StrictMono φ ∧ Tendsto (fun k => e (n (φ k))) atTop (𝓝 U)) ∧
    CompactSpace (UF ℕ) ∧
    ¬ ∃ m : MetricSpace (UF ℕ), m.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace =
      (inferInstance : TopologicalSpace (UF ℕ)) :=
  ⟨fun n hn => ⟨fun ⟨U, h⟩ => noConvergence n hn U h,
    fun ⟨φ, U, hφ, h⟩ => noSubsequence n hn φ hφ U h⟩, inferInstance, notMetric⟩

end Arche.Lessons.Metrisation.NoLimits
