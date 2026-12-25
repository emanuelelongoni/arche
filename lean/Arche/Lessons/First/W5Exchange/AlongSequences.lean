import Mathlib.Topology.MetricSpace.UniformConvergence
import Mathlib.Tactic

/-!
# Uniform convergence along moving points

Certifies `ana.exchange.along-sequences.proof`. Uniform convergence is written out with `ε` and `N`.
Sequences are indexed from `0`.
-/

namespace Arche.Lessons.First.W5Exchange.AlongSequences

open Filter Topology

variable {S Y : Type*} [MetricSpace Y] {f : ℕ → S → Y} {g : S → Y}

/-- The `fₙ` converge uniformly to `g`: one `N` serves for all points. -/
def Uniformly (f : ℕ → S → Y) (g : S → Y) : Prop :=
  ∀ ε > 0, ∃ N, ∀ n ≥ N, ∀ s, dist (f n s) (g s) < ε

/-- This is Mathlib's notion. -/
theorem uniformly_iff : Uniformly f g ↔ TendstoUniformly f g atTop := by
  simp only [Uniformly, Metric.tendstoUniformly_iff, eventually_atTop, dist_comm]

/-- A sequence of distances tends to `0` when it is late below every `ε`. -/
theorem error_iff {x y : ℕ → Y} : Tendsto (fun n => dist (x n) (y n)) atTop (𝓝 0) ↔
    ∀ ε > 0, ∃ N, ∀ n ≥ N, dist (x n) (y n) < ε := by
  simp only [Metric.tendsto_atTop, Real.dist_eq, sub_zero, abs_of_nonneg dist_nonneg]

/-- Step 1. The `N` of the definition serves for the point `sₙ`. -/
theorem error_along (h : Uniformly f g) (s : ℕ → S) :
    Tendsto (fun n => dist (f n (s n)) (g (s n))) atTop (𝓝 0) :=
  error_iff.2 fun ε hε => (h ε hε).imp fun _ hN n hn => hN n hn (s n)

/-- Step 2. If the convergence is not uniform, collect the points with an error at least `ε`, and
take any point of `S` for the other indices. -/
theorem bad_sequence (h : ¬ Uniformly f g) :
    ∃ s : ℕ → S, ¬ Tendsto (fun n => dist (f n (s n)) (g (s n))) atTop (𝓝 0) := by
  classical
  unfold Uniformly at h
  push Not at h
  obtain ⟨ε, hε, bad⟩ := h
  obtain ⟨_, _, s₀, _⟩ := bad 0
  let s : ℕ → S := fun n => if hn : ∃ t, ε ≤ dist (f n t) (g t) then hn.choose else s₀
  have large : ∀ N, ∃ n ≥ N, ε ≤ dist (f n (s n)) (g (s n)) := by
    intro N
    obtain ⟨n, hn, hbad⟩ := bad N
    refine ⟨n, hn, ?_⟩
    have hs : s n = hbad.choose := dite_eq_left hbad
    rw [hs]
    exact hbad.choose_spec
  refine ⟨s, fun lim => ?_⟩
  obtain ⟨N, hN⟩ := error_iff.1 lim ε hε
  obtain ⟨n, hn, hlarge⟩ := large N
  exact (hN n hn).not_ge hlarge

/-- Step 3. The point moves and the map changes: go through `g(sₙ)`. -/
theorem moving_point [MetricSpace S] (h : Uniformly f g) {p : S} (hg : ContinuousAt g p)
    {s : ℕ → S} (hs : Tendsto s atTop (𝓝 p)) : Tendsto (fun n => f n (s n)) atTop (𝓝 (g p)) := by
  have first := error_along h s
  have second : Tendsto (fun n => dist (g (s n)) (g p)) atTop (𝓝 0) :=
    tendsto_iff_dist_tendsto_zero.1 (hg.tendsto.comp hs)
  refine tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ => dist_nonneg)
    (fun n => dist_triangle (f n (s n)) (g (s n)) (g p)) ?_)
  simpa using first.add second

/-- `ana.exchange.along-sequences.proof`: parts (a) and (b) of `ana.exchange.along-sequences`. The
set `S` may be empty in (a). -/
theorem along_sequences (Y : Type*) [MetricSpace Y] :
    (∀ (S : Type*) (f : ℕ → S → Y) (g : S → Y), Uniformly f g ↔
      ∀ s : ℕ → S, Tendsto (fun n => dist (f n (s n)) (g (s n))) atTop (𝓝 0)) ∧
    (∀ (S : Type*) [MetricSpace S] (f : ℕ → S → Y) (g : S → Y) (p : S), Uniformly f g →
      ContinuousAt g p → ∀ s : ℕ → S, Tendsto s atTop (𝓝 p) →
      Tendsto (fun n => f n (s n)) atTop (𝓝 (g p))) := by
  refine ⟨fun S f g => ⟨error_along, fun h => ?_⟩, fun S _ f g p h hg s hs => moving_point h hg hs⟩
  by_contra hno
  obtain ⟨s, hs⟩ := bad_sequence hno
  exact hs (h s)

end Arche.Lessons.First.W5Exchange.AlongSequences
