import Arche.Lessons.Next.N14Orbits.Shared
import Mathlib.Topology.MetricSpace.Sequences
import Mathlib.Tactic

/-! The basic properties of the limit set of an orbit: pass to subsequences. -/

namespace Arche.Lessons.Next.N14Orbits.LimitSetBasics

open Filter Topology Arche.Lessons.Next.N14Orbits.Shared

variable {X : Type*} [MetricSpace X] {T : X → X} {x : X}

/-- The second description in `top.orbits.limit-set`: limits of the orbit along increasing times. -/
theorem mem_limitSet_iff_seq {p : X} :
    p ∈ limitSet T x ↔ ∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (fun k => T^[φ k] x) atTop (𝓝 p) := by
  constructor
  · intro hp
    have hfreq : ∀ k : ℕ, ∃ᶠ n in atTop, dist (T^[n] x) p < 1 / ((k : ℝ) + 1) := fun k =>
      frequently_atTop.2 fun N => hp _ (by positivity) N
    obtain ⟨φ, hφ, h⟩ := extraction_forall_of_frequently hfreq
    refine ⟨φ, hφ, tendsto_iff_dist_tendsto_zero.2 ?_⟩
    exact squeeze_zero (fun _ => dist_nonneg) (fun k => (h k).le)
      tendsto_one_div_add_atTop_nhds_zero_nat
  · rintro ⟨φ, hφ, h⟩ ε hε N
    obtain ⟨k, hk, hkN⟩ := ((Metric.tendsto_nhds.1 h ε hε).and (eventually_ge_atTop N)).exists
    exact ⟨φ k, hkN.trans (hφ.id_le k), hk⟩

/-- Step 1. -/
theorem isClosed_limitSet : IsClosed (limitSet T x) := by
  refine isClosed_of_closure_subset fun q hq ε hε N => ?_
  obtain ⟨p, hp, hpq⟩ := Metric.mem_closure_iff.1 hq (ε / 2) (half_pos hε)
  obtain ⟨n, hn, hnp⟩ := hp (ε / 2) (half_pos hε) N
  refine ⟨n, hn, ?_⟩
  have := dist_triangle (T^[n] x) p q
  rw [dist_comm] at hpq
  linarith

/-- Step 2, first half. -/
theorem map_mem_limitSet (hT : Continuous T) {p : X} (hp : p ∈ limitSet T x) :
    T p ∈ limitSet T x := by
  obtain ⟨φ, hφ, h⟩ := mem_limitSet_iff_seq.1 hp
  refine mem_limitSet_iff_seq.2 ⟨fun k => φ k + 1, fun a b hab => Nat.succ_lt_succ (hφ hab), ?_⟩
  simpa only [Function.iterate_succ_apply', Function.comp_def] using (hT.tendsto p).comp h

/-- Step 2, second half: the limit set speaks only of late times. -/
theorem limitSet_map : limitSet T (T x) = limitSet T x := by
  ext p
  constructor
  · intro hp ε hε N
    obtain ⟨n, hn, h⟩ := hp ε hε N
    exact ⟨n + 1, by omega, by rwa [Function.iterate_succ_apply]⟩
  · intro hp ε hε N
    obtain ⟨n, hn, h⟩ := hp ε hε (N + 1)
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    exact ⟨m, by omega, by rwa [Function.iterate_succ_apply] at h⟩

/-- Step 3. -/
theorem fixed_of_tendsto (hT : Continuous T) {p : X}
    (h : Tendsto (fun n => T^[n] x) atTop (𝓝 p)) : T p = p := by
  have h1 : Tendsto (fun n => T^[n + 1] x) atTop (𝓝 (T p)) := by
    simpa only [Function.iterate_succ_apply', Function.comp_def] using (hT.tendsto p).comp h
  have h2 : Tendsto (fun n => T^[n + 1] x) atTop (𝓝 p) := h.comp (tendsto_add_atTop_nat 1)
  exact tendsto_nhds_unique h1 h2

/-- Step 4. -/
theorem limitSet_nonempty [CompactSpace X] : (limitSet T x).Nonempty := by
  obtain ⟨p, φ, hφ, h⟩ := CompactSpace.tendsto_subseq fun n => T^[n] x
  exact ⟨p, mem_limitSet_iff_seq.2 ⟨φ, hφ, h⟩⟩

/-- Step 5. -/
theorem limitSet_subset_image [CompactSpace X] (hT : Continuous T) :
    limitSet T x ⊆ T '' limitSet T x := by
  intro p hp
  obtain ⟨φ, hφ, h⟩ := mem_limitSet_iff_seq.1 hp
  have hpos : ∀ k, 1 ≤ φ (k + 1) := fun k => by have := hφ.id_le (k + 1); simp at this; omega
  -- the moments one step earlier
  obtain ⟨q, ψ, hψ, hq⟩ := CompactSpace.tendsto_subseq fun k => T^[φ (k + 1) - 1] x
  have hqω : q ∈ limitSet T x := by
    refine mem_limitSet_iff_seq.2 ⟨fun k => φ (ψ k + 1) - 1, fun a b hab => ?_, hq⟩
    have h1 := hφ (Nat.succ_lt_succ (hψ hab))
    have h2 := hpos (ψ a)
    simp only [Nat.succ_eq_add_one] at h1
    show φ (ψ a + 1) - 1 < φ (ψ b + 1) - 1
    omega
  have h1 : Tendsto (fun k => T^[φ (ψ k + 1)] x) atTop (𝓝 (T q)) := by
    refine ((hT.tendsto q).comp hq).congr fun k => ?_
    show T (T^[φ (ψ k + 1) - 1] x) = _
    rw [← Function.iterate_succ_apply' T, Nat.succ_eq_add_one, Nat.sub_add_cancel (hpos _)]
  have h2 : Tendsto (fun k => T^[φ (ψ k + 1)] x) atTop (𝓝 p) :=
    h.comp ((tendsto_add_atTop_nat 1).comp hψ.tendsto_atTop)
  exact ⟨q, hqω, tendsto_nhds_unique h1 h2⟩

/-- Step 6. -/
theorem eventually_near [CompactSpace X] {ε : ℝ} (hε : 0 < ε) :
    ∃ N, ∀ n ≥ N, ∃ p ∈ limitSet T x, dist (T^[n] x) p < ε := by
  by_contra hcon
  push Not at hcon
  obtain ⟨φ, hφ, hfar⟩ := extraction_of_frequently_atTop (frequently_atTop.2 hcon)
  obtain ⟨q, ψ, hψ, hq⟩ := CompactSpace.tendsto_subseq fun k => T^[φ k] x
  have hqω : q ∈ limitSet T x := mem_limitSet_iff_seq.2 ⟨φ ∘ ψ, hφ.comp hψ, hq⟩
  obtain ⟨k, hk⟩ := (Metric.tendsto_nhds.1 hq ε hε).exists
  exact absurd hk (not_lt.2 (hfar (ψ k) q hqω))

/-- Certifies `top.orbits.limit-set-basics.proof`: parts (a), (b), (c) of
`top.orbits.limit-set-basics`, in this order. -/
theorem limit_set_basics (hT : Continuous T) (x : X) :
    (IsClosed (limitSet T x) ∧ T '' limitSet T x ⊆ limitSet T x ∧
      limitSet T (T x) = limitSet T x) ∧
    (∀ p, Tendsto (fun n => T^[n] x) atTop (𝓝 p) → T p = p) ∧
    (CompactSpace X → (limitSet T x).Nonempty ∧ T '' limitSet T x = limitSet T x ∧
      ∀ ε > 0, ∃ N, ∀ n ≥ N, ∃ p ∈ limitSet T x, dist (T^[n] x) p < ε) := by
  have himg : T '' limitSet T x ⊆ limitSet T x := Set.image_subset_iff.2 fun _ hp =>
    map_mem_limitSet hT hp
  refine ⟨⟨isClosed_limitSet, himg, limitSet_map⟩, fun p => fixed_of_tendsto hT, fun _ => ?_⟩
  exact ⟨limitSet_nonempty, himg.antisymm (limitSet_subset_image hT), fun ε hε => eventually_near hε⟩

end Arche.Lessons.Next.N14Orbits.LimitSetBasics
