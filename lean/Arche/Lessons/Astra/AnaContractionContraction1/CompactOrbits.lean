import Mathlib

namespace Arche.Lessons.Astra.AnaContractionContraction1.CompactOrbits

open Set Filter Function
open scoped Topology

/-- ana.contract.compact-orbits.proof. The maximum exists at every step and tends to zero. -/
theorem certificate {K : Type*} [MetricSpace K] [CompactSpace K] (T : K → K) (p : K)
    (hp : T p = p) (h : ∀ x y, x ≠ y → dist (T x) (T y) < dist x y) :
    ∃ M : ℕ → ℝ,
      (∀ n, (∃ x, dist (T^[n] x) p = M n) ∧ ∀ x, dist (T^[n] x) p ≤ M n) ∧
      Tendsto M atTop (𝓝 0) ∧ ∀ x, Tendsto (fun n => T^[n] x) atTop (𝓝 p) := by
  have : Nonempty K := ⟨p⟩
  have hle (x y : K) : dist (T x) (T y) ≤ dist x y := by
    rcases eq_or_ne x y with rfl | e
    · simp
    · exact (h x y e).le
  have ct : Continuous T := (LipschitzWith.of_dist_le_mul (K := 1) fun x y => by simpa using hle x y).continuous
  have top (n : ℕ) : ∃ x : K, ∀ y, dist (T^[n] y) p ≤ dist (T^[n] x) p := by
    obtain ⟨x, _, hm⟩ := isCompact_univ.exists_isMaxOn (univ_nonempty : (univ : Set K).Nonempty)
      ((ct.iterate n).dist continuous_const).continuousOn
    exact ⟨x, fun y => hm (mem_univ y)⟩
  choose x hx using top
  let M (n : ℕ) : ℝ := dist (T^[n] (x n)) p
  have hn (n : ℕ) : 0 ≤ M n := dist_nonneg
  have down : Antitone M := by
    refine antitone_nat_of_succ_le fun n => ?_
    change dist (T^[n + 1] (x (n + 1))) p ≤ M n
    rw [iterate_succ_apply']
    calc
      dist (T (T^[n] (x (n + 1)))) p ≤ dist (T^[n] (x (n + 1))) p := by
        simpa only [hp] using hle (T^[n] (x (n + 1))) p
      _ ≤ M n := hx n _
  let c := ⨅ n, M n
  have below : BddBelow (range M) := ⟨0, by rintro _ ⟨n, rfl⟩; exact hn n⟩
  have lim : Tendsto M atTop (𝓝 c) := tendsto_atTop_ciInf down below
  have cn : 0 ≤ c := le_ciInf hn
  let y (n : ℕ) : K := T^[n] (x (n + 1))
  have hy (n : ℕ) : dist (y n) p ≤ M n := hx n _
  have hy' (n : ℕ) : dist (T (y n)) p = M (n + 1) := by
    simp [M, y, iterate_succ_apply']
  obtain ⟨z, _, φ, hφ, hz⟩ := isCompact_univ.isSeqCompact (fun n => mem_univ (y n))
  have htφ : Tendsto φ atTop atTop := hφ.tendsto_atTop
  have hzle : dist z p ≤ c :=
    le_of_tendsto_of_tendsto' (hz.dist tendsto_const_nhds) (lim.comp htφ) (fun n => hy (φ n))
  have shifted : Tendsto (fun n => M (φ n + 1)) atTop (𝓝 c) :=
    (lim.comp (tendsto_add_atTop_nat 1)).comp htφ
  have lift := (ct.tendsto z).comp hz |>.dist (tendsto_const_nhds (x := p))
  have hz' : dist (T z) p = c := by
    apply tendsto_nhds_unique lift
    simpa only [Function.comp_def, hy'] using shifted
  have zero : c = 0 := by
    by_contra hc
    have ne : z ≠ p := fun e => by rw [e, hp, dist_self] at hz'; exact hc hz'.symm
    have lt := h z p ne
    rw [hp, hz'] at lt
    exact (not_lt_of_ge hzle) lt
  have lim0 : Tendsto M atTop (𝓝 0) := zero ▸ lim
  refine ⟨M, fun n => ⟨⟨x n, rfl⟩, hx n⟩, lim0, fun u => ?_⟩
  refine Metric.tendsto_atTop.mpr fun ε he => ?_
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp lim0 ε he
  refine ⟨N, fun n hNn => (hx n u).trans_lt ?_⟩
  simpa [Real.dist_eq, abs_of_nonneg (hn n)] using hN n hNn

end Arche.Lessons.Astra.AnaContractionContraction1.CompactOrbits
