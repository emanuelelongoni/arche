import Arche.Lessons.Next.N14Fixed.Shared
import Mathlib.Topology.MetricSpace.Sequences
import Mathlib.Topology.Order.MonotoneConvergence
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Algebra.Order.LiminfLimsup
import Mathlib.Tactic

/-! A height that cannot rise along the orbits near a fixed point: Lyapunov's test for maps. -/

namespace Arche.Lessons.Next.N14Fixed.Watching

open Filter Topology Shared

variable {X : Type*} [MetricSpace X] {T : X → X} {p : X} {K : Set X} {V : X → ℝ}

/-- Step 1, for `ε ≤ R`: the orbit stays below the rim, inside the ball of radius `ε' ≤ ε`. -/
theorem bowl (hT : Continuous T) (hp : T p = p) (hK : IsCompact K) {R : ℝ}
    (hR : ∀ x, dist x p < R → x ∈ K) (hV : ContinuousOn V K) (hVp : V p = 0)
    (hVpos : ∀ x ∈ K, x ≠ p → 0 < V x) (hle : ∀ x ∈ K, T x ∈ K → V (T x) ≤ V x)
    {ε : ℝ} (hε : 0 < ε) (hεR : ε ≤ R) :
    ∃ δ > 0, ∀ x, dist x p < δ → ∀ n : ℕ, dist (T^[n] x) p < ε := by
  -- one step from the ball of radius `ε'` stays in the ball of radius `ε`
  obtain ⟨e, he, hstep⟩ : ∃ e > 0, ∀ x, dist x p < e → dist (T x) p < ε := by
    have h1 := Metric.continuous_iff.1 hT p ε hε
    rwa [hp] at h1
  set ε' := min e ε
  have hε' : 0 < ε' := lt_min he hε
  have hε'ε : ε' ≤ ε := min_le_right _ _
  -- the rim
  have hScomp : IsCompact (K ∩ {x | ε' ≤ dist x p}) :=
    hK.inter_right (isClosed_le continuous_const (continuous_id.dist continuous_const))
  obtain ⟨m, hm, hrim⟩ : ∃ m > 0, ∀ x ∈ K, ε' ≤ dist x p → m ≤ V x := by
    rcases (K ∩ {x | ε' ≤ dist x p}).eq_empty_or_nonempty with hS | hS
    · refine ⟨1, one_pos, fun x hx hd => ?_⟩
      have : x ∈ K ∩ {x | ε' ≤ dist x p} := ⟨hx, hd⟩
      rw [hS] at this
      exact this.elim
    · obtain ⟨y, hy, hmin⟩ := hScomp.exists_isMinOn hS (hV.mono Set.inter_subset_left)
      refine ⟨V y, hVpos y hy.1 fun h => ?_, fun x hx hd => hmin ⟨hx, hd⟩⟩
      have h1 : ε' ≤ dist y p := hy.2
      rw [h, dist_self] at h1
      exact absurd hε' (not_lt.2 h1)
  -- near `p` the height is below the rim
  have hpK : K ∈ 𝓝 p := Metric.mem_nhds_iff.2 ⟨R, hε.trans_le hεR, fun x hx => hR x hx⟩
  have hlow : ∀ᶠ x in 𝓝 p, V x < m :=
    (hV.continuousAt hpK).eventually (gt_mem_nhds (by rwa [hVp]))
  obtain ⟨d, hd, hlow⟩ := Metric.eventually_nhds_iff.1 hlow
  refine ⟨min d ε', lt_min hd hε', fun x hx n => ?_⟩
  -- both properties are passed on
  suffices h : dist (T^[n] x) p < ε' ∧ V (T^[n] x) < m from h.1.trans_le hε'ε
  induction n with
  | zero => exact ⟨hx.trans_le (min_le_right _ _), hlow (hx.trans_le (min_le_left _ _))⟩
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    have h1 : T (T^[n] x) ∈ K :=
      hR _ ((hstep _ (ih.1.trans_le (min_le_left _ _))).trans_le hεR)
    have h2 : V (T (T^[n] x)) < m :=
      (hle _ (hR _ (ih.1.trans_le (hε'ε.trans hεR))) h1).trans_lt ih.2
    exact ⟨not_le.1 fun h => absurd (hrim _ h1 h) (not_le.2 h2), h2⟩

/-- Step 2. The height stops falling only at `p`. -/
theorem arrives (hT : Continuous T) (hK : IsCompact K) (hV : ContinuousOn V K) (hVp : V p = 0)
    (hVpos : ∀ x ∈ K, x ≠ p → 0 < V x) (hle : ∀ x ∈ K, T x ∈ K → V (T x) ≤ V x)
    (hlt : ∀ x ∈ K, x ≠ p → T x ∈ K → V (T x) < V x) {x : X} (hx : ∀ n : ℕ, T^[n] x ∈ K) :
    Tendsto (fun n : ℕ => T^[n] x) atTop (𝓝 p) := by
  -- the heights have a limit `c`
  have hanti : Antitone fun n : ℕ => V (T^[n] x) := antitone_nat_of_succ_le fun n => by
    have h1 := hx (n + 1)
    rw [Function.iterate_succ_apply'] at h1 ⊢
    exact hle _ (hx n) h1
  have hbdd : BddBelow (Set.range fun n : ℕ => V (T^[n] x)) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨n, rfl⟩
    by_cases h : T^[n] x = p
    · simp only [h, hVp, le_refl]
    · exact (hVpos _ (hx n) h).le
  have hc := tendsto_atTop_ciInf hanti hbdd
  set c := ⨅ n : ℕ, V (T^[n] x)
  by_contra hnot
  -- infinitely many points of the orbit stay away from `p`
  obtain ⟨η, hη, hfreq⟩ : ∃ η > 0, ∃ᶠ n : ℕ in atTop, η ≤ dist (T^[n] x) p := by
    rw [Metric.tendsto_nhds] at hnot
    push Not at hnot
    obtain ⟨η, hη, h⟩ := hnot
    exact ⟨η, hη, h⟩
  obtain ⟨φ, hφ, hφη⟩ := extraction_of_frequently_atTop hfreq
  -- a subsequence of these converges to a point `y ≠ p` of `K`
  obtain ⟨y, hy, ψ, hψ, hlim⟩ := hK.tendsto_subseq fun k => hx (φ k)
  have hyp : y ≠ p := by
    rintro rfl
    have h1 : η ≤ dist y y :=
      ge_of_tendsto' (hlim.dist tendsto_const_nhds) fun k => hφη (ψ k)
    rw [dist_self] at h1
    linarith
  have hτ : Tendsto (fun k => φ (ψ k)) atTop atTop := (hφ.comp hψ).tendsto_atTop
  have hVy : V y = c := tendsto_nhds_unique
    ((hV y hy).tendsto.comp
      (tendsto_nhdsWithin_iff.2 ⟨hlim, Eventually.of_forall fun k => hx _⟩)) (hc.comp hτ)
  -- the next points converge to `T y`
  have hlim' : Tendsto (fun k => T^[φ (ψ k) + 1] x) atTop (𝓝 (T y)) := by
    simp only [Function.iterate_succ_apply']
    exact (hT.tendsto y).comp hlim
  have hTy : T y ∈ K := hK.isClosed.mem_of_tendsto hlim' (Eventually.of_forall fun k => hx _)
  have hVTy : V (T y) = c := tendsto_nhds_unique
    ((hV _ hTy).tendsto.comp
      (tendsto_nhdsWithin_iff.2 ⟨hlim', Eventually.of_forall fun k => hx _⟩))
    (hc.comp ((tendsto_add_atTop_nat 1).comp hτ))
  exact absurd (hlt y hy hyp hTy) (by rw [hVy, hVTy]; exact lt_irrefl _)

/-- `top.fixed.watching.proof`. The height `V` is given on `K`; its values elsewhere play no
part. -/
theorem watching (hT : Continuous T) (hp : T p = p) (hK : IsCompact K)
    (hball : ∃ R > 0, ∀ x, dist x p < R → x ∈ K) (hV : ContinuousOn V K) (hVp : V p = 0)
    (hVpos : ∀ x ∈ K, x ≠ p → 0 < V x) :
    ((∀ x ∈ K, T x ∈ K → V (T x) ≤ V x) → Stable T p) ∧
    ((∀ x ∈ K, x ≠ p → T x ∈ K → V (T x) < V x) → Stable T p ∧ Attracting T p) := by
  obtain ⟨R, hR0, hR⟩ := hball
  have ha : (∀ x ∈ K, T x ∈ K → V (T x) ≤ V x) → Stable T p := fun hle ε hε => by
    obtain ⟨δ, hδ, h⟩ := bowl hT hp hK hR hV hVp hVpos hle (lt_min hε hR0) (min_le_right _ _)
    exact ⟨δ, hδ, fun x hx n => (h x hx n).trans_le (min_le_left _ _)⟩
  refine ⟨ha, fun hlt => ?_⟩
  have hle : ∀ x ∈ K, T x ∈ K → V (T x) ≤ V x := fun x hx hTx => by
    by_cases h : x = p
    · rw [h, hp]
    · exact (hlt x hx h hTx).le
  refine ⟨ha hle, ?_⟩
  obtain ⟨δ, hδ, h⟩ := ha hle R hR0
  exact ⟨δ, hδ, fun x hx => arrives hT hK hV hVp hVpos hle hlt fun n => hR _ (h x hx n)⟩

end Arche.Lessons.Next.N14Fixed.Watching
