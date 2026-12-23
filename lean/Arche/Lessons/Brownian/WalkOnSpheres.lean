import Arche.Lessons.Brownian.SphereExit
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real

/-! The chain of points `S_k` of Step 2 of `prob.brownian.dirichlet.proof`, and its limit (Step 3).
The function `ρ` gives the radius of the next sphere; in the application `ρ(y)` is half of the
distance of `x + y` from the complement of `U`. -/

open MeasureTheory ProbabilityTheory Filter Topology Set Metric
open scoped ENNReal NNReal

namespace Arche.Lessons.Brownian.WalkOnSpheres
open StoppingTimes Restart PathSpace Rotation SphereExit Arche.Lessons.Brownian.Vector
open Arche.Lessons.Pde.MeanValue (E S σ surface)

variable {Ω : Type*} {n : ℕ} {X : ℝ≥0 → Ω → E n} {ρ : E n → ℝ} {τ : Ω → ℝ≥0∞}

/-- The first time at which the distance from the place at the time `τ` is at least the radius `ρ`
that belongs to this place. Before the time `τ` the two places in the definition are equal, so this
is a time after `τ`; see `next_eq`. -/
noncomputable def next (X : ℝ≥0 → Ω → E n) (ρ : E n → ℝ) (τ : Ω → ℝ≥0∞) (ω : Ω) : ℝ≥0∞ :=
  first {p : E n × E n | ρ p.2 ≤ dist p.1 p.2} 0 fun s => (X s ω, X (min (τ ω) s).toNNReal ω)

/-- The times `σ_k`. -/
noncomputable def chain (X : ℝ≥0 → Ω → E n) (ρ : E n → ℝ) : ℕ → Ω → ℝ≥0∞
  | 0 => fun _ => 0
  | k + 1 => next X ρ (chain X ρ k)

theorem isClosed_far (hρ : Continuous ρ) : IsClosed {p : E n × E n | ρ p.2 ≤ dist p.1 p.2} :=
  isClosed_le (hρ.comp continuous_snd) (continuous_fst.dist continuous_snd)

/-- `σ_{k+1}` is a stopping time if `σ_k` is. -/
theorem isStoppingTime_next [MeasurableSpace Ω] (hρ : Continuous ρ)
    (c : ∀ ω, Continuous fun t => X t ω) (hτ : IsStoppingTime X τ) : IsStoppingTime X (next X ρ τ) := by
  intro t ht
  have cm (ω : Ω) : Continuous fun s : ℝ≥0 => (min (τ ω) s).toNNReal := by
    refine continuous_iff_continuousAt.2 fun s => ?_
    exact (ENNReal.tendsto_toNNReal (ne_top_of_le_ne_top ENNReal.coe_ne_top (min_le_right _ _))).comp
      (f := fun s : ℝ≥0 => min (τ ω) s) (continuous_const.min ENNReal.continuous_coe).continuousAt
  have h1 := isStoppingTime_first (B := fun s ω => (X s ω, X (min (τ ω) s).toNNReal ω))
    (fun ω => (c ω).prodMk ((c ω).comp (cm ω))) (isClosed_far hρ) 0 t ht
  refine (iSup_le fun s => ?_ : past (fun s ω => (X s ω, X (min (τ ω) s).toNNReal ω)) t ≤ _) _ h1
  have m1 : Measurable[past X t] (X s) := measurable_past s.2
  have m2 : Measurable[past X t] fun ω => X (min (τ ω) (s : ℝ≥0)).toNNReal ω :=
    (measurable_stopped c hτ s).mono (past_mono s.2) le_rfl
  exact (m1.prodMk m2).comap_le

theorem isStoppingTime_chain [MeasurableSpace Ω] (hρ : Continuous ρ)
    (c : ∀ ω, Continuous fun t => X t ω) : ∀ k, IsStoppingTime X (chain X ρ k)
  | 0 => isStoppingTime_const 0
  | k + 1 => isStoppingTime_next hρ c (isStoppingTime_chain hρ c k)

variable {ω : Ω}

/-- `σ_{k+1}` is the first time after `σ_k` at which the path has the distance `r_k` from `S_k`. -/
theorem next_eq (c : Continuous fun t => X t ω) (hf : τ ω < ∞)
    (hp : ∀ s : ℝ≥0, s ≤ τ ω → 0 < ρ (X s ω)) :
    next X ρ τ ω = τ ω + exitTime (ρ (X (τ ω).toNNReal ω)) fun t => after X τ t ω := by
  have ca : Continuous fun t => after X τ t ω := (c.comp (continuous_const.add continuous_id)).sub
    continuous_const
  have a0 : after X τ 0 ω = 0 := by simp [after]
  have e : ((τ ω).toNNReal : ℝ≥0∞) = τ ω := ENNReal.coe_toNNReal hf.ne
  have pos := hp _ e.le
  refine le_antisymm ?_ ?_
  · rcases eq_or_ne (exitTime (ρ (X (τ ω).toNNReal ω)) fun t => after X τ t ω) ∞ with h | h
    · rw [h]; simp
    · have h1 := (first_mem isClosed_sphere ca h.lt_top).2
      rw [mem_sphere_zero_iff_norm] at h1
      refine (first_le zero_le (s := (τ ω).toNNReal + (exitTime _ _).toNNReal) ?_).trans
        (le_of_eq (by rw [ENNReal.coe_add, e, ENNReal.coe_toNNReal h]))
      have h2 : (min (τ ω) ((τ ω).toNNReal + (exitTime (ρ (X (τ ω).toNNReal ω))
          fun t => after X τ t ω).toNNReal : ℝ≥0)).toNNReal = (τ ω).toNNReal := by
        rw [min_eq_left]
        rw [ENNReal.coe_add, e]; exact le_self_add
      rw [mem_ofPred_eq, h2, dist_eq_norm]
      exact h1.ge
  · refine le_of_not_gt fun h => ?_
    obtain ⟨s, -, h1, h2⟩ := first_lt_iff.1 h
    rw [mem_ofPred_eq] at h1
    rcases le_total (s : ℝ≥0∞) (τ ω) with h3 | h3
    · rw [min_eq_right h3, ENNReal.toNNReal_coe, dist_self] at h1
      exact (hp s h3).not_ge h1
    · rw [min_eq_left h3] at h1
      obtain ⟨t, rfl⟩ := exists_add_of_le (Reflection.toNNReal_le h3)
      rw [dist_eq_norm] at h1
      have h4 := (exitTime_lt ca a0 pos.le (t := t) h1).1
      refine h2.not_ge ?_
      rw [ENNReal.coe_add, e]
      gcongr

/-- `S_{k+1}` is the place where the motion after `σ_k` leaves the ball around `S_k` with the radius
`r_k`. -/
theorem next_pt (c : Continuous fun t => X t ω) (hf : τ ω < ∞) (hn : next X ρ τ ω < ∞)
    (hp : ∀ s : ℝ≥0, s ≤ τ ω → 0 < ρ (X s ω)) :
    X (next X ρ τ ω).toNNReal ω = X (τ ω).toNNReal ω +
      exitPt (ρ (X (τ ω).toNNReal ω)) fun t => after X τ t ω := by
  have e := next_eq c hf hp
  rw [e] at hn ⊢
  rw [ENNReal.toNNReal_add hf.ne (ENNReal.add_lt_top.1 hn).2.ne]
  simp [exitPt, after]

/-- Up to `σ_k` the path is in the region where `ρ > 0`. -/
theorem inside (c : Continuous fun t => X t ω) (h0 : 0 < ρ (X 0 ω))
    (hρ : ∀ a b, 0 < ρ b → dist a b ≤ ρ b → 0 < ρ a) :
    ∀ (k : ℕ) (s : ℝ≥0), s ≤ chain X ρ k ω → 0 < ρ (X s ω)
  | 0, s, hs => by
    have : s = 0 := by simpa [chain] using hs
    rwa [this]
  | k + 1, s, hs => by
    have ih := inside c h0 hρ k
    rcases le_total (s : ℝ≥0∞) (chain X ρ k ω) with h | h
    · exact ih s h
    have hf := h.trans_lt ENNReal.coe_lt_top
    have e : ((chain X ρ k ω).toNNReal : ℝ≥0∞) = chain X ρ k ω := ENNReal.coe_toNNReal hf.ne
    have h1 := ih _ e.le
    refine hρ _ _ h1 (le_of_not_gt fun h2 => ?_)
    obtain ⟨t, h3, h4, h5⟩ := Reflection.exists_eq (f := fun t => dist (X t ω) (X (chain X ρ k ω).toNNReal ω))
      (c.dist continuous_const) (Reflection.toNNReal_le h) (by simpa using h1.le) h2.le
    have h6 : chain X ρ (k + 1) ω ≤ t := by
      refine first_le zero_le ?_
      rw [mem_ofPred_eq, min_eq_left (by rw [← e]; exact_mod_cast h3)]
      exact h5.ge
    have h7 : s = t := le_antisymm (by exact_mod_cast hs.trans h6) h4
    subst h7
    exact h2.ne' h5

/-- Step 3: `S_k → B_τ`, where `τ` is the first time with `ρ = 0`. -/
theorem tendsto_chain (hρ : Continuous ρ) (c : Continuous fun t => X t ω)
    (h0 : 0 < ρ (X 0 ω)) (hd : ∀ a b, 0 < ρ b → dist a b ≤ ρ b → 0 < ρ a)
    (hf : first {a | ρ a = 0} 0 (fun t => X t ω) < ∞) :
    (∀ k, chain X ρ k ω < first {a | ρ a = 0} 0 fun t => X t ω) ∧
    Tendsto (fun k => X (chain X ρ k ω).toNNReal ω) atTop
      (𝓝 (X (first {a | ρ a = 0} 0 fun t => X t ω).toNNReal ω)) := by
  set T := first {a | ρ a = 0} 0 fun t => X t ω with hT
  have hz : ρ (X T.toNNReal ω) = 0 := (first_mem (isClosed_eq hρ continuous_const) c hf).2
  have eT : (T.toNNReal : ℝ≥0∞) = T := ENNReal.coe_toNNReal hf.ne
  have lt (k : ℕ) : chain X ρ k ω < T := lt_of_not_ge fun h =>
    (inside c h0 hd k T.toNNReal (eT.trans_le h)).ne' hz
  refine ⟨lt, ?_⟩
  let s (k : ℕ) : ℝ≥0 := (chain X ρ k ω).toNNReal
  have fin (k : ℕ) : chain X ρ k ω < ∞ := (lt k).trans hf
  have mono : Monotone s := monotone_nat_of_le_succ fun k => by
    refine ENNReal.toNNReal_mono (fin _).ne ?_
    rw [chain, next_eq c (fin k) (inside c h0 hd k)]
    exact le_self_add
  have hs (k : ℕ) : s k ≤ T.toNNReal := ENNReal.toNNReal_mono hf.ne (lt k).le
  -- the increasing times `σ_k` converge to some `σ ≤ τ`
  have lim : Tendsto s atTop (𝓝 (⨆ k, s k)) := tendsto_atTop_ciSup mono ⟨_, forall_mem_range.2 hs⟩
  have limX : Tendsto (fun k => X (s k) ω) atTop (𝓝 (X (⨆ k, s k) ω)) := (c.tendsto _).comp lim
  have r0 : ρ (X (⨆ k, s k) ω) = 0 := by
    have h2 : Tendsto (fun k => dist (X (s (k + 1)) ω) (X (s k) ω)) atTop (𝓝 0) := by
      simpa using (limX.comp (tendsto_add_atTop_nat 1)).dist limX
    refine tendsto_nhds_unique ((hρ.tendsto _).comp limX) (h2.congr fun k => ?_)
    have h3 := next_pt c (fin k) (fin (k + 1)) (inside c h0 hd k)
    have h4 : exitTime (ρ (X (s k) ω)) (fun t => after X (chain X ρ k) t ω) < ∞ := by
      have := fin (k + 1)
      rw [chain, next_eq c (fin k) (inside c h0 hd k)] at this
      exact (ENNReal.add_lt_top.1 this).2
    have ca : Continuous fun t => after X (chain X ρ k) t ω :=
      (c.comp (continuous_const.add continuous_id)).sub continuous_const
    have h5 := (first_mem isClosed_sphere ca h4).2
    rw [dist_eq_norm, show X (s (k + 1)) ω = _ from h3, add_sub_cancel_left]
    exact mem_sphere_zero_iff_norm.1 h5
  have : ⨆ k, s k = T.toNNReal := by
    refine le_antisymm (ciSup_le hs) ?_
    exact Reflection.toNNReal_le (first_le zero_le r0)
  rw [← this]
  exact limX

end Arche.Lessons.Brownian.WalkOnSpheres
