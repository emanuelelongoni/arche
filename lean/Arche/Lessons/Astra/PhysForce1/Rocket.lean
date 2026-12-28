import Arche.Lessons.Astra.PhysForce1.Energy

open Set
noncomputable section
namespace Arche.Lessons.Astra.PhysForce1.Rocket

/-- Only the momentum law and positivity are imposed on the differentiable profiles.
All derivatives, including those at the endpoints, are taken within the flight interval. -/
structure Flight (u T : ℝ) (m v : ℝ → ℝ) : Prop where
  duration : 0 ≤ T
  mass : DifferentiableOn ℝ m (Icc 0 T)
  speed : DifferentiableOn ℝ v (Icc 0 T)
  positive : ∀ t ∈ Icc 0 T, 0 < m t
  momentum : ∀ t ∈ Icc 0 T,
    derivWithin (m * v) (Icc 0 T) t = derivWithin m (Icc 0 T) t * (v t - u)

variable {u T : ℝ} {m v : ℝ → ℝ}

/-- Step 1, the product rule and division by the mass. -/
theorem slope (h : Flight u T m v) (t : ℝ) (ht : t ∈ Icc 0 T) :
    m t * derivWithin v (Icc 0 T) t = -u * derivWithin m (Icc 0 T) t ∧
    derivWithin v (Icc 0 T) t = -u * (derivWithin m (Icc 0 T) t / m t) ∧
    derivWithin v (Icc 0 T) t =
      -u * derivWithin (fun s => Real.log (m s)) (Icc 0 T) t := by
  by_cases hu : UniqueDiffWithinAt ℝ (Icc 0 T) t
  · have hm := (h.mass t ht).hasDerivWithinAt
    have hv := (h.speed t ht).hasDerivWithinAt
    have e := h.momentum t ht
    rw [(hm.mul hv).derivWithin hu] at e
    have hp := h.positive t ht
    have eq : m t * derivWithin v (Icc 0 T) t = -u * derivWithin m (Icc 0 T) t := by
      linarith
    rw [(hm.log hp.ne').derivWithin hu]
    refine ⟨eq, ?_, ?_⟩ <;> field_simp <;> linarith
  · simp [derivWithin_zero_of_not_uniqueDiffWithinAt hu]

/-- Step 2, the conserved quantity and the endpoint formula. -/
theorem gain (h : Flight u T m v) :
    (∀ t ∈ Icc 0 T, HasDerivWithinAt (fun s => v s + u * Real.log (m s)) 0 (Icc 0 T) t) ∧
    (∀ t ∈ Icc 0 T, v t + u * Real.log (m t) = v 0 + u * Real.log (m 0)) ∧
    v T - v 0 = u * Real.log (m 0 / m T) := by
  have hd (t : ℝ) (ht : t ∈ Icc 0 T) :
      HasDerivWithinAt (fun s => v s + u * Real.log (m s)) 0 (Icc 0 T) t := by
    have hl := (h.mass t ht).hasDerivWithinAt.log (h.positive t ht).ne'
    convert! (h.speed t ht).hasDerivWithinAt.add (hl.const_mul u) using 1
    rw [(slope h t ht).2.1]
    ring
  have h0 := left_mem_Icc.mpr h.duration
  have hT := right_mem_Icc.mpr h.duration
  have eq (t : ℝ) (ht : t ∈ Icc 0 T) := Energy.constant (convex_Icc 0 T) hd ht h0
  refine ⟨hd, eq, ?_⟩
  rw [Real.log_div (h.positive 0 h0).ne' (h.positive T hT).ne']
  linarith [eq T hT]

/-- At fixed exhaust speed, even flights of different durations with different burn
histories give the same velocity gain whenever their initial/final mass ratios agree. -/
theorem rocket (u : ℝ) (_hu : 0 < u) (T : ℝ) (m v : ℝ → ℝ) (h : Flight u T m v) :
    (∀ t ∈ Icc 0 T, derivWithin v (Icc 0 T) t =
      -u * derivWithin (fun s => Real.log (m s)) (Icc 0 T) t) ∧
    (∀ t ∈ Icc 0 T, HasDerivWithinAt (fun s => v s + u * Real.log (m s)) 0 (Icc 0 T) t) ∧
    (∀ t ∈ Icc 0 T, v t + u * Real.log (m t) = v 0 + u * Real.log (m 0)) ∧
    v T - v 0 = u * Real.log (m 0 / m T) ∧
    ∀ (T' : ℝ) (m' v' : ℝ → ℝ), Flight u T' m' v' → m 0 / m T = m' 0 / m' T' →
      v T - v 0 = v' T' - v' 0 := by
  obtain ⟨hd, hc, he⟩ := gain h
  refine ⟨fun t ht => (slope h t ht).2.2, hd, hc, he, ?_⟩
  intro T' m' v' h' hr
  rw [he, (gain h').2.2, hr]

end Arche.Lessons.Astra.PhysForce1.Rocket
