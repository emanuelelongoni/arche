import Arche.Lessons.Astra.PhysForce1.Rocket

set_option autoImplicit false
namespace Arche.Lessons.Astra.ClaimsDevPhysForceTwoBodiesThrowTheRoadAway2.Burns
noncomputable section

open Real Arche.Lessons.Astra.PhysForce1.Rocket

/-- Gain when the remaining mass is one part in n. -/
def parts (u n : ℝ) := u * log n

theorem gains {u T : ℝ} {m v : ℝ → ℝ} (f : Flight u T m v)
    (half : m T = m 0 / 2) (w : ℝ) (hw : v T - v 0 = w) :
    (∀ n : ℝ, 0 < n → ∀ {s : ℝ} {M V : ℝ → ℝ}, Flight u s M V →
      M s = M 0 / n → V s - V 0 = parts u n) ∧
    parts u 4 = 2*w ∧ parts u 8 = 3*w ∧ parts u 32 = 5*w := by
  have law (n : ℝ) (hn : 0 < n) {s : ℝ} {M V : ℝ → ℝ} (g : Flight u s M V)
      (e : M s = M 0 / n) : V s - V 0 = parts u n := by
    have pos := g.positive 0 (Set.left_mem_Icc.mpr g.duration)
    rw [(gain g).2.2, e, div_div_cancel₀ pos.ne', parts]
  refine ⟨law, ?_⟩
  rw [← hw, law 2 (by norm_num) f half]
  unfold parts
  rw [show (4:ℝ) = 2^2 by norm_num, show (8:ℝ) = 2^3 by norm_num,
    show (32:ℝ) = 2^5 by norm_num, log_pow, log_pow, log_pow]
  norm_num
  constructor
  · ring
  constructor <;> ring

/-- The comparison flight may have any duration and starting velocity.
The same positive tank mass is present at both endpoints before halving. -/
theorem whatCounts {u T : ℝ} {m v : ℝ → ℝ} (f : Flight u T m v)
    (hu : 0 < u) (burn : m T < m 0)
    {s : ℝ} {M V : ℝ → ℝ} :
    (Flight u s M V → M 0 = m 0 → M s = m T → V s - V 0 = v T - v 0) ∧
    (Flight (2*u) s M V → M 0 = m 0 → M s = m T →
      V s - V 0 = 2*(v T - v 0) ∧ v T - v 0 < V s - V 0) ∧
    (Flight u s M V → M 0 = 2*m 0 → M s = 2*m T → V s - V 0 = v T - v 0) ∧
    (∀ tank : ℝ, 0 < tank → tank ≤ m T → Flight u s M V →
      M 0 = m 0 - tank/2 → M s = m T - tank/2 → v T - v 0 < V s - V 0) := by
  have pos := f.positive T (Set.right_mem_Icc.mpr f.duration)
  have ratio : 1 < m 0 / m T := (one_lt_div pos).mpr burn
  rw [(gain f).2.2]
  refine ⟨?_,?_,?_,?_⟩
  · intro g i e
    rw [(gain g).2.2, i, e]
  · intro g i e
    rw [(gain g).2.2, i, e]
    have := mul_pos hu (log_pos ratio)
    constructor <;> linarith
  · intro g i e
    rw [(gain g).2.2, i, e, mul_div_mul_left _ _ (by norm_num : (2:ℝ) ≠ 0)]
  · intro tank ht h g i e
    rw [(gain g).2.2, i, e]
    apply mul_lt_mul_of_pos_left _ hu
    apply Real.log_lt_log (by linarith : 0 < m 0 / m T)
    rw [div_lt_div_iff₀ pos (by linarith : 0 < m T - tank/2)]
    nlinarith [mul_lt_mul_of_pos_right burn ht]

theorem stages {u T S : ℝ} {m v M V : ℝ → ℝ} (hu : 0 < u)
    (first : Flight u T m v) (second : Flight u S M V)
    (start : m 0 = 90) (empty : m T = 30)
    (drop : M 0 = m T - 12) (noPush : V 0 = v T) (finish : M S = 6) :
    m 0 / m T = 3 ∧ M 0 = 18 ∧ M 0 / M S = 3 ∧
    V S - v 0 = u * log 9 ∧
    ∀ q : ℝ, 0 < q → (V S - v 0 = u * log q ↔ q = 9) := by
  have a : m 0 / m T = 3 := by rw [start,empty]; norm_num
  have b : M 0 = 18 := by linarith
  have c : M 0 / M S = 3 := by rw [b,finish]; norm_num
  have eq : V S - v 0 = u * log 9 := by
    rw [show (9:ℝ) = 3*3 by norm_num, log_mul (by norm_num) (by norm_num)]
    have h := (gain first).2.2
    have j := (gain second).2.2
    rw [a] at h
    rw [c, noPush] at j
    linarith
  refine ⟨a,b,c,eq,fun q hq => ?_⟩
  rw [eq, mul_right_inj' hu.ne']
  exact ⟨fun h => log_injOn_pos hq (by norm_num : (9:ℝ) ∈ Set.Ioi 0) h.symm,
    fun h => by rw [h]⟩

end
end Arche.Lessons.Astra.ClaimsDevPhysForceTwoBodiesThrowTheRoadAway2.Burns
