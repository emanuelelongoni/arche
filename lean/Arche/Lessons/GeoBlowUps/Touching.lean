import Arche.Lessons.GeoBlowUps.Points

/-! Two branches with a long contact: one blow-up need not lower the order. -/

open Filter Topology Polynomial
namespace Arche.Lessons.GeoBlowUps.Touching
open Shared Points
noncomputable section

/-- The refuted claim: the order drops at every point of the exceptional curve. -/
def Claim : Prop := ∀ (F : ℂ × ℂ → ℂ) (m : ℕ), HasOrder F 0 m → 2 ≤ m → Reduced F →
  ∀ e k, HasOrder (chart F m e) (base e) k → k < m

/-- `y ^ 2 - x ^ 4` is reduced. A square factor would vanish on the branch `y = x ^ 2`, but there the
derivative `2 y` in the direction of `y` is not `0`. -/
lemma reduced : Reduced (two 1 2 4) := by
  rintro ⟨G, H, aG, aH, G0, e⟩
  have o := two_order (u := 1) one_ne_zero (a := 2) (b := 4) (by norm_num) (by norm_num)
  -- the cofactor is a unit, because the order is `2`
  have big {K : ℂ × ℂ → ℂ} (a : AnalyticAt ℂ K 0) (K0 : K 0 = 0) : K =O[𝓝 0] fun z => ‖z‖ := by
    simpa [K0] using a.differentiableAt.hasFDerivAt.isBigO_sub.norm_right
  have H0 : H 0 ≠ 0 := by
    intro H0
    refine ((hasOrder_iff (two_analytic _ _ _ _) _).mp o).2 ?_
    have := ((big aG G0).pow 2).mul (big aH H0)
    refine (show two 1 2 4 =ᶠ[𝓝 0] fun z => G z ^ 2 * H z from e).trans_isBigO ?_
    simpa [pow_succ] using this
  -- a point of the branch near `0`
  have t : Tendsto (fun x : ℂ => (x, x ^ 2)) (𝓝[≠] 0) (𝓝 0) := by
    have : Continuous fun x : ℂ => (x, x ^ 2) := by fun_prop
    have := this.tendsto 0
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow] at this
    exact this.mono_left nhdsWithin_le_nhds
  obtain ⟨x, ⟨ex, hH, dG, dH⟩, x0⟩ := ((t.eventually ((eventually_eventually_nhds.mpr e).and
    ((aH.continuousAt.eventually_ne H0).and (aG.eventually_analyticAt.and aH.eventually_analyticAt)))).and
    self_mem_nhdsWithin).exists
  have g0 : G (x, x ^ 2) = 0 := by
    have := ex.self_of_nhds
    simp only [two] at this
    have : G (x, x ^ 2) ^ 2 * H (x, x ^ 2) = 0 := by rw [← this]; ring
    simpa [hH] using this
  let l : ℂ → ℂ × ℂ := fun y => (x, y)
  have dl : DifferentiableAt ℂ l (x ^ 2) := by fun_prop
  have hG : DifferentiableAt ℂ (fun y => G (l y)) (x ^ 2) := dG.differentiableAt.comp (x ^ 2) dl
  have hH' : DifferentiableAt ℂ (fun y => H (l y)) (x ^ 2) := dH.differentiableAt.comp (x ^ 2) dl
  have d1 : HasDerivAt (fun y => two 1 2 4 (l y)) (2 * x ^ 2) (x ^ 2) := by
    have := ((hasDerivAt_id (x ^ 2)).pow 2).sub_const (x ^ 4)
    simpa [two, l] using this
  have d2 := (hG.hasDerivAt.pow 2).mul hH'.hasDerivAt
  have d3 := d2.congr_of_eventuallyEq (f₁ := fun y => two 1 2 4 (l y))
    (dl.continuousAt.tendsto.eventually ex)
  have := d1.unique d3
  simp [l, g0] at this
  exact x0 this

/-- The second blow-up separates the branches: the order is `2` at one point and then `1`. -/
lemma second : strict (two 1 2 2) 2 = two 1 2 0 ∧
    (∀ e, chart (two 1 2 2) 2 e (base e) = 0 ↔ e = some 1 ∨ e = some (-1)) ∧
    HasOrder (two 1 2 0) (0, 1) 1 ∧ HasOrder (two 1 2 0) (0, -1) 1 := by
  refine ⟨two_strict one_ne_zero (by norm_num) le_rfl, fun e => ?_, ?_, ?_⟩
  · rw [chart_base, two_form]
    cases e with
    | none => simp [dir]
    | some c => simp [dir, sub_eq_zero]
  · refine order_of (two_analytic _ _ _ _) (fun z => C (2 * z.2) * X + C (z.2 ^ 2) * X ^ 2)
      (fun z lam => by simp [two]; ring) (fun k hk z => ?_) ⟨(0, 1), ?_⟩
    · obtain rfl : k = 0 := by omega
      simp
    · simp [coeff_X_pow]
  · refine order_of (two_analytic _ _ _ _) (fun z => C (-2 * z.2) * X + C (z.2 ^ 2) * X ^ 2)
      (fun z lam => by simp [two]; ring) (fun k hk z => ?_) ⟨(0, 1), ?_⟩
    · obtain rfl : k = 0 := by omega
      simp
    · simp [coeff_X_pow]

/-- geo.blow-ups.false-one.witness. The function `y ^ 2 - x ^ 4 = (y - x ^ 2) (y + x ^ 2)` is reduced and
has the order `2`; its strict transform is `t ^ 2 - x ^ 2`, which has the order `2` again at
`x = t = 0`. So the claim is false. The second blow-up separates the two branches. -/
theorem refuted : (∀ x y, two 1 2 4 (x, y) = (y - x ^ 2) * (y + x ^ 2)) ∧
    HasOrder (two 1 2 4) 0 2 ∧ Reduced (two 1 2 4) ∧
    (∀ x t, chart (two 1 2 4) 2 (some 0) (x, t) = t ^ 2 - x ^ 2) ∧
    HasOrder (chart (two 1 2 4) 2 (some 0)) (base (some 0)) 2 ∧ ¬ Claim ∧
    (∀ e, chart (two 1 2 2) 2 e (base e) = 0 ↔ e = some 1 ∨ e = some (-1)) ∧
    HasOrder (chart (two 1 2 2) 2 (some 1)) (base (some 1)) 1 ∧
    HasOrder (chart (two 1 2 2) 2 (some (-1))) (base (some (-1))) 1 := by
  have o : HasOrder (two 1 2 4) 0 2 := two_order (u := 1) one_ne_zero (a := 2) (b := 4) (by norm_num) (by norm_num)
  have c : chart (two 1 2 4) 2 (some 0) = two 1 2 2 := two_strict one_ne_zero (by norm_num) (by norm_num)
  have o' : HasOrder (chart (two 1 2 4) 2 (some 0)) (base (some 0)) 2 := by
    rw [c]; exact two_order (u := 1) one_ne_zero (a := 2) (b := 2) (by norm_num) (by norm_num)
  obtain ⟨s, p, q, r⟩ := second
  refine ⟨fun x y => by simp only [two]; ring, o, reduced, fun x t => by rw [c]; simp [two], o',
    fun h => lt_irrefl 2 (h _ 2 o le_rfl reduced (some 0) 2 o'), p, ?_, ?_⟩
  · rw [show chart (two 1 2 2) 2 (some 1) = two 1 2 0 from s]; exact q
  · rw [show chart (two 1 2 2) 2 (some (-1)) = two 1 2 0 from s]; exact r
end
end Arche.Lessons.GeoBlowUps.Touching
