import Mathlib
import Arche.Lessons.Conformal.Jensen

open Set Metric
noncomputable section
namespace Arche.Lessons.Conformal.ZeroCount
open Jensen

variable {f : ℂ → ℂ} {C c ρ : ℝ}

/-- A radius with `2r ≤ R ≤ 3r + 1` that is not the absolute value of a zero. -/
lemma radius (d : Differentiable ℂ f) (h0 : f 0 ≠ 0) {r : ℝ} (hr : 0 ≤ r) :
    ∃ R, 0 < R ∧ 2*r ≤ R ∧ R ≤ 3*r+1 ∧ ∀ z, ‖z‖ = R → f z ≠ 0 := by
  have fin := (finiteZeros (r := 3*r+1) (by positivity)
    (fun z _ => d.analyticAt z) h0).image norm
  obtain ⟨R, ⟨lo, hi⟩, hn⟩ := (Ioo_infinite (show 2*r < 3*r+1 by linarith)).exists_notMem_finite fin
  refine ⟨R, by linarith, lo.le, hi.le, fun z hz e => hn ⟨z, ⟨?_, e⟩, hz⟩⟩
  rw [mem_closedBall_zero_iff, hz]
  exact hi.le

/-- The mean of `ln |f|` on the circle is at most `ln C + c R^ρ`. -/
lemma mean (d : Differentiable ℂ f) (hC : 0 < C)
    (growth : ∀ z, ‖f z‖ ≤ C * Real.exp (c * ‖z‖ ^ ρ)) {R : ℝ} (hR : 0 < R)
    (edge : ∀ z, ‖z‖ = R → f z ≠ 0) :
    (2*Real.pi)⁻¹ * ∫ t in (0:ℝ)..2*Real.pi, Real.log ‖f (circleMap 0 R t)‖ ≤
      Real.log C + c * R ^ ρ := by
  have on (t : ℝ) : ‖circleMap 0 R t‖ = R := by simp [abs_of_pos hR]
  have ne (t : ℝ) : ‖f (circleMap 0 R t)‖ ≠ 0 := norm_ne_zero_iff.mpr (edge _ (on t))
  have cont : Continuous fun t => Real.log ‖f (circleMap 0 R t)‖ :=
    (d.continuous.comp (continuous_circleMap 0 R)).norm.log ne
  have le (t : ℝ) : Real.log ‖f (circleMap 0 R t)‖ ≤ Real.log C + c * R ^ ρ := by
    have h := Real.log_le_log (lt_of_le_of_ne (norm_nonneg _) (ne t).symm) (growth _)
    rwa [Real.log_mul hC.ne' (Real.exp_ne_zero _), Real.log_exp, on] at h
  have I := intervalIntegral.integral_mono (a := 0) (b := 2*Real.pi) (by positivity)
    (cont.intervalIntegrable (μ := MeasureTheory.volume) _ _)
    (continuous_const.intervalIntegrable _ _) le
  rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at I
  rw [inv_mul_le_iff₀ (by positivity)]
  exact I

/-- `(3r+1)^ρ` is at most a constant times `1 + r^ρ`. -/
lemma power (hρ : 0 < ρ) {r : ℝ} (hr : 0 ≤ r) : (3*r+1) ^ ρ ≤ 4 ^ ρ * (1 + r ^ ρ) := by
  have p4 : (0:ℝ) < 4 ^ ρ := by positivity
  have pr : 0 ≤ r ^ ρ := by positivity
  rcases le_total r 1 with h | h
  · refine (Real.rpow_le_rpow (by positivity) (show 3*r+1 ≤ 4 by linarith) hρ.le).trans ?_
    nlinarith
  · refine (Real.rpow_le_rpow (by positivity) (show 3*r+1 ≤ 4*r by linarith) hρ.le).trans ?_
    rw [Real.mul_rpow (by norm_num) hr]
    nlinarith

/-- Each zero with `|a| ≤ r` contributes at least `ln 2` to the sum in part (a). -/
lemma contribution (h0 : f 0 ≠ 0) {r R : ℝ} (h2 : 2*r ≤ R) (hR : 0 < R)
    {A B : Multiset ℂ} (hA : Listed f (closedBall 0 r) A) (hB : Listed f (ball 0 R) B) :
    A.card * Real.log 2 ≤ (B.map fun a => Real.log (R / ‖a‖)).sum := by
  classical
  have pos (a : ℂ) (h : f a = 0) : 0 < ‖a‖ := norm_pos_iff.mpr (by rintro rfl; exact h0 h)
  have sub : A ≤ B := by
    rw [Multiset.le_iff_count]
    intro z
    by_cases hz : z ∈ A
    · have zr := mem_closedBall_zero_iff.mp (hA.1 z hz)
      have zB : z ∈ ball (0 : ℂ) R := by
        rw [mem_ball_zero_iff]
        linarith [pos z (hA.zero hz)]
      exact_mod_cast ((hA.2 z (hA.1 z hz)).trans (hB.2 z zB).symm).le
    · rw [Multiset.count_eq_zero.mpr hz]
      exact Nat.zero_le _
  obtain ⟨D, rfl⟩ := Multiset.le_iff_exists_add.mp sub
  rw [Multiset.map_add, Multiset.sum_add]
  have s1 : A.card * Real.log 2 ≤ (A.map fun a => Real.log (R / ‖a‖)).sum := by
    have h := Multiset.card_nsmul_le_sum (s := A.map fun a => Real.log (R / ‖a‖))
      (a := Real.log 2) (by
        intro x hx
        obtain ⟨a, ha, rfl⟩ := Multiset.mem_map.mp hx
        refine Real.log_le_log two_pos ?_
        rw [le_div_iff₀ (pos a (hA.zero ha))]
        linarith [mem_closedBall_zero_iff.mp (hA.1 a ha)])
    rwa [Multiset.card_map, nsmul_eq_mul] at h
  have s2 : 0 ≤ (D.map fun a => Real.log (R / ‖a‖)).sum := by
    refine Multiset.sum_nonneg fun x hx => ?_
    obtain ⟨a, ha, rfl⟩ := Multiset.mem_map.mp hx
    have aB := Multiset.mem_add.mpr (.inr ha : a ∈ A ∨ a ∈ D)
    refine Real.log_nonneg ((one_le_div (pos a (hB.zero aB))).mpr ?_)
    exact (mem_ball_zero_iff.mp (hB.1 a aB)).le
  linarith

/-- ana.conformal.jensen.proof, Step 3, which is part (b). -/
theorem count (d : Differentiable ℂ f) (h0 : f 0 ≠ 0) (hC : 0 < C) (hc : 0 < c) (hρ : 0 < ρ)
    (growth : ∀ z, ‖f z‖ ≤ C * Real.exp (c * ‖z‖ ^ ρ)) :
    ∃ C' : ℝ, ∀ r, 0 ≤ r → ∀ A, Listed f (closedBall 0 r) A → (A.card : ℝ) ≤ C' * (1 + r ^ ρ) := by
  let K := |Real.log C - Real.log ‖f 0‖|
  refine ⟨(K + c * 4 ^ ρ) / Real.log 2, fun r hr A hA => ?_⟩
  obtain ⟨R, hR, h2, h3, edge⟩ := radius d h0 hr
  obtain ⟨B, hB⟩ := listing hR.le (fun z _ => d.analyticAt z) h0 ball_subset_closedBall
  have J := formula hR isOpen_univ (subset_univ _) d.differentiableOn h0 edge hB
  have m := mean d hC growth hR edge
  have s := contribution h0 h2 hR hA hB
  have n : A.card * Real.log 2 ≤ Real.log C + c * (3*r+1) ^ ρ - Real.log ‖f 0‖ := by
    have := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hR.le h3 hρ.le) hc.le
    linarith
  have l2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  rw [div_mul_eq_mul_div, le_div_iff₀ l2]
  have p := mul_le_mul_of_nonneg_left (power hρ hr) hc.le
  have k : Real.log C - Real.log ‖f 0‖ ≤ K := le_abs_self _
  have k0 : 0 ≤ K * r ^ ρ := mul_nonneg (abs_nonneg _) (by positivity)
  nlinarith

/-- ana.conformal.jensen.proof. `Listed f S A` says that the finite family `A` consists of the
zeros of `f` in `S`, each as often as its order says. Such a family exists in both parts, so the
sum in (a) and the number `A.card` in (b) are those of the text. -/
theorem jensen :
    (∀ (U : Set ℂ) (f : ℂ → ℂ) (R : ℝ), 0 < R → IsOpen U → closedBall 0 R ⊆ U →
      DifferentiableOn ℂ f U → f 0 ≠ 0 → (∀ z, ‖z‖ = R → f z ≠ 0) →
      (∃ A, Listed f (ball 0 R) A) ∧ ∀ A, Listed f (ball 0 R) A →
        1 / (2*Real.pi) * ∫ t in (0:ℝ)..2*Real.pi, Real.log ‖f (R * Complex.exp (t * Complex.I))‖ =
          Real.log ‖f 0‖ + (A.map fun a => Real.log (R / ‖a‖)).sum) ∧
    (∀ (f : ℂ → ℂ) (C c ρ : ℝ), Differentiable ℂ f → f 0 ≠ 0 → 0 < C → 0 < c → 0 < ρ →
      (∀ z, ‖f z‖ ≤ C * Real.exp (c * ‖z‖ ^ ρ)) →
      ∃ C' : ℝ, ∀ r, 0 ≤ r → (∃ A, Listed f (closedBall 0 r) A) ∧
        ∀ A, Listed f (closedBall 0 r) A → (A.card : ℝ) ≤ C' * (1 + r ^ ρ)) := by
  constructor
  · intro U f R hR o sub d h0 edge
    refine ⟨listing hR.le (fun z hz => d.analyticAt (o.mem_nhds (sub hz))) h0
      ball_subset_closedBall, fun A hA => ?_⟩
    have J := formula hR o sub d h0 edge hA
    simpa only [circleMap, zero_add, one_div] using J
  · intro f C c ρ d h0 hC hc hρ growth
    obtain ⟨C', h⟩ := count d h0 hC hc hρ growth
    exact ⟨C', fun r hr => ⟨listing hr (fun z _ => d.analyticAt z) h0 Subset.rfl, h r hr⟩⟩

end Arche.Lessons.Conformal.ZeroCount
