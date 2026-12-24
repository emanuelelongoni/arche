import Mathlib
import Arche.Lessons.ExplicitFormula.FormulaShift

/-! The explicit formula for the primes. Step 1 of the proof is in `FormulaSum.lean`, Steps 2 to 4
are in `FormulaShift.lean`. -/

open Set Filter Complex
open scoped Topology Real
noncomputable section
namespace Arche.Lessons.ExplicitFormula.Formula
open Zeros FormulaSum FormulaShift

/-- The right side of the formula without the error: the zeros in `box T` are those with
`0 < Re ρ < 1` and `|γ| ≤ T`, and `ord ρ` is the order of the zero `ρ`. -/
def side (x T : ℝ) : ℂ := x - ∑ ρ ∈ box T, (ord ρ : ℂ) * ((x : ℂ) ^ ρ / ρ) -
  Real.log (2 * π) - ((1/2 * Real.log (1 - 1 / x ^ 2) : ℝ) : ℂ)

/-- Leaving out the zeros with `T < |γ| ≤ T'`. -/
lemma leaveOut : ∃ C : ℝ, 0 < C ∧ ∀ x T T' : ℝ, 2 ≤ x → 10 ≤ T → T ≤ T' → T' ≤ T + 1 →
    ‖side x T' - side x T‖ ≤ C * (x * Real.log T / T) := by
  classical
  obtain ⟨C, C0, hA, -, -⟩ := zerosControl
  refine ⟨4 * C, by positivity, fun x T T' hx hT t1 t2 => ?_⟩
  have x0 : 0 < x := by linarith
  have T0 : 0 < T := by linarith
  have sub : box T ⊆ box T' := fun ρ h => by
    rw [memBox] at h ⊢; exact ⟨h.1, h.2.trans t1⟩
  have e : side x T' - side x T = -∑ ρ ∈ box T' \ box T, (ord ρ : ℂ) * ((x : ℂ) ^ ρ / ρ) := by
    rw [side, side, ← Finset.sum_sdiff sub]; ring
  have l : Real.log (T + 2) ≤ 2 * Real.log T := by
    rw [two_mul, ← Real.log_mul T0.ne' T0.ne']
    exact Real.log_le_log (by linarith) (by nlinarith)
  have cov : box T' \ box T ⊆ near T ∪ near (-T) := fun ρ h => by
    rw [Finset.mem_sdiff, memBox, memBox, not_and, not_le] at h
    obtain ⟨⟨h1, h2⟩, h3⟩ := h
    have h3 := h3 h1
    rw [Finset.mem_union, memNear, memNear]
    rcases le_total 0 ρ.im with k | k
    · rw [abs_of_nonneg k] at h2 h3
      exact .inl ⟨h1, abs_le.mpr ⟨by linarith, by linarith⟩⟩
    · rw [abs_of_nonpos k] at h2 h3
      exact .inr ⟨h1, abs_le.mpr ⟨by linarith, by linarith⟩⟩
  have num : ∑ ρ ∈ box T' \ box T, (ord ρ : ℝ) ≤ 4 * C * Real.log T := by
    have a := hA T
    have b := hA (-T)
    rw [abs_neg] at b
    rw [abs_of_pos T0] at a b
    have u : ∑ ρ ∈ near T ∪ near (-T), (ord ρ : ℝ) ≤
        ∑ ρ ∈ near T, (ord ρ : ℝ) + ∑ ρ ∈ near (-T), (ord ρ : ℝ) := by
      rw [← Finset.sum_union_inter]
      exact le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _)
    have v := Finset.sum_le_sum_of_subset_of_nonneg (f := fun ρ => (ord ρ : ℝ)) cov
      (fun _ _ _ => Nat.cast_nonneg _)
    have w := mul_le_mul_of_nonneg_left l C0.le
    linarith
  rw [e, norm_neg]
  calc _ ≤ ∑ ρ ∈ box T' \ box T, (ord ρ : ℝ) * (x / T) := by
        refine norm_sum_le_of_le _ fun ρ h => ?_
        rw [Finset.mem_sdiff, memBox, memBox, not_and, not_le] at h
        obtain ⟨⟨h1, h2⟩, h3⟩ := h
        rw [norm_mul, norm_div, Complex.norm_natCast, norm_cpow_eq_rpow_re_of_pos x0]
        have p : x ^ ρ.re ≤ x := by
          simpa using Real.rpow_le_rpow_of_exponent_le (by linarith : 1 ≤ x) h1.2.2.le
        have q : T ≤ ‖ρ‖ := (h3 h1).le.trans (abs_im_le_norm ρ)
        gcongr
    _ ≤ 4 * C * Real.log T * (x / T) := by
        rw [← Finset.sum_mul]; gcongr
    _ = _ := by ring

/-- nt.explicit.formula.proof -/
theorem formula :
    (∃ C : ℝ, 0 < C ∧ ∀ x T : ℝ, 2 ≤ x → 10 ≤ T → ‖(psi0 x : ℂ) - side x T‖ ≤
      C * (x * Real.log (x * T) ^ 2 / T + Real.log x * min 1 (x / (T * gap x)))) ∧
    ∀ x : ℝ, 2 ≤ x → Tendsto (fun T : ℝ => ∑ ρ ∈ box T, (ord ρ : ℂ) * ((x : ℂ) ^ ρ / ρ)) atTop
      (𝓝 (x - psi0 x - Real.log (2 * π) - ((1/2 * Real.log (1 - 1 / x ^ 2) : ℝ) : ℂ))) := by
  have A : ∃ C : ℝ, 0 < C ∧ ∀ x T : ℝ, 2 ≤ x → 10 ≤ T → ‖(psi0 x : ℂ) - side x T‖ ≤
      C * (x * Real.log (x * T) ^ 2 / T + Real.log x * min 1 (x / (T * gap x))) := by
    obtain ⟨C1, c1, h1⟩ := sumStep
    obtain ⟨K, k0, h2⟩ := heights
    obtain ⟨C2, c2, h3⟩ := shift
    obtain ⟨C3, c3, h4⟩ := leaveOut
    refine ⟨C1 + C2 * (K + 1) + C3, by positivity, fun x T hx hT => ?_⟩
    have x0 : 0 < x := by linarith
    have T0 : 0 < T := by linarith
    have g0 := gapPos x
    have lx := logPos hx
    obtain ⟨T', ⟨t1, t2⟩, hz⟩ := h2 T hT
    have a := h1 x T' hx (by linarith)
    have b := h3 x T T' hx hT t1 t2 K k0.le hz
    have c := h4 x T T' hx hT t1 t2
    have lT : 1 ≤ Real.log T := by
      rw [Real.le_log_iff_exp_le T0]; linarith [Real.exp_one_lt_d9]
    have L : Real.log (x * T) = Real.log x + Real.log T := Real.log_mul x0.ne' T0.ne'
    set l := Real.log (x * T)
    have m1 : Real.log x * min 1 (x / (T' * gap x)) ≤ Real.log x * min 1 (x / (T * gap x)) := by
      gcongr
    have m0 : 0 ≤ Real.log x * min 1 (x / (T * gap x)) := by positivity
    have q1 : x * Real.log x ^ 2 / T' ≤ x * l ^ 2 / T := by gcongr; linarith
    have q2 : x * Real.log T ^ 2 / T ≤ x * l ^ 2 / T := by gcongr; linarith
    have q3 : x * Real.log T / T ≤ x * l ^ 2 / T := by gcongr; nlinarith
    have t : ‖(psi0 x : ℂ) - side x T‖ ≤ ‖(psi0 x : ℂ) - line x (ab x) T'‖ +
        ‖line x (ab x) T' - side x T'‖ + ‖side x T' - side x T‖ := by
      rw [show (psi0 x : ℂ) - side x T = (psi0 x - line x (ab x) T') +
        (line x (ab x) T' - side x T') + (side x T' - side x T) by ring]
      exact norm_add₃_le
    have r1 := mul_le_mul_of_nonneg_left (add_le_add q1 m1) c1.le
    have r2 := mul_le_mul_of_nonneg_left q2 (by positivity : 0 ≤ C2 * (K + 1))
    have r3 := mul_le_mul_of_nonneg_left q3 c3.le
    have r4 : 0 ≤ (C2 * (K + 1) + C3) * (Real.log x * min 1 (x / (T * gap x))) := by positivity
    change ‖line x (ab x) T' - side x T'‖ ≤ _ at b
    linarith
  refine ⟨A, fun x hx => ?_⟩
  obtain ⟨C, C0, h⟩ := A
  have x0 : 0 < x := by linarith
  have g0 := gapPos x
  have up : Tendsto (fun T : ℝ => x * T) atTop atTop := tendsto_id.const_mul_atTop x0
  have e1 : Tendsto (fun T : ℝ => x * Real.log (x * T) ^ 2 / T) atTop (𝓝 0) := by
    have := ((Real.isLittleO_pow_log_id_atTop (n := 2)).tendsto_div_nhds_zero.comp up).const_mul
      (x ^ 2)
    rw [mul_zero] at this
    refine this.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with T hT
    simp only [Function.comp, id]; field_simp
  have e2 : Tendsto (fun T : ℝ => Real.log x * min 1 (x / (T * gap x))) atTop (𝓝 0) := by
    have : Tendsto (fun T : ℝ => x / (T * gap x)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_id.atTop_mul_const g0)
    simpa using ((tendsto_const_nhds (x := (1 : ℝ))).min this).const_mul (Real.log x)
  have e3 : Tendsto (fun T => (psi0 x : ℂ) - side x T) atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ (by simpa using (e1.add e2).const_mul C)
    filter_upwards [eventually_ge_atTop 10] with T hT using h x T hx hT
  have := e3.add_const ((x : ℂ) - psi0 x - Real.log (2 * π) -
    ((1/2 * Real.log (1 - 1 / x ^ 2) : ℝ) : ℂ))
  rw [zero_add] at this
  exact this.congr fun T => by rw [side]; ring

end Arche.Lessons.ExplicitFormula.Formula
