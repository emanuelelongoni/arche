import Arche.Lessons.ExplicitFormula.Formula

/-!
Certificate for the treatise "The primes": the formula of Riemann and von Mangoldt for `1 < x < 2`.
The certificate `Arche.Lessons.ExplicitFormula.Formula.formula` has `x ≥ 2`, with a bound that is
uniform in `x`. Here `x` stays fixed, and the same shift of the line, taken from there, works for
every `x > 1`. Below `2` the staircase `ψ` is `0`, and the integral over the line tends to `0`.
-/

open Set Filter Complex MeasureTheory
open scoped Topology Real ArithmeticFunction.vonMangoldt
noncomputable section
namespace Arche.Developments.Treatises.Primes4
open Arche.Lessons Arche.Lessons.ExplicitFormula
open Symmetry Zeros FormulaSum FormulaShift Formula
local notation "ζ" => riemannZeta

variable {x T : ℝ}

/-- A horizontal side `-U ≤ σ ≤ c` at the height `±T'`. -/
lemma horizontal {T' c U A B : ℝ} {t : ℝ} (hx : 1 < x) (hT : 0 < T') (ht : |t| = T')
    (hU : 1 < U) (hc : -1 < c) (cont : ∀ σ ∈ Icc (-U) c, ContinuousAt (g x) (σ + t * I))
    (hA : 0 ≤ A) (hB : 0 ≤ B)
    (h1 : ∀ σ : ℝ, -1 ≤ σ → σ ≤ c → ‖deriv ζ (σ + t * I) / ζ (σ + t * I)‖ ≤ A * T')
    (h2 : ∀ σ : ℝ, σ ≤ -1 → ‖deriv ζ (σ + t * I) / ζ (σ + t * I)‖ ≤ B * ‖(σ + t * I : ℂ)‖) :
    ‖∫ σ in (-U)..c, g x (σ + t * I)‖ ≤ (A * x ^ c + B) / Real.log x := by
  have x0 : 0 < x := by linarith
  have lx := Real.log_pos hx
  have ii : ∀ a b : ℝ, -U ≤ a → a ≤ b → b ≤ c →
      IntervalIntegrable (fun σ : ℝ => g x (σ + t * I)) volume a b := fun a b h1 h2 h3 =>
    ContinuousOn.intervalIntegrable fun σ hσ => by
      rw [uIcc_of_le h2] at hσ
      exact (ContinuousAt.comp (g := g x) (f := fun σ : ℝ => (σ : ℂ) + t * I)
        (cont σ ⟨h1.trans hσ.1, hσ.2.trans h3⟩) (by fun_prop)).continuousWithinAt
  have pi (a b : ℝ) : IntervalIntegrable (fun σ : ℝ => x ^ σ) volume a b :=
    Continuous.intervalIntegrable (by fun_prop (disch := positivity)) _ _
  have nT (σ : ℝ) : T' ≤ ‖(σ + t * I : ℂ)‖ := by
    simpa [ht] using abs_im_le_norm (σ + t * I : ℂ)
  have gn (σ : ℝ) : ‖g x (σ + t * I)‖ =
      ‖deriv ζ (σ + t * I) / ζ (σ + t * I)‖ * (x ^ σ / ‖(σ + t * I : ℂ)‖) := by
    rw [g, norm_mul, norm_neg, Perron.fNorm x0]; simp
  rw [← intervalIntegral.integral_add_adjacent_intervals (ii (-U) (-1) le_rfl (by linarith) hc.le)
    (ii (-1) c (by linarith) hc.le le_rfl)]
  have a1 : ‖∫ σ in (-U)..(-1), g x (σ + t * I)‖ ≤ ∫ σ in (-U)..(-1), B * x ^ σ := by
    refine intervalIntegral.norm_integral_le_of_norm_le (by linarith) (.of_forall fun σ hσ => ?_)
      ((pi _ _).const_mul _)
    have p := hT.trans_le (nT σ)
    rw [gn]
    calc _ ≤ B * ‖(σ + t * I : ℂ)‖ * (x ^ σ / ‖(σ + t * I : ℂ)‖) := by gcongr; exact h2 σ hσ.2
      _ = _ := by field_simp
  have a2 : ‖∫ σ in (-1)..c, g x (σ + t * I)‖ ≤ ∫ σ in (-1)..c, A * x ^ σ := by
    refine intervalIntegral.norm_integral_le_of_norm_le hc.le (.of_forall fun σ hσ => ?_)
      ((pi _ _).const_mul _)
    rw [gn]
    calc _ ≤ A * T' * (x ^ σ / T') := by
          gcongr; exacts [h1 σ hσ.1.le hσ.2, nT σ]
      _ = _ := by field_simp
  rw [intervalIntegral.integral_const_mul, Perron.powInt x0 (by linarith)] at a1 a2
  have q1 : x ^ (-1 : ℝ) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by norm_num)
  have q2 : 0 ≤ x ^ (-U) := by positivity
  have q3 : 0 ≤ x ^ (-1 : ℝ) := by positivity
  refine (norm_add_le _ _).trans ((add_le_add a1 a2).trans ?_)
  rw [← mul_div_assoc, ← mul_div_assoc, ← add_div]
  refine div_le_div_of_nonneg_right ?_ (by linarith)
  nlinarith

/-- The integral over the line with the real part `c`, moved to the left past all zeros. -/
theorem shift : ∃ C : ℝ, 0 < C ∧ ∀ x c T T' : ℝ, 1 < x → 1 < c → c < 5 / 2 → 10 ≤ T → T ≤ T' →
    T' ≤ T + 1 → ∀ K : ℝ, 0 ≤ K → (∀ s : ℂ, |s.im| = T' → -1 ≤ s.re → s.re ≤ 3 →
      ζ s ≠ 0 ∧ ‖deriv ζ s / ζ s‖ ≤ K * Real.log T ^ 2) →
    ‖line x c T' - side x T'‖ ≤
      (K * Real.log T ^ 2 / T' * x ^ c + C * Real.log T / T) / Real.log x := by
  classical
  obtain ⟨C, C0, -, -, hC⟩ := zerosControl
  refine ⟨3 * C, by positivity, fun x c T T' hx c1 c2 hT t1 t2 K K0 hK => ?_⟩
  have x0 : 0 < x := by linarith
  have lx := Real.log_pos hx
  have T0 : 0 < T' := by linarith
  have L1 : 1 ≤ Real.log T := by
    rw [Real.le_log_iff_exp_le (by linarith)]; linarith [Real.exp_one_lt_d9]
  -- the zeros on the left and their distance
  have nzLeft {s : ℂ} (hs : s.re ≤ -1) (hd : ∀ n : ℕ, 1/4 ≤ ‖s - (-(2 * ((n : ℂ) + 1)))‖) :
      ζ s ≠ 0 := fun h => by
    obtain ⟨n, hn⟩ := (leftZeros (by linarith) (by rintro rfl; simp at hs; linarith)).mp h
    have := hd n
    rw [hn, sub_self, norm_zero] at this
    norm_num at this
  have dIm {s : ℂ} (hs : |s.im| = T') (n : ℕ) : 1/4 ≤ ‖s - (-(2 * ((n : ℂ) + 1)))‖ := by
    have := abs_im_le_norm (s - (-(2 * ((n : ℂ) + 1))))
    have e : (s - (-(2 * ((n : ℂ) + 1)))).im = s.im := by simp
    rw [e, hs] at this
    linarith
  have dRe (m : ℕ) {s : ℂ} (hs : s.re = -(2 * (m : ℝ) + 3)) (n : ℕ) :
      1/4 ≤ ‖s - (-(2 * ((n : ℂ) + 1)))‖ := by
    have := abs_re_le_norm (s - (-(2 * ((n : ℂ) + 1))))
    have e : (s - (-(2 * ((n : ℂ) + 1)))).re = ((2 * ((n : ℤ) - m) - 1 : ℤ) : ℝ) := by
      simp [hs]; ring
    rw [e, ← Int.cast_abs] at this
    have : (1 : ℤ) ≤ |2 * ((n : ℤ) - m) - 1| := Int.one_le_abs (by omega)
    have : (1 : ℝ) ≤ ((|2 * ((n : ℤ) - m) - 1| : ℤ) : ℝ) := by exact_mod_cast this
    linarith
  -- the bound on the horizontal sides
  let B := 3 * C * Real.log T / T
  have B0 : 0 ≤ B := by positivity
  have low {s : ℂ} (hs : |s.im| = T') (hr : s.re ≤ -1) : ‖deriv ζ s / ζ s‖ ≤ B * ‖s‖ := by
    refine (hC s hr (dIm hs)).trans ?_
    have n1 : T ≤ ‖s‖ := by rw [← hs] at t1; exact t1.trans (abs_im_le_norm s)
    have an := Real.log_div_self_antitoneOn (show Real.exp 1 ≤ 2 * T by
      linarith [Real.exp_one_lt_d9]) (show Real.exp 1 ≤ 2 * ‖s‖ by
      linarith [Real.exp_one_lt_d9]) (by linarith : 2 * T ≤ 2 * ‖s‖)
    have s0 : 0 < ‖s‖ := by linarith
    have l2 : Real.log (2 * T) ≤ 3 * Real.log T := by
      rw [Real.log_mul two_ne_zero (by linarith)]
      have := Real.log_le_log two_pos (by linarith : 2 ≤ T)
      linarith
    simp only at an
    rw [div_le_div_iff₀ (by positivity) (by positivity)] at an
    have : Real.log (2 * ‖s‖) * T ≤ 3 * Real.log T * ‖s‖ := by
      have : Real.log (2 * ‖s‖) * T ≤ Real.log (2 * T) * ‖s‖ := by linarith
      exact this.trans (by gcongr)
    simp only [B]
    rw [div_mul_eq_mul_div, le_div_iff₀ (by linarith)]
    nlinarith
  let A := K * Real.log T ^ 2 / T'
  have A0 : 0 ≤ A := by positivity
  have contH {t : ℝ} (ht : |t| = T') (σ : ℝ) (hσ : σ ≤ c) : ContinuousAt (g x) (σ + t * I) := by
    have im : |(σ + t * I : ℂ).im| = T' := by simpa using ht
    have ne (y : ℝ) : (σ + t * I : ℂ) ≠ y := fun h => by
      rw [h] at im; simp at im; linarith
    refine (gDiff x0 (by simpa using ne 0) (by simpa using ne 1) ?_).continuousAt
    rcases le_total σ (-1) with k | k
    · exact nzLeft (by simpa using k) (dIm im)
    · exact (hK _ im (by simpa using k) (by simp; linarith)).1
  have hor (m : ℕ) {t : ℝ} (ht : |t| = T') :
      ‖∫ σ in (-(2 * (m : ℝ) + 3))..(c), g x (σ + t * I)‖ ≤
        (A * x ^ c + B) / Real.log x := by
    refine horizontal hx T0 ht (by linarith [m.cast_nonneg (α := ℝ)]) (by linarith)
      (fun σ hσ => contH ht σ hσ.2) A0 B0 (fun σ h1 h2 => ?_) (fun σ h => ?_)
    · refine ((hK (σ + t * I) (by simpa using ht) (by simpa using h1)
        (by simp; linarith)).2).trans (le_of_eq ?_)
      simp only [A]; field_simp
    · exact low (by simpa using ht) (by simpa using h)
  -- the left side
  let D := C * (4 * T' * (1 + T'))
  have left' (m : ℕ) : ‖∫ y in (-T')..T', g x ((-(2 * (m : ℝ) + 3) : ℝ) + y * I)‖ ≤
      D * x⁻¹ ^ m := by
    let U := 2 * (m : ℝ) + 3
    have m0 := m.cast_nonneg (α := ℝ)
    have U3 : 3 ≤ U := by simp only [U]; linarith
    have := intervalIntegral.norm_integral_le_of_norm_le_const (a := -T') (b := T')
      (f := fun y : ℝ => g x ((-U : ℝ) + y * I)) (C := C * (2 * (1 + T')) * x⁻¹ ^ m) (fun y hy => by
        rw [uIoc_of_le (by linarith)] at hy
        let s : ℂ := (-U : ℝ) + y * I
        have sr : s.re = -U := by simp [s]
        have si : s.im = y := by simp [s]
        have b := hC s (by rw [sr]; linarith) (dRe m sr)
        have n1 : U ≤ ‖s‖ := by
          have := abs_re_le_norm s
          rwa [sr, abs_neg, abs_of_pos (by linarith)] at this
        have n2 : ‖s‖ ≤ U + T' := by
          have := norm_le_abs_re_add_abs_im s
          rw [sr, si, abs_neg, abs_of_pos (by linarith : 0 < U)] at this
          have : |y| ≤ T' := abs_le.mpr ⟨hy.1.le, hy.2⟩
          linarith
        have s0 : 0 < ‖s‖ := by linarith
        have l : Real.log (2 * ‖s‖) ≤ 2 * ‖s‖ := by
          have := Real.log_le_sub_one_of_pos (by positivity : 0 < 2 * ‖s‖); linarith
        have p : x ^ (-U) ≤ x⁻¹ ^ m := by
          rw [Real.rpow_neg x0.le, inv_pow]
          refine inv_anti₀ (by positivity) ?_
          rw [← Real.rpow_natCast]
          exact Real.rpow_le_rpow_of_exponent_le hx.le (by simp only [U]; linarith)
        change ‖g x s‖ ≤ _
        rw [g, norm_mul, norm_neg, Perron.fNorm x0, sr]
        calc _ ≤ C * (2 * ‖s‖) * (x⁻¹ ^ m / ‖s‖) := by
              gcongr; exact b.trans (by gcongr)
          _ = C * 2 * x⁻¹ ^ m := by field_simp
          _ ≤ _ := by
              have : (0 : ℝ) < x⁻¹ ^ m := by positivity
              gcongr; linarith)
    refine this.trans (le_of_eq ?_)
    rw [abs_of_pos (by linarith)]; simp only [D]; ring
  -- the rectangle
  have bound (m : ℕ) : ‖line x (c) T' - ∑ p ∈ insert 1 (insert 0 (box T' ∪ triv m)), res x p‖ ≤
      (A * x ^ c + B) / Real.log x + D * x⁻¹ ^ m := by
    have m0 := m.cast_nonneg (α := ℝ)
    have R := Shared.residue (f := g x) (a := -(2 * (m : ℝ) + 3)) (b := c) (c := -T') (d := T')
      (by linarith) (by linarith) (insert 1 (insert 0 (box T' ∪ triv m))) (res x) (by
        intro p hp
        simp only [Finset.mem_insert, Finset.mem_union] at hp
        rcases hp with rfl | rfl | h | h
        · refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> simp <;> linarith
        · refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> simp <;> linarith
        · obtain ⟨h1, h2⟩ := memBox.mp h
          have ne : |p.im| ≠ T' := fun k => (hK p k (by linarith [h1.2.1]) (by linarith [h1.2.2])).1 h1.1
          obtain ⟨a, b⟩ := abs_lt.mp (lt_of_le_of_ne h2 ne)
          exact ⟨⟨by linarith [h1.2.1], by linarith [h1.2.2]⟩, a, b⟩
        · obtain ⟨n, hn, rfl⟩ := memTriv.mp h
          have : (n : ℝ) ≤ m := by exact_mod_cast hn
          have := n.cast_nonneg (α := ℝ)
          refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> simp <;> linarith)
      (by
        rintro z ⟨⟨z1, z2⟩, z3, z4⟩ hz
        simp only [Finset.mem_insert, Finset.mem_union, not_or] at hz
        obtain ⟨h1, h0, hb, ht⟩ := hz
        refine gDiff x0 h0 h1 fun h => ?_
        rcases zeros h1 h with ⟨n, hn⟩ | hn
        · refine ht (memTriv.mpr ⟨n, ?_, hn⟩)
          rw [hn] at z1; simp at z1
          have : (n : ℝ) < m + 1 := by linarith
          have : n < m + 1 := by exact_mod_cast this
          omega
        · exact hb (memBox.mpr ⟨⟨h, hn⟩, abs_le.mpr ⟨z3, z4⟩⟩))
      (fun p _ => residues x0 p)
    rw [Shared.rect] at R
    have piC' := piC
    have e : line x (c) T' - ∑ p ∈ insert 1 (insert 0 (box T' ∪ triv m)), res x p =
        1 / (2 * π * I) * ((∫ σ in (-(2 * (m : ℝ) + 3))..(c), g x (σ + T' * I)) -
          (∫ σ in (-(2 * (m : ℝ) + 3))..(c), g x (σ + (-T' : ℝ) * I)) +
          I * ∫ y in (-T')..T', g x ((-(2 * (m : ℝ) + 3) : ℝ) + y * I)) := by
      have l : line x (c) T' = 1 / (2 * π * I) * (I * ∫ y in (-T')..T', g x (c + y * I)) := rfl
      have := I_ne_zero
      have t : ∑ p ∈ insert 1 (insert 0 (box T' ∪ triv m)), res x p = 1 / (2 * π * I) *
          (2 * π * I * ∑ p ∈ insert 1 (insert 0 (box T' ∪ triv m)), res x p) := by field_simp
      rw [l, t, ← R]; ring
    rw [e, norm_mul]
    have n : ‖(1 / (2 * π * I) : ℂ)‖ ≤ 1/2 := by
      have : ‖(1 / (2 * π * I) : ℂ)‖ = 1 / (2 * π) := by simp [abs_of_pos Real.pi_pos]
      rw [this]
      exact one_div_le_one_div_of_le two_pos (by linarith [Real.pi_gt_three])
    have h1 := hor m (t := T') (abs_of_pos T0)
    have h2 := hor m (t := -T') (by rw [abs_neg, abs_of_pos T0])
    have h3 := left' m
    have h4 := Perron.three (∫ σ in (-(2 * (m : ℝ) + 3))..(c), g x (σ + T' * I))
      (∫ σ in (-(2 * (m : ℝ) + 3))..(c), g x (σ + (-T' : ℝ) * I))
      (∫ y in (-T')..T', g x ((-(2 * (m : ℝ) + 3) : ℝ) + y * I))
    calc _ ≤ 1/2 * ((A * x ^ c + B) / Real.log x + (A * x ^ c + B) / Real.log x +
          D * x⁻¹ ^ m) := mul_le_mul n (h4.trans (by linarith)) (norm_nonneg _) (by norm_num)
      _ ≤ _ := by
          have : 0 ≤ D * x⁻¹ ^ m := by positivity
          linarith
  -- the limit
  have xi : |x⁻¹ ^ 2| < 1 := by
    rw [abs_of_nonneg (by positivity)]
    exact pow_lt_one₀ (by positivity) (inv_lt_one_of_one_lt₀ (by linarith)) two_ne_zero
  have ser : Tendsto (fun m : ℕ => ∑ n ∈ Finset.range (m + 1),
      (x⁻¹ ^ 2) ^ (n + 1) / (2 * ((n : ℝ) + 1))) atTop (𝓝 (-(1/2 * Real.log (1 - 1 / x ^ 2)))) := by
    have := (((Real.hasSum_pow_div_log_of_abs_lt_one xi).mul_left (1/2)).tendsto_sum_nat).comp
      (tendsto_add_atTop_nat 1)
    rw [show 1 - x⁻¹ ^ 2 = 1 - 1 / x ^ 2 by rw [inv_pow, one_div], mul_neg] at this
    refine this.congr fun m => Finset.sum_congr rfl fun n _ => ?_
    field_simp
  have lim : Tendsto (fun m : ℕ => ‖line x (c) T' -
      ∑ p ∈ insert 1 (insert 0 (box T' ∪ triv m)), res x p‖) atTop
      (𝓝 ‖line x (c) T' - (x - ∑ ρ ∈ box T', (ord ρ : ℂ) * ((x : ℂ) ^ ρ / ρ) -
      Real.log (2 * π) + ((-(1/2 * Real.log (1 - 1 / x ^ 2)) : ℝ) : ℂ))‖) := by
    refine (tendsto_const_nhds.sub ?_).norm
    simp_rw [residueSum x0]
    exact tendsto_const_nhds.add ((continuous_ofReal.tendsto _).comp ser)
  have up : Tendsto (fun m : ℕ => (A * x ^ c + B) / Real.log x + D * x⁻¹ ^ m) atTop
      (𝓝 ((A * x ^ c + B) / Real.log x + D * 0)) :=
    tendsto_const_nhds.add ((tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity)
      (inv_lt_one_of_one_lt₀ hx)).const_mul _)
  have fin := le_of_tendsto_of_tendsto' lim up bound
  rw [mul_zero, add_zero, ofReal_neg, ← sub_eq_add_neg] at fin
  exact fin

/-- Leaving out the zeros with `T < |γ| ≤ T'`. -/
lemma leaveOut : ∃ C : ℝ, 0 < C ∧ ∀ x T T' : ℝ, 1 < x → 10 ≤ T → T ≤ T' → T' ≤ T + 1 →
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

/-- For `1 < x < 2` the integral over the line with the real part `2` tends to `0`. -/
lemma lineSmall (h1 : 1 < x) (h2 : x < 2) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ T : ℝ, 0 < T → ‖line x 2 T‖ ≤ C / T := by
  have x0 : 0 < x := by linarith
  let m := Real.log (2 / x)
  have m0 : 0 < m := Real.log_pos (by rwa [lt_div_iff₀ x0, one_mul])
  have S : Summable fun n : ℕ => Λ n / (n : ℝ) ^ (2 : ℝ) := by
    refine ((AnalyticPrimes.Zeta.certificate (s := (2 : ℝ)) (by simp)).2.2.2.2.2.1.norm).congr
      fun n => ?_
    rw [norm_div, norm_real, Real.norm_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp
    rw [norm_natCast_cpow_of_pos hn, ofReal_re]
  have S0 : 0 ≤ ∑' n : ℕ, Λ n / (n : ℝ) ^ (2 : ℝ) := tsum_nonneg fun n =>
    div_nonneg ArithmeticFunction.vonMangoldt_nonneg (by positivity)
  refine ⟨(∑' n : ℕ, Λ n / (n : ℝ) ^ (2 : ℝ)) * (x ^ (2 : ℝ) / m), by positivity, fun T hT => ?_⟩
  have H := exchange (T := T) x0 one_lt_two
  rw [← H.tsum_eq]
  have B := S.mul_right (x ^ (2 : ℝ) / (m * T))
  refine (tsum_of_norm_bounded B.hasSum fun n => ?_).trans_eq ?_
  · rcases lt_or_ge n 2 with k | k
    · have : (Λ n : ℝ) = 0 := by interval_cases n <;> simp
      rw [this]; simp
    have n2 : (2 : ℝ) ≤ n := by exact_mod_cast k
    have n0 : (0 : ℝ) < n := by linarith
    have lt : x / n < 1 := by rw [div_lt_one n0]; linarith
    have P := (Perron.perron (c := 2) two_pos hT).1 (x / n) (by positivity) lt.ne
    rw [show Perron.δ (x / n) = 0 by simp [Perron.δ, lt.not_gt, lt.ne], ofReal_zero, sub_zero] at P
    have L : m ≤ |Real.log (x / n)| := by
      refine le_trans ?_ (neg_le_abs _)
      rw [← Real.log_inv, inv_div]
      exact Real.log_le_log (by positivity) (by gcongr)
    have Q : ‖Perron.J 2 T (x / n)‖ ≤ (x / n) ^ (2 : ℝ) * (1 / (T * m)) :=
      P.trans (mul_le_mul_of_nonneg_left ((min_le_right _ _).trans (by gcongr)) (by positivity))
    have l0 : (0 : ℝ) ≤ Λ n := ArithmeticFunction.vonMangoldt_nonneg
    rw [norm_mul, norm_real, Real.norm_of_nonneg l0]
    refine (mul_le_mul_of_nonneg_left Q l0).trans_eq ?_
    rw [Real.div_rpow x0.le n0.le]
    field_simp
  · rw [tsum_mul_right]; field_simp

/-- For `1 < x < 2` the right side of the formula, with the zeros up to the height `T`, tends to
`0`, the value of `ψ` there. -/
theorem formula (h1 : 1 < x) (h2 : x < 2) : Tendsto (side x) atTop (𝓝 0) := by
  obtain ⟨C1, c1, a1⟩ := lineSmall h1 h2
  obtain ⟨K, k0, a2⟩ := heights
  obtain ⟨C2, c2, a3⟩ := shift
  obtain ⟨C3, c3, a4⟩ := leaveOut
  have x0 : 0 < x := by linarith
  have lx := Real.log_pos h1
  have e0 : Tendsto (fun T : ℝ => T⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero
  have e1 : Tendsto (fun T : ℝ => Real.log T / T) atTop (𝓝 0) :=
    Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero
  have e2 : Tendsto (fun T : ℝ => Real.log T ^ 2 / T) atTop (𝓝 0) :=
    (Real.isLittleO_pow_log_id_atTop (n := 2)).tendsto_div_nhds_zero
  have lim := ((e0.const_mul C1).add (((e2.const_mul (K * x ^ (2 : ℝ))).add
    (e1.const_mul C2)).div_const (Real.log x))).add (e1.const_mul (C3 * x))
  simp only [mul_zero, add_zero, zero_div] at lim
  refine squeeze_zero_norm' ?_ lim
  filter_upwards [eventually_ge_atTop 10] with T hT
  obtain ⟨T', ⟨t1, t2⟩, hz⟩ := a2 T hT
  have T0 : 0 < T := by linarith
  have b1 := a1 T' (by linarith)
  have b2 := a3 x 2 T T' h1 one_lt_two (by norm_num) hT t1 t2 K k0.le hz
  have b3 := a4 x T T' h1 hT t1 t2
  have t : ‖side x T‖ ≤ ‖line x 2 T'‖ + ‖line x 2 T' - side x T'‖ + ‖side x T' - side x T‖ := by
    have e : side x T = line x 2 T' - (line x 2 T' - side x T') - (side x T' - side x T) := by ring
    calc ‖side x T‖ = ‖line x 2 T' - (line x 2 T' - side x T') - (side x T' - side x T)‖ :=
          congrArg norm e
      _ ≤ _ := (norm_sub_le _ _).trans (add_le_add_left (norm_sub_le _ _) _)
  have d1 : C1 / T' ≤ C1 * T⁻¹ := by rw [← div_eq_mul_inv]; gcongr
  have d2 : (K * Real.log T ^ 2 / T' * x ^ (2 : ℝ) + C2 * Real.log T / T) / Real.log x ≤
      (K * x ^ (2 : ℝ) * (Real.log T ^ 2 / T) + C2 * (Real.log T / T)) / Real.log x := by
    have q : K * Real.log T ^ 2 / T' * x ^ (2 : ℝ) ≤ K * Real.log T ^ 2 / T * x ^ (2 : ℝ) := by
      gcongr
    refine div_le_div_of_nonneg_right ?_ lx.le
    calc _ ≤ K * Real.log T ^ 2 / T * x ^ (2 : ℝ) + C2 * Real.log T / T := by linarith
      _ = _ := by ring
  have d3 : C3 * (x * Real.log T / T) = C3 * x * (Real.log T / T) := by ring
  linarith

end Arche.Developments.Treatises.Primes4
