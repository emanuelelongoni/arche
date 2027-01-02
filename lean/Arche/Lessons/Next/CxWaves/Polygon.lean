import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Tactic

set_option autoImplicit false

/-!
Certificate for `x.ana.waves.polygon.solution`.

The corners are the values `z 0, …, z (n-1)` of a sequence of complex numbers, and `z n = z 0`;
later values do not matter.
-/

namespace Arche.Lessons.Next.CxWaves.Polygon

open Finset ComplexConjugate

/-- `ζ^m` for `ζ = e^{2πi/n}` and a natural number `m`, written `e^{2πi m/n}`. -/
noncomputable def ζ (n m : ℕ) : ℂ := Complex.exp (2 * Real.pi * m / n * Complex.I)

/-- The number `A` of the problem. -/
noncomputable def area (n : ℕ) (z : ℕ → ℂ) : ℝ :=
  1 / 2 * ∑ j ∈ range n, (conj (z j) * z (j + 1)).im

/-- Powers of `ζ`. -/
theorem ζ_add (n a b : ℕ) : ζ n (a + b) = ζ n a * ζ n b := by
  rw [ζ, ζ, ζ, ← Complex.exp_add]
  congr 1
  push_cast
  ring

/-- Powers of `ζ`. -/
theorem ζ_mul (n a b : ℕ) : ζ n (a * b) = ζ n a ^ b := by
  rw [ζ, ζ, ← Complex.exp_natCast_mul]
  congr 1
  push_cast
  ring

/-- `ζ^m` in terms of the real angle `2πm/n`. -/
theorem ζ_eq (n m : ℕ) : ζ n m = Complex.exp (((2 * Real.pi * m / n : ℝ) : ℂ) * Complex.I) := by
  rw [ζ]
  push_cast
  rfl

/-- `conj (ζ^m) ζ^m = 1`. -/
theorem ζ_conj (n m : ℕ) : conj (ζ n m) * ζ n m = 1 := by
  rw [Complex.conj_mul', ζ_eq, Complex.norm_exp_ofReal_mul_I]
  simp

/-- `ζ^n = 1`. -/
theorem ζ_full {n : ℕ} (hn : 0 < n) : ζ n n = 1 := by
  have : (n : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  rw [ζ, mul_div_assoc, div_self this, mul_one, Complex.exp_two_pi_mul_I]

/-- The numbers `ζ^k` with `0 ≤ k < n` are different. -/
theorem ζ_inj {n a b : ℕ} (ha : a < n) (hb : b < n) (h : ζ n a = ζ n b) : a = b := by
  have hn : 0 < n := by omega
  have h' := Complex.isPrimitiveRoot_exp n hn.ne'
  have e (m : ℕ) : ζ n m = Complex.exp (2 * Real.pi * Complex.I / n) ^ m := by
    rw [ζ, ← Complex.exp_natCast_mul]
    congr 1
    ring
  rw [e, e] at h
  exact h'.pow_inj ha hb h

/-- Step 1: the sum of `ζ^{jm}` over `j`, for a difference `m = b - a` of two indices. -/
theorem orth {n a b : ℕ} (ha : a < n) (hb : b < n) :
    ∑ j ∈ range n, conj (ζ n (j * a)) * ζ n (j * b) = if a = b then (n : ℂ) else 0 := by
  have hn : 0 < n := by omega
  have e (j : ℕ) : conj (ζ n (j * a)) * ζ n (j * b) = (conj (ζ n a) * ζ n b) ^ j := by
    rw [mul_comm j a, mul_comm j b, ζ_mul, ζ_mul, map_pow, mul_pow]
  simp only [e]
  split_ifs with h
  · subst h
    simp [ζ_conj]
  · have hne : conj (ζ n a) * ζ n b ≠ 1 := by
      intro h1
      refine h (ζ_inj ha hb ?_)
      linear_combination (-ζ n a) * h1 + ζ n b * ζ_conj n a
    rw [geom_sum_eq hne]
    have : (conj (ζ n a) * ζ n b) ^ n = 1 := by
      rw [mul_pow, ← map_pow, ← ζ_mul, ← ζ_mul, mul_comm a, mul_comm b, ζ_mul, ζ_mul, ζ_full hn]
      simp
    rw [this, sub_self, zero_div]

/-- Step 1: the numbers `w_j = ∑ d_k ζ^{jk}`. -/
noncomputable def wave (n : ℕ) (d : ℕ → ℂ) (j : ℕ) : ℂ := ∑ k ∈ range n, d k * ζ n (j * k)

/-- Step 1: every list of `n` numbers is a sum of waves, `z_j = ∑ c_k ζ^{jk}`. -/
theorem exists_coeff {n : ℕ} (z : ℕ → ℂ) : ∃ c : ℕ → ℂ, ∀ j < n, z j = wave n c j := by
  refine ⟨fun k => 1 / n * ∑ l ∈ range n, z l * conj (ζ n (l * k)), fun j hj => ?_⟩
  have hn : (n : ℂ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
  have h : wave n (fun k => 1 / n * ∑ l ∈ range n, z l * conj (ζ n (l * k))) j =
      1 / n * ∑ l ∈ range n, z l * ∑ k ∈ range n, conj (ζ n (k * l)) * ζ n (k * j) := by
    simp only [wave, mul_sum, sum_mul]
    rw [sum_comm]
    refine sum_congr rfl fun l _ => sum_congr rfl fun k _ => ?_
    rw [mul_comm k l, mul_comm k j]
    ring
  rw [h, sum_congr rfl fun l hl => by rw [orth (mem_range.1 hl) hj]]
  simp [hj]
  field_simp

/-- Step 1: multiplying out, `∑ conj(w_j) v_j = n ∑ conj(d_k) e_k`. -/
theorem parseval (n : ℕ) (d e : ℕ → ℂ) :
    ∑ j ∈ range n, conj (wave n d j) * wave n e j = n * ∑ k ∈ range n, conj (d k) * e k := by
  have h : ∑ j ∈ range n, conj (wave n d j) * wave n e j = ∑ k ∈ range n, ∑ l ∈ range n,
      conj (d k) * e l * ∑ j ∈ range n, conj (ζ n (j * k)) * ζ n (j * l) := by
    simp only [wave, map_sum, map_mul]
    simp only [sum_mul_sum]
    simp only [mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun k _ => ?_
    rw [sum_comm]
    refine sum_congr rfl fun l _ => sum_congr rfl fun j _ => ?_
    ring
  rw [h, mul_sum]
  refine sum_congr rfl fun k hk => ?_
  rw [sum_congr rfl fun l hl => by rw [orth (mem_range.1 hk) (mem_range.1 hl)]]
  simp only [mul_ite, mul_zero, sum_ite_eq, hk, ite_true]
  ring

/-- The second property of Step 1. -/
theorem parseval_sq (n : ℕ) (d : ℕ → ℂ) :
    ∑ j ∈ range n, ‖wave n d j‖ ^ 2 = n * ∑ k ∈ range n, ‖d k‖ ^ 2 := by
  have h := parseval n d d
  simp only [Complex.conj_mul'] at h
  exact_mod_cast h

/-- The waves of the next corner. -/
theorem wave_succ (n : ℕ) (c : ℕ → ℂ) (j : ℕ) :
    wave n c (j + 1) = wave n (fun k => c k * ζ n k) j := by
  refine sum_congr rfl fun k _ => ?_
  rw [add_mul, one_mul, ζ_add]
  ring

/-- The formula for the corners holds at `n` too. -/
theorem wave_full {n : ℕ} (hn : 0 < n) (c : ℕ → ℂ) : wave n c n = wave n c 0 := by
  refine sum_congr rfl fun k _ => ?_
  rw [ζ_mul, ζ_full hn]
  simp [ζ]

/-- `ζ^k` has the angle `2kθ` with `θ = π/n`. -/
theorem ζ_im (n k : ℕ) :
    (ζ n k).im = 2 * Real.sin (k * (Real.pi / n)) * Real.cos (k * (Real.pi / n)) := by
  rw [ζ_eq, Complex.exp_ofReal_mul_I_im, ← Real.sin_two_mul]
  congr 1
  ring

/-- `|ζ^k - 1|² = 4 sin² kθ`. -/
theorem ζ_sub_one (n k : ℕ) : ‖ζ n k - 1‖ ^ 2 = 4 * Real.sin (k * (Real.pi / n)) ^ 2 := by
  have h : 2 * Real.pi * k / n = 2 * (k * (Real.pi / n)) := by ring
  rw [ζ_eq, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
    Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im, h, Real.cos_two_mul, Real.sin_two_mul]
  simp only [Complex.one_re, Complex.one_im]
  linear_combination 4 * (Real.cos (k * (Real.pi / n)) ^ 2 - 1) *
    Real.sin_sq_add_cos_sq (k * (Real.pi / n))

variable {n : ℕ} {z c : ℕ → ℂ}

/-- The formula for `z_{j+1}`. -/
theorem next (hn : 0 < n) (hz : z n = z 0) (hc : ∀ j < n, z j = wave n c j) {j : ℕ} (hj : j < n) :
    z (j + 1) = wave n (fun k => c k * ζ n k) j := by
  rw [← wave_succ]
  rcases (Nat.succ_le_iff.2 hj).lt_or_eq with h | h
  · exact hc _ h
  · rw [Nat.succ_eq_add_one] at h
    rw [h, hz, hc 0 hn, wave_full hn]

/-- Step 2: the sum of the squares of the sides. -/
theorem sides (hn : 0 < n) (hz : z n = z 0) (hc : ∀ j < n, z j = wave n c j) :
    ∑ j ∈ range n, ‖z (j + 1) - z j‖ ^ 2 =
      4 * n * ∑ k ∈ range n, ‖c k‖ ^ 2 * Real.sin (k * (Real.pi / n)) ^ 2 := by
  have h : ∀ j ∈ range n, ‖z (j + 1) - z j‖ ^ 2 = ‖wave n (fun k => c k * (ζ n k - 1)) j‖ ^ 2 := by
    intro j hj
    rw [next hn hz hc (mem_range.1 hj), hc j (mem_range.1 hj), wave, wave, wave, ← sum_sub_distrib]
    congr 2
    exact sum_congr rfl fun k _ => by ring
  rw [sum_congr rfl h, parseval_sq, mul_sum, mul_sum]
  refine sum_congr rfl fun k _ => ?_
  rw [norm_mul, mul_pow, ζ_sub_one]
  ring

/-- Step 2: the area. -/
theorem area_eq (hn : 0 < n) (hz : z n = z 0) (hc : ∀ j < n, z j = wave n c j) :
    area n z = n * ∑ k ∈ range n,
      ‖c k‖ ^ 2 * (Real.sin (k * (Real.pi / n)) * Real.cos (k * (Real.pi / n))) := by
  have h : ∑ j ∈ range n, conj (z j) * z (j + 1) =
      ∑ k ∈ range n, ((n * ‖c k‖ ^ 2 : ℝ) : ℂ) * ζ n k := by
    rw [sum_congr rfl fun j hj => by
      rw [next hn hz hc (mem_range.1 hj), hc j (mem_range.1 hj)], parseval, mul_sum]
    refine sum_congr rfl fun k _ => ?_
    push_cast
    rw [← Complex.conj_mul']
    ring
  rw [area, ← Complex.im_sum, h, Complex.im_sum, mul_sum, mul_sum]
  refine sum_congr rfl fun k _ => ?_
  rw [Complex.im_ofReal_mul, ζ_im]
  ring

/-- For `n ≥ 3` the angle `π/n` lies strictly between `0` and `π/2`. -/
theorem angle (hn : 3 ≤ n) : 0 < Real.pi / n ∧ Real.pi / n < Real.pi / 2 := by
  have h : (3 : ℝ) ≤ n := by exact_mod_cast hn
  exact ⟨by positivity, div_lt_div_of_pos_left Real.pi_pos (by norm_num) (by linarith)⟩

/-- Step 3: the difference of the two sides of (a). -/
theorem difference (hn : 3 ≤ n) (hz : z n = z 0) (hc : ∀ j < n, z j = wave n c j) :
    ∑ j ∈ range n, ‖z (j + 1) - z j‖ ^ 2 - 4 * Real.tan (Real.pi / n) * area n z =
      4 * n / Real.cos (Real.pi / n) * ∑ k ∈ range n,
        ‖c k‖ ^ 2 * (Real.sin (k * (Real.pi / n)) * Real.sin ((k - 1) * (Real.pi / n))) := by
  obtain ⟨h0, h1⟩ := angle hn
  have hcos : Real.cos (Real.pi / n) ≠ 0 :=
    (Real.cos_pos_of_mem_Ioo ⟨by linarith, h1⟩).ne'
  rw [sides (by omega) hz hc, area_eq (by omega) hz hc, Real.tan_eq_sin_div_cos, mul_sum, mul_sum,
    mul_sum, mul_sum, ← sum_sub_distrib]
  refine sum_congr rfl fun k _ => ?_
  rw [sub_mul, one_mul, Real.sin_sub]
  field_simp

/-- Step 3: the terms are not negative, and positive for `k ≥ 2` and `c_k ≠ 0`. -/
theorem sines (hn : 3 ≤ n) {k : ℕ} (hk : k < n) :
    0 ≤ Real.sin (k * (Real.pi / n)) * Real.sin ((k - 1) * (Real.pi / n)) ∧
    (2 ≤ k → 0 < Real.sin (k * (Real.pi / n)) * Real.sin ((k - 1) * (Real.pi / n))) := by
  obtain ⟨h0, -⟩ := angle hn
  have hn' : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hpi : n * (Real.pi / n) = Real.pi := by field_simp
  have hk' : (k : ℝ) < n := by exact_mod_cast hk
  have key : 1 ≤ k → 0 < Real.sin (k * (Real.pi / n)) := fun h1 => by
    have : (0 : ℝ) < k := by exact_mod_cast h1
    exact Real.sin_pos_of_pos_of_lt_pi (by positivity) (by nlinarith)
  have pos : 2 ≤ k → 0 < Real.sin (k * (Real.pi / n)) * Real.sin ((k - 1) * (Real.pi / n)) := by
    intro h2
    have : (2 : ℝ) ≤ k := by exact_mod_cast h2
    exact mul_pos (key (by omega))
      (Real.sin_pos_of_pos_of_lt_pi (mul_pos (by linarith) h0) (by nlinarith))
  refine ⟨?_, pos⟩
  rcases Nat.lt_or_ge k 2 with h | h
  · interval_cases k <;> simp
  · exact (pos h).le

/-- Part (a) with its case of equality. -/
theorem part_a (hn : 3 ≤ n) (hz : z n = z 0) :
    4 * Real.tan (Real.pi / n) * area n z ≤ ∑ j ∈ range n, ‖z (j + 1) - z j‖ ^ 2 ∧
    (∑ j ∈ range n, ‖z (j + 1) - z j‖ ^ 2 = 4 * Real.tan (Real.pi / n) * area n z ↔
      ∃ c d : ℂ, ∀ j < n, z j = c + d * Complex.exp (2 * Real.pi * Complex.I * j / n)) := by
  obtain ⟨h0, h1⟩ := angle hn
  have hn' : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hq : 0 < 4 * n / Real.cos (Real.pi / n) :=
    div_pos (by positivity) (Real.cos_pos_of_mem_Ioo ⟨by linarith, h1⟩)
  have nonneg (c : ℕ → ℂ) : ∀ k ∈ range n, 0 ≤ ‖c k‖ ^ 2 *
      (Real.sin (k * (Real.pi / n)) * Real.sin ((k - 1) * (Real.pi / n))) :=
    fun k hk => mul_nonneg (sq_nonneg _) (sines hn (mem_range.1 hk)).1
  have two (c : ℕ → ℂ) (h : ∀ k < n, 2 ≤ k → c k = 0) (j : ℕ) :
      wave n c j = c 0 + c 1 * Complex.exp (2 * Real.pi * Complex.I * j / n) := by
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
    rw [wave, sum_range_succ', sum_range_succ', sum_eq_zero fun k hk => by
      rw [h (k + 1 + 1) (by have := mem_range.1 hk; omega) (by omega), zero_mul]]
    have e : ζ (m + 2) (j * (0 + 1)) =
        Complex.exp (2 * Real.pi * Complex.I * j / ((m + 2 : ℕ) : ℂ)) := by
      rw [ζ]
      congr 1
      push_cast
      ring
    rw [e]
    simp [ζ]
    ring
  obtain ⟨c, hc⟩ := exists_coeff (n := n) z
  have hd := difference hn hz hc
  refine ⟨?_, ?_, ?_⟩
  · have := mul_nonneg hq.le (sum_nonneg (nonneg c))
    linarith
  · intro he
    rw [he, sub_self, eq_comm, mul_eq_zero, or_iff_right hq.ne', sum_eq_zero_iff_of_nonneg
      (nonneg c)] at hd
    refine ⟨c 0, c 1, fun j hj => ?_⟩
    rw [hc j hj, two c fun k hk h2 => ?_]
    have := hd k (mem_range.2 hk)
    rw [mul_eq_zero, or_iff_left ((sines hn hk).2 h2).ne'] at this
    simpa using this
  · rintro ⟨a, d, h⟩
    -- here the coefficients are `a`, `d`, and `0` for `k ≥ 2`
    let c' : ℕ → ℂ := fun k => if k = 0 then a else if k = 1 then d else 0
    have hc' : ∀ j < n, z j = wave n c' j := fun j hj => by
      rw [h j hj, two c' fun k _ h2 => by simp only [c']; rw [ite_eq_right (by omega), ite_eq_right (by omega)]]
      simp [c']
    have hd' := difference hn hz hc'
    have h0 : ∑ k ∈ range n, ‖c' k‖ ^ 2 *
        (Real.sin (k * (Real.pi / n)) * Real.sin ((k - 1) * (Real.pi / n))) = 0 := by
      refine sum_eq_zero fun k _ => ?_
      rcases Nat.lt_or_ge k 2 with h2 | h2
      · interval_cases k <;> simp
      · simp only [c']
        rw [ite_eq_right (by omega), ite_eq_right (by omega)]
        simp
    rw [h0, mul_zero] at hd'
    linarith

/-- `x.ana.waves.polygon.solution`: the inequality (a), its case of equality, and the inequality
(b) for polygons with equal sides. For `d ≠ 0` the polygon of the case of equality is regular: its
corners are different and lie on a circle, and one step is a turn by `2π/n` about the centre. -/
theorem solution (n : ℕ) (hn : 3 ≤ n) (z : ℕ → ℂ) (hz : z n = z 0) :
    (4 * Real.tan (Real.pi / n) * area n z ≤ ∑ j ∈ range n, ‖z (j + 1) - z j‖ ^ 2) ∧
    (∑ j ∈ range n, ‖z (j + 1) - z j‖ ^ 2 = 4 * Real.tan (Real.pi / n) * area n z ↔
      ∃ c d : ℂ, ∀ j < n, z j = c + d * Complex.exp (2 * Real.pi * Complex.I * j / n)) ∧
    (∀ c d : ℂ, d ≠ 0 →
      (∀ j < n, z j = c + d * Complex.exp (2 * Real.pi * Complex.I * j / n)) →
      (∀ i < n, ∀ j < n, z i = z j → i = j) ∧ (∀ j < n, ‖z j - c‖ = ‖d‖) ∧
      ∀ j < n, z (j + 1) - c = Complex.exp (2 * Real.pi * Complex.I / n) * (z j - c)) ∧
    (∀ ℓ : ℝ, (∀ j < n, ‖z (j + 1) - z j‖ = ℓ) →
      4 * n * Real.tan (Real.pi / n) * area n z ≤ (∑ j ∈ range n, ‖z (j + 1) - z j‖) ^ 2) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  refine ⟨(part_a hn hz).1, (part_a hn hz).2, ?_, ?_⟩
  · intro c d hd h
    have e (j : ℕ) : Complex.exp (2 * Real.pi * Complex.I * j / n) = ζ n j := by
      rw [ζ]
      congr 1
      ring
    simp only [e] at h
    refine ⟨fun i hi j hj hij => ?_, fun j hj => ?_, fun j hj => ?_⟩
    · rw [h i hi, h j hj] at hij
      exact ζ_inj hi hj (mul_left_cancel₀ hd (add_left_cancel hij))
    · rw [h j hj, add_sub_cancel_left, norm_mul, ζ_eq, Complex.norm_exp_ofReal_mul_I, mul_one]
    · have h1 : Complex.exp (2 * Real.pi * Complex.I / n) = ζ n 1 := by
        rw [← e]
        simp
      have h2 : z (j + 1) = c + d * ζ n (j + 1) := by
        rcases (Nat.succ_le_iff.2 hj).lt_or_eq with hlt | heq
        · exact h _ hlt
        · rw [Nat.succ_eq_add_one] at heq
          rw [heq, hz, h 0 (by omega), ζ_full (by omega)]
          simp [ζ]
      rw [h1, h2, h j hj, ζ_add]
      ring
  · intro ℓ hℓ
    have h1 : ∑ j ∈ range n, ‖z (j + 1) - z j‖ = n * ℓ := by
      rw [sum_congr rfl fun j hj => hℓ j (mem_range.1 hj)]
      simp
    have h2 : ∑ j ∈ range n, ‖z (j + 1) - z j‖ ^ 2 = n * ℓ ^ 2 := by
      rw [sum_congr rfl fun j hj => by rw [hℓ j (mem_range.1 hj)]]
      simp
    have h3 := mul_le_mul_of_nonneg_left (part_a hn hz).1 hn'.le
    rw [h2] at h3
    rw [h1]
    linarith

end Arche.Lessons.Next.CxWaves.Polygon
