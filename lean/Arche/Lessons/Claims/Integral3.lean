import Mathlib

/-!
Certificates for claims of the inquiry on the Riemann integral (batch Integral3): the shadow of a
cube, the lantern of Schwarz, lengths under limits, the pizza, the snow plough, a symmetric
integral, and rectangles with a whole side.
-/

namespace Arche.Lessons.Claims.Integral3

open MeasureTheory Set Real Filter Topology
open scoped RealInnerProductSpace ENNReal

/-! ### The snow plough -/

/-- `plough`. -/
theorem plough (c T : ℝ) (hc : 0 < c) (hT : 0 < T)
    (h : ∫ t in T..(T + 1), c / t = 2 * ∫ t in (T + 1)..(T + 2), c / t) :
    T = (√5 - 1) / 2 := by
  have key : ∀ a b : ℝ, 0 < a → 0 < b → ∫ t in a..b, c / t = c * Real.log (b / a) := by
    intro a b ha hb
    simp_rw [div_eq_mul_inv c]
    rw [intervalIntegral.integral_const_mul, integral_inv_of_pos ha hb, div_eq_mul_inv]
  have q1 : (0:ℝ) < T + 1 := by linarith
  have q2 : (0:ℝ) < T + 2 := by linarith
  rw [key T (T + 1) hT q1, key (T + 1) (T + 2) q1 q2] at h
  have h1 : Real.log ((T + 1) / T) = Real.log (((T + 2) / (T + 1)) ^ 2) := by
    rw [Real.log_pow]
    have : c * Real.log ((T + 1) / T) = c * ((2 : ℕ) * Real.log ((T + 2) / (T + 1))) := by
      rw [h]; push_cast; ring
    exact mul_left_cancel₀ hc.ne' this
  have h2 : (T + 1) / T = ((T + 2) / (T + 1)) ^ 2 := by
    apply Real.log_injOn_pos _ _ h1
    · exact div_pos q1 hT
    · exact pow_pos (div_pos q2 q1) 2
  have hT1 : T + 1 ≠ 0 := by linarith
  have h3 : (T + 1) ^ 3 = T * (T + 2) ^ 2 := by
    rw [div_pow, div_eq_div_iff hT.ne' (pow_ne_zero 2 hT1)] at h2
    linear_combination h2
  have h4 : T ^ 2 + T - 1 = 0 := by linear_combination -h3
  have h5 : √5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have h6 : (2 * T + 1) ^ 2 = √5 ^ 2 := by rw [h5]; linear_combination 4 * h4
  have h7 : 2 * T + 1 = √5 :=
    (sq_eq_sq₀ (by linarith) (Real.sqrt_nonneg 5)).1 h6
  linarith

/-! ### Too hard to calculate -/

/-- `mirror`. -/
theorem mirror (p : ℝ) (_hp : 0 < p) :
    ∫ x in (0:ℝ)..(π / 2), 1 / (1 + Real.tan x ^ p) = π / 4 := by
  set f : ℝ → ℝ := fun x => 1 / (1 + Real.tan x ^ p) with hf
  have hpi := Real.pi_pos
  have hmeas : Measurable f := by
    have : Measurable Real.tan := by
      have : Real.tan = fun x => Real.sin x / Real.cos x := funext Real.tan_eq_sin_div_cos
      rw [this]
      exact Real.measurable_sin.div Real.measurable_cos
    exact measurable_const.div (measurable_const.add (this.pow_const p))
  have hint : IntervalIntegrable f volume 0 (π / 2) := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by positivity)]
    refine Integrable.mono' (g := fun _ => (1:ℝ)) (integrableOn_const (by simp))
      hmeas.aestronglyMeasurable ?_
    refine (ae_restrict_iff' measurableSet_Ioc).2 (Eventually.of_forall fun x hx => ?_)
    have ht : 0 ≤ Real.tan x :=
      Real.tan_nonneg_of_nonneg_of_le_pi_div_two hx.1.le hx.2
    have h0 : 0 ≤ Real.tan x ^ p := Real.rpow_nonneg ht p
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    rw [div_le_one (by positivity)]
    linarith
  have hsymm : ∫ x in (0:ℝ)..(π / 2), f (π / 2 - x) = ∫ x in (0:ℝ)..(π / 2), f x := by
    rw [intervalIntegral.integral_comp_sub_left]
    simp
  have hint' : IntervalIntegrable (fun x => f (π / 2 - x)) volume 0 (π / 2) := by
    have := (hint.comp_sub_left (π / 2)).symm
    simpa using this
  have hsum : ∫ x in (0:ℝ)..(π / 2), (f x + f (π / 2 - x)) = π / 2 := by
    have : ∫ x in (0:ℝ)..(π / 2), (f x + f (π / 2 - x)) = ∫ _ in (0:ℝ)..(π / 2), (1:ℝ) := by
      apply intervalIntegral.integral_congr_ae
      have hne : ∀ᵐ x : ℝ, x ≠ π / 2 := by
        simp [ae_iff, measure_singleton]
      filter_upwards [hne] with x hx hmem
      rw [uIoc_of_le (by positivity)] at hmem
      have hx2 : x < π / 2 := lt_of_le_of_ne hmem.2 hx
      have ht : 0 < Real.tan x := Real.tan_pos_of_pos_of_lt_pi_div_two hmem.1 hx2
      have htp : 0 < Real.tan x ^ p := Real.rpow_pos_of_pos ht p
      simp only [hf]
      rw [Real.tan_pi_div_two_sub, Real.inv_rpow ht.le]
      field_simp
      ring
    rw [this]
    simp
  rw [intervalIntegral.integral_add hint hint', hsymm] at hsum
  linarith

/-! ### Lengths in the limit -/

/-- `length-below`. -/
theorem length_below (c : ℝ → EuclideanSpace ℝ (Fin 2))
    (cs : ℕ → ℝ → EuclideanSpace ℝ (Fin 2)) (l : ℝ)
    (hlim : ∀ t ∈ Icc (0:ℝ) 1, Tendsto (fun n => cs n t) atTop (𝓝 (c t)))
    (hlen : ∀ n, eVariationOn (cs n) (Icc 0 1) ≤ ENNReal.ofReal l) :
    eVariationOn c (Icc 0 1) ≤ ENNReal.ofReal l := by
  by_contra h
  rw [not_le] at h
  have := eVariationOn.lowerSemicontinuous_aux (p := atTop) (F := cs) (f := c)
    (s := Icc (0:ℝ) 1) hlim h
  obtain ⟨n, hn⟩ := this.exists
  exact absurd (hlen n) (not_le.2 hn)

/-! ### Whole sides -/

lemma integral_wave (u v : ℝ) (huv : u ≤ v) :
    ∫ x in Icc u v, Real.sin (2 * π * x)
      = (Real.cos (2 * π * u) - Real.cos (2 * π * v)) / (2 * π) := by
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le huv,
    intervalIntegral.integral_comp_mul_left (fun x => Real.sin x) (by positivity),
    integral_sin, smul_eq_mul, div_eq_inv_mul]

lemma integral_wave_whole (u v : ℝ) (huv : u ≤ v) (h : ∃ n : ℕ, v - u = n) :
    ∫ x in Icc u v, Real.sin (2 * π * x) = 0 := by
  obtain ⟨n, hn⟩ := h
  have : 2 * π * v = 2 * π * u + n * (2 * π) := by
    have : v = u + n := by linarith
    rw [this]; ring
  rw [integral_wave u v huv, this, Real.cos_add_nat_mul_two_pi, sub_self, zero_div]

lemma whole_of_cos (a : ℝ) (ha : 0 < a) (h : Real.cos (2 * π * a) = 1) : ∃ n : ℕ, a = n := by
  obtain ⟨k, hk⟩ := (Real.cos_eq_one_iff _).1 h
  have hk' : (k:ℝ) = a := by
    have : (k:ℝ) * (2 * π) = a * (2 * π) := by rw [hk]; ring
    exact mul_right_cancel₀ (by positivity) this
  have hk0 : 0 ≤ k := by
    have : (0:ℝ) < k := by rw [hk']; exact ha
    exact_mod_cast this.le
  refine ⟨k.toNat, ?_⟩
  rw [← hk']
  exact_mod_cast (Int.toNat_of_nonneg hk0).symm

/-- `whole-sides`. -/
theorem whole_sides {ι : Type*} [Fintype ι] (a b : ℝ) (ha : 0 < a) (hb : 0 < b)
    (x₁ x₂ y₁ y₂ : ι → ℝ) (hx : ∀ i, x₁ i ≤ x₂ i) (hy : ∀ i, y₁ i ≤ y₂ i)
    (hcover : Icc (0:ℝ) a ×ˢ Icc (0:ℝ) b = ⋃ i, Icc (x₁ i) (x₂ i) ×ˢ Icc (y₁ i) (y₂ i))
    (hdisj : Pairwise fun i j => Disjoint
      (interior (Icc (x₁ i) (x₂ i) ×ˢ Icc (y₁ i) (y₂ i)))
      (interior (Icc (x₁ j) (x₂ j) ×ˢ Icc (y₁ j) (y₂ j))))
    (hwhole : ∀ i, (∃ n : ℕ, x₂ i - x₁ i = n) ∨ (∃ n : ℕ, y₂ i - y₁ i = n)) :
    (∃ n : ℕ, a = n) ∨ (∃ n : ℕ, b = n) := by
  set F : ℝ × ℝ → ℝ := fun z => Real.sin (2 * π * z.1) * Real.sin (2 * π * z.2) with hF
  set R : ι → Set (ℝ × ℝ) := fun i => Icc (x₁ i) (x₂ i) ×ˢ Icc (y₁ i) (y₂ i) with hR
  have hsplit : ∀ u v s t : ℝ, ∫ z in Icc u v ×ˢ Icc s t, F z
      = (∫ x in Icc u v, Real.sin (2 * π * x)) * (∫ y in Icc s t, Real.sin (2 * π * y)) := by
    intro u v s t
    rw [Measure.volume_eq_prod]
    exact setIntegral_prod_mul (fun x => Real.sin (2 * π * x)) (fun y => Real.sin (2 * π * y)) _ _
  have hint : ∀ i, IntegrableOn F (R i) := by
    intro i
    exact (by fun_prop : Continuous F).continuousOn.integrableOn_compact
      (isCompact_Icc.prod isCompact_Icc)
  have hae : ∀ i, (interior (R i) : Set (ℝ × ℝ)) =ᵐ[volume] R i := by
    intro i
    simp only [hR, interior_prod_eq, interior_Icc]
    rw [Measure.volume_eq_prod]
    exact Measure.set_prod_ae_eq Ioo_ae_eq_Icc Ioo_ae_eq_Icc
  have haedisj : Pairwise (Function.onFun (AEDisjoint volume) R) := by
    intro i j hij
    exact ((hdisj hij).aedisjoint).congr (hae i).symm (hae j).symm
  have hzero : ∀ i, ∫ z in R i, F z = 0 := by
    intro i
    rw [hR]
    simp only
    rw [hsplit]
    rcases hwhole i with h | h
    · rw [integral_wave_whole _ _ (hx i) h, zero_mul]
    · rw [integral_wave_whole _ _ (hy i) h, mul_zero]
  have htot : ∫ z in Icc (0:ℝ) a ×ˢ Icc (0:ℝ) b, F z = 0 := by
    rw [hcover, integral_iUnion_ae (s := R)
      (fun i => (measurableSet_Icc.prod measurableSet_Icc).nullMeasurableSet) haedisj
      (integrableOn_finite_iUnion.2 hint), tsum_fintype]
    exact Finset.sum_eq_zero fun i _ => hzero i
  rw [hsplit, integral_wave 0 a ha.le, integral_wave 0 b hb.le] at htot
  have h2pi : (2 * π) ≠ 0 := by positivity
  rcases mul_eq_zero.1 htot with h | h
  · left
    rw [div_eq_zero_iff, or_iff_left h2pi, mul_zero, Real.cos_zero, sub_eq_zero] at h
    exact whole_of_cos a ha h.symm
  · right
    rw [div_eq_zero_iff, or_iff_left h2pi, mul_zero, Real.cos_zero, sub_eq_zero] at h
    exact whole_of_cos b hb h.symm

/-! ### The lantern -/

/-- The point `p_{k,i}` of the lantern with `m` points on each circle and `n` rings. -/
noncomputable def lp (m n k i : ℕ) : EuclideanSpace ℝ (Fin 3) :=
  !₂[Real.cos (2 * π / m * (i + ((k % 2 : ℕ) : ℝ) / 2)),
     Real.sin (2 * π / m * (i + ((k % 2 : ℕ) : ℝ) / 2)), (k : ℝ) / n]

/-- The area of the triangle with the corners `p`, `q`, `r`. -/
noncomputable def triArea (p q r : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  √(‖p - r‖ ^ 2 * ‖q - r‖ ^ 2 - ⟪p - r, q - r⟫ ^ 2) / 2

/-- The sum of the areas of the `2mn` triangles: in each strip `k` and for each `i`, one triangle
with its base on the row `k` and one with its base on the row `k + 1`. -/
noncomputable def lanternArea (m n : ℕ) : ℝ :=
  ∑ k ∈ Finset.range n, ∑ i ∈ Finset.range m,
    (triArea (lp m n k i) (lp m n k (i + 1)) (lp m n (k + 1) (i + k % 2)) +
     triArea (lp m n (k + 1) i) (lp m n (k + 1) (i + 1)) (lp m n k (i + (k + 1) % 2)))

/-- The points are periodic in `i`, so `i` may be read modulo `m`. -/
lemma lp_periodic (m n k i : ℕ) (hm : 0 < m) : lp m n k (i + m) = lp m n k i := by
  have hm' : (m:ℝ) ≠ 0 := by positivity
  have : 2 * π / m * (((i + m : ℕ) : ℝ) + ((k % 2 : ℕ) : ℝ) / 2)
      = 2 * π / m * (i + ((k % 2 : ℕ) : ℝ) / 2) + 2 * π := by
    push_cast; field_simp; ring
  unfold lp
  rw [this, Real.cos_add_two_pi, Real.sin_add_two_pi]

lemma triArea_frame (C S x y w z₁ z₂ : ℝ) (hC : S ^ 2 + C ^ 2 = 1)
    (hy0 : 0 ≤ y) (hw : z₁ - z₂ = w) :
    triArea !₂[C * x + S * y, S * x - C * y, z₁] !₂[C * x - S * y, S * x + C * y, z₁]
      !₂[C, S, z₂] = y * √((1 - x) ^ 2 + w ^ 2) := by
  have h : ‖!₂[C * x + S * y, S * x - C * y, z₁] - !₂[C, S, z₂]‖ ^ 2 *
        ‖!₂[C * x - S * y, S * x + C * y, z₁] - !₂[C, S, z₂]‖ ^ 2 -
        ⟪!₂[C * x + S * y, S * x - C * y, z₁] - !₂[C, S, z₂],
          !₂[C * x - S * y, S * x + C * y, z₁] - !₂[C, S, z₂]⟫ ^ 2
      = (2 * y) ^ 2 * ((1 - x) ^ 2 + w ^ 2) := by
    have n1 : ‖!₂[C * x + S * y, S * x - C * y, z₁] - !₂[C, S, z₂]‖ ^ 2
        = (1 - x) ^ 2 + y ^ 2 + w ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
      simp [← hw]
      linear_combination ((x - 1) ^ 2 + y ^ 2) * hC
    have n2 : ‖!₂[C * x - S * y, S * x + C * y, z₁] - !₂[C, S, z₂]‖ ^ 2
        = (1 - x) ^ 2 + y ^ 2 + w ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
      simp [← hw]
      linear_combination ((x - 1) ^ 2 + y ^ 2) * hC
    have ip : ⟪!₂[C * x + S * y, S * x - C * y, z₁] - !₂[C, S, z₂],
        !₂[C * x - S * y, S * x + C * y, z₁] - !₂[C, S, z₂]⟫
        = (1 - x) ^ 2 - y ^ 2 + w ^ 2 := by
      rw [PiLp.inner_apply, Fin.sum_univ_three]
      simp [← hw]
      linear_combination ((x - 1) ^ 2 - y ^ 2) * hC
    rw [n1, n2, ip]; ring
  unfold triArea
  rw [h, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by linarith)]
  ring

lemma lantern_triangle (m n r s j i : ℕ) (w : ℝ) (hm : 3 ≤ m)
    (hj : (j:ℝ) + ((s % 2 : ℕ) : ℝ) / 2 = i + ((r % 2 : ℕ) : ℝ) / 2 + 1 / 2)
    (hw : (r : ℝ) / n - s / n = w) :
    triArea (lp m n r i) (lp m n r (i + 1)) (lp m n s j)
      = Real.sin (π / m) * √((1 - Real.cos (π / m)) ^ 2 + w ^ 2) := by
  have hm' : (3:ℝ) ≤ m := by exact_mod_cast hm
  set c : ℝ := 2 * π / m * (i + ((r % 2 : ℕ) : ℝ) / 2 + 1 / 2) with hc
  set h : ℝ := π / m with hh
  have a1 : 2 * π / m * (i + ((r % 2 : ℕ) : ℝ) / 2) = c - h := by rw [hc, hh]; ring
  have a2 : 2 * π / m * (((i + 1 : ℕ) : ℝ) + ((r % 2 : ℕ) : ℝ) / 2) = c + h := by
    rw [hc, hh]; push_cast; ring
  have a3 : 2 * π / m * (j + ((s % 2 : ℕ) : ℝ) / 2) = c := by rw [hj]
  have h0 : 0 ≤ h := by positivity
  have h1 : h ≤ π := div_le_self Real.pi_pos.le (by linarith)
  unfold lp
  rw [a1, a2, a3, Real.cos_sub, Real.sin_sub, Real.cos_add, Real.sin_add]
  exact triArea_frame _ _ _ _ w _ _ (Real.sin_sq_add_cos_sq c)
    (Real.sin_nonneg_of_nonneg_of_le_pi h0 h1) hw

/-- The third corner of a triangle is the point of the neighbouring row nearest to the middle of
the base, and no other point of that row is as near. -/
lemma lantern_nearest (m n r s j i : ℕ) (hm : 3 ≤ m)
    (hj : (j:ℝ) + ((s % 2 : ℕ) : ℝ) / 2 = i + ((r % 2 : ℕ) : ℝ) / 2 + 1 / 2) (l : ℕ) :
    dist (midpoint ℝ (lp m n r i) (lp m n r (i + 1))) (lp m n s j)
        ≤ dist (midpoint ℝ (lp m n r i) (lp m n r (i + 1))) (lp m n s l) ∧
    (dist (midpoint ℝ (lp m n r i) (lp m n r (i + 1))) (lp m n s l)
        ≤ dist (midpoint ℝ (lp m n r i) (lp m n r (i + 1))) (lp m n s j) →
      lp m n s l = lp m n s j) := by
  have hm' : (3:ℝ) ≤ m := by exact_mod_cast hm
  set c : ℝ := 2 * π / m * (i + ((r % 2 : ℕ) : ℝ) / 2 + 1 / 2) with hc
  set h : ℝ := π / m with hh
  set t : ℝ := 2 * π / m * (l + ((s % 2 : ℕ) : ℝ) / 2) with ht
  have a1 : 2 * π / m * (i + ((r % 2 : ℕ) : ℝ) / 2) = c - h := by rw [hc, hh]; ring
  have a2 : 2 * π / m * (((i + 1 : ℕ) : ℝ) + ((r % 2 : ℕ) : ℝ) / 2) = c + h := by
    rw [hc, hh]; push_cast; ring
  have a3 : 2 * π / m * (j + ((s % 2 : ℕ) : ℝ) / 2) = c := by rw [hj]
  have h0 : 0 < h := div_pos Real.pi_pos (by linarith)
  have h1 : h < π / 2 := div_lt_div_of_pos_left Real.pi_pos (by norm_num) (by linarith)
  have hcos : 0 < Real.cos h :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], h1⟩
  have key : ∀ q : ℝ, dist (midpoint ℝ (lp m n r i) (lp m n r (i + 1)))
        !₂[Real.cos q, Real.sin q, (s:ℝ) / n] ^ 2
      = Real.cos h ^ 2 + 1 - 2 * Real.cos h * Real.cos (q - c) + ((r:ℝ) / n - s / n) ^ 2 := by
    intro q
    unfold lp
    rw [a1, a2, EuclideanSpace.dist_sq_eq, Fin.sum_univ_three, midpoint_eq_smul_add]
    simp only [PiLp.smul_apply, PiLp.add_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, Real.dist_eq, sq_abs, smul_eq_mul, invOf_eq_inv]
    rw [Real.cos_sub, Real.sin_sub, Real.cos_add, Real.sin_add, Real.cos_sub q c]
    linear_combination (Real.cos h ^ 2) * Real.sin_sq_add_cos_sq c + Real.sin_sq_add_cos_sq q
  have el : lp m n s l = !₂[Real.cos t, Real.sin t, (s:ℝ) / n] := by rw [ht]; rfl
  have ej : lp m n s j = !₂[Real.cos c, Real.sin c, (s:ℝ) / n] := by
    unfold lp; rw [a3]
  have kj := key c
  rw [sub_self, Real.cos_zero, ← ej] at kj
  have kl := key t
  rw [← el] at kl
  have hle := Real.cos_le_one (t - c)
  constructor
  · rw [← sq_le_sq₀ dist_nonneg dist_nonneg, kj, kl]
    nlinarith [mul_le_mul_of_nonneg_left hle hcos.le]
  · intro hd
    rw [← sq_le_sq₀ dist_nonneg dist_nonneg, kj, kl] at hd
    have h2 : Real.cos (t - c) = 1 := by
      refine le_antisymm hle ?_
      by_contra hlt
      rw [not_le] at hlt
      nlinarith [mul_lt_mul_of_pos_left hlt hcos]
    obtain ⟨k, hk⟩ := (Real.cos_eq_one_iff _).1 h2
    have e : t = c + k * (2 * π) := by linarith
    rw [el, ej, e, Real.cos_add_int_mul_two_pi, Real.sin_add_int_mul_two_pi]

lemma lanternArea_eq (m n : ℕ) (hm : 3 ≤ m) (hn : 1 ≤ n) :
    lanternArea m n
      = 2 * m * Real.sin (π / m) * √(1 + (n:ℝ) ^ 2 * (1 - Real.cos (π / m)) ^ 2) := by
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  set A : ℝ := Real.sin (π / m) * √((1 - Real.cos (π / m)) ^ 2 + (1 / (n:ℝ)) ^ 2) with hA
  have hpar : ∀ k : ℕ, (((k + 1) % 2 : ℕ) : ℝ) = 1 - ((k % 2 : ℕ) : ℝ) := by
    intro k
    have : (k + 1) % 2 + k % 2 = 1 := by omega
    have : (((k + 1) % 2 : ℕ) : ℝ) + ((k % 2 : ℕ) : ℝ) = 1 := by exact_mod_cast this
    linarith
  have term : ∀ k i : ℕ,
      triArea (lp m n k i) (lp m n k (i + 1)) (lp m n (k + 1) (i + k % 2)) = A ∧
      triArea (lp m n (k + 1) i) (lp m n (k + 1) (i + 1)) (lp m n k (i + (k + 1) % 2)) = A := by
    intro k i
    constructor
    · rw [lantern_triangle m n k (k + 1) (i + k % 2) i (-(1 / n)) hm, neg_sq]
      · rw [hpar, Nat.cast_add]; ring
      · push_cast; ring
    · rw [lantern_triangle m n (k + 1) k (i + (k + 1) % 2) i (1 / n) hm]
      · rw [Nat.cast_add, hpar]; ring
      · push_cast; ring
  unfold lanternArea
  simp only [(term _ _).1, (term _ _).2, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have : √(1 + (n:ℝ) ^ 2 * (1 - Real.cos (π / m)) ^ 2)
      = n * √((1 - Real.cos (π / m)) ^ 2 + (1 / (n:ℝ)) ^ 2) := by
    have e : 1 + (n:ℝ) ^ 2 * (1 - Real.cos (π / m)) ^ 2
        = (n:ℝ) ^ 2 * ((1 - Real.cos (π / m)) ^ 2 + (1 / (n:ℝ)) ^ 2) := by
      field_simp; ring
    rw [e, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hn'.le]
  rw [this, hA]; ring

lemma tendsto_mul_sin_pi_div :
    Tendsto (fun m : ℕ => (m:ℝ) * Real.sin (π / m)) atTop (𝓝 π) := by
  have hd : HasDerivAt Real.sin 1 0 := by simpa using Real.hasDerivAt_sin 0
  have h1 := hd.tendsto_slope_zero
  have h2 : Tendsto (fun m : ℕ => π / m) atTop (𝓝[≠] 0) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨tendsto_const_div_atTop_nhds_zero_nat π, ?_⟩
    filter_upwards [eventually_gt_atTop 0] with m hm
    have : (0:ℝ) < m := by exact_mod_cast hm
    exact (div_pos Real.pi_pos this).ne'
  have h3 := (h1.comp h2).const_mul π
  rw [mul_one] at h3
  refine h3.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with m hm
  have : (m:ℝ) ≠ 0 := by positivity
  simp [Real.sin_zero, smul_eq_mul]
  field_simp

/-- `lantern-area`. The first part says that the third corners used in `lanternArea` are the nearest
points of the neighbouring row. -/
theorem lantern_area :
    (∀ m n r s j i l : ℕ, 3 ≤ m →
      (j:ℝ) + ((s % 2 : ℕ) : ℝ) / 2 = i + ((r % 2 : ℕ) : ℝ) / 2 + 1 / 2 →
      dist (midpoint ℝ (lp m n r i) (lp m n r (i + 1))) (lp m n s j)
          ≤ dist (midpoint ℝ (lp m n r i) (lp m n r (i + 1))) (lp m n s l) ∧
      (dist (midpoint ℝ (lp m n r i) (lp m n r (i + 1))) (lp m n s l)
          ≤ dist (midpoint ℝ (lp m n r i) (lp m n r (i + 1))) (lp m n s j) →
        lp m n s l = lp m n s j)) ∧
    (∀ k i : ℕ,
      (((i + k % 2 : ℕ)) : ℝ) + (((k + 1) % 2 : ℕ) : ℝ) / 2
          = i + ((k % 2 : ℕ) : ℝ) / 2 + 1 / 2 ∧
      (((i + (k + 1) % 2 : ℕ)) : ℝ) + ((k % 2 : ℕ) : ℝ) / 2
          = i + (((k + 1) % 2 : ℕ) : ℝ) / 2 + 1 / 2) ∧
    (∀ m n : ℕ, 3 ≤ m → 1 ≤ n → lanternArea m n
      = 2 * m * Real.sin (π / m) * √(1 + (n:ℝ) ^ 2 * (1 - Real.cos (π / m)) ^ 2)) ∧
    Tendsto (fun m : ℕ => lanternArea m (m ^ 3)) atTop atTop ∧
    Tendsto (fun m : ℕ => lanternArea m m) atTop (𝓝 (2 * π)) := by
  refine ⟨fun m n r s j i l hm hj => lantern_nearest m n r s j i hm hj l, ?_, lanternArea_eq,
    ?_, ?_⟩
  · intro k i
    have : (k + 1) % 2 + k % 2 = 1 := by omega
    have : (((k + 1) % 2 : ℕ) : ℝ) + ((k % 2 : ℕ) : ℝ) = 1 := by exact_mod_cast this
    constructor <;> rw [Nat.cast_add] <;> linarith
  · have hlin : Tendsto (fun m : ℕ => 8 * (m:ℝ)) atTop atTop :=
      tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num)
    refine tendsto_atTop_mono' atTop ?_ hlin
    filter_upwards [eventually_ge_atTop 3] with m hm
    have hm' : (3:ℝ) ≤ m := by exact_mod_cast hm
    have hm0 : (0:ℝ) < m := by linarith
    have hpi := Real.pi_pos
    rw [lanternArea_eq m (m ^ 3) hm (Nat.one_le_pow _ _ (by omega))]
    have hx0 : 0 ≤ π / m := by positivity
    have hx1 : π / m ≤ π / 2 := by gcongr; linarith
    have hs : 2 ≤ (m:ℝ) * Real.sin (π / m) := by
      have := Real.mul_le_sin hx0 hx1
      have e : 2 / π * (π / m) = 2 / m := by field_simp
      rw [e, div_le_iff₀ hm0] at this
      linarith
    have hc : 2 / (m:ℝ) ^ 2 ≤ 1 - Real.cos (π / m) := by
      have hab : |π / m| ≤ π := by
        rw [abs_of_nonneg hx0]; linarith
      have := Real.cos_le_one_sub_mul_cos_sq hab
      have e : 2 / π ^ 2 * (π / m) ^ 2 = 2 / (m:ℝ) ^ 2 := by field_simp
      rw [e] at this
      linarith
    have hr : 2 * (m:ℝ) ≤
        √(1 + (((m ^ 3 : ℕ)) : ℝ) ^ 2 * (1 - Real.cos (π / m)) ^ 2) := by
      apply Real.le_sqrt_of_sq_le
      have h1 : 2 * (m:ℝ) ≤ (m:ℝ) ^ 3 * (1 - Real.cos (π / m)) := by
        have := mul_le_mul_of_nonneg_left hc (pow_nonneg hm0.le 3)
        have e : (m:ℝ) ^ 3 * (2 / (m:ℝ) ^ 2) = 2 * m := by field_simp
        linarith
      have h2 := pow_le_pow_left₀ (by positivity) h1 2
      rw [mul_pow ((m:ℝ) ^ 3)] at h2
      push_cast
      linarith
    have := mul_le_mul hs hr (by positivity) (by linarith)
    nlinarith
  · have h0 : Tendsto (fun m : ℕ => (m:ℝ) * (1 - Real.cos (π / m))) atTop (𝓝 0) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (g := fun _ => (0:ℝ))
        (h := fun m : ℕ => (π ^ 2 / 2) / m) tendsto_const_nhds
        (tendsto_const_div_atTop_nhds_zero_nat _) ?_ ?_
      · filter_upwards with m
        exact mul_nonneg (by positivity) (by linarith [Real.cos_le_one (π / m)])
      · filter_upwards [eventually_gt_atTop 0] with m hm
        have hm0 : (0:ℝ) < m := by exact_mod_cast hm
        have := Real.one_sub_sq_div_two_le_cos (x := π / m)
        have h1 : 1 - Real.cos (π / m) ≤ (π / m) ^ 2 / 2 := by linarith
        have := mul_le_mul_of_nonneg_left h1 hm0.le
        have e : (m:ℝ) * ((π / m) ^ 2 / 2) = π ^ 2 / 2 / m := by field_simp
        linarith
    have h1 : Tendsto (fun m : ℕ => 2 * ((m:ℝ) * Real.sin (π / m)) *
        √(1 + ((m:ℝ) * (1 - Real.cos (π / m))) ^ 2)) atTop (𝓝 (2 * π * √(1 + 0 ^ 2))) :=
      (tendsto_mul_sin_pi_div.const_mul 2).mul
        (Real.continuous_sqrt.continuousAt.tendsto.comp ((h0.pow 2).const_add 1))
    have e : 2 * π * √(1 + (0:ℝ) ^ 2) = 2 * π := by norm_num
    rw [e] at h1
    refine h1.congr' ?_
    filter_upwards [eventually_ge_atTop 3] with m hm
    rw [lanternArea_eq m m hm (by omega), mul_pow (m:ℝ)]
    ring

/-! ### The pizza -/

/-- The direction with the angle `t`. -/
noncomputable def dir (t : ℝ) : ℂ := ⟨Real.cos t, Real.sin t⟩

/-- The piece of the disc with centre `O` and radius `R` seen from `P` under the angles from
`α` to `α + π/4`. -/
def sector (O P : ℂ) (R α : ℝ) : Set ℂ :=
  {z | (∃ ρ t : ℝ, 0 ≤ ρ ∧ t ∈ Icc α (α + π / 4) ∧ z = P + ρ * dir t) ∧ ‖z - O‖ ≤ R}

/-- The distance from the point to the rim in the direction `t`, where `Q` leads from the centre
to the point. -/
noncomputable def rim (Q : ℂ) (R t : ℝ) : ℝ :=
  -(Q.re * Real.cos t + Q.im * Real.sin t)
    + √((Q.re * Real.cos t + Q.im * Real.sin t) ^ 2 + (R ^ 2 - (Q.re ^ 2 + Q.im ^ 2)))

lemma dir_add (s t : ℝ) : dir (s + t) = dir s * dir t := by
  apply Complex.ext <;> simp [dir, Complex.mul_re, Complex.mul_im, Real.cos_add, Real.sin_add]
  ring

lemma norm_dir (t : ℝ) : ‖dir t‖ = 1 := by
  rw [Complex.norm_def, Complex.normSq_apply]
  simp only [dir]
  rw [show Real.cos t * Real.cos t + Real.sin t * Real.sin t = 1 by
    nlinarith [Real.sin_sq_add_cos_sq t], Real.sqrt_one]

lemma inside_sq {Q : ℂ} {R : ℝ} (hQ : ‖Q‖ < R) : 0 < R ^ 2 - (Q.re ^ 2 + Q.im ^ 2) := by
  have h1 : ‖Q‖ ^ 2 = Q.re ^ 2 + Q.im ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]; ring
  have := pow_lt_pow_left₀ hQ (norm_nonneg Q) two_ne_zero
  linarith

lemma rim_pos {Q : ℂ} {R : ℝ} (hQ : ‖Q‖ < R) (t : ℝ) : 0 < rim Q R t := by
  have h := inside_sq hQ
  unfold rim
  set d := Q.re * Real.cos t + Q.im * Real.sin t
  have : |d| < √(d ^ 2 + (R ^ 2 - (Q.re ^ 2 + Q.im ^ 2))) := by
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_lt_sqrt (sq_nonneg _) (by linarith)
  linarith [le_abs_self d]

lemma ray_mem_disc {Q : ℂ} {R : ℝ} (hQ : ‖Q‖ < R) (t ρ : ℝ) (hρ : 0 ≤ ρ) :
    ‖(ρ:ℂ) * dir t + Q‖ ≤ R ↔ ρ ≤ rim Q R t := by
  have h := inside_sq hQ
  have hR : 0 ≤ R := le_of_lt (lt_of_le_of_lt (norm_nonneg Q) hQ)
  set d := Q.re * Real.cos t + Q.im * Real.sin t with hd
  set D := √(d ^ 2 + (R ^ 2 - (Q.re ^ 2 + Q.im ^ 2))) with hD
  have hD2 : D ^ 2 = d ^ 2 + (R ^ 2 - (Q.re ^ 2 + Q.im ^ 2)) :=
    Real.sq_sqrt (by positivity)
  have hdD : |d| ≤ D := by
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt (by linarith)
  have hrim : rim Q R t = -d + D := rfl
  have hn : ‖(ρ:ℂ) * dir t + Q‖ ^ 2 = (ρ + d) ^ 2 - D ^ 2 + R ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply, hD2, hd]
    simp only [dir, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im]
    linear_combination (ρ ^ 2) * Real.sin_sq_add_cos_sq t
  rw [← sq_le_sq₀ (norm_nonneg _) hR, hn, hrim]
  have hD0 : 0 ≤ D := Real.sqrt_nonneg _
  constructor
  · intro h1
    have : (ρ + d) ^ 2 ≤ D ^ 2 := by linarith
    have := (abs_le_of_sq_le_sq' this hD0).2
    linarith
  · intro h1
    have : (ρ + d) ^ 2 ≤ D ^ 2 :=
      sq_le_sq' (by linarith [neg_abs_le d, abs_le.1 hdD]) (by linarith)
    linarith

lemma rim_continuous (Q : ℂ) (R : ℝ) : Continuous (rim Q R) := by unfold rim; fun_prop

lemma sector_zero_volume (Q : ℂ) (R : ℝ) (hQ : ‖Q‖ < R) :
    volume (sector (-Q) 0 R 0)
      = ∫⁻ t in Icc (0:ℝ) (π / 4), ENNReal.ofReal (rim Q R t ^ 2 / 2) := by
  have hpi := Real.pi_pos
  set T := sector (-Q) 0 R 0 with hT
  have hTm : MeasurableSet T := by
    have hcomp : IsCompact T := by
      have e : T = ((fun p : ℝ × ℝ => (p.1:ℂ) * dir p.2) ''
          (Icc 0 (R + ‖Q‖) ×ˢ Icc 0 (π / 4))) ∩ {z | ‖z + Q‖ ≤ R} := by
        ext z
        simp only [hT, sector, mem_ofPred_eq, mem_inter_iff, mem_image, mem_prod, zero_add,
          sub_neg_eq_add]
        constructor
        · rintro ⟨⟨ρ, t, hρ, ht, rfl⟩, h2⟩
          refine ⟨⟨(ρ, t), ⟨⟨hρ, ?_⟩, ht⟩, rfl⟩, h2⟩
          have : ‖(ρ:ℂ) * dir t‖ = ρ := by
            rw [norm_mul, norm_dir, mul_one, Complex.norm_real, Real.norm_of_nonneg hρ]
          have h3 := norm_sub_le ((ρ:ℂ) * dir t + Q) Q
          rw [add_sub_cancel_right, this] at h3
          linarith
        · rintro ⟨⟨p, ⟨hρ, ht⟩, rfl⟩, h2⟩
          exact ⟨⟨p.1, p.2, hρ.1, ht, rfl⟩, h2⟩
      rw [e]
      have hc : Continuous fun p : ℝ × ℝ => (p.1:ℂ) * dir p.2 := by
        have : Continuous dir := by
          have e2 : dir = fun t => (Real.cos t : ℂ) + (Real.sin t : ℂ) * Complex.I := by
            funext t; apply Complex.ext <;> simp [dir, -Complex.ofReal_cos, -Complex.ofReal_sin]
          rw [e2]; fun_prop
        fun_prop
      exact ((isCompact_Icc.prod isCompact_Icc).image hc).inter_right
        (isClosed_le (by fun_prop) continuous_const)
    exact hcomp.measurableSet
  have hsymm : ∀ p : ℝ × ℝ, Complex.polarCoord.symm p = (p.1:ℂ) * dir p.2 := by
    intro p
    rw [Complex.polarCoord_symm_apply]
    congr 1
    apply Complex.ext <;> simp [dir, -Complex.ofReal_cos, -Complex.ofReal_sin]
  set A : Set (ℝ × ℝ) := {p | p.2 ∈ Icc 0 (π / 4) ∧ p.1 ∈ Ioc 0 (rim Q R p.2)} with hA
  have hAm : MeasurableSet A := by
    show MeasurableSet (Prod.snd ⁻¹' Icc (0:ℝ) (π / 4) ∩ {p : ℝ × ℝ | 0 < p.1 ∧ p.1 ≤ rim Q R p.2})
    refine (measurable_snd (measurableSet_Icc : MeasurableSet (Icc (0:ℝ) (π / 4)))).inter ?_
    have hr : Measurable fun p : ℝ × ℝ => rim Q R p.2 :=
      (rim_continuous Q R).measurable.comp measurable_snd
    exact (measurableSet_lt (measurable_const : Measurable fun _ : ℝ × ℝ => (0:ℝ))
      measurable_fst).inter (measurableSet_le measurable_fst hr)
  have hAt : A ⊆ polarCoord.target := by
    rintro p ⟨h2, h1⟩
    rw [polarCoord_target]
    exact ⟨h1.1, ⟨by linarith [h2.1], by linarith [h2.2]⟩⟩
  have hiff : ∀ p ∈ polarCoord.target, ((p.1:ℂ) * dir p.2 ∈ T ↔ p ∈ A) := by
    intro p hp
    rw [polarCoord_target] at hp
    have hρ : 0 < p.1 := hp.1
    have hθ : p.2 ∈ Ioo (-π) π := hp.2
    simp only [hT, sector, mem_ofPred_eq, zero_add, sub_neg_eq_add, hA]
    constructor
    · rintro ⟨⟨ρ, t, hρ0, ht, he⟩, h2⟩
      have hn : p.1 = ρ := by
        have := congrArg norm he
        rwa [norm_mul, norm_mul, norm_dir, norm_dir, mul_one, mul_one, Complex.norm_real,
          Complex.norm_real, Real.norm_of_nonneg hρ.le, Real.norm_of_nonneg hρ0] at this
      have hd : dir p.2 = dir t := by
        rw [← hn] at he
        exact mul_left_cancel₀ (by exact_mod_cast hρ.ne') he
      have hc : (dir p.2).re = (dir t).re := congrArg _ hd
      have hs : (dir p.2).im = (dir t).im := congrArg _ hd
      have hang : (p.2 : Real.Angle) = (t : Real.Angle) :=
        Real.Angle.cos_sin_inj hc hs
      have htr : t ∈ Ioc (-π) π := ⟨by linarith [ht.1], by linarith [ht.2]⟩
      have : p.2 = t := by
        have e := congrArg Real.Angle.toReal hang
        rwa [Real.Angle.toReal_coe_eq_self_iff.2 ⟨hθ.1, hθ.2.le⟩,
          Real.Angle.toReal_coe_eq_self_iff.2 ⟨htr.1, htr.2⟩] at e
      refine ⟨this ▸ ht, hρ, ?_⟩
      exact (ray_mem_disc hQ _ _ hρ.le).1 h2
    · rintro ⟨h2, h1⟩
      refine ⟨⟨p.1, p.2, hρ.le, ?_, rfl⟩, (ray_mem_disc hQ _ _ hρ.le).2 h1.2⟩
      exact h2
  have h1 := Complex.lintegral_comp_polarCoord_symm (T.indicator 1)
  rw [lintegral_indicator_one hTm] at h1
  rw [← h1]
  have h2 : ∫⁻ p in polarCoord.target,
        ENNReal.ofReal p.1 • T.indicator (1 : ℂ → ℝ≥0∞) (Complex.polarCoord.symm p)
      = ∫⁻ p, A.indicator (fun p => ENNReal.ofReal p.1) p := by
    rw [← lintegral_indicator (polarCoord.open_target.measurableSet)]
    refine lintegral_congr fun p => ?_
    by_cases hp : p ∈ polarCoord.target
    · rw [indicator_of_mem hp, hsymm]
      by_cases hpA : p ∈ A
      · rw [indicator_of_mem ((hiff p hp).2 hpA), indicator_of_mem hpA]; simp
      · rw [indicator_of_notMem (fun h => hpA ((hiff p hp).1 h)), indicator_of_notMem hpA]; simp
    · rw [indicator_of_notMem hp, indicator_of_notMem (fun h => hp (hAt h))]
  rw [h2, Measure.volume_eq_prod, lintegral_prod_symm']
  swap
  · exact (measurable_fst.ennreal_ofReal).indicator hAm
  rw [← lintegral_indicator measurableSet_Icc]
  refine lintegral_congr fun t => ?_
  by_cases ht : t ∈ Icc 0 (π / 4)
  · rw [indicator_of_mem ht]
    have e : (fun x => A.indicator (fun p => ENNReal.ofReal p.1) (x, t))
        = (Ioc 0 (rim Q R t)).indicator (fun x => ENNReal.ofReal x) := by
      funext x
      by_cases hx : x ∈ Ioc 0 (rim Q R t)
      · rw [indicator_of_mem hx, indicator_of_mem (show (x, t) ∈ A from ⟨ht, hx⟩)]
      · rw [indicator_of_notMem hx, indicator_of_notMem (fun h : (x, t) ∈ A => hx h.2)]
    rw [e, lintegral_indicator measurableSet_Ioc]
    have hr := (rim_pos hQ t).le
    rw [← ofReal_integral_eq_lintegral_ofReal]
    · rw [← intervalIntegral.integral_of_le hr, integral_id]
      ring_nf
    · exact (continuous_id.integrableOn_Icc (a := 0) (b := rim Q R t)).mono_set Ioc_subset_Icc_self
    · exact (ae_restrict_iff' measurableSet_Ioc).2 (Eventually.of_forall fun x hx => hx.1.le)
  · rw [indicator_of_notMem ht]
    have e : (fun x => A.indicator (fun p => ENNReal.ofReal p.1) (x, t)) = fun _ => 0 := by
      funext x
      exact indicator_of_notMem (fun h : (x, t) ∈ A => ht h.1) _
    rw [e, lintegral_zero]

/-- Turning about the point. -/
lemma sector_volume (O P : ℂ) (R α : ℝ) (hP : ‖P - O‖ < R) :
    volume (sector O P R α)
      = ∫⁻ t in Icc (0:ℝ) (π / 4), ENNReal.ofReal (rim ((P - O) * dir (-α)) R t ^ 2 / 2) := by
  set Q := (P - O) * dir (-α) with hQ
  have hQn : ‖Q‖ < R := by rw [hQ, norm_mul, norm_dir, mul_one]; exact hP
  have hunit : dir α * dir (-α) = 1 := by
    rw [← dir_add, add_neg_cancel]
    apply Complex.ext <;> simp [dir]
  let rot : Circle := ⟨dir α, mem_sphere_zero_iff_norm.2 (norm_dir α)⟩
  have himg : sector O P R α = (fun z => P + dir α * z) '' sector (-Q) 0 R 0 := by
    have hQ' : dir α * Q = P - O := by
      rw [hQ, mul_left_comm, hunit, mul_one]
    have key : ∀ z, ‖P + dir α * z - O‖ = ‖z - -Q‖ := by
      intro z
      have : P + dir α * z - O = dir α * (z - -Q) := by
        rw [sub_neg_eq_add, mul_add, hQ']; ring
      rw [this, norm_mul, norm_dir, one_mul]
    ext w
    constructor
    · rintro ⟨⟨ρ, t, hρ, ht, rfl⟩, h2⟩
      have e : P + dir α * ((ρ:ℂ) * dir (t - α)) = P + ρ * dir t := by
        rw [mul_left_comm, ← dir_add, add_sub_cancel]
      refine ⟨(ρ:ℂ) * dir (t - α), ⟨⟨ρ, t - α, hρ, ?_, by rw [zero_add]⟩, ?_⟩, e⟩
      · exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
      · rw [← key, e]; exact h2
    · rintro ⟨z, ⟨⟨ρ, t, hρ, ht, rfl⟩, h2⟩, rfl⟩
      refine ⟨⟨ρ, α + t, hρ, ⟨by linarith [ht.1], by linarith [ht.2]⟩, ?_⟩, ?_⟩
      · simp only [zero_add]
        rw [dir_add, mul_left_comm]
      · rw [key]; exact h2
  rw [himg, ← sector_zero_volume Q R hQn]
  have hmp : MeasurePreserving (fun z => P + dir α * z) volume volume := by
    have h1 : MeasurePreserving (rotation rot) volume volume :=
      (rotation rot).measurePreserving
    exact (measurePreserving_add_left volume P).comp h1
  have hemb : MeasurableEmbedding (fun z => P + dir α * z) := by
    have h0 : dir α ≠ 0 := by
      rw [← norm_ne_zero_iff, norm_dir]; exact one_ne_zero
    exact (Homeomorph.addLeft P).measurableEmbedding.comp
      (Homeomorph.mulLeft₀ (dir α) h0).measurableEmbedding
  have := hmp.measure_preimage_emb hemb ((fun z => P + dir α * z) '' sector (-Q) 0 R 0)
  rw [preimage_image_eq _ hemb.injective] at this
  exact this.symm

lemma rim_turn (Q : ℂ) (R α t : ℝ) :
    rim (Q * dir (-α)) R t = rim Q R (α + t) := by
  have h1 : (Q * dir (-α)).re * Real.cos t + (Q * dir (-α)).im * Real.sin t
      = Q.re * Real.cos (α + t) + Q.im * Real.sin (α + t) := by
    simp only [dir, Complex.mul_re, Complex.mul_im, Real.cos_neg, Real.sin_neg, Real.cos_add,
      Real.sin_add]
    ring
  have h2 : (Q * dir (-α)).re ^ 2 + (Q * dir (-α)).im ^ 2 = Q.re ^ 2 + Q.im ^ 2 := by
    simp only [dir, Complex.mul_re, Complex.mul_im, Real.cos_neg, Real.sin_neg]
    linear_combination (Q.re ^ 2 + Q.im ^ 2) * Real.sin_sq_add_cos_sq α
  unfold rim
  rw [h1, h2]

lemma rim_four (Q : ℂ) (R : ℝ) (hQ : ‖Q‖ < R) (t : ℝ) :
    rim Q R t ^ 2 + rim Q R (t + π / 2) ^ 2 + rim Q R (t + π) ^ 2 + rim Q R (t + π / 2 + π) ^ 2
      = 4 * R ^ 2 := by
  have h := inside_sq hQ
  have pair : ∀ s : ℝ, rim Q R s ^ 2 + rim Q R (s + π) ^ 2
      = 4 * (Q.re * Real.cos s + Q.im * Real.sin s) ^ 2
        + 2 * (R ^ 2 - (Q.re ^ 2 + Q.im ^ 2)) := by
    intro s
    unfold rim
    rw [Real.cos_add_pi, Real.sin_add_pi]
    set d := Q.re * Real.cos s + Q.im * Real.sin s with hd
    have e : Q.re * -Real.cos s + Q.im * -Real.sin s = -d := by rw [hd]; ring
    rw [e, neg_sq]
    have hD : √(d ^ 2 + (R ^ 2 - (Q.re ^ 2 + Q.im ^ 2))) ^ 2
        = d ^ 2 + (R ^ 2 - (Q.re ^ 2 + Q.im ^ 2)) := Real.sq_sqrt (by positivity)
    linear_combination 2 * hD
  have h1 := pair t
  have h2 := pair (t + π / 2)
  rw [Real.cos_add_pi_div_two, Real.sin_add_pi_div_two] at h2
  linear_combination h1 + h2 + 4 * (Q.re ^ 2 + Q.im ^ 2) * Real.sin_sq_add_cos_sq t

/-- `pizza`. The first cut has the angle `θ`. -/
theorem pizza (O P : ℂ) (R θ : ℝ) (hP : ‖P - O‖ < R) :
    volume (⋃ j : Fin 4, sector O P R (θ + j * (π / 2))) = ENNReal.ofReal (π * R ^ 2 / 2) := by
  have hpi := Real.pi_pos
  set Q := P - O with hQ
  have hvol : ∀ j : Fin 4, volume (sector O P R (θ + j * (π / 2)))
      = ∫⁻ t in Icc (0:ℝ) (π / 4),
          ENNReal.ofReal (rim Q R (θ + j * (π / 2) + t) ^ 2 / 2) := by
    intro j
    rw [sector_volume O P R _ hP]
    refine lintegral_congr fun t => ?_
    rw [rim_turn]
  have hm : ∀ α : ℝ, NullMeasurableSet (sector O P R α) volume := by
    intro α
    have hc : Continuous dir := by
      have e2 : dir = fun t => (Real.cos t : ℂ) + (Real.sin t : ℂ) * Complex.I := by
        funext t; apply Complex.ext <;> simp [dir, -Complex.ofReal_cos, -Complex.ofReal_sin]
      rw [e2]; fun_prop
    have e : sector O P R α = ((fun p : ℝ × ℝ => P + (p.1:ℂ) * dir p.2) ''
        (Icc 0 (R + ‖P - O‖) ×ˢ Icc α (α + π / 4))) ∩ {z | ‖z - O‖ ≤ R} := by
      ext z
      constructor
      · rintro ⟨⟨ρ, t, hρ, ht, rfl⟩, h2⟩
        refine ⟨⟨(ρ, t), ⟨⟨hρ, ?_⟩, ht⟩, rfl⟩, h2⟩
        have : ‖(ρ:ℂ) * dir t‖ = ρ := by
          rw [norm_mul, norm_dir, mul_one, Complex.norm_real, Real.norm_of_nonneg hρ]
        have h3 := norm_sub_le (P + (ρ:ℂ) * dir t - O) (P - O)
        have e3 : P + (ρ:ℂ) * dir t - O - (P - O) = (ρ:ℂ) * dir t := by ring
        rw [e3, this] at h3
        show ρ ≤ R + ‖P - O‖
        linarith
      · rintro ⟨⟨p, ⟨hρ, ht⟩, rfl⟩, h2⟩
        exact ⟨⟨p.1, p.2, hρ.1, ht, rfl⟩, h2⟩
    rw [e]
    refine (IsCompact.measurableSet ?_).nullMeasurableSet
    exact ((isCompact_Icc.prod isCompact_Icc).image (by fun_prop)).inter_right
      (isClosed_le (by fun_prop) continuous_const)
  have hdisj : Pairwise (Function.onFun (AEDisjoint volume)
      fun j : Fin 4 => sector O P R (θ + j * (π / 2))) := by
    intro i j hij
    refine measure_mono_null ?_ (measure_singleton P)
    rintro z ⟨⟨⟨ρ, t, hρ, ht, e1⟩, _⟩, ⟨⟨ρ', t', hρ', ht', e2⟩, _⟩⟩
    have hz : (ρ:ℂ) * dir t = ρ' * dir t' := add_left_cancel (e1.symm.trans e2)
    have hn : ρ = ρ' := by
      have := congrArg norm hz
      rwa [norm_mul, norm_mul, norm_dir, norm_dir, mul_one, mul_one, Complex.norm_real,
        Complex.norm_real, Real.norm_of_nonneg hρ, Real.norm_of_nonneg hρ'] at this
    rcases eq_or_lt_of_le hρ with h0 | h0
    · simp [e1, ← h0]
    exfalso
    rw [← hn] at hz
    have hd : dir t = dir t' := mul_left_cancel₀ (by exact_mod_cast h0.ne') hz
    have hc : (dir t).re = (dir t').re := congrArg _ hd
    have hs : (dir t).im = (dir t').im := congrArg _ hd
    have hang : (t : Real.Angle) = (t' : Real.Angle) := Real.Angle.cos_sin_inj hc hs
    obtain ⟨k, hk⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.1 hang
    -- the two angles differ by a whole number of turns, but their ranges do not allow it
    have hi := i.isLt
    have hj := j.isLt
    have hne : (i:ℕ) ≠ (j:ℕ) := fun h => hij (Fin.ext h)
    set m : ℤ := (i:ℕ) - (j:ℕ) - 4 * k with hm
    have hm0 : m ≠ 0 := by omega
    have key : |(m:ℝ) * (π / 2)| ≤ π / 4 := by
      have e : (m:ℝ) * (π / 2) = (t - t') - ((t - (θ + i * (π / 2)))
          - (t' - (θ + j * (π / 2)))) - (k:ℝ) * (2 * π) := by
        rw [hm]; push_cast; ring
      have e' : (t - t') = 2 * π * k := hk
      rw [e, e', abs_le]
      constructor <;> linarith [ht.1, ht.2, ht'.1, ht'.2]
    have h1 : (1:ℝ) ≤ |(m:ℝ)| := by exact_mod_cast Int.one_le_abs hm0
    rw [abs_mul, abs_of_pos (by positivity : 0 < π / 2)] at key
    have := mul_le_mul_of_nonneg_right h1 (by positivity : 0 ≤ π / 2)
    linarith
  rw [measure_iUnion₀ hdisj (fun j => hm _), tsum_fintype]
  simp only [hvol]
  have hcont : ∀ β : ℝ, Continuous fun t => rim Q R (β + t) ^ 2 / 2 := by
    intro β
    exact (((rim_continuous Q R).comp (by fun_prop)).pow 2).div_const 2
  rw [← lintegral_finsetSum _ fun j _ => ((hcont _).measurable.ennreal_ofReal)]
  have hsum : ∀ t : ℝ, ∑ j : Fin 4, ENNReal.ofReal (rim Q R (θ + j * (π / 2) + t) ^ 2 / 2)
      = ENNReal.ofReal (2 * R ^ 2) := by
    intro t
    rw [← ENNReal.ofReal_sum_of_nonneg fun j _ => by positivity]
    congr 1
    rw [Fin.sum_univ_four]
    have h := rim_four Q R hP (θ + t)
    have a0 : θ + ((0 : Fin 4):ℕ) * (π / 2) + t = θ + t := by simp
    have a1 : θ + ((1 : Fin 4):ℕ) * (π / 2) + t = θ + t + π / 2 := by simp; ring
    have a2 : θ + ((2 : Fin 4):ℕ) * (π / 2) + t = θ + t + π := by
      rw [show ((2 : Fin 4):ℕ) = 2 from rfl]; push_cast; ring
    have a3 : θ + ((3 : Fin 4):ℕ) * (π / 2) + t = θ + t + π / 2 + π := by
      rw [show ((3 : Fin 4):ℕ) = 3 from rfl]; push_cast; ring
    rw [a0, a1, a2, a3]
    linear_combination h / 2
  simp only [hsum]
  rw [setLIntegral_const, Real.volume_Icc, ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  ring

/-! ### The shadow of a cube -/

/-- Space. -/
abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- The cube with the side 1, edges parallel to the axes, and the lower corner `v`. -/
def cube (v : E3) : Set E3 := {x | ∀ i, x i ∈ Icc (v i) (v i + 1)}

lemma area_shadow (u v : E3) (hu : ‖u‖ = 1) :
    volume ((ℝ ∙ u)ᗮ.orthogonalProjectionOnto '' cube v) = ENNReal.ofReal (∑ i, |u i|) := by
  have hu0 : u ≠ 0 := by rintro rfl; simp at hu
  have : Fact (Module.finrank ℝ E3 = 2 + 1) := ⟨by simp⟩
  have hrank : Module.finrank ℝ (ℝ ∙ u)ᗮ = 2 := Submodule.finrank_orthogonal_span_singleton hu0
  set b : OrthonormalBasis (Fin 2) ℝ (ℝ ∙ u)ᗮ :=
    (stdOrthonormalBasis ℝ (ℝ ∙ u)ᗮ).reindex (finCongr hrank) with hb
  let L : E3 →ₗ[ℝ] (Fin 2 → ℝ) :=
    LinearMap.pi fun a => (innerₛₗ ℝ (((b a : (ℝ ∙ u)ᗮ)) : E3))
  have hL : ∀ x a, L x a = ⟪((b a : (ℝ ∙ u)ᗮ) : E3), x⟫ := fun x a => rfl
  -- the area can be read in the coordinates of `b`
  have hcoord : volume ((ℝ ∙ u)ᗮ.orthogonalProjectionOnto '' cube v) = volume (L '' cube v) := by
    have hmp : MeasurePreserving (fun w : (ℝ ∙ u)ᗮ => WithLp.ofLp (b.repr w)) volume volume :=
      (PiLp.volume_preserving_ofLp (Fin 2)).comp b.measurePreserving_repr
    have hemb : MeasurableEmbedding (fun w : (ℝ ∙ u)ᗮ => WithLp.ofLp (b.repr w)) :=
      ((b.repr.toHomeomorph).trans
        (PiLp.homeomorph 2 fun _ : Fin 2 => ℝ)).measurableEmbedding
    have h := hmp.measure_preimage_emb hemb
      ((fun w => WithLp.ofLp (b.repr w)) '' ((ℝ ∙ u)ᗮ.orthogonalProjectionOnto '' cube v))
    rw [preimage_image_eq _ hemb.injective] at h
    rw [h, image_image]
    congr 1
    apply image_congr
    intro x _
    funext a
    rw [hL, b.repr_apply_apply]
    exact Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left (b a) x
  rw [hcoord]
  -- Parseval in the plane orthogonal to `u`
  have pars : ∀ j k : Fin 3, ∑ a, ⟪((b a : (ℝ ∙ u)ᗮ) : E3), EuclideanSpace.single j 1⟫ *
      ⟪((b a : (ℝ ∙ u)ᗮ) : E3), EuclideanSpace.single k 1⟫
      = (if j = k then 1 else 0) - u j * u k := by
    intro j k
    set ej : E3 := EuclideanSpace.single j 1 with hej
    set ek : E3 := EuclideanSpace.single k 1 with hek
    have h := b.sum_inner_mul_inner ((ℝ ∙ u)ᗮ.orthogonalProjectionOnto ej)
      ((ℝ ∙ u)ᗮ.orthogonalProjectionOnto ek)
    have h1 : ∀ a, ⟪(ℝ ∙ u)ᗮ.orthogonalProjectionOnto ej, b a⟫ = ⟪((b a : (ℝ ∙ u)ᗮ) : E3), ej⟫ := by
      intro a
      rw [real_inner_comm]
      exact Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left (b a) ej
    have h2 : ∀ a, ⟪b a, (ℝ ∙ u)ᗮ.orthogonalProjectionOnto ek⟫ = ⟪((b a : (ℝ ∙ u)ᗮ) : E3), ek⟫ :=
      fun a => Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left (b a) ek
    simp only [h1, h2] at h
    rw [h]
    have h3 : ((ℝ ∙ u)ᗮ.orthogonalProjectionOnto ej : E3) = ej - ⟪u, ej⟫ • u := by
      rw [← Submodule.starProjection_apply, Submodule.starProjection_orthogonal_val,
        Submodule.starProjection_unit_singleton ℝ hu]
    have h4 : ⟪(ℝ ∙ u)ᗮ.orthogonalProjectionOnto ej, (ℝ ∙ u)ᗮ.orthogonalProjectionOnto ek⟫
        = ⟪((ℝ ∙ u)ᗮ.orthogonalProjectionOnto ej : E3), ek⟫ :=
      Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left
        ((ℝ ∙ u)ᗮ.orthogonalProjectionOnto ej) ek
    have hjk : ⟪ej, ek⟫ = if j = k then (1:ℝ) else 0 := by
      rw [hej, hek, EuclideanSpace.inner_single_left, PiLp.single_apply]
      simp
    have huj : ⟪u, ej⟫ = u j := by rw [hej, EuclideanSpace.inner_single_right]; simp
    have huk : ⟪u, ek⟫ = u k := by rw [hek, EuclideanSpace.inner_single_right]; simp
    rw [h4, h3, inner_sub_left, real_inner_smul_left, hjk, huj, huk]
  have hu2 : u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2 = 1 := by
    have := EuclideanSpace.real_norm_sq_eq u
    rw [hu, Fin.sum_univ_three] at this
    linarith
  -- the faces
  set s : Fin 3 → ℝ := fun i => if 0 ≤ u i then 1 else 0 with hs
  set F : Fin 3 → Set E3 := fun i => {x | x ∈ cube v ∧ x i = v i + s i} with hF
  have hs01 : ∀ i, s i ∈ Icc (0:ℝ) 1 := by
    intro i; simp only [hs]; split <;> norm_num
  let M : Fin 3 → (Fin 2 → ℝ) →ₗ[ℝ] E3 := fun i =>
    (LinearMap.proj 0).smulRight (EuclideanSpace.single (i + 1) (1:ℝ))
      + (LinearMap.proj 1).smulRight (EuclideanSpace.single (i + 2) (1:ℝ))
  have hM : ∀ i y, M i y = y 0 • EuclideanSpace.single (i + 1) (1:ℝ)
      + y 1 • EuclideanSpace.single (i + 2) (1:ℝ) := fun i y => rfl
  have hMc : ∀ i y, M i y i = 0 ∧ M i y (i + 1) = y 0 ∧ M i y (i + 2) = y 1 := by
    intro i y
    rw [hM]
    fin_cases i <;> simp
  have h3 : ∀ i j : Fin 3, j = i ∨ j = i + 1 ∨ j = i + 2 := by decide
  have hface : ∀ i, F i = (fun y => (v + s i • EuclideanSpace.single i (1:ℝ)) + M i y)
      '' Icc 0 1 := by
    intro i
    set w : E3 := v + s i • EuclideanSpace.single i (1:ℝ) with hw
    have hwc : w i = v i + s i ∧ w (i + 1) = v (i + 1) ∧ w (i + 2) = v (i + 2) := by
      rw [hw]; fin_cases i <;> simp
    ext x
    constructor
    · rintro ⟨hx, hxi⟩
      refine ⟨![x (i+1) - v (i+1), x (i+2) - v (i+2)], ?_, ?_⟩
      · constructor <;> intro a <;> fin_cases a <;> simp <;>
          linarith [(hx (i+1)).1, (hx (i+1)).2, (hx (i+2)).1, (hx (i+2)).2]
      · ext j
        show w j + M i _ j = x j
        rcases h3 i j with rfl | rfl | rfl
        · rw [(hMc j _).1, hwc.1, hxi, add_zero]
        · rw [(hMc i _).2.1, hwc.2.1]; simp
        · rw [(hMc i _).2.2, hwc.2.2]; simp
    · rintro ⟨y, hy, rfl⟩
      have hi : (w + M i y) i = v i + s i := by
        show w i + M i y i = _
        rw [(hMc i y).1, hwc.1, add_zero]
      refine ⟨fun j => ?_, hi⟩
      rcases h3 i j with rfl | rfl | rfl
      · rw [hi]; exact ⟨by linarith [(hs01 j).1], by linarith [(hs01 j).2]⟩
      · show w (i+1) + M i y (i+1) ∈ _
        rw [(hMc i y).2.1, hwc.2.1]
        have a : (0:ℝ) ≤ y 0 := hy.1 0
        have b' : y 0 ≤ 1 := hy.2 0
        exact ⟨by linarith, by linarith⟩
      · show w (i+2) + M i y (i+2) ∈ _
        rw [(hMc i y).2.2, hwc.2.2]
        have a : (0:ℝ) ≤ y 1 := hy.1 1
        have b' : y 1 ≤ 1 := hy.2 1
        exact ⟨by linarith, by linarith⟩
  have hdet : ∀ i, |LinearMap.det (L ∘ₗ M i)| = |u i| := by
    intro i
    have hentry : ∀ a c, LinearMap.toMatrix' (L ∘ₗ M i) a c
        = ⟪((b a : (ℝ ∙ u)ᗮ) : E3),
            EuclideanSpace.single (if c = 0 then i + 1 else i + 2) (1:ℝ)⟫ := by
      intro a c
      rw [LinearMap.toMatrix'_apply, LinearMap.comp_apply, hL, hM]
      fin_cases c <;> simp
    have hsq : (LinearMap.det (L ∘ₗ M i)) ^ 2 = u i ^ 2 := by
      rw [← LinearMap.det_toMatrix', Matrix.det_fin_two]
      simp only [hentry, ite_true, one_ne_zero, ite_false]
      have p11 := pars (i+1) (i+1)
      have p22 := pars (i+2) (i+2)
      have p12 := pars (i+1) (i+2)
      have hne : i + 1 ≠ i + 2 := (by decide : ∀ i : Fin 3, i + 1 ≠ i + 2) i
      simp only [Fin.sum_univ_two, ite_true, ite_eq_right hne] at p11 p22 p12
      have hsum : u i ^ 2 + u (i+1) ^ 2 + u (i+2) ^ 2 = 1 := by
        fin_cases i
        · simpa using hu2
        · show u 1 ^ 2 + u 2 ^ 2 + u 0 ^ 2 = 1
          linarith
        · show u 2 ^ 2 + u 0 ^ 2 + u 1 ^ 2 = 1
          linarith
      set p := ⟪((b 0 : (ℝ ∙ u)ᗮ) : E3), EuclideanSpace.single (i+1) (1:ℝ)⟫
      set q := ⟪((b 1 : (ℝ ∙ u)ᗮ) : E3), EuclideanSpace.single (i+1) (1:ℝ)⟫
      set r := ⟪((b 0 : (ℝ ∙ u)ᗮ) : E3), EuclideanSpace.single (i+2) (1:ℝ)⟫
      set t := ⟪((b 1 : (ℝ ∙ u)ᗮ) : E3), EuclideanSpace.single (i+2) (1:ℝ)⟫
      have lag : (p * t - r * q) ^ 2
          = (p * p + q * q) * (r * r + t * t) - (p * r + q * t) ^ 2 := by ring
      rw [lag, p11, p22, p12]
      linear_combination -hsum
    exact (sq_eq_sq_iff_abs_eq_abs _ _).1 hsq
  have hFvol : ∀ i, volume (L '' F i) = ENNReal.ofReal |u i| := by
    intro i
    have e : L '' F i = (fun z => L (v + s i • EuclideanSpace.single i (1:ℝ)) + z)
        '' ((L ∘ₗ M i) '' Icc 0 1) := by
      rw [hface i, image_image, image_image]
      apply image_congr
      intro y _
      rw [map_add]; rfl
    rw [e, image_add_left, measure_preimage_add, Measure.addHaar_image_linearMap, hdet,
      Real.volume_Icc_pi]
    simp
  have hunion : L '' cube v = ⋃ i, L '' F i := by
    apply Subset.antisymm
    · rintro _ ⟨x, hx, rfl⟩
      have hne : (Finset.univ.filter fun i => u i ≠ 0).Nonempty := by
        by_contra h
        apply hu0
        ext i
        by_contra hi
        exact h ⟨i, Finset.mem_filter.2 ⟨Finset.mem_univ i, hi⟩⟩
      obtain ⟨i, hi, hmin⟩ := Finset.exists_min_image _
        (fun i => (v i + s i - x i) / u i) hne
      have hi0 : u i ≠ 0 := (Finset.mem_filter.1 hi).2
      set t := (v i + s i - x i) / u i with ht
      have hbound : ∀ j, u j ≠ 0 → 0 ≤ (v j + s j - x j) / u j := by
        intro j hj
        rcases lt_or_gt_of_ne hj with h | h
        · have : s j = 0 := by simp [hs, not_le.2 h]
          rw [this, add_zero]
          exact div_nonneg_of_nonpos (by linarith [(hx j).1]) h.le
        · have : s j = 1 := by simp [hs, h.le]
          rw [this]
          exact div_nonneg (by linarith [(hx j).2]) h.le
      have ht0 : 0 ≤ t := hbound i hi0
      set y : E3 := x + t • u with hy
      have hyc : ∀ j, y j = x j + t * u j := fun j => by rw [hy]; simp
      have hyi : y i = v i + s i := by
        rw [hyc, ht, div_mul_cancel₀ _ hi0]; ring
      have hycube : y ∈ cube v := by
        intro j
        rw [hyc]
        by_cases hj : u j = 0
        · rw [hj, mul_zero, add_zero]; exact hx j
        have hle : t ≤ (v j + s j - x j) / u j :=
          hmin j (Finset.mem_filter.2 ⟨Finset.mem_univ j, hj⟩)
        rcases lt_or_gt_of_ne hj with h | h
        · have : s j = 0 := by simp [hs, not_le.2 h]
          rw [this, add_zero, le_div_iff_of_neg h] at hle
          have := mul_nonpos_of_nonneg_of_nonpos ht0 h.le
          exact ⟨by linarith, by linarith [(hx j).2]⟩
        · have : s j = 1 := by simp [hs, h.le]
          rw [this, le_div_iff₀ h] at hle
          have := mul_nonneg ht0 h.le
          exact ⟨by linarith [(hx j).1], by linarith⟩
      refine mem_iUnion.2 ⟨i, y, ⟨hycube, hyi⟩, ?_⟩
      funext a
      have horth : ⟪((b a : (ℝ ∙ u)ᗮ) : E3), u⟫ = 0 :=
        Submodule.mem_orthogonal_singleton_iff_inner_left.1 (b a).2
      rw [hL, hL, hy, inner_add_right, real_inner_smul_right, horth, mul_zero, add_zero]
    · exact iUnion_subset fun i => image_mono fun x hx => hx.1
  have hdisj : Pairwise (Function.onFun (AEDisjoint volume) fun i => L '' F i) := by
    intro i j hij
    show volume (L '' F i ∩ L '' F j) = 0
    by_cases hi : u i = 0
    · exact measure_mono_null inter_subset_left (by rw [hFvol, hi]; simp)
    by_cases hj : u j = 0
    · exact measure_mono_null inter_subset_right (by rw [hFvol, hj]; simp)
    obtain ⟨k, hki, hkj, hk⟩ : ∃ k : Fin 3, k ≠ i ∧ k ≠ j ∧ ∀ l, l ≠ i → l ≠ j → l = k := by
      exact (by decide : ∀ i j : Fin 3, i ≠ j →
        ∃ k : Fin 3, k ≠ i ∧ k ≠ j ∧ ∀ l, l ≠ i → l ≠ j → l = k) i j hij
    set ek : E3 := EuclideanSpace.single k (1:ℝ) with hek
    set c : E3 := WithLp.toLp 2 (fun l => if l = k then 0 else v l + s l) with hc
    have hsub : L '' F i ∩ L '' F j
        ⊆ (fun z => L c + z) '' (Submodule.span ℝ {L ek} : Set (Fin 2 → ℝ)) := by
      rintro _ ⟨⟨x, ⟨hx, hxi⟩, rfl⟩, ⟨x', ⟨hx', hxj⟩, hxx⟩⟩
      -- the two points differ by a multiple of `u`
      have hd : x' - x ∈ (ℝ ∙ u) := by
        have h0 : (ℝ ∙ u)ᗮ.orthogonalProjectionOnto (x' - x) = 0 := by
          apply b.repr.injective
          rw [map_zero]
          ext a
          rw [b.repr_apply_apply, Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left,
            inner_sub_right]
          have := congrFun hxx a
          rw [hL, hL] at this
          rw [this, sub_self]; rfl
        rw [Submodule.orthogonalProjectionOnto_eq_zero_iff, Submodule.orthogonal_orthogonal] at h0
        exact h0
      obtain ⟨t, ht⟩ := Submodule.mem_span_singleton.1 hd
      have hc' : ∀ l, x' l = x l + t * u l := by
        intro l
        have := congrArg (fun z : E3 => z l) ht
        simp at this
        linarith
      have sgn : ∀ (l : Fin 3) (r : ℝ) (z : E3), z ∈ cube v → u l ≠ 0 →
          z l = v l + s l + r * u l → r ≤ 0 := by
        intro l r z hz hl he
        by_contra hr
        rw [not_le] at hr
        rcases lt_or_gt_of_ne hl with h | h
        · have : s l = 0 := by simp [hs, not_le.2 h]
          have := mul_neg_of_pos_of_neg hr h
          linarith [(hz l).1]
        · have : s l = 1 := by simp [hs, h.le]
          have := mul_pos hr h
          linarith [(hz l).2]
      have t1 : t ≤ 0 := sgn i t x' hx' hi (by rw [hc', hxi])
      have t2 : -t ≤ 0 := sgn j (-t) x hx hj (by
        have := hc' j; rw [hxj] at this; linarith)
      have t0 : t = 0 := by linarith
      have hxj' : x j = v j + s j := by
        have := hc' j; rw [t0, hxj] at this; linarith
      have hxe : x = c + x k • ek := by
        ext l
        show x l = c l + x k * ek l
        rw [hc, hek]
        by_cases hl : l = k
        · subst hl; simp
        · have : l = i ∨ l = j := by
            by_contra h
            rw [not_or] at h
            exact hl (hk l h.1 h.2)
          rcases this with rfl | rfl
          · simp [hl, hxi]
          · simp [hl, hxj']
      refine ⟨x k • L ek, Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _), ?_⟩
      conv_rhs => rw [hxe]
      rw [map_add, map_smul]
    refine measure_mono_null hsub ?_
    rw [image_add_left, measure_preimage_add]
    refine Measure.addHaar_submodule volume _ ?_
    intro htop
    have h1 := finrank_span_le_card (R := ℝ) ({L ek} : Set (Fin 2 → ℝ))
    rw [htop, finrank_top] at h1
    simp at h1
  have hmeas : ∀ i, NullMeasurableSet (L '' F i) volume := by
    intro i
    rw [hface i, image_image]
    refine (IsCompact.measurableSet ?_).nullMeasurableSet
    refine isCompact_Icc.image ?_
    exact L.continuous_of_finiteDimensional.comp
      (continuous_const.add (M i).continuous_of_finiteDimensional)
  rw [hunion, measure_iUnion₀ hdisj hmeas, tsum_fintype,
    ENNReal.ofReal_sum_of_nonneg fun i _ => abs_nonneg _]
  exact Finset.sum_congr rfl fun i _ => hFvol i

lemma integral_coordinate_gauss (i : Fin 3) :
    ∫ x : E3, |x i| * Real.exp (-‖x‖ ^ 2) = π := by
  have h1 : ∫ x : ℝ, Real.exp (-x ^ 2) = √π := by
    have := integral_gaussian 1
    simpa using this
  have h2 : ∫ x : ℝ, |x| * Real.exp (-x ^ 2) = 1 := by
    have h := integral_comp_abs (f := fun x => x * Real.exp (-x ^ 2))
    simp only [sq_abs] at h
    rw [h]
    have h' := integral_rpow_mul_exp_neg_rpow (p := 2) (q := 1) (by norm_num) (by norm_num)
    simp only [Real.rpow_one, Real.rpow_two] at h'
    rw [h']
    norm_num [Real.Gamma_one]
  set g : Fin 3 → ℝ → ℝ := fun j x => (if j = i then |x| else 1) * Real.exp (-x ^ 2) with hg
  have h3 : ∫ x : E3, |x i| * Real.exp (-‖x‖ ^ 2) = ∫ y : Fin 3 → ℝ, ∏ j, g j (y j) := by
    have hmp := PiLp.volume_preserving_toLp (Fin 3)
    rw [← hmp.integral_comp (MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).measurableEmbedding]
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    simp only [hg, Finset.prod_mul_distrib, Finset.prod_ite_eq', Finset.mem_univ, ite_true]
    rw [← Real.exp_sum, EuclideanSpace.real_norm_sq_eq, Finset.sum_neg_distrib]
  rw [h3, integral_fintype_prod_volume_eq_prod]
  have h4 : ∀ j, ∫ x : ℝ, g j x = if j = i then 1 else √π := by
    intro j
    by_cases h : j = i
    · simp only [hg, ite_eq_left h]; exact h2
    · simp only [hg, ite_eq_right h, one_mul]; exact h1
  simp only [h4]
  have hsq : √π * √π = π := Real.mul_self_sqrt Real.pi_pos.le
  fin_cases i <;> simp [Fin.prod_univ_three, hsq]

lemma integral_coordinate_sphere (i : Fin 3) :
    ∫ u : Metric.sphere (0 : E3) 1, |(u : E3) i| ∂(volume : Measure E3).toSphere = 2 * π := by
  have hdim : Module.finrank ℝ E3 = 3 := by simp
  have h1 := integral_coordinate_gauss i
  -- polar coordinates
  have hmp := (volume : Measure E3).measurePreserving_homeomorphUnitSphereProd
  have h2 : ∫ x : E3, |x i| * Real.exp (-‖x‖ ^ 2)
      = ∫ p : Metric.sphere (0 : E3) 1 × Ioi (0:ℝ), |(p.1 : E3) i| * (p.2.1 * Real.exp (-p.2.1 ^ 2))
          ∂((volume : Measure E3).toSphere.prod
            (Measure.volumeIoiPow (Module.finrank ℝ E3 - 1))) := by
    have h0 : ∫ x : E3, |x i| * Real.exp (-‖x‖ ^ 2)
        = ∫ x : ({(0:E3)}ᶜ : Set E3), |(x : E3) i| * Real.exp (-‖(x : E3)‖ ^ 2)
            ∂(volume.comap Subtype.val) := by
      rw [integral_subtype_comap (measurableSet_singleton _).compl
        (fun x : E3 => |x i| * Real.exp (-‖x‖ ^ 2)), restrict_compl_singleton]
    rw [h0, ← hmp.integral_comp (Homeomorph.measurableEmbedding _)]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    have hx : (x : E3) ≠ 0 := x.2
    have hn : (‖(x : E3)‖) ≠ 0 := norm_ne_zero_iff.2 hx
    simp only [homeomorphUnitSphereProd_apply_fst_coe, homeomorphUnitSphereProd_apply_snd_coe]
    rw [PiLp.smul_apply, smul_eq_mul, abs_mul, abs_inv, abs_norm]
    field_simp
  rw [h2, integral_prod_mul (fun u : Metric.sphere (0 : E3) 1 => |(u : E3) i|)
    (fun r : Ioi (0:ℝ) => r.1 * Real.exp (-r.1 ^ 2))] at h1
  have h3 : ∫ r : Ioi (0:ℝ), r.1 * Real.exp (-r.1 ^ 2)
      ∂(Measure.volumeIoiPow (Module.finrank ℝ E3 - 1)) = 1 / 2 := by
    rw [hdim]
    unfold Measure.volumeIoiPow
    rw [integral_withDensity_eq_integral_toReal_smul (by fun_prop)
      (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
    have e : ∀ r : Ioi (0:ℝ), (ENNReal.ofReal (r.1 ^ (3 - 1))).toReal •
        (r.1 * Real.exp (-r.1 ^ 2)) = (fun x : ℝ => x ^ 3 * Real.exp (-x ^ 2)) r.1 := by
      intro r
      rw [ENNReal.toReal_ofReal (pow_nonneg (le_of_lt r.2) _), smul_eq_mul]
      ring
    simp only [e]
    rw [integral_subtype_comap measurableSet_Ioi (fun x : ℝ => x ^ 3 * Real.exp (-x ^ 2))]
    have h' := integral_rpow_mul_exp_neg_rpow (p := 2) (q := 3) (by norm_num) (by norm_num)
    have e3 : ∀ x : ℝ, x ^ (3:ℝ) = x ^ (3:ℕ) := fun x => by
      rw [← Real.rpow_natCast]; norm_num
    simp only [e3, Real.rpow_two] at h'
    rw [h']
    have : ((3:ℝ) + 1) / 2 = 2 := by norm_num
    rw [this, Real.Gamma_two, mul_one]
  rw [h3] at h1
  linarith

/-- `cube-shadow`. The area is taken in the plane orthogonal to `u`, the mean with the surface
measure of the unit sphere. -/
theorem cube_shadow (v : E3) :
    (∀ u : E3, ‖u‖ = 1 →
      volume ((ℝ ∙ u)ᗮ.orthogonalProjectionOnto '' cube v)
        = ENNReal.ofReal (|u 0| + |u 1| + |u 2|)) ∧
    (⨍ u : Metric.sphere (0 : E3) 1,
      (volume ((ℝ ∙ (u : E3))ᗮ.orthogonalProjectionOnto '' cube v)).toReal
        ∂(volume : Measure E3).toSphere) = 3 / 2 ∧
    IsGreatest ((fun u : E3 => (volume ((ℝ ∙ u)ᗮ.orthogonalProjectionOnto '' cube v)).toReal)
      '' Metric.sphere (0 : E3) 1) (√3) := by
  have hA : ∀ u : E3, ‖u‖ = 1 →
      volume ((ℝ ∙ u)ᗮ.orthogonalProjectionOnto '' cube v)
        = ENNReal.ofReal (|u 0| + |u 1| + |u 2|) := by
    intro u hu
    rw [area_shadow u v hu, Fin.sum_univ_three]
  have hR : ∀ u : E3, ‖u‖ = 1 →
      (volume ((ℝ ∙ u)ᗮ.orthogonalProjectionOnto '' cube v)).toReal = |u 0| + |u 1| + |u 2| := by
    intro u hu
    rw [hA u hu, ENNReal.toReal_ofReal (by positivity)]
  refine ⟨hA, ?_, ?_⟩
  · have e : ∀ u : Metric.sphere (0 : E3) 1,
        (volume ((ℝ ∙ (u : E3))ᗮ.orthogonalProjectionOnto '' cube v)).toReal
          = |(u : E3) 0| + |(u : E3) 1| + |(u : E3) 2| :=
      fun u => hR u (mem_sphere_zero_iff_norm.1 u.2)
    simp only [e]
    have htot : ((volume : Measure E3).toSphere).real univ = 4 * π := by
      rw [Measure.toSphere_real_apply_univ, measureReal_def,
        EuclideanSpace.volume_ball_fin_three]
      rw [ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_ofReal zero_le_one,
        ENNReal.toReal_ofReal (by positivity)]
      simp
      ring
    have hi : ∀ i : Fin 3, Integrable (fun u : Metric.sphere (0 : E3) 1 => |(u : E3) i|)
        (volume : Measure E3).toSphere := by
      intro i
      have hc : Continuous (fun u : Metric.sphere (0 : E3) 1 => |(u : E3) i|) :=
        ((PiLp.continuous_apply 2 _ i).comp continuous_subtypeVal).abs
      exact hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have h01 : Integrable (fun u : Metric.sphere (0 : E3) 1 => |(u : E3) 0| + |(u : E3) 1|)
        (volume : Measure E3).toSphere := (hi 0).add (hi 1)
    rw [average_eq, htot, integral_add h01 (hi 2), integral_add (hi 0) (hi 1),
      integral_coordinate_sphere, integral_coordinate_sphere, integral_coordinate_sphere,
      smul_eq_mul]
    field_simp
    ring
  · have h3 : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    have h30 : 0 < √3 := Real.sqrt_pos.2 (by norm_num)
    constructor
    · set u : E3 := !₂[(√3)⁻¹, (√3)⁻¹, (√3)⁻¹] with hu
      have hn : ‖u‖ = 1 := by
        have : ‖u‖ ^ 2 = 1 := by
          rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three, hu]
          simp
          norm_num
        exact (pow_eq_one_iff_of_nonneg (norm_nonneg u) two_ne_zero).1 this
      refine ⟨u, mem_sphere_zero_iff_norm.2 hn, ?_⟩
      simp only
      rw [hR u hn, hu]
      simp [abs_of_pos h30]
      field_simp
      linarith
    · rintro _ ⟨u, hu, rfl⟩
      have hn := mem_sphere_zero_iff_norm.1 hu
      simp only
      rw [hR u hn]
      have h2 : u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2 = 1 := by
        have := EuclideanSpace.real_norm_sq_eq u
        rw [hn, Fin.sum_univ_three] at this
        linarith
      apply Real.le_sqrt_of_sq_le
      nlinarith [sq_nonneg (|u 0| - |u 1|), sq_nonneg (|u 0| - |u 2|), sq_nonneg (|u 1| - |u 2|),
        sq_abs (u 0), sq_abs (u 1), sq_abs (u 2)]

end Arche.Lessons.Claims.Integral3
