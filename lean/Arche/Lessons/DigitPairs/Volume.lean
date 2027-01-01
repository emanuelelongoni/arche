import Arche.Lessons.DigitPairs.Defs

/-!
# The pairs of points of the hexagon whose sum lies in the hexagon

Their set in `ℝ⁴` has the volume `7 / 12`.

The text puts `u = 2x + y`, `v = x + 2y` and adds up the area of `H ∩ (H - w)` over the shifts `w`,
one sixth of them being enough. The proof here departs from it in the order of integration. With
`a = 2x + y` and `c = 3y / 2` (again of determinant `3`) the hexagon is `|a| ≤ 1`,
`|c| ≤ 1 - |a| / 2`. For two points `(a₁, c₁)`, `(a₂, c₂)` and their sum, fix `a₁, a₂` first. What
remains for `(c₁, c₂)` is `|c₁| ≤ r`, `|c₂| ≤ s`, `|c₁ + c₂| ≤ t`, where `r, s, t` are
`1 - |a| / 2` for `a = a₁, a₂, a₁ + a₂`. This is a hexagon, possibly with sides of length `0`, of area
`2 (rs + st + rt) - r² - s² - t²`, by one formula without cases. Its integral over `a₂` is
`4 - 2|a₁| - 2|a₁|² + 7|a₁|³ / 6`, the integral of that over `|a₁| ≤ 1` is `21 / 4`, and
`21 / 4 / 9 = 7 / 12`.
-/

open MeasureTheory Set
open Arche.Lessons.DigitPairs.Defs
namespace Arche.Lessons.DigitPairs.Volume

/-- Fubini for the first coordinate. -/
lemma volume_slice {n : ℕ} {S : Set (Fin (n + 1) → ℝ)} (hS : MeasurableSet S) :
    volume S = ∫⁻ x : ℝ, volume {y : Fin n → ℝ | (Fin.cons x y : Fin (n + 1) → ℝ) ∈ S} := by
  have e := (volume_preserving_piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) 0).symm
  rw [← e.measure_preimage hS.nullMeasurableSet, Measure.volume_eq_prod,
    Measure.prod_apply (e.measurable hS)]
  refine lintegral_congr fun x => ?_
  congr 1
  ext y
  simp only [mem_preimage, mem_ofPred_eq]
  rw [show (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) 0).symm (x, y) =
    (Fin.cons x y : Fin (n + 1) → ℝ) from Fin.insertNth_zero' x y]

/-- The integral of a function that is `0` outside an interval and continuous on it. -/
lemma lintegral_Icc {a b : ℝ} (hab : a ≤ b) {f : ℝ → ℝ} (hf : Continuous f)
    (h0 : ∀ x ∈ Icc a b, 0 ≤ f x) {F : ℝ → ENNReal}
    (hF : ∀ x ∈ Icc a b, F x = ENNReal.ofReal (f x)) (hF' : ∀ x, x ∉ Icc a b → F x = 0) :
    ∫⁻ x, F x = ENNReal.ofReal (∫ x in a..b, f x) := by
  have h : F = (Icc a b).indicator fun x => ENNReal.ofReal (f x) := by
    ext x
    by_cases hx : x ∈ Icc a b
    · rw [indicator_of_mem hx, hF x hx]
    · rw [indicator_of_notMem hx, hF' x hx]
  rw [h, lintegral_indicator measurableSet_Icc, intervalIntegral.integral_of_le hab,
    ← integral_Icc_eq_integral_Ioc, ofReal_integral_eq_lintegral_ofReal]
  · exact hf.continuousOn.integrableOn_Icc
  · exact (ae_restrict_iff' measurableSet_Icc).2 (.of_forall h0)

/-- The area of a hexagon with three pairs of parallel sides, some of which may have length `0`. -/
lemma area {r s t : ℝ} (h1 : r ≤ s + t) (h2 : s ≤ r + t) (h3 : t ≤ r + s) :
    volume {c : Fin 2 → ℝ | |c 0| ≤ r ∧ |c 1| ≤ s ∧ |c 0 + c 1| ≤ t} =
      ENNReal.ofReal (2 * (r * s + s * t + r * t) - r ^ 2 - s ^ 2 - t ^ 2) := by
  have hm : MeasurableSet {c : Fin 2 → ℝ | |c 0| ≤ r ∧ |c 1| ≤ s ∧ |c 0 + c 1| ≤ t} := by
    apply IsClosed.measurableSet
    simp only [ofPred_and]
    refine .inter ?_ (.inter ?_ ?_) <;> exact isClosed_le (by fun_prop) (by fun_prop)
  have slice (x : ℝ) : volume {y : Fin 1 → ℝ | (Fin.cons x y : Fin 2 → ℝ) ∈
      {c : Fin 2 → ℝ | |c 0| ≤ r ∧ |c 1| ≤ s ∧ |c 0 + c 1| ≤ t}} =
      volume {y : ℝ | |x| ≤ r ∧ |y| ≤ s ∧ |x + y| ≤ t} := by
    rw [← (volume_preserving_funUnique (Fin 1) ℝ).measure_preimage_equiv]
    rfl
  rw [volume_slice hm]
  simp_rw [slice]
  rw [lintegral_Icc (a := -r) (b := r) (f := fun x => min s (t - x) + min s (t + x))
    (by linarith) (by fun_prop)]
  · congr 1
    have hc : ∀ a b, IntervalIntegrable (fun x => min s (t - x)) volume a b :=
      fun a b => (by fun_prop : Continuous fun x => min s (t - x)).intervalIntegrable a b
    have e1 : ∫ x in (-r)..r, min s (t + x) = ∫ x in (-r)..r, min s (t - x) := by
      have := intervalIntegral.integral_comp_neg (a := -r) (b := r) fun x => min s (t - x)
      simpa using this
    rw [intervalIntegral.integral_add (hc _ _)
      ((by fun_prop : Continuous fun x => min s (t + x)).intervalIntegrable _ _), e1,
      ← intervalIntegral.integral_add_adjacent_intervals (hc (-r) (t - s)) (hc (t - s) r)]
    have e2 : ∫ x in (-r)..(t - s), min s (t - x) = ∫ x in (-r)..(t - s), s := by
      refine intervalIntegral.integral_congr fun x hx => ?_
      rw [uIcc_of_le (by linarith)] at hx
      exact min_eq_left (by linarith [hx.2])
    have e3 : ∫ x in (t - s)..r, min s (t - x) = ∫ x in (t - s)..r, (t - x) := by
      refine intervalIntegral.integral_congr fun x hx => ?_
      rw [uIcc_of_le (by linarith)] at hx
      exact min_eq_right (by linarith [hx.1])
    rw [e2, e3, intervalIntegral.integral_sub (by simp) (by simp)]
    simp only [intervalIntegral.integral_const, integral_id, smul_eq_mul]
    ring
  · intro x hx
    have := hx.1; have := hx.2
    rcases min_cases s (t - x) with h | h <;> rcases min_cases s (t + x) with h' | h' <;>
      linarith
  · intro x hx
    have : {y : ℝ | |x| ≤ r ∧ |y| ≤ s ∧ |x + y| ≤ t} =
        Icc (-min s (t + x)) (min s (t - x)) := by
      ext y
      have hx' : |x| ≤ r := abs_le.2 hx
      simp only [mem_ofPred_eq, hx', true_and, mem_Icc, abs_le, le_min_iff, neg_le (b := y)]
      constructor
      · rintro ⟨⟨_, _⟩, _, _⟩; refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith
      · rintro ⟨⟨_, _⟩, _, _⟩; refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith
    rw [this, Real.volume_Icc]
    congr 1; ring
  · intro x hx
    have hx' : ¬ |x| ≤ r := fun h => hx (abs_le.1 h)
    simp [hx']

/-- The area for fixed `a₁ = x`, `a₂ = y`, if `|x|`, `|y|` and `|x + y|` are at most `1`. -/
noncomputable def g (x y : ℝ) : ℝ :=
  2 * ((1 - |x| / 2) * (1 - |y| / 2) + (1 - |y| / 2) * (1 - |x + y| / 2) +
    (1 - |x| / 2) * (1 - |x + y| / 2)) -
    (1 - |x| / 2) ^ 2 - (1 - |y| / 2) ^ 2 - (1 - |x + y| / 2) ^ 2

lemma g_neg (x y : ℝ) : g (-x) (-y) = g x y := by
  unfold g
  rw [abs_neg, abs_neg, show -x + -y = -(x + y) by ring, abs_neg]

lemma g_cont (x : ℝ) : Continuous (g x) := by unfold g; fun_prop

/-- The set of the pairs in the coordinates `a₁, a₂, c₁, c₂`. -/
def Q : Set (Fin 4 → ℝ) :=
  {p | (|p 0| ≤ 1 ∧ |p 1| ≤ 1 ∧ |p 0 + p 1| ≤ 1) ∧
    |p 2| ≤ 1 - |p 0| / 2 ∧ |p 3| ≤ 1 - |p 1| / 2 ∧ |p 2 + p 3| ≤ 1 - |p 0 + p 1| / 2}

lemma measurable_Q : MeasurableSet Q := by
  apply IsClosed.measurableSet
  simp only [Q, ofPred_and]
  refine .inter (.inter ?_ (.inter ?_ ?_)) (.inter ?_ (.inter ?_ ?_)) <;>
    exact isClosed_le (by fun_prop) (by fun_prop)

/-- The area of the slice of `Q` over `a₁ = x`, `a₂ = y`. -/
noncomputable def A (x y : ℝ) : ENNReal :=
  if |x| ≤ 1 ∧ |y| ≤ 1 ∧ |x + y| ≤ 1 then ENNReal.ofReal (g x y) else 0

lemma area_slice (x y : ℝ) :
    volume {c : Fin 2 → ℝ | (Fin.cons x (Fin.cons y c : Fin 3 → ℝ) : Fin 4 → ℝ) ∈ Q} = A x y := by
  have h : {c : Fin 2 → ℝ | (Fin.cons x (Fin.cons y c : Fin 3 → ℝ) : Fin 4 → ℝ) ∈ Q} =
      {c : Fin 2 → ℝ | (|x| ≤ 1 ∧ |y| ≤ 1 ∧ |x + y| ≤ 1) ∧ |c 0| ≤ 1 - |x| / 2 ∧
        |c 1| ≤ 1 - |y| / 2 ∧ |c 0 + c 1| ≤ 1 - |x + y| / 2} := rfl
  rw [h, A]
  split_ifs with hxy
  · simp only [hxy, true_and, and_self]
    have := abs_nonneg x; have := abs_nonneg y; have := abs_nonneg (x + y)
    obtain ⟨_, _, _⟩ := hxy
    exact area (by linarith) (by linarith) (by linarith)
  · simp [hxy]

lemma g_nonneg {x y : ℝ} (h : |x| ≤ 1 ∧ |y| ≤ 1 ∧ |x + y| ≤ 1) : 0 ≤ g x y := by
  have hx := abs_nonneg x; have hy := abs_nonneg y; have hz := abs_nonneg (x + y)
  obtain ⟨h1, h2, h3⟩ := h
  unfold g
  generalize |x| = p at *
  generalize |y| = q at *
  generalize |x + y| = r at *
  nlinarith [mul_nonneg hx hy, mul_nonneg hy hz, mul_nonneg hx hz,
    mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 h2), mul_nonneg (sub_nonneg.2 h2) (sub_nonneg.2 h3),
    mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 h3), mul_nonneg hx (sub_nonneg.2 h1),
    mul_nonneg hy (sub_nonneg.2 h2), mul_nonneg hz (sub_nonneg.2 h3)]

/-- The volume for fixed `a₁ = x`, if `|x| ≤ 1`. -/
noncomputable def G (x : ℝ) : ℝ := 4 - 2 * |x| - 2 * |x| ^ 2 + 7 / 6 * |x| ^ 3

lemma integral_quad (a b c d e : ℝ) :
    ∫ y in a..b, (c + d * y + e * y ^ 2) =
      c * (b - a) + d * ((b ^ 2 - a ^ 2) / 2) + e * ((b ^ 3 - a ^ 3) / 3) := by
  have i (f : ℝ → ℝ) (hf : Continuous f) : IntervalIntegrable f volume a b :=
    hf.intervalIntegrable a b
  rw [intervalIntegral.integral_add (i _ (by fun_prop)) (i _ (by fun_prop)),
    intervalIntegral.integral_add (i _ (by fun_prop)) (i _ (by fun_prop)),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    integral_id, integral_pow, intervalIntegral.integral_const, smul_eq_mul]
  norm_num
  ring

lemma integral_g {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1) : ∫ y in (-1)..(1 - x), g x y = G x := by
  have hc (a b : ℝ) : IntervalIntegrable (g x) volume a b := (g_cont x).intervalIntegrable a b
  have e1 : ∫ y in (-1)..(-x), g x y = ∫ y in (-1)..(-x), ((3 - x ^ 2) + (2 - x) * y + 0 * y ^ 2) := by
    refine intervalIntegral.integral_congr fun y hy => ?_
    rw [uIcc_of_le (by linarith)] at hy
    simp only [g, abs_of_nonneg h0, abs_of_nonpos (by linarith [hy.2] : y ≤ 0),
      abs_of_nonpos (by linarith [hy.2] : x + y ≤ 0)]
    ring
  have e2 : ∫ y in (-x)..0, g x y = ∫ y in (-x)..0, ((3 - 2 * x) + (-x) * y + (-1) * y ^ 2) := by
    refine intervalIntegral.integral_congr fun y hy => ?_
    rw [uIcc_of_le (by linarith)] at hy
    simp only [g, abs_of_nonneg h0, abs_of_nonpos hy.2,
      abs_of_nonneg (by linarith [hy.1] : 0 ≤ x + y)]
    ring
  have e3 : ∫ y in 0..(1 - x), g x y =
      ∫ y in 0..(1 - x), ((3 - 2 * x) + (x - 2) * y + 0 * y ^ 2) := by
    refine intervalIntegral.integral_congr fun y hy => ?_
    rw [uIcc_of_le (by linarith)] at hy
    simp only [g, abs_of_nonneg h0, abs_of_nonneg hy.1,
      abs_of_nonneg (by linarith [hy.1] : 0 ≤ x + y)]
    ring
  rw [← intervalIntegral.integral_add_adjacent_intervals (hc (-1) (-x)) (hc (-x) (1 - x)),
    ← intervalIntegral.integral_add_adjacent_intervals (hc (-x) 0) (hc 0 (1 - x)), e1, e2, e3,
    integral_quad, integral_quad, integral_quad, G, abs_of_nonneg h0]
  ring

lemma lintegral_A_of_nonneg {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1) :
    ∫⁻ y, A x y = ENNReal.ofReal (G x) := by
  have hx : |x| ≤ 1 := abs_le.2 ⟨by linarith, h1⟩
  have key (y : ℝ) : (|x| ≤ 1 ∧ |y| ≤ 1 ∧ |x + y| ≤ 1) ↔ y ∈ Icc (-1) (1 - x) := by
    simp only [hx, true_and, abs_le, mem_Icc]
    constructor
    · rintro ⟨⟨_, _⟩, _, _⟩; constructor <;> linarith
    · rintro ⟨_, _⟩; refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith
  rw [← integral_g h0 h1]
  exact lintegral_Icc (by linarith) (g_cont x) (fun y hy => g_nonneg ((key y).2 hy))
    (fun y hy => ite_eq_left ((key y).2 hy)) (fun y hy => ite_eq_right fun h => hy ((key y).1 h))

lemma lintegral_A {x : ℝ} (hx : |x| ≤ 1) : ∫⁻ y, A x y = ENNReal.ofReal (G x) := by
  rcases le_total 0 x with h | h
  · exact lintegral_A_of_nonneg h (abs_le.1 hx).2
  · have hA (y : ℝ) : A x y = A (-x) (-y) := by
      unfold A
      rw [g_neg, abs_neg, abs_neg, show -x + -y = -(x + y) by ring, abs_neg]
    simp_rw [hA]
    rw [lintegral_neg_eq_self (fun y => A (-x) y),
      lintegral_A_of_nonneg (by linarith) (by linarith [(abs_le.1 hx).1])]
    simp [G]

lemma integral_G : ∫ x in (-1 : ℝ)..1, G x = 21 / 4 := by
  have hc : Continuous G := by unfold G; fun_prop
  have hi (a b : ℝ) : IntervalIntegrable G volume a b := hc.intervalIntegrable a b
  have hn : ∫ x in (-1 : ℝ)..0, G x = ∫ x in (0 : ℝ)..1, G x := by
    have := intervalIntegral.integral_comp_neg (a := 0) (b := 1) G
    rw [neg_zero] at this
    rw [← this]
    simp [G]
  have hp : ∫ x in (0 : ℝ)..1, G x =
      ∫ x in (0 : ℝ)..1, ((4 + (-2) * x + (-2) * x ^ 2) + 7 / 6 * x ^ 3) := by
    refine intervalIntegral.integral_congr fun x hx => ?_
    rw [uIcc_of_le zero_le_one] at hx
    simp only [G, abs_of_nonneg hx.1]
    ring
  rw [← intervalIntegral.integral_add_adjacent_intervals (hi (-1) 0) (hi 0 1), hn, hp,
    intervalIntegral.integral_add
      ((by fun_prop : Continuous fun x : ℝ => 4 + (-2) * x + (-2) * x ^ 2).intervalIntegrable _ _)
      ((by fun_prop : Continuous fun x : ℝ => 7 / 6 * x ^ 3).intervalIntegrable _ _),
    integral_quad, intervalIntegral.integral_const_mul, integral_pow]
  norm_num

lemma volume_Q : volume Q = ENNReal.ofReal (21 / 4) := by
  have hs (x : ℝ) : volume {y : Fin 3 → ℝ | (Fin.cons x y : Fin 4 → ℝ) ∈ Q} = ∫⁻ y, A x y := by
    have hm : Measurable fun y : Fin 3 → ℝ => (Fin.cons x y : Fin 4 → ℝ) :=
      measurable_pi_iff.2 fun i => by
        refine Fin.cases ?_ (fun j => ?_) i
        · exact measurable_const
        · exact measurable_pi_apply j
    exact (volume_slice (hm measurable_Q)).trans (lintegral_congr fun y => area_slice x y)
  rw [volume_slice measurable_Q]
  simp_rw [hs]
  rw [← integral_G]
  refine lintegral_Icc (by norm_num) (by unfold G; fun_prop) (fun x hx => ?_)
    (fun x hx => lintegral_A (abs_le.2 hx)) (fun x hx => ?_)
  · have h1 : |x| ≤ 1 := abs_le.2 hx
    have h0 := abs_nonneg x
    unfold G
    nlinarith [pow_nonneg h0 3, mul_nonneg h0 (sub_nonneg.2 h1)]
  · have h : ¬ |x| ≤ 1 := fun h => hx (abs_le.1 h)
    simp [A, h]

/-- The change of coordinates: `a = 2x + y`, `c = 3y / 2` for each of the two points. -/
noncomputable def M : Matrix (Fin 4) (Fin 4) ℝ :=
  !![2, 1, 0, 0; 0, 0, 2, 1; 0, 3 / 2, 0, 0; 0, 0, 0, 3 / 2]

lemma det_M : M.det = -9 := by
  simp [M, Matrix.det_succ_row_zero, Fin.sum_univ_succ, Fin.succAbove]
  norm_num

lemma hex_iff (x y : ℝ) : Hex x y ↔ |2 * x + y| ≤ 1 ∧ |3 / 2 * y| ≤ 1 - |2 * x + y| / 2 := by
  unfold Hex
  constructor
  · rintro ⟨h1, h2, h3⟩
    refine ⟨h1, ?_⟩
    rw [abs_le] at h2 h3 ⊢
    rcases abs_cases (2 * x + y) with ⟨h, _⟩ | ⟨h, _⟩ <;> rw [h] <;> constructor <;> linarith
  · rintro ⟨h1, h2⟩
    have h4 := le_abs_self (2 * x + y)
    have h5 := neg_abs_le (2 * x + y)
    rw [abs_le] at h2
    refine ⟨h1, abs_le.2 ⟨?_, ?_⟩, abs_le.2 ⟨?_, ?_⟩⟩ <;> linarith

lemma pairs_eq : Pairs = M.mulVecLin ⁻¹' Q := by
  ext p
  have e0 : M.mulVecLin p 0 = 2 * p 0 + p 1 := by
    simp [M, Matrix.mulVec, dotProduct, Fin.sum_univ_succ]
  have e1 : M.mulVecLin p 1 = 2 * p 2 + p 3 := by
    simp [M, Matrix.mulVec, dotProduct, Fin.sum_univ_succ]
  have e2 : M.mulVecLin p 2 = 3 / 2 * p 1 := by
    simp [M, Matrix.mulVec, dotProduct, Fin.sum_univ_succ]
  have e3 : M.mulVecLin p 3 = 3 / 2 * p 3 := by
    simp [M, Matrix.mulVec, dotProduct, Fin.sum_univ_succ]
  simp only [Pairs, Q, mem_preimage, mem_ofPred_eq, e0, e1, e2, e3, hex_iff]
  rw [show 2 * (p 0 + p 2) + (p 1 + p 3) = 2 * p 0 + p 1 + (2 * p 2 + p 3) by ring,
    show 3 / 2 * (p 1 + p 3) = 3 / 2 * p 1 + 3 / 2 * p 3 by ring]
  tauto

/-- The pairs of points of the hexagon whose sum lies in the hexagon have the volume `7 / 12` in
`ℝ⁴`. -/
theorem volume_pairs : MeasureTheory.volume.real Arche.Lessons.DigitPairs.Defs.Pairs = 7 / 12 := by
  have hd : LinearMap.det (M.mulVecLin) = -9 := by rw [Matrix.det_mulVecLin, det_M]
  rw [Measure.real, pairs_eq, Measure.addHaar_preimage_linearMap _ (by rw [hd]; norm_num), hd,
    volume_Q, ← ENNReal.ofReal_mul (abs_nonneg _), ENNReal.toReal_ofReal (by positivity)]
  norm_num [abs_of_pos]

end Arche.Lessons.DigitPairs.Volume
