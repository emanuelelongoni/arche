import Arche.Lessons.FourierPointwise.Shared
import Arche.Lessons.FourierSeries.RiemannLebesgue
import Arche.Lessons.MeasureTheory.ContinuousDense

open MeasureTheory Filter Topology
open scoped Real ENNReal
noncomputable section
namespace Arche.Lessons.FourierPointwise.Kernel
open Shared

/-! Step 1: the integral formula. -/

/-- The geometric sum, multiplied by the sine. -/
lemma D_sin (N : ℕ) (t : ℝ) : D N t * Real.sin (π * t) = Real.sin ((2 * N + 1) * π * t) := by
  induction N with
  | zero => simp [D]
  | succ N ih =>
    have step : D (N+1) t = D N t + 2 * Real.cos (2 * π * (N + 1) * t) := by
      simp only [D, Finset.sum_range_succ]; ring
    rw [step, add_mul, ih]
    have h := Real.sin_sub_sin ((2 * (N+1) + 1) * π * t) ((2 * N + 1) * π * t)
    rw [show ((2 * ((N:ℝ)+1) + 1) * π * t - (2 * N + 1) * π * t) / 2 = π * t by ring,
      show ((2 * ((N:ℝ)+1) + 1) * π * t + (2 * N + 1) * π * t) / 2 = 2 * π * (N+1) * t by ring] at h
    push_cast
    linarith

lemma sin_pos {t : ℝ} (h0 : 0 < t) (h1 : t ≤ 1/2) : 0 < Real.sin (π * t) :=
  lt_of_lt_of_le (by linarith) (two_t_le h0.le h1)

lemma D_quot (N : ℕ) {t : ℝ} (h0 : 0 < t) (h1 : t ≤ 1/2) :
    D N t = Real.sin ((2 * N + 1) * π * t) / Real.sin (π * t) := by
  rw [eq_div_iff (sin_pos h0 h1).ne', D_sin]

/-- Only the term `n = 0` contributes to the integral over a period. -/
lemma D_period (N : ℕ) : (∫ t in (-(1/2):ℝ)..(1/2), (D N t : ℂ)) = 1 := by
  simp only [D_waves]
  rw [intervalIntegral.integral_finsetSum fun n _ => (wave_cont n).intervalIntegrable _ _]
  simp only [wave_mean']
  simp

/-- Half of the mass belongs to `[0, 1/2]`. -/
lemma D_half (N : ℕ) : (∫ t in (0:ℝ)..(1/2), D N t) = 1/2 := by
  have h := (per_const 1).fold (K := fun t => (D N t : ℂ)) (by fun_prop)
    (fun t => by rw [D_even]) 0
  simp only [one_mul] at h
  rw [D_period, intervalIntegral.integral_const_mul, intervalIntegral.integral_ofReal] at h
  have h' : (1:ℝ) = (1 + 1) * ∫ t in (0:ℝ)..(1/2), D N t := by exact_mod_cast h
  linarith

/-- The integral formula for the partial sums. -/
lemma formula {f : ℝ → ℂ} (hf : Per f) (N : ℕ) (x : ℝ) :
    S f N x = ∫ t in (0:ℝ)..(1/2), (f (x + t) + f (x - t)) * D N t := by
  have h := hf.conv (Finset.Icc (-(N:ℤ)) N) (fun _ => 1) x
  simp only [one_mul, ← D_waves] at h
  rw [S, h, hf.fold (K := fun t => (D N t : ℂ)) (by fun_prop) (fun t => by rw [D_even])]

/-! Step 2: oscillation. -/

/-- The filter `|s| → ∞` on the real line. -/
abbrev far : Filter ℝ := comap (abs : ℝ → ℝ) atTop

lemma oscillation {a b : ℝ} (hab : a < b) {h : ℝ → ℂ} (hh : IntegrableOn h (Set.Ioo a b)) :
    Tendsto (fun s : ℝ => ∫ t in a..b, h t * Complex.exp (2 * π * Complex.I * s * t)) far (𝓝 0) := by
  have hi : IntegrableOn h (Set.Ioc a b) := (integrableOn_Ioc_iff_integrableOn_Ioo).mpr hh
  have h1 : MemLp h 1 (volume.restrict (Set.Ioc a b)) := memLp_one_iff_integrable.mpr hi
  rw [Metric.tendsto_nhds]
  intro ε he
  obtain ⟨g, hg, cg, -⟩ := MeasureTheory.ContinuousDense.approximate ENNReal.one_ne_top le_rfl h1
    (ε := ENNReal.ofReal (ε/2)) (by simpa using he)
  have gi : IntegrableOn g (Set.Ioc a b) := (cg.integrableOn_Icc).mono_set Set.Ioc_subset_Icc_self
  have close : (∫ t in a..b, ‖h t - g t‖) ≤ ε/2 := by
    rw [intervalIntegral.integral_of_le hab.le]
    change (∫ t in Set.Ioc a b, ‖(h - g) t‖) ≤ _
    rw [integral_norm_eq_lintegral_eNorm (hi.sub gi).aestronglyMeasurable]
    rw [eLpNorm_one_eq_lintegral_eNorm (hi.sub gi).aestronglyMeasurable] at hg
    exact ENNReal.toReal_le_of_le_ofReal (by positivity) hg.le
  have lim := FourierSeries.RiemannLebesgue.steps hab cg.continuousOn (f := g)
  filter_upwards [Metric.tendsto_nhds.mp lim (ε/2) (half_pos he)] with s hs
  rw [dist_zero_right] at hs ⊢
  have ih : IntervalIntegrable h volume a b := (intervalIntegrable_iff_integrableOn_Ioc_of_le hab.le).mpr hi
  have ig : IntervalIntegrable g volume a b := cg.intervalIntegrable _ _
  have ce : Continuous fun t : ℝ => Complex.exp (2 * π * Complex.I * s * t) := by fun_prop
  have split : (∫ t in a..b, h t * Complex.exp (2 * π * Complex.I * s * t)) =
      (∫ t in a..b, (h t - g t) * Complex.exp (2 * π * Complex.I * s * t)) +
        FourierSeries.RiemannLebesgue.J g a b s := by
    unfold FourierSeries.RiemannLebesgue.J FourierSeries.RiemannLebesgue.wave
    rw [← intervalIntegral.integral_add ((ih.sub ig).mul_continuousOn ce.continuousOn)
      (ig.mul_continuousOn ce.continuousOn)]
    exact intervalIntegral.integral_congr fun t _ => by ring
  have small : ‖∫ t in a..b, (h t - g t) * Complex.exp (2 * π * Complex.I * s * t)‖ ≤ ε/2 := by
    refine (intervalIntegral.norm_integral_le_integral_norm hab.le).trans (le_of_eq_of_le ?_ close)
    refine intervalIntegral.integral_congr fun t _ => ?_
    have := FourierSeries.RiemannLebesgue.unit s t
    unfold FourierSeries.RiemannLebesgue.wave at this
    simp only [norm_mul, this, mul_one]
  rw [split]
  linarith [norm_add_le (∫ t in a..b, (h t - g t) * Complex.exp (2 * π * Complex.I * s * t))
    (FourierSeries.RiemannLebesgue.J g a b s)]

/-! Step 3: integrals of the kernel. -/

/-- The integral of the kernel from zero. -/
def P (N : ℕ) (x : ℝ) : ℝ := ∫ t in (0:ℝ)..x, D N t

/-- The integral of the absolute value over `[kd, x]`, a piece between two zeros. -/
def piece (N k : ℕ) (x : ℝ) : ℝ := ∫ t in (k * (1 / (2 * N + 1)) : ℝ)..x, |D N t|

lemma abs_cont (N : ℕ) : Continuous fun t => |D N t| := (D_cont N).abs

/-- The sign on the piece with the number `k`. -/
lemma sign (N k : ℕ) {t : ℝ} (h0 : 0 < t) (h1 : t ≤ 1/2) (l : (k * (1 / (2 * N + 1)) : ℝ) ≤ t)
    (u : t ≤ (k + 1) * (1 / (2 * N + 1))) : (-1) ^ k * D N t = |D N t| := by
  have hN : (0:ℝ) < 2 * N + 1 := by positivity
  have l' : (k:ℝ) ≤ (2*N+1) * t := by
    rw [mul_one_div, div_le_iff₀ hN] at l; linarith
  have u' : (2*N+1) * t ≤ k + 1 := by
    rw [mul_one_div, le_div_iff₀ hN] at u; linarith
  have pos : 0 ≤ (-1) ^ k * D N t := by
    have h := Real.sin_nonneg_of_nonneg_of_le_pi (x := (2*N+1)*π*t - k*π)
      (by nlinarith [Real.pi_pos]) (by nlinarith [Real.pi_pos])
    rw [Real.sin_sub_nat_mul_pi, ← D_sin, ← mul_assoc] at h
    exact nonneg_of_mul_nonneg_left h (sin_pos h0 h1)
  rw [← abs_of_nonneg pos, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]

/-- The numerator keeps its absolute value and the sine increases. -/
lemma smaller (N : ℕ) {t : ℝ} (h0 : 0 < t) (h1 : t + 1 / (2 * N + 1) ≤ 1/2) :
    |D N (t + 1 / (2 * N + 1))| ≤ |D N t| := by
  have hN : (0:ℝ) < 2 * N + 1 := by positivity
  have hd : (0:ℝ) < 1 / (2 * N + 1) := by positivity
  rw [D_quot N h0 (by linarith), D_quot N (by linarith) h1, abs_div, abs_div]
  have num : Real.sin ((2*N+1)*π*(t + 1/(2*N+1))) = - Real.sin ((2*N+1)*π*t) := by
    rw [← Real.sin_add_pi]; congr 1; field_simp
  rw [num, abs_neg, abs_of_pos (sin_pos h0 (by linarith)), abs_of_pos (sin_pos (by linarith) h1)]
  refine div_le_div_of_nonneg_left (abs_nonneg _) (sin_pos h0 (by linarith)) ?_
  exact Real.sin_le_sin_of_le_of_le_pi_div_two (by nlinarith [Real.pi_pos])
    (by nlinarith [Real.pi_pos]) (by nlinarith [Real.pi_pos])

/-- On a piece the integral moves by the area of the part of the piece. -/
lemma along (N k : ℕ) {x : ℝ} (l : (k * (1 / (2 * N + 1)) : ℝ) ≤ x)
    (u : x ≤ (k + 1) * (1 / (2 * N + 1))) (h : x ≤ 1/2) :
    P N x = P N (k * (1 / (2 * N + 1))) + (-1) ^ k * piece N k x := by
  unfold P piece
  rw [← intervalIntegral.integral_add_adjacent_intervals ((D_cont N).intervalIntegrable 0
    (k * (1 / (2 * N + 1)))) ((D_cont N).intervalIntegrable _ x), ← intervalIntegral.integral_const_mul]
  congr 1
  rw [intervalIntegral.integral_of_le l, intervalIntegral.integral_of_le l]
  refine setIntegral_congr_fun measurableSet_Ioc fun t ht => ?_
  have k0 : (0:ℝ) ≤ k * (1 / (2 * N + 1)) := by positivity
  rw [← sign N k (k0.trans_lt ht.1) (ht.2.trans h) ht.1.le (ht.2.trans u), ← mul_assoc, ← mul_pow]
  simp

lemma piece_mono (N k : ℕ) {x y : ℝ} (l : (k * (1 / (2 * N + 1)) : ℝ) ≤ x) (h : x ≤ y) :
    piece N k x ≤ piece N k y := by
  unfold piece
  exact intervalIntegral.integral_mono_interval le_rfl l h
    (Eventually.of_forall fun _ => abs_nonneg _) ((abs_cont N).intervalIntegrable _ _)

/-- The areas of the pieces decrease, also when the last one is incomplete. -/
lemma decrease (N k : ℕ) {x : ℝ} (l : ((k + 1 : ℕ) * (1 / (2 * N + 1)) : ℝ) ≤ x)
    (u : x ≤ ((k + 1 : ℕ) + 1) * (1 / (2 * N + 1))) (h : x ≤ 1/2) :
    piece N (k + 1) x ≤ piece N k ((k + 1 : ℕ) * (1 / (2 * N + 1))) := by
  set d : ℝ := 1 / (2 * N + 1) with hd
  have dp : 0 < d := by positivity
  push_cast at l u ⊢
  have k0 : (0:ℝ) ≤ k * d := by positivity
  have shift : piece N (k+1) x = ∫ t in (k*d)..(x - d), |D N (t + d)| := by
    rw [intervalIntegral.integral_comp_add_right (fun t => |D N t|)]
    unfold piece; rw [← hd]; congr 1 <;> push_cast <;> ring
  refine le_trans ?_ (piece_mono N k (x := x - d) (by rw [← hd]; linarith) (by linarith))
  rw [shift]; unfold piece; rw [← hd]
  have cs : Continuous fun t => |D N (t + d)| := (abs_cont N).comp (by fun_prop)
  rw [intervalIntegral.integral_of_le (by linarith), intervalIntegral.integral_of_le (by linarith)]
  refine setIntegral_mono_on (cs.integrableOn_Ioc) ((abs_cont N).integrableOn_Ioc) measurableSet_Ioc ?_
  intro t ht
  exact smaller N (k0.trans_lt ht.1) (by rw [← hd]; linarith [ht.2])

/-- An alternating sum with decreasing terms stays between zero and its first term. -/
lemma alternate (N k : ℕ) (hk : k ≤ N) :
    (Even k → 0 ≤ P N (k * (1/(2*N+1))) ∧ ∀ x : ℝ, (k * (1/(2*N+1)) : ℝ) ≤ x →
      x ≤ (k+1) * (1/(2*N+1)) → x ≤ 1/2 → P N (k * (1/(2*N+1))) + piece N k x ≤ P N (1/(2*N+1))) ∧
    (Odd k → P N (k * (1/(2*N+1))) ≤ P N (1/(2*N+1)) ∧ ∀ x : ℝ, (k * (1/(2*N+1)) : ℝ) ≤ x →
      x ≤ (k+1) * (1/(2*N+1)) → x ≤ 1/2 → 0 ≤ P N (k * (1/(2*N+1))) - piece N k x) := by
  induction k with
  | zero =>
    refine ⟨fun _ => ⟨by simp [P], fun x l u h => ?_⟩, fun h => absurd h (by decide)⟩
    simp only [CharP.cast_eq_zero, zero_mul, zero_add, one_mul] at l u ⊢
    have first : P N (1/(2*N+1)) = piece N 0 (1/(2*N+1)) := by
      rcases N.eq_zero_or_pos with rfl | hn
      · simp [P, piece, D]
      · have : (1:ℝ) ≤ N := by exact_mod_cast hn
        have h := along N 0 (x := 1/(2*N+1)) (by simp; positivity) (by simp)
          (by rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith)
        simpa [P] using h
    rw [first]
    have : P N 0 = 0 := by simp [P]
    rw [this, zero_add]
    exact piece_mono N 0 (by simpa using l) u
  | succ k ih =>
    have hN : (0:ℝ) < 2 * N + 1 := by positivity
    have half : ((k + 1 : ℕ) * (1/(2*N+1)) : ℝ) ≤ 1/2 := by
      rw [mul_one_div, div_le_iff₀ hN]
      have : ((k+1:ℕ):ℝ) ≤ N := by exact_mod_cast hk
      linarith
    have low : (k * (1/(2*N+1)) : ℝ) ≤ (k + 1 : ℕ) * (1/(2*N+1)) := by gcongr; simp
    have next := along N k low (by push_cast; rfl) half
    obtain ⟨ev, od⟩ := ih (by omega)
    have area := fun x l u h => decrease N k (x := x) l u h
    constructor
    · intro h
      have ho : Odd k := by rcases Nat.even_or_odd k with e | o
                            · exact absurd h (by rw [Nat.even_add_one]; exact not_not.mpr e)
                            · exact o
      obtain ⟨p, q⟩ := od ho
      rw [ho.neg_one_pow] at next
      have q' := q _ low (by push_cast; rfl) half
      exact ⟨by linarith, fun x l u h => by linarith [area x l u h]⟩
    · intro h
      have he : Even k := by rcases Nat.even_or_odd k with e | o
                             · exact e
                             · exact absurd h (by rw [Nat.odd_add_one]; exact not_not.mpr o)
      obtain ⟨p, q⟩ := ev he
      rw [he.neg_one_pow] at next
      have q' := q _ low (by push_cast; rfl) half
      exact ⟨by linarith, fun x l u h => by linarith [area x l u h]⟩

lemma D_le (N : ℕ) (t : ℝ) : |D N t| ≤ 2 * N + 1 := by
  rw [← Real.norm_eq_abs, ← Complex.norm_real, D_waves]
  refine (norm_sum_le _ _).trans ?_
  simp only [wave_norm, Finset.sum_const, Int.card_Icc, nsmul_eq_mul, mul_one]
  have : (((N:ℤ) + 1 - -(N:ℤ)).toNat) = 2 * N + 1 := by omega
  rw [this]; push_cast; rfl

lemma first_le (N : ℕ) : P N (1/(2*N+1)) ≤ 1 := by
  have hN : (0:ℝ) < 2 * N + 1 := by positivity
  have h := intervalIntegral.integral_mono_on (μ := volume) (a := 0) (b := 1/(2*N+1)) (by positivity)
    ((D_cont N).intervalIntegrable _ _) (intervalIntegrable_const (c := (2*N+1:ℝ)))
    (fun t _ => (le_abs_self _).trans (D_le N t))
  rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero, one_div_mul_cancel hN.ne'] at h
  exact h

lemma between (N : ℕ) {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1/2) :
    0 ≤ P N x ∧ P N x ≤ P N (1/(2*N+1)) := by
  have hN : (0:ℝ) < 2 * N + 1 := by positivity
  let k := ⌊(2*N+1) * x⌋₊
  have l : (k:ℝ) ≤ (2*N+1) * x := Nat.floor_le (by positivity)
  have u : (2*N+1) * x < k + 1 := Nat.lt_floor_add_one _
  have hk : k ≤ N := by
    have : (k:ℝ) < N + 1 := by nlinarith
    exact_mod_cast Nat.lt_succ_iff.mp (by exact_mod_cast this)
  have l' : (k * (1/(2*N+1)) : ℝ) ≤ x := by rw [mul_one_div, div_le_iff₀ hN]; linarith
  have u' : x ≤ (k+1) * (1/(2*N+1)) := by rw [mul_one_div, le_div_iff₀ hN]; linarith
  have eq := along N k l' u' h1
  have pos : 0 ≤ piece N k x := intervalIntegral.integral_nonneg l' fun _ _ => abs_nonneg _
  obtain ⟨ev, od⟩ := alternate N k hk
  rcases Nat.even_or_odd k with e | o
  · obtain ⟨p, q⟩ := ev e
    rw [e.neg_one_pow] at eq
    exact ⟨by linarith, by linarith [q x l' u' h1]⟩
  · obtain ⟨p, q⟩ := od o
    rw [o.neg_one_pow] at eq
    exact ⟨by linarith [q x l' u' h1], by linarith⟩

/-! Step 4: the sine sums. -/

/-- The sine sum of part (d). -/
def sines (n : ℕ) (x : ℝ) : ℝ := ∑ k ∈ Finset.range n, Real.sin (2 * π * (k + 1) * x) / (k + 1)

/-- Integrate the cosine sum term by term. -/
lemma sines_eq (n : ℕ) (x : ℝ) : sines n x = π * (P n x - x) := by
  have term (k : ℕ) : (∫ t in (0:ℝ)..x, Real.cos (2 * π * (k+1) * t)) =
      Real.sin (2 * π * (k+1) * x) / (2 * π * (k+1)) := by
    rw [intervalIntegral.integral_comp_mul_left (fun t => Real.cos t) (by positivity), integral_cos]
    simp [div_eq_inv_mul]
  have cont (k : ℕ) : IntervalIntegrable (fun t : ℝ => Real.cos (2 * π * (k+1) * t)) volume 0 x :=
    Continuous.intervalIntegrable (by fun_prop) _ _
  unfold P D
  rw [intervalIntegral.integral_add intervalIntegrable_const
    (Continuous.intervalIntegrable (by fun_prop) _ _), intervalIntegral.integral_const_mul,
    intervalIntegral.integral_finsetSum fun k _ => cont k]
  simp only [term, intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_one,
    add_sub_cancel_left, sines, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  field_simp

lemma sines_bound (n : ℕ) (x : ℝ) : |sines n x| ≤ π := by
  have small {y : ℝ} (h0 : 0 ≤ y) (h1 : y ≤ 1/2) : |sines n y| ≤ π := by
    have h := between n h0 h1
    have := first_le n
    rw [sines_eq, abs_mul, abs_of_pos Real.pi_pos]
    exact mul_le_of_le_one_right Real.pi_pos.le (abs_le.mpr ⟨by linarith, by linarith⟩)
  have odd (y : ℝ) : sines n (-y) = - sines n y := by
    simp [sines, ← Finset.sum_neg_distrib, neg_div]
  have per : sines n x = sines n (x - round x) := by
    unfold sines
    refine Finset.sum_congr rfl fun k _ => ?_
    have h := Real.sin_sub_int_mul_two_pi (2 * π * (k+1) * x) (((k:ℤ)+1) * round x)
    push_cast at h
    rw [← h]
    ring_nf
  have r := abs_le.mp (abs_sub_round x)
  rw [per]
  rcases le_total 0 (x - round x) with h | h
  · exact small h r.2
  · rw [← abs_neg, ← odd]; exact small (by linarith) (by linarith)

/-- ana.fourier-pointwise.kernel.proof. All four parts: (a) the quotient, the half mass and the
integral formula; (b) oscillation for an integrable function on `(a,b)`; (c) the integrals from
zero; (d) the sine sums. -/
theorem kernel :
    (∀ N : ℕ, (∀ t, (D N t : ℂ) = ∑ n ∈ Finset.Icc (-(N:ℤ)) N, Complex.exp (2 * π * Complex.I * n * t)) ∧
      (∀ t, 0 < t → t ≤ 1/2 → D N t = Real.sin ((2 * N + 1) * π * t) / Real.sin (π * t)) ∧
      (∫ t in (0:ℝ)..(1/2), D N t) = 1/2 ∧
      ∀ f, Per f → ∀ x, S f N x = ∫ t in (0:ℝ)..(1/2), (f (x + t) + f (x - t)) * D N t) ∧
    (∀ a b : ℝ, a < b → ∀ h : ℝ → ℂ, IntegrableOn h (Set.Ioo a b) →
      Tendsto (fun s : ℝ => ∫ t in a..b, h t * Complex.exp (2 * π * Complex.I * s * t))
        (comap (abs : ℝ → ℝ) atTop) (𝓝 0)) ∧
    (∀ N : ℕ, ∀ x : ℝ, 0 ≤ x → x ≤ 1/2 → 0 ≤ (∫ t in (0:ℝ)..x, D N t) ∧
      (∫ t in (0:ℝ)..x, D N t) ≤ (∫ t in (0:ℝ)..(1/(2*N+1)), D N t) ∧
      (∫ t in (0:ℝ)..(1/(2*N+1)), D N t) ≤ 1) ∧
    ∀ n : ℕ, 1 ≤ n → ∀ x : ℝ, |∑ k ∈ Finset.Icc 1 n, Real.sin (2 * π * k * x) / k| ≤ π := by
  refine ⟨fun N => ⟨D_waves N, fun t => D_quot N, D_half N, fun f hf => formula hf N⟩,
    fun a b hab h hh => oscillation hab hh,
    fun N x h0 h1 => ⟨(between N h0 h1).1, (between N h0 h1).2, first_le N⟩, fun n _ x => ?_⟩
  have h := sines_bound n x
  unfold sines at h
  rw [sum_shift]
  exact_mod_cast h

end Arche.Lessons.FourierPointwise.Kernel
