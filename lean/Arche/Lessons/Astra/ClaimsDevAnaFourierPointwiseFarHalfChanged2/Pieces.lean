import Arche.Lessons.Astra.ClaimsDevAnaFourierSmoothSameWavesMoved2.Alternating
import Arche.Lessons.Astra.ClaimsDevAnaFourierSmoothSameWavesMoved1.Sliding
import Arche.Lessons.FourierPointwise.Dini

open Filter Topology MeasureTheory
open scoped Real
open Arche.Lessons.FourierPointwise Shared
namespace Arche.Lessons.Astra.ClaimsDevAnaFourierPointwiseFarHalfChanged2.Pieces

theorem squares (c d : ℝ) :
    (HasSum (fun n : ℕ => (1:ℝ)/(n+1)^2) (c*π^2) ↔ c = 1/6) ∧
    (HasSum (fun n : ℕ => (-1:ℝ)^n/(n+1)^2) (d*π^2) ↔ d = 1/12) := by
  have a : HasSum (fun n : ℕ => (1:ℝ)/(n+1)^2) (1/6*π^2) := by
    rw [show 1/6*π^2 = π^2/6 by ring]
    simpa using (hasSum_nat_add_iff' 1).mpr hasSum_zeta_two
  have b := Arche.Lessons.Astra.ClaimsDevAnaFourierSmoothSameWavesMoved2.Alternating.alternating_squares.1
  rw [show π^2/12 = 1/12*π^2 by ring] at b
  exact ⟨⟨fun h => mul_right_cancel₀ (by positivity) (h.unique a),fun e => e.symm ▸ a⟩,
    ⟨fun h => mul_right_cancel₀ (by positivity) (h.unique b),fun e => e.symm ▸ b⟩⟩

theorem shift (f : ℝ → ℂ) (hp : Function.Periodic f 1)
    (hl : ∀ x y, ‖f x - f y‖ ≤ 6*|x-y|) :
    ‖coeff f 10‖ ≤ 3/20 ∧ ‖coeff f (-30)‖ ≤ 1/20 := by
  have hc : Continuous f := by
    refine LipschitzWith.continuous (K := 6) (LipschitzWith.of_dist_le_mul fun x y => ?_)
    simpa [dist_eq_norm] using hl x y
  have bound (n : ℤ) (a : ℝ) (h : wave n a = -1) : 2*‖coeff f n‖ ≤ 6*|a| := by
    have e := Arche.Lessons.Astra.ClaimsDevAnaFourierSmoothSameWavesMoved1.Sliding.shift hp a n
    rw [h,neg_one_mul] at e
    have he : 2*coeff f n = ∫ x in (0:ℝ)..1, (f x - f (x+a))*wave (-n) x := by
      simp_rw [sub_mul]
      rw [intervalIntegral.integral_sub (Continuous.intervalIntegrable (by fun_prop) _ _)
        (Continuous.intervalIntegrable (by fun_prop) _ _)]
      change _ = coeff f n - coeff (fun x => f (x+a)) n
      rw [e]; ring
    have hb := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := 1)
      (f := fun x => (f x - f (x+a))*wave (-n) x) (C := 6*|a|) fun x _ => by
        rw [norm_mul,wave_norm,mul_one]
        simpa using hl x (x+a)
    simpa [← he,norm_mul] using hb
  have h (n : ℤ) (a : ℝ) (ha : (n:ℂ)*a = 1/2) : wave n a = -1 := by
    rw [wave,show 2*π*Complex.I*n*a = π*Complex.I by rw [mul_assoc,ha]; ring,
      Complex.exp_pi_mul_I]
  constructor
  · have b := bound 10 (1/20) (h _ _ (by norm_num))
    norm_num at b; linarith
  · have b := bound (-30) (-1/60) (h _ _ (by norm_num))
    norm_num at b; linarith

theorem local_limits (f : ℝ → ℂ) (hc : Continuous f) (hp : Function.Periodic f 1)
    (he : ∀ x : ℝ, 0.4 < x → x < 0.6 → f x = 4*x) :
    Tendsto (fun N => S f N (1/2)) atTop (𝓝 2) ∧
    Tendsto (fun N => S (fun x => f x ^ 2) N (1/2)) atTop (𝓝 4) ∧
    Tendsto (fun N => S f N (5/2)) atTop (𝓝 2) := by
  have p : Per f := ⟨hp,hc.intervalIntegrable _ _⟩
  have p2 : Per (fun x => f x ^ 2) :=
    ⟨fun x => by rw [hp],(hc.pow 2).intervalIntegrable _ _⟩
  have val : f (1/2) = 2 := by rw [he _ (by norm_num) (by norm_num)]; norm_num
  have e (t : ℝ) (ht : |t| ≤ 1/20) : f (1/2+t) = 2+4*t := by
    rw [abs_le] at ht
    rw [he _ (by linarith) (by linarith)]
    push_cast; ring
  have a := (Dini.dini p (1/2)).2.1 4 1 (1/20) one_pos (by norm_num) fun t ht => by
    rw [val,e t ht,add_sub_cancel_left,norm_mul,Real.rpow_one]
    norm_num
  rw [val] at a
  have b := (Dini.dini p2 (1/2)).2.1 20 1 (1/20) one_pos (by norm_num) fun t ht => by
    rw [val,e t ht,Real.rpow_one,show (2+4*(t:ℂ))^2-2^2 = (16+16*t)*t by ring,
      norm_mul,Complex.norm_real,Real.norm_eq_abs]
    apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
    apply le_trans (norm_add_le _ _)
    norm_num [norm_mul]
    linarith
  norm_num [val] at b
  refine ⟨a,b,?_⟩
  apply a.congr
  intro n
  unfold S
  rw [show (5:ℝ)/2 = 1/2+1+1 by norm_num]
  exact Finset.sum_congr rfl fun i _ => by rw [wave_per i _,wave_per i _]
end Arche.Lessons.Astra.ClaimsDevAnaFourierPointwiseFarHalfChanged2.Pieces
