import Arche.Developments.Treatises.Waves
import Arche.Lessons.FourierPointwise.Gibbs

namespace Arche.Lessons.Astra.TreatisesLoopsWavesPrimes.Waves

open Arche.Developments.Treatises.Waves Real Set

/-- Sine reconstruction on the whole line by odd reflection and period two. -/
theorem continued {f : ℝ → ℝ} (hf : ContinuousOn f (Icc 0 1))
    (hs : Summable fun n => |share f n|) (x : ℝ) :
    HasSum (fun n : ℕ => share f (n+1) * sin ((n+1 : ℕ) * π * x)) (odd f x) := by
  let c := fun n : ℕ => share f (n+1)
  have hc : Summable fun n => |c n| := (summable_nat_add_iff 1).mpr hs
  have eq : ∀ y ∈ Icc (0:ℝ) 1, f y = total c y :=
    same hf (total_cont hc).continuousOn fun n => (total_share hc n).symm
  have per (k : ℤ) : total c (x - 2*k) = total c x := by
    refine tsum_congr fun n => ?_
    have e := Real.sin_sub_int_mul_two_pi (((n+1 : ℕ) : ℝ) * π * x) (((n:ℤ)+1)*k)
    push_cast at e ⊢
    rw [← e]
    ring_nf
  have neg (y : ℝ) : total c (-y) = - total c y := by
    simp [total, tsum_neg]
  have te : odd f x = total c x := by
    have h0 := Int.fract_nonneg (x/2)
    have h1 := Int.fract_lt_one (x/2)
    unfold odd ext
    split
    · rename_i h
      rw [eq _ ⟨by linarith, by linarith⟩,
        show 2 * Int.fract (x/2) = x - 2 * (⌊x/2⌋ : ℝ) by unfold Int.fract; ring, per]
    · rename_i h
      rw [eq _ ⟨by linarith, by linarith⟩,
        show 2 - 2 * Int.fract (x/2) = -(x - 2 * ((⌊x/2⌋ + 1 : ℤ) : ℝ)) by
          unfold Int.fract; push_cast; ring, neg, per]
      ring
  rw [te]
  exact (Summable.of_norm_bounded hc fun n => total_bound c n x).hasSum

/-- With the explicit pluck coefficients, the sum of all standing waves at time t
is the mean of two travelling copies of the odd periodic tent. -/
theorem pluck_motion (h : ℝ) {a : ℝ} (h0 : 0 < a) (h1 : a < 1) (x c t : ℝ) :
    HasSum (fun n : ℕ =>
      2*h / (π^2 * a * (1-a)) * (sin ((n+1 : ℕ) * π * a) / (↑(n+1 : ℕ) : ℝ)^2) *
        sin ((n+1 : ℕ) * π * x) * cos ((n+1 : ℕ) * π * c * t))
      ((odd (plucked h a) (x+c*t) + odd (plucked h a) (x-c*t)) / 2) := by
  have H := continued (plucked_cont h0 h1).continuousOn (pluck h h0 h1).2.2.2.1
  have S := ((H (x+c*t)).add (H (x-c*t))).div_const 2
  convert S using 1
  funext n
  simp only [plucked_share h0 h1 (Nat.succ_pos n), mul_add, mul_sub, sin_add, sin_sub]
  ring

open Filter Topology MeasureTheory Arche.Lessons.FourierPointwise
noncomputable section

def offset (N : ℕ) : ℝ := 1 / (2*N+1)

lemma offset_lim : Tendsto offset atTop (𝓝 0) :=
  tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_right _ _
    (tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num)))

/-- Away from its jump, moving by a single half oscillation changes the sawtooth sum
by a quantity tending to zero. -/
lemma remote {b : ℝ} (hb : b ∈ Ioo (0:ℝ) 1) :
    Tendsto (fun N => Gibbs.s N (b + offset N)) atTop (𝓝 (1/2 - b)) := by
  have pos := sin_pos_of_pos_of_lt_pi (mul_pos pi_pos hb.1)
    (show π * b < π by nlinarith [hb.2, pi_pos])
  let m := sin (π*b)/2
  have hm : 0 < m := half_pos pos
  have ev : ∀ᶠ t : ℝ in 𝓝 b, m < sin (π*t) :=
    ((by fun_prop : Continuous fun t : ℝ => sin (π*t)).tendsto b).eventually
      (lt_mem_nhds (half_lt_self pos))
  obtain ⟨ε, he, ball⟩ := Metric.eventually_nhds_iff.mp ev
  have dif : Tendsto (fun N => Kernel.P N (b+offset N) - Kernel.P N b) atTop (𝓝 0) := by
    refine squeeze_zero_norm' (a := fun N => 1/m * |offset N|) ?_
      (by simpa using offset_lim.abs.const_mul (1/m))
    filter_upwards [offset_lim.eventually (gt_mem_nhds he)] with N hN
    have d : 0 < offset N := by unfold offset; positivity
    have i := (Shared.D_cont N).intervalIntegrable
    unfold Kernel.P
    rw [← intervalIntegral.integral_add_adjacent_intervals (i 0 b) (i b (b+offset N)),
      add_sub_cancel_left]
    conv_rhs => rw [← add_sub_cancel_left b (offset N)]
    refine intervalIntegral.norm_integral_le_of_norm_le_const fun t ht => ?_
    rw [uIoc_of_le (by linarith : b ≤ b + offset N)] at ht
    have l := ball (y := t) (by rw [Real.dist_eq]; exact abs_lt.mpr ⟨by linarith [ht.1], by linarith [ht.2]⟩)
    rw [Real.norm_eq_abs, le_div_iff₀ hm]
    calc
      _ ≤ |Shared.D N t| * |sin (π*t)| := by gcongr; exact l.le.trans (le_abs_self _)
      _ ≤ 1 := by rw [← abs_mul, Kernel.D_sin]; exact abs_sin_le_one _
  have s := Gibbs.converge b
  rw [Gibbs.w_in hb.1 hb.2] at s
  simpa only [sub_zero, zero_add] using
    (((dif.sub offset_lim).add s).congr (g := fun N => Gibbs.s N (b + offset N))
      (fun N => by simp only [Gibbs.s_eq]; ring))

lemma saw (N : ℕ) (y : ℝ) :
    Gibbs.s N y = ∑ n ∈ Finset.Icc 1 N, sin (2 * π * n * y) / (π * n) := by
  apply Complex.ofReal_injective
  rw [← Gibbs.partialSum, Gibbs.gibbs.1]

/-- Subtract the endpoint values and the jump by linear interpolation. Values
at the three breakpoints have no effect on any Fourier coefficient. -/
lemma split_sum {a A B J : ℝ} {f r : ℝ → ℝ} (ha : a ∈ Ioo (0:ℝ) 1)
    (hr : ContinuousOn r (Icc 0 1))
    (hl : ∀ x ∈ Ioo 0 a, f x = r x + (A + (B-A-J)*x))
    (hu : ∀ x ∈ Ioo a 1, f x = r x + (A+J + (B-A-J)*x))
    (N : ℕ) (x : ℝ) :
    partialSum f N x = partialSum r N x + 2*A*Gibbs.s N (x/2) -
      2*B*Gibbs.s N ((x+1)/2) + J*(Gibbs.s N ((x-a)/2) + Gibbs.s N ((x+a)/2)) := by
  have coeff (n : ℕ) (hn : n ∈ Finset.Icc 1 N) :
      share f n = share r n + 2*(A - B*cos (n*π) + J*cos (n*π*a))/(n*π) := by
    have kn : (n:ℝ)*π ≠ 0 := mul_ne_zero (by exact_mod_cast (show n ≠ 0 from Nat.ne_of_gt (Finset.mem_Icc.mp hn).1)) pi_ne_zero
    let k := (n:ℝ)*π
    let R := fun t => r t * sin (k*t)
    have seg {b d p : ℝ} (h : b ≤ d) (hb : 0 ≤ b) (hd : d ≤ 1)
        (he : ∀ t ∈ Ioo b d, f t = r t + (p + (B-A-J)*t)) :
        IntervalIntegrable (fun t => f t * sin (k*t)) volume b d ∧
        IntervalIntegrable R volume b d ∧
        (∫ t in b..d, f t * sin (k*t)) =
          (∫ t in b..d, R t) + ∫ t in b..d, (p + (B-A-J)*t) * sin (k*t) := by
      have i : IntervalIntegrable R volume b d := by
        apply ContinuousOn.intervalIntegrable
        rw [uIcc_of_le h]
        exact (hr.mono (Icc_subset_Icc hb hd)).mul (by fun_prop)
      have j : IntervalIntegrable (fun t => (p + (B-A-J)*t)*sin (k*t)) volume b d :=
        Continuous.intervalIntegrable (by fun_prop) _ _
      have e (t : ℝ) (ht : t ∈ Ioo b d) : f t * sin (k*t) = R t + (p + (B-A-J)*t)*sin (k*t) := by
        rw [he t ht, add_mul]; rfl
      refine ⟨?_, i, ?_⟩
      · rw [intervalIntegrable_iff_integrableOn_Ioo_of_le h]
        exact ((intervalIntegrable_iff_integrableOn_Ioo_of_le h).mp (i.add j)).congr_fun
          (fun t ht => (e t ht).symm) measurableSet_Ioo
      · rw [← intervalIntegral.integral_add i j]
        exact intervalIntegral.integral_congr_Ioo_of_le h e
    obtain ⟨i, u, l⟩ := seg ha.1.le le_rfl ha.2.le hl
    obtain ⟨j, v, t⟩ := seg ha.2.le ha.1.le le_rfl hu
    unfold share
    rw [← intervalIntegral.integral_add_adjacent_intervals i j,
      ← intervalIntegral.integral_add_adjacent_intervals u v, l, t,
      line _ _ _ _ _ kn, line _ _ _ _ _ kn]
    simp only [mul_zero, mul_one, sin_zero, cos_zero, sin_nat_mul_pi]
    ring
  simp only [partialSum, saw, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun n hn => ?_
  rw [coeff n hn]
  have e (z : ℝ) : 2*π*n*(z/2) = n*π*z := by ring
  simp only [e, mul_add, mul_sub, mul_one, sin_add, sin_sub, sin_nat_mul_pi]
  rw [mul_comm π (n:ℝ)]
  ring

