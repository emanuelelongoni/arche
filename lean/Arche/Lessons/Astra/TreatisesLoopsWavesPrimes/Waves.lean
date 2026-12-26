import Arche.Developments.Treatises.Waves2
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
    unfold odd Arche.Developments.Treatises.Waves.ext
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
  simp only [plucked_share h0 h1 (show 1 ≤ n+1 by omega), mul_add, mul_sub, sin_add, sin_sub]
  ring

open Filter Topology _root_.MeasureTheory Arche.Lessons.FourierPointwise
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
    have i (p q : ℝ) : IntervalIntegrable (Shared.D N) volume p q := (Shared.D_cont N).intervalIntegrable p q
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
    (((dif.sub offset_lim).add s).congr (f₂ := fun N => Gibbs.s N (b + offset N))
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
        rw [he t ht, add_mul]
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

/-- For an interior jump J with an absolutely summable continuous remainder,
the first peak scale gives the same excess per unit jump as at an endpoint.
A and B are arbitrary one-sided values at the two ends of the string. -/
theorem inside {a A B J : ℝ} {f r : ℝ → ℝ} (ha : a ∈ Ioo (0:ℝ) 1)
    (hr : ContinuousOn r (Icc 0 1)) (hs : Summable fun n => |share r n|)
    (hl : ∀ x ∈ Ioo 0 a, f x = r x + (A + (B-A-J)*x))
    (hu : ∀ x ∈ Ioo a 1, f x = r x + (A+J + (B-A-J)*x)) :
    Tendsto (fun N => partialSum f N (a+2*offset N)) atTop
      (𝓝 (r a + (A+J + (B-A-J)*a) + J*(Gibbs.G - 1/2))) := by
  have xa : Tendsto (fun N => a+2*offset N) atTop (𝓝 a) := by
    simpa using (offset_lim.const_mul 2).const_add a
  have xu := (uniform hr hs).tendsto_comp (hr a ⟨ha.1.le,ha.2.le⟩)
    (tendsto_nhdsWithin_iff.mpr ⟨xa, xa.eventually (Icc_mem_nhds ha.1 ha.2)⟩)
  have first : Tendsto (fun N => Gibbs.s N (offset N)) atTop (𝓝 Gibbs.G) := by
    have e := Gibbs.J_lim.sub offset_lim
    rw [sub_zero] at e
    exact e.congr fun N => (Gibbs.at_first N).symm
  have left := remote (b := a/2) ⟨by linarith [ha.1], by linarith [ha.2]⟩
  have right := remote (b := (a+1)/2) ⟨by linarith [ha.1], by linarith [ha.2]⟩
  have lim := ((xu.add (left.const_mul (2*A))).sub (right.const_mul (2*B))).add
    ((first.add (remote ha)).const_mul J)
  refine (lim.congr fun N => ?_).trans (le_of_eq ?_)
  · rw [split_sum ha hr hl hu]
    ring_nf
  · congr 1; ring

/-- The right peak at an interior jump, for two smooth pieces. The function can
have any values at the endpoints and at the jump itself. -/
theorem interior_gibbs {a : ℝ} (ha : a ∈ Ioo (0:ℝ) 1) {f v w : ℝ → ℝ}
    (hv : ContDiff ℝ 2 v) (hw : ContDiff ℝ 2 w)
    (hl : ∀ x ∈ Ioo 0 a, f x = v x) (hu : ∀ x ∈ Ioo a 1, f x = w x) :
    Tendsto (fun N : ℕ => partialSum f N (a+2/(2*N+1))) atTop
      (𝓝 (w a + (w a - v a) * ((2/π * (∫ t in (0:ℝ)..π, sin t / t) - 1)/2))) := by
  let A := v 0
  let B := w 1
  let J := w a - v a
  let l := fun x => v x - (A + (B-A-J)*x)
  let u := fun x => w x - (A+J + (B-A-J)*x)
  have cl : ContDiff ℝ 2 l := hv.sub (by fun_prop)
  have cu : ContDiff ℝ 2 u := hw.sub (by fun_prop)
  let r := fun x => if x ≤ a then l x else u x
  have cr : Continuous r := by
    refine Continuous.if_le cl.continuous cu.continuous continuous_id continuous_const ?_
    intro x h
    change x = a at h
    subst x
    unfold l u J
    ring
  let z : ℕ → ℝ → ℝ := fun n => if n = 0 then r else fun x => if x ≤ a then deriv l x else deriv u x
  have chain : Chain a 1 z := by
    constructor
    · intro j hj
      obtain rfl : j = 0 := by omega
      exact cr.continuousOn
    · intro j hj x _ hx
      obtain rfl : j = 0 := by omega
      change HasDerivAt r (if x ≤ a then deriv l x else deriv u x) x
      rcases lt_or_gt_of_ne hx with h|h
      · rw [ite_eq_left h.le]
        refine (cl.differentiable (by norm_num) x).hasDerivAt.congr_of_eventuallyEq ?_
        filter_upwards [gt_mem_nhds h] with y hy using ite_eq_left hy.le
      · rw [ite_eq_right (not_le.mpr h)]
        refine (cu.differentiable (by norm_num) x).hasDerivAt.congr_of_eventuallyEq ?_
        filter_upwards [lt_mem_nhds h] with y hy using ite_eq_right (not_le.mpr hy)
    · exact ⟨deriv l, deriv u, (contDiff_succ_iff_deriv (n := 1) |>.mp cl).2.2,
        (contDiff_succ_iff_deriv (n := 1) |>.mp cu).2.2,
        fun x hx => ite_eq_left hx.2.le, fun x hx => ite_eq_right (not_le.mpr hx.1)⟩
  obtain ⟨C, bound⟩ := quiet ha.1.le ha.2.le chain (by
    intro j hj _
    obtain rfl : j = 0 := by omega
    simp [z, r, ha.1.le, ha.2, l, u, A, B])
  have sr : Summable fun n => |share r n| := by
    refine Summable.of_nonneg_of_le (fun _ => abs_nonneg _) (fun n => ?_)
      ((Real.summable_one_div_nat_pow.mpr one_lt_two).mul_left C)
    rcases n.eq_zero_or_pos with rfl | hn
    · simp [share_zero]
    · rw [← mul_div_assoc, mul_one]
      exact bound n hn
  have h := inside (A := A) (B := B) (J := J) (f := f) ha cr.continuousOn sr
    (fun x hx => by rw [hl x hx]; simp [r, hx.2.le, l])
    (fun x hx => by rw [hu x hx]; simp [r, not_le.mpr hx.1, u])
  refine (h.congr fun N => ?_).trans (le_of_eq ?_)
  · unfold offset; ring_nf
  · congr 1
    simp only [r, le_refl, ite_true, l, J, Gibbs.G]
    ring

end
end Arche.Lessons.Astra.TreatisesLoopsWavesPrimes.Waves
