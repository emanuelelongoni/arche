import Arche.Developments.Treatises.Waves

/-!
Certificates for the treatise "Waves", second part: {gibbs}, and how fast the shares fall.
-/

open MeasureTheory Filter Topology Set
open scoped Real
noncomputable section
namespace Arche.Developments.Treatises.Waves

/-! ### The height beside a jump -/

/-- `∫₀ᵘ (sin t)/t dt`, written with Mathlib's continuous function `sinc`. -/
def Phi (u : ℝ) : ℝ := ∫ t in (0:ℝ)..u, Real.sinc t

lemma Phi_eq (u : ℝ) : Phi u = ∫ t in (0:ℝ)..u, Real.sin t / t := by
  unfold Phi
  refine intervalIntegral.integral_congr_ae ?_
  have : ∀ᵐ t : ℝ, t ≠ 0 := by simp [ae_iff]
  filter_upwards [this] with t ht _
  exact Real.sinc_of_ne_zero ht

lemma Phi_deriv (u : ℝ) : HasDerivAt Phi (Real.sinc u) u :=
  intervalIntegral.integral_hasDerivAt_right (Real.continuous_sinc.intervalIntegrable _ _)
    (Real.continuous_sinc.stronglyMeasurableAtFilter _ _) Real.continuous_sinc.continuousAt

lemma Phi_cont : Continuous Phi := continuous_iff_continuousAt.mpr fun u => (Phi_deriv u).continuousAt

lemma Phi_zero : Phi 0 = 0 := by simp [Phi]

/-- The Taylor sums of the sine and the cosine. -/
def sT (n : ℕ) (x : ℝ) : ℝ := ∑ k ∈ Finset.range n, (-1)^k * x^(2*k+1) / (2*k+1).factorial
def cT (n : ℕ) (x : ℝ) : ℝ := ∑ k ∈ Finset.range n, (-1)^k * x^(2*k) / (2*k).factorial

lemma sT_deriv (n : ℕ) (x : ℝ) : HasDerivAt (sT n) (cT n x) x := by
  unfold sT cT
  refine HasDerivAt.fun_sum fun k _ => ?_
  refine (((hasDerivAt_pow (2*k+1) x).const_mul ((-1)^k)).div_const _).congr_deriv ?_
  have : ((2*k).factorial : ℝ) ≠ 0 := by positivity
  rw [Nat.factorial_succ]; push_cast; field_simp

lemma cT_deriv (n : ℕ) (x : ℝ) : HasDerivAt (cT (n+1)) (-sT n x) x := by
  have e : cT (n+1) = fun x => (∑ k ∈ Finset.range n, (-1:ℝ)^(k+1) * x^(2*(k+1)) / (2*(k+1)).factorial) + 1 := by
    funext x; rw [cT, Finset.sum_range_succ']; simp
  rw [e, sT, ← Finset.sum_neg_distrib]
  refine HasDerivAt.add_const _ (HasDerivAt.fun_sum fun k _ => ?_)
  refine (((hasDerivAt_pow (2*(k+1)) x).const_mul ((-1)^(k+1))).div_const _).congr_deriv ?_
  have : ((2*k+1).factorial : ℝ) ≠ 0 := by positivity
  rw [show 2*(k+1) = (2*k+1)+1 by ring, Nat.factorial_succ, Nat.add_sub_cancel]
  push_cast; field_simp; ring

lemma climb {f f' : ℝ → ℝ} (d : ∀ x, HasDerivAt f (f' x) x) (h0 : f 0 = 0)
    (h : ∀ x, 0 ≤ x → 0 ≤ f' x) : ∀ x, 0 ≤ x → 0 ≤ f x := by
  intro x hx
  have m : MonotoneOn f (Ici 0) := monotoneOn_of_deriv_nonneg (convex_Ici 0)
    (fun y _ => (d y).continuousAt.continuousWithinAt)
    (fun y _ => (d y).differentiableAt.differentiableWithinAt)
    (fun y hy => by rw [(d y).deriv]; exact h y (by simpa using (interior_subset hy)))
  simpa [h0] using m self_mem_Ici hx hx

lemma taylor (n : ℕ) : ∀ x, 0 ≤ x → 0 ≤ (-1)^(n+1) * (Real.sin x - sT (n+1) x) := by
  have sine (n : ℕ) (h : ∀ x, 0 ≤ x → 0 ≤ (-1)^n * (Real.cos x - cT n x)) :
      ∀ x, 0 ≤ x → 0 ≤ (-1)^n * (Real.sin x - sT n x) :=
    climb (fun x => ((Real.hasDerivAt_sin x).sub (sT_deriv n x)).const_mul _) (by simp [sT]) h
  refine sine _ ?_
  induction n with
  | zero => intro x _; simp [cT, Real.cos_le_one x]
  | succ n ih =>
    refine climb (f' := fun x => (-1)^(n+1+1) * (-Real.sin x - -sT (n+1) x))
      (fun x => ((Real.hasDerivAt_cos x).sub (cT_deriv (n+1) x)).const_mul _) ?_ fun x hx => ?_
    · rw [cT, Finset.sum_range_succ']; simp
    · have := sine _ ih x hx
      rw [pow_succ]; linarith

/-- The Taylor sum of the integral. -/
def iT (n : ℕ) (x : ℝ) : ℝ := ∑ k ∈ Finset.range n, (-1)^k * x^(2*k+1) / ((2*k+1) * (2*k+1).factorial)

lemma iT_bound (n : ℕ) {x : ℝ} (hx : 0 ≤ x) : 0 ≤ (-1)^(n+1) * (Phi x - iT (n+1) x) := by
  let g (t : ℝ) : ℝ := ∑ k ∈ Finset.range (n+1), (-1)^k * t^(2*k) / (2*k+1).factorial
  have dg (t : ℝ) : HasDerivAt (iT (n+1)) (g t) t := by
    unfold iT g
    refine HasDerivAt.fun_sum fun k _ => ?_
    refine (((hasDerivAt_pow (2*k+1) t).const_mul ((-1)^k)).div_const _).congr_deriv ?_
    have : (2*(k:ℝ)+1) ≠ 0 := by positivity
    push_cast; field_simp
  refine climb (f := fun x => (-1)^(n+1) * (Phi x - iT (n+1) x))
    (fun x => ((Phi_deriv x).sub (dg x)).const_mul _) (by simp [Phi_zero, iT]) (fun t ht => ?_) x hx
  rcases ht.eq_or_lt with rfl | h
  · have : g 0 = 1 := by simp only [g]; rw [Finset.sum_range_succ']; simp
    simp [this]
  · have e : sT (n+1) t = t * g t := by
      simp only [sT, g, Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ => by ring
    have := taylor n t ht
    rw [e] at this
    rw [Real.sinc_of_ne_zero h.ne', show (-1)^(n+1) * (Real.sin t / t - g t) =
      ((-1)^(n+1) * (Real.sin t - t * g t)) / t by field_simp]
    positivity

lemma value : 1.1789 < 2/π * Phi π ∧ 2/π * Phi π < 1.1790 := by
  have l := iT_bound 5 Real.pi_pos.le
  have u := iT_bound 6 Real.pi_pos.le
  have a := Real.pi_gt_d6
  have b := Real.pi_lt_d6
  have p0 := Real.pi_pos
  have lo : (9.86960:ℝ) ≤ π^2 := by nlinarith
  have hi : π^2 ≤ (9.86961:ℝ) := by nlinarith
  have L (k : ℕ) : (9.86960:ℝ)^k ≤ (π^2)^k := pow_le_pow_left₀ (by norm_num) lo k
  have H (k : ℕ) : (π^2)^k ≤ (9.86961:ℝ)^k := pow_le_pow_left₀ (by positivity) hi k
  have e (n : ℕ) : 2/π * iT n π = 2 * ∑ k ∈ Finset.range n, (-1)^k * (π^2)^k / ((2*k+1) * (2*k+1).factorial) := by
    rw [iT, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← pow_mul, pow_succ]; field_simp
  have c : 0 < 2/π := by positivity
  constructor
  · have : 2/π * iT 6 π ≤ 2/π * Phi π := by
      refine mul_le_mul_of_nonneg_left ?_ c.le
      norm_num at l; linarith
    refine lt_of_lt_of_le ?_ this
    rw [e]
    have := H 1; have := L 2; have := H 3; have := L 4; have := H 5
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial]
    norm_num at *
    linarith
  · have : 2/π * Phi π ≤ 2/π * iT 7 π := by
      refine mul_le_mul_of_nonneg_left ?_ c.le
      norm_num at u; linarith
    refine lt_of_le_of_lt this ?_
    rw [e]
    have := L 1; have := H 2; have := L 3; have := H 4; have := L 5; have := H 6
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial]
    norm_num at *
    linarith

lemma sinc_pos {t : ℝ} (h0 : 0 < t) (h1 : t < π) : 0 < Real.sinc t := by
  rw [Real.sinc_of_ne_zero h0.ne']; exact div_pos (Real.sin_pos_of_pos_of_lt_pi h0 h1) h0

lemma Phi_strict : StrictMonoOn Phi (Icc 0 π) :=
  strictMonoOn_of_deriv_pos (convex_Icc _ _) Phi_cont.continuousOn fun x hx => by
    rw [interior_Icc] at hx
    rw [(Phi_deriv x).deriv]; exact sinc_pos hx.1 hx.2

lemma tail_deriv (s : ℝ) {u : ℝ} (hu : u ≠ 0) :
    HasDerivAt (fun u => Phi u + (s + Real.cos u) / u) (-(s + Real.cos u) / u^2) u := by
  refine ((Phi_deriv u).add (((Real.hasDerivAt_cos u).const_add s).div (hasDerivAt_id u) hu)).congr_deriv ?_
  rw [Real.sinc_of_ne_zero hu]
  simp only [id]
  field_simp
  ring

lemma tail_anti : AntitoneOn (fun u => Phi u + (1 + Real.cos u) / u) (Ici π) := by
  have ne {u : ℝ} (hu : u ∈ Ici π) : u ≠ 0 := (Real.pi_pos.trans_le hu).ne'
  refine antitoneOn_of_deriv_nonpos (convex_Ici π) (fun u hu => (tail_deriv 1 (ne hu)).continuousAt.continuousWithinAt)
    (fun u hu => (tail_deriv 1 (ne (interior_subset hu))).differentiableAt.differentiableWithinAt) fun u hu => ?_
  rw [(tail_deriv 1 (ne (interior_subset hu))).deriv]
  exact div_nonpos_of_nonpos_of_nonneg (by linarith [Real.neg_one_le_cos u]) (sq_nonneg _)

lemma tail_strict : StrictAntiOn (fun u => Phi u + (1 + Real.cos u) / u) (Icc π (2*π)) := by
  have ne {u : ℝ} (hu : u ∈ Icc π (2*π)) : u ≠ 0 := (Real.pi_pos.trans_le hu.1).ne'
  refine strictAntiOn_of_deriv_neg (convex_Icc _ _) (fun u hu => (tail_deriv 1 (ne hu)).continuousAt.continuousWithinAt)
    fun u hu => ?_
  rw [(tail_deriv 1 (ne (interior_subset hu))).deriv]
  rw [interior_Icc] at hu
  have : 0 < 1 + Real.cos u := by
    rcases (Real.neg_one_le_cos u).lt_or_eq with h | h
    · linarith
    · exfalso
      obtain ⟨k, hk⟩ := Real.cos_eq_neg_one_iff.mp h.symm
      have p := Real.pi_pos
      have a : (0:ℝ) < k := by
        by_contra hh; push Not at hh; nlinarith [hu.1]
      have b : (k:ℝ) < 1 := by
        by_contra hh; push Not at hh; nlinarith [hu.2]
      have a' : 0 < k := by exact_mod_cast a
      have b' : k < 1 := by exact_mod_cast b
      omega
  have u0 : 0 < u := Real.pi_pos.trans hu.1
  exact div_neg_of_neg_of_pos (by linarith) (by positivity)

lemma Phi_odd (u : ℝ) : Phi (-u) = -Phi u := by
  have := intervalIntegral.integral_comp_neg (a := 0) (b := u) Real.sinc
  simp only [Real.sinc_neg, neg_zero] at this
  rw [Phi, Phi, this, ← intervalIntegral.integral_symm]

lemma highest {u : ℝ} (hu : u ≠ π) : Phi u < Phi π := by
  have p := Real.pi_pos
  have top : Phi π + (1 + Real.cos π) / π = Phi π := by simp
  have big : 1.8 < Phi π := by
    have v := value.1
    have a := Real.pi_gt_d2
    rw [div_mul_eq_mul_div, lt_div_iff₀ p] at v
    norm_num at *; nlinarith
  have low {v : ℝ} (hv : 0 ≤ v) : -Phi π < Phi v := by
    rcases le_total v π with h | h
    · have := Phi_strict.monotoneOn ⟨le_rfl, p.le⟩ ⟨hv, h⟩ hv
      rw [Phi_zero] at this; linarith
    · have m : MonotoneOn (fun u => Phi u + (-1 + Real.cos u) / u) (Ici π) := by
        have ne {u : ℝ} (hu : u ∈ Ici π) : u ≠ 0 := (p.trans_le hu).ne'
        refine monotoneOn_of_deriv_nonneg (convex_Ici π)
          (fun u hu => (tail_deriv (-1) (ne hu)).continuousAt.continuousWithinAt)
          (fun u hu => (tail_deriv (-1) (ne (interior_subset hu))).differentiableAt.differentiableWithinAt) fun u hu => ?_
        rw [(tail_deriv (-1) (ne (interior_subset hu))).deriv]
        exact div_nonneg (by linarith [Real.cos_le_one u]) (sq_nonneg _)
      have := m self_mem_Ici h h
      simp only [Real.cos_pi] at this
      have v0 : 0 < v := p.trans_le h
      have a : (-1 + Real.cos v) / v ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith [Real.cos_le_one v]) v0.le
      have b : -1 ≤ (-1 + -1) / π := by
        rw [le_div_iff₀ p]; linarith [Real.pi_gt_three]
      linarith
  rcases lt_or_gt_of_ne hu with h | h
  · rcases le_total 0 u with h0 | h0
    · exact Phi_strict ⟨h0, h.le⟩ ⟨p.le, le_rfl⟩ h
    · have := low (v := -u) (by linarith)
      rw [Phi_odd] at this; linarith
  · have h2 : min u (2*π) ∈ Icc π (2*π) := ⟨le_min h.le (by linarith), min_le_right _ _⟩
    have a := tail_strict ⟨le_rfl, by linarith⟩ h2 (lt_min h (by linarith))
    have b := tail_anti h2.1 h.le (min_le_left _ _)
    simp only [top] at a
    have u0 : 0 < u := p.trans h
    have : 0 ≤ (1 + Real.cos u) / u := div_nonneg (by linarith [Real.neg_one_le_cos u]) u0.le
    simp only at b
    linarith


/-! ### The sums of the shape that jumps from `-1` to `1` -/

/-- The sum of the first `M` odd waves of the shape 1. -/
def q (M : ℕ) (x : ℝ) : ℝ := ∑ k ∈ Finset.range M, 4 / ((2*k+1)*π) * Real.sin ((2*k+1) * π * x)

lemma cos_sum (M : ℕ) (θ : ℝ) :
    (∑ k ∈ Finset.range M, Real.cos ((2*k+1) * θ)) * (2 * Real.sin θ) = Real.sin (2*M*θ) := by
  induction M with
  | zero => simp
  | succ M ih =>
    rw [Finset.sum_range_succ, add_mul, ih]
    push_cast
    rw [show 2 * ((M:ℝ)+1) * θ = 2*M*θ + 2*θ by ring, show (2*(M:ℝ)+1)*θ = 2*M*θ + θ by ring,
      Real.sin_add, Real.cos_add, Real.sin_two_mul, Real.cos_two_mul]
    linear_combination (-2 * Real.sin (2*M*θ)) * Real.sin_sq_add_cos_sq θ

lemma q_deriv (M : ℕ) (x : ℝ) :
    HasDerivAt (q M) (4 * ∑ k ∈ Finset.range M, Real.cos ((2*k+1) * (π * x))) x := by
  unfold q
  rw [Finset.mul_sum]
  refine HasDerivAt.fun_sum fun k _ => ?_
  have l : HasDerivAt (fun x => (2*(k:ℝ)+1) * π * x) ((2*k+1)*π) x := by
    simpa using (hasDerivAt_id x).const_mul ((2*(k:ℝ)+1) * π)
  refine (l.sin.const_mul _).congr_deriv ?_
  have : (2*(k:ℝ)+1) ≠ 0 := by positivity
  have := Real.pi_ne_zero
  rw [mul_assoc _ π x]; field_simp

lemma q_cont (M : ℕ) : Continuous (q M) := by unfold q; fun_prop
lemma q_zero (M : ℕ) : q M 0 = 0 := by simp [q]

lemma q_deriv' (M : ℕ) {x : ℝ} (h0 : 0 < x) (h1 : x < 1) :
    HasDerivAt (q M) (2 * Real.sin (2*M*π*x) / Real.sin (π*x)) x := by
  have s : 0 < Real.sin (π*x) := Real.sin_pos_of_pos_of_lt_pi (by have := Real.pi_pos; positivity) (by nlinarith [Real.pi_pos])
  refine (q_deriv M x).congr_deriv ?_
  rw [eq_div_iff s.ne', show 2*M*π*x = 2*M*(π*x) by ring, ← cos_sum]; ring

/-- Near the jump, with the picture stretched in proportion to the number of waves. -/
lemma scaled {m : ℕ → ℕ} (hm : ∀ N, (m N : ℝ) ≤ N) (hm' : ∀ N, |2 * (m N : ℝ) - N| ≤ 1) (u : ℝ) :
    Tendsto (fun N : ℕ => q (m N) (u / (N*π))) atTop (𝓝 (2/π * Phi u)) := by
  let g (N : ℕ) (t : ℝ) : ℝ := 4/π * ((∑ k ∈ Finset.range (m N), Real.cos ((2*k+1) * (t/N))) / N)
  have form (N : ℕ) (hN : 0 < N) : q (m N) (u / (N*π)) = ∫ t in (0:ℝ)..u, g N t := by
    have n0 : (N:ℝ) ≠ 0 := by exact_mod_cast hN.ne'
    have p0 := Real.pi_ne_zero
    have d (t : ℝ) : HasDerivAt (fun t => q (m N) (t / (N*π))) (g N t) t := by
      have := (q_deriv (m N) (t/(N*π))).comp t ((hasDerivAt_id t).div_const (N*π))
      refine this.congr_deriv ?_
      simp only [g]
      rw [show π * (t/(N*π)) = t/N by field_simp]; ring
    have := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := u) (fun t _ => d t)
      (Continuous.intervalIntegrable (by fun_prop) _ _)
    rw [this, zero_div, q_zero, sub_zero]
  have lim : Tendsto (fun N => ∫ t in (0:ℝ)..u, g N t) atTop (𝓝 (∫ t in (0:ℝ)..u, 4/π * (Real.sinc t / 2))) := by
    refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun _ => 4/π)
      (Eventually.of_forall fun N => (by fun_prop : Continuous (g N)).aestronglyMeasurable)
      (Eventually.of_forall fun N => Eventually.of_forall fun t _ => ?_) intervalIntegrable_const ?_
    · have p : (0:ℝ) < 4/π := by have := Real.pi_pos; positivity
      simp only [g]
      rw [norm_mul, Real.norm_eq_abs, abs_of_pos p]
      refine mul_le_of_le_one_right p.le ?_
      rw [norm_div, Real.norm_natCast]
      refine div_le_one_of_le₀ ((norm_sum_le _ _).trans ?_) (by positivity)
      refine (Finset.sum_le_sum fun k _ => (Real.norm_eq_abs _).trans_le (Real.abs_cos_le_one _)).trans ?_
      simpa using hm N
    · have : ∀ᵐ t : ℝ, t ≠ 0 := by simp [ae_iff]
      filter_upwards [this] with t ht _
      have tn : Tendsto (fun N : ℕ => t / (N:ℝ)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
      have s1 : Tendsto (fun N : ℕ => Real.sinc (t / N)) atTop (𝓝 1) := by
        have := (Real.continuous_sinc.tendsto 0).comp tn
        rwa [Real.sinc_zero] at this
      have r1 : Tendsto (fun N : ℕ => 2 * (m N : ℝ) * (t/N)) atTop (𝓝 t) := by
        have b : Tendsto (fun N : ℕ => (2 * (m N : ℝ) - N) * (t/N)) atTop (𝓝 0) := by
          refine squeeze_zero_norm (a := fun N : ℕ => ‖t / (N:ℝ)‖) (fun N => ?_) (by simpa only [norm_zero] using tn.norm)
          rw [norm_mul]
          exact mul_le_of_le_one_left (norm_nonneg _) (hm' N)
        have := b.add_const t
        rw [zero_add] at this
        refine this.congr' ?_
        filter_upwards [eventually_gt_atTop 0] with N hN
        have n0 : (N:ℝ) ≠ 0 := by exact_mod_cast hN.ne'
        field_simp; ring
      have top := (Real.continuous_sin.tendsto t).comp r1
      have all := (top.div (s1.const_mul (2*t)) (by simpa using ht)).const_mul (4/π)
      rw [Real.sinc_of_ne_zero ht, show Real.sin t / t / 2 = Real.sin t / (2*t*1) by field_simp]
      refine all.congr' ?_
      filter_upwards [eventually_gt_atTop 0, s1.eventually (lt_mem_nhds one_pos)] with N hN hs
      have n0 : (N:ℝ) ≠ 0 := by exact_mod_cast hN.ne'
      have tn0 : t/N ≠ 0 := div_ne_zero ht n0
      change 4/π * (Real.sin (2 * (m N : ℝ) * (t/N)) / (2 * t * Real.sinc (t/N))) = g N t
      simp only [g]
      congr 1
      have c := cos_sum (m N) (t/N)
      rw [← c]
      rw [Real.sinc_of_ne_zero tn0] at hs ⊢
      have : Real.sin (t/N) ≠ 0 := by
        intro h; rw [h, zero_div] at hs; exact lt_irrefl _ hs
      generalize (∑ k ∈ Finset.range (m N), Real.cos ((2*(k:ℝ)+1) * (t/N))) = A
      field_simp
  have v : (∫ t in (0:ℝ)..u, 4/π * (Real.sinc t / 2)) = 2/π * Phi u := by
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_div, Phi]; ring
  rw [v] at lim
  refine lim.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with N hN using (form N hN).symm

lemma odd_mirror (k : ℕ) (x : ℝ) : Real.sin ((2*k+1) * π * (1 - x)) = Real.sin ((2*k+1) * π * x) := by
  have e : (2*(k:ℝ)+1) * π * (1-x) = (π - (2*k+1) * π * x) + k * (2*π) := by ring
  rw [e, Real.sin_add_nat_mul_two_pi, Real.sin_pi_sub]

lemma q_mirror (M : ℕ) (x : ℝ) : q M (1 - x) = q M x := by
  simp only [q, odd_mirror]

lemma R_deriv (s : ℝ) {M : ℕ} (hM : 1 ≤ M) {x : ℝ} (h0 : 0 < x) (h1 : x < 1) :
    HasDerivAt (fun x => q M x + 1/(M*π) * ((s + Real.cos (2*M*π*x)) / Real.sin (π*x)))
      (-(1/M) * ((s + Real.cos (2*M*π*x)) * Real.cos (π*x) / Real.sin (π*x)^2)) x := by
  have p := Real.pi_pos
  have m0 : (M:ℝ) ≠ 0 := by exact_mod_cast (by omega : M ≠ 0)
  have s0 : Real.sin (π*x) ≠ 0 := (Real.sin_pos_of_pos_of_lt_pi (by positivity) (by nlinarith)).ne'
  have l (k : ℝ) : HasDerivAt (fun x => k * x) k x := by simpa using (hasDerivAt_id x).const_mul k
  refine ((q_deriv' M h0 h1).add ((((l (2*M*π)).cos.const_add s).div (l π).sin s0).const_mul (1/(M*π)))).congr_deriv ?_
  field_simp
  ring

lemma sin_at {x : ℝ} (h0 : 0 < x) (h1 : x < 1) : 0 < Real.sin (π*x) :=
  Real.sin_pos_of_pos_of_lt_pi (by have := Real.pi_pos; positivity) (by nlinarith [Real.pi_pos])

lemma cos_at {x : ℝ} (h0 : 0 < x) (h1 : x ≤ 1/2) : 0 ≤ Real.cos (π*x) :=
  Real.cos_nonneg_of_neg_pi_div_two_le_of_le (by nlinarith [Real.pi_pos]) (by nlinarith [Real.pi_pos])

section
variable {M : ℕ} (hM : 1 ≤ M)
include hM

lemma first_place : 0 < 1/(2*(M:ℝ)) ∧ 1/(2*(M:ℝ)) ≤ 1/2 := by
  have : (1:ℝ) ≤ M := by exact_mod_cast hM
  exact ⟨by positivity, by rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith⟩

/-- The highest point of the sum lies at the first possible place. -/
lemma summit {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) : q M x ≤ q M (1/(2*M)) := by
  obtain ⟨a0, a1⟩ := first_place hM
  have p := Real.pi_pos
  have m0 : (0:ℝ) < M := by exact_mod_cast hM
  have half {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1/2) : q M x ≤ q M (1/(2*M)) := by
    rcases le_total x (1/(2*M)) with h | h
    · refine (monotoneOn_of_deriv_nonneg (convex_Icc 0 (1/(2*(M:ℝ)))) (q_cont M).continuousOn
        (fun y _ => (q_deriv M y).differentiableAt.differentiableWithinAt) fun y hy => ?_)
        ⟨h0, h⟩ ⟨a0.le, le_rfl⟩ h
      rw [interior_Icc] at hy
      have y1 : y < 1 := by linarith [hy.2]
      rw [(q_deriv' M hy.1 y1).deriv]
      refine div_nonneg (mul_nonneg zero_le_two (Real.sin_nonneg_of_nonneg_of_le_pi ?_ ?_)) (sin_at hy.1 y1).le
      · have := hy.1; positivity
      · have := hy.2.le
        rw [le_div_iff₀ (by positivity)] at this
        nlinarith
    · have m := antitoneOn_of_deriv_nonpos (convex_Icc (1/(2*(M:ℝ))) (1/2))
        (f := fun x => q M x + 1/(M*π) * ((1 + Real.cos (2*M*π*x)) / Real.sin (π*x)))
        (fun y hy => (R_deriv 1 hM (a0.trans_le hy.1) (by linarith [hy.2])).continuousAt.continuousWithinAt)
        (fun y hy => by
          rw [interior_Icc] at hy
          exact (R_deriv 1 hM (a0.trans hy.1) (by linarith [hy.2])).differentiableAt.differentiableWithinAt)
        (fun y hy => by
          rw [interior_Icc] at hy
          rw [(R_deriv 1 hM (a0.trans hy.1) (by linarith [hy.2])).deriv, neg_mul]
          refine neg_nonpos.mpr (mul_nonneg (by positivity) (div_nonneg (mul_nonneg ?_ (cos_at (a0.trans hy.1) hy.2.le)) (sq_nonneg _)))
          linarith [Real.neg_one_le_cos (2*M*π*y)])
        ⟨le_rfl, a1⟩ ⟨h, h1⟩ h
      have e : 2*(M:ℝ)*π*(1/(2*M)) = π := by field_simp
      simp only [e, Real.cos_pi, add_neg_cancel, zero_div, mul_zero, add_zero] at m
      have : 0 ≤ 1/(M*π) * ((1 + Real.cos (2*M*π*x)) / Real.sin (π*x)) :=
        mul_nonneg (by positivity) (div_nonneg (by linarith [Real.neg_one_le_cos (2*M*π*x)])
          (sin_at (a0.trans_le h) (by linarith)).le)
      linarith
  rcases le_total x (1/2) with h | h
  · exact half hx.1 h
  · rw [← q_mirror]; exact half (by linarith [hx.2]) (by linarith)

/-- Away from the ends the sums stay close to their value in the middle. -/
lemma flat {d x : ℝ} (hd : 0 < d) (h0 : d ≤ x) (h1 : x ≤ 1 - d) :
    |q M x - q M (1/2)| ≤ 2 / (M * π * Real.sin (π*d)) := by
  have p := Real.pi_pos
  have m0 : (0:ℝ) < M := by exact_mod_cast hM
  have half {x : ℝ} (h0 : d ≤ x) (h1 : x ≤ 1/2) : |q M x - q M (1/2)| ≤ 2 / (M * π * Real.sin (π*d)) := by
    have x0 := hd.trans_le h0
    have der (s : ℝ) (y : ℝ) (hy : y ∈ Icc x (1/2)) := R_deriv s hM (x0.trans_le hy.1) (by linarith [hy.2] : y < 1)
    have sx := sin_at x0 (by linarith)
    have sd := sin_at hd (by linarith)
    have sm : Real.sin (π*d) ≤ Real.sin (π*x) :=
      Real.sin_le_sin_of_le_of_le_pi_div_two (by nlinarith) (by nlinarith) (by nlinarith)
    have hi := Real.cos_le_one (2*M*π*x)
    have lo := Real.neg_one_le_cos (2*M*π*x)
    have hi' := Real.cos_le_one (2*M*π*(1/2))
    have lo' := Real.neg_one_le_cos (2*M*π*(1/2))
    have small (c : ℝ) (hc : c ≤ 2) (hc0 : 0 ≤ c) : 1/(M*π) * (c / Real.sin (π*x)) ≤ 2 / (M * π * Real.sin (π*d)) := by
      rw [div_mul_div_comm, one_mul]
      gcongr
    have s1 : Real.sin (π*(1/2)) = 1 := by rw [show π*(1/2) = π/2 by ring, Real.sin_pi_div_two]
    have A := antitoneOn_of_deriv_nonpos (convex_Icc x (1/2))
      (f := fun x => q M x + 1/(M*π) * ((1 + Real.cos (2*M*π*x)) / Real.sin (π*x)))
      (fun y hy => (der 1 y hy).continuousAt.continuousWithinAt)
      (fun y hy => (der 1 y (interior_subset hy)).differentiableAt.differentiableWithinAt)
      (fun y hy => by
        have hy := interior_subset hy
        rw [(der 1 y hy).deriv, neg_mul]
        refine neg_nonpos.mpr (mul_nonneg (by positivity) (div_nonneg (mul_nonneg ?_ (cos_at (x0.trans_le hy.1) hy.2)) (sq_nonneg _)))
        linarith [Real.neg_one_le_cos (2*M*π*y)]) ⟨le_rfl, h1⟩ ⟨h1, le_rfl⟩ h1
    have B := monotoneOn_of_deriv_nonneg (convex_Icc x (1/2))
      (f := fun x => q M x + 1/(M*π) * ((-1 + Real.cos (2*M*π*x)) / Real.sin (π*x)))
      (fun y hy => (der (-1) y hy).continuousAt.continuousWithinAt)
      (fun y hy => (der (-1) y (interior_subset hy)).differentiableAt.differentiableWithinAt)
      (fun y hy => by
        have hy := interior_subset hy
        rw [(der (-1) y hy).deriv]
        refine mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.mpr (by positivity)) (div_nonpos_of_nonpos_of_nonneg
          (mul_nonpos_of_nonpos_of_nonneg ?_ (cos_at (x0.trans_le hy.1) hy.2)) (sq_nonneg _))
        linarith [Real.cos_le_one (2*M*π*y)]) ⟨le_rfl, h1⟩ ⟨h1, le_rfl⟩ h1
    simp only [s1, div_one] at A B
    have a := small (1 + Real.cos (2*M*π*x)) (by linarith) (by linarith)
    have b := small (1 - Real.cos (2*M*π*x)) (by linarith) (by linarith)
    have c : 0 ≤ 1/(M*π) * (1 + Real.cos (2*M*π*(1/2))) := mul_nonneg (by positivity) (by linarith)
    have c' : 1/(M*π) * (-1 + Real.cos (2*M*π*(1/2))) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith)
    have e : 1/(M*π) * ((-1 + Real.cos (2*M*π*x)) / Real.sin (π*x)) =
      -(1/(M*π) * ((1 - Real.cos (2*M*π*x)) / Real.sin (π*x))) := by ring
    rw [e] at B
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  rcases le_total x (1/2) with h | h
  · exact half h0 h
  · rw [← q_mirror]; exact half (by linarith) (by linarith)
end

lemma middle : Tendsto (fun M => q M (1/2)) atTop (𝓝 1) := by
  have h := Real.tendsto_sum_pi_div_four.const_mul (4/π)
  rw [show 4/π * (π/4) = 1 by have := Real.pi_ne_zero; field_simp] at h
  refine h.congr fun M => ?_
  rw [q, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  have : Real.sin ((2*k+1)*π*(1/2)) = (-1)^k := by
    rw [show (2*(k:ℝ)+1)*π*(1/2) = π/2 + k*π by ring, Real.sin_add_nat_mul_pi, Real.sin_pi_div_two, mul_one]
  rw [this]
  field_simp

/-! ### Gibbs -/

/-- The sums of the shape 1 are the sums of its odd waves. -/
lemma ones (N : ℕ) (x : ℝ) : partialSum (fun _ => 1) N x = q ((N+1)/2) x := by
  have sh (n : ℕ) : share (fun _ => 1) (n+1) = 2 * (1 - (-1)^(n+1)) / ((n+1)*π) := by
    have k0 : ((n:ℝ)+1)*π ≠ 0 := by have := Real.pi_pos; positivity
    have := line 1 0 (((n:ℝ)+1)*π) 0 1 k0
    have c := Real.cos_nat_mul_pi (n+1)
    push_cast at c
    simp only [zero_mul, add_zero, mul_one, mul_zero, Real.cos_zero, zero_div, one_mul, c] at this
    simp only [share, one_mul]; push_cast
    rw [this]; ring
  induction N with
  | zero => simp [partialSum, q]
  | succ N ih =>
    rw [partialSum, Finset.sum_Icc_succ_top (by omega)]
    change partialSum (fun _ => 1) N x + _ = _
    rw [ih, sh]
    rcases Nat.even_or_odd' N with ⟨j, rfl | rfl⟩
    · rw [show (2*j+1)/2 = j by omega, show (2*j+1+1)/2 = j+1 by omega, q, q, Finset.sum_range_succ,
        Odd.neg_one_pow ⟨j, rfl⟩]
      push_cast; ring
    · rw [show (2*j+1+1)/2 = j+1 by omega, show (2*j+1+1+1)/2 = j+1 by omega,
        Even.neg_one_pow ⟨j+1, by ring⟩]
      simp

lemma half_le (N : ℕ) : (((N+1)/2 : ℕ) : ℝ) ≤ N := by
  rcases N.eq_zero_or_pos with rfl | h
  · simp
  · exact_mod_cast (by omega : (N+1)/2 ≤ N)

lemma half_near (N : ℕ) : |2 * (((N+1)/2 : ℕ) : ℝ) - N| ≤ 1 := by
  have a : ((2 * ((N+1)/2) : ℕ) : ℝ) ≤ (N+1 : ℕ) := by exact_mod_cast (by omega)
  have b : ((N : ℕ) : ℝ) ≤ (2 * ((N+1)/2) : ℕ) := by exact_mod_cast (by omega)
  push_cast at a b
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- {gibbs} "Take a jump from `-1` to `1`": the shape 1 on the string, continued as an odd function.
`partialSum … N` is the sum of its first `N` waves. (1) The shape does jump from `-1` to `1` at 0.
(2) "Stretch the picture near it in proportion to the number of waves. The sums then have a limit of
their own", `2/π ∫₀ᵘ (sin t)/t dt`. (3) Its "highest point is at `u = π`", and nowhere else. (4) "Its
value there is 1.179". (5) For every `N ≥ 1` the sum of `N` waves is highest at the place `1/(2M)`,
where `M = ⌊(N+1)/2⌋` is the number of its odd waves, and these heights tend to the same value: so for
all large `N` the sum rises above the shape by more than 0.0894 times the jump, which is 2, and by less
than 0.0896 times the jump. (6) "Only the place where it does so moves closer to the edge": at any fixed
distance from the ends the sums come close to 1 everywhere at once. -/
theorem gibbs :
    ((∀ x ∈ Ioo (0:ℝ) 1, odd (fun _ => 1) x = 1) ∧ ∀ x ∈ Ioo (-1:ℝ) 0, odd (fun _ => 1) x = -1) ∧
    (∀ u : ℝ, Tendsto (fun N : ℕ => partialSum (fun _ => 1) N (u / (N*π))) atTop
      (𝓝 (2/π * ∫ t in (0:ℝ)..u, Real.sin t / t))) ∧
    (∀ u : ℝ, u ≠ π → 2/π * (∫ t in (0:ℝ)..u, Real.sin t / t) < 2/π * ∫ t in (0:ℝ)..π, Real.sin t / t) ∧
    (1.1789 < 2/π * (∫ t in (0:ℝ)..π, Real.sin t / t) ∧ 2/π * (∫ t in (0:ℝ)..π, Real.sin t / t) < 1.1790) ∧
    ((∀ N : ℕ, 1 ≤ N → 1 / (2 * ((N+1)/2 : ℕ) : ℝ) ∈ Icc (0:ℝ) 1 ∧ ∀ x ∈ Icc (0:ℝ) 1,
        partialSum (fun _ => 1) N x ≤ partialSum (fun _ => 1) N (1 / (2 * ((N+1)/2 : ℕ)))) ∧
      Tendsto (fun N : ℕ => partialSum (fun _ => 1) N (1 / (2 * ((N+1)/2 : ℕ)))) atTop
        (𝓝 (2/π * ∫ t in (0:ℝ)..π, Real.sin t / t)) ∧
      ∀ᶠ N : ℕ in atTop, 1 + 0.0894 * 2 < partialSum (fun _ => 1) N (1 / (2 * ((N+1)/2 : ℕ))) ∧
        partialSum (fun _ => 1) N (1 / (2 * ((N+1)/2 : ℕ))) < 1 + 0.0896 * 2) ∧
    ∀ d : ℝ, 0 < d → TendstoUniformlyOn (partialSum (fun _ => 1)) (fun _ => 1) atTop (Icc d (1-d)) := by
  have p := Real.pi_pos
  have lim : Tendsto (fun N : ℕ => partialSum (fun _ => 1) N (1 / (2 * ((N+1)/2 : ℕ)))) atTop (𝓝 (2/π * Phi π)) := by
    -- the sums with `2M` waves at `π/(2Mπ)`
    have h := scaled (m := fun N => N/2) (fun N => by exact_mod_cast Nat.div_le_self N 2) (fun N => by
      have a : ((2 * (N/2) : ℕ) : ℝ) ≤ N := by exact_mod_cast (by omega : 2 * (N/2) ≤ N)
      have b : (N:ℝ) ≤ (2 * (N/2) + 1 : ℕ) := by exact_mod_cast (by omega : N ≤ 2 * (N/2) + 1)
      push_cast at a b
      exact abs_le.mpr ⟨by linarith, by linarith⟩) π
    have t : Tendsto (fun N : ℕ => 2 * ((N+1)/2)) atTop atTop :=
      tendsto_atTop_mono (fun N => (by omega : N ≤ 2 * ((N+1)/2))) tendsto_id
    refine (h.comp t).congr fun N => ?_
    simp only [Function.comp_apply]
    rw [ones, show 2 * ((N+1)/2) / 2 = (N+1)/2 by omega]
    congr 1
    push_cast
    rw [mul_comm _ π, ← div_div, div_self p.ne']
  have v := value
  simp only [← Phi_eq]
  refine ⟨⟨fun x hx => ?_, fun x hx => ?_⟩, fun u => ?_, fun u hu => ?_, v, ⟨fun N hN => ?_, lim, ?_⟩, fun d hd => ?_⟩
  · rw [odd, ext_left (by linarith [hx.1]) (by linarith [hx.2])]
  · rw [odd, ← ext_per (-1) _ (x/2), ext_right (by linarith [hx.1]) (by linarith [hx.2])]; norm_num
  · simp only [ones]
    exact scaled half_le half_near u
  · exact mul_lt_mul_of_pos_left (highest hu) (by positivity)
  · have M1 : 1 ≤ (N+1)/2 := by omega
    obtain ⟨a, b⟩ := first_place M1
    refine ⟨⟨a.le, by linarith⟩, fun x hx => ?_⟩
    rw [ones, ones]; exact summit M1 hx
  · filter_upwards [lim.eventually (lt_mem_nhds v.1), lim.eventually (gt_mem_nhds v.2)] with N h1 h2
    norm_num at *
    exact ⟨by linarith, by linarith⟩
  · rcases lt_or_ge (1-d) d with h | h
    · rw [Icc_eq_empty (not_le.mpr h)]; exact tendstoUniformlyOn_empty
    have s := sin_at hd (by linarith : d < 1)
    have t : Tendsto (fun N : ℕ => (N+1)/2) atTop atTop :=
      tendsto_atTop_atTop.mpr fun b => ⟨2*b, fun a h => by omega⟩
    have small : Tendsto (fun M : ℕ => 2 / (M * π * Real.sin (π*d))) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop ((tendsto_natCast_atTop_atTop.atTop_mul_const p).atTop_mul_const s)
    have mid := Metric.tendsto_nhds.mp middle
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε he
    filter_upwards [t.eventually (small.eventually (gt_mem_nhds (half_pos he))), t.eventually (mid (ε/2) (half_pos he)),
      eventually_ge_atTop 1] with N h1 h2 h3 x hx
    have f := flat (by omega : 1 ≤ (N+1)/2) hd hx.1 hx.2
    rw [Real.dist_eq] at h2
    rw [ones, dist_comm, Real.dist_eq]
    have := abs_add_le (q ((N+1)/2) x - q ((N+1)/2) (1/2)) (q ((N+1)/2) (1/2) - 1)
    rw [sub_add_sub_cancel] at this
    linarith

/-- The same for other shapes with that jump: `f` continuous on the string with `f(0) = 1`, such that
`f - 1`, which has no jump at 0, has shares with a finite sum. -/
theorem gibbs_general {f : ℝ → ℝ} (hf : ContinuousOn f (Icc 0 1)) (h0 : f 0 = 1)
    (hs : Summable fun n => |share (fun x => f x - 1) n|) {u : ℝ} (hu : 0 ≤ u) :
    Tendsto (fun N : ℕ => partialSum f N (u / (N*π))) atTop (𝓝 (2/π * ∫ t in (0:ℝ)..u, Real.sin t / t)) := by
  have p := Real.pi_pos
  have cg : ContinuousOn (fun x => f x - 1) (Icc 0 1) := hf.sub continuousOn_const
  have U := uniform cg hs
  have ii {g : ℝ → ℝ} (h : ContinuousOn g (Icc 0 1)) : IntervalIntegrable g volume 0 1 :=
    ContinuousOn.intervalIntegrable (by rwa [uIcc_of_le zero_le_one])
  have add (N : ℕ) (x : ℝ) : partialSum f N x = partialSum (fun _ => 1) N x + partialSum (fun x => f x - 1) N x := by
    simp only [partialSum, ← Finset.sum_add_distrib, ← add_mul]
    refine Finset.sum_congr rfl fun n _ => ?_
    congr 1
    simp only [share, sub_mul]
    rw [intervalIntegral.integral_sub ((ii hf).mul_continuousOn (by fun_prop))
      (intervalIntegrable_const.mul_continuousOn (by fun_prop))]
    ring
  have x0 : Tendsto (fun N : ℕ => u / (N*π)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_mul_const p)
  have inside : ∀ᶠ N : ℕ in atTop, u / (N*π) ∈ Icc (0:ℝ) 1 := by
    filter_upwards [x0.eventually (gt_mem_nhds one_pos)] with N h
    exact ⟨by positivity, h.le⟩
  have w : Tendsto (fun N : ℕ => u / (N*π)) atTop (𝓝[Icc 0 1] 0) := tendsto_nhdsWithin_iff.mpr ⟨x0, inside⟩
  have r : Tendsto (fun N : ℕ => partialSum (fun x => f x - 1) N (u / (N*π))) atTop (𝓝 0) := by
    have c := (cg 0 (left_mem_Icc.mpr zero_le_one)).tendsto.comp w
    simp only [h0, sub_self] at c
    rw [Metric.tendsto_nhds] at c ⊢
    rw [Metric.tendstoUniformlyOn_iff] at U
    intro ε he
    filter_upwards [c (ε/2) (half_pos he), U (ε/2) (half_pos he), inside] with N a b i
    have := dist_triangle (partialSum (fun x => f x - 1) N (u / (N*π))) (f (u / (N*π)) - 1) 0
    have b := b _ i
    rw [dist_comm] at b
    simp only [Function.comp_apply] at a
    linarith
  simpa only [add, add_zero] using (gibbs.2.1 u).add r

/-! ### Smooth to the eye is quiet at the top -/

/-- One integration by parts against a sine and one against a cosine. A single place `p` may be left out. -/
lemma by_parts {u u' : ℝ → ℝ} {a b p : ℝ} (hab : a ≤ b) (c : ContinuousOn u (Icc a b))
    (d : ∀ x ∈ Ioo a b, x ≠ p → HasDerivAt u (u' x) x) (i : IntervalIntegrable u' volume a b)
    {k : ℝ} (hk : k ≠ 0) :
    (∫ x in a..b, u x * Real.sin (k*x)) =
      (u a * Real.cos (k*a) - u b * Real.cos (k*b) + ∫ x in a..b, u' x * Real.cos (k*x)) / k ∧
    (∫ x in a..b, u x * Real.cos (k*x)) =
      (u b * Real.sin (k*b) - u a * Real.sin (k*a) - ∫ x in a..b, u' x * Real.sin (k*x)) / k := by
  have l (x : ℝ) : HasDerivAt (fun x => k * x) k x := by simpa using (hasDerivAt_id x).const_mul k
  have c' : ContinuousOn u (uIcc a b) := by rwa [uIcc_of_le hab]
  have uc {g : ℝ → ℝ} (hg : Continuous g) : IntervalIntegrable (fun x => u x * g x) volume a b :=
    (c'.mul hg.continuousOn).intervalIntegrable
  have dc {g : ℝ → ℝ} (hg : Continuous g) : IntervalIntegrable (fun x => u' x * g x) volume a b :=
    i.mul_continuousOn hg.continuousOn
  have go {g g' : ℝ → ℝ} (hg : ∀ x, HasDerivAt g (g' x) x) (cg : Continuous g') :
      (∫ x in a..b, u' x * g x) + (∫ x in a..b, u x * g' x) = u b * g b - u a * g a := by
    have cg0 : Continuous g := continuous_iff_continuousAt.mpr fun x => (hg x).continuousAt
    rw [← intervalIntegral.integral_add (dc cg0) (uc cg)]
    refine MeasureTheory.integral_eq_of_hasDerivAt_off_countable_of_le (fun x => u x * g x) _ hab
      (countable_singleton p) (c.mul cg0.continuousOn) (fun x hx => ?_) ((dc cg0).add (uc cg))
    exact (d x hx.1 (by simpa using hx.2)).mul (hg x)
  constructor
  · have := go (g := fun x => Real.cos (k*x)) (g' := fun x => -Real.sin (k*x) * k) (fun x => (l x).cos) (by fun_prop)
    rw [show (fun x => u x * (-Real.sin (k*x) * k)) = fun x => -k * (u x * Real.sin (k*x)) by funext x; ring,
      intervalIntegral.integral_const_mul] at this
    rw [eq_div_iff hk]; linarith
  · have := go (g := fun x => Real.sin (k*x)) (g' := fun x => Real.cos (k*x) * k) (fun x => (l x).sin) (by fun_prop)
    rw [show (fun x => u x * (Real.cos (k*x) * k)) = fun x => k * (u x * Real.cos (k*x)) by funext x; ring,
      intervalIntegral.integral_const_mul] at this
    rw [eq_div_iff hk]; linarith

/-- A shape made of two smooth pieces, which may have a jump at `p`. -/
def TwoPieces (p : ℝ) (g : ℝ → ℝ) : Prop :=
  ∃ v w : ℝ → ℝ, ContDiff ℝ 1 v ∧ ContDiff ℝ 1 w ∧ (∀ x ∈ Ioo 0 p, g x = v x) ∧ ∀ x ∈ Ioo p 1, g x = w x

/-- `u j` has the derivative `u (j+1)` for `j < k`, the last time perhaps not at `p`; the last one is
made of two smooth pieces. -/
structure Chain (p : ℝ) (k : ℕ) (u : ℕ → ℝ → ℝ) : Prop where
  cont : ∀ j < k, ContinuousOn (u j) (Icc 0 1)
  deriv : ∀ j < k, ∀ x ∈ Ioo (0:ℝ) 1, x ≠ p → HasDerivAt (u j) (u (j+1) x) x
  last : TwoPieces p (u k)

lemma piece {v : ℝ → ℝ} (hv : ContDiff ℝ 1 v) {a b : ℝ} (hab : a ≤ b) :
    ∃ C, ∀ k : ℝ, 0 < k → |∫ x in a..b, v x * Real.sin (k*x)| ≤ C / k ∧ |∫ x in a..b, v x * Real.cos (k*x)| ≤ C / k := by
  have c := hv.continuous_deriv le_rfl
  refine ⟨|v a| + |v b| + ∫ x in a..b, |deriv v x|, fun k hk => ?_⟩
  obtain ⟨h1, h2⟩ := by_parts (p := a) hab hv.continuous.continuousOn
    (fun x _ _ => (hv.differentiable one_ne_zero x).hasDerivAt) (c.intervalIntegrable _ _) hk.ne'
  have bd {g : ℝ → ℝ} (cg : Continuous g) (hg : ∀ x, |g x| ≤ 1) : |∫ x in a..b, deriv v x * g x| ≤ ∫ x in a..b, |deriv v x| := by
    refine (intervalIntegral.abs_integral_le_integral_abs hab).trans (intervalIntegral.integral_mono_on hab
      ((c.mul cg).abs.intervalIntegrable _ _) (c.abs.intervalIntegrable _ _) fun x _ => ?_)
    rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) (hg x)
  have e (y r : ℝ) (h : |r| ≤ 1) : |y * r| ≤ |y| := by
    rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) h
  have b1 := bd (g := fun x => Real.cos (k*x)) (by fun_prop) fun x => Real.abs_cos_le_one _
  have b2 := bd (g := fun x => Real.sin (k*x)) (by fun_prop) fun x => Real.abs_sin_le_one _
  rw [h1, h2, abs_div, abs_div, abs_of_pos hk]
  constructor
  · gcongr
    have := abs_le.mp (e (v a) _ (Real.abs_cos_le_one (k*a)))
    have := abs_le.mp (e (v b) _ (Real.abs_cos_le_one (k*b)))
    have := abs_le.mp b1
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  · gcongr
    have := abs_le.mp (e (v a) _ (Real.abs_sin_le_one (k*a)))
    have := abs_le.mp (e (v b) _ (Real.abs_sin_le_one (k*b)))
    have := abs_le.mp b2
    exact abs_le.mpr ⟨by linarith, by linarith⟩

lemma TwoPieces.int {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) {g : ℝ → ℝ} (h : TwoPieces p g) :
    IntervalIntegrable g volume 0 p ∧ IntervalIntegrable g volume p 1 := by
  obtain ⟨v, w, cv, cw, hv, hw⟩ := h
  constructor
  · rw [intervalIntegrable_iff_integrableOn_Ioo_of_le h0]
    exact ((cv.continuous.integrableOn_Icc).mono_set Ioo_subset_Icc_self).congr_fun
      (fun x hx => (hv x hx).symm) measurableSet_Ioo
  · rw [intervalIntegrable_iff_integrableOn_Ioo_of_le h1]
    exact ((cw.continuous.integrableOn_Icc).mono_set Ioo_subset_Icc_self).congr_fun
      (fun x hx => (hw x hx).symm) measurableSet_Ioo

lemma jump_rate {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) {g : ℝ → ℝ} (h : TwoPieces p g) :
    ∃ C, ∀ k : ℝ, 0 < k → |∫ x in (0:ℝ)..1, g x * Real.sin (k*x)| ≤ C / k ∧
      |∫ x in (0:ℝ)..1, g x * Real.cos (k*x)| ≤ C / k := by
  obtain ⟨i0, i1⟩ := h.int h0 h1
  obtain ⟨v, w, cv, cw, hv, hw⟩ := h
  obtain ⟨C, hC⟩ := piece cv h0
  obtain ⟨D, hD⟩ := piece cw h1
  refine ⟨C + D, fun k hk => ?_⟩
  have s {r : ℝ → ℝ} (hr : Continuous r) : (∫ x in (0:ℝ)..1, g x * r x) =
      (∫ x in (0:ℝ)..p, v x * r x) + ∫ x in p..1, w x * r x := by
    rw [← intervalIntegral.integral_add_adjacent_intervals (i0.mul_continuousOn hr.continuousOn)
      (i1.mul_continuousOn hr.continuousOn)]
    congr 1
    · exact intervalIntegral.integral_congr_Ioo_of_le h0 fun x hx => by simp only [hv x hx]
    · exact intervalIntegral.integral_congr_Ioo_of_le h1 fun x hx => by simp only [hw x hx]
  rw [s (by fun_prop), s (by fun_prop), add_div]
  exact ⟨(abs_add_le _ _).trans (add_le_add (hC k hk).1 (hD k hk).1),
    (abs_add_le _ _).trans (add_le_add (hC k hk).2 (hD k hk).2)⟩

lemma chain_rate {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) (k : ℕ) : ∀ u : ℕ → ℝ → ℝ, Chain p k u →
    ((∀ j < k, Even j → u j 0 = 0 ∧ u j 1 = 0) →
      ∃ C, ∀ n : ℕ, 1 ≤ n → |∫ x in (0:ℝ)..1, u 0 x * Real.sin (n*π*x)| ≤ C / (n*π)^(k+1)) ∧
    ((∀ j < k, Odd j → u j 0 = 0 ∧ u j 1 = 0) →
      ∃ C, ∀ n : ℕ, 1 ≤ n → |∫ x in (0:ℝ)..1, u 0 x * Real.cos (n*π*x)| ≤ C / (n*π)^(k+1)) := by
  have kpos {n : ℕ} (hn : 1 ≤ n) : 0 < (n:ℝ)*π := mul_pos (by exact_mod_cast hn) Real.pi_pos
  induction k with
  | zero =>
    intro u hu
    obtain ⟨C, hC⟩ := jump_rate h0 h1 hu.last
    exact ⟨fun _ => ⟨C, fun n hn => by simpa using (hC _ (kpos hn)).1⟩,
      fun _ => ⟨C, fun n hn => by simpa using (hC _ (kpos hn)).2⟩⟩
  | succ k ih =>
    intro u hu
    have next : Chain p k (fun j => u (j+1)) := ⟨fun j hj => hu.cont _ (by omega), fun j hj => hu.deriv _ (by omega), hu.last⟩
    obtain ⟨a, b⟩ := ih _ next
    have i : IntervalIntegrable (u 1) volume 0 1 := by
      rcases k.eq_zero_or_pos with rfl | hk
      · exact (hu.last.int h0 h1).1.trans (hu.last.int h0 h1).2
      · exact ContinuousOn.intervalIntegrable (by rw [uIcc_of_le zero_le_one]; exact hu.cont 1 (by omega))
    have pw (C : ℝ) (n : ℕ) : C / (n*π)^(k+1+1) = C / (n*π)^(k+1) / (n*π) := by rw [pow_succ, div_div]
    have bp {n : ℕ} (hn : 1 ≤ n) := by_parts zero_le_one (hu.cont 0 (by omega)) (hu.deriv 0 (by omega)) i (kpos hn).ne'
    constructor
    · intro e
      obtain ⟨C, hC⟩ := b fun j hj o => e (j+1) (by omega) o.add_one
      refine ⟨C, fun n hn => ?_⟩
      obtain ⟨z0, z1⟩ := e 0 (by omega) Even.zero
      rw [(bp hn).1, z0, z1, zero_mul, zero_mul, sub_zero, zero_add, abs_div, abs_of_pos (kpos hn), pw]
      exact div_le_div_of_nonneg_right (hC n hn) (kpos hn).le
    · intro e
      obtain ⟨C, hC⟩ := a fun j hj o => e (j+1) (by omega) o.add_one
      refine ⟨C, fun n hn => ?_⟩
      have s1 : Real.sin (n*π*1) = 0 := by rw [mul_one]; exact Real.sin_nat_mul_pi n
      rw [(bp hn).2, s1, show Real.sin (n*π*0) = 0 by simp, mul_zero, mul_zero, sub_zero, zero_sub, abs_div, abs_neg,
        abs_of_pos (kpos hn), pw]
      exact div_le_div_of_nonneg_right (hC n hn) (kpos hn).le

/-- "A corner makes the shares fall like `1/n²`, a jump like `1/n`, and each derivative that a shape has
beyond this gives one more power, if its ends fit." Here `u 0` is the shape, `u 1, …, u k` are its
derivatives, and the last of them may jump at one place `p`: for `k = 0` the shape itself jumps, for
`k = 1` it has a corner. The ends fit if the shape and its derivatives of even order below `k` are 0 at
both ends. Then `|c_n| ≤ C/n^(k+1)`. -/
theorem quiet {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) {k : ℕ} {u : ℕ → ℝ → ℝ} (hu : Chain p k u)
    (ends : ∀ j < k, Even j → u j 0 = 0 ∧ u j 1 = 0) :
    ∃ C, ∀ n : ℕ, 1 ≤ n → |share (u 0) n| ≤ C / (n:ℝ)^(k+1) := by
  obtain ⟨C, hC⟩ := (chain_rate h0 h1 k u hu).1 ends
  refine ⟨2 * (C / π^(k+1)), fun n hn => ?_⟩
  have := hC n hn
  rw [share, abs_mul, abs_two, mul_div_assoc, div_div, ← mul_pow, mul_comm π]
  linarith

end Arche.Developments.Treatises.Waves
