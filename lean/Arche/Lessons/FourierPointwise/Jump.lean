import Arche.Lessons.FourierPointwise.Gibbs
import Arche.Lessons.FourierPointwise.Absolutely

open MeasureTheory Filter Topology Set
open scoped Real
noncomputable section
namespace Arche.Lessons.FourierPointwise.Jump
open Shared

/-! Step 1: the rest after subtracting the multiple of the sawtooth function. -/

/-- The formula `g(x) - J (1/2 - x + c)`, which makes sense also at the ends of `[c, c+1]`. -/
def rest (g : ℝ → ℝ) (c x : ℝ) : ℝ := g x - (g c - g (c + 1)) * (1/2 - x + c)

/-- Its periodic continuation. -/
def h (g : ℝ → ℝ) (c x : ℝ) : ℝ := rest g c (c + Int.fract (x - c))

lemma ends (g : ℝ → ℝ) (c : ℝ) : rest g c (c + 1) = rest g c c := by unfold rest; ring

lemma h_per (g : ℝ → ℝ) (c : ℝ) : Function.Periodic (h g c) 1 := fun x => by
  unfold h; rw [show x + 1 - c = x - c + 1 by ring, Int.fract_add_one]

/-- On the closed interval between neighbouring points of `c + ℤ`, both ends included. -/
lemma h_on (g : ℝ → ℝ) (c : ℝ) (n : ℤ) {x : ℝ} (h0 : c + n ≤ x) (h1 : x ≤ c + n + 1) :
    h g c x = rest g c (x - n) := by
  rcases h1.eq_or_lt with e | l
  · have : x - c = ((n + 1 : ℤ) : ℝ) := by rw [e]; push_cast; ring
    rw [h, this, Int.fract_intCast, add_zero, e, ← ends]; congr 1; ring
  · have : Int.fract (x - c) = x - c - n := by
      rw [Int.fract_eq_iff]
      exact ⟨by linarith, by linarith, n, by ring⟩
    rw [h, this]; congr 1; ring

variable {g : ℝ → ℝ} {c L : ℝ}

lemma rest_lip (hg : ∀ x ∈ Icc c (c+1), ∀ y ∈ Icc c (c+1), |g x - g y| ≤ L * |x - y|)
    {x y : ℝ} (hx : x ∈ Icc c (c+1)) (hy : y ∈ Icc c (c+1)) :
    |rest g c x - rest g c y| ≤ (L + |g c - g (c+1)|) * |x - y| := by
  have e : rest g c x - rest g c y = (g x - g y) + (g c - g (c+1)) * (x - y) := by unfold rest; ring
  rw [e, add_mul, ← abs_mul]
  exact (abs_add_le _ _).trans (add_le_add_left (hg x hx y hy) _)

/-- The inequality on one interval, then for all `x < y` by adding the parts. -/
lemma h_lip (hg : ∀ x ∈ Icc c (c+1), ∀ y ∈ Icc c (c+1), |g x - g y| ≤ L * |x - y|) (x y : ℝ) :
    |h g c x - h g c y| ≤ (L + |g c - g (c+1)|) * |x - y| := by
  have L0 : 0 ≤ L := by
    have := hg c ⟨le_rfl, by linarith⟩ (c+1) ⟨by linarith, le_rfl⟩
    have e : |c - (c+1)| = 1 := by rw [show c - (c+1) = -1 by ring]; simp
    rw [e, mul_one] at this
    exact (abs_nonneg _).trans this
  set M := L + |g c - g (c+1)| with hM
  have M0 : 0 ≤ M := by positivity
  have piece (n : ℤ) {x y : ℝ} (h0 : c + n ≤ x) (h1 : x ≤ y) (h2 : y ≤ c + n + 1) :
      |h g c x - h g c y| ≤ M * (y - x) := by
    rw [h_on g c n h0 (h1.trans h2), h_on g c n (h0.trans h1) h2]
    have := rest_lip hg (x := x - n) (y := y - n) ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩
    rwa [show x - n - (y - n) = -(y - x) by ring, abs_neg, abs_of_nonneg (sub_nonneg.mpr h1)] at this
  have node (n : ℤ) : h g c (c + n) = rest g c c := by
    rw [h_on g c n le_rfl (by linarith)]; congr 1; ring
  have ordered {x y : ℝ} (hxy : x ≤ y) : |h g c x - h g c y| ≤ M * (y - x) := by
    let n := ⌊x - c⌋
    let k := ⌊y - c⌋
    have n0 : (n:ℝ) ≤ x - c := Int.floor_le _
    have n1 : x - c < n + 1 := Int.lt_floor_add_one _
    have k0 : (k:ℝ) ≤ y - c := Int.floor_le _
    have k1 : y - c < k + 1 := Int.lt_floor_add_one _
    rcases (Int.floor_mono (show x - c ≤ y - c by linarith) : n ≤ k).eq_or_lt with e | l
    · exact piece n (by linarith) hxy (by rw [show n = k from e]; linarith)
    · have l' : (n:ℝ) + 1 ≤ k := by exact_mod_cast l
      have a := piece n (x := x) (y := c + (n+1:ℤ)) (by linarith) (by push_cast; linarith) (by push_cast; linarith)
      have b := piece k (x := c + k) (y := y) le_rfl (by linarith) (by linarith)
      rw [node] at a b
      push_cast at a
      have t := abs_sub_le (h g c x) (rest g c c) (h g c y)
      nlinarith
  rcases le_total x y with l | l
  · rw [abs_sub_comm x y, abs_of_nonneg (sub_nonneg.mpr l)]; exact ordered l
  · rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr l)]; exact ordered l

lemma h_cont (hg : ∀ x ∈ Icc c (c+1), ∀ y ∈ Icc c (c+1), |g x - g y| ≤ L * |x - y|) :
    Continuous (h g c) :=
  (LipschitzWith.of_dist_le' fun x y => by
    simpa only [Real.dist_eq] using h_lip hg x y).continuous

/-! Step 2: the limit. -/

/-- Outside `c + ℤ` the function is the rest plus the multiple of the sawtooth function. -/
lemma decompose {f : ℝ → ℂ} (hf : Function.Periodic f 1) (hfg : ∀ x ∈ Ioo c (c+1), f x = (g x : ℂ))
    {x : ℝ} (hx : Int.fract (x - c) ≠ 0) :
    f x = (h g c x : ℂ) + ((g c - g (c+1) : ℝ) : ℂ) * (Gibbs.w (x - c) : ℂ) := by
  have p := (Int.fract_nonneg (x - c)).lt_of_ne' hx
  have q := Int.fract_lt_one (x - c)
  have e : f x = f (c + Int.fract (x - c)) := by
    have := (hf.int_mul ⌊x - c⌋) (c + Int.fract (x - c))
    rw [← this]; congr 1; rw [← Int.self_sub_floor]; ring
  rw [e, hfg _ ⟨by linarith, by linarith⟩, h, rest, Gibbs.w, ite_eq_right hx]
  push_cast; ring

/-- Translate the function: a consequence of the integral formula. -/
lemma translate {u : ℝ → ℂ} (hu : Per u) (c : ℝ) :
    Per (fun x => u (x - c)) ∧ ∀ N x, S (fun x => u (x - c)) N x = S u N (x - c) := by
  have p : Per (fun x => u (x - c)) := by
    refine ⟨fun x => ?_, ?_⟩
    · rw [show x + 1 - c = x - c + 1 by ring, hu.periodic]
    · simpa using (hu.int (0 - c) (1 - c)).comp_sub_right c
  refine ⟨p, fun N x => ?_⟩
  rw [Kernel.formula p, Kernel.formula hu]
  refine intervalIntegral.integral_congr fun t _ => ?_
  rw [show x + t - c = x - c + t by ring, show x - t - c = x - c - t by ring]

lemma S_split {f : ℝ → ℂ} (hf : Function.Periodic f 1) (hfg : ∀ x ∈ Ioo c (c+1), f x = (g x : ℂ))
    (hg : ∀ x ∈ Icc c (c+1), ∀ y ∈ Icc c (c+1), |g x - g y| ≤ L * |x - y|) (N : ℕ) (x : ℝ) :
    S f N x = S (fun x => (h g c x : ℂ)) N x +
      ((g c - g (c+1) : ℝ) : ℂ) * S (fun x => (Gibbs.w x : ℂ)) N (x - c) := by
  obtain ⟨p, t⟩ := translate Gibbs.w_good c
  rw [← t]
  unfold S
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [← mul_assoc, ← add_mul]
  congr 1
  have hc : IntervalIntegrable (fun x => (h g c x : ℂ)) volume 0 1 :=
    (Complex.continuous_ofReal.comp (h_cont hg)).intervalIntegrable _ _
  unfold coeff
  rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_add
    (hc.mul_continuousOn (by fun_prop)) ((p.integrable.mul_continuousOn (by fun_prop)).const_mul _)]
  refine intervalIntegral.integral_congr_ae ?_
  have null : ∀ᵐ x : ℝ, x ∉ range fun n : ℤ => c + n := (countable_range _).ae_notMem _
  filter_upwards [null] with x hx _
  have : Int.fract (x - c) ≠ 0 := fun e => hx ⟨⌊x - c⌋, by
    rw [← Int.self_sub_floor] at e; simp only; linarith⟩
  rw [decompose hf hfg this]; ring

/-- x.ana.fourier-pointwise.jump.solution. The limit of the partial sums at `c + 1/(2N+1)`, and for
a jump `J > 0` the overshoot above the limit `g(c)` of `f` from the right by more than `0.08 J`. -/
theorem jump {f : ℝ → ℂ} (hf : Function.Periodic f 1) (hfg : ∀ x ∈ Ioo c (c+1), f x = (g x : ℂ))
    (hg : ∀ x ∈ Icc c (c+1), ∀ y ∈ Icc c (c+1), |g x - g y| ≤ L * |x - y|) :
    Tendsto (fun N : ℕ => S f N (c + 1/(2*N+1))) atTop
      (𝓝 ((g c + (Gibbs.G - 1/2) * (g c - g (c+1)) : ℝ) : ℂ)) ∧
    Tendsto f (𝓝[>] c) (𝓝 (g c : ℂ)) ∧
    (0 < g c - g (c+1) → ∀ᶠ N : ℕ in atTop,
      g c + 0.08 * (g c - g (c+1)) < (S f N (c + 1/(2*N+1))).re) := by
  have per : Function.Periodic (fun x => (h g c x : ℂ)) 1 := fun x => by simp only [h_per g c x]
  have uni := (Absolutely.absolutely per (L := L + |g c - g (c+1)|) (α := 1) (by norm_num) fun x y => by
    rw [← Complex.ofReal_sub, Complex.norm_real, Real.rpow_one]; exact h_lip hg x y).2
  have cont : Continuous fun x => (h g c x : ℂ) := Complex.continuous_ofReal.comp (h_cont hg)
  have dz : Tendsto (fun N : ℕ => 1 / (2*N+1 : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_right _ _
      (tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num)))
  have xs : Tendsto (fun N : ℕ => c + 1 / (2*N+1 : ℝ)) atTop (𝓝 c) := by simpa using dz.const_add c
  have a := uni.tendsto_comp cont.continuousAt xs
  have b := (Gibbs.gibbs.2.2.1).const_mul ((g c - g (c+1) : ℝ) : ℂ)
  have hc : h g c c = g c - (g c - g (c+1)) / 2 := by simp [h, rest]; ring
  have lim : Tendsto (fun N : ℕ => S f N (c + 1/(2*N+1))) atTop
      (𝓝 ((g c + (Gibbs.G - 1/2) * (g c - g (c+1)) : ℝ) : ℂ)) := by
    have := a.add b
    rw [hc] at this
    refine (this.congr fun N => ?_).trans (le_of_eq ?_)
    · rw [S_split hf hfg hg, add_sub_cancel_left]
    · congr 1; push_cast; ring
  refine ⟨lim, ?_, fun J => ?_⟩
  · have gc : Tendsto g (𝓝[>] c) (𝓝 (g c)) := by
      rw [tendsto_iff_norm_sub_tendsto_zero]
      have : Tendsto (fun x => L * |x - c|) (𝓝[>] c) (𝓝 0) := by
        have := (by fun_prop : Continuous fun x : ℝ => L * |x - c|).tendsto c
        simp only [sub_self, abs_zero, mul_zero] at this
        exact this.mono_left nhdsWithin_le_nhds
      refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ this
      filter_upwards [Ioo_mem_nhdsGT (show c < c + 1 by linarith)] with x hx
      exact hg x ⟨hx.1.le, hx.2.le⟩ c ⟨le_rfl, by linarith⟩
    refine ((Complex.continuous_ofReal.tendsto _).comp gc).congr' ?_
    filter_upwards [Ioo_mem_nhdsGT (show c < c + 1 by linarith)] with x hx
    exact (hfg x hx).symm
  · have re := (Complex.continuous_re.tendsto _).comp lim
    rw [Complex.ofReal_re] at re
    refine re.eventually (lt_mem_nhds ?_)
    have := Gibbs.G_big
    have : 0.08 < Gibbs.G - 1/2 := by norm_num at *; linarith
    nlinarith

end Arche.Lessons.FourierPointwise.Jump
