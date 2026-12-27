import Arche.Lessons.GammaFunction.Cotangent

open Real Filter Set MeasureTheory
open scoped Topology
open Arche.Lessons.GammaFunction.Cotangent

noncomputable section
namespace Arche.Lessons.Astra.ClaimsDevAnaFourierPointwiseFarHalfChanged1.Cot

abbrev T := AddCircle (1 : ℝ)
def half : T := ((1/2 : ℝ) : T)

-- The cosine centred at zero is the earlier periodic wave shifted by half a turn.
def f (a : ℝ) : C(T,ℂ) :=
  ⟨fun t => periodicWave a (t + half), by fun_prop⟩

lemma value (a t : ℝ) (ht : |t| ≤ 1/2) : f a t = ↑(cos (2*π*a*t)) := by
  change AddCircle.liftIco 1 0 (wave a) ((t : T) + ((1/2 : ℝ) : T)) = _
  rw [← AddCircle.coe_add]
  obtain ⟨hl,hr⟩ := abs_le.mp ht
  rcases hr.eq_or_lt with rfl|hr
  · rw [show (1:ℝ)/2 + 1/2 = 1 by norm_num, AddCircle.coe_period]
    change AddCircle.liftIco 1 0 (wave a) ((0:ℝ) : T) = _
    rw [AddCircle.liftIco_coe_apply (by simp)]
    simp [wave]
    ring_nf
  · rw [AddCircle.liftIco_coe_apply ⟨by linarith, by linarith⟩, wave]
    congr 2
    ring

lemma shifted (a : ℝ) (n : ℤ) :
    AddCircle.fourierCoeff (f a) n =
      AddCircle.fourierCoeff (periodicWave a) n * (-1:ℂ)^n := by
  have he : AddCircle.fourier n half = (-1 : ℂ)^n := by
    rw [half, AddCircle.fourier_coe_apply, ← Complex.exp_pi_mul_I, ← Complex.exp_intCast_mul]
    push_cast
    congr 1
    ring
  simp only [← he, AddCircle.fourierCoeff, smul_eq_mul]
  rw [← integral_mul_const, ← integral_add_right_eq_self
    (μ := AddCircle.haarAddCircle) (fun y => AddCircle.fourier (-n) y * periodicWave a y *
      AddCircle.fourier n half) half]
  apply integral_congr_ae
  filter_upwards with y
  have add : AddCircle.fourier (-n) (y+half) =
      AddCircle.fourier (-n) y * AddCircle.fourier (-n) half := by
    simp [smul_add, AddCircle.toCircle_add]
  have cancel : AddCircle.fourier (-n) half * AddCircle.fourier n half = 1 := by
    rw [← AddCircle.fourier_add, neg_add_cancel, AddCircle.fourier_zero]
  rw [add,mul_right_comm _ (periodicWave a _),mul_assoc _ (AddCircle.fourier (-n) half),
    cancel,mul_one]
  rfl

-- Compute the small-argument limit of the cotangent expression before passing
-- through the sum. One differentiation leaves just sinc.
private lemma small :
    Tendsto (fun x : ℝ => (sin (π*x) - π*x*cos (π*x)) / x^3)
      (𝓝[≠] 0) (𝓝 (π^3 / 3)) := by
  apply HasDerivAt.lhopital_zero_nhdsNE
    (f' := fun x => π^2*x*sin (π*x)) (g' := fun x => 3*x^2)
  · apply Eventually.of_forall
    intro x
    have h : HasDerivAt (fun x : ℝ => π*x) π x := by
      simpa using (hasDerivAt_id' x).const_mul π
    convert h.sin.sub (h.mul h.cos) using 1
    ring
  · apply Eventually.of_forall
    intro x
    simpa using! (hasDerivAt_id' x).pow 3
  · filter_upwards [self_mem_nhdsWithin] with x hx
    exact mul_ne_zero (by norm_num) (pow_ne_zero _ hx)
  · simpa using ((show Continuous (fun x : ℝ => sin (π*x)-π*x*cos (π*x)) by fun_prop).tendsto
      0).mono_left (nhdsWithin_le_nhds (s := ({0} : Set ℝ)ᶜ))
  · simpa using ((show Continuous (fun x : ℝ => x^3) by fun_prop).tendsto
      0).mono_left (nhdsWithin_le_nhds (s := ({0} : Set ℝ)ᶜ))
  · have hc : Continuous (fun x : ℝ => π^3/3*sinc (π*x)) := by fun_prop
    have ht : Tendsto (fun x : ℝ => π^3/3*sinc (π*x)) (𝓝[≠] 0) (𝓝 (π^3/3)) := by
      simpa using (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := ({0} : Set ℝ)ᶜ))
    refine ht.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with x hx
    have h : x ≠ 0 := hx
    rw [sinc_of_ne_zero (mul_ne_zero pi_ne_zero h)]
    field_simp

def reciprocal (n : ℕ) (x : ℝ) := 1 / (((n:ℝ)+1)^2 - x^2)

private lemma summableBase : Summable (fun n : ℕ => reciprocal n 0) := by
  have h := (summable_nat_add_iff 1).mpr (Real.summable_one_div_nat_pow.mpr
    (by decide : 1 < 2))
  simpa [reciprocal] using h

private lemma basel : HasSum (fun n : ℕ => 1 / ((n:ℝ)+1)^2) (π^2/6) := by
  have hsum : ContinuousOn (fun x => ∑' n, reciprocal n x) {x : ℝ | |x| < 1/2} := by
    have ht (n : ℕ) (x : ℝ) (hx : |x| < 1/2) : 3/4 * ((n:ℝ)+1)^2 < ((n:ℝ)+1)^2-x^2 := by
      have : 0 ≤ (n:ℝ) := by positivity
      nlinarith [sq_abs x, abs_nonneg x]
    refine continuousOn_tsum (f := reciprocal) ?_ (summableBase.mul_left (4/3)) ?_
    · intro n
      exact continuousOn_const.div (show ContinuousOn (fun x : ℝ => ((n:ℝ)+1)^2-x^2) _ by fun_prop) fun x hx =>
        ((show 0 ≤ 3/4 * ((n:ℝ)+1)^2 by positivity).trans_lt (ht n x hx)).ne'
    · intro n x hx
      have he := ht n x hx
      have hp : 0 < ((n:ℝ)+1)^2-x^2 := lt_trans (by positivity) he
      simp only [reciprocal, Real.norm_eq_abs, abs_of_pos (one_div_pos.mpr hp), zero_pow
        (by decide : 2 ≠ 0), sub_zero]
      field_simp
      linarith
  have hn : {x : ℝ | |x| < 1/2} ∈ 𝓝 (0:ℝ) :=
    (isOpen_lt continuous_abs continuous_const).mem_nhds (by change |(0:ℝ)| < 1/2; norm_num)
  have cs := ((hsum.continuousAt hn).tendsto).mono_left (nhdsWithin_le_nhds (s := ({0}:Set ℝ)ᶜ))
  have cc : Continuous (fun x : ℝ => 2*π*sinc (π*x)) := by fun_prop
  have hh := small.div ((cc.tendsto 0).mono_left nhdsWithin_le_nhds) (by simp [pi_ne_zero])
  have he : Tendsto (fun x => ∑' n, reciprocal n x) (𝓝[≠] 0)
      (𝓝 (π^3/3 / (2*π*sinc (π*0)))) := by
    refine hh.congr' ?_
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds hn] with x hx hlt
    have h0 : x ≠ 0 := hx
    have goodx : good x := by
      intro n eq
      have hb : |(n:ℝ)| < 1 := by rw [← eq]; linarith [show |x| < 1/2 from hlt]
      have hi : |n| < 1 := by exact_mod_cast hb
      have hz : n = 0 := by have := abs_lt.mp hi; omega
      exact h0 (by simpa [hz] using eq)
    have hs := (corner goodx).mul_left (-1/(2*x))
    have eq : (fun n => -1/(2*x) * term x n) = fun n => reciprocal n x := by
      ext n
      unfold reciprocal term
      rw [← neg_sub (((n:ℝ)+1)^2), div_neg]
      field_simp
    rw [eq] at hs
    rw [hs.tsum_eq, Pi.div_apply, sinc_of_ne_zero (mul_ne_zero pi_ne_zero h0),cot_eq_cos_div_sin]
    have := sin_ne goodx
    field_simp
    ring
  have h := tendsto_nhds_unique cs he
  have e : π^3/3 / (2*π*sinc (π*0)) = π^2/6 := by
    simp only [mul_zero,sinc_zero,mul_one]
    field_simp
    norm_num
  simpa [reciprocal] using (summableBase.hasSum_iff.mpr (h.trans e))

theorem certificate :
    (∀ a : ℝ, (∀ n : ℤ, a ≠ n) →
      (∀ t : ℝ, |t| ≤ 1/2 → f a t = ↑(cos (2*π*a*t))) ∧
      (∀ n : ℤ, AddCircle.fourierCoeff (f a) n =
        ↑(((-1:ℝ)^n * sin (π*a)/(2*π)) * (2*a/(a^2-(n:ℝ)^2)) : ℝ)) ∧
      HasSum (fun j : ℕ => 2*a/(a^2-((j:ℝ)+1)^2)) (π*cot (π*a)-1/a)) ∧
    HasSum (fun n : ℕ => 1 / ((n:ℝ)+1)^2) (π^2/6) := by
  refine ⟨fun a ha => ⟨value a, ?_, corner ha⟩,basel⟩
  intro n
  rw [shifted, coeff ha]
  push_cast
  ring

end Arche.Lessons.Astra.ClaimsDevAnaFourierPointwiseFarHalfChanged1.Cot
