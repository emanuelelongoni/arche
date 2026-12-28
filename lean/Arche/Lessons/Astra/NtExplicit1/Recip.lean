import Arche.Lessons.ExplicitFormula.Zeros

noncomputable section
open Complex Set Filter MeasureTheory
open scoped Real Topology ComplexConjugate
open Arche.Lessons.ExplicitFormula.Zeros

namespace Arche.Lessons.Astra.NtExplicit1.Recip

local notation "ζ" => riemannZeta

def invZ (s : ℂ) : ℂ := if s = 1 then 0 else (ζ s)⁻¹

lemma nonzero (rh : ∀ ρ ∈ strip, ρ.re = 1/2) {s : ℂ} (hs : 1/2 < s.re) : ζ s ≠ 0 := by
  rcases le_or_gt 1 s.re with h|h
  · exact riemannZeta_ne_zero_of_one_le_re h
  · exact fun hz => hs.ne (rh s ⟨hz,by linarith,h⟩).symm

/-- At the pole use the entire function obtained by removing the pole of zeta. -/
theorem diff (rh : ∀ ρ ∈ strip, ρ.re = 1/2) {s : ℂ} (hs : 1/2 < s.re) :
    DifferentiableAt ℂ invZ s := by
  by_cases h : s = 1
  · subst s
    have e : invZ = fun z : ℂ => (z-1) * (riemannZeta₁ z)⁻¹ := by
      funext z
      by_cases hz : z = 1
      · simp [invZ,hz]
      · exact (ite_eq_right hz).trans (inv_riemannZeta_eq_sub_mul_of_ne_one hz)
    rw [e]
    exact ((hasDerivAt_id' (1 : ℂ)).sub_const 1).differentiableAt.mul
      ((differentiable_riemannZeta₁ 1).inv (by simp))
  · apply ((differentiableAt_riemannZeta h).inv (nonzero rh hs)).congr_of_eventuallyEq
    filter_upwards [isOpen_ne.mem_nhds h] with z hz using ite_eq_right hz

def line (t u : ℝ) : ℂ := u + t * I

lemma logDeriv (t u : ℝ) (hne : line t u ≠ 1) (hz : ζ (line t u) ≠ 0) :
    HasDerivAt (fun v => Real.log ‖ζ (line t v)‖)
      (deriv ζ (line t u) / ζ (line t u)).re u := by
  have hd : HasDerivAt (fun v => ζ (line t v)) (deriv ζ (line t u)) u := by
    have d := (differentiableAt_riemannZeta hne).hasDerivAt
    simpa [line] using (d.comp (h := fun w : ℂ => w + t * I) (u : ℂ) ((hasDerivAt_id' (u : ℂ)).add_const (t * I))).comp_ofReal
  have hd' := (hd.norm_sq.log (pow_ne_zero 2 (norm_ne_zero_iff.mpr hz))).div_const 2
  have eq (z : ℂ) : Real.log (‖z‖^2) / 2 = Real.log ‖z‖ := by
    rw [Real.log_pow]; push_cast; ring
  simp_rw [eq] at hd'
  convert hd' using 1
  rw [Complex.inner, div_re, ← normSq_eq_norm_sq]
  simp only [mul_re, conj_re, conj_im]
  ring

lemma horizontal (rh : ∀ ρ ∈ strip, ρ.re = 1/2) {s : ℂ} (hs : 1/2 < s.re) (hr : s.re ≤ 2)
    (ht : 16 ≤ |s.im|) {B : ℝ} (hb : 0 ≤ B)
    (h : ∀ z : ℂ, s.re ≤ z.re → z.re ≤ 2 → z.im = s.im → ‖deriv ζ z / ζ z‖ ≤ B) :
    Real.log ‖invZ s‖ ≤ Real.log 3 + 2 * B := by
  let L := line s.im
  let g := fun x => (deriv ζ (L x) / ζ (L x)).re
  have hc : Continuous L := by unfold L line; fun_prop
  have ne (x) : L x ≠ 1 := by
    intro e
    have := congrArg Complex.im e
    simp [L,line] at this
    norm_num [this] at ht
  have nz (x) (hx : x ∈ Icc s.re 2) : ζ (L x) ≠ 0 :=
    nonzero rh (by simpa [L,line] using hs.trans_le hx.1)
  have cg : ContinuousOn g (Icc s.re 2) := by
    intro x hx
    have ha : AnalyticAt ℂ ζ (L x) := by
      apply DifferentiableOn.analyticAt (s := {z : ℂ | z ≠ 1})
      · exact fun z hz => (differentiableAt_riemannZeta hz).differentiableWithinAt
      · exact isOpen_ne.mem_nhds (ne x)
    exact (((ha.deriv.continuousAt.comp hc.continuousAt).div
      (ha.continuousAt.comp hc.continuousAt) (nz x hx)).re).continuousWithinAt
  have gi : IntervalIntegrable g volume s.re 2 := cg.intervalIntegrable_of_Icc hr
  have ft : (∫ x in s.re..2, g x) = Real.log ‖ζ (2 + s.im * I)‖ - Real.log ‖ζ s‖ := by
    have a := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun u => Real.log ‖ζ (L u)‖)
      (fun x hx => logDeriv _ _ (ne x) (nz x (by rwa [uIcc_of_le hr] at hx))) gi
    simpa [g,L,line] using a
  have bound : (∫ x in s.re..2, g x) ≤ ∫ _ in s.re..(2:ℝ), B := by
    refine intervalIntegral.integral_mono_on hr gi intervalIntegrable_const fun x hx => ?_
    exact (re_le_norm _).trans (h (L x) (by simpa [L,line] using hx.1)
      (by simpa [L,line] using hx.2) (by simp [L,line]))
  rw [ft,intervalIntegral.integral_const,smul_eq_mul] at bound
  have sn : s ≠ 1 := by rintro rfl; norm_num at ht
  rw [invZ,ite_eq_right sn,norm_inv,Real.log_inv]
  have low := Real.log_le_log (by norm_num : (0:ℝ) < 1/3) (centre s.im).le
  rw [one_div,Real.log_inv] at low
  nlinarith


/-- Choose the cutoff at which the interpolated logarithmic power is absorbed
by an arbitrarily small multiple of the logarithm. -/
lemma cutoff {ε C : ℝ} (he : 0 < ε) :
    ∃ T : ℝ, 16 ≤ T ∧ ∀ t ≥ T, 2 * (C * Real.log t ^ (1-ε/2)) ≤ ε * Real.log t := by
  have ht := (tendsto_rpow_atTop (show 0 < ε/2 by positivity)).comp Real.tendsto_log_atTop
  obtain ⟨A,hA⟩ := eventually_atTop.1 (ht.eventually (eventually_ge_atTop (2*C/ε)))
  refine ⟨max 16 A, le_max_left _ _,fun t h => ?_⟩
  have hl := Real.log_pos (show 1 < t from lt_of_lt_of_le (by norm_num) ((max_le_iff.mp h).1))
  have ha : 2*C/ε ≤ Real.log t ^ (ε/2) := hA t (max_le_iff.mp h).2
  rw [Real.rpow_sub hl,Real.rpow_one,← mul_assoc, ← mul_div_assoc,div_le_iff₀ (by positivity)]
  have hu := mul_le_mul_of_nonneg_right ((div_le_iff₀ he).mp ha) hl.le
  linarith

theorem growth (rh : ∀ ρ ∈ strip, ρ.re = 1/2)
    (interp : ∀ {δ : ℝ}, 0 < δ → δ ≤ 1/8 → ∃ C : ℝ, 0 < C ∧ ∀ s : ℂ,
      1/2+2*δ ≤ s.re → s.re ≤ 2 → 16 ≤ |s.im| →
      ‖deriv riemannZeta s / riemannZeta s‖ ≤ C * Real.log |s.im| ^ (1-δ))
    {ε : ℝ} (he : 0 < ε) (he' : ε ≤ 1/4) :
    ∃ C : ℝ, 0 < C ∧ ∀ s : ℂ, 1/2+ε ≤ s.re → s.re ≤ 2 →
      ‖invZ s‖ ≤ C * (1+|s.im|)^ε := by
  obtain ⟨C,hC,h⟩ := interp (δ := ε/2) (by positivity) (by linarith)
  obtain ⟨T,hT,cut⟩ := cutoff (C := C) he
  have comp := (isCompact_Icc (a := 1/2+ε) (b := 2)).reProdIm
    (isCompact_Icc (a := -T) (b := T))
  obtain ⟨K,hK⟩ := comp.exists_bound_of_continuousOn (f := invZ)
    (fun s hs => (diff rh ((lt_add_of_pos_right _ he).trans_le
      (mem_reProdIm.mp hs).1.1)).continuousAt.continuousWithinAt)
  refine ⟨max 3 K,by positivity,fun s hs hr => ?_⟩
  rcases le_total |s.im| T with le|le
  · have a := hK s (mem_reProdIm.mpr ⟨⟨hs,hr⟩,abs_le.mp le⟩)
    exact (a.trans (le_max_right 3 K)).trans
      (le_mul_of_one_le_right (by positivity) (Real.one_le_rpow (by simp) he.le))
  have ht := hT.trans le
  have pos : 0 < |s.im| := by linarith
  have lg := Real.log_pos (show 1 < |s.im| by linarith)
  have hrh : 1/2 < s.re := by linarith
  have a := horizontal rh hrh hr ht
    (B := C * Real.log |s.im| ^ (1-ε/2)) (by positivity)
    (fun z hz hzr hi => by rw [← hi]; exact h z (by linarith) hzr (hi.symm ▸ ht))
  have ne : s ≠ 1 := by rintro rfl; norm_num at ht
  have pn : 0 < ‖invZ s‖ := by
    rw [invZ,ite_eq_right ne]
    exact norm_pos_iff.mpr (inv_ne_zero (nonzero rh hrh))
  calc
    ‖invZ s‖ ≤ 3 * |s.im|^ε := by
      rw [← Real.log_le_log_iff pn (by positivity),Real.log_mul (by norm_num) (by positivity),
        Real.log_rpow pos]
      exact a.trans (add_le_add_right (cut _ le) _)
    _ ≤ max 3 K * (1 + |s.im|)^ε :=
      mul_le_mul (le_max_left _ _) (Real.rpow_le_rpow pos.le (by linarith) he.le)
        (by positivity) (by positivity)

end Arche.Lessons.Astra.NtExplicit1.Recip

