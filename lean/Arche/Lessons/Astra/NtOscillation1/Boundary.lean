import Arche.Lessons.Astra.NtOscillation1.Sided
import Arche.Lessons.Astra.NtOscillation1.Returning
import Arche.Lessons.ExplicitFormula.FormulaShift

namespace Arche.Lessons.Astra.NtOscillation1.Boundary
noncomputable section
open Regular Landau MeasureTheory Set Filter Topology Complex
open Arche.Lessons.ExplicitFormula.Zeros
open Arche.Lessons.ExplicitFormula.FormulaShift

private lemma H_alt {s : ℂ} (h1 : s ≠ 1) (h0 : s ≠ 0) (hn : riemannZeta s ≠ 0) :
    H s = g 1 s - 1 / (s-1) := by
  have he : R =ᶠ[𝓝 s] fun z => (z-1)*riemannZeta z :=
    (eventually_ne_nhds h1).mono fun _ h => Regular.prod h
  have hd := ((hasDerivAt_id' s).sub_const 1).mul (differentiableAt_riemannZeta h1).hasDerivAt
  rw [H,he.deriv_eq,Regular.prod h1]
  erw [hd.deriv]
  have := sub_ne_zero.mpr h1
  simp only [g, Arche.Lessons.ExplicitFormula.Perron.f,ofReal_one,one_cpow]
  field_simp
  ring

private lemma bounded (K c A : ℝ) :
    ∃ B : ℝ, ∀ u ∈ Icc 0 A, |K + c * Mellin.err (1/2) u| ≤ B := by
  refine ⟨|K| + |c| * ((Chebyshev.psi (Real.exp A) + Real.exp A) * 1), fun u hu => ?_⟩
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,Mellin.err,abs_mul,abs_of_pos (Real.exp_pos _)]
  have h := Real.exp_le_exp.mpr hu.2
  have e : Real.exp (-(1/2)*u) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith [hu.1])
  have hh : |Chebyshev.psi (Real.exp u) - Real.exp u| ≤ Chebyshev.psi (Real.exp A) + Real.exp A := by
    simpa only [abs_of_nonneg (Chebyshev.psi_nonneg _),abs_of_pos (Real.exp_pos _)] using
      (abs_sub _ _).trans (add_le_add (show |Chebyshev.psi (Real.exp u)| ≤ Chebyshev.psi (Real.exp A)
        by rw [abs_of_nonneg (Chebyshev.psi_nonneg _)]; exact Chebyshev.psi_mono h)
        (show |Real.exp u| ≤ Real.exp A by rwa [abs_of_pos (Real.exp_pos _)]))
  gcongr

private lemma Hlim (x : ℝ) (hn : ∀ z : ℂ, 0 < z.re → R (z + ((1/2:ℝ):ℂ)) ≠ 0) :
    Tendsto (fun d : ℝ => (d:ℂ) * H (d + I*x + ((1/2:ℝ):ℂ))) (𝓝[>] 0)
      (𝓝 (res 1 ((1/2:ℂ)+x*I))) := by
  let p := (1/2:ℂ)+x*I
  have pr : p.re = 1/2 := by simp [p]
  have h1 : p ≠ 1 := by intro h; norm_num [h] at pr
  have hd : Tendsto (fun d : ℝ => (d:ℂ)) (𝓝[>] 0) (𝓝 0) := by
    simpa using (Complex.continuous_ofReal.tendsto 0).mono_left
      (nhdsWithin_le_nhds (s := Ioi 0))
  have hp : Tendsto (fun d : ℝ => (d:ℂ)+p) (𝓝[>] 0) (𝓝 p) := by
    simpa using hd.add_const p
  have hp' : Tendsto (fun d : ℝ => (d:ℂ)+p) (𝓝[>] 0) (𝓝[≠] p) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨hp,?_⟩
    filter_upwards [self_mem_nhdsWithin] with d (h : 0 < d)
    simp [h.ne']
  have ht := (residues one_pos p).comp hp'
  have hl := hd.mul (tendsto_const_nhds (x := (1:ℂ)) |>.div (hp.sub_const 1) (sub_ne_zero.mpr h1))
  rw [zero_mul] at hl
  have h := ht.sub hl
  rw [sub_zero] at h
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin, hp.eventually (eventually_ne_nhds h1)] with d (hd : 0 < d) h1'
  have eq : (d:ℂ)+I*x+((1/2:ℝ):ℂ) = d+p := by unfold p; push_cast; ring
  have h0 : (d:ℂ)+p ≠ 0 := fun e => by
    have := congrArg re e
    simp [pr] at this
    linarith
  have nz := hn (d + I*x) (by simp [hd])
  rw [eq,Regular.prod h1'] at nz
  rw [eq,H_alt h1' h0 (right_ne_zero_of_mul nz)]
  simp [mul_sub]

private lemma rZero : res 1 (1/2) = 0 := by
  have h1 : (1/2:ℂ) ≠ 1 := by norm_num
  have hr := regular (1/2) (by norm_num)
  push_cast at hr
  rw [Regular.prod h1] at hr
  have hn := (Arche.Lessons.ExplicitFormula.Symmetry.zAnalytic h1).analyticOrderAt_eq_zero.mpr
    (right_ne_zero_of_mul hr)
  simp [one_div] at hn
  simp [res,ord,analyticOrderNatAt,hn]

theorem certificate (K c : ℝ) (hc : c = 1 ∨ c = -1)
    (hg : ∀ᶠ u in atTop, 0 ≤ K + c * Mellin.err (1/2) u) :
    Mean.Data (fun u => K + c * Mellin.err (1/2) u)
      (fun x => if x = 0 then (K:ℂ) else -(c:ℂ) * (ord ((1/2:ℂ)+x*I) : ℂ) / ((1/2:ℂ)+x*I)) := by
  have ht := Bridge.transform (by norm_num : (0:ℝ) < 1/2) (by norm_num) K c
    (by rcases hc with rfl|rfl <;> norm_num) hg
  refine ⟨bounded K c,eventually_atTop.mp hg,fun d hd x => (ht (d+I*x) (by simp [hd])).1,
    fun x => ?_⟩
  have hl : Tendsto (fun d : ℝ => (d:ℂ) * ((K:ℂ)/(d+I*x))) (𝓝[>] 0)
      (𝓝 (if x = 0 then (K:ℂ) else 0)) := by
    by_cases hx : x = 0
    · subst x
      rw [ite_eq_left rfl]
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with d (hd : 0 < d)
      have hd' : (d:ℂ) ≠ 0 := by exact_mod_cast hd.ne'
      simp
      field_simp
    · rw [ite_eq_right hx]
      have hd : Tendsto (fun d : ℝ => (d:ℂ)) (𝓝[>] 0) (𝓝 0) := by
        simpa using (Complex.continuous_ofReal.tendsto 0).mono_left
          (nhdsWithin_le_nhds (s := Ioi 0))
      simpa using hd.mul ((tendsto_const_nhds (x := (K:ℂ))).div (hd.add_const (I*x))
        (by simp [hx]))
  have h := hl.add ((Hlim x (fun z hz => (ht z hz).2.2)).const_mul (c:ℂ))
  have he : (if x = 0 then (K:ℂ) else 0) + c * res 1 ((1/2:ℂ)+x*I) =
      if x = 0 then (K:ℂ) else -(c:ℂ) * (ord ((1/2:ℂ)+x*I) : ℂ) / ((1/2:ℂ)+x*I) := by
    by_cases hx : x = 0
    · simp [hx,rZero,-one_div]
    · have pr : ((1/2:ℂ)+x*I).re = 1/2 := by simp
      have h1 : (1/2:ℂ)+x*I ≠ 1 := by intro e; norm_num [e] at pr
      have h0 : (1/2:ℂ)+x*I ≠ 0 := by intro e; norm_num [e] at pr
      simp [hx,res,h1,h0,-one_div]
      ring
  rw [he] at h
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with d (hd : 0 < d)
  change _ = (d:ℂ) * laplace (fun u => K + c * Mellin.err (1/2) u) (d + I*x)
  rw [(ht (d+I*x) (by simp [hd])).2.1]
  ring

end
end Arche.Lessons.Astra.NtOscillation1.Boundary
