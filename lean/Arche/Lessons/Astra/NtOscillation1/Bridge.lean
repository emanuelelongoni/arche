import Arche.Lessons.Astra.NtOscillation1.Mellin

import Arche.Lessons.Astra.NtOscillation1.Regular
namespace Arche.Lessons.Astra.NtOscillation1.Bridge
open Regular Landau MeasureTheory Set Filter Topology Complex

set_option maxHeartbeats 300000 in
lemma transform {a : ℝ} (ha : 0 < a) (ha1 : a < 1) (K c : ℝ) (hc : c ≠ 0)
    (hg : ∀ᶠ u in atTop, 0 ≤ K + c * Mellin.err a u) :
    ∀ z : ℂ, 0 < z.re →
      IntegrableOn (kernel (fun u => K + c * Mellin.err a u) z) (Ici 0) ∧
      laplace (fun u => K + c * Mellin.err a u) z = (K:ℂ)/z + (c:ℂ) * H (z+a) ∧ R (z+a) ≠ 0 := by
  let g := fun u => K + c * Mellin.err a u
  let J := fun z : ℂ => (K:ℂ)/z + (c:ℂ) * H (z+a)
  have he (z : ℂ) (hz : 1-a < z.re) := eqH (s := z+a) (by simp; linarith)
  have init (z : ℂ) (hz : 1-a < z.re) :
      IntegrableOn (kernel g z) (Ici 0) ∧ laplace g z = J z := by
    have hn : (-z).re < 0 := by rw [neg_re]; linarith
    obtain ⟨hi,ht⟩ := Mellin.transform hz
    have hx : IntegrableOn (fun u : ℝ => exp (-z*u)) (Ici 0) := by
      rw [IntegrableOn, Measure.restrict_congr_set Ioi_ae_eq_Ici.symm]
      exact integrableOn_exp_mul_complex_Ioi hn 0
    have eq : kernel g z = fun u : ℝ => (K:ℂ) * exp (-z*u) + (c:ℂ) * kernel (Mellin.err a) z u := by
      funext u
      simp only [kernel,g,ofReal_add,ofReal_mul,add_mul,mul_assoc]
    unfold laplace J
    rw [eq, integral_add (hx.const_mul _) (hi.const_mul _), integral_const_mul,
      integral_const_mul, integral_Ici_eq_integral_Ioi, integral_exp_mul_complex_Ioi hn,
      ofReal_zero, mul_zero, exp_zero, neg_div_neg_eq, he z hz, ← ht]
    exact ⟨(hx.const_mul _).add (hi.const_mul _), by unfold laplace; ring⟩
  let P := {z : ℂ | 0 < z.re}
  have nz : ∀ z ∈ P, z ≠ 0 := by
    rintro _ h rfl
    exact lt_irrefl (0:ℝ) h
  have dk : DifferentiableOn ℂ (fun z : ℂ => (K:ℂ)/z) P :=
    (differentiableOn_const _).div differentiableOn_id nz
  have ho : IsOpen P := isOpen_lt continuous_const continuous_re
  let U := P ∩ {z : ℂ | R (z+a) ≠ 0}
  have hou : IsOpen U := by
    have hr : Continuous R := continuous_iff_continuousAt.mpr fun z => (ra z trivial).continuousAt
    exact ho.inter (isOpen_ne_fun (hr.comp (continuous_id.add continuous_const)) continuous_const)
  have hu (x : ℝ) (hx : 0 < x) : (x:ℂ) ∈ U := by
    exact ⟨hx,by simpa using regular (x+a) (by linarith)⟩
  have hJ : DifferentiableOn ℂ J U := by
    have hh : DifferentiableOn ℂ (fun z => H (z+a)) U := by
      intro z hz
      have hp : 0 < z.re := hz.1
      have hn : R (z+a) ≠ 0 := hz.2
      have hn' : z+a ≠ 0 := by
        intro h
        have := congrArg Complex.re h
        simp at this
        linarith
      have hr := ra (z+a) trivial
      have hd := hr.deriv.differentiableAt
      have hd' := hr.differentiableAt
      apply DifferentiableAt.differentiableWithinAt
      unfold H
      fun_prop
    have hh₁ : DifferentiableOn ℂ (fun z : ℂ => (K:ℂ)/z) U := dk.mono inter_subset_left
    have hh₂ : DifferentiableOn ℂ (fun z : ℂ => (c:ℂ)) U := differentiableOn_const _
    exact hh₁.add (hh₂.mul hh)
  obtain ⟨hi,dl⟩ := Landau.certificate (σ₀ := 0) (σ₁ := 1-a) g hg (fun z hz => (init z hz).1)
    hou hu hJ (fun x hx => (init x hx).2.symm)
  have hc' : (c:ℂ) ≠ 0 := by exact_mod_cast hc
  let F := fun z => (laplace g z - (K:ℂ)/z) / (c:ℂ)
  have hF : DifferentiableOn ℂ F P :=
    (dl.sub dk).div (differentiableOn_const _) (fun _ _ => hc')
  have hE (z : ℂ) (hz : 1-a < z.re) : F z = H (z+a) := by
    unfold F
    rw [(init z hz).2]
    unfold J
    rw [add_sub_cancel_left, mul_div_cancel_left₀ _ hc']
  have hP : P ⊆ U := by
    intro z hz
    exact ⟨hz,exclude ha1 F hF hE (by simpa using (show 0 < z.re from hz) :
      a < (z+a).re)⟩
  have eq := (dl.analyticOnNhd ho).eqOn_of_preconnected_of_eventuallyEq
    ((hJ.mono hP).analyticOnNhd ho) (convex_halfSpace_re_gt 0).isPreconnected
    (show (2:ℂ) ∈ P by change 0 < (2:ℂ).re; norm_num) (by
      filter_upwards [(isOpen_lt continuous_const continuous_re).mem_nhds
        (show (2:ℂ) ∈ {s : ℂ | 1-a < s.re} by simp; linarith)] with z hz
      exact (init z hz).2)
  exact fun z hz => ⟨hi z hz, eq hz, (hP hz).2⟩

end Arche.Lessons.Astra.NtOscillation1.Bridge
