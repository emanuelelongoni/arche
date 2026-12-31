import Arche.Lessons.Astra.GeoEight1.Holomorphic
import Arche.Lessons.Astra.GeoEight1.Upper

noncomputable section
open Set MeasureTheory Complex
set_option maxHeartbeats 900000
namespace Arche.Lessons.Astra.GeoEight1.Double
open Paths Deform

variable {ε : ℂ} {ρ : ℂ → ℂ} {C D : ℝ}

def L (ε : ℂ) (ρ : ℂ → ℂ) (s t : ℝ) :=
  Phi ε ρ (ray t) * exp (-(Real.pi:ℂ)*s*t)

lemma bend (d : Data ε ρ C)
    (extra : ∀ z : ℂ, 1 ≤ z.im →
      ‖Phi ε ρ z‖ ≤ D * (1+‖z‖^2) * Real.exp (2*Real.pi*z.im))
    (b s : ℝ) (hb : |b| ≤ 1) (hs : 2 < s) :
    IntegrableOn (L ε ρ s) (Ioi 0) ∧
    IntegrableOn (fun t => I * integrand ε ρ b s (ray t)) T ∧
    piece ε ρ b s + (∫ t in T, I * integrand ε ρ b s (ray t)) =
      I * exp (Real.pi * I * s * b) * ∫ t in Ioi 0, L ε ρ s t := by
  obtain ⟨G,hG⟩ := primitive (analytic d b s)
  obtain ⟨i,j,e⟩ := Upper.shift d extra b s hb hs G hG
  let p : ℝ → ℂ := fun t => b + ray t
  have hp : MapsTo p U (cap b) := by
    intro t ht
    rw [member b (by simpa [p,ray] using ht.1 : 0 < (p t).im)]
    simp [p,ray,normSq_apply]
    nlinarith [ht.1,ht.2]
  have cp : Continuous p := by unfold p ray; fun_prop
  have cq : Continuous (seg b) := by unfold seg; fun_prop
  have ip := pathInt d b s (by linarith) p (fun _ => I) hp cp.continuousOn continuousOn_const
  have iq := pathInt d b s (by linarith) (seg b) (fun _ => I-b) (segment b hb)
    cq.continuousOn continuousOn_const
  have ep := compare hG (small d b s (by linarith)) p (seg b) (fun _ => I) (fun _ => I-b)
    hp (segment b hb) (by simpa [p,ray] using cp.continuousWithinAt (x := 0) (s := Ioi 0) |>.tendsto)
    (by simpa [seg] using cq.continuousWithinAt (x := 0) (s := Ioi 0) |>.tendsto)
    (fun t _ => by
      simpa [p,ray] using (((hasDerivAt_id' (t:ℂ)).const_mul I).const_add (b:ℂ)).comp_ofReal)
    (fun t _ => derivSeg b t) ip iq
  have un : U ∪ T = Ioi 0 := Ioc_union_Ioi_eq_Ioi zero_le_one
  have eq : (fun t => I * integrand ε ρ b s (p t)) =
      fun t => I * exp (Real.pi * I * s * b) * L ε ρ s t := by
    funext t
    simp only [p,integrand,add_sub_cancel_left,Paths.ker,L,ray]
    rw [show (Real.pi:ℂ)*I*s*(b+I*t) = Real.pi*I*s*b + -(Real.pi:ℂ)*s*t by
          linear_combination (Real.pi:ℂ)*s*t*I_sq, exp_add]
    ring
  have ia := ip.union i
  rw [un,eq] at ia
  refine ⟨?_,j,?_⟩
  · have nz : I * exp (Real.pi * I * s * b) ≠ 0 := mul_ne_zero I_ne_zero (exp_ne_zero _)
    simpa only [IntegrableOn,← mul_assoc,inv_mul_cancel₀ nz,one_mul] using ia.const_mul (I * exp (Real.pi * I * s * b))⁻¹
  rw [← integral_const_mul,← eq,← un,setIntegral_union (by
    exact disjoint_left.mpr fun t ht ht' => not_lt.mpr ht.2 ht') (show MeasurableSet T from measurableSet_Ioi) ip i]
  rw [show p 1 = b+I by simp [p,ray],show seg b 1 = I by simp [seg]] at ep
  unfold piece weight
  simp only [integrand,← mul_assoc,p] at ep e ⊢
  linear_combination -ep - e


lemma trig (s : ℂ) :
    exp (Real.pi*I*s*(-1)) + exp (Real.pi*I*s*1) - 2 =
      -4 * sin (Real.pi*s/2)^2 := by
  have e := cos_two_mul (Real.pi*s/2)
  rw [show 2*((Real.pi:ℂ)*s/2) = Real.pi*s by ring,Complex.cos] at e
  rw [show (Real.pi:ℂ)*I*s*(-1) = -(Real.pi*s)*I by ring,
      show (Real.pi:ℂ)*I*s*1 = Real.pi*s*I by ring]
  linear_combination 2*e + 4*(sin_sq_add_cos_sq (Real.pi*s/2))


theorem certificate (d : Data ε ρ C) :
    DifferentiableOn ℂ (h ε ρ) {s | -1 < s.re} ∧
    (∀ x, function ε ρ x = h ε ρ (sq x)) ∧
    (∀ D : ℝ, (∀ z : ℂ, 1 ≤ z.im →
      ‖Phi ε ρ z‖ ≤ D * (1+‖z‖^2) * Real.exp (2*Real.pi*z.im)) →
      ∀ s : ℝ, 2 < s → IntegrableOn (L ε ρ s) (Ioi 0) ∧
      h ε ρ s = 4 * sin (Real.pi*(s:ℂ)/2)^2 * ∫ t in Ioi 0, L ε ρ s t) := by
  refine ⟨Holomorphic.analytic d,fun _ => rfl,?_⟩
  intro D extra s hs
  obtain ⟨i,a,ea⟩ := bend d extra (-1) s (by norm_num) hs
  obtain ⟨_,b,eb⟩ := bend d extra 1 s (by norm_num) hs
  obtain ⟨_,c,ec⟩ := bend d extra 0 s (by norm_num) hs
  refine ⟨i,?_⟩
  let f := fun (r t : ℝ) => I * integrand ε ρ r s (ray t)
  have tailEq : (∫ t in T, f (-1) t) + (∫ t in T, f 1 t) -
      2 * (∫ t in T, f 0 t) = 2 * last ρ s := by
    have ab : IntegrableOn (fun t => I * integrand ε ρ (-1) s (ray t) + I * integrand ε ρ 1 s (ray t)) T := a.add b
    unfold last f
    rw [← integral_add a b, ← integral_const_mul, ← integral_sub ab (c.const_mul 2),
      ← integral_const_mul]
    apply setIntegral_congr_fun (show MeasurableSet T from measurableSet_Ioi)
    intro t ht
    have rt : ray t ∈ H := by simpa [ray,H] using (zero_lt_one.trans (show 1 < t from ht))
    simp only [integrand,ofReal_neg,ofReal_one,ofReal_zero,sub_zero,sub_neg_eq_add,tail]
    linear_combination I * Paths.ker s (ray t) * d.diff _ rt
  unfold h
  unfold f at tailEq
  simp only [ofReal_neg,ofReal_one,ofReal_zero,mul_zero,exp_zero] at ea eb ec
  let J := ∫ t in Ioi 0, L ε ρ s t
  have E : piece ε ρ (-1) s + piece ε ρ 1 s - 2*piece ε ρ 0 s + 2*last ρ s =
      I * (-4 * sin (Real.pi*(s:ℂ)/2)^2) * J := by
    rw [← trig]
    unfold J
    linear_combination ea + eb - 2*ec - tailEq
  rw [E,← mul_assoc,← mul_assoc,I_mul_I]
  unfold J
  ring

end Arche.Lessons.Astra.GeoEight1.Double
