import Arche.Lessons.Astra.ClaimsGluingSpaces1.Triads
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

noncomputable section

namespace Arche.Lessons.Astra.ClaimsGluingSpaces1.Torus

open Notes Triads Set Real Topology

def rot (x : ℝ) := Complex.exp (↑(2*π*x) * Complex.I)
def w := rot (1/3)

@[fun_prop] lemma cont_rot : Continuous rot := by unfold rot; fun_prop
@[simp] lemma norm_rot (x : ℝ) : ‖rot x‖ = 1 := Complex.norm_exp_ofReal_mul_I _
@[simp] lemma rot_zero : rot 0 = 1 := by simp [rot]
lemma rot_add (x y : ℝ) : rot (x+y) = rot x * rot y := by
  simp only [rot,mul_add,Complex.ofReal_add,add_mul,Complex.exp_add]

lemma cube (z : ℂ) : w * (w * (w*z)) = z := by
  unfold w
  rw [← mul_assoc,← mul_assoc,← rot_add,← rot_add,
    show (1:ℝ)/3+1/3+1/3=1 by norm_num]
  simp [rot, Complex.exp_two_pi_mul_I]

lemma im_ne : w.im ≠ 0 := by
  simp only [w,rot,Complex.exp_ofReal_mul_I_im]
  exact ne_of_gt (Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [Real.pi_pos]))

lemma sum_zero (z : ℂ) : z.re + (w*z).re + (w*(w*z)).re = 0 := by
  have hw : w ≠ 1 := by
    intro h
    exact im_ne (by rw [h,Complex.one_im])
  have h : z + w*z + w*(w*z) = 0 := by
    apply mul_left_cancel₀ (sub_ne_zero.mpr hw)
    rw [mul_zero,sub_mul,one_mul,mul_add,mul_add,cube]
    ring
  exact congrArg Complex.re h

def rho (z : ℂ) : ℝ := max (-z.re) (max (-(w*z).re) (-(w*(w*z)).re))

@[fun_prop] lemma cont_rho : Continuous rho := by unfold rho; fun_prop
@[simp] lemma rho_zero : rho 0 = 0 := by simp [rho]
lemma rho_turn (z : ℂ) : rho (w*z) = rho z := by
  unfold rho
  rw [cube,max_comm _ (-z.re),max_left_comm]

lemma unique (z v : ℂ) (ha : z.re = v.re) (hb : (w*z).re = (w*v).re) : z = v := by
  apply Complex.ext ha
  rw [Complex.mul_re,Complex.mul_re,ha] at hb
  exact mul_left_cancel₀ im_ne (by linarith)

lemma rho_pos {z : ℂ} (h : z ≠ 0) : 0 < rho z := by
  by_contra! hn
  simp only [rho,max_le_iff] at hn
  have hs := sum_zero z
  exact h (unique z 0 (by simp;linarith) (by rw [mul_zero,Complex.zero_re];linarith))

lemma rho_mul {a : ℝ} (ha : 0 ≤ a) (z : ℂ) : rho (a • z) = a * rho z := by
  simp only [rho, mul_smul_comm,Complex.smul_re,smul_eq_mul,mul_neg,
    mul_max_of_nonneg _ _ ha]

def radial (z : ℂ) := (rho z / ‖z‖) • z

lemma radial_norm (z : ℂ) : ‖radial z‖ = rho z := by
  by_cases h : z = 0
  · simp [h,radial]
  rw [radial,norm_smul,Real.norm_eq_abs,abs_of_pos (div_pos (rho_pos h) (norm_pos_iff.mpr h)),
    div_mul_cancel₀ _ (norm_ne_zero_iff.mpr h)]

lemma radial_mul {a : ℝ} (ha : 0 < a) (z : ℂ) : radial (a • z) = a • radial z := by
  rw [radial,radial,rho_mul ha.le,norm_smul, Real.norm_eq_abs,abs_of_pos ha,
    mul_div_mul_left _ _ ha.ne',smul_comm]

lemma radial_inv {z : ℂ} (h : z ≠ 0) : (‖radial z‖ / rho (radial z)) • radial z = z := by
  have hp := rho_pos h
  have hq := norm_pos_iff.mpr h
  rw [radial_norm,radial,rho_mul (div_pos hp hq).le,smul_smul,
    show rho z / (rho z / ‖z‖ * rho z) * (rho z / ‖z‖) = 1 by field_simp,one_smul]

lemma restore (z : ℂ) : (‖radial z‖ / rho (radial z)) • radial z = z := by
  by_cases h : z = 0
  · simp [h,radial]
  exact radial_inv h

lemma inj : Function.Injective radial := by
  intro z v h
  calc z = _ := (restore z).symm
       _ = v := by rw [h,restore]

lemma radial_surj (z : ℂ) : ∃ u, radial u = z := by
  by_cases h : z = 0
  · exact ⟨0,by simp [h,radial]⟩
  have hp := rho_pos h
  have hq := norm_pos_iff.mpr h
  refine ⟨(‖z‖/rho z) • z,?_⟩
  rw [radial_mul (div_pos hq hp),radial,smul_smul,div_mul_div_cancel₀ hp.ne',
    div_self hq.ne',one_smul]

@[fun_prop] lemma cont_radial : Continuous radial := by
  apply continuous_iff_continuousAt.mpr
  intro z
  by_cases h : z = 0
  · subst z
    rw [ContinuousAt,show radial 0 = 0 by simp [radial],tendsto_zero_iff_norm_tendsto_zero]
    simp only [radial_norm]
    simpa using (cont_rho.tendsto 0)
  exact (cont_rho.continuousAt.div continuousAt_id.norm (norm_ne_zero_iff.mpr h)).smul continuousAt_id

/-- Centred complex coordinates for barycentric triples. -/
def coord (t : T) : ℂ :=
  ⟨3*t.val.1-1,(w.re*(3*t.val.1-1)-(3*t.val.2.1-1))/w.im⟩

@[fun_prop] lemma cont_coord : Continuous coord := by
  rw [show coord = fun t => (↑(coord t).re : ℂ) + ↑(coord t).im * Complex.I from funext fun _ => (Complex.re_add_im _).symm]
  dsimp only [coord]; fun_prop

lemma coordA (t : T) : (coord t).re = 3*t.val.1-1 := rfl

lemma coordB (t : T) : (w*coord t).re = 3*t.val.2.1-1 := by
  rw [Complex.mul_re]
  dsimp [coord]
  have := im_ne
  field_simp
  ring

lemma coordC (t : T) : (w*(w*coord t)).re = 3*t.val.2.2-1 := by
  linarith [t.property.2.2.2,coordA t,coordB t,sum_zero (coord t)]

lemma coord_le (t : T) : rho (coord t) ≤ 1 := by
  simp only [rho,max_le_iff,coordA,coordB,coordC]
  obtain ⟨ha,hb,hc,_⟩ := t.property
  exact ⟨by linarith,by linarith,by linarith⟩

lemma coord_surj {z : ℂ} (hz : rho z ≤ 1) : ∃ t : T, coord t = z := by
  simp only [rho,max_le_iff] at hz
  let t : T := ⟨((z.re+1)/3,((w*z).re+1)/3,((w*(w*z)).re+1)/3),
    by dsimp; exact ⟨by linarith,by linarith,by linarith,by linarith [sum_zero z]⟩⟩
  exact ⟨t,unique _ _ (by rw [coordA];dsimp [t];ring) (by rw [coordB];dsimp [t];ring)⟩

lemma coord_inj : Function.Injective coord := by
  intro a b h
  have ha := coordA a
  have hb := coordB a
  have hc := coordC a
  rw [h] at ha hb hc
  apply Subtype.ext
  exact Prod.ext (by linarith [coordA b]) (Prod.ext (by linarith [coordB b]) (by linarith [coordC b]))

lemma coord_turn (a b : T) :
    coord b = w*coord a ↔ b.val = (a.val.2.1,a.val.2.2,a.val.1) := by
  constructor
  · intro h
    have ha := coordA b
    have hb := coordB b
    have hc := coordC b
    rw [h] at ha hb hc
    rw [cube] at hc
    exact Prod.ext (by dsimp;linarith [coordB a])
      (Prod.ext (by dsimp;linarith [coordC a]) (by dsimp;linarith [coordA a]))
  · intro h
    apply unique
    · rw [coordA,coordB,h]
    · rw [coordB,coordC,h]

lemma radial_turn (z : ℂ) : radial (w*z) = w*radial z := by
  have hw : ‖w‖ = 1 := norm_rot _
  rw [radial,radial,rho_turn,norm_mul,hw,one_mul,mul_smul_comm]

abbrev Disk := Metric.closedBall (0:ℂ) 1

def untwist (p : Prism) : C × Disk :=
  (e (3*p.1.val),⟨rot (-p.1.val) * radial (coord p.2),by
    simpa only [Metric.mem_closedBall,dist_zero_right,norm_mul,norm_rot,one_mul,radial_norm]
      using coord_le p.2⟩)

lemma inverse_rot (x : ℝ) (z : ℂ) : rot (-x) * (rot x * z) = z := by
  rw [← mul_assoc,← rot_add,neg_add_cancel,rot_zero,one_mul]

lemma onto : Function.Surjective untwist := by
  rintro ⟨x,⟨z,hz⟩⟩
  obtain ⟨m,hm,hm',hx⟩ := Notes.lift x 0
  obtain ⟨u,hu⟩ := radial_surj (rot (m/3) * z)
  have hle : rho u ≤ 1 := by
    rw [← radial_norm,hu,norm_mul,norm_rot,one_mul]
    simpa only [Metric.mem_closedBall,dist_zero_right] using hz
  obtain ⟨t,ht⟩ := coord_surj hle
  refine ⟨(⟨m/3,by constructor <;> linarith⟩,t),Prod.ext ?_ (Subtype.ext ?_)⟩
  · dsimp [untwist]
    rwa [show 3*(m/3)=m by ring]
  · dsimp [untwist]
    rw [ht,hu,inverse_rot]

lemma seam_eq (p q : Prism) (hp : p.1.val = 0) (hq : q.1.val = 1/3) :
    untwist p = untwist q ↔ Triads.seam p q := by
  have id1 : e (3 * (1/3)) = e 0 := by
    rw [show (3:ℝ) * (1/3) = 0+1 by norm_num, period]
  simp only [untwist,Prod.mk.injEq,Subtype.mk.injEq,hp,hq,neg_zero,rot_zero,
    one_mul,id1,mul_zero,true_and,Triads.seam,← coord_turn]
  constructor
  · intro h
    apply inj
    rw [radial_turn,h]
    unfold w
    rw [← mul_assoc,← rot_add,add_neg_cancel,rot_zero,one_mul]
  · intro h
    rw [h,radial_turn]
    exact (inverse_rot _ _).symm

lemma eq_iff (p q : Prism) : twist p q ↔ untwist p = untwist q := by
  constructor
  · intro h
    induction h with
    | rel p q h => exact (seam_eq p q h.1 h.2.1).mpr h
    | refl => rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih ih' => exact ih.trans ih'
  · intro h
    have ht : e (3*p.1.val) = e (3*q.1.val) := congrArg Prod.fst h
    have hp := p.1.property
    have hq := q.1.property
    simp only [mem_Icc] at hp hq
    rcases drift ht (by linarith) (by linarith) with k|k|k
    · exact .rel _ _ ((seam_eq p q (by linarith) (by linarith)).mp h)
    · have he : p.1.val = q.1.val := by linarith
      have hh := congrArg (fun t : C × Disk => t.2.val) h
      dsimp [untwist] at hh
      rw [he] at hh
      have hn : rot (-q.1.val) ≠ 0 := Complex.exp_ne_zero _
      have h2 := coord_inj (inj (mul_left_cancel₀ hn hh))
      rw [Prod.ext (Subtype.ext he) h2]
    · exact twist.symm (.rel _ _ ((seam_eq q p (by linarith) (by linarith)).mp h.symm))

theorem certificate :
    ∃ h : Quotient twist ≃ₜ Quotient unordered,
      (∀ p, h (Quotient.mk twist p) = tag (Triads.notes p)) ∧
      Nonempty (Quotient unordered ≃ₜ C × Disk) := by
  obtain ⟨h,hh⟩ := prism
  let f := Quotient.lift (s := twist) untwist (fun p q h => (eq_iff p q).mp h)
  have bij : Function.Bijective f := by
    constructor
    · rintro ⟨p⟩ ⟨q⟩ h
      exact Quotient.sound ((eq_iff p q).mpr h)
    · intro z
      obtain ⟨p,rfl⟩ := onto z
      exact ⟨Quotient.mk twist p,rfl⟩
  have hc : Continuous untwist := by unfold untwist; fun_prop
  have hf : Continuous (Equiv.ofBijective f bij) := hc.quotient_lift _
  exact ⟨h,hh,⟨h.symm.trans hf.homeoOfEquivCompactToT2⟩⟩

end Arche.Lessons.Astra.ClaimsGluingSpaces1.Torus
