import Arche.Lessons.Astra.PhysForce1.Energy

open Real Set
namespace Arche.Lessons.Astra.ClaimsDevPhysForceTurningJustEnough1.Motion
open Arche.Lessons.Astra.PhysForce1

private lemma unique {I : Set ℝ} (hi : Convex ℝ I) {F : ℝ × ℝ → ℝ × ℝ}
    (hf : LocallyLipschitz F) {x y : ℝ → ℝ × ℝ}
    (dx : ∀ t ∈ I, HasDerivWithinAt x (F (x t)) I t)
    (dy : ∀ t ∈ I, HasDerivWithinAt y (F (y t)) I t)
    {s t : ℝ} (hs : s ∈ I) (ht : t ∈ I) (he : x s = y s) : x t = y t := by
  have sub := hi.ordConnected.uIcc_subset hs ht
  have cx : ContinuousOn x (uIcc s t) := fun a ha =>
    ((dx a (sub ha)).continuousWithinAt).mono sub
  have cy : ContinuousOn y (uIcc s t) := fun a ha =>
    ((dy a (sub ha)).continuousWithinAt).mono sub
  let S := x '' (uIcc s t) ∪ y '' (uIcc s t)
  have co : IsCompact S := (isCompact_uIcc.image_of_continuousOn cx).union
    (isCompact_uIcc.image_of_continuousOn cy)
  obtain ⟨K,hK⟩ := hf.locallyLipschitzOn.exists_lipschitzOnWith_of_compact co
  rcases le_total s t with h|h
  · unfold S at hK
    rw [uIcc_of_le h] at *
    exact ODE_solution_unique_of_mem_Icc_right (v := fun _ => F) (s := fun _ => _)
      (fun _ _ => hK) cx
      (fun a ha => ((dx a (sub (Ico_subset_Icc_self ha))).mono sub).mono_of_mem_nhdsWithin
        (Icc_mem_nhdsGE_of_mem ha))
      (fun a ha => Or.inl (mem_image_of_mem _ (Ico_subset_Icc_self ha))) cy
      (fun a ha => ((dy a (sub (Ico_subset_Icc_self ha))).mono sub).mono_of_mem_nhdsWithin
        (Icc_mem_nhdsGE_of_mem ha))
      (fun a ha => Or.inr (mem_image_of_mem _ (Ico_subset_Icc_self ha))) he (right_mem_Icc.mpr h)
  · unfold S at hK
    rw [uIcc_of_ge h] at *
    exact ODE_solution_unique_of_mem_Icc_left (v := fun _ => F) (s := fun _ => _)
      (fun _ _ => hK) cx
      (fun a ha => ((dx a (sub (Ioc_subset_Icc_self ha))).mono sub).mono_of_mem_nhdsWithin
        (Icc_mem_nhdsLE_of_mem ha))
      (fun a ha => Or.inl (mem_image_of_mem _ (Ioc_subset_Icc_self ha))) cy
      (fun a ha => ((dy a (sub (Ioc_subset_Icc_self ha))).mono sub).mono_of_mem_nhdsWithin
        (Icc_mem_nhdsLE_of_mem ha))
      (fun a ha => Or.inr (mem_image_of_mem _ (Ioc_subset_Icc_self ha))) he (left_mem_Icc.mpr h)

theorem m1 (x v : ℝ → ℝ) (dx : ∀ t, HasDerivAt x (v t) t)
    (dv : ∀ t, HasDerivAt v (-2 * x t) t) (x0 : x 0 = 1) (v0 : v 0 = -4) :
    (∀ t, |x t| ≤ 3) ∧ (∃ t, x t = 3) ∧ (∃ t, x t = -3) := by
  let a := arccos (1/3)
  let w := √2
  let p := fun t => w*t+a
  let y := fun t => 3*cos (p t)
  let u := fun t => -3*w*sin (p t)
  have hw : 0 < w := by unfold w; positivity
  have sq : w^2 = 2 := Real.sq_sqrt (by norm_num)
  have h : sin a = 2*w/3 := by
    unfold a
    rw [sin_arccos, Real.sqrt_eq_iff_eq_sq (by norm_num) (by positivity)]
    nlinarith
  have dp (t : ℝ) : HasDerivAt p w t := by
    simpa only [mul_one] using (((hasDerivAt_id' t).const_mul w).add_const a)
  have dy (t : ℝ) : HasDerivAt y (u t) t := by
    exact ((dp t).cos.const_mul 3).congr_deriv (by unfold u; ring)
  have du (t : ℝ) : HasDerivAt u (-2 * y t) t := by
    apply ((dp t).sin.const_mul (-3*w)).congr_deriv
    unfold y
    linear_combination -3*cos (p t)*sq
  let F := fun b : ℝ × ℝ => (b.2,-2*b.1)
  have lf : LocallyLipschitz F := (show ContDiff ℝ 1 F by unfold F; fun_prop).locallyLipschitz
  have he : (x 0,v 0) = (y 0,u 0) := by
    simp [y,u,p,x0,v0,h,show cos a = 1/3 from cos_arccos (by norm_num) (by norm_num)]
    nlinarith
  have e (t : ℝ) : x t = y t := congrArg Prod.fst (unique convex_univ lf
    (x := fun t => (x t,v t)) (y := fun t => (y t,u t))
    (fun t _ => ((dx t).prodMk (dv t)).hasDerivWithinAt)
    (fun t _ => ((dy t).prodMk (du t)).hasDerivWithinAt)
    (mem_univ 0) (mem_univ t) he)
  refine ⟨fun t => ?_, ⟨-a/w, ?_⟩, ⟨(π-a)/w, ?_⟩⟩
  · rw [e]
    unfold y
    rw [abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 3)]
    linarith [abs_cos_le_one (p t)]
  · rw [e]
    simp [y,p,mul_div_cancel₀ _ hw.ne']
  · rw [e]
    simp [y,p,mul_div_cancel₀ _ hw.ne']

theorem m2 {m s : ℝ} (hm : m ≠ 0) {F : ℝ → ℝ} (hf : LocallyLipschitz F)
    (x v a : ℝ → ℝ) (dx : ∀ t, HasDerivAt x (v t) t)
    (dv : ∀ t, HasDerivAt v (a t) t) (law : ∀ t, m * a t = F (x t))
    (rest : v s = 0) (t : ℝ) : x (s+t) = x (s-t) := by
  let G := fun p : ℝ × ℝ => (p.2,F p.1 / m)
  have c : LocallyLipschitz (fun w : ℝ => w/m) :=
    (show ContDiff ℝ 1 (fun w : ℝ => w/m) by fun_prop).locallyLipschitz
  have lf : LocallyLipschitz G :=
    (show ContDiff ℝ 1 (@Prod.snd ℝ ℝ) by fun_prop).locallyLipschitz.prodMk
      (c.comp (hf.comp (show ContDiff ℝ 1 (@Prod.fst ℝ ℝ) by fun_prop).locallyLipschitz))
  have acc (r : ℝ) : F (x r) / m = a r := by rw [← law, mul_div_cancel_left₀ _ hm]
  apply congrArg Prod.fst (unique convex_univ lf
    (x := fun r => (x (s+r),v (s+r))) (y := fun r => (x (s-r),-v (s-r)))
    _ _ (mem_univ 0) (mem_univ t) (by simp [rest]))
  · intro r _
    have p := (hasDerivAt_id' r).const_add s
    simpa [G,acc,Function.comp_def] using
      (((dx (s+r)).comp r p).prodMk ((dv (s+r)).comp r p)).hasDerivWithinAt (s := univ)
  · intro r _
    have p := (hasDerivAt_id' r).const_sub s
    simpa [G,acc,Function.comp_def] using
      (((dx (s-r)).comp r p).prodMk ((dv (s-r)).comp r p).neg).hasDerivWithinAt (s := univ)

theorem m7 {I : Set ℝ} (hi : Convex ℝ I) {V : ℝ → ℝ} (cv : ContDiff ℝ 2 V)
    {b s : ℝ} (hb : deriv V b = 0) (x v : ℝ → ℝ)
    (dx : ∀ t ∈ I, HasDerivWithinAt x (v t) I t)
    (dv : ∀ t ∈ I, HasDerivWithinAt v (-deriv V (x t)) I t)
    (hs : s ∈ I) (energy : 1/2 * v s^2 + V (x s) = V b) (ne : x s ≠ b)
    (t : ℝ) (ht : t ∈ I) : x t ≠ b := by
  intro e
  have h := Energy.conserved hi (by norm_num : (0:ℝ) < 1) dx
    (D := deriv V) (fun r hr => by simpa using dv r hr) (mapsTo_univ _ _)
    (fun r _ => ((cv.differentiable (by decide)) r).hasDerivAt.hasDerivWithinAt) hs ht
  rw [energy,e] at h
  have rest : v t = 0 := by nlinarith
  let F := fun p : ℝ × ℝ => (p.2,-deriv V p.1)
  have cf : ContDiff ℝ 1 F := by
    have d : ContDiff ℝ 1 (deriv V) := cv.deriv'
    unfold F
    fun_prop
  apply ne
  exact congrArg Prod.fst (unique hi cf.locallyLipschitz
    (x := fun r => (x r,v r)) (y := fun _ => (b,0))
    (fun r hr => (dx r hr).prodMk (dv r hr))
    (fun r _ => by simpa [F,hb,Prod.mk_zero_zero] using hasDerivWithinAt_const r I (b,(0 : ℝ)))
    ht hs (by simp [e,rest]))

end Arche.Lessons.Astra.ClaimsDevPhysForceTurningJustEnough1.Motion
