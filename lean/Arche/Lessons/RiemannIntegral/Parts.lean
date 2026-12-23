import Mathlib
open Set Filter intervalIntegral
open scoped Topology
namespace Arche.Lessons.RiemannIntegral.Parts
variable {a b : ℝ}

def SmoothPair (u p : ℝ → ℝ) (a b : ℝ) :=
  ContinuousOn p (uIcc a b) ∧ ∀ t ∈ uIcc a b, HasDerivWithinAt u (p t) (uIcc a b) t

/-- ana.integral.parts.proof (a). -/
theorem parts {u p v q : ℝ → ℝ} (hu : SmoothPair u p a b) (hv : SmoothPair v q a b) :
    (∫ t in a..b, u t * q t) = u b * v b - u a * v a - ∫ t in a..b, p t * v t := by
  have cu : ContinuousOn u (uIcc a b) := fun t ht => (hu.2 t ht).continuousWithinAt
  have cv : ContinuousOn v (uIcc a b) := fun t ht => (hv.2 t ht).continuousWithinAt
  have i := (hu.1.mul cv).intervalIntegrable (μ := MeasureTheory.volume)
  have j := (cu.mul hv.1).intervalIntegrable (μ := MeasureTheory.volume)
  have h := integral_eq_sub_of_hasDeriv_right (cu.mul cv) (fun t ht =>
    (((hu.2 t (mem_Icc_of_Ioo ht)).mul (hv.2 t (mem_Icc_of_Ioo ht))).hasDerivAt
      (Icc_mem_nhds ht.1 ht.2)).hasDerivWithinAt) (i.add j)
  rw [integral_add (f := fun t => p t * v t) (g := fun t => u t * q t) i j] at h
  exact eq_sub_of_add_eq' h

/-- ana.integral.parts.proof (b). Extend only the restriction to the compact image. -/
theorem subst {g p f : ℝ → ℝ} (hg : SmoothPair g p a b)
    (hf : ContinuousOn f (g '' uIcc a b)) :
    (∫ t in a..b, f (g t) * p t) = ∫ y in g a..g b, f y := by
  have cg : ContinuousOn g (uIcc a b) := fun t ht => (hg.2 t ht).continuousWithinAt
  obtain ⟨k,hk⟩ := ContinuousMap.exists_restrict_eq (isCompact_uIcc.image_of_continuousOn cg).isClosed
    ⟨_, continuousOn_iff_continuous_domRestrict.mp hf⟩
  let F := fun x => ∫ t in (0:ℝ)..x, k t
  have d : ∀ y ∈ g '' uIcc a b, HasDerivAt F (f y) y := by
    intro y hy
    have e : k y = f y := DFunLike.congr_fun hk ⟨y,hy⟩
    rw [← e]
    exact (k.continuous.integral_hasStrictDerivAt 0 y).hasDerivAt
  have dc : ∀ t ∈ uIcc a b, HasDerivWithinAt (F ∘ g) (f (g t) * p t) (uIcc a b) t :=
    fun t ht => (d _ (mem_image_of_mem g ht)).comp_hasDerivWithinAt t (hg.2 t ht)
  have sub : uIcc (g a) (g b) ⊆ g '' uIcc a b :=
    intermediate_value_uIcc cg
  rw [integral_eq_sub_of_hasDeriv_right (f := F ∘ g)
    (fun t ht => (dc t ht).continuousWithinAt)
    (fun t ht => ((dc t (mem_Icc_of_Ioo ht)).hasDerivAt
      (Icc_mem_nhds ht.1 ht.2)).hasDerivWithinAt)
    (((hf.comp cg (mapsTo_image _ _)).mul hg.1).intervalIntegrable),
    integral_eq_sub_of_hasDerivAt (fun y hy => d y (sub hy)) (hf.mono sub).intervalIntegrable]
  rfl
/-- ana.integral.parts.proof, both rules with independent hypotheses. -/
theorem rules (a b : ℝ) :
    (∀ u p v q : ℝ → ℝ, SmoothPair u p a b → SmoothPair v q a b →
      (∫ t in a..b, u t * q t) = u b * v b - u a * v a - ∫ t in a..b, p t * v t) ∧
    (∀ g p f : ℝ → ℝ, SmoothPair g p a b → ContinuousOn f (g '' uIcc a b) →
      (∫ t in a..b, f (g t) * p t) = ∫ y in g a..g b, f y) :=
  ⟨fun _ _ _ _ hu hv => parts hu hv, fun _ _ _ hg hf => subst hg hf⟩

open Real
/-- x.ana.integral.mirror.solution -/
theorem mirror (s : ℝ) (hs : 0 ≤ s) :
    (∫ x in (0:ℝ)..π/2, sin x ^ s / (sin x ^ s + cos x ^ s)) = π/4 := by
  let r := π/2
  let f := fun x => sin x ^ s / (sin x ^ s + cos x ^ s)
  let g := fun x => cos x ^ s / (sin x ^ s + cos x ^ s)
  have hr : 0 < r := by unfold r; positivity
  have pos : ∀ x ∈ uIcc 0 r, sin x ^ s + cos x ^ s ≠ 0 := by
    rw [uIcc_of_le hr.le]
    intro x hx
    rcases hx.1.eq_or_lt with h|h
    · subst x
      exact ne_of_gt (add_pos_of_nonneg_of_pos (rpow_nonneg (by simp) _)
        (rpow_pos_of_pos (by simp) _))
    exact ne_of_gt (add_pos_of_pos_of_nonneg
      (rpow_pos_of_pos (sin_pos_of_pos_of_lt_pi h (by unfold r at hx; linarith [hx.2])) _)
      (rpow_nonneg (cos_nonneg_of_mem_Icc ⟨by linarith [hx.1,pi_pos],hx.2⟩) _))
  have cs := continuous_sin.continuousOn.rpow_const (s := uIcc 0 r) (fun _ _ => Or.inr hs)
  have cc := continuous_cos.continuousOn.rpow_const (s := uIcc 0 r) (fun _ _ => Or.inr hs)
  have cf : ContinuousOn f (uIcc 0 r) := cs.div (cs.add cc) pos
  have cg : ContinuousOn g (uIcc 0 r) := cc.div (cs.add cc) pos
  have ref : SmoothPair (fun x => r-x) (fun _ => -1) 0 r :=
    ⟨continuousOn_const, fun x _ => ((hasDerivAt_id' x).const_sub r).hasDerivWithinAt⟩
  have sub : (fun x => r-x) '' uIcc 0 r ⊆ uIcc 0 r := by
    rw [uIcc_of_le hr.le]
    rintro _ ⟨x,⟨h,k⟩,rfl⟩
    exact ⟨sub_nonneg.mpr k, sub_le_self _ h⟩
  have flip : (fun x => f (r-x) * (-1)) = fun x => -g x := by
    funext x
    simp [f,g,r,sin_pi_div_two_sub,cos_pi_div_two_sub,add_comm]
  have e := subst ref (cf.mono sub)
  change (∫ x in (0:ℝ)..r, f (r-x) * (-1)) = ∫ y in r-0..r-r, f y at e
  rw [flip, integral_neg, sub_zero, sub_self, integral_symm (a := 0) (b := r) (f := f), neg_inj] at e
  have sum : (∫ x in (0:ℝ)..r, f x + g x) = r := by
    calc
      _ = ∫ _ in (0:ℝ)..r, (1:ℝ) := integral_congr fun x hx => by
        unfold f g
        rw [← add_div, div_self (pos x hx)]
      _ = r := by simp
  rw [integral_add cf.intervalIntegrable cg.intervalIntegrable, e] at sum
  change (∫ x in (0:ℝ)..r, f x) = π/4
  unfold r at *
  linarith
end Arche.Lessons.RiemannIntegral.Parts
