import Mathlib

namespace Arche.Lessons.Astra.AnaStepsComputation2.Leapfrog

open Set
open scoped ContDiff
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private def D (g : ℝ × E → E) (z : ℝ × E) : E :=
  fderiv ℝ g z (1,0)

private lemma smoothD {g : ℝ × E → E} (hg : ContDiff ℝ ∞ g) :
    ContDiff ℝ ∞ (D g) := by
  unfold D
  have hc : ContDiff ℝ ∞ (fderiv ℝ g) := hg.fderiv_right le_rfl
  fun_prop

private lemma timeD {g : ℝ × E → E} (hg : ContDiff ℝ ∞ g) (t : ℝ) (x : E) :
    HasDerivAt (fun h => g (h,x)) (D g (t,x)) t := by
  exact ((hg.differentiable (by simp) (t,x)).hasFDerivAt.comp_hasDerivAt t
    ((hasDerivAt_id' t).prodMk (hasDerivAt_const t x)))

private lemma bound {g g' : ℝ → E} {C h : ℝ} (hh : 0 ≤ h)
    (d : ∀ s ∈ Icc 0 h, HasDerivAt g (g' s) s)
    (z : g 0 = 0) (b : ∀ s ∈ Icc 0 h, ‖g' s‖ ≤ C) :
    ∀ s ∈ Icc 0 h, ‖g s‖ ≤ C * h := by
  intro s hs
  have pos := (norm_nonneg _).trans (b 0 ⟨le_rfl,hh⟩)
  have he := norm_image_sub_le_of_norm_deriv_le_segment' (fun t ht =>
    (d t ht).hasDerivWithinAt) (fun t ht => b t ⟨ht.1,ht.2.le⟩) s hs
  rw [z, sub_zero, sub_zero] at he
  exact he.trans (mul_le_mul_of_nonneg_left hs.2 pos)

private def acc (v : E → E) (x : E) := fderiv ℝ v x (v x)

private lemma smoothAcc {v : E → E} (hv : ContDiff ℝ ∞ v) :
    ContDiff ℝ ∞ (acc v) := by
  have hc : ContDiff ℝ ∞ (fderiv ℝ v) := hv.fderiv_right le_rfl
  unfold acc
  fun_prop


private lemma order {v : E → E} {F : ℝ × E → E}
    (hv : ContDiff ℝ ∞ v) (hf : ContDiff ℝ ∞ F)
    (h₀ : ∀ x, F (0,x) = x) (h₁ : ∀ x, D F (0,x) = v x)
    (h₂ : ∀ x, D (D F) (0,x) = acc v x)
    {T : ℝ} (y : ℝ → E) (dy : ∀ t ∈ Icc 0 T, HasDerivAt y (v (y t)) t) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t h : ℝ, 0 ≤ t → 0 ≤ h → t+h ≤ T →
      ‖y (t+h) - F (h,y t)‖ ≤ C*h^3 := by
  have hc : ContinuousOn y (Icc 0 T) := fun t ht => (dy t ht).continuousAt.continuousWithinAt
  have hk := (isCompact_Icc (a := 0) (b := T)).image_of_continuousOn hc
  let J := fun x => fderiv ℝ (acc v) x (v x)
  have hj : Continuous J := by
    have hu : ContDiff ℝ ∞ (fderiv ℝ (acc v)) := (smoothAcc hv).fderiv_right le_rfl
    unfold J
    fun_prop
  obtain ⟨A,hA⟩ := hk.exists_bound_of_continuousOn hj.continuousOn
  obtain ⟨B,hB⟩ := ((isCompact_Icc (a := 0) (b := T)).prod hk).exists_bound_of_continuousOn
    (smoothD (smoothD (smoothD hf))).continuous.continuousOn
  refine ⟨|A| + |B|, by positivity, ?_⟩
  intro t h ht hh he
  have mem (s : ℝ) (hs : s ∈ Icc 0 h) : t+s ∈ Icc 0 T :=
    ⟨add_nonneg ht hs.1, by linarith [hs.2]⟩
  have sol (s : ℝ) (hs : s ∈ Icc 0 h) :
      HasDerivAt (fun r => y (t+r)) (v (y (t+s))) s :=
    HasDerivAt.comp_const_add t s (dy _ (mem s hs))
  have sol₂ (s : ℝ) (hs : s ∈ Icc 0 h) :
      HasDerivAt (fun r => v (y (t+r))) (acc v (y (t+s))) s :=
    (hv.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt s (sol s hs)
  have sol₃ (s : ℝ) (hs : s ∈ Icc 0 h) :
      HasDerivAt (fun r => acc v (y (t+r))) (J (y (t+s))) s :=
    ((smoothAcc hv).differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt s (sol s hs)
  have b₃ (s : ℝ) (hs : s ∈ Icc 0 h) :
      ‖J (y (t+s)) - D (D (D F)) (s,y t)‖ ≤ |A| + |B| := by
    refine (norm_sub_le _ _).trans (add_le_add
      ((hA _ ⟨_,mem s hs,rfl⟩).trans (le_abs_self _)) ((hB _ ?_).trans (le_abs_self _)))
    exact ⟨⟨hs.1,by linarith [hs.2]⟩, t, ⟨ht,by linarith⟩,rfl⟩
  have b₂ := bound hh (fun s hs => (sol₃ s hs).sub (timeD (smoothD (smoothD hf)) s (y t)))
    (by simp [h₂]) b₃
  have b₁ := bound hh (fun s hs => (sol₂ s hs).sub (timeD (smoothD hf) s (y t)))
    (by simp [h₁]) b₂
  have b₀ := bound hh (fun s hs => (sol s hs).sub (timeD hf s (y t)))
    (by simp [h₀]) b₁ h ⟨hh,le_rfl⟩
  simpa only [Pi.sub_apply, pow_succ, pow_zero, mul_one, one_mul, mul_assoc] using b₀

private lemma jets {g : ℝ × E → E} (hg : ContDiff ℝ ∞ g) (x : E) :
    let F := fun z : ℝ × E => z.2 + z.1 • g z
    D F (0,x) = g (0,x) ∧ D (D F) (0,x) = (2 : ℝ) • D g (0,x) := by
  intro F
  have hf : ContDiff ℝ ∞ F := by unfold F; fun_prop
  have eq (s : ℝ) : D F (s,x) = s • D g (s,x) + g (s,x) := by
    have h := ((hasDerivAt_id' s).smul (timeD hg s x)).const_add x
    simpa only [one_smul] using (timeD hf s x).unique h
  refine ⟨by simp [eq], ?_⟩
  have he := timeD (smoothD hf) 0 x
  simp_rw [eq] at he
  have h := ((hasDerivAt_id' (0 : ℝ)).smul (timeD (smoothD hg) 0 x)).add (timeD hg 0 x)
  simpa [two_smul] using he.unique h

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
variable (a : P → E) (b : E → P)

def field (x : E × P) := (a x.2, b x.1)

def step (h : ℝ) (x : E × P) : E × P :=
  let p' := x.2 + (h/2) • b x.1
  let q₁ := x.1 + h • a p'
  (q₁, p' + (h/2) • b q₁)

lemma undo (h : ℝ) (x : E × P) : step a b (-h) (step a b h x) = x := by
  simp [step, neg_div]

private def increment (z : ℝ × E × P) : E × P :=
  let u := a (z.2.2 + (z.1/2) • b z.2.1)
  (u, (1/2 : ℝ) • (b z.2.1 + b (z.2.1 + z.1 • u)))

private lemma step_eq (z : ℝ × E × P) :
    step a b z.1 z.2 = z.2 + z.1 • increment a b z := by
  ext <;> simp [step,increment, smul_add, smul_smul, div_eq_mul_inv, add_assoc]

private lemma match_acc (ha : ContDiff ℝ ∞ a) (hb : ContDiff ℝ ∞ b)
    (hg : ContDiff ℝ ∞ (increment a b)) (hv : ContDiff ℝ ∞ (field a b))
    (x : E × P) : (2 : ℝ) • D (increment a b) (0,x) = acc (field a b) x := by
  let q := x.1
  let p := x.2
  let u := fun h : ℝ => a (p + (h/2) • b q)
  have da := (ha.differentiable (by simp) p).hasFDerivAt
  have db := (hb.differentiable (by simp) q).hasFDerivAt
  have du : HasDerivAt u ((1/2 : ℝ) • fderiv ℝ a p (b q)) 0 := by
    have d := (((hasDerivAt_id' (0 : ℝ)).div_const 2).smul_const (b q)).const_add p
    have h := da.comp_hasDerivAt_of_eq 0 d (by simp)
    simpa [u,Function.comp_def] using h
  have dq : HasDerivAt (fun h => q + h • u h) (a p) 0 := by
    simpa [u] using (((hasDerivAt_id' (0 : ℝ)).smul du).const_add q)
  have dp := ((db.comp_hasDerivAt_of_eq 0 dq (by simp)).const_add (b q)).const_smul (1/2 : ℝ)
  have eg := (timeD hg 0 x).unique (du.prodMk dp)
  have pq := ((hasDerivAt_id' (0 : ℝ)).smul_const (a p)).const_add q
  have pp := ((hasDerivAt_id' (0 : ℝ)).smul_const (b q)).const_add p
  have path := pq.prodMk pp
  have ev := (hv.differentiable (by simp) x).hasFDerivAt.comp_hasDerivAt_of_eq
    0 path (by simp [q,p])
  have e := ev.unique ((da.comp_hasDerivAt_of_eq 0 pp (by simp)).prodMk
    (db.comp_hasDerivAt_of_eq 0 pq (by simp)))
  rw [eg]
  simpa [acc, field, p, q, Prod.smul_mk, smul_smul] using e.symm


/-- Leapfrog is reversible. On every exact trajectory over a compact time
interval the local error is bounded by C h³ with one C for all steps, hence
also for every grid h = T/N and t = k h, k < N. -/
theorem certificate (ha : ContDiff ℝ ∞ a) (hb : ContDiff ℝ ∞ b) :
    (∀ h x, step a b (-h) (step a b h x) = x) ∧
    ∀ (T : ℝ) (q : ℝ → E) (p : ℝ → P),
      (∀ t ∈ Icc 0 T, HasDerivAt q (a (p t)) t) →
      (∀ t ∈ Icc 0 T, HasDerivAt p (b (q t)) t) →
      ∃ C : ℝ, 0 ≤ C ∧ ∀ t h : ℝ, 0 ≤ t → 0 ≤ h → t+h ≤ T →
        ‖(q (t+h), p (t+h)) - step a b h (q t,p t)‖ ≤ C*h^3 := by
  refine ⟨undo a b, ?_⟩
  intro T q p dq dp
  have hv : ContDiff ℝ ∞ (field a b) := by unfold field; fun_prop
  have hg : ContDiff ℝ ∞ (increment a b) := by unfold increment; fun_prop
  let F := fun z : ℝ × E × P => z.2 + z.1 • increment a b z
  have hf : ContDiff ℝ ∞ F := by unfold F; fun_prop
  have h₀ (x : E × P) : F (0,x) = x := by simp [F]
  have h₁ (x : E × P) : D F (0,x) = field a b x := by
    refine (jets hg x).1.trans ?_
    simp [increment,field,← two_smul ℝ,smul_smul]
  have h₂ (x : E × P) : D (D F) (0,x) = acc (field a b) x :=
    (jets hg x).2.trans (match_acc a b ha hb hg hv x)
  obtain ⟨C,hC,e⟩ := order hv hf h₀ h₁ h₂ (fun t => (q t,p t))
    (T := T) (fun t ht => (dq t ht).prodMk (dp t ht))
  refine ⟨C,hC,fun t h ht hh he => ?_⟩
  exact (step_eq a b (h,q t,p t)).symm ▸ e t h ht hh he

end
end Arche.Lessons.Astra.AnaStepsComputation2.Leapfrog
