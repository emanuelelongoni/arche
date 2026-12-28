import Mathlib
open Set Filter Topology
namespace Arche.Lessons.Astra.AnaLineariseSecondOrder2.Lines
noncomputable section
abbrev Plane := ℝ × ℝ
def f (z : Plane) : ℝ := (z.2-z.1^2)*(z.2-2*z.1^2)

lemma smooth : ContDiff ℝ 2 f := by unfold f; fun_prop
@[simp] lemma origin : f 0 = 0 := by simp [f]

lemma expansion (v : Plane) (t : ℝ) :
    f (t • v) = t^2 * (v.2 - t*v.1^2) * (v.2 - 2*t*v.1^2) := by
  simp [f]; ring

lemma sign (v : Plane) (t : ℝ) (ht : t ≠ 0) (h : 2*|t| *v.1^2 < |v.2|) :
    0 < f (t • v) := by
  rw [expansion, mul_assoc]
  apply mul_pos (sq_pos_of_ne_zero ht)
  have h1 := mul_le_mul_of_nonneg_right (le_abs_self t) (sq_nonneg v.1)
  have h2 := mul_le_mul_of_nonneg_right (neg_le_abs t) (sq_nonneg v.1)
  rcases le_total 0 v.2 with hp|hp
  · rw [abs_of_nonneg hp] at h
    exact mul_pos (by linarith) (by linarith)
  · rw [abs_of_nonpos hp] at h
    exact mul_pos_of_neg_of_neg (by linarith) (by linarith)

lemma lines (v : Plane) (hv : v ≠ 0) :
    ∀ᶠ t : ℝ in 𝓝[≠] 0, f 0 < f (t • v) := by
  rw [origin, eventually_nhdsWithin_iff]
  by_cases h : v.2 = 0
  · have hp : v.1 ≠ 0 := fun e => hv (Prod.ext e h)
    exact Eventually.of_forall fun t (ht : t ≠ 0) => by
      rw [show f (t • v) = 2*v.1^4*t^4 by rw [expansion,h]; ring]
      positivity
  · have c : Continuous (fun t : ℝ => 2*|t| *v.1^2) := by fun_prop
    filter_upwards [c.continuousAt.eventually (gt_mem_nhds
      (show 2*|(0:ℝ)| *v.1^2 < |v.2| by simpa using abs_pos.mpr h))] with t ht
    exact fun hn => sign v t hn ht

lemma below (x : ℝ) : f (x,3/2*x^2) = -(1/4)*x^4 := by unfold f; dsimp; ring

lemma no_min : ¬ IsLocalMin f 0 := by
  intro h
  have c : Continuous (fun x : ℝ => (x,3/2*x^2)) := by fun_prop
  have ht : Tendsto (fun x : ℝ => (x,3/2*x^2)) (𝓝 0) (𝓝 0) := by
    convert! c.tendsto 0 using 2
    ext <;> simp
  obtain ⟨x,hx,hf⟩ := (ht.eventually (show ∀ᶠ z in 𝓝 (0:Plane), f 0 ≤ f z from h)).exists_gt
  rw [origin,below] at hf
  exact hf.not_gt (mul_neg_of_neg_of_pos (by norm_num) (by positivity))

lemma second (v : Plane) : fderiv ℝ (fderiv ℝ f) 0 v v = 2*v.2^2 := by
  let l := fun t : ℝ => t • v
  have dl (t : ℝ) : HasDerivAt l v t := by simpa using (hasDerivAt_id' t).smul_const v
  have d (t : ℝ) : fderiv ℝ f (l t) v =
      2*t*v.2^2 - 9*t^2*v.1^2*v.2 + 8*t^3*v.1^4 := by
    have h := ((smooth.differentiable (by norm_num)) (l t)).hasFDerivAt.comp_hasDerivAt t (dl t)
    rw [show f ∘ l = fun t : ℝ => t^2*v.2^2 - 3*t^3*v.1^2*v.2 + 2*t^4*v.1^4 by
      ext s; simp [l,expansion]; ring] at h
    apply h.unique
    convert! (((hasDerivAt_pow 2 t).mul_const (v.2^2)).sub
      ((((hasDerivAt_pow 3 t).const_mul 3).mul_const (v.1^2)).mul_const v.2)).add
        (((hasDerivAt_pow 4 t).const_mul 2).mul_const (v.1^4)) using 1
    norm_num; ring
  have hd := ((smooth.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero
    (l 0)).hasFDerivAt.comp_hasDerivAt 0 (dl 0)
  have h := hd.clm_apply (hasDerivAt_const (0:ℝ) v)
  simp only [Function.comp_apply, d, map_zero, add_zero, show l 0 = 0 by simp [l]] at h
  apply h.unique
  convert! ((((hasDerivAt_id' (0:ℝ)).const_mul 2).mul_const (v.2^2)).sub
    ((((hasDerivAt_pow 2 (0:ℝ)).const_mul 9).mul_const (v.1^2)).mul_const v.2)).add
      (((hasDerivAt_pow 3 (0:ℝ)).const_mul 8).mul_const (v.1^4)) using 1
  norm_num

lemma width (q : ℝ) (hq : 0 < q) :
    (∀ t : ℝ, 0 < t → t < q/2 → 0 < f (t • ((1,q) : Plane))) ∧
    f ((q/2) • ((1,q) : Plane)) = 0 ∧
    ∀ t : ℝ, q/2 < t → t < q → f (t • ((1,q) : Plane)) < 0 := by
  refine ⟨fun t ht h => sign _ _ ht.ne' ?_, ?_, fun t ht h => ?_⟩
  · simp [abs_of_pos ht,abs_of_pos hq]; linarith
  · rw [expansion]; dsimp; ring
  · rw [expansion]; dsimp
    have h0 : 0 < t := by linarith
    exact mul_neg_of_pos_of_neg (mul_pos (by positivity) (by linarith)) (by linarith)

theorem certificate :
    Continuous f ∧ f 0 = 0 ∧
    (∀ v : Plane, v ≠ 0 → ∀ᶠ t : ℝ in 𝓝[≠] 0, f 0 < f (t • v)) ∧
    (∀ x : ℝ, f (x,3/2*x^2) = -(1/4)*x^4) ∧ ¬ IsLocalMin f 0 ∧
    (∀ v : Plane, fderiv ℝ (fderiv ℝ f) 0 v v = 2*v.2^2) ∧
    (∀ q : ℝ, 0 < q → (∀ t : ℝ, 0 < t → t < q/2 → 0 < f (t • ((1,q) : Plane))) ∧
      f ((q/2) • ((1,q) : Plane)) = 0 ∧
      ∀ t : ℝ, q/2 < t → t < q → f (t • ((1,q) : Plane)) < 0) ∧
    Tendsto (fun q : ℝ => q/2) (𝓝[>] 0) (𝓝 0) := by
  refine ⟨smooth.continuous,origin,lines,below,no_min,second,width,?_⟩
  simpa using (tendsto_nhdsWithin_of_tendsto_nhds (s := Ioi (0:ℝ))
    (show Tendsto (fun q : ℝ => q/2) (𝓝 0) (𝓝 ((0:ℝ)/2)) from
      (show Continuous (fun q : ℝ => q/2) by fun_prop).tendsto 0))

end
end Arche.Lessons.Astra.AnaLineariseSecondOrder2.Lines
