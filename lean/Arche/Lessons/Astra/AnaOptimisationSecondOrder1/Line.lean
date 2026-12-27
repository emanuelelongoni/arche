import Mathlib

open Filter Topology
noncomputable section
namespace Arche.Lessons.Astra.AnaOptimisationSecondOrder1.Line

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {U : Set E} {f : E → ℝ}

def line (x h : E) (t : ℝ) := x + t • h

private lemma combine (x h : E) (s t a b : ℝ) (hab : a+b=1) :
    line x h (a • s + b • t) = a • line x h s + b • line x h t := by
  simp only [line, smul_eq_mul, smul_add, smul_smul, add_smul]
  rw [add_add_add_comm (a • x), ← add_smul a b x, hab, one_smul]

private lemma interval (hc : Convex ℝ U) (x h : E) : Convex ℝ (line x h ⁻¹' U) := by
  intro s hs t ht a b ha hb hab
  change line x h _ ∈ U
  rw [combine _ _ _ _ _ _ hab]
  exact hc hs ht ha hb hab

private lemma twice (ho : IsOpen U) (df : ∀ z ∈ U, DifferentiableAt ℝ f z)
    (dd : ∀ z ∈ U, DifferentiableAt ℝ (fderiv ℝ f) z)
    (x h : E) (t : ℝ) (ht : line x h t ∈ U) :
    HasDerivAt (f ∘ line x h) (fderiv ℝ f (line x h t) h) t ∧
    HasDerivAt (deriv (f ∘ line x h)) (fderiv ℝ (fderiv ℝ f) (line x h t) h h) t := by
  have dl (s : ℝ) : HasDerivAt (line x h) h s := by
    unfold line
    simpa only [one_smul] using ((hasDerivAt_id' s).smul_const h).const_add x
  have first (s : ℝ) (hs : line x h s ∈ U) :=
    (df _ hs).hasFDerivAt.comp_hasDerivAt s (dl s)
  refine ⟨first t ht, ?_⟩
  have he : deriv (f ∘ line x h) =ᶠ[𝓝 t] fun s => fderiv ℝ f (line x h s) h := by
    filter_upwards [(dl t).continuousAt.preimage_mem_nhds (ho.mem_nhds ht)] with s hs
    exact (first s hs).deriv
  apply HasDerivAt.congr_of_eventuallyEq _ he
  simpa [Function.comp_def] using
    (((dd _ ht).hasFDerivAt.comp_hasDerivAt t (dl t)).clm_apply (hasDerivAt_const t h))

private lemma segments (hc : Convex ℝ U) : ConvexOn ℝ U f ↔
    ∀ x ∈ U, ∀ h, ConvexOn ℝ (line x h ⁻¹' U) (f ∘ line x h) := by
  constructor
  · intro hf x _ h
    refine ⟨interval hc x h, ?_⟩
    intro s hs t ht a b ha hb hab
    simp only [Function.comp_apply, combine x h s t a b hab]
    exact hf.2 hs ht ha hb hab
  · intro hall
    refine ⟨hc, ?_⟩
    intro x hx y hy a b ha hb hab
    have hz : line x (y-x) 0 = x := by simp [line]
    have ho : line x (y-x) 1 = y := by simp [line]
    have H := (hall x hx (y-x)).2 (show 0 ∈ line x (y-x) ⁻¹' U by simpa [line] using hx)
      (show 1 ∈ line x (y-x) ⁻¹' U by simpa [line] using hy) ha hb hab
    simpa only [Function.comp_apply, combine x (y-x) 0 1 a b hab, hz, ho] using H

theorem criterion (ho : IsOpen U) (hc : Convex ℝ U)
    (df : ∀ z ∈ U, DifferentiableAt ℝ f z)
    (dd : ∀ z ∈ U, DifferentiableAt ℝ (fderiv ℝ f) z) :
    ConvexOn ℝ U f ↔ ∀ x ∈ U, ∀ h : E, 0 ≤ fderiv ℝ (fderiv ℝ f) x h h := by
  rw [segments hc]
  constructor
  · intro H x hx h
    have hz : line x h 0 ∈ U := by simpa [line] using hx
    have mono := (H x hx h).monotoneOn_deriv fun t ht => (twice ho df dd x h t ht).1.differentiableAt
    have op : IsOpen (line x h ⁻¹' U) := ho.preimage (by unfold line; fun_prop)
    have pos : 0 ≤ derivWithin (deriv (f ∘ line x h)) (line x h ⁻¹' U) 0 := mono.derivWithin_nonneg
    rw [derivWithin_of_mem_nhds (op.mem_nhds hz), (twice ho df dd x h 0 hz).2.deriv] at pos
    simpa [line] using pos
  · intro H x _ h
    apply convexOn_of_deriv2_nonneg' (interval hc x h)
    · exact fun t ht => (twice ho df dd x h t ht).1.differentiableAt.differentiableWithinAt
    · exact fun t ht => (twice ho df dd x h t ht).2.differentiableAt.differentiableWithinAt
    · intro t ht
      change 0 ≤ deriv (deriv (f ∘ line x h)) t
      rw [(twice ho df dd x h t ht).2.deriv]
      exact H _ ht h

end Arche.Lessons.Astra.AnaOptimisationSecondOrder1.Line
