import Arche.Lessons.Astra.ClaimsDevAnaFluxLightTwoMeasurements1.Shared

namespace Arche.Lessons.Astra.ClaimsDevAnaFluxLightTwoMeasurements1.Plane
open Shared
noncomputable section
abbrev XT := ℝ × ℝ
def partialD (v : XT) (g : XT → ℝ) (p : XT) :=
  fderiv ℝ g p v
abbrev dx := partialD (1,0)
abbrev dt := partialD (0,1)
def pr : X →L[ℝ] XT :=
  (ContinuousLinearMap.proj (0 : Fin 4)).prod (ContinuousLinearMap.proj 3)
def E (e : XT → ℝ) : Field := ![0,e ∘ pr,0]
def B (b : XT → ℝ) : Field := ![0,0,b ∘ pr]

lemma spec {f : XT → ℝ} {z : X} (h : ContDiffAt ℝ 1 f (pr z)) (i : Fin 4) :
    D i (f ∘ pr) z = partialD (pr (Pi.single i 1)) f (pr z) := by
  unfold D partialD
  rw [fderiv_comp z (h.differentiableAt one_ne_zero) pr.differentiable.differentiableAt,
    pr.fderiv,ContinuousLinearMap.comp_apply]

theorem fields {e b : XT → ℝ} (z : X)
    (he : ContDiffAt ℝ 1 e (pr z)) (hb : ContDiffAt ℝ 1 b (pr z)) (ε μ : ℝ) :
    div (E e) z = 0 ∧ div (B b) z = 0 ∧
    (fun i => curl (E e) i z) = ![0,0,dx e (pr z)] ∧
    (fun i => curl (B b) i z) = ![0,-dx b (pr z),0] ∧
    ((∀ i, curl (E e) i z = -D 3 (B b i) z) ↔ dx e (pr z) = -dt b (pr z)) ∧
    ((∀ i, curl (B b) i z = ε*μ*D 3 (E e i) z) ↔ -dx b (pr z) = ε*μ*dt e (pr z)) := by
  have z0 (i : Fin 4) : D i 0 z = 0 := by simp [D]
  simp [div,curl,E,B,funext_iff,Fin.forall_fin_succ,z0,spec he,spec hb]
  norm_num [pr,Pi.single_apply,dx,dt,partialD,show ((0,0) : XT) = 0 by rfl]

open Filter Topology
variable {f : XT → ℝ} {z : XT}
lemma mixed (h : ContDiffAt ℝ 2 f z) (v w : XT) :
    partialD v (partialD w f) z = partialD w (partialD v f) z := by
  have d := (h.fderiv_right (m := 1) (by norm_num)).differentiableAt (by simp)
  have e (u t : XT) : partialD u (partialD t f) z = fderiv ℝ (fderiv ℝ f) z u t := by
    unfold partialD
    rw [fderiv_clm_apply d (differentiableAt_const _)]
    simp
  rw [e,e]
  exact (h.isSymmSndFDerivAt (by simp)).eq _ _

lemma scale {g : XT → ℝ} {a : ℝ} (h : ContDiffAt ℝ 2 f z)
    (eq : ∀ᶠ y in 𝓝 z, g y = a * dt f y) (v : XT) :
    partialD v g z = a * partialD v (dt f) z := by
  have d : DifferentiableAt ℝ (dt f) z :=
    ((h.fderiv_right (m := 1) (by norm_num)).differentiableAt (by simp)).clm_apply
      (differentiableAt_const _)
  have e : g =ᶠ[𝓝 z] fun y => a * dt f y := eq
  unfold partialD
  rw [e.fderiv_eq, fderiv_const_mul d]
  rfl

theorem wave {e b : XT → ℝ} {c : ℝ} (hc : 0 < c)
    (he : ContDiffAt ℝ 2 e z) (hb : ContDiffAt ℝ 2 b z)
    (h : ∀ᶠ y in 𝓝 z, dx e y = -dt b y)
    (k : ∀ᶠ y in 𝓝 z, dx b y = -(1/c^2) * dt e y) :
    dt (dt e) z = c^2 * dx (dx e) z ∧ dt (dt b) z = c^2 * dx (dx b) z := by
  have j : ∀ᶠ y in 𝓝 z, dx e y = (-1) * dt b y := by simpa using h
  unfold dt dx
  constructor
  · rw [scale hb j,mixed hb,scale he k]
    field_simp
  · rw [scale he k,mixed he,scale hb j]
    field_simp
end
end Arche.Lessons.Astra.ClaimsDevAnaFluxLightTwoMeasurements1.Plane
