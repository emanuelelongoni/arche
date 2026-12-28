import Arche.Lessons.Astra.ClaimsDevAnaFluxLightTwoMeasurements1.Shared

namespace Arche.Lessons.Astra.ClaimsDevAnaFluxLightTwoMeasurements1.Plane
open Shared
noncomputable section
abbrev Plane := ℝ × ℝ
def partialD (v : Plane) (g : Plane → ℝ) (p : Plane) :=
  fderiv ℝ g p v
abbrev dx := partialD (1,0)
abbrev dt := partialD (0,1)
def pr : X →L[ℝ] Plane :=
  (ContinuousLinearMap.proj (0 : Fin 4)).prod (ContinuousLinearMap.proj 3)
def E (e : Plane → ℝ) : Field := ![0,e ∘ pr,0]
def B (b : Plane → ℝ) : Field := ![0,0,b ∘ pr]

lemma spec {f : Plane → ℝ} (h : ContDiff ℝ 1 f) (i : Fin 4) (z : X) :
    D i (f ∘ pr) z = partialD (pr (Pi.single i 1)) f (pr z) := by
  unfold D partialD
  rw [fderiv_comp z (h.differentiable one_ne_zero _) pr.differentiable.differentiableAt,
    pr.fderiv,ContinuousLinearMap.comp_apply]

theorem fields {e b : Plane → ℝ} (he : ContDiff ℝ 1 e) (hb : ContDiff ℝ 1 b)
    (z : X) (ε μ : ℝ) :
    div (E e) z = 0 ∧ div (B b) z = 0 ∧
    (fun i => curl (E e) i z) = ![0,0,dx e (pr z)] ∧
    (fun i => curl (B b) i z) = ![0,-dx b (pr z),0] ∧
    ((∀ i, curl (E e) i z = -D 3 (B b i) z) ↔ dx e (pr z) = -dt b (pr z)) ∧
    ((∀ i, curl (B b) i z = ε*μ*D 3 (E e i) z) ↔ -dx b (pr z) = ε*μ*dt e (pr z)) := by
  have z0 (i : Fin 4) : D i 0 z = 0 := by simp [D]
  have n (f : Plane → ℝ) : partialD (0,0) f (pr z) = 0 :=
    map_zero (fderiv ℝ f (pr z))
  simp [div,curl,E,B,funext_iff,Fin.forall_fin_succ,z0,spec he,spec hb,pr,Pi.single_apply,
    dx,dt,partialD]
#check ContDiffAt.isSymmSndFDerivAt
#check IsSymmSndFDerivAt
#check HasFDerivAt.clm_apply
end
end Arche.Lessons.Astra.ClaimsDevAnaFluxLightTwoMeasurements1.Plane
