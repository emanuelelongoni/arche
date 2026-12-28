import Arche.Lessons.Astra.ClaimsDevAnaFluxLightTwoMeasurements1.Shared

namespace Arche.Lessons.Astra.ClaimsDevAnaFluxLightTwoMeasurements1.Charge

open Shared Filter Topology
noncomputable section

variable {x : X} {f g : X → ℝ}

lemma diff (h : ContDiffAt ℝ 2 f x) (i : Fin 4) : DifferentiableAt ℝ (D i f) x :=
  ((h.fderiv_right (m := 1) (by norm_num)).differentiableAt (by simp)).clm_apply
    (differentiableAt_const _)

lemma mixed (h : ContDiffAt ℝ 2 f x) (i j : Fin 4) :
    D i (D j f) x = D j (D i f) x := by
  have d := (h.fderiv_right (m := 1) (by norm_num)).differentiableAt (by simp)
  have e (k l : Fin 4) : D k (D l f) x =
      fderiv ℝ (fderiv ℝ f) x (Pi.single k 1) (Pi.single l 1) := by
    unfold D
    rw [fderiv_clm_apply d (differentiableAt_const _)]
    simp
  rw [e,e]
  exact (h.isSymmSndFDerivAt (by simp)).eq _ _

lemma sub (i : Fin 4) (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    D i (f - g) x = D i f x - D i g x := by
  unfold D
  rw [fderiv_sub hf hg]
  rfl

lemma divCurl (B : Shared.Field) (h : ∀ i, ContDiffAt ℝ 2 (B i) x) :
    div (curl B) x = 0 := by
  change D 0 (D 1 (B 2) - D 2 (B 1)) x + D 1 (D 2 (B 0) - D 0 (B 2)) x +
    D 2 (D 0 (B 1) - D 1 (B 0)) x = 0
  rw [sub _ (diff (h 2) _) (diff (h 1) _),sub _ (diff (h 0) _) (diff (h 2) _),
    sub _ (diff (h 1) _) (diff (h 0) _),mixed (h 2) 0 1,mixed (h 1) 0 2,mixed (h 0) 1 2]
  ring

lemma timeDiv (E : Shared.Field) (h : ∀ i, ContDiffAt ℝ 2 (E i) x) :
    D 3 (div E) x = div (fun i => D 3 (E i)) x := by
  have d := diff (h 0) 0
  have e := diff (h 1) 1
  have f := diff (h 2) 2
  change D 3 (div E) x = D 0 (D 3 (E 0)) x + D 1 (D 3 (E 1)) x + D 2 (D 3 (E 2)) x
  rw [mixed (h 0) 0 3,mixed (h 1) 1 3,mixed (h 2) 2 3]
  unfold div
  unfold D at d e f ⊢
  rw [fderiv_add (d.add e) f,fderiv_add d e]
  rfl

/-- Differentiate the fourth law componentwise, with an arbitrary coefficient of the
time derivative so that zero covers the version without Maxwell's term as well. -/
lemma balance (E B j : Shared.Field) (μ c : ℝ)
    (e : ∀ i, ContDiffAt ℝ 2 (E i) x) (b : ∀ i, ContDiffAt ℝ 2 (B i) x)
    (k : ∀ i, ContDiffAt ℝ 1 (j i) x)
    (law : ∀ᶠ y in 𝓝 x, ∀ i, curl B i y = μ*j i y + c*D 3 (E i) y) :
    μ * div j x + c * D 3 (div E) x = 0 := by
  have d (l : Fin 4) (i : Fin 3) : D l (curl B i) x =
      μ * D l (j i) x + c * D l (D 3 (E i)) x := by
    have eq : curl B i =ᶠ[𝓝 x] fun y => μ*j i y + c*D 3 (E i) y :=
      law.mono fun y hy => hy i
    have a := (k i).differentiableAt (by simp)
    have t := diff (e i) 3
    unfold D
    rw [eq.fderiv_eq, fderiv_fun_add (a.const_mul μ) (t.const_mul c),
      fderiv_const_mul a,fderiv_const_mul t]
    rfl
  rw [timeDiv E e,← divCurl B b]
  simp only [div,Pi.add_apply,d]
  ring

theorem certificate (U : Set X) (hu : IsOpen U) (E B j : Shared.Field) (ρ : X → ℝ)
    (ε μ : ℝ) (he : 0 < ε) (hm : 0 < μ)
    (e : ∀ i, ContDiffOn ℝ 2 (E i) U) (b : ∀ i, ContDiffOn ℝ 2 (B i) U)
    (k : ∀ i, ContDiffOn ℝ 1 (j i) U) (r : ContDiffOn ℝ 1 ρ U)
    (gauss : ∀ y ∈ U, div E y = ρ y / ε)
    (ampere : ∀ y ∈ U, ∀ i, curl B i y = μ*j i y + ε*μ*D 3 (E i) y) :
    ∀ x ∈ U, D 3 ρ x + div j x = 0 := by
  intro x hx
  have u := hu.mem_nhds hx
  have eq : div E =ᶠ[𝓝 x] fun z => ε⁻¹ * ρ z := by
    filter_upwards [u] with z hz
    rw [gauss z hz,div_eq_mul_inv,mul_comm]
  have td : D 3 (div E) x = ε⁻¹ * D 3 ρ x := by
    unfold D
    rw [eq.fderiv_eq,fderiv_const_mul ((r.contDiffAt u).differentiableAt (by simp))]
    rfl
  have h := balance E B j μ (ε*μ) (fun i => (e i).contDiffAt u) (fun i => (b i).contDiffAt u)
    (fun i => (k i).contDiffAt u) (eventually_of_mem u ampere)
  rw [td] at h
  apply (mul_eq_zero.mp (show μ * (D 3 ρ x + div j x) = 0 from ?_)).resolve_left hm.ne'
  convert h using 1
  field_simp
  ring

end
end Arche.Lessons.Astra.ClaimsDevAnaFluxLightTwoMeasurements1.Charge
