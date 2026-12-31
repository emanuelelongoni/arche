import Arche.Lessons.RiemannSurfaces.Shared
import Mathlib

set_option autoImplicit false
namespace Arche.Lessons.Astra.GeoQuotientSurfacesPNetsOfSolids1.Germ

open Arche.Lessons.RiemannSurfaces.Shared Filter Topology

/-- A power that is injective near zero must have exponent one. -/
lemma power {n : ℕ} (hn : n ≠ 0) {U : Set ℂ} (hu : U ∈ 𝓝 0)
    (hi : Set.InjOn (fun z : ℂ => z ^ n) U) : n = 1 := by
  let η := Complex.exp (2 * Real.pi * Complex.I / n)
  have he : IsPrimitiveRoot η n := Complex.isPrimitiveRoot_exp n hn
  have t : Tendsto (fun z : ℂ => η*z) (𝓝 0) (𝓝 0) := by
    have hc : ContinuousAt (fun z : ℂ => η*z) 0 := by fun_prop
    unfold ContinuousAt at hc
    simpa only [mul_zero] using hc
  obtain ⟨z,hz,hz',nz⟩ := Filter.nonempty_of_mem
    (inter_mem (mem_nhdsWithin_of_mem_nhds hu)
      (inter_mem (mem_nhdsWithin_of_mem_nhds (t hu))
        (self_mem_nhdsWithin : ({0}ᶜ : Set ℂ) ∈ 𝓝[≠] 0)))
  have eq : η*z = z := hi hz' hz (by dsimp; rw [mul_pow,he.pow_eq_one,one_mul])
  have e : η = 1 := mul_right_cancel₀ (show z ≠ 0 from nz) (eq.trans (one_mul _).symm)
  exact Nat.eq_one_of_dvd_one (he.dvd_of_pow_eq_one _ (by rw [e,one_pow]))

theorem inverse (f : ℂ → ℂ) (z : ℂ) (hf : AnalyticAt ℂ f z)
    (hi : ∃ U ∈ 𝓝 z, Set.InjOn f U) :
    deriv f z ≠ 0 ∧ ∃ g : ℂ → ℂ, AnalyticAt ℂ g (f z) ∧
      (∀ᶠ w in 𝓝 z, g (f w) = w) ∧ (∀ᶠ t in 𝓝 (f z), f (g t) = t) := by
  obtain ⟨U,hu,h⟩ := hi
  let F := fun w => f w - f z
  have a : AnalyticAt ℂ F z := hf.sub analyticAt_const
  have ot : analyticOrderAt F z ≠ ⊤ := by
    intro ht
    have e : ∀ᶠ w in 𝓝 z, F w = 0 := analyticOrderAt_eq_top.mp ht
    obtain ⟨w,⟨hw,he⟩,ne⟩ := Filter.nonempty_of_mem
      (inter_mem (mem_nhdsWithin_of_mem_nhds (inter_mem hu e))
        (self_mem_nhdsWithin : ({z}ᶜ : Set ℂ) ∈ 𝓝[≠] z))
    exact ne (h hw (mem_of_mem_nhds hu) (sub_eq_zero.mp he))
  let n := analyticOrderNatAt F z
  have hn : n ≠ 0 := by
    intro e
    exact (ENat.toNat_eq_zero.mp e).elim (a.analyticOrderAt_ne_zero.mpr (sub_self _)) ot
  obtain ⟨G,aG,hG,eG⟩ := (a.analyticOrderNatAt_eq_iff ot).mp (rfl : analyticOrderNatAt F z = n)
  obtain ⟨H,aH,hH,eH⟩ := exists_root aG hG hn
  let φ : ℂ → ℂ := fun w => (w-z)*H w
  have aφ : AnalyticAt ℂ φ z := (analyticAt_id.sub analyticAt_const).mul aH
  have dφ : HasDerivAt φ (H z) z := by
    have := ((hasDerivAt_id z).sub_const z).mul aH.differentiableAt.hasDerivAt
    simp only [id, sub_self, one_mul, zero_mul, add_zero] at this
    exact this
  have ne : deriv φ z ≠ 0 := dφ.deriv.symm ▸ hH
  let r := aφ.hasStrictDerivAt.localInverse _ _ _ ne
  have hr : ∀ᶠ w in 𝓝 (φ z), φ (r w) = w := HasStrictDerivAt.eventually_right_inverse ..
  have r0 : r (φ z) = z := HasStrictFDerivAt.localInverse_apply_image ..
  have tr : Tendsto r (𝓝 (φ z)) (𝓝 z) := by
    have hc : Tendsto r (𝓝 (φ z)) (𝓝 (r (φ z))) := (aφ.analyticAt_localInverse ne).continuousAt
    rwa [r0] at hc
  have eq : ∀ᶠ w in 𝓝 z, f w - f z = φ w ^ n := by
    filter_upwards [eG] with w hw
    simpa [φ,F,mul_pow,eH] using hw
  have v : ∀ᶠ w in 𝓝 (0 : ℂ), r w ∈ U ∧ f (r w) - f z = w ^ n ∧ φ (r w) = w := by
    rw [← show φ z = 0 by simp [φ]]
    filter_upwards [tr hu,tr.eventually eq,hr] with w hw he er
    exact ⟨hw,by rw [he,er],er⟩
  have one : n = 1 := by
    apply power hn v
    intro x hx y hy ex
    have er := h hx.1 hy.1 (sub_left_inj.mp (hx.2.1.trans (ex.trans hy.2.1.symm)))
    exact hx.2.2.symm.trans ((congrArg φ er).trans hy.2.2)
  have de : deriv f z ≠ 0 := by
    have e : (fun w => f w - f z) =ᶠ[𝓝 z] φ := by
      filter_upwards [eq] with w hw
      simpa only [one,pow_one] using hw
    have d := (hf.differentiableAt.hasDerivAt.sub_const (f z)).congr_of_eventuallyEq e.symm
    rw [d.unique dφ]; exact hH
  exact ⟨de,_,hf.analyticAt_localInverse de,HasStrictDerivAt.eventually_left_inverse ..,
    HasStrictDerivAt.eventually_right_inverse ..⟩

end Arche.Lessons.Astra.GeoQuotientSurfacesPNetsOfSolids1.Germ

