import Arche.Lessons.Astra.ClaimsDevAnaComplexIdentityHalvingEachTime1.Flat
namespace Arche.Lessons.Astra.ClaimsDevAnaComplexIdentityHalvingEachTime1.Cancel
open Set Filter Topology

def ZeroOn (U : Set ℂ) (f : ℂ → ℂ) := ∀ z ∈ U, f z = 0

def Domain (U : Set ℂ) := ∀ f g : ℂ → ℂ, DifferentiableOn ℂ f U → DifferentiableOn ℂ g U →
  (∀ z ∈ U, f z * g z = 0) → ZeroOn U f ∨ ZeroOn U g

theorem domain_iff {U : Set ℂ} (ho : IsOpen U) (hne : U.Nonempty) :
    Domain U ↔ IsConnected U := by
  constructor
  · intro h
    refine ⟨hne,?_⟩
    intro u v hu hv cov a b
    by_contra hn
    classical
    let f : ℂ → ℂ := fun z => if z ∈ u then 1 else 0
    have e (z) (hz : z ∈ U) (hzu : z ∈ v) : z ∉ u := fun h => hn ⟨z,hz,h,hzu⟩
    have df : DifferentiableOn ℂ f U := by
      intro z hz
      apply DifferentiableAt.differentiableWithinAt
      rcases cov hz with p|p
      · apply (differentiableAt_const (1:ℂ)).congr_of_eventuallyEq
        filter_upwards [hu.mem_nhds p] with x hx
        exact ite_eq_left hx
      · apply (differentiableAt_const (0:ℂ)).congr_of_eventuallyEq
        filter_upwards [ho.mem_nhds hz,hv.mem_nhds p] with x hx hxv
        exact ite_eq_right (e x hx hxv)
    have prod (z) (_ : z ∈ U) : f z * (1-f z) = 0 := by
      unfold f
      split <;> simp
    rcases h f (fun z => 1-f z) df (differentiableOn_const _ |>.sub df) prod with l|r
    · obtain ⟨x,hx,hxu⟩ := a
      simpa [f,hxu] using l x hx
    · obtain ⟨y,hy,hyv⟩ := b
      simpa [f,e y hy hyv] using r y hy
  · intro h f g df dg prod
    by_cases hz : ZeroOn U f
    · exact Or.inl hz
    right
    unfold ZeroOn at hz
    push Not at hz
    obtain ⟨a,ha,hfa⟩ := hz
    have e : g =ᶠ[𝓝 a] fun _ => 0 := by
      filter_upwards [ho.mem_nhds ha,(df.continuousOn.continuousAt (ho.mem_nhds ha)).eventually_ne hfa]
        with z hz hn
      exact (mul_eq_zero.mp (prod z hz)).resolve_left hn
    exact (dg.analyticOnNhd ho).eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_const
      h.isPreconnected ha e

theorem factor {U : Set ℂ} (ho : IsOpen U) {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f U)
    {a : ℂ} (ha : a ∈ U) :
    (∃ g : ℂ → ℂ, DifferentiableOn ℂ g U ∧ ∀ z ∈ U, f z = (z-a)*g z) ↔ f a = 0 := by
  constructor
  · rintro ⟨g,_,h⟩
    simpa using h a ha
  · intro h
    refine ⟨dslope f a,(Complex.differentiableOn_dslope (ho.mem_nhds ha)).mpr hf,?_⟩
    intro z _
    simpa [smul_eq_mul,h] using (sub_smul_dslope f a z).symm

open scoped ContDiff
open Flat

theorem certificate :
    (∀ U : Set ℂ, IsOpen U → U.Nonempty →
      (Domain U ↔ IsConnected U) ∧
      (¬ IsConnected U → ∃ f g : ℂ → ℂ, DifferentiableOn ℂ f U ∧ DifferentiableOn ℂ g U ∧
        (∀ z ∈ U, f z * g z = 0) ∧ ¬ ZeroOn U f ∧ ¬ ZeroOn U g) ∧
      ∀ f : ℂ → ℂ, DifferentiableOn ℂ f U → ∀ a ∈ U,
        (∃ g : ℂ → ℂ, DifferentiableOn ℂ g U ∧ ∀ z ∈ U, f z = (z-a)*g z) ↔ f a = 0) ∧
    ContDiff ℝ ∞ wave ∧ ContDiff ℝ ∞ (fun x => wave (-x)) ∧
    wave ≠ 0 ∧ (fun x => wave (-x)) ≠ 0 ∧ ∀ t, wave t * wave (-t) = 0 := by
  have one : wave 1 ≠ 0 := by norm_num [wave]
  refine ⟨?_,smooth,smooth.comp contDiff_id.neg,fun e => one (congrFun e 1),?_,?_⟩
  · intro U ho hn
    refine ⟨domain_iff ho hn,?_,fun _ hf _ ha => factor ho hf ha⟩
    intro h
    have e := mt (domain_iff ho hn).mp h
    unfold Domain at e
    push Not at e
    exact e
  · intro h
    apply one
    simpa using congrFun h (-1)
  · intro t
    rcases le_total t 0 with h|h
    · simp [wave,not_lt.mpr h]
    · simp [wave,not_lt.mpr (neg_nonpos.mpr h)]

end Arche.Lessons.Astra.ClaimsDevAnaComplexIdentityHalvingEachTime1.Cancel

