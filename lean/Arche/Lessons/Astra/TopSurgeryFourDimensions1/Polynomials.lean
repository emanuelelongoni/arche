import Arche.Lessons.Astra.TopSurgeryFourDimensions1.Regular
import Mathlib.Topology.ContinuousMap.StoneWeierstrass
import Mathlib.Geometry.Manifold.PartitionOfUnity

namespace Arche.Lessons.Astra.TopSurgeryFourDimensions1.Polynomials
noncomputable section

open Set Metric Filter Module Manifold
open scoped Manifold ContDiff Topology
open Arche.Lessons.Astra.TopSurgeryFourDimensions1 Arche.Lessons.Astra.TopSurgeryFourDimensions1.Shared

abbrev X := Circle × ℝ
abbrev J := (𝓡 1).prod 𝓘(ℝ,ℝ)

attribute [local instance] finrank_real_complex_fact'

def re (K : Set X) : C(K,ℝ) :=
  ⟨fun x => (x.val.1:ℂ).re, by fun_prop⟩
def im (K : Set X) : C(K,ℝ) :=
  ⟨fun x => (x.val.1:ℂ).im, by fun_prop⟩
def time (K : Set X) : C(K,ℝ) :=
  ⟨fun x => x.val.2, by fun_prop⟩

def polys (K : Set X) := Algebra.adjoin ℝ ({re K,im K,time K} : Set C(K,ℝ))

lemma separates (K : Set X) : (polys K).SeparatesPoints := by
  intro x y ne
  by_cases a : (x.val.1:ℂ).re = (y.val.1:ℂ).re
  · by_cases b : (x.val.1:ℂ).im = (y.val.1:ℂ).im
    · exact ⟨time K,⟨time K,Algebra.subset_adjoin (by simp),rfl⟩,fun e =>
        ne (Subtype.ext (Prod.ext (Subtype.ext (Complex.ext a b)) e))⟩
    exact ⟨im K,⟨im K,Algebra.subset_adjoin (by simp),rfl⟩,b⟩
  exact ⟨re K,⟨re K,Algebra.subset_adjoin (by simp),rfl⟩,a⟩

lemma global {K : Set X} {g : C(K,ℝ)} (h : g ∈ polys K) :
    ∃ p : X → ℝ, ContMDiff J 𝓘(ℝ,ℝ) ∞ p ∧ ∀ x : K, p x = g x := by
  unfold polys at h
  induction h using Algebra.adjoin_induction with
  | mem f hf =>
    have cz : ContMDiff J 𝓘(ℝ,ℂ) ∞ (fun x : X => (x.1:ℂ)) :=
      (show ContMDiff (𝓡 1) 𝓘(ℝ,ℂ) ∞ (fun z : Circle => (z:ℂ)) from
        contMDiff_coe_sphere).comp contMDiff_fst
    simp only [mem_insert_iff,mem_singleton_iff] at hf
    rcases hf with rfl|rfl|rfl
    · exact ⟨_,Complex.reCLM.contDiff.contMDiff.comp cz,fun _ => rfl⟩
    · exact ⟨_,Complex.imCLM.contDiff.contMDiff.comp cz,fun _ => rfl⟩
    · exact ⟨Prod.snd,contMDiff_snd,fun _ => rfl⟩
  | algebraMap r => exact ⟨fun _ => r,contMDiff_const,fun _ => rfl⟩
  | add _ _ _ _ hx hy =>
    obtain ⟨p,hp,e⟩ := hx
    obtain ⟨q,hq,d⟩ := hy
    exact ⟨_,hp.add hq,fun x => congrArg₂ (· + ·) (e x) (d x)⟩
  | mul _ _ _ _ hx hy =>
    obtain ⟨p,hp,e⟩ := hx
    obtain ⟨q,hq,d⟩ := hy
    exact ⟨_,hp.mul hq,fun x => congrArg₂ (· * ·) (e x) (d x)⟩

/-- Stone-Weierstrass on a compact part of the cylinder, coordinate by coordinate. -/
theorem approximate {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {K : Set X} (k : IsCompact K) {f : X → E}
    (cf : ContinuousOn f K) {ε : ℝ} (pos : 0 < ε) :
    ∃ p : X → E, ContMDiff J 𝓘(ℝ,E) ∞ p ∧ ∀ x ∈ K, ‖p x - f x‖ < ε := by
  have := isCompact_iff_compactSpace.mp k
  let e := (Module.finBasis ℝ E).equivFunL
  obtain ⟨δ,pδ,hδ⟩ := Metric.continuousAt_iff.mp (e.symm.continuousAt (x := 0)) ε pos
  have a (i : Fin (finrank ℝ E)) : ∃ p : X → ℝ, ContMDiff J 𝓘(ℝ,ℝ) ∞ p ∧
      ∀ x : K, ‖p x - e (f x) i‖ < δ := by
    obtain ⟨g,b⟩ := ContinuousMap.exists_mem_subalgebra_near_continuous_of_separatesPoints
      (polys K) (separates K) (fun x : K => e (f x) i)
      ((continuous_apply i).comp (e.continuous.comp cf.domRestrict)) δ pδ
    obtain ⟨p,hp,eq⟩ := global g.property
    exact ⟨p,hp,fun x => by rw [eq]; exact b x⟩
  choose p cp good using a
  let q := fun x => fun i => p i x
  have cq : ContMDiff J 𝓘(ℝ,Fin (finrank ℝ E) → ℝ) ∞ q :=
    contMDiff_pi_module_iff.mpr cp
  refine ⟨_,e.symm.contDiff.contMDiff.comp cq,fun x hx => ?_⟩
  have t : ‖q x - e (f x)‖ < δ := (pi_norm_lt_iff pδ).mpr fun i => good i ⟨x,hx⟩
  simpa only [Function.comp_apply,map_zero,map_sub,dist_zero_right,e.symm_apply_apply]
    using hδ (x := q x - e (f x)) (by rwa [dist_zero_right])

end
end Arche.Lessons.Astra.TopSurgeryFourDimensions1.Polynomials
