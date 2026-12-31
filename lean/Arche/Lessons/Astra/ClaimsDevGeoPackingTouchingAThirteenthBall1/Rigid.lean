import Arche.Lessons.Astra.ClaimsDevGeoPackingTouchingAThirteenthBall1.Tight
open MeasureTheory Metric Set Polynomial
open scoped RealInnerProductSpace
open Arche.Lessons.Pde.MeanValue (E)
open Arche.Lessons.Packing.Slices
open Arche.Lessons.Packing
namespace Arche.Lessons.Astra.ClaimsDevGeoPackingTouchingAThirteenthBall1.Rigid
noncomputable section

open Delsarte Submodule
lemma align (v w : Fin 240 → E 8) (hv : ∀ i, ‖v i‖ = 1) (hw : ∀ i, ‖w i‖ = 1)
    (h : ∀ i j, ⟪v i,v j⟫ = ⟪w i,w j⟫) (s : Finset (Fin 240)) :
    ∃ U : E 8 ≃ₗᵢ[ℝ] E 8, ∀ i ∈ s, U (v i) = w i := by
  induction s using Finset.induction_on with
  | empty => exact ⟨LinearIsometryEquiv.refl ℝ _, by simp⟩
  | @insert i s _ ih =>
    obtain ⟨U,hu⟩ := ih
    let K := (ℝ ∙ (U (v i) - w i))ᗮ
    refine ⟨U.trans K.reflection, ?_⟩
    intro j hj
    change K.reflection (U (v j)) = w j
    rcases Finset.mem_insert.mp hj with rfl | hj
    · exact reflection_sub (by simp [hv,hw])
    · refine (reflection_mem_subspace_eq_self ?_).trans (hu j hj)
      apply mem_orthogonal_singleton_iff_inner_right.mpr
      rw [inner_sub_left, U.inner_map_map, h, hu j hj, sub_self]

theorem certificate (I : Set ℝ) (hI : IsPreconnected I) (x : ℝ → Fin 240 → E 8)
    (cont : ∀ i, ContinuousOn (fun t => x t i) I) (hx : ∀ t ∈ I, ∀ i, ‖x t i‖ = 1)
    (sep : ∀ t ∈ I, ∀ i j, i ≠ j → ⟪x t i,x t j⟫ ≤ 1/2)
    (a b : ℝ) (ha : a ∈ I) (hb : b ∈ I) :
    (∀ i j, ⟪x a i,x a j⟫ = ⟪x b i,x b j⟫) ∧
    ∃ U : E 8 ≃ₗᵢ[ℝ] E 8, ∀ i, U (x a i) = x b i := by
  suffices h : ∀ i j, ⟪x a i,x a j⟫ = ⟪x b i,x b j⟫ by
    obtain ⟨U,hu⟩ := align _ _ (hx a ha) (hx b hb) h Finset.univ
    exact ⟨h,U,fun i => hu i (Finset.mem_univ _)⟩
  intro i j
  by_cases ne : i = j
  · subst j
    simp [hx a ha, hx b hb]
  let g (t : ℝ) := ⟪x t i,x t j⟫
  have conn := hI.image g ((cont i).inner (cont j))
  have fin : (g '' I).Finite := by
    refine f8.roots.toFinset.finite_toSet.subset ?_
    rintro _ ⟨t,ht,rfl⟩
    have nz : f8 ≠ 0 := by
      intro e
      have : f8.eval 1 = 9/4 := by norm_num [f8]
      norm_num [e] at this
    apply Multiset.mem_toFinset.mpr
    apply (mem_roots nz).mpr
    exact Tight.tight (n := 8) (s := 1/2) (by decide) (by norm_num) (by norm_num)
      (x t) (hx t ht) (sep t ht) isP_P8 (c := c8) (by norm_num [c8])
      (fun k hk => by interval_cases k <;> norm_num [c8]) expansion Delsarte.sign
      (by norm_num [f8,c8]) i j ne
  exact (conn.isDiscrete_iff_subsingleton.mp fin.isDiscrete)
    (mem_image_of_mem g ha) (mem_image_of_mem g hb)

