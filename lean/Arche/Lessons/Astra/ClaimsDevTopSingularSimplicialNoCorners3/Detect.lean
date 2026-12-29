import Arche.Lessons.Singular.Excision
import Arche.Lessons.Astra.ClaimsDevTopSingularSimplicialNoCorners3.Zero

namespace Arche.Lessons.Astra.ClaimsDevTopSingularSimplicialNoCorners3.Detect
open Arche.Lessons.Singular Pairs Chains Homotopy Small Excision
open Set Function
open scoped ContinuousMap
noncomputable section

private lemma plane_zero : Subsingleton (HAbs ℤ (Eu 2) 2) := by
  apply Zero.vanish (0 : Eu 2) _ 2 (by decide)
  exact ⟨{
    toFun := fun p => (1 - (p.1:ℝ)) • p.2
    continuous_toFun := by fun_prop
    map_zero_left := by intro x; simp
    map_one_left := by intro x; simp }⟩

lemma separate {U V : Set (Eu 2)} (cover : interior U ∪ interior V = univ)
    (x : HAbs ℤ ↥(U ∩ V) 1)
    (hu : mapAbs ℤ (incl (inter_subset_left : U ∩ V ⊆ U)) 1 x = 0)
    (hv : mapAbs ℤ (incl (inter_subset_right : U ∩ V ⊆ V)) 1 x = 0) : x = 0 := by
  obtain ⟨δ,_,_,ex,_⟩ := Small.partD (R := ℤ) cover false
  have hd : diffs ℤ U V false 2 x = 0 := by
    apply Prod.ext
    · exact hu
    · change -(mapAbs ℤ (incl (inter_subset_right : U ∩ V ⊆ V)) 1 x) = 0
      rw [hv,neg_zero]
  obtain ⟨y,hy⟩ := (ex 2 x).mp hd
  have hz : y = 0 := @Subsingleton.elim _ plane_zero _ _
  rw [hz,map_zero] at hy
  exact hy.symm

def sees (U : Set (Eu 2)) : Prop :=
  ∀ x : HAbs ℤ U 1, (∀ (p : Eu 2) (h : U ⊆ {p}ᶜ),
    mapAbs ℤ (incl h) 1 x = 0) → x = 0

lemma detect (P : Set (Eu 2)) (hp : P.Finite) : sees Pᶜ := by
  induction P, hp using Set.Finite.induction_on with
  | empty =>
    rw [compl_empty]
    have h := Zero.vanish (⟨0,mem_univ _⟩ : ↥(univ : Set (Eu 2)))
      (convex_contract (convex_univ (𝕜 := ℝ)) _) 1 (by decide)
    exact fun _ _ => Subsingleton.elim _ _
  | @insert p P h fresh ih =>
    rw [show (insert p P)ᶜ = {p}ᶜ ∩ Pᶜ by ext; simp]
    have cov : interior ({p}ᶜ : Set (Eu 2)) ∪ interior Pᶜ = univ := by
      rw [isClosed_singleton.isOpen_compl.interior_eq, fresh.isClosed.isOpen_compl.interior_eq]
      ext z
      simp only [mem_union,mem_compl_iff,mem_singleton_iff,mem_univ,iff_true]
      exact or_iff_not_imp_left.mpr fun e => by rwa [not_not.mp e]
    intro x hx
    apply separate cov x (hx p inter_subset_left)
    apply ih
    intro q hq
    exact (mapRel_comp (R := ℤ) (incl hq) (incl (inter_subset_right : {p}ᶜ ∩ Pᶜ ⊆ Pᶜ))
      (mapsTo_empty _ ∅) (mapsTo_empty _ ∅) 1 x).trans
        (hx q (inter_subset_right.trans hq))

end
end Arche.Lessons.Astra.ClaimsDevTopSingularSimplicialNoCorners3.Detect
