import TauCeti.AlgebraicTopology.Singular.MayerVietoris.Reduced
import TauCeti.AlgebraicTopology.Sphere.Equator
import TauCeti.AlgebraicTopology.Sphere.Puncture

/-! The homology of spheres, which top.fibrations.hopf.proof takes as known: outside the
dimension of the sphere the reduced groups vanish. The induction is the one of the module
`TauCeti.AlgebraicTopology.Singular.Sphere`, without its generators and orientations. -/

namespace Arche.Lessons.Fibrations.SphereHomology
open Set Metric Module CategoryTheory Limits AlgebraicTopology TauCeti
open scoped InnerProductSpace
noncomputable section

universe v u
variable {C : Type u} [Category.{v} C] [HasCoproducts.{0} C] [Abelian C] (R : C)

/-- The sphere is covered by the complements of two opposite points, which can be contracted.
Their intersection can be deformed to the equator. -/
lemma equator {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (p : sphere (0 : E) 1)
    (k : ℕ) (h : IsZero ((reducedSingularHomologyFunctor R k).obj
      (TopCat.of (sphere (0 : ↥(Submodule.span ℝ {(p : E)})ᗮ) 1)))) :
    IsZero ((reducedSingularHomologyFunctor R (k + 1)).obj (TopCat.of (sphere (0 : E) 1))) := by
  have np : p ≠ -p := ne_neg_of_mem_unit_sphere ℝ p
  have cover : ({p}ᶜ ∪ {-p}ᶜ : Set (sphere (0 : E) 1)) = univ := by
    rw [← compl_inter, singleton_inter_eq_empty.2 (by simpa using np), compl_empty]
  have := contractibleSpace_sphere_compl_singleton p
  have := contractibleSpace_sphere_compl_singleton (-p)
  let δ := TopCat.reducedMayerVietorisδ R (X := TopCat.of (sphere (0 : E) 1)) (U := {p}ᶜ)
    (V := {-p}ᶜ) isOpen_compl_singleton isOpen_compl_singleton cover k
  have hδ : IsIso δ := TopCat.isIso_reducedMayerVietorisδ_of_contractible R _ _ _ k
  have i := h.of_iso ((equatorHomotopyEquiv p).reducedSingularHomologyIso R k)
  have j := i.of_iso (asIso δ)
  exact IsZero.of_iso j ((reducedSingularHomologySuccIso R k).app _)

/-- The reduced homology of a sphere of dimension `n` vanishes in the degrees different from
`n`. -/
theorem vanish {n k : ℕ} (hk : k ≠ n) {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (h : finrank ℝ E = n + 1) :
    IsZero ((reducedSingularHomologyFunctor R k).obj (TopCat.of (sphere (0 : E) 1))) := by
  induction n generalizing E k with
  | zero =>
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk
    have := discreteTopology_sphere_of_finrank_eq_one h (0 : E) 1
    have z := isZero_singularHomologyFunctor_of_totallyDisconnectedSpace C (k + 1) R
      (TopCat.of (sphere (0 : E) 1)) k.succ_ne_zero
    exact z.of_iso ((reducedSingularHomologySuccIso R k).app _)
  | succ n ih =>
    have : Nontrivial E := Module.nontrivial_of_finrank_eq_succ h
    have : FiniteDimensional ℝ E := FiniteDimensional.of_finrank_eq_succ h
    cases k with
    | zero =>
      have : PathConnectedSpace (sphere (0 : E) 1) :=
        isPathConnected_iff_pathConnectedSpace.1 (isPathConnected_sphere (by
          rw [← Module.finrank_eq_rank, h]
          exact_mod_cast (by omega : 1 < n + 1 + 1)) 0 zero_le_one)
      exact isZero_reducedSingularHomologyFunctor_zero R _
    | succ k =>
      obtain ⟨p⟩ := (NormedSpace.sphere_nonempty (E := E) (x := 0)).2 zero_le_one |>.coe_sort
      have : Fact (finrank ℝ E = (n + 1) + 1) := ⟨h⟩
      exact equator R p k (ih (by omega)
        (Submodule.finrank_orthogonal_span_singleton (ne_zero_of_mem_unit_sphere p)))

/-- The groups of positive degree different from `n` of a space homeomorphic to such a sphere. -/
theorem vanish' {n k : ℕ} (hk : k + 1 ≠ n) {X E : Type} [TopologicalSpace X]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] (h : finrank ℝ E = n + 1)
    (e : X ≃ₜ sphere (0 : E) 1) :
    IsZero (((singularHomologyFunctor C (k + 1)).obj R).obj (TopCat.of X)) :=
  (((vanish R hk h).of_iso (e.toHomotopyEquiv.reducedSingularHomologyIso R (k + 1)))).of_iso
    ((reducedSingularHomologySuccIso R k).app _).symm

end
end Arche.Lessons.Fibrations.SphereHomology
