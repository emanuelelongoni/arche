import Arche.Lessons.Astra.TopCellsPSurfacesOnTrust1.Shared
import TauCeti.AlgebraicTopology.Singular.LocalHomology.System
import TauCeti.AlgebraicTopology.Singular.Excision

namespace Arche.Lessons.Astra.TopCellsPSurfacesOnTrust1.Split

open Shared TauCeti CategoryTheory Set

noncomputable def generator {N : ModuleCat ℤ} (x : N) : Z ⟶ N :=
  ModuleCat.ofHom (LinearMap.toSpanSingleton ℤ N x)

lemma value {N : ModuleCat ℤ} (x : N) (r : ℤ) :
    (generator x).hom r = r • x := by
  exact (LinearMap.toSpanSingleton_apply ℤ N x r).trans (by simpa only [Int.cast_id] using (Int.cast_smul_eq_zsmul ℤ r x))

/-- Step 2 of top.cells.punctured-space.proof, injectivity. The complements
of any two distinct punctures form an open cover. Apply excision for the
finite intersection to the morphisms sending the generator of ℤ to the
classes under comparison. This also covers the empty family. -/
theorem inj {M : Type} [TopologicalSpace M] [T2Space M] (P : Set M)
    (h : P.Finite) (k : ℕ) :
    Function.Injective (fun a : (localHomology Z P k : ModuleCat ℤ) => fun p : P =>
      (localHomologyRestriction Z (singleton_subset_iff.mpr p.property) k).hom a) := by
  intro a b eq
  have : Finite P := h
  let U : P → Set (TopCat.of M) := fun p => {p.val}ᶜ
  have cover : Pairwise fun p q => interior (U p) ∪ interior (U q) = univ := by
    intro p q ne
    have op (r : P) : IsOpen (U r) := isClosed_singleton.isOpen_compl
    rw [(op p).interior_eq,(op q).interior_eq]
    refine eq_univ_of_forall fun x => ?_
    by_cases hx : x = p.val
    · exact Or.inr (show x ≠ q.val from fun e => ne (Subtype.ext (hx.symm.trans e)))
    · exact Or.inl hx
  have inter : (Pᶜ : Set (TopCat.of M)) = ⋂ p, U p := by
    ext x
    rw [mem_iInter]
    constructor
    · intro hx p
      exact fun e => hx ((show x = p.val from e).symm ▸ p.property)
    · intro hx hxp
      exact hx ⟨x,hxp⟩ rfl
  have e : generator a = generator b := by
    apply TopPair.singularHomology_iInter_hom_ext Z cover inter k
    intro p _
    apply ConcreteCategory.hom_ext
    intro r
    let j := localHomologyRestriction Z (singleton_subset_iff.mpr p.property) k
    have ep : j.hom a = j.hom b := congrFun eq p
    change j.hom ((generator a).hom r) = j.hom ((generator b).hom r)
    rw [value,value,map_zsmul,map_zsmul,ep]
  have atOne := congrArg (fun f : Z ⟶ localHomology Z P k => f.hom (1:ℤ)) e
  rw [value,value,one_smul,one_smul] at atOne
  exact atOne

end Arche.Lessons.Astra.TopCellsPSurfacesOnTrust1.Split
