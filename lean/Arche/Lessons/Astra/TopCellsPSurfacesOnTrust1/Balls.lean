import Arche.Lessons.Astra.TopCellsPSurfacesOnTrust1.Shared
import TauCeti.AlgebraicTopology.Singular.LocalHomology.System

namespace Arche.Lessons.Astra.TopCellsPSurfacesOnTrust1.Balls

noncomputable section
open CategoryTheory Set Metric TauCeti Shared
variable {M : Type} [MetricSpace M] {P : Set M}
abbrev res (P : Set M) (p : P) (k : ℕ) :=
  localHomologyRestriction Z (singleton_subset_iff.mpr p.property) k

/-- Excision at one point. A class in the corresponding ball gives its
prescribed value there and maps to zero at all other punctures. -/
lemma liftOne (p : P) {B : Set M} (inside : p.val ∈ interior B)
    (only : ∀ q : P, q ≠ p → q.val ∉ B) (k : ℕ)
    (a : localHomology (A := ModuleCat.{0} ℤ) Z {p.val} k) :
    ∃ b : localHomology (A := ModuleCat.{0} ℤ) Z P k, (res P p k).hom b = a ∧
      ∀ q : P, q ≠ p → (res P q k).hom b = 0 := by
  let U : Set (TopCat.of M) := {p.val}ᶜ
  have cover : interior B ∪ interior U = univ := by
    rw [show interior U = U from isOpen_compl_singleton.interior_eq]
    exact eq_univ_of_forall fun x => by
      by_cases e : x = p.val
      · exact Or.inl (e.symm ▸ inside)
      exact Or.inr e
  have sub : B ∩ U ⊆ Pᶜ := by
    intro z hz h
    exact only ⟨z,h⟩ (fun e => hz.2 (congrArg Subtype.val e)) hz.1
  let i := TopPair.interPairMapOfSubset (X := TopCat.of M) sub
  have iso := TopPair.isIso_singularHomologyMap_excisionMap Z B U cover k
  obtain ⟨c,hc⟩ := ((ConcreteCategory.isIso_iff_bijective _).mp iso).2 a
  refine ⟨(TopPair.singularHomologyMap i Z k).hom c, ?_, ?_⟩
  · have comp : TopPair.singularHomologyMap i Z k ≫ res P p k =
        TopPair.singularHomologyMap (TopPair.excisionMap B U) Z k := by
      unfold res localHomologyRestriction i
      rw [← TopPair.singularHomologyMap_comp]
      exact congrArg (fun f => TopPair.singularHomologyMap f Z k)
        (TopPair.hom_ext_of_fst _ (TopCat.ext fun _ => rfl))
    exact (congrArg (fun f => ModuleCat.Hom.hom f c) comp).trans hc
  · intro q ne
    have subq : B ⊆ ({q.val}ᶜ : Set M) := fun z hz e =>
      only q ne ((mem_singleton_iff.mp e) ▸ hz)
    have comp : TopPair.singularHomologyMap i Z k ≫ res P q k = 0 := by
      unfold res localHomologyRestriction
      rw [← TopPair.singularHomologyMap_comp]
      apply TopPair.singularHomologyMap_eq_zero_of_fac _ Z
        (TopCat.ofHom ⟨inclusion subq,continuous_inclusion _⟩)
      exact TopCat.ext fun _ => rfl
    exact congrArg (fun f => ModuleCat.Hom.hom f c) comp

lemma onto (P : Set M) (hP : P.Finite) (k : ℕ) :
    Function.Surjective (fun a : localHomology (A := ModuleCat.{0} ℤ) Z P k =>
      fun p : P => (res P p k).hom a) := by
  classical
  let inst := hP.fintype
  intro a
  obtain ⟨r,hr,hd⟩ := balls P hP
  have pick (p : P) := liftOne p (B := closedBall p.val (r p))
    (mem_interior_iff_mem_nhds.mpr (closedBall_mem_nhds _ (hr p)))
    (fun q ne h => disjoint_left.mp (hd ne) (mem_closedBall_self (hr q).le) h) k (a p)
  choose b hb hz using pick
  refine ⟨∑ p, b p, ?_⟩
  funext q
  dsimp only
  rw [map_sum, Finset.sum_eq_single q]
  · exact hb q
  · exact fun p _ h => hz p q h.symm
  · simp
end
end Arche.Lessons.Astra.TopCellsPSurfacesOnTrust1.Balls
