import Arche.Lessons.Astra.TopCellsPSurfacesOnTrust1.Balls
import Arche.Lessons.Astra.TopCellsPSurfacesOnTrust1.Split

namespace Arche.Lessons.Astra.TopCellsPSurfacesOnTrust1.Relative

noncomputable section
open CategoryTheory Limits AlgebraicTopology TauCeti Shared Set
variable {n : ℕ}

abbrev pair (P : Set (E n)) := TopPair.ofSubset (Pᶜ : Set (TopCat.of (E n)))

/-- Boundary for a pair with contractible ambient space. -/
def red (P : Set (E n)) (j : ℕ) :
    localHomology (A := ModuleCat.{0} ℤ) Z P (j+1) ≅ (reducedSingularHomologyFunctor (C := ModuleCat.{0} ℤ) Z j).obj (TopCat.of ↥(Pᶜ)) :=
  haveI : ContractibleSpace (pair P).fst := inferInstanceAs (ContractibleSpace (E n))
  asIso ((pair P).reducedSingularHomologyδ Z j)

def boundary (P : Set (E n)) (j : ℕ) :
    localHomology (A := ModuleCat.{0} ℤ) Z P (j+2) ≅ (H (j+1)).obj (TopCat.of ↥(Pᶜ)) :=
  red P (j+1) ≪≫ (reducedSingularHomologySuccIso Z j).app _

lemma commute (P : Set (E n)) (p : P) (j : ℕ) :
    (boundary P j).hom ≫ (H (j+1)).map (TopCat.ofHom (keep P p)) =
      Balls.res P p (j+2) ≫ (boundary {p.val} j).hom := by
  let f : pair P ⟶ pair {p.val} :=
    TopPair.ofSubsetMap (𝟙 (TopCat.of (E n))) (compl_subset_compl.mpr
      (singleton_subset_iff.mpr p.property))
  have eq : TopPair.Hom.snd f = TopCat.ofHom (keep P p) := TopCat.ext fun _ => rfl
  have nat := TopPair.reducedSingularHomologyδ_naturality Z f (j+1)
  rw [eq] at nat
  unfold boundary
  simp only [Iso.trans_hom, Iso.app_hom, Category.assoc]
  rw [← (reducedSingularHomologySuccIso Z j).hom.naturality, ← Category.assoc]
  exact congrArg (fun z => z ≫ (reducedSingularHomologySuccIso Z j).hom.app _) nat

/-- Relative classes are detected by all the one-point restrictions. -/
def split (P : Set (E n)) (hp : P.Finite) (k : ℕ) :
    localHomology (A := ModuleCat.{0} ℤ) Z P k ≃+ ((p : P) → localHomology (A := ModuleCat.{0} ℤ) Z {p.val} k) :=
  AddEquiv.ofBijective (AddMonoidHom.pi fun p : P => (Balls.res P p k).hom.toAddMonoidHom)
    ⟨Split.inj P hp k,Balls.onto P hp k⟩

lemma off (P : Set (E n)) (hp : P.Finite) {k : ℕ} (hk : k ≠ n) :
    Subsingleton (localHomology (A := ModuleCat.{0} ℤ) Z P k) := by
  have h (p : P) : IsZero (localHomology (A := ModuleCat.{0} ℤ) Z {p.val} k) :=
    isZero_singularHomology_complSingleton_of_ne Z (chartAt (E n) p.val)
      (mem_chart_source (E n) p.val) (by simp [E]) hk
  have ss (p : P) : Subsingleton (localHomology (A := ModuleCat.{0} ℤ) Z {p.val} k) :=
    ModuleCat.isZero_iff_subsingleton.mp (h p)
  exact (split P hp k).injective.subsingleton

lemma vanish (P : Set (E n)) (hp : P.Finite) {j : ℕ} (hj : j + 1 ≠ n) :
    Subsingleton ((reducedSingularHomologyFunctor (C := ModuleCat.{0} ℤ) Z j).obj (TopCat.of ↥(Pᶜ))) := by
  have := off P hp hj
  exact (red P j).toLinearEquiv.symm.injective.subsingleton

lemma positive (P : Set (E n)) (hp : P.Finite) {j : ℕ} (hj : j + 2 ≠ n) :
    Subsingleton ((H (j+1)).obj (TopCat.of ↥(Pᶜ))) := by
  have := off P hp hj
  exact (boundary P j).toLinearEquiv.symm.injective.subsingleton

def point (p : E (n+2)) :
    (H (n+1)).obj (TopCat.of ↥({p}ᶜ : Set (E (n+2)))) ≃ₗ[ℤ] ℤ :=
  (boundary {p} n).toLinearEquiv.symm.trans
    (localHomologySingletonLinearEquiv Z (E := E (n+2)) (by simp [E])
      (LinearEquiv.refl ℤ ℤ) p)

def coordinates (P : Set (E (n+2))) (hp : P.Finite) :
    (H (n+1)).obj (TopCat.of ↥(Pᶜ)) ≃+ (P → ℤ) :=
  (boundary P n).toLinearEquiv.toAddEquiv.symm.trans ((split P hp (n+2)).trans
    (AddEquiv.piCongrRight fun p : P =>
      (boundary {p.val} n).toLinearEquiv.toAddEquiv.trans (point p.val).toAddEquiv))

lemma component (P : Set (E (n+2))) (hp : P.Finite)
    (a : (H (n+1)).obj (TopCat.of ↥(Pᶜ))) (p : P) :
    coordinates P hp a p = point p.val (((H (n+1)).map (TopCat.ofHom (keep P p))).hom a) := by
  obtain ⟨b,rfl⟩ := (boundary P n).toLinearEquiv.toAddEquiv.surjective a
  unfold coordinates
  rw [AddEquiv.trans_apply,AddEquiv.symm_apply_apply]
  exact congrArg (point p.val)
    (congrArg (fun f => ModuleCat.Hom.hom f b) (commute P p n).symm)
end
end Arche.Lessons.Astra.TopCellsPSurfacesOnTrust1.Relative
