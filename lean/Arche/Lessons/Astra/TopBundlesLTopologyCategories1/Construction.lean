import Arche.Lessons.Astra.TopBundlesLTopologyCategories1.Variable
import Arche.Lessons.Astra.TopBundlesLTopologyCategories1.Deformation

noncomputable section
namespace Arche.Lessons.Astra.TopBundlesLTopologyCategories1.Construction
open Arche.Lessons.VectorBundles.Shared Arche.Lessons.VectorBundles.Shared.VBundle
open Arche.Lessons.CharacteristicClasses.Relative
open Arche.Lessons.CharacteristicClasses.ProductPS
open Arche.Lessons.CharacteristicClasses.Power
open Arche.Lessons.Astra.TopBundlesLTopologyCategories1.Geometry
open Classes Projective Variable Deformation

structure Input (K R : Type) [RCLike K] [CommRing R] (d : ℕ) where
  positive : 0 < d
  sign : (-1:R)^d = 1
  a : ∀ {X : Type} [TopologicalSpace X] (E : VBundle.{0,0} K X), HC R (P E) ∅ d
  pull : ∀ {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {E : VBundle.{0,0} K X} {F : VBundle.{0,0} K Y} (φ : C(P F,P E)),
    Isom (L F) ((L E).pull φ) → pul φ d (a E) = a F
  free : ∀ {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
    (E : VBundle.{0,0} K X) (m : ℕ), E.HasRank (m+1) → Free (π E) (a E) (m+1)

variable {K R X Y : Type} [RCLike K] [CommRing R] {d : ℕ}
  [TopologicalSpace X] [CompactSpace X] [T2Space X]
  [TopologicalSpace Y] [CompactSpace Y] [T2Space Y]
  (u : Input K R d)

lemma freeAll (E : VBundle.{0,0} K X) (k : ℕ) (h : E.HasRank k) :
    Free (π E) (u.a E) k := by
  cases k with
  | succ m => exact u.free E m h
  | zero =>
    have : IsEmpty (P E) := ⟨fun x => by
      have hh := x.line.submodule.finrank_le
      rw [x.line.finrank_submodule,h x.base] at hh
      omega⟩
    intro n z
    refine ⟨fun _ => 0,⟨fun _ _ => rfl,?_⟩,fun b _ => funext fun i => i.elim0⟩
    exact (empty_zero _).trans (empty_zero _).symm

def coeff (E : VBundle.{0,0} K X) (k : ℕ) (h : E.HasRank k) : Coeff R X d :=
  (Classes.unique (freeAll u E k h)).choose

lemma spec (E : VBundle.{0,0} K X) (k : ℕ) (h : E.HasRank k) :
    Characteristic (π E) (u.a E) k (coeff u E k h) :=
  (Classes.unique (freeAll u E k h)).choose_spec.1

lemma maps {E : VBundle.{0,0} K X} {F : VBundle.{0,0} K Y} {k : ℕ}
    (h : E.HasRank k) (g : F.HasRank k) (f : C(Y,X)) (e : Iso F (E.pull f)) :
    coeff u F k g = pullCoeff f (coeff u E k h) := by
  apply (Classes.unique (freeAll u F k g)).unique (spec u F k g)
  have z := Classes.natural (spec u E k h) (induced e) (π F) f (ContinuousMap.ext fun _ => rfl)
  rw [u.pull _ (induced_iso e)] at z
  exact z

def constant (u : Input K R d) : ConstantRule K R d where
  apply := coeff u
  iso := by
    intro X _ _ _ E F k h g eq
    obtain ⟨e⟩ := eq
    exact (maps u g h (ContinuousMap.id X) (e.trans (pullId F).symm)).trans (pull_id' _)
  natural := fun f E k h => maps u h (h.pull f) f (Iso.refl _)
  sum := fun E F k l h g s => sumLaw (u.pull _ (left_iso E F)) (u.pull _ (right_iso E F))
    u.sign (spec u E k h) (spec u F l g) (spec u _ _ s) (freeAll u _ _ s)
  finite := fun E k h => (spec u E k h).2.1

theorem build (u : Input K R d) :
    ∃ r : VariableRule K R d, ∀ {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
      (E : VBundle.{0,0} K X) (k : ℕ), E.HasRank k → Characteristic (π E) (u.a E) k (r.apply E) := by
  refine ⟨Variable.extend (constant u),?_⟩
  intro X _ _ _ E k h
  rw [extend_eq _ _ h]
  exact spec u E k h

end Arche.Lessons.Astra.TopBundlesLTopologyCategories1.Construction
