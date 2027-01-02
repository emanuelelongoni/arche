import Arche.Lessons.Astra.TopBundlesLTopologyCategories1.Construction
import Arche.Lessons.Astra.TopBundlesLTopologyCategories1.Bundle
import Arche.Lessons.Astra.TopBundlesLTopologyCategories1.Regrade

noncomputable section
namespace Arche.Lessons.Astra.TopBundlesLTopologyCategories1.Characteristic
open Function Arche.Lessons.VectorBundles.Shared Arche.Lessons.VectorBundles.Shared.VBundle
open Arche.Lessons.VectorBundles.Cocycles Arche.Lessons.CharacteristicClasses
open Power Relative RealClass ComplexClass ProductPS
open Projective Variable Construction Classes Splitting

variable {X Y K R : Type} [TopologicalSpace X] [TopologicalSpace Y] [RCLike K] [CommRing R]
variable {d : ℕ}

def real : Input ℝ (ZMod 2) 1 where
  positive := one_pos
  sign := by decide
  a := Bundle.real
  pull := by
    intro X Y _ _ E F φ h
    exact ((w₁_iso (Projective.rank F) ((Projective.rank E).pull φ) h.some).trans
      (w₁_pull _ _ (Set.mapsTo_empty _ _))).symm
  free := fun E _ h => Bundle.realFree E (Bundle.atlas h)

def complex : Input ℂ ℤ 2 where
  positive := by decide
  sign := by decide
  a := Bundle.complex
  pull := by
    intro X Y _ _ E F φ h
    unfold Bundle.complex
    rw [map_neg]
    exact congrArg Neg.neg ((c₁_iso (Projective.rank F) ((Projective.rank E).pull φ) h.some).trans
      (c₁_pull _ _ (Set.mapsTo_empty _ _))).symm
  free := fun E _ h => Bundle.complexFree E (Bundle.atlas h)

lemma lineIso (E : VBundle.{0,0} K X) (h : E.HasRank 1) : Isom (L E) (E.pull (π E)) := by
  apply isom_of_bijective (Geometry.inclusion E)
  intro x
  exact ⟨Geometry.inclusion_inj E x,
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      ((Projective.rank E x).trans ((h.pull (π E)) x).symm)).mp (Geometry.inclusion_inj E x)⟩

lemma lines (u : Input K R d) : Lines K R d := by
  intro X _ _ _ n E h
  exact ⟨P E,inferInstance,inferInstance,inferInstance,π E,u.a E,L E,Geometry.inclusion E,
    u.free E n h,Projective.rank E,Geometry.inclusion_inj E⟩

def total (u : Input K R d) (r : VariableRule K R d) : Rule K R :=
  Regrade.rule u.positive ⟨r.apply,r.iso,r.natural,r.sum⟩

def Spec (u : Input K R d) (r : VariableRule K R d) : Prop :=
  (∀ {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
    (E : VBundle.{0,0} K X) (k : ℕ), E.HasRank k →
    Characteristic (π E) (u.a E) k (r.apply E) ∧
      ∀ c, Characteristic (π E) (u.a E) k c → c = r.apply E) ∧
  (∀ {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
    (E : VBundle.{0,0} K X), IsTrivial E →
    r.apply E 0 = one R X ∧ ∀ n, 0 < n → r.apply E n = 0) ∧
  (∀ {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
    (E : VBundle.{0,0} K X), ∃ k : ℕ, ∀ n, k < n → (total u r).apply E n = 0) ∧
  ∀ c' : Rule K R, (∀ {Y : Type} [TopologicalSpace Y] [CompactSpace Y] [T2Space Y]
    (A : VBundle.{0,0} K Y), A.HasRank 1 → (total u r).apply A = c'.apply A) →
    ∀ {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
    (E : VBundle.{0,0} K X), (∀ x, 0 < Module.finrank K (E.Fib x)) →
      (total u r).apply E = c'.apply E

theorem all (u : Input K R d) : ∃ r : VariableRule K R d, Spec u r := by
  obtain ⟨r,s⟩ := Construction.build u
  refine ⟨r,?_,?_,?_,?_⟩
  · intro X _ _ _ E k h
    exact ⟨s E k h,fun c hc =>
      (Classes.unique (freeAll u E k h)).unique hc (s E k h)⟩
  · intro X _ _ _ E h
    obtain ⟨k,he⟩ := h
    let f : C(X,PUnit) := .const _ PUnit.unit
    have eq : Isom E ((VBundle.trivial K PUnit k).pull f) :=
      he.trans ⟨(pullTrivial f k).symm⟩
    refine ⟨(s E k (he.symm.hasRank (trivial_hasRank k))).1,fun n hn => ?_⟩
    rw [r.iso eq,r.natural]
    exact Classes.trivial u.positive f n hn
  · intro X _ _ _ E
    obtain ⟨k,hk⟩ := r.finite E
    exact ⟨d*k,Regrade.finite (r.apply E) hk⟩
  · intro c' h X _ _ _ E he
    exact Gluing.determineAll (lines u) _ _ h E he

attribute [local instance] Geometry.ps_compact Geometry.ps_t2

theorem certificate :
    (∃ w : VariableRule ℝ (ZMod 2) 1, Spec real w ∧
      (∀ {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
        (E : VBundle.{0,0} ℝ X) (h : E.HasRank 1), w.apply E 1 = w₁ E h) ∧
      ∀ n, w.apply (Taut.taut ℝ n) 1 = Taut.realA n ∧
        (1 ≤ n → Bijective (fun r : ZMod 2 => r • Taut.realA n))) ∧
    (∃ c : VariableRule ℂ ℤ 2, Spec complex c ∧
      ∀ {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
        (E : VBundle.{0,0} ℂ X) (h : E.HasRank 1), c.apply E 1 = c₁ E h) := by
  constructor
  · obtain ⟨w,hw⟩ := all real
    have lineR {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
        (E : VBundle.{0,0} ℝ X) (h : E.HasRank 1) : w.apply E 1 = w₁ E h := by
      have e : real.a E = -pul (π E) _ (w₁ E h) := by
        rw [show -pul (π E) _ (w₁ E h) = pul (π E) _ (w₁ E h) by
          rw [← neg_one_smul (ZMod 2),show (-1 : ZMod 2) = 1 by decide,one_smul]]
        exact (w₁_iso (Projective.rank E) (h.pull (π E)) (lineIso E h).some).trans
          (w₁_pull _ _ (Set.mapsTo_empty _ _))
      exact Classes.line (hw.1 E 1 h).1 (freeAll real E 1 h) _ e
    refine ⟨w,hw,@lineR,fun n => ⟨lineR _ Taut.rank,fun hn => ?_⟩⟩
    have h := (RingPS.real_ring n).1 1 hn
    simpa only [Classes.pw_one, Classes.shift] using h
  · obtain ⟨c,hc⟩ := all complex
    refine ⟨c,hc,?_⟩
    intro X _ _ _ E h
    have e : complex.a E = -pul (π E) _ (c₁ E h) := congrArg Neg.neg
      ((c₁_iso (Projective.rank E) (h.pull (π E)) (lineIso E h).some).trans
        (c₁_pull _ _ (Set.mapsTo_empty _ _)))
    exact Classes.line (hc.1 E 1 h).1 (freeAll complex E 1 h) _ e

end Arche.Lessons.Astra.TopBundlesLTopologyCategories1.Characteristic
