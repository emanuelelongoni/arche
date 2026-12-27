import Arche.Lessons.Astra.TopBundlesLTopologyCategories1.Projective
import Arche.Lessons.Astra.TopBundlesLTopologyCategories1.Classes

import Arche.Lessons.Astra.TopBundlesLTopologyCategories1.Geometry
noncomputable section
namespace Arche.Lessons.Astra.TopBundlesLTopologyCategories1.Deformation
open Arche.Lessons.VectorBundles.Shared Arche.Lessons.VectorBundles.Shared.VBundle
open Arche.Lessons.VectorBundles.Projections Arche.Lessons.VectorBundles.Complement
open Arche.Lessons.Astra.TopBundlesLTopologyCategories1.Projective
open Function
open scoped LinearAlgebra.Projectivization
local notation "I" => unitInterval
variable {K X : Type} [RCLike K] [TopologicalSpace X] {E G F : VBundle.{0,0} K X}


def zone (r : Hom G E) : Set (P G) := {p | r.lin p.base p.line.rep ≠ 0}

lemma scale {A : Type} [AddCommGroup A] [Module K A] {v : A} (hv : v ≠ 0) :
    ∃ a : Kˣ, a • v = (Projectivization.mk K v hv).rep :=
  (Projectivization.mk_eq_mk_iff _ _ _ _ _).mp (Projectivization.mk_rep _)

lemma zone_iff (r : Hom G E) (v : Away G) :
    mk v ∈ zone r ↔ r.lin v.1.base v.1.vec ≠ 0 := by
  obtain ⟨a,ha⟩ := scale (K := K) v.2
  change r.lin _ (Projectivization.mk K v.1.vec v.2).rep ≠ 0 ↔ _
  rw [← ha,Units.smul_def,map_smul,smul_ne_zero_iff]
  exact and_iff_right a.ne_zero

variable [CompactSpace X] [T2Space X]

lemma opened (r : Hom G E) : IsOpen (zone r) := by
  obtain ⟨N,f,hf⟩ := exists_embedding E
  rw [← (quotient G).isOpen_preimage]
  let v := fun z : Away G => f.lin z.1.base (r.lin z.1.base z.1.vec)
  have hv : Continuous v := (trivial_continuous_iff.mp (f.cont.comp (r.cont.comp continuous_subtypeVal))).2
  have e : mk ⁻¹' zone r = {z | v z ≠ 0} := by
    ext z
    exact (zone_iff r z).trans (map_ne_zero_iff _ (hf _)).symm
  rw [e]
  exact isOpen_ne_fun hv continuous_const

def mix (r : Hom G E) (i : Hom E G) (t : I) (x : X) : G.Fib x →ₗ[K] G.Fib x :=
  (1-(t.val : K)) • LinearMap.id + (t.val : K) • ((i.lin x).comp (r.lin x))

lemma mix_cont (r : Hom G E) (i : Hom E G) :
    Continuous fun p : I × G.Total => (⟨p.2.base,mix r i p.1 p.2.base p.2.vec⟩ : G.Total) := by
  obtain ⟨N,f,hf⟩ := exists_embedding G
  obtain ⟨cp,g,hg⟩ := isom_orth f hf
  let p : C(X,Matrix (Fin N) (Fin N) K) := ⟨_,cp⟩
  have hp (x) : p x * p x = p x := (orth_spec _).1
  let u := fun z : I × G.Total =>
    (⟨z.2.base,g.lin z.2.base (mix r i z.1 z.2.base z.2.vec)⟩ : (proj p hp).Total)
  have hu : Continuous u := by
    refine proj_continuous_iff.mpr ⟨G.cont_base.comp continuous_snd,?_⟩
    have h : Continuous (fun z : I × G.Total => (z.1.val : K)) :=
      RCLike.continuous_ofReal.comp (continuous_subtypeVal.comp continuous_fst)
    simp only [u,hg]
    simp only [mix,LinearMap.add_apply,LinearMap.smul_apply,LinearMap.id_apply,
      LinearMap.comp_apply,map_add,map_smul]
    exact ((continuous_const.sub h).smul ((trivial_continuous_iff.mp f.cont).2.comp continuous_snd)).add
      (h.smul ((trivial_continuous_iff.mp (f.cont.comp (i.cont.comp r.cont))).2.comp continuous_snd))
  have e := g.cont_symm.comp hu
  simp only [Function.comp_def,u,LinearEquiv.symm_apply_apply] at e
  exact e

omit [CompactSpace X] [T2Space X] in
lemma mk_lift {V W : Type} [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
    (f : V →ₗ[K] W) {v : V} (hv : v ≠ 0) (h : f (Projectivization.mk K v hv).rep ≠ 0)
    (h' : f v ≠ 0) : Projectivization.mk K _ h = Projectivization.mk K _ h' := by
  obtain ⟨a,e⟩ := scale (K := K) hv
  exact (Projectivization.mk_eq_mk_iff _ _ _ _ _).mpr ⟨a, by rw [← e,Units.smul_def,Units.smul_def,map_smul]⟩

def retract (r : Hom G E) : C(zone r,P E) where
  toFun z := ⟨z.1.base,Projectivization.mk K (r.lin z.1.base z.1.line.rep) z.2⟩
  continuous_toFun := by
    apply ((quotient G).restrictPreimage_isOpen (opened r)).continuous_iff.mpr
    have h := (quotient E).continuous.comp
      ((r.cont.comp (continuous_subtypeVal.comp continuous_subtypeVal)).subtype_mk
        fun z : mk ⁻¹' zone r => (zone_iff r z.1).mp z.2)
    exact h.congr fun z => congrArg (P.mk _) (mk_lift (r.lin z.1.1.base) z.1.2 z.2 _).symm

variable (r : Hom G E) (i : Hom E G) (ri : ∀ x v, r.lin x (i.lin x v) = v)

include ri in
omit [CompactSpace X] [T2Space X] in
lemma safe (t : I) {x : X} {v : G.Fib x} (h : r.lin x v ≠ 0) :
    mix r i t x v ≠ 0 := by
  intro he
  apply h
  have e := congrArg (r.lin x) he
  simp only [mix,LinearMap.add_apply,LinearMap.smul_apply,LinearMap.id_apply,LinearMap.comp_apply,
    map_zero,map_add,map_smul,ri,← add_smul,sub_add_cancel,one_smul] at e
  exact e

include ri in
lemma path_cont :
    Continuous fun p : I × zone r =>
      (⟨p.2.1.base,Projectivization.mk K _ (safe r i ri p.1 p.2.2)⟩ : P G) := by
  apply ((quotient G).restrictPreimage_isOpen (opened r)).continuous_lift_prod_right
  have h := (quotient G).continuous.comp
    (((mix_cont r i).comp (continuous_fst.prodMk
      (continuous_subtypeVal.comp (continuous_subtypeVal.comp continuous_snd)))).subtype_mk
        fun z : I × (mk ⁻¹' zone r) => safe r i ri z.1 ((zone_iff r z.2.1).mp z.2.2))
  exact h.congr fun z => congrArg (P.mk _) (mk_lift (mix r i z.1 z.2.1.1.base)
    z.2.1.2 (safe r i ri _ z.2.2) _).symm

open Arche.Lessons.Singular.Chains
open Arche.Lessons.CharacteristicClasses.Relative
open Arche.Lessons.CharacteristicClasses.ProductPS
open Arche.Lessons.CharacteristicClasses.Power
open Arche.Lessons.Astra.TopBundlesLTopologyCategories1.Geometry Classes

def overId : Hom E (G.pull (ContinuousMap.id X)) :=
  ⟨i.lin,pull_continuous_iff.mpr ⟨E.cont_base,i.cont⟩⟩

def incl (hi : ∀ x, Injective (i.lin x)) : C(P E,P G) := pmap (overId i) hi

def path (ri : ∀ x v, r.lin x (i.lin x v) = v) (hi : ∀ x, Injective (i.lin x)) :
    (val (zone r)).Homotopy ((incl i hi).comp (retract r)) where
  toFun p := ⟨p.2.1.base,Projectivization.mk K _ (safe r i ri p.1 p.2.2)⟩
  continuous_toFun := path_cont r i ri
  map_zero_left z := by
    have h : mix r i 0 z.1.base z.1.line.rep = z.1.line.rep := by simp [mix]
    exact congrArg (P.mk z.1.base) ((Projectivization.mk_eq_mk_iff _ _ _
      (safe r i ri 0 z.2) z.1.line.rep_ne_zero).mpr ⟨1, by rw [one_smul,h]⟩ |>.trans z.1.line.mk_rep)
  map_one_left z := by
    have h : mix r i 1 z.1.base z.1.line.rep = i.lin _ (r.lin _ z.1.line.rep) := by simp [mix]
    exact congrArg (P.mk z.1.base) ((Projectivization.mk_eq_mk_iff _ _ _ (safe r i ri 1 z.2)
      ((map_ne_zero_iff _ (hi _)).mpr z.2)).mpr ⟨1, by rw [one_smul,h]⟩)

def fst (E F : VBundle.{0,0} K X) : Hom (E.sum F) E :=
  ⟨fun _ => LinearMap.fst _ _ _,(sum_continuous_iff (E := E) (F := F) |>.mp continuous_id).1⟩
def snd (E F : VBundle.{0,0} K X) : Hom (E.sum F) F :=
  ⟨fun _ => LinearMap.snd _ _ _,(sum_continuous_iff (E := E) (F := F) |>.mp continuous_id).2⟩
def inl (E F : VBundle.{0,0} K X) : Hom E (E.sum F) :=
  ⟨fun _ => LinearMap.inl _ _ _,sum_continuous_iff.mpr ⟨continuous_id,(zero_cont F).comp E.cont_base⟩⟩
def inr (E F : VBundle.{0,0} K X) : Hom F (E.sum F) :=
  ⟨fun _ => LinearMap.inr _ _ _,sum_continuous_iff.mpr ⟨(zero_cont E).comp F.cont_base,continuous_id⟩⟩
def left (E F : VBundle.{0,0} K X) := incl (inl E F) (fun _ _ _ h => congrArg Prod.fst h)
def right (E F : VBundle.{0,0} K X) := incl (inr E F) (fun _ _ _ h => congrArg Prod.snd h)

omit [CompactSpace X] [T2Space X] in
lemma left_iso (E F : VBundle.{0,0} K X) : Isom (L E) ((L (E.sum F)).pull (left E F)) :=
  iso_pmap (overId (inl E F)) (fun _ _ _ h => congrArg Prod.fst h)
omit [CompactSpace X] [T2Space X] in
lemma right_iso (E F : VBundle.{0,0} K X) : Isom (L F) ((L (E.sum F)).pull (right E F)) :=
  iso_pmap (overId (inr E F)) (fun _ _ _ h => congrArg Prod.snd h)

set_option maxHeartbeats 800000 in
theorem sumLaw {R : Type} [CommRing R] {d k l : ℕ}
    {aG : HC R (P (E.sum F)) ∅ d} {aE : HC R (P E) ∅ d} {aF : HC R (P F) ∅ d}
    (l₁ : pul (left E F) d aG = aE) (l₂ : pul (right E F) d aG = aF)
    (hd : (-1:R)^d = 1) {c e f : Coeff R X d}
    (hc : Characteristic (π E) aE k c) (he : Characteristic (π F) aF l e)
    (hf : Characteristic (π (E.sum F)) aG (k+l) f) (fr : Free (π (E.sum F)) aG (k+l)) :
    f = convolution c e := by
  have cover : zone (fst E F) ∪ zone (snd E F) = Set.univ := by
    apply Set.eq_univ_of_forall
    intro p
    by_cases h : p.line.rep.1 = 0
    · exact Or.inr (fun h' => p.line.rep_ne_zero (Prod.ext h h'))
    exact Or.inl h
  let D : Deform (π (E.sum F)) aG (π E) aE (zone (fst E F)) :=
    ⟨left E F,ContinuousMap.ext fun _ => rfl,l₁,retract (fst E F),path (fst E F) (inl E F) (fun _ _ => rfl) (fun _ _ _ h => congrArg Prod.fst h)⟩
  let D₂ : Deform (π (E.sum F)) aG (π F) aF (zone (snd E F)) :=
    ⟨right E F,ContinuousMap.ext fun _ => rfl,l₂,retract (snd E F),path (snd E F) (inr E F) (fun _ _ => rfl) (fun _ _ _ h => congrArg Prod.snd h)⟩
  exact whitney (opened (fst E F)) (opened (snd E F)) cover D D₂ hd hc he hf fr
end Arche.Lessons.Astra.TopBundlesLTopologyCategories1.Deformation
