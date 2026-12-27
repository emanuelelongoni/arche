import Arche.Lessons.Astra.TopBundlesLTopologyCategories1.Glue

noncomputable section
namespace Arche.Lessons.Astra.TopBundlesLTopologyCategories1.Cover
open Arche.Lessons.CharacteristicClasses
open Function Arche.Lessons.Singular Arche.Lessons.Singular.Pairs Arche.Lessons.Singular.Chains
open Arche.Lessons.CharacteristicClasses.Cochains hiding rep
open Arche.Lessons.CharacteristicClasses.Relative
open Arche.Lessons.CharacteristicClasses.Cup hiding one
open Arche.Lessons.CharacteristicClasses.Cohomology
variable {R : Type} [CommRing R] {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
open ProductPS MV Power Iterate
variable {n d i k : ℕ} {U V : Set Y}

open Glue

variable {X' Y' : Type} [TopologicalSpace X'] [TopologicalSpace Y']

lemma transfer {π : C(X,Y)} {ρ : C(X',Y')} {a : HC R X ∅ d} {b : HC R X' ∅ d}
    (f : X' ≃ₜ X) (g : Y' ≃ₜ Y)
    (square : π.comp f.toContinuousMap = g.toContinuousMap.comp ρ)
    (ha : pul f.toContinuousMap _ a = b) (fr : Free ρ b k) : Free π a k := by
  intro n z
  have bij (j : ℕ) : Bijective (pul (R := R) g.toContinuousMap j) :=
    pull_homeo g.toContinuousMap g.symm.toContinuousMap (ContinuousMap.ext g.apply_symm_apply)
      (ContinuousMap.ext g.symm_apply_apply) _ (Set.mapsTo_empty _ _) _
  have inj : Injective (pul (R := R) f.toContinuousMap n) :=
    (pull_homeo f.toContinuousMap f.symm.toContinuousMap (ContinuousMap.ext f.apply_symm_apply)
      (ContinuousMap.ext f.symm_apply_apply) _ (Set.mapsTo_empty _ _) _).1
  have eq (c : ∀ i : Fin k, HC R Y ∅ (n-d*i)) :
      pul f.toContinuousMap n (∑ i : Fin k,term π a n i (c i)) =
        ∑ i : Fin k,term ρ b n i (pul g.toContinuousMap _ (c i)) := by
    rw [map_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [pul_term,ha,square,term_pre]
  obtain ⟨t,⟨low,ht⟩,hu⟩ := fr n (pul f.toContinuousMap n z)
  choose c hc using fun i => (bij _).2 (t i)
  refine ⟨c,⟨fun i hi => (bij _).1 ((hc i).trans ((low i hi).trans (map_zero _).symm)),?_⟩,?_⟩
  · apply inj
    rw [eq,ht]
    exact Finset.sum_congr rfl fun i _ => by rw [hc]
  · rintro y ⟨lo,e⟩
    have t' := hu (fun i => pul g.toContinuousMap _ (y i))
      ⟨fun i hi => by dsimp only; rw [lo i hi,map_zero],(congrArg _ e).trans (eq y)⟩
    exact funext fun i => (bij _).1 ((congrFun t' i).trans (hc i).symm)

def inside {A B : Set Y} (h : A ⊆ B) : A ≃ₜ (val B ⁻¹' A) where
  toFun x := ⟨⟨x.1,h x.2⟩,x.2⟩
  invFun x := ⟨x.1.1,x.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

variable {π : C(X,Y)} {a : HC R X ∅ d}

lemma smaller (h : U ⊆ V) (g : Good π a k U) :
    Good (overMap π V) (rest R (π ⁻¹' V) _ a) k (val V ⁻¹' U) := by
  let e : (π ⁻¹' U) ≃ₜ (overMap π V ⁻¹' (val V ⁻¹' U)) :=
    inside (Set.preimage_mono (f := π) h)
  refine transfer (π := overMap (overMap π V) (val V ⁻¹' U)) (ρ := overMap π U)
    (b := rest R (π ⁻¹' U) d a) e (inside h) rfl ?_ g
  unfold rest pul
  rw [pull_comp _ _ _ _ (Set.mapsTo_empty _ _),pull_comp _ _ _ _ (Set.mapsTo_empty _ _)]
  rfl

set_option maxHeartbeats 700000 in
lemma together (u : IsOpen U) (v : IsOpen V)
    (gu : Good π a k U) (gv : Good π a k V) (gw : Good π a k (U ∩ V)) :
    Good π a k (U ∪ V) := by
  let j := val (U ∪ V)
  have c : MV.Cover (j ⁻¹' U) (j ⁻¹' V) :=
    ⟨u.preimage j.continuous,v.preimage j.continuous,Set.eq_univ_of_forall fun x => x.2⟩
  exact glue (overMap π (U ∪ V)) (rest R (π ⁻¹' (U ∪ V)) _ a) c (smaller Set.subset_union_left gu) (smaller Set.subset_union_right gv)
    (by rw [← Set.preimage_inter]; exact smaller (Set.inter_subset_left.trans Set.subset_union_left) gw)

lemma goodEmpty (π : C(X,Y)) (a : HC R X ∅ d) (k : ℕ) : Good π a k ∅ := by
  have : IsEmpty (π ⁻¹' (∅ : Set Y)) := ⟨fun x => x.2⟩
  intro n z
  exact ⟨0,⟨fun _ _ => rfl,by rw [empty_zero z];simp⟩,fun b _ => funext fun i => empty_zero _⟩

set_option maxHeartbeats 550000 in
lemma finite (s : Finset (Set Y)) (op : ∀ U ∈ s, IsOpen U)
    (ok : ∀ U ∈ s, ∀ T, IsOpen T → T ⊆ U → Good π a k T)
    (cov : ∀ x, ∃ U ∈ s, x ∈ U) : Free π a k := by
  classical
  suffices aux : ∀ W : Set Y, IsOpen W → Good π a k (W ∩ ⋃ U ∈ s, U) by
    have h := aux Set.univ isOpen_univ
    have e : (⋃ U ∈ s, U) = Set.univ := by
      apply Set.eq_univ_of_forall
      intro x
      obtain ⟨U,hU,hx⟩ := cov x
      exact Set.mem_iUnion₂.mpr ⟨U,hU,hx⟩
    rw [Set.univ_inter,e] at h
    let t : Homeomorph (π ⁻¹' (Set.univ : Set Y)) X :=
      { toFun := Subtype.val, invFun := fun x => ⟨x,Set.mem_univ _⟩
        left_inv := fun _ => rfl, right_inv := fun _ => rfl
        continuous_toFun := continuous_subtypeVal, continuous_invFun := by fun_prop }
    refine transfer (π := π) (ρ := overMap π Set.univ) (a := a)
      (b := rest R (π ⁻¹' Set.univ) d a) t (Homeomorph.Set.univ Y) ?_ ?_ h
    · exact ContinuousMap.ext (fun _ => rfl)
    · have j : t.toContinuousMap = val (π ⁻¹' Set.univ) := ContinuousMap.ext fun _ => rfl
      rw [j]
  clear cov
  induction s using Finset.induction_on with
  | empty =>
    intro W _
    simpa using goodEmpty π a k
  | @insert U s _ ih =>
    intro W ow
    have u := op U (by simp)
    have hs (T) (ht : T ∈ s) := op T (Finset.mem_insert_of_mem ht)
    have prev := ih hs (fun T ht => ok T (Finset.mem_insert_of_mem ht))
    have ot : IsOpen (W ∩ ⋃ T ∈ s, T) :=
      ow.inter (isOpen_iUnion fun T => isOpen_iUnion (fun ht => hs T ht))
    rw [Finset.set_biUnion_insert,Set.inter_union_distrib_left]
    exact together (ow.inter u) ot (ok U (by simp) _ (ow.inter u) Set.inter_subset_right)
      (prev W ow) (ok U (by simp) _ ((ow.inter u).inter ot)
        (Set.inter_subset_left.trans Set.inter_subset_right))

end Arche.Lessons.Astra.TopBundlesLTopologyCategories1.Cover
