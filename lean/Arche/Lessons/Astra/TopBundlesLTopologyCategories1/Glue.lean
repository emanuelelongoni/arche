import Arche.Lessons.CharacteristicClasses.ProductPS
import Arche.Lessons.ExactSequences.Five
import Arche.Lessons.Astra.TopBundlesLTopologyCategories1.MV
noncomputable section
namespace Arche.Lessons.Astra.TopBundlesLTopologyCategories1.Glue
open Arche.Lessons.CharacteristicClasses
open Function Arche.Lessons.Singular Arche.Lessons.Singular.Pairs Arche.Lessons.Singular.Chains
open Arche.Lessons.CharacteristicClasses.Cochains hiding rep
open Arche.Lessons.CharacteristicClasses.Relative
open Arche.Lessons.CharacteristicClasses.Cup hiding one
open Arche.Lessons.CharacteristicClasses.Cohomology
variable {R : Type} [CommRing R] {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
open ProductPS MV Power Iterate
variable {n d i k : ℕ} {U V : Set Y}


def evaluate (π : C(X,Y)) (a : HC R X ∅ d) (k n : ℕ) : W R d k Y n →ₗ[R] HC R X ∅ n where
  toFun b := ∑ i : Fin k, term π a n i (b.val i)
  map_add' x y := by simp only [Submodule.coe_add,Pi.add_apply,map_add,Finset.sum_add_distrib]
  map_smul' r x := by simp only [Submodule.coe_smul,Pi.smul_apply,map_smul,Finset.smul_sum,RingHom.id_apply]

lemma free_iff (π : C(X,Y)) (a : HC R X ∅ d) :
    Free π a k ↔ ∀ n, Bijective (evaluate π a k n) := by
  constructor
  · intro h n
    constructor
    · intro x y eq
      obtain ⟨b,_,hu⟩ := h n (evaluate π a k n x)
      exact Subtype.ext ((hu _ ⟨x.property,rfl⟩).trans (hu _ ⟨y.property,eq⟩).symm)
    · intro z
      obtain ⟨b,⟨hb,hz⟩,_⟩ := h n z
      exact ⟨⟨b,hb⟩,hz.symm⟩
  · intro h n z
    obtain ⟨b,hb⟩ := (h n).2 z
    exact ⟨b.val,⟨b.property,hb.symm⟩,fun y hy =>
      congrArg Subtype.val ((h n).1 (a₁ := ⟨y,hy.1⟩) (hy.2.symm.trans hb.symm))⟩

variable (π : C(X,Y)) (a : HC R X ∅ d)

def localEval (U : Set Y) (k n : ℕ) :=
  evaluate (overMap π U) (rest R (π ⁻¹' U) _ a) k n

def pairEval (U V : Set Y) (k n : ℕ) :=
  (localEval π a U k n).prodMap (localEval π a V k n)

lemma term_pre (ψ : C(Y,Z)) (i : ℕ) (b : HC R Z ∅ (n-d*i)) :
    term π a n i (pul ψ _ b) = term (ψ.comp π) a n i b := by
  by_cases h : d*i ≤ n
  · rw [term_eq _ _ h,term_eq _ _ h]
    exact congrArg (fun s => ab _ s _) (pull_comp π ψ _ _ (Set.mapsTo_empty _ _) _ b)
  · rw [term,term,dite_eq_right h,dite_eq_right h];rfl

lemma restrictEval (U : Set Y) (b : W R d k Y n) :
    localEval π a U k n (rMap R d k U n b) = rest R (π ⁻¹' U) _ (evaluate π a k n b) := by
  change (∑ i : Fin k, term (overMap π U) (pul (val _) d a) n i (pul (val U) _ (b.val i))) =
    pul (val (π ⁻¹' U)) n (∑ i : Fin k, term π a n i (b.val i))
  rw [map_sum]
  exact Finset.sum_congr rfl (fun i _ => (term_pre _ _ _ _ _).trans (pul_term _ _ _ _ _).symm)

lemma bothEval (U V : Set Y) (b : W R d k Y n) :
    pairEval π a U V k n (MV.both R d k U V n b) =
      toBoth R (π ⁻¹' U) (π ⁻¹' V) n (evaluate π a k n b) :=
  Prod.ext (restrictEval π a U b) (restrictEval π a V b)

lemma includeEval (h : V ⊆ U) (b : W R d k U n) :
    (∑ i : Fin k, term (overMap π V) (rest R (π ⁻¹' V) d a) n i
      (pul (Small.incl h) _ (b.val i))) =
      pul (Small.incl (Set.preimage_mono (f := π) h)) _ (localEval π a U k n b) := by
  let j := Small.incl (Set.preimage_mono (f := π) h)
  change _ = pul j n (∑ i : Fin k, term (overMap π U) (rest R (π ⁻¹' U) d a) n i (b.val i))
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [term_pre,pul_term]
  have eq : pul j d (rest R (π ⁻¹' U) d a) = rest R (π ⁻¹' V) d a :=
    pull_comp j (val _) _ _ (Set.mapsTo_empty _ _) _ a
  rw [eq]
  rfl

lemma diffEval (U V : Set Y) (b : W R d k U n × W R d k V n) :
    localEval π a (U ∩ V) k n (diff R d k U V n b) =
      minus R (π ⁻¹' U) (π ⁻¹' V) n (pairEval π a U V k n b) := by
  have aux {Y : Type} [TopologicalSpace Y] (U V : Set Y) (n : ℕ) (p : HC R U ∅ n × HC R V ∅ n) :
      minus R U V n p = pul (Small.incl Set.inter_subset_left) n p.1 -
        pul (Small.incl Set.inter_subset_right) n p.2 := by rw [sub_eq_add_neg];rfl
  change (∑ i : Fin k, term (overMap π (U ∩ V)) (rest R (π ⁻¹' (U ∩ V)) d a) n i
    (minus R U V _ (b.1.val i,b.2.val i))) = _
  simp only [aux,map_sub,Finset.sum_sub_distrib]
  exact congrArg₂ (· - ·) (includeEval π a Set.inter_subset_left b.1)
    (includeEval π a Set.inter_subset_right b.2)

lemma Dterm (c : Cover U V) (h : d*i ≤ n) (b : HC R ↥(U ∩ V) ∅ (n-d*i)) :
    term π a (n+1) i (shifted R c n (d*i) b) =
      D R (c.pre π) n (term (overMap π (U ∩ V)) (rest R (π ⁻¹' (U ∩ V)) d a) n i b) := by
  rw [term_eq _ _ (h.trans (Nat.le_succ _)),term_eq _ _ h,← pul_pw]
  have aux (m : ℕ) (e : n-d*i+1 = m) (l : m + d*i = n+1) :
      let f : HC R ↥(U ∩ V) ∅ (n-d*i) →ₗ[R] HC R Y ∅ m := e ▸ D R c (n-d*i)
      ab l (pul π _ (f b)) (pw a i) =
        D R (c.pre π) n (ab (Nat.sub_add_cancel h)
          (pul (overMap π (U ∩ V)) _ b) (rest R (π ⁻¹' (U ∩ V)) _ (pw a i))) := by
    subst m
    dsimp only
    exact (congrArg (fun x => ab l x (pw a i)) (MV.natural c π b).symm).trans
      (MV.times (c.pre π) (Nat.sub_add_cancel h) l _ _).symm
  rw [shifted,dite_eq_left h]
  exact aux _ _ _

lemma boundEval (c : Cover U V) (b : W R d k ↥(U ∩ V) n) :
    evaluate π a k (n+1) (boundary R d k c n b) =
      D R (c.pre π) n (localEval π a (U ∩ V) k n b) := by
  change (∑ i : Fin k, term π a (n+1) i (shifted R c n (d*i) (b.val i))) =
    D R (c.pre π) n (∑ i : Fin k, term (overMap π (U ∩ V)) (rest R (π ⁻¹' (U ∩ V)) d a) n i (b.val i))
  erw [map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases hi : d*i ≤ n
  · exact Dterm π a c hi _
  · rw [b.property i (lt_of_not_ge hi),map_zero,map_zero,map_zero]
    exact (map_zero (D R (c.pre π) n)).symm

def Good (k : ℕ) (U : Set Y) := Free (overMap π U) (rest R (π ⁻¹' U) _ a) k

set_option maxHeartbeats 2000000 in
lemma glue (c : Cover U V) (u : Good π a k U) (v : Good π a k V)
    (w : Good π a k (U ∩ V)) : Free π a k := by
  have pm (n : ℕ) : Bijective (pairEval π a U V k n) :=
    Function.Bijective.prodMap ((free_iff _ _).mp u n) ((free_iff _ _).mp v n)
  have wm (n : ℕ) : Bijective (localEval π a (U ∩ V) k n) := (free_iff _ _).mp w n
  have e := c.pre π
  obtain ⟨ex1,ex2,ex3,inj⟩ := (mayerVietoris (R := R) e.left e.right e.full).choose_spec.2
  apply (free_iff _ _).mpr
  intro n
  cases n with
  | zero =>
    constructor
    · intro x y h
      apply degreeZero R d k c
      apply (pm 0).1
      rw [bothEval,bothEval,h]
    · intro y
      obtain ⟨x,hx⟩ := (pm 0).2 (toBoth R _ _ 0 y)
      have eq : diff R d k U V 0 x = 0 := by
        apply (wm 0).1
        rw [diffEval,hx,map_zero]
        exact (ex1 _).apply_apply_eq_zero _
      obtain ⟨b,hb⟩ := (firstExact R d k c 0 x).mp eq
      exact ⟨b,inj ((bothEval π a U V b).symm.trans ((congrArg _ hb).trans hx))⟩
  | succ m =>
    let S := π ⁻¹' U
    let T := π ⁻¹' V
    have L1 := diffEval (n := m) (k := k) π a U V
    have L2 := boundEval (n := m) (k := k) π a c
    have L3 := bothEval (n := m+1) (k := k) π a U V
    have L4 := diffEval (n := m+1) (k := k) π a U V
    refine Arche.Lessons.ExactSequences.Five.chase (R := R)
      (A := W R d k U m × W R d k V m) (B := W R d k ↥(U ∩ V) m)
      (C := W R d k Y (m+1)) (D := W R d k U (m+1) × W R d k V (m+1))
      (E := W R d k ↥(U ∩ V) (m+1))
      (F := HC R S ∅ m × HC R T ∅ m) (G := HC R ↥(S ∩ T) ∅ m)
      (H := HC R X ∅ (m+1)) (I := HC R S ∅ (m+1) × HC R T ∅ (m+1))
      (J := HC R ↥(S ∩ T) ∅ (m+1))
      (diff R d k U V m) (boundary R d k c m) (MV.both R d k U V (m+1)) (diff R d k U V (m+1))
      (minus R S T m) (D R e m) (toBoth R S T (m+1)) (minus R S T (m+1))
      (pairEval π a U V k m) (localEval π a (U ∩ V) k m) (evaluate π a k (m+1))
      (pairEval π a U V k (m+1)) (localEval π a (U ∩ V) k (m+1))
      (secondExact R d k c m) (thirdExact R d k c m) (firstExact R d k c (m+1))
      (ex2 m) (ex3 m) (ex1 (m+1)) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · exact L1
    · exact L2
    · exact L3
    · exact L4
    · exact (pm m).2
    · exact wm m
    · exact pm (m+1)
    · exact (wm (m+1)).1

end Arche.Lessons.Astra.TopBundlesLTopologyCategories1.Glue
