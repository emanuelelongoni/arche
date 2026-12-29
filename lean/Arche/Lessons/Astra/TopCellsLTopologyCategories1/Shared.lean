import Arche.Lessons.Singular.Homotopy
import Arche.Lessons.Astra.CatModelLTopologyCategories1.Ball
import Arche.Lessons.Cells.Skeleton
import Arche.Lessons.Fibrations.Cutting

/-!
# Singular simplices and based cubes

We use the integer chain complex of Singular.Chains and Mathlib's
homotopy groups. A simplex with k vertices has dimension k−1. The
empty simplex at index zero provides the augmentation. The cone and
prism arguments use the actual affine face maps of this complex.
 -/

noncomputable section
namespace Arche.Lessons.Astra.TopCellsLTopologyCategories1.Shared

open Set Topology
open Arche.Lessons.Singular Pairs Chains
open scoped unitInterval Topology.Homotopy

universe u v
variable {X : Type u} [TopologicalSpace X] {x : X} {d n k : ℕ}

/-! ## Simplex faces and cube charts -/

section
open Arche.Lessons.Cells.Complex Arche.Lessons.Cells.CubeSphere

/-- The subscript counts vertices, as in Singular.Chains. -/
def rim (d : ℕ) : Set (Δ d) := {y | ∃ i, y.1 i = 0}

def Based (x : X) (φ : C(Δ d, X)) := ∀ y ∈ rim d, φ y = x

abbrev Disk (x : X) (d : ℕ) := {φ : C(Δ d, X) // Based x φ}

def emptyDisk (x : X) (d : ℕ) : Disk x d :=
  ⟨ContinuousMap.const _ x, fun _ _ => rfl⟩

lemma at_miss (i : Fin (d+1)) (y : Δ d) : (face i y).1 i = 0 := by
  simp [face, aff, corner]

lemma at_left (i : Fin (d+1)) (y : Δ d) (a : Fin d) :
    (face i y).1 (i.succAbove a) = y.1 a := by
  simp only [face, aff, corner, ContinuousMap.coe_mk, Finset.sum_apply, Pi.smul_apply,
    Pi.single_apply, smul_eq_mul]
  rw [Finset.sum_eq_single a]
  · simp
  · intro j _ hj
    rw [ite_eq_right (fun h => hj (Fin.succAbove_right_injective h.symm)), mul_zero]
  · simp

lemma face_mem (i : Fin (d+1)) (y : Δ d) : face i y ∈ rim _ := ⟨i,at_miss i y⟩

def erase (i : Fin (d+1)) (y : Δ (d+1)) (h : y.1 i = 0) : Δ d :=
  ⟨fun j => y.1 (i.succAbove j),fun _ => y.2.1 _,by
    have e := y.2.2
    rwa [Fin.sum_univ_succAbove _ i, h, zero_add] at e⟩

lemma restore (i : Fin (d+1)) (y : Δ (d+1)) (h : y.1 i = 0) :
    face i (erase i y h) = y := by
  apply Subtype.ext
  funext j
  induction j using Fin.succAboveCases i with
  | x => rw [at_miss, h]
  | p a => rw [at_left]; rfl

lemma erase_face (i : Fin (d+1)) (y : Δ d) : erase i (face i y) (at_miss i y) = y :=
  Subtype.ext (funext (at_left i y))

lemma erase_mem {i j : Fin (d+1)} (ne : j ≠ i) (y : Δ (d+1)) (h : y.1 i = 0)
    (hj : y.1 j = 0) : erase i y h ∈ rim d := by
  induction j using Fin.succAboveCases i with
  | x => exact (ne rfl).elim
  | p a => exact ⟨a,hj⟩

lemma based_iff (φ : C(Δ (d+1), X)) :
    Based x φ ↔ ∀ i, φ.comp (face i) = ContinuousMap.const _ x := by
  refine ⟨fun h i => ContinuousMap.ext fun y => h _ (face_mem i y), ?_⟩
  rintro h y ⟨i,e⟩
  rw [← restore i y e]
  exact DFunLike.congr_fun (h i) _

/-- All faces of dimension strictly below n, including the whole
simplex when appropriate, must go to x. -/
def Good (x : X) (n : ℕ) : ∀ {d : ℕ}, C(Δ d,X) → Prop
  | 0, _ => True
  | d+1, φ => (d+1 ≤ n → φ = ContinuousMap.const _ x) ∧
      ∀ i : Fin (d+1), Good x n (φ.comp (face i))

lemma Good.face' {φ : C(Δ (d+1),X)} (h : Good x n φ) (i : Fin (d+1)) :
    Good x n (φ.comp (face i)) := h.2 i

lemma good_const : Good x n (ContinuousMap.const (Δ d) x) := by
  induction d with
  | zero => exact True.intro
  | succ d ih => exact ⟨fun _ => rfl,fun _ => ih⟩

lemma Good.low {φ : C(Δ d,X)} (h : Good x n φ) (m : d ≤ n) :
    φ = ContinuousMap.const _ x := by
  cases d with
  | zero => exact ContinuousMap.ext fun y => isEmptyElim y
  | succ d => exact h.1 m

lemma good_iff (φ : C(Δ (n+1),X)) : Good x n φ ↔ Based x φ := by
  rw [based_iff]
  refine ⟨fun h i => (h.face' i).low le_rfl,fun h => ⟨by omega,fun i => ?_⟩⟩
  rw [h i]
  exact good_const

/-- A cube chart. The conclusions hold for every homeomorphism of pairs,
in particular for every orientation-preserving identification in the atom. -/
structure Chart (n : ℕ) where
  e : (Fin n → I) ≃ₜ Δ (n+1)
  edge : ∀ z, e z ∈ rim (n+1) ↔ z ∈ Cube.boundary (Fin n)

lemma ball_chart (n : ℕ) : ∃ θ : D n ≃ₜ Δ (n+1), ∀ z, θ z ∈ rim (n+1) ↔ ‖z.1‖ = 1 := by
  obtain ⟨θ,h⟩ := Arche.Lessons.Astra.CatModelLTopologyCategories1.Ball.ball n
  refine ⟨θ,fun z => ?_⟩
  rw [← not_iff_not]
  change ¬ (∃ i, (θ z).1 i = 0) ↔ _
  change _ ↔ ‖z.1‖ ≠ 1
  rw [← (show ‖z.1‖ < 1 ↔ ‖z.1‖ ≠ 1 from lt_iff_le_and_ne.trans (and_iff_right (D_le z)))]
  rw [h]
  simp only [not_exists]
  exact forall_congr' fun i => ⟨fun m => lt_of_le_of_ne ((θ z).2.1 i) (by exact Ne.symm m),
    fun l => l.ne'⟩

lemma chart_exists (n : ℕ) : Nonempty (Chart n) := by
  obtain ⟨θ,h⟩ := cube_ball n
  obtain ⟨ρ,p⟩ := ball_chart n
  exact ⟨⟨θ.trans ρ,fun z => (p _).trans (h z)⟩⟩

/-- Evaluation of a based simplex on the chosen cube. -/
def cube (T : Chart n) (f : Disk x (n+1)) : Ω^ (Fin n) X x :=
  ⟨f.1.comp T.e.toContinuousMap,fun z hz => f.2 _ ((T.edge z).mpr hz)⟩

def piClass (T : Chart n) (f : Disk x (n+1)) : π_ n X x := ⟦cube T f⟧

lemma class_iff (T : Chart n) (f g : Disk x (n+1)) : piClass T f = piClass T g ↔
    f.1.HomotopicRel g.1 (rim (n+1)) := by
  constructor
  · intro h
    obtain ⟨H⟩ := (show GenLoop.Homotopic (cube T f) (cube T g) from Quotient.exact h)
    refine ⟨⟨⟨⟨fun p => H (p.1,T.e.symm p.2),by fun_prop⟩,fun y => ?_,fun y => ?_⟩,
      fun t y m => ?_⟩⟩
    · exact (H.apply_zero _).trans (congrArg f.1 (T.e.apply_symm_apply y))
    · exact (H.apply_one _).trans (congrArg g.1 (T.e.apply_symm_apply y))
    · have h' : T.e.symm y ∈ Cube.boundary _ := (T.edge _).mp (by simpa using m)
      exact (H.eq_fst t h').trans (congrArg f.1 (T.e.apply_symm_apply y))
  · rintro ⟨H⟩
    refine Quotient.sound (show GenLoop.Homotopic (cube T f) (cube T g) from ?_)
    exact ⟨⟨⟨⟨fun p => H (p.1,T.e p.2),by fun_prop⟩,fun y => H.apply_zero _,
      fun y => H.apply_one _⟩,fun t y m => H.eq_fst t ((T.edge y).mpr m)⟩⟩

lemma represent (T : Chart n) (a : π_ n X x) : ∃ f : Disk x (n+1), piClass T f = a := by
  induction a using Quotient.ind with
  | _ p =>
    let f : Disk x (n+1) := ⟨p.1.comp T.e.symm.toContinuousMap,fun y m =>
      GenLoop.boundary p _ ((T.edge _).mp (by simpa using m))⟩
    refine ⟨f,congrArg (Quotient.mk _) (show cube T f = p from ?_)⟩
    exact GenLoop.ext _ _ fun y => congrArg p (T.e.symm_apply_apply y)

lemma class_const (T : Chart (n+1)) (x : X) : piClass T (emptyDisk x _) = 1 := rfl

end

/-! ## Pasting face homotopies -/

namespace Faces

def sides (J : Set (Fin (d+1))) : Set (Δ (d+1)) := {y | ∃ i ∈ J, y.1 i = 0}

/-- Glue maps on any collection of faces once the values agree on overlaps. -/
theorem paste {Y : Type*} [TopologicalSpace Y] (J : Set (Fin (d+1)))
    (f : Fin (d+1) → C(Δ d,Y))
    (h : ∀ i ∈ J, ∀ j ∈ J, ∀ y : Δ (d+1), ∀ ei : y.1 i = 0, ∀ ej : y.1 j = 0,
      f i (erase i y ei) = f j (erase j y ej)) :
    ∃ b : C(sides J,Y), ∀ i ∈ J, ∀ y : sides J, ∀ e : y.1.1 i = 0,
      b y = f i (erase i y.1 e) := by
  let b (y : sides J) := f y.2.choose (erase _ y.1 y.2.choose_spec.2)
  have he (i) (hi : i ∈ J) (y : sides J) (e : y.1.1 i = 0) :
      b y = f i (erase i y.1 e) := h _ y.2.choose_spec.1 i hi y.1 _ e
  refine ⟨⟨b,?_⟩,he⟩
  let A (i : J) : Set (sides J) := {y | y.1.1 i.1 = 0}
  refine (locallyFinite_of_finite A).continuous (Set.eq_univ_of_forall fun y =>
    Set.mem_iUnion.mpr ⟨⟨_,y.2.choose_spec.1⟩,y.2.choose_spec.2⟩) (fun i => ?_) fun i => ?_
  · exact isClosed_eq ((continuous_apply i.1).comp
      (continuous_subtypeVal.comp continuous_subtypeVal)) continuous_const
  · rw [continuousOn_iff_continuous_domRestrict]
    have eq : (A i).domRestrict b = fun y => f i.1 (erase i.1 y.1.1 y.2) :=
      funext fun y => he i.1 i.2 y.1 y.2
    rw [eq]
    refine (f i.1).continuous.comp (Continuous.subtype_mk ?_ _)
    exact continuous_pi fun j => (continuous_apply (i.val.succAbove j)).comp
      (continuous_subtypeVal.comp (continuous_subtypeVal.comp continuous_subtypeVal))

lemma skip {i j : Fin (d+1)} (h : i ≤ j) (a : Fin d) :
    j.succ.succAbove (i.succAbove a) = i.castSucc.succAbove (j.succAbove a) := by
  simp only [Fin.succAbove]
  split_ifs <;> ext <;> simp only [Fin.lt_def,Fin.le_def,Fin.val_castSucc,Fin.val_succ] at * <;> omega

lemma two_faces {i j : Fin (d+1)} (h : i ≤ j) :
    (face j.succ).comp (face i) = (face i.castSucc).comp (face j) := by
  conv_lhs => rw [face,aff_face]
  conv_rhs => rw [face,aff_face]
  congr 1
  funext a
  exact congrArg corner (skip h a)

/-- Homotopies on simplices, with a time shared by all simplices of a given dimension. -/
abbrev Track (X : Type*) [TopologicalSpace X] (d : ℕ) :=
  C(Δ d,X) → C(Δ d,C(I,X))

def Fits (A : Track X d) (B : Track X (d+1)) :=
  ∀ (φ : C(Δ (d+1),X)) i y, B φ (face i y) = A (φ.comp (face i)) y

def Compatible : ∀ {d : ℕ}, Track X d → Prop
  | 0, _ => True
  | _+1, B => ∃ A, Fits A B

lemma overlap_lt (A : Track X d) (ha : Compatible A)
    (φ : C(Δ (d+1),X)) (i j : Fin (d+1)) (h : i < j)
    (y : Δ (d+1)) (ei : y.1 i = 0) (ej : y.1 j = 0) :
    A (φ.comp (face i)) (erase i y ei) = A (φ.comp (face j)) (erase j y ej) := by
  cases d with
  | zero => omega
  | succ d =>
    obtain ⟨P,hP⟩ := ha
    obtain ⟨i,rfl⟩ : ∃ a : Fin (d+1), i = a.castSucc :=
      ⟨i.castPred (Fin.ne_last_of_lt h), (Fin.castSucc_castPred _ _).symm⟩
    obtain ⟨j,rfl⟩ : ∃ a : Fin (d+1), j = a.succ :=
      ⟨j.pred (Fin.ne_zero_of_lt h), (Fin.succ_pred _ _).symm⟩
    have le := Fin.castSucc_lt_succ_iff.mp h
    have l : (erase i.castSucc y ei).1 j = 0 := by
      change y.1 (i.castSucc.succAbove j) = 0
      rw [Fin.succAbove_castSucc_of_le _ _ le,ej]
    have r : (erase j.succ y ej).1 i = 0 := by
      change y.1 (j.succ.succAbove i) = 0
      rw [Fin.succAbove_succ_of_le _ _ le,ei]
    have e : erase i _ r = erase j _ l :=
      Subtype.ext (funext fun a => congrArg y.1 (skip le a))
    conv_lhs => arg 2; rw [← restore _ _ l]
    conv_rhs => arg 2; rw [← restore _ _ r]
    rw [hP,hP,e,ContinuousMap.comp_assoc,ContinuousMap.comp_assoc,two_faces le]

theorem on_border (A : Track X d) (ha : Compatible A) (φ : C(Δ (d+1),X)) :
    ∃ b : C(rim (d+1),C(I,X)), ∀ (i : Fin (d+1)) y,
      b ⟨face i y,face_mem i y⟩ = A (φ.comp (face i)) y := by
  have E : sides (Set.univ : Set (Fin (d+1))) = rim (d+1) := by
    ext y; simp [sides,rim]
  obtain ⟨b,h⟩ := paste Set.univ (fun i => A (φ.comp (face i))) (by
    intro i _ j _ y ei ej
    rcases lt_trichotomy i j with l | rfl | l
    · exact overlap_lt A ha φ _ _ l y ei ej
    · rfl
    · exact (overlap_lt A ha φ _ _ l y ej ei).symm)
  refine ⟨b.comp (Homeomorph.setCongr E.symm).toContinuousMap,fun i y => ?_⟩
  exact (h i trivial _ (at_miss i y)).trans (congrArg (A _) (erase_face i y))

end Faces

/-! ## Extension and clocks -/

namespace Schedule
open Faces Arche.Lessons.Cells.Complex

/-- The extension lemma for a simplex, transported from the one-ball
step of the homotopy extension theorem. -/
theorem fill (φ : C(Δ (d+1),X)) (b : C(rim (d+1), C(I,X)))
    (hb : ∀ y, b y 0 = φ y.1) :
    ∃ B : C(Δ (d+1),C(I,X)), (∀ y : rim (d+1), B y.1 = b y) ∧ ∀ y, B y 0 = φ y := by
  obtain ⟨θ,h⟩ := ball_chart d
  let c : C(S d,C(I,X)) := ⟨fun z => b ⟨θ z.1,(h _).mpr z.2⟩,by fun_prop⟩
  obtain ⟨G,he,h0⟩ := Arche.Lessons.Cells.Skeleton.fill_ball
    (φ.comp θ.toContinuousMap) c (fun z => hb _)
  refine ⟨G.comp θ.symm.toContinuousMap,fun y => ?_,fun y =>
    (h0 _).trans (congrArg φ (θ.apply_symm_apply y))⟩
  have e : ‖(θ.symm y.1).1‖ = 1 := (h _).mp (by simp [y.2])
  exact (he ⟨_,e⟩).trans (congrArg b (Subtype.ext (θ.apply_symm_apply _)))

def mid (a : ℝ) : ℝ := (1 + a) / 2

lemma mid_lt {a : ℝ} (h : a < 1) : mid a < 1 := by unfold mid; linarith
lemma lt_mid {a : ℝ} (h : a < 1) : a < mid a := by unfold mid; linarith

/-- Leave the clock alone until a. Run the rest of the first homotopy
at double speed, then the second, and stop before time one. -/
theorem append {Y : Type*} [TopologicalSpace Y] [LocallyCompactSpace Y] {f g h : C(Y,X)}
    (F : f.Homotopy g) {Z : Set Y} (G : g.HomotopyRel h Z)
    {a : ℝ} (ha : 0 ≤ a) (la : a < 1)
    (hf : ∀ y ∈ Z, ∀ t : I, a ≤ (t : ℝ) → F (t,y) = g y) :
    ∃ B : C(Y,C(I,X)), (∀ y, B y 0 = f y) ∧
      (∀ y, ∀ t : I, mid (mid a) ≤ (t : ℝ) → B y t = h y) ∧
      (∀ y ∈ Z, ∀ t : I, B y t = F (t,y)) := by
  let b := mid a
  let c := mid b
  have ab : a < b := lt_mid la
  have bc : b < c := lt_mid (mid_lt la)
  let s (t : I) := (t : ℝ) + max ((t : ℝ) - a) 0
  let r (t : I) := ((t : ℝ) - b) / (c - b)
  let U (p : Y × I) := F.extend (s p.2) p.1
  let V (p : Y × I) := G.toHomotopy.extend (r p.2) p.1
  have cu : Continuous U := by unfold U s; fun_prop
  have cv : Continuous V := by unfold V r; fun_prop
  let R (p : Y × I) := if (p.2:ℝ) ≤ b then U p else V p
  have eq (p : Y × I) (e : (p.2:ℝ) = b) : U p = V p := by
    have e1 : 1 ≤ s p.2 := by
      unfold s; rw [e, max_eq_left (sub_nonneg.mpr ab.le)]
      unfold b mid; linarith
    have e2 : r p.2 ≤ 0 := by simp [r,e]
    exact (F.extend_apply_of_one_le e1 _).trans (G.toHomotopy.extend_apply_of_le_zero e2 _).symm
  have cr : Continuous R := by
    apply Continuous.if_le cu cv (by fun_prop) continuous_const
    exact eq
  refine ⟨(⟨R,cr⟩ : C(Y × I,X)).curry,fun y => ?_,fun y t ht => ?_,fun y hy t => ?_⟩
  · have e : s 0 ≤ 0 := by simp [s,ha]
    exact (ite_eq_left (show ((0:I):ℝ) ≤ b from ha.trans ab.le)).trans
      (F.extend_apply_of_le_zero e _)
  · have e : 1 ≤ r t := (one_le_div (sub_pos.mpr bc)).mpr (by change c - b ≤ (t:ℝ) - b; gcongr)
    change R (y,t) = _
    unfold R
    rw [ite_eq_right (not_le.mpr (bc.trans_le ht))]
    exact G.toHomotopy.extend_apply_of_one_le e _
  · change R (y,t) = _
    by_cases ta : (t:ℝ) ≤ a
    · have e : s t = t := by simp [s,max_eq_right (sub_nonpos.mpr ta)]
      simp only [R,ite_eq_left (ta.trans ab.le),U,e,F.extend_apply_coe]
    have at' := (not_le.mp ta).le
    rw [hf y hy t at']
    unfold R
    split
    · have at'' : a ≤ s t := at'.trans (le_add_of_nonneg_right (le_max_right _ _))
      rcases le_total 1 (s t) with m | m
      · exact F.extend_apply_of_one_le m _
      · let u : I := ⟨_,ha.trans at'',m⟩
        exact (F.extend_apply_coe u y).trans (hf _ hy _ at'')
    · unfold V
      exact G.eq_fst (projIcc 0 1 zero_le_one (r t)) hy

end Schedule

/-! ## Prisms for individual simplices -/

namespace Prism

abbrev Chain (X : Type*) [TopologicalSpace X] (k : ℕ) := C(Δ k,X) →₀ ℤ

abbrev unitC (φ : C(Δ k,X)) : Chain X k := Finsupp.single φ 1

def sweep (F : C(I × Δ k,X)) : Chain X (k+1) :=
  Singular.Homotopy.P ℤ F k (unitC (ContinuousMap.id _))

def restrict (F : C(I × Δ (k+1),X)) (i : Fin (k+1)) : C(I × Δ k,X) :=
  ⟨fun p => F (p.1,face i p.2),by fun_prop⟩

lemma sweep_face (F : C(I × Δ (k+1),X)) (i : Fin (k+1)) :
    Singular.Homotopy.P ℤ F k (unitC (face i)) = sweep (restrict F i) := by
  unfold unitC sweep
  rw [Singular.Homotopy.P_single,Singular.Homotopy.P_single]
  rfl

lemma sweep_bd {φ ψ : C(Δ (k+1),X)} (F : φ.Homotopy ψ) :
    bd ℤ X (k+1) (sweep F.toContinuousMap) +
      (∑ i : Fin (k+1), (-1:ℤ)^i.val • sweep (restrict F.toContinuousMap i)) =
    unitC ψ - unitC φ := by
  have e := Singular.Homotopy.P_bd (R := ℤ) F (unitC (ContinuousMap.id (Δ (k+1))))
  simp only [unitC,bd_single,map_sum,map_smul,psh_single,ContinuousMap.comp_id,
    ContinuousMap.id_comp] at e
  simp only [← sweep_face]
  exact e

/-- Two homotopies agreeing on the whole boundary have the same side
terms. This is the relative prism calculation for a based simplex. -/
theorem relative {φ ψ : Disk x (k+1)} (H : φ.1.HomotopicRel ψ.1 (rim (k+1))) :
    ∃ b : Chain X (k+2), bd ℤ X (k+1) b = unitC ψ.1 - unitC φ.1 := by
  obtain ⟨F⟩ := H
  let G := ContinuousMap.Homotopy.refl (ContinuousMap.const (Δ (k+1)) x)
  have he (i : Fin (k+1)) : restrict F.toContinuousMap i = restrict G.toContinuousMap i :=
    ContinuousMap.ext fun p => (F.eq_fst p.1 (face_mem i p.2)).trans (φ.2 _ (face_mem i p.2))
  refine ⟨sweep F.toContinuousMap - sweep G.toContinuousMap,?_⟩
  have l := sweep_bd F.toHomotopy
  have r := sweep_bd G
  simp only [he] at l
  rw [map_sub]
  rw [sub_self] at r
  rw [← l]
  exact sub_eq_add_neg _ _ |>.trans (congrArg (_ + ·) (neg_eq_of_add_eq_zero_right r))

end Prism

/-! ## Cycles and their classes -/

namespace Absolute
open Prism

lemma empty_zero {z : Chain X (k+1)} (h : z ∈ (within ℤ (∅ : Set X)).S (k+1)) :
    z = 0 := by
  have e : (z.support : Set _) ⊆ {φ : C(Δ (k+1),X) | ∀ t, φ t ∈ (∅ : Set X)} := (Finsupp.mem_supported ℤ _).mp h
  exact Finsupp.support_eq_empty.mp (Finset.eq_empty_iff_forall_notMem.mpr
    fun φ m => e m (corner 0))

abbrev AZ (X : Type*) [TopologicalSpace X] (n : ℕ) :=
  Z (Pairs.all (Sing ℤ X)) (within ℤ ∅) (n+1)

def cycle {z : Chain X (k+1)} (e : bd ℤ X k z = 0) : AZ X k :=
  ⟨z,trivial,by
    change bd ℤ X k z ∈ (within ℤ (∅ : Set X)).S k
    rw [e]
    exact Submodule.zero_mem _⟩

def raw (X : Type*) [TopologicalSpace X] (n : ℕ) :
    AZ X n →ₗ[ℤ] Chain X (n+1) := (AZ X n).subtype

lemma abs_bd (z : AZ X (n+1)) : bd ℤ X (n+1) (raw X _ z) = 0 := empty_zero (z := bd ℤ X (n+1) (raw X _ z)) z.2.2

def project (X : Type*) [TopologicalSpace X] (k : ℕ) :
    AZ X k →ₗ[ℤ] HAbs ℤ X k := Submodule.mkQ _

lemma project_surj : Function.Surjective (project X n) :=
  Submodule.mkQ_surjective _

lemma project_eq (z w : AZ X n) :
    project X n z = project X n w ↔
      ∃ b : Chain X (n+2), bd ℤ X (n+1) b = raw X _ z - raw X _ w := by
  rw [show project X n z = cls z.2 from rfl,show project X n w = cls w.2 from rfl,
    cls_eq,mem_B]
  constructor
  · rintro ⟨b,_,q,h,e⟩
    have m := empty_zero (X := X) (k := n) (z := q) h
    subst q
    exact ⟨b,(add_zero (bd ℤ X (n+1) b)).symm.trans e⟩
  · rintro ⟨b,e⟩
    exact ⟨b,trivial,0,Submodule.zero_mem _,(add_zero _).trans e⟩

end Absolute

/-! ## Concentrating a map in a small set -/

namespace Compress

def middle (n : ℕ) : Fin n → I := fun _ => ⟨1/2, by norm_num⟩

lemma middle_inside : middle n ∉ Cube.boundary _ := by
  rintro ⟨i,h|h⟩ <;> have v := congrArg Subtype.val h <;> norm_num [middle] at v

/-- Dilate about the centre, clipping each coordinate to the interval. -/
def zoom (r : ℝ) (s t : I) : I :=
  projIcc 0 1 zero_le_one ((t:ℝ) + (s:ℝ) * ((t:ℝ)-1/2) / r)

lemma zoom_edge {r : ℝ} (h : 0 < r) (s : I) (z : Fin n → I) (m : z ∈ Cube.boundary _) :
    (fun i => zoom r s (z i)) ∈ Cube.boundary _ := by
  obtain ⟨i,l|l⟩ := m
  · refine ⟨i,.inl ?_⟩
    change zoom r s (z i) = 0
    rw [l]
    unfold zoom
    apply projIcc_of_le_left
    simp only [Set.Icc.coe_zero,zero_add]
    exact div_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonneg_of_nonpos s.2.1 (by norm_num)) h.le
  · refine ⟨i,.inr ?_⟩
    change zoom r s (z i) = 1
    rw [l]
    unfold zoom
    apply projIcc_of_right_le
    exact le_add_of_nonneg_right (div_nonneg (mul_nonneg s.2.1 (by norm_num)) h.le)

lemma zoom_inside {r : ℝ} (h : 0 < r) (z : Fin n → I)
    (m : (fun i => zoom r 1 (z i)) ∉ Cube.boundary _) : dist z (middle n) < r := by
  apply (dist_pi_lt_iff h).mpr
  intro i
  rw [Subtype.dist_eq,Real.dist_eq]
  change |(z i:ℝ)-1/2| < r
  have a : 0 < (z i:ℝ) + ((z i:ℝ)-1/2) / r := by
    by_contra! a
    refine m ⟨i,.inl ?_⟩
    change zoom r 1 (z i) = 0
    unfold zoom
    simp only [Set.Icc.coe_one,one_mul]
    exact projIcc_of_le_left _ a
  have b : (z i:ℝ) + ((z i:ℝ)-1/2) / r < 1 := by
    by_contra! b
    refine m ⟨i,.inr ?_⟩
    change zoom r 1 (z i) = 1
    unfold zoom
    simp only [Set.Icc.coe_one,one_mul]
    exact projIcc_of_right_le _ b
  rw [abs_lt]
  constructor
  · rw [← neg_one_mul r,← lt_div_iff₀ h]
    linarith [(z i).2.2]
  · rw [← div_lt_one h]
    linarith [(z i).2.1]

def centre (T : Chart n) := T.e (middle n)

lemma interior (T : Chart n) : centre T ∉ rim _ :=
  fun l => middle_inside ((T.edge _).mp l)

/-- A piece can be made arbitrarily small without altering its class. -/
theorem shrink (T : Chart n) (f : Disk x (n+1)) (U : Set (Δ (n+1)))
    (o : IsOpen U) (w : centre T ∈ U) :
    ∃ g : Disk x (n+1), f.1.HomotopicRel g.1 (rim (n+1)) ∧ ∀ z, g.1 z ≠ x → z ∈ U := by
  obtain ⟨r,h,b⟩ := Metric.isOpen_iff.mp (o.preimage T.e.continuous) (middle n) w
  let V (p : I × Δ (n+1)) := fun i => zoom r p.1 ((T.e.symm p.2) i)
  have c : Continuous V := by
    refine continuous_pi fun i => continuous_projIcc.comp ?_
    fun_prop
  let F : C(I × Δ (n+1),X) := ⟨fun p => f.1 (T.e (V p)),by fun_prop⟩
  have edge (s : I) (z) (l : z ∈ rim _) : F (s,z) = x :=
    f.2 _ ((T.edge _).mpr (zoom_edge h s _ ((T.edge _).mp (by simpa using l))))
  let g : Disk x (n+1) := ⟨⟨fun z => F (1,z),by fun_prop⟩,edge 1⟩
  refine ⟨g,⟨⟨⟨F,fun z => ?_,fun _ => rfl⟩,fun s z l =>
    (edge s z l).trans (f.2 z l).symm⟩⟩,fun z u => ?_⟩
  · have e : V (0,z) = T.e.symm z := by funext i; simp [V,zoom]
    exact congrArg f.1 ((congrArg T.e e).trans (T.e.apply_symm_apply _))
  · have e : V (1,z) ∉ Cube.boundary _ := fun m => u (f.2 _ ((T.edge _).mpr m))
    have l : T.e (T.e.symm z) ∈ U := b (zoom_inside h (T.e.symm z) e)
    simpa using l

end Compress

/-! ## Cutting along coordinate planes -/

namespace Cuts
open Arche.Lessons.Fibrations.Boundary Arche.Lessons.Fibrations.Cutting

/-- The two maps on the slabs may be kept at their original sizes. Apply
the stretching lemma on each, with the opposite slab constant. Mathlib
uses composition order, so the upper slab acts on the left. -/
theorem slabs (f u l : Ω^ (Fin (n+1)) X x) (m : Fin (n+1)) (a : I)
    (lo : ∀ t, t m ≤ a → f t = l t ∧ u t = x)
    (hi : ∀ t, a ≤ t m → f t = u t ∧ l t = x) : cl f = cl u * cl l := by
  have P (t) (e : t m = a) : f t = x := (lo t e.le).1.trans (hi t e.ge).2
  have U (t) (e : t m = a) : u t = x := (lo t e.le).2
  have L (t) (e : t m = a) : l t = x := (hi t e.ge).2
  have bot (t : Fin (n+1) → I) : Function.update t m (a * t m) m ≤ a := by
    rw [Function.update_self]
    change (a:ℝ) * (t m:ℝ) ≤ a
    exact mul_le_of_le_one_right a.2.1 (t m).2.2
  have top (t : Fin (n+1) → I) :
      a ≤ Function.update t m (σ (σ a * σ (t m))) m := by
    rw [Function.update_self]
    change (a:ℝ) ≤ (σ (σ a * σ (t m)) : ℝ)
    rw [unitInterval.coe_symm_eq,Set.Icc.coe_mul,unitInterval.coe_symm_eq]
    nlinarith [(σ (t m)).2.2,a.2.2]
  have ul : lower u m a U = GenLoop.const := GenLoop.ext _ _ fun t => (lo _ (bot t)).2
  have lu : upper l m a L = GenLoop.const := GenLoop.ext _ _ fun t => (hi _ (top t)).2
  have fu : upper f m a P = upper u m a U := GenLoop.ext _ _ fun t => (hi _ (top t)).1
  have fl : lower f m a P = lower l m a L := GenLoop.ext _ _ fun t => (lo _ (bot t)).1
  rw [cut f m a P,cut u m a U,cut l m a L,ul,lu,fu,fl,← cl_one,mul_one,one_mul]

/-- At least two distinct centres can be separated into two nonempty
families by a coordinate cut that misses every centre. -/
theorem plane {ι : Type*} (p : ι → Fin (n+1) → I) (s : Finset ι) (h : 1 < s.card)
    (inj : Set.InjOn p (s : Set ι)) :
    ∃ (m : Fin (n+1)) (a : I), (∀ i ∈ s, p i m ≠ a) ∧
      (∃ i ∈ s, p i m < a) ∧ ∃ i ∈ s, a < p i m := by
  obtain ⟨i,j,hi,hj,ne⟩ := Finset.one_lt_card_iff.mp h
  obtain ⟨m,e⟩ := Function.ne_iff.mp (show p i ≠ p j from fun u => ne (inj hi hj u))
  have pick (i j) (hi : i ∈ s) (hj : j ∈ s) (l : p i m < p j m) :
      ∃ (a : I), (∀ k ∈ s, p k m ≠ a) ∧
        (∃ k ∈ s, p k m < a) ∧ ∃ k ∈ s, a < p k m := by
    have big := Set.Ioo_infinite (show (p i m:ℝ) < p j m from l)
    have small := (s.finite_toSet.image fun k => (p k m:ℝ))
    obtain ⟨t,⟨lt,gt⟩,v⟩ := Set.not_subset.mp (fun u => big (small.subset u))
    exact ⟨⟨t,(p i m).2.1.trans lt.le,gt.le.trans (p j m).2.2⟩,
      fun k hk ek => v ⟨k,hk,congrArg Subtype.val ek⟩,⟨i,hi,lt⟩,⟨j,hj,gt⟩⟩
  exact ⟨m,(lt_or_gt_of_ne e).elim (pick i j hi hj) (pick j i hj hi)⟩

end Cuts

end Arche.Lessons.Astra.TopCellsLTopologyCategories1.Shared
