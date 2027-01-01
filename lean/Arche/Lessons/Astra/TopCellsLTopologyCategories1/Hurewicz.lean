import Arche.Lessons.Astra.TopCellsLTopologyCategories1.Shared
import Arche.Lessons.Cells.Whitehead

/-!
# Hurewicz by straightening the low faces

For top.cells.hurewicz.proof. The deformation is stationary on the
subcomplex. Each remaining simplex in the first possible degree of
nonvanishing gives a class of a map on the cube.

The barycentric pieces are shrunk before a coordinate cut. Repeating
a vertex computes the orientation signs of these particular pieces
by cancellation. The order of the two factors for the horn is uniform
for each cube chart, including in dimension one. Triangle.triangle
also gives the exact order for an increasing interval chart.
-/

noncomputable section
namespace Arche.Lessons.Astra.TopCellsLTopologyCategories1.Hurewicz

open Set Topology
open Arche.Lessons.Singular Pairs Chains
open scoped unitInterval Topology.Homotopy
open Shared

universe u v
variable {X : Type u} [TopologicalSpace X] {x : X} {d n k : ℕ}

/-! ## Step 1. Deform the simplices coherently -/

namespace Straighten
open Faces Schedule

/-- The given vanishing, always for the actual cubical homotopy groups. -/
def ConnectedBelow (x : X) (n : ℕ) :=
  ∀ k : ℕ, 1 ≤ k → k < n → Subsingleton (π_ k X x)

def endAt (B : C(Δ d,C(I,X))) : C(Δ d,X) := ⟨fun y => B y 1,by fun_prop⟩

structure Stage (x : X) (n d : ℕ) where
  A : Track X d
  faces : Compatible A
  start : ∀ φ y, A φ y 0 = φ y
  stop : ℝ
  pos : 0 ≤ stop
  early : stop < 1
  frozen : ∀ φ y (t : I), stop ≤ (t : ℝ) → A φ y t = A φ y 1
  done : ∀ φ, Good x n (endAt (A φ))
  fixed : ∀ φ, Good x n φ → ∀ y t, A φ y t = φ y

lemma constant_end [PathConnectedSpace X] (h : ConnectedBelow x n)
    (lt : d < n) (φ : C(Δ (d+1),X)) (b : Based x φ) :
    φ.HomotopicRel (ContinuousMap.const _ x) (rim (d+1)) := by
  cases d with
  | zero =>
    let z := corner (0 : Fin 1)
    obtain ⟨p⟩ := PathConnectedSpace.joined (φ z) x
    have e (y : Δ 1) : z = y := by
      apply Subtype.ext
      funext i
      have l := z.2.2
      have r := y.2.2
      rw [Subsingleton.elim i 0]
      simp only [Fin.sum_univ_one] at l r
      exact l.trans r.symm
    refine ⟨⟨⟨⟨fun q => p q.1,by fun_prop⟩,fun y => p.source.trans (congrArg φ (e y)),
      fun _ => p.target⟩,?_⟩⟩
    rintro _ y ⟨i,hi⟩
    exact isEmptyElim (erase i y hi)
  | succ d =>
    obtain ⟨T⟩ := chart_exists (d+1)
    have := h _ (Nat.succ_pos d) lt
    exact (class_iff T ⟨φ,b⟩ (emptyDisk x _)).mp (Subsingleton.elim _ _)

lemma complete [PathConnectedSpace X] (h : ConnectedBelow x n) (φ : C(Δ (d+1),X))
    (hf : ∀ i, Good x n (φ.comp (face i))) :
    ∃ ψ, Good x n ψ ∧ φ.HomotopicRel ψ (rim (d+1)) := by
  by_cases lt : d < n
  · have b : Based x φ := (based_iff _).mpr fun i => (hf i).low lt.le
    exact ⟨_,good_const,constant_end h lt φ b⟩
  exact ⟨φ,⟨by omega,hf⟩,ContinuousMap.HomotopicRel.refl _⟩

/-- One step of the induction. -/
theorem extend [PathConnectedSpace X] (h : ConnectedBelow x n)
    (s : Stage x n d) (φ : C(Δ (d+1),X)) :
    ∃ B : C(Δ (d+1),C(I,X)),
      (∀ i y, B (face i y) = s.A (φ.comp (face i)) y) ∧ (∀ y, B y 0 = φ y) ∧
      (∀ y (t : I), mid (mid s.stop) ≤ (t : ℝ) → B y t = B y 1) ∧
      Good x n (endAt B) ∧ (Good x n φ → ∀ y t, B y t = φ y) := by
  by_cases g : Good x n φ
  · let U : C(Δ (d+1),C(I,X)) := (⟨fun p : Δ (d+1) × I => φ p.1,by fun_prop⟩ :
      C(Δ (d+1) × I,X)).curry
    refine ⟨U,fun i y => ContinuousMap.ext fun t =>
      (s.fixed _ (g.face' i) y t).symm,fun _ => rfl,fun _ _ _ => rfl,g,fun _ _ _ => rfl⟩
  obtain ⟨b,w⟩ := on_border s.A s.faces φ
  have b0 (y : rim (d+1)) : b y 0 = φ y.1 := by
    obtain ⟨u,i,hi⟩ := y
    have e : (⟨u,i,hi⟩ : rim (d+1)) = ⟨_,face_mem i (erase i u hi)⟩ :=
      Subtype.ext (restore _ _ _).symm
    rw [e,w]
    exact s.start _ _
  obtain ⟨K,u,v⟩ := fill φ b b0
  have faces (i) (y) : K (face i y) = s.A (φ.comp (face i)) y :=
    (u ⟨_,face_mem i y⟩).trans (w i y)
  have f : ∀ i, Good x n ((endAt K).comp (face i)) := by
    intro i
    have e : (endAt K).comp (face i) = endAt (s.A (φ.comp (face i))) :=
      ContinuousMap.ext fun y => DFunLike.congr_fun (faces i y) 1
    rw [e]
    exact s.done _
  let F : φ.Homotopy (endAt K) := ⟨⟨fun p => K p.2 p.1,by fun_prop⟩,v,fun _ => rfl⟩
  obtain ⟨ψ,j,⟨G⟩⟩ := complete h _ f
  obtain ⟨B,h0,h1,w'⟩ := Schedule.append F G s.pos s.early (by
    rintro y ⟨i,m⟩ t l
    change K y t = K y 1
    rw [← restore i y m, faces]
    exact s.frozen _ _ _ l)
  have t := (mid_lt (mid_lt s.early)).le
  refine ⟨B,fun i y => ?_,h0,fun y z l => (h1 y z l).trans (h1 y 1 t).symm,?_,
    fun i => (g i).elim⟩
  · exact ContinuousMap.ext fun z => (w' _ (face_mem i y) z).trans (DFunLike.congr_fun (faces i y) z)
  · rwa [show endAt B = ψ from ContinuousMap.ext fun y => h1 y 1 t]

def initial (x : X) (n : ℕ) : Stage x n 0 where
  A _ := ContinuousMap.const _ (ContinuousMap.const _ x)
  faces := True.intro
  start _ y := isEmptyElim y
  stop := 0
  pos := le_rfl
  early := zero_lt_one
  frozen _ _ _ _ := rfl
  done _ := True.intro
  fixed _ _ y := isEmptyElim y

variable [PathConnectedSpace X]

theorem build (h : ConnectedBelow x n) (s : Stage x n d) :
    ∃ t : Stage x n (d+1), Fits s.A t.A := by
  choose A w o p g f using extend h s
  exact ⟨⟨A,⟨s.A,w⟩,o,mid (mid s.stop),
    s.pos.trans ((lt_mid s.early).trans (lt_mid (mid_lt s.early))).le,
    mid_lt (mid_lt s.early),p,g,f⟩,w⟩

def stages (h : ConnectedBelow x n) : ∀ d, Stage x n d
  | 0 => initial x n
  | d+1 => (build h (stages h d)).choose

lemma coherent (h : ConnectedBelow x n) (d : ℕ) :
    Fits (stages h d).A (stages h (d+1)).A := by
  rw [stages]
  exact (build h _).choose_spec

end Straighten

/-! ## The chain map and chain homotopy -/

namespace Deform
open Faces Straighten Prism

variable [PathConnectedSpace X]

def rho (h : ConnectedBelow x n) (φ : C(Δ k,X)) := endAt ((stages h k).A φ)

lemma rho_face (h : ConnectedBelow x n) (φ : C(Δ (k+1),X)) (i : Fin (k+1)) :
    (rho h φ).comp (face i) = rho h (φ.comp (face i)) :=
  ContinuousMap.ext fun y => DFunLike.congr_fun (coherent h k φ i y) 1

lemma rho_good (h : ConnectedBelow x n) (φ : C(Δ k,X)) : Good x n (rho h φ) :=
  (stages h k).done _

lemma rho_id (h : ConnectedBelow x n) {φ : C(Δ k,X)} (e : Good x n φ) :
    rho h φ = φ := ContinuousMap.ext fun y => (stages h k).fixed _ e y 1

def R (h : ConnectedBelow x n) (k : ℕ) : Chain X k →ₗ[ℤ] Chain X k :=
  Finsupp.lmapDomain ℤ ℤ (rho h)

lemma R_unit (h : ConnectedBelow x n) (φ : C(Δ k,X)) :
    R h k (unitC φ) = unitC (rho h φ) := by simp [R,unitC]

lemma R_bd (h : ConnectedBelow x n) (z : Chain X (k+1)) :
    bd ℤ X k (R h (k+1) z) = R h k (bd ℤ X k z) := by
  refine hom_ext (f := bd ℤ X k ∘ₗ R h (k+1)) (g := R h k ∘ₗ bd ℤ X k) (fun φ => ?_) z
  simp only [LinearMap.comp_apply,R, Finsupp.lmapDomain_apply,Finsupp.mapDomain_single,
    bd_single,map_sum,map_smul,rho_face]

def deform (h : ConnectedBelow x n) (φ : C(Δ k,X)) : φ.Homotopy (rho h φ) :=
  ⟨⟨fun p => (stages h k).A φ p.2 p.1,by fun_prop⟩,(stages h k).start _,fun _ => rfl⟩

lemma deform_face (h : ConnectedBelow x n) (φ : C(Δ (k+1),X)) (i : Fin (k+1)) :
    Prism.restrict (deform h φ).toContinuousMap i =
      (deform h (φ.comp (face i))).toContinuousMap :=
  ContinuousMap.ext fun p => DFunLike.congr_fun (coherent h k φ i p.2) p.1

def D (h : ConnectedBelow x n) (k : ℕ) : Chain X k →ₗ[ℤ] Chain X (k+1) :=
  Finsupp.linearCombination ℤ fun φ => sweep (deform h φ).toContinuousMap

lemma D_unit (h : ConnectedBelow x n) (φ : C(Δ k,X)) :
    D h k (unitC φ) = sweep (deform h φ).toContinuousMap := by simp [D,unitC]

theorem deformation (h : ConnectedBelow x n) (z : Chain X (k+1)) :
    bd ℤ X (k+1) (D h (k+1) z) + D h k (bd ℤ X k z) = R h (k+1) z - z := by
  refine hom_ext (f := bd ℤ X (k+1) ∘ₗ D h (k+1) + D h k ∘ₗ bd ℤ X k)
    (g := R h (k+1) - LinearMap.id) (fun φ => ?_) z
  have l := sweep_bd (deform h φ)
  simp only [deform_face] at l
  simp only [LinearMap.comp_apply,LinearMap.add_apply,LinearMap.sub_apply,
    LinearMap.id_apply,bd_single,map_sum,map_smul,D_unit,R_unit]
  exact l

lemma difference (h : ConnectedBelow x n) {z : Chain X (k+1)} (e : bd ℤ X k z = 0) :
    bd ℤ X (k+1) (D h (k+1) z) = R h (k+1) z - z := by
  simpa only [e,map_zero,add_zero] using deformation h z

end Deform

/-! ## The inclusion induces an isomorphism -/

namespace Subcomplex
open Straighten Prism Deform Absolute

def small (x : X) (n : ℕ) : Sub (Sing ℤ X) :=
  fam ℤ (fun _ => {φ | Good x n φ}) (fun _ _ h i => Good.face' h i)

variable [PathConnectedSpace X] (h : ConnectedBelow x n)

def straight (h : ConnectedBelow x n) : Hom (Sing ℤ X) (Sing ℤ X) :=
  ⟨R h,fun _ _ => R_bd h _⟩

lemma into (h : ConnectedBelow x n) :
    Into (straight h) (Pairs.all _) (small x n) := by
  intro k z _
  apply supported_into (T := Set.univ) (f := R h k) _ z (by rw [Finsupp.supported_univ];trivial)
  intro φ _
  change R h k (unitC φ) ∈ Finsupp.supported ℤ ℤ {φ | Good x n φ}
  rw [R_unit]
  exact Finsupp.single_mem_supported ℤ _ (rho_good h φ)

lemma unchanged (h : ConnectedBelow x n) (z : Chain X k) (p : z ∈ (small x n).S k) :
    R h k z = z := by
  refine sub_eq_zero.mp ((Submodule.mem_bot ℤ).mp
    (supported_into (T := {φ | Good x n φ}) (f := R h k - LinearMap.id)
      (S := ⊥) (fun φ m => ?_) z p))
  change R h k (unitC φ) - unitC φ ∈ (⊥ : Submodule ℤ (Chain X k))
  rw [R_unit,rho_id h m,sub_self]
  exact Submodule.zero_mem _

lemma keep (h : ConnectedBelow x n) :
    Into (straight h) (within ℤ ∅) (within ℤ ∅) := by
  intro k z m
  have e := unchanged h (k := k) z ((Finsupp.supported_mono
    (s := {φ : C(Δ k,X) | ∀ t, φ t ∈ (∅ : Set X)})
    (t := {φ | Good x n φ}) (by
      intro φ l
      cases k with
      | zero => exact True.intro
      | succ k => exact (l (corner 0)).elim)) m)
  exact (show (straight h).f k z = z from e).symm ▸ m

lemma zero_prism (h : ConnectedBelow x n) (z : Chain X 0) : D h 0 z = 0 := by
  refine hom_ext (f := D h 0) (g := 0) (fun φ => ?_) z
  change D h 0 (unitC φ) = 0
  rw [D_unit,sweep]
  simp [unitC,Singular.Homotopy.P_single,Singular.Homotopy.prism]

include h in
/-- Ordinary homology of C′ and of C(X), with the empty-simplex term
removed from both. The prism gives the right inverse. Stationarity on
C′ gives the left inverse already on chains. -/
theorem inclusion (k : ℕ) : Function.Bijective
    (inc (le_all (small x n)) (Pairs.le_refl (within ℤ ∅)) (k+1)) := by
  let i := inc (le_all (small x n)) (Pairs.le_refl (within ℤ ∅)) (k+1)
  let r := Pairs.map (straight h) (into h) (keep h) (k+1)
  have l : Function.LeftInverse r i := by
    intro a
    obtain ⟨z,m,rfl⟩ := rep a
    have e := unchanged h (k := k+1) z m.1
    apply congrArg Submodule.Quotient.mk
    exact Subtype.ext e
  have u : Function.RightInverse r i := by
    intro a
    obtain ⟨y,rfl⟩ := project_surj a
    let w : AZ X k := ⟨_,(into_id (le_all _)).Z (into_id (Pairs.le_refl _))
      ((into h).Z (keep h) y.2)⟩
    change project X k w = project X k y
    refine (project_eq _ _).mpr ⟨D h _ (raw X _ y),?_⟩
    have d := deformation h (raw X _ y)
    have e : D h k (bd ℤ X k (raw X _ y)) = 0 := by
      cases k with
      | zero => exact zero_prism h _
      | succ k => rw [abs_bd,map_zero]
    rw [e,add_zero] at d
    exact d
  exact ⟨l.injective,u.surjective⟩

end Subcomplex

/-! ## Step 2. Chains concentrated at the base point -/

namespace Point
open Straighten Prism Deform

abbrev pt (x : X) (k : ℕ) : Chain X k := unitC (ContinuousMap.const _ x)

lemma pt_bd (x : X) (k : ℕ) :
    bd ℤ X k (pt x (k+1)) = if Even k then pt x k else 0 := by
  have e (i : Fin (k+1)) : (ContinuousMap.const (Δ (k+1)) x).comp (face i) =
      ContinuousMap.const (Δ k) x := rfl
  unfold pt unitC
  rw [bd_single]
  simp only [e,← Finset.sum_smul]
  rw [Fin.sum_univ_eq_sum_range (fun i => (-1:ℤ)^i),neg_one_geom_sum]
  by_cases h : Even k <;> simp [h,Nat.even_add_one]

/-- Every cycle concentrated at the point bounds. This includes the
augmentation in degree minus one. -/
lemma point_bounds (x : X) (a : ℤ) (k : ℕ)
    (e : ∀ j, k = j+1 → bd ℤ X j (a • pt x (j+1)) = 0) :
    ∃ b : Chain X (k+1), bd ℤ X k b = a • pt x k := by
  by_cases l : Even k
  · exact ⟨a • pt x (k+1), by rw [map_smul,pt_bd,ite_eq_left l]⟩
  cases k with
  | zero => exact (l (by simp)).elim
  | succ j =>
    have p : Even j := by simpa [Nat.even_add_one] using l
    have q := e j rfl
    rw [map_smul,pt_bd,ite_eq_left p] at q
    have m : a = 0 := by
      simpa [pt,unitC] using congrArg (fun z : Chain X j => z (ContinuousMap.const _ x)) q
    exact ⟨0,by rw [m,zero_smul,map_zero]⟩

lemma constant_bounds {z : Chain X (k+1)} (a : ℤ) (hz : z = a • pt x (k+1))
    (e : bd ℤ X k z = 0) : ∃ b : Chain X (k+2), bd ℤ X (k+1) b = z := by
  subst z
  exact point_bounds x a _ (fun j h => by obtain rfl := Nat.succ.inj h; exact e)

lemma reduced_bottom (x : X) : Subsingleton (HRed ℤ X 0) := by
  have f (a : HRed ℤ X 0) : a = 0 := by
    obtain ⟨z,hz,rfl⟩ := rep a
    let r : ℤ := (show Chain X 0 from z) (ContinuousMap.const _ x)
    have e : (show Chain X 0 from z) = r • pt x 0 := by
      ext φ
      rw [show φ = ContinuousMap.const _ x from ContinuousMap.ext fun y => isEmptyElim y]
      simp [pt,unitC,r]
    obtain ⟨b,hb⟩ := point_bounds x r 0 (by intros;omega)
    exact (cls_zero _).mpr (mem_B.mpr ⟨b,trivial,0,Submodule.zero_mem _,
      (add_zero _).trans (hb.trans e.symm)⟩)
  exact ⟨fun a b => (f a).trans (f b).symm⟩

variable [PathConnectedSpace X]

lemma R_low (h : ConnectedBelow x n) (l : k ≤ n) (z : Chain X k) :
    ∃ a : ℤ, R h k z = a • pt x k := by
  induction z using Finsupp.induction_linear with
  | zero => exact ⟨0,by rw [map_zero,zero_smul]⟩
  | add v w hv hw =>
    obtain ⟨a,e⟩ := hv
    obtain ⟨b,t⟩ := hw
    exact ⟨a+b,by rw [add_smul,map_add,e,t]⟩
  | single φ a =>
    have e : (Finsupp.single φ a : Chain X k) = a • unitC φ := by simp [unitC]
    exact ⟨a,by rw [e,map_smul,R_unit,(rho_good h φ).low l]⟩

theorem reduced_below (h : ConnectedBelow x n) (l : k < n) :
    Subsingleton (HRed ℤ X (k+1)) := by
  have f (a : HRed ℤ X (k+1)) : a = 0 := by
    obtain ⟨z,hz,rfl⟩ := rep a
    change Chain X (k+1) at z
    have e : bd ℤ X k z = 0 := (Submodule.mem_bot ℤ).mp hz.2
    have c : bd ℤ X k (R h (k+1) z) = 0 := by rw [R_bd,e,map_zero]
    obtain ⟨r,m⟩ := R_low (k := k+1) h l z
    obtain ⟨b,t⟩ := constant_bounds r m c
    refine (cls_zero _).mpr (mem_B.mpr ⟨b - D h (k+1) z,trivial,0,
      Submodule.zero_mem _,?_⟩)
    change bd ℤ X (k+1) _ + 0 = _
    rw [map_sub,t,difference h e,add_zero,sub_sub_cancel]
  exact ⟨fun a b => (f a).trans (f b).symm⟩

end Point

/-! ## Step 3. Cones from the barycentre of the opposite face -/

namespace Cones
open Faces

abbrev Horn (j : Fin (n+2)) := sides {i | i ≠ j}

variable (j : Fin (n+2))

/-- The inverse to the coning map of step 3. Send vertex j to the
barycentre of the opposite face and keep the other vertices. -/
def flat : C(Δ (n+2),Δ (n+1)) where
  toFun y := ⟨fun a => y.1 (j.succAbove a) + y.1 j / ((n:ℝ)+1),
    fun _ => add_nonneg (y.2.1 _) (div_nonneg (y.2.1 _) (by positivity)),by
      have e := y.2.2
      rw [Fin.sum_univ_succAbove _ j] at e
      rw [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
      push_cast
      rw [mul_div_cancel₀ _ (by positivity : (n:ℝ)+1 ≠ 0),add_comm]
      exact e⟩
  continuous_toFun := by
    refine Continuous.subtype_mk (continuous_pi fun i => ?_) _
    exact ((continuous_apply _).comp continuous_subtypeVal).add
      (((continuous_apply _).comp continuous_subtypeVal).div_const _)

lemma coord (y : Δ (n+2)) (a : Fin (n+1)) :
    (flat j y).1 a = y.1 (j.succAbove a) + y.1 j / ((n:ℝ)+1) := rfl

lemma fix (y : Δ (n+1)) : flat j (face j y) = y := by
  apply Subtype.ext
  funext i
  rw [coord,at_left,at_miss,zero_div,add_zero]

lemma offset {y : Δ (n+2)} (h : y ∈ Horn j) (z : Δ (n+2)) (e : flat j y = flat j z) :
    z.1 j ≤ y.1 j := by
  obtain ⟨i,m,l⟩ := h
  obtain ⟨a,rfl⟩ := Fin.exists_succAbove_eq m
  have v := congrArg (fun u : Δ (n+1) => u.1 a) e
  change (flat j y).1 a = (flat j z).1 a at v
  rw [coord,coord,l,zero_add] at v
  have k : z.1 j / ((n:ℝ)+1) ≤ y.1 j / ((n:ℝ)+1) :=
    v.symm ▸ le_add_of_nonneg_left (z.2.1 _)
  exact (div_le_div_iff_of_pos_right (by positivity : (0:ℝ) < n+1)).mp k

lemma unique {y z : Δ (n+2)} (hy : y ∈ Horn j) (hz : z ∈ Horn j)
    (e : flat j y = flat j z) : y = z := by
  have v := le_antisymm (offset j hz y e.symm) (offset j hy z e)
  apply Subtype.ext
  funext i
  induction i using Fin.succAboveCases j with
  | x => exact v
  | p a =>
    have w : (flat j y).1 a = (flat j z).1 a := by rw [e]
    rw [coord,coord,v] at w
    exact add_right_cancel w

lemma cover (y : Δ (n+1)) : ∃ z ∈ Horn j, flat j z = y := by
  obtain ⟨a,_,h⟩ := Finset.exists_min_image Finset.univ y.1 Finset.univ_nonempty
  let c := y.1 a
  let z := j.insertNth (α := fun _ => ℝ) (((n:ℝ)+1)*c) fun i => y.1 i - c
  have hj : z j = ((n:ℝ)+1)*c := Fin.insertNth_apply_same _ _ _
  have hi (i) : z (j.succAbove i) = y.1 i - c := Fin.insertNth_apply_succAbove _ _ _ _
  have pos (i) : 0 ≤ z i := by
    induction i using Fin.succAboveCases j with
    | x => rw [hj]; exact mul_nonneg (by positivity) (y.2.1 a)
    | p i => rw [hi]; exact sub_nonneg.mpr (h i (Finset.mem_univ _))
  have s : ∑ i, z i = 1 := by
    rw [Fin.sum_univ_succAbove _ j,hj]
    simp only [hi,Finset.sum_sub_distrib,y.2.2,Finset.sum_const,Finset.card_univ,
      Fintype.card_fin,nsmul_eq_mul]
    push_cast
    ring
  refine ⟨⟨z,pos,s⟩,⟨_,Fin.succAbove_ne j a,(hi a).trans (sub_self _)⟩,?_⟩
  apply Subtype.ext
  funext i
  change z (j.succAbove i) + z j / ((n:ℝ)+1) = _
  rw [hi,hj,mul_div_cancel_left₀ _ (by positivity : (n:ℝ)+1 ≠ 0),sub_add_cancel]

lemma closed_sides : IsClosed (Horn j) := by
  have e : Horn j = ⋃ i : {i // i ≠ j}, {z : Δ (n+2) | z.1 i = 0} := by
    ext z
    simp [Horn,sides]
  rw [e]
  exact isClosed_iUnion_of_finite fun i =>
    isClosed_eq ((continuous_apply _).comp continuous_subtypeVal) continuous_const

def chart : Horn j ≃ₜ Δ (n+1) := by
  let f : Horn j → Δ (n+1) := fun z => flat j z.1
  have h : Function.Bijective f :=
    ⟨fun a b e => Subtype.ext (unique j a.2 b.2 e), fun y => by
      obtain ⟨z,m,e⟩ := cover j y
      exact ⟨⟨z,m⟩,e⟩⟩
  letI : CompactSpace (Horn j) := isCompact_iff_compactSpace.mp (closed_sides j).isCompact
  exact Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective f h)
    ((flat j).continuous.comp continuous_subtypeVal)

def up : C(Δ (n+1),Δ (n+2)) :=
  ⟨fun y => ((chart j).symm y).1,by fun_prop⟩

lemma up_flat {z : Δ (n+2)} (m : z ∈ Horn j) : up j (flat j z) = z :=
  congrArg Subtype.val ((chart j).symm_apply_apply ⟨z,m⟩)

lemma up_edge (y : Δ (n+1)) (m : y ∈ rim _) : up j y = face j y := by
  have a : face j y ∈ Horn j := by
    obtain ⟨i,e⟩ := m
    exact ⟨_,Fin.succAbove_ne j i,(at_left _ _ _).trans e⟩
  exact (congrArg (up j) (fix j y)).symm.trans (up_flat j a)

def tile (i : Fin (n+2)) : C(Δ (n+1),Δ (n+1)) := (flat j).comp (face i)

lemma up_tile {i : Fin (n+2)} (m : i ≠ j) (y : Δ (n+1)) :
    up j (tile j i y) = face i y := up_flat j ⟨i,m,at_miss _ _⟩

lemma tcover (y : Δ (n+1)) : ∃ i, i ≠ j ∧ ∃ z, tile j i z = y := by
  obtain ⟨v,⟨i,m,e⟩,rfl⟩ := cover j y
  exact ⟨i,m,_,congrArg (flat j) (restore i v e)⟩

end Cones

/-! ## The map obtained by coning -/

namespace Fans
open Faces Cones

variable (j : Fin (n+2)) (f : Fin (n+2) → Disk x (n+1))

/-- The maps on the faces agree because each sends its boundary to x. -/
theorem on_horn : ∃ U : C(Horn j,X), ∀ i, ∀ h : i ≠ j, ∀ y, U ⟨face i y,i,h,at_miss i y⟩ =
    (f i).1 y := by
  obtain ⟨b,hb⟩ := paste {i | i ≠ j} (fun i => (f i).1) (by
    intro i _ l _ y ei el
    by_cases e : l = i
    · subst l; rfl
    exact ((f i).2 _ (erase_mem e y ei el)).trans
      ((f l).2 _ (erase_mem (Ne.symm e) y el ei)).symm)
  exact ⟨b,fun i h y => (hb i h ⟨_,i,h,at_miss i y⟩ (at_miss _ _)).trans
    (congrArg (f i).1 (erase_face i y))⟩

lemma exists_fan : ∃ F : Disk x (n+1), ∀ i, i ≠ j → ∀ y, F.1 (tile j i y) = (f i).1 y := by
  obtain ⟨b,hb⟩ := on_horn j f
  let F := b.comp (chart j).symm.toContinuousMap
  have e (i) (m : i ≠ j) (y) : F (tile j i y) = (f i).1 y :=
    (congrArg b (Subtype.ext (up_tile j m y))).trans (hb i m y)
  refine ⟨⟨F,?_⟩,e⟩
  intro y m
  obtain ⟨i,h,z,rfl⟩ := tcover j y
  rw [e i h]
  apply (f i).2
  obtain ⟨a,ha⟩ := Fin.exists_succAbove_eq h.symm
  have l := (up_tile j h z).symm.trans (up_edge j _ m)
  refine ⟨a,?_⟩
  rw [← at_left i z a,ha,l,at_miss]

def fan := (exists_fan j f).choose

lemma fan_tile {i : Fin (n+2)} (m : i ≠ j) (y) :
    (fan j f).1 (tile j i y) = (f i).1 y := (exists_fan j f).choose_spec i m y

lemma ext {g h : Disk x (n+1)}
    (e : ∀ i, i ≠ j → ∀ y, g.1 (tile j i y) = h.1 (tile j i y)) : g = h := by
  refine Subtype.ext (ContinuousMap.ext fun y => ?_)
  obtain ⟨i,m,z,rfl⟩ := tcover j y
  exact e i m z

lemma fan_same (g : Fin (n+2) → Disk x (n+1))
    (h : ∀ i, i ≠ j → f i = g i) : fan j f = fan j g := by
  apply ext j
  intro i e z
  rw [fan_tile _ _ e,fan_tile _ _ e,h i e]

lemma fan_null (h : ∀ i, i ≠ j → f i = emptyDisk x _) : fan j f = emptyDisk x _ := by
  apply ext j
  intro i e z
  rw [fan_tile _ _ e,h i e]
  rfl

lemma fan_deform (g : Fin (n+2) → Disk x (n+1))
    (h : ∀ i, (f i).1.HomotopicRel (g i).1 (rim (n+1))) :
    (fan j f).1.HomotopicRel (fan j g).1 (rim (n+1)) := by
  let H := fun i => (h i).some
  let a := ContinuousMap.const I x
  let p (i) : Disk a (n+1) :=
    ⟨(⟨fun z => H i (z.2,z.1),by fun_prop⟩ : C(Δ (n+1) × I,X)).curry,fun y m =>
      ContinuousMap.ext fun t => ((H i).eq_fst t m).trans ((f i).2 _ m)⟩
  let K := (fan j p).1
  refine ⟨⟨⟨⟨fun q => K q.2 q.1, by fun_prop⟩,fun y => ?_,fun y => ?_⟩,
    fun t y m => (DFunLike.congr_fun ((fan j p).2 _ m) t).trans ((fan j f).2 _ m).symm⟩⟩
  · obtain ⟨i,m,z,rfl⟩ := tcover j y
    change (fan j p).1 (tile j i z) 0 = _
    rw [fan_tile _ _ m,fan_tile _ _ m]
    exact (H i).apply_zero z
  · obtain ⟨i,m,z,rfl⟩ := tcover j y
    change (fan j p).1 (tile j i z) 1 = _
    rw [fan_tile _ _ m,fan_tile _ _ m]
    exact (H i).apply_one z

/-- Straight lines between inclusion and the coning map fix the rim. -/
theorem coning (τ : C(Δ (n+2),X)) (faces : ∀ i, τ.comp (face i) = (f i).1) :
    (f j).1.HomotopicRel (fan j f).1 (rim (n+1)) := by
  let u (p : I × Δ (n+1)) : Δ (n+2) :=
    ⟨(1-(p.1:ℝ)) • (face j p.2).1 + (p.1:ℝ) • (up j p.2).1,
      convex_splx _ (face j p.2).2 (up j p.2).2
        (sub_nonneg.mpr p.1.2.2) p.1.2.1 (by ring)⟩
  have a (y) : u (0,y) = face j y := Subtype.ext (by simp [u])
  have b (y) : u (1,y) = up j y := Subtype.ext (by simp [u])
  refine ⟨⟨⟨⟨fun p => τ (u p),by unfold u;fun_prop⟩,
    fun y => (congrArg τ (a y)).trans (DFunLike.congr_fun (faces j) _),
    fun y => (congrArg τ (b y)).trans ?_⟩,fun t y m => ?_⟩⟩
  · obtain ⟨i,h,z,rfl⟩ := tcover j y
    rw [up_tile _ h,fan_tile _ _ h]
    exact DFunLike.congr_fun (faces i) z
  · have e : u (t,y) = face j y := by
      apply Subtype.ext
      change (1-(t:ℝ)) • (face j y).1 + (t:ℝ) • (up j y).1 = _
      rw [up_edge j y m,← add_smul,sub_add_cancel,one_smul]
    exact (congrArg τ e).trans (DFunLike.congr_fun (faces j) _)

/-- Filling a horn by the projection from a point outside the simplex. -/
theorem fill_horn : ∃ τ : C(Δ (n+2),X), ∀ i, i ≠ j → τ.comp (face i) = (f i).1 := by
  obtain ⟨U,h⟩ := on_horn j f
  obtain ⟨r,e⟩ := Arche.Lessons.SimplicialSets.Realisation.exists_retraction j
  let p : C(Δ (n+2),Horn j) := r
  refine ⟨U.comp p,fun i h' => ContinuousMap.ext fun z => ?_⟩
  have w : p (face i z) = ⟨_,i,h',at_miss i z⟩ := e ⟨_,i,h',at_miss i z⟩
  exact (congrArg U w).trans (h i h' z)

end Fans

/-! ## The product of disjoint pieces -/

namespace Parts
open Cones Fans Compress

variable (T : Chart (n+1)) (j : Fin (n+3)) (f : Fin (n+3) → Disk x (n+2))

def part (s : Finset (Fin (n+3))) :=
  fan j (fun i => if i ∈ s then f i else emptyDisk x _)

lemma piece {s : Finset (Fin (n+3))} {i} (m : i ≠ j) (z) :
    (part j f s).1 (tile j i z) = if i ∈ s then (f i).1 z else x := by
  rw [part,fan_tile _ _ m]
  split <;> rfl

lemma none (s : Finset (Fin (n+3))) (w : ∀ i ∈ s, f i = emptyDisk x _) :
    part j f s = emptyDisk x _ := by
  apply fan_null
  intro i _
  split
  · exact w _ ‹_›
  · rfl

lemma sparse (s : Finset (Fin (n+3))) (w : ∀ i, i ≠ j → i ∉ s → f i = emptyDisk x _) :
    part j f s = fan j f := by
  apply fan_same
  intro i m
  split
  · rfl
  · exact (w _ m ‹_›).symm

lemma part_deform (g : Fin (n+3) → Disk x (n+2))
    (h : ∀ i, (f i).1.HomotopicRel (g i).1 (rim (n+2))) (s : Finset (Fin (n+3))) :
    piClass T (part j f s) = piClass T (part j g s) := by
  apply (class_iff T _ _).mpr
  apply fan_deform
  intro i
  split
  · exact h _
  · exact ContinuousMap.HomotopicRel.refl _

def spot (i : Fin (n+3)) : Fin (n+1) → I := T.e.symm (tile j i (centre T))

lemma spot_inj {s : Finset (Fin (n+3))} (skip : j ∉ s) :
    Set.InjOn (spot T j) (s : Set (Fin (n+3))) := by
  intro i mi l ml e
  have a : i ≠ j := by rintro rfl; exact skip mi
  have b : l ≠ j := by rintro rfl; exact skip ml
  have eq := congrArg (up j) (T.e.symm.injective e)
  rw [up_tile _ a,up_tile _ b] at eq
  by_contra v
  obtain ⟨k,w⟩ := Fin.exists_succAbove_eq v
  apply Compress.interior T
  refine ⟨k,?_⟩
  rw [← at_left l (centre T) k,w,← eq,at_miss]

/-- Arrange that a cut separates the actual supports, by shrinking
each map in its own copy of the simplex. -/
theorem arrange (m : Fin (n+1)) (a : I) :
    ∃ g : Fin (n+3) → Disk x (n+2),
      (∀ i, (f i).1.HomotopicRel (g i).1 (rim (n+2))) ∧
      ∀ i y, (g i).1 y ≠ x →
        (spot T j i m < a → T.e.symm (tile j i y) m < a) ∧
        (a < spot T j i m → a < T.e.symm (tile j i y) m) := by
  let U (i : Fin (n+3)) : Set (Δ (n+2)) :=
    {y | (spot T j i m < a → T.e.symm (tile j i y) m < a) ∧
         (a < spot T j i m → a < T.e.symm (tile j i y) m)}
  have op (i) : IsOpen (U i) := by
    have c := (continuous_apply m).comp (T.e.symm.continuous.comp (tile j i).continuous)
    rcases lt_trichotomy (spot T j i m) a with l | l | l
    · simpa [U,l,not_lt.mpr l.le,Function.comp_def] using isOpen_lt c (continuous_const (y := a))
    · simp [U,l]
    · simpa [U,l,not_lt.mpr l.le,Function.comp_def] using isOpen_lt (continuous_const (y := a)) c
  choose g h v using fun i => shrink T (f i) (U i) (op i)
    (show centre T ∈ U i from ⟨id,id⟩)
  exact ⟨g,h,v⟩

/-- A nontrivial collection of pieces splits into two smaller ones.
The identity is in the actual group, before taking the abelianization. -/
theorem split_all (s : Finset (Fin (n+3))) (w : j ∉ s) (h : 1 < s.card) :
    ∃ U L : Finset (Fin (n+3)), U.Nonempty ∧ L.Nonempty ∧ Disjoint U L ∧ U ∪ L = s ∧
      ∀ f : Fin (n+3) → Disk x (n+2),
      piClass T (part j f s) = piClass T (part j f U) * piClass T (part j f L) := by
  obtain ⟨m,a,sep,⟨b,hb,lo⟩,⟨c,hc,hi⟩⟩ := Cuts.plane (spot T j) s h (spot_inj T j w)
  let U := s.filter (fun i => a < spot T j i m)
  let L := s.filter (fun i => spot T j i m < a)
  have ul : U ∪ L = s := by
    ext i
    simp only [U,L,Finset.mem_union,Finset.mem_filter]
    exact ⟨fun p => p.elim And.left And.left,fun k =>
      (lt_or_gt_of_ne (sep i k)).elim (fun l => .inr ⟨k,l⟩) (fun l => .inl ⟨k,l⟩)⟩
  have dj : Disjoint U L := Finset.disjoint_left.mpr fun _ u l =>
    (Finset.mem_filter.mp u).2.not_gt (Finset.mem_filter.mp l).2
  refine ⟨U,L,⟨c,Finset.mem_filter.mpr ⟨hc,hi⟩⟩,⟨b,Finset.mem_filter.mpr ⟨hb,lo⟩⟩,
    dj,ul,fun f => ?_⟩
  obtain ⟨g,e,v⟩ := arrange T j f m a
  rw [part_deform T j f g e s,part_deform T j f g e U,part_deform T j f g e L]
  apply Cuts.slabs _ _ _ m a
  · intro t ht
    obtain ⟨i,u,y,r⟩ := tcover j (T.e t)
    have p : T.e.symm (tile j i y) m ≤ a := by rw [r,T.e.symm_apply_apply]; exact ht
    change (part j g s).1 (T.e t) = (part j g L).1 (T.e t) ∧ (part j g U).1 (T.e t) = x
    rw [← r,piece _ _ u,piece _ _ u,piece _ _ u]
    by_cases q : (g i).1 y = x
    · simp [q]
    by_cases z : i ∈ s
    · have lt := lt_of_le_of_ne (not_lt.mp (fun o => p.not_gt ((v i y q).2 o))) (sep _ z)
      simp [L,U,z,lt,not_lt.mpr lt.le]
    · simp [L,U,z]
  · intro t ht
    obtain ⟨i,u,y,r⟩ := tcover j (T.e t)
    have p : a ≤ T.e.symm (tile j i y) m := by rw [r,T.e.symm_apply_apply]; exact ht
    change (part j g s).1 (T.e t) = (part j g U).1 (T.e t) ∧ (part j g L).1 (T.e t) = x
    rw [← r,piece _ _ u,piece _ _ u,piece _ _ u]
    by_cases q : (g i).1 y = x
    · simp [q]
    by_cases z : i ∈ s
    · have lt := lt_of_le_of_ne (not_lt.mp (fun o => p.not_gt ((v i y q).1 o))) (sep _ z).symm
      simp [L,U,z,lt,not_lt.mpr lt.le]
    · simp [L,U,z]

theorem split (s : Finset (Fin (n+3))) (w : j ∉ s) (h : 1 < s.card) :
    ∃ U L : Finset (Fin (n+3)), U.Nonempty ∧ L.Nonempty ∧ Disjoint U L ∧ U ∪ L = s ∧
      piClass T (part j f s) = piClass T (part j f U) * piClass T (part j f L) := by
  obtain ⟨U,L,a,b,c,d,e⟩ := split_all (x := x) T j s w h
  exact ⟨U,L,a,b,c,d,e f⟩

end Parts

/-! ## The sum of the pieces after abelianization -/

namespace AddPieces
open Cones Fans Parts

/-- The receiving group for the alternating face relation. -/
abbrev A (n : ℕ) (X : Type*) [TopologicalSpace X] (x : X) :=
  Additive (Group.Abelianization (π_ (n+1) X x))

def ab (a : π_ (n+1) X x) : A n X x := Additive.ofMul (Group.Abelianization.of a)

lemma ab_mul (a b : π_ (n+1) X x) : ab (a*b) = ab a + ab b :=
  congrArg Additive.ofMul (map_mul Group.Abelianization.of a b)

lemma ab_one : ab (1 : π_ (n+1) X x) = 0 := rfl

variable (T : Chart (n+1)) (j : Fin (n+3)) (f : Fin (n+3) → Disk x (n+2))

def symb (v : Disk x (n+2)) := ab (piClass T v)

lemma symb_null : symb T (emptyDisk x _) = 0 := rfl

def single (i : Fin (n+3)) (v : Disk x (n+2)) := part j (fun _ => v) {i}

lemma alone (i : Fin (n+3)) : part j f {i} = single j i (f i) := by
  apply fan_same
  intro l _
  by_cases e : l = i
  · rw [e]
  · simp [e]

lemma single_empty (i : Fin (n+3)) : single j i (emptyDisk x _) = emptyDisk x _ :=
  Parts.none _ _ _ (fun _ _ => rfl)

theorem disjoint_sum (s : Finset (Fin (n+3))) (w : j ∉ s) :
    symb T (part j f s) = ∑ i ∈ s, symb T (single j i (f i)) := by
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    rcases lt_trichotomy s.card 1 with l | l | l
    · obtain rfl := Finset.card_eq_zero.mp (show s.card = 0 by omega)
      rw [Parts.none j f _ (by simp),symb_null,Finset.sum_empty]
    · obtain ⟨i,rfl⟩ := Finset.card_eq_one.mp l
      rw [alone,Finset.sum_singleton]
    obtain ⟨U,L,⟨a,u⟩,⟨b,v⟩,dj,rfl,e⟩ := Parts.split T j f s w l
    have lU : U ⊂ U ∪ L := (Finset.ssubset_iff_of_subset Finset.subset_union_left).mpr
      ⟨b,Finset.mem_union.mpr (.inr v),fun t => Finset.disjoint_left.mp dj t v⟩
    have lL : L ⊂ U ∪ L := (Finset.ssubset_iff_of_subset Finset.subset_union_right).mpr
      ⟨a,Finset.mem_union.mpr (.inl u),Finset.disjoint_left.mp dj u⟩
    rw [Finset.sum_union dj,← ih _ lU (fun t => w (lU.1 t)),
      ← ih _ lL (fun t => w (lL.1 t))]
    exact (congrArg ab e).trans (ab_mul _ _)

lemma relation (τ : C(Δ (n+3),X)) (faces : ∀ i, τ.comp (face i) = (f i).1) :
    symb T (f j) = ∑ i ∈ Finset.univ.erase j, symb T (single j i (f i)) := by
  rw [← disjoint_sum T j f _ (Finset.notMem_erase _ _),
    sparse _ _ _ (by intro i ne; simp [ne])]
  exact congrArg ab ((class_iff _ _ _).mpr (coning j f τ faces))

lemma adjacent (i : Fin (n+3)) (τ : C(Δ (n+3),X))
    (faces : ∀ k, τ.comp (face k) = (f k).1)
    (w : ∀ k, k ≠ j → k ≠ i → f k = emptyDisk x _) :
    piClass T (f j) = piClass T (single j i (f i)) := by
  rw [← alone j f i,sparse j f _ (fun k a b => w k a (by simpa using b))]
  exact (class_iff _ _ _).mpr (coning j f τ faces)

end AddPieces

/-! ## Repetition of a vertex and cancellation of adjacent pieces -/

namespace Twins
open Cones Fans Parts AddPieces

/-- Repeating vertex i gives a simplex with exactly two specified
adjacent faces. On all other faces the map factors through the rim. -/
def repeatVertex (i : Fin (n+2)) : C(Δ (n+3),Δ (n+2)) :=
  aff (convex_splx _) (fun j => corner (i.predAbove j))

lemma repeat_first (i : Fin (n+2)) : (repeatVertex i).comp (face i.castSucc) =
    ContinuousMap.id _ := by
  rw [repeatVertex,aff_face]
  simpa only [Function.comp_def,Fin.predAbove_succAbove] using aff_id (n+2)

lemma repeat_second (i : Fin (n+2)) : (repeatVertex i).comp (face i.succ) =
    ContinuousMap.id _ := by
  have e (k) : i.predAbove (i.succ.succAbove k) = k :=
    Fin.succAbove_right_injective (Fin.succ_succAbove_predAbove (Fin.succAbove_ne i.succ k))
  rw [repeatVertex,aff_face]
  simp only [Function.comp_def,e,aff_id]

lemma repeat_only {i : Fin (n+2)} {j k : Fin (n+3)}
    (l : j ≠ i.castSucc) (r : j ≠ i.succ) (e : i.predAbove j = i.predAbove k) : j = k := by
  by_cases a : k = i.castSucc
  · have m : k ≠ i.succ := by rw [a]; exact Fin.castSucc_lt_succ.ne
    exact (Fin.succ_succAbove_predAbove r).symm.trans
      ((congrArg i.succ.succAbove e).trans (Fin.succ_succAbove_predAbove m))
  exact (Fin.succAbove_predAbove l).symm.trans
    ((congrArg i.castSucc.succAbove e).trans (Fin.succAbove_predAbove a))

lemma repeat_other {i : Fin (n+2)} {j : Fin (n+3)}
    (l : j ≠ i.castSucc) (r : j ≠ i.succ) (z : Δ (n+2)) :
    repeatVertex i (face j z) ∈ rim _ := by
  refine ⟨i.predAbove j,?_⟩
  change (((repeatVertex i).comp (face j)) z).1 _ = _
  rw [repeatVertex,aff_face]
  simp only [aff,corner,Function.comp_apply,ContinuousMap.coe_mk,Finset.sum_apply,Pi.smul_apply,
    Pi.single_apply,smul_eq_mul]
  exact Finset.sum_eq_zero fun k _ => by
    rw [ite_eq_right (fun m => Fin.ne_succAbove j k (repeat_only l r m)),mul_zero]

def copies (i : Fin (n+2)) (v : Disk x (n+2)) (k : Fin (n+3)) :=
  if k = i.castSucc ∨ k = i.succ then v else emptyDisk x _

lemma copy_face (i : Fin (n+2)) (v : Disk x (n+2)) (k : Fin (n+3)) :
    (v.1.comp (repeatVertex i)).comp (face k) = (copies i v k).1 := by
  rw [ContinuousMap.comp_assoc,copies]
  split
  · rename_i h
    rcases h with rfl | rfl <;> simp only [repeat_first,repeat_second,ContinuousMap.comp_id]
  · rename_i h
    exact ContinuousMap.ext fun y => v.2 _ (repeat_other (not_or.mp h).1 (not_or.mp h).2 y)

variable (T : Chart (n+1)) (v : Disk x (n+2))

lemma first (i : Fin (n+2)) :
    piClass T (single i.castSucc i.succ v) = piClass T v := by
  have h := adjacent T i.castSucc (copies i v) i.succ _ (copy_face i v)
    (fun k a b => by simp [copies,a,b])
  simpa [copies] using h.symm

lemma second (i : Fin (n+2)) :
    piClass T (single i.succ i.castSucc v) = piClass T v := by
  have h := adjacent T i.succ (copies i v) i.castSucc _ (copy_face i v)
    (fun k a b => by simp [copies,a,b])
  simpa [copies] using h.symm

/-- Two consecutive nonconstant pieces from a repeated vertex cancel.
This determines the orientation signs without making a choice of basis. -/
lemma cancellation (i : Fin (n+2)) (hi : i ≠ 0) :
    symb T (single 0 i.castSucc v) + symb T (single 0 i.succ v) = 0 := by
  have e := relation T 0 (copies i v) _ (copy_face i v)
  have a : (0 : Fin (n+3)) ≠ i.castSucc :=
    fun e => hi (Fin.ext (congrArg (fun z : Fin (n+3) => z.val) e.symm))
  have b : (0 : Fin (n+3)) ≠ i.succ := Ne.symm (Fin.succ_ne_zero i)
  have s : ({i.castSucc,i.succ} : Finset _) ⊆ Finset.univ.erase (0 : Fin (n+3)) := by
    intro k hk
    simp at hk
    rcases hk with rfl | rfl <;> simp [Ne.symm a,Ne.symm b]
  rw [← Finset.sum_subset s (fun k _ m => by
    have q : ¬ (k = i.castSucc ∨ k = i.succ) := by simpa using m
    rw [show copies i v k = emptyDisk x _ from ite_eq_right q,single_empty,symb_null])] at e
  have m : i.castSucc ≠ i.succ := Fin.castSucc_lt_succ.ne
  simpa [copies,a,b,m,symb_null] using e.symm

end Twins

/-! ## The alternating face relation -/

namespace Signs
open Cones Fans Parts AddPieces Twins

variable (T : Chart (n+1)) (v : Disk x (n+2))

lemma weight (i : Fin (n+2)) :
    symb T (single 0 i.succ v) = (-1:ℤ)^i.val • symb T v := by
  induction i using Fin.induction with
  | zero =>
    rw [Fin.val_zero,pow_zero,one_smul]
    exact congrArg ab (first T v 0)
  | succ a ih =>
    have w := cancellation T v a.succ (Fin.succ_ne_zero _)
    change symb T (single 0 a.castSucc.succ v) + _ = 0 at w
    rw [ih] at w
    rw [Fin.val_succ,pow_succ',mul_smul,neg_one_smul]
    exact eq_neg_of_add_eq_zero_right w

/-- Step 3, in the abelianization for dimension one. In all higher
dimensions projection to this group is injective. -/
theorem alternating (τ : C(Δ (n+3),X)) (f : Fin (n+3) → Disk x (n+2))
    (faces : ∀ i, τ.comp (face i) = (f i).1) :
    ∑ i : Fin (n+3), (-1:ℤ)^i.val • symb T (f i) = 0 := by
  have e := relation T 0 f τ faces
  rw [Finset.sum_erase_eq_sub (Finset.mem_univ _),Fin.sum_univ_succ,add_sub_cancel_left] at e
  simp only [weight] at e
  rw [Fin.sum_univ_succ,Fin.val_zero,pow_zero,one_smul,e]
  simp only [Fin.val_succ,pow_succ',mul_smul,neg_one_smul,Finset.sum_neg_distrib,add_neg_cancel]

end Signs

/-! ## The two pieces of the middle face -/

namespace Two
open Cones Fans Parts AddPieces Twins

variable (T : Chart (n+1)) (j : Fin (n+3))

def ordered {G : Type*} [Mul G] (rev : Bool) (a b : G) :=
  if rev then b * a else a * b

lemma two (a b : Fin (n+3)) (u : a ≠ j) (v : b ≠ j) (l : a ≠ b) :
    ∃ rev : Bool, ∀ f : Fin (n+3) → Disk x (n+2),
      piClass T (part j f {a,b}) = ordered rev
        (piClass T (single j a (f a))) (piClass T (single j b (f b))) := by
  have w : ({a,b} : Finset _).card = 2 := by simp [l]
  obtain ⟨U,L,h,k,d,e,t⟩ := Parts.split_all (x := x) T j {a,b} (by simp [Ne.symm u,Ne.symm v]) (by omega)
  have size := Finset.card_union_of_disjoint d
  rw [e,w] at size
  have := Finset.card_pos.mpr h
  have := Finset.card_pos.mpr k
  obtain ⟨p,rfl⟩ := Finset.card_eq_one.mp (show U.card = 1 by omega)
  obtain ⟨q,rfl⟩ := Finset.card_eq_one.mp (show L.card = 1 by omega)
  simp only [alone] at t
  have r : p = a ∨ p = b := by
    have m : p ∈ ({a,b} : Finset _) := e ▸ Finset.mem_union.mpr (.inl (Finset.mem_singleton_self p))
    simpa using m
  have s : q = a ∨ q = b := by
    have m : q ∈ ({a,b} : Finset _) := e ▸ Finset.mem_union.mpr (.inr (Finset.mem_singleton_self q))
    simpa using m
  rcases r with rfl | rfl <;> rcases s with rfl | rfl
  · simp at d
  · exact ⟨false,t⟩
  · exact ⟨true,t⟩
  · simp at d

abbrev i₀ (n : ℕ) : Fin (n+3) := 0
abbrev i₁ (n : ℕ) : Fin (n+3) := (0 : Fin (n+2)).succ
abbrev i₂ (n : ℕ) : Fin (n+3) := (0 : Fin (n+1)).succ.succ

lemma ne01 : i₀ n ≠ i₁ n := (Fin.succ_ne_zero _).symm
lemma ne02 : i₀ n ≠ i₂ n := (Fin.succ_ne_zero _).symm
lemma ne12 : i₁ n ≠ i₂ n := fun m => (Fin.succ_ne_zero _).symm (Fin.succ_injective _ m)

/-- Coning from the middle face has two positive pieces. They yield
the product in a uniform order fixed by the chart, even for the fundamental group. -/
theorem binary : ∃ rev : Bool, ∀ (f : Fin (n+3) → Disk x (n+2)) (τ : C(Δ (n+3),X)),
    (∀ i, τ.comp (face i) = (f i).1) →
    (∀ i, i ≠ i₀ n → i ≠ i₁ n → i ≠ i₂ n → f i = emptyDisk x _) →
    piClass T (f (i₁ n)) = ordered rev (piClass T (f (i₀ n))) (piClass T (f (i₂ n))) := by
  obtain ⟨rev,r⟩ := two (x := x) T (i₁ n) (i₀ n) (i₂ n) ne01 ne12.symm ne02
  refine ⟨rev,fun f τ faces w => ?_⟩
  have a : piClass T (single (i₁ n) (i₀ n) (f (i₀ n))) = piClass T (f (i₀ n)) :=
    second T _ 0
  have b : piClass T (single (i₁ n) (i₂ n) (f (i₂ n))) = piClass T (f (i₂ n)) :=
    first T _ (0 : Fin (n+1)).succ
  have t := r f
  rw [a,b,sparse _ _ _ (by
    intro i m k
    simp at k
    exact w i k.1 m k.2)] at t
  rw [(class_iff _ _ _).mpr (coning (i₁ n) f τ faces)]
  exact t

/-- Take the two prescribed faces, fill the horn and read off the missing
one. Its boundary is constant as every edge of the horn lies in a given face. -/
theorem join (a b : Disk x (n+2)) :
    ∃ (τ : C(Δ (n+3),X)) (f : Fin (n+3) → Disk x (n+2)),
      (∀ i, τ.comp (face i) = (f i).1) ∧ f (i₀ n) = a ∧ f (i₂ n) = b ∧
      (∀ i, i ≠ i₀ n → i ≠ i₁ n → i ≠ i₂ n → f i = emptyDisk x _) := by
  let g (i) := if i = i₀ n then a else if i = i₂ n then b else emptyDisk x _
  obtain ⟨τ,h⟩ := fill_horn (i₁ n) g
  have based (i) : Based x (τ.comp (face i)) := by
    by_cases q : i = i₁ n
    · subst i
      rintro y ⟨l,e⟩
      let z := face (i₁ n) y
      let j := (i₁ n).succAbove l
      have m : j ≠ i₁ n := Fin.succAbove_ne _ _
      have w : z.1 j = 0 := (at_left _ y l).trans e
      have v : erase j z w ∈ rim _ := erase_mem m.symm z w (at_miss _ _)
      change τ z = x
      calc
        τ z = τ (face j (erase j z w)) := congrArg τ (restore _ _ _).symm
        _ = (g j).1 (erase j z w) := DFunLike.congr_fun (h j m) _
        _ = x := (g j).2 _ v
    · rw [h _ q]
      exact (g i).2
  let f (i) : Disk x (n+2) := ⟨_,based i⟩
  have e (i) (m : i ≠ i₁ n) : f i = g i := Subtype.ext (h _ m)
  have ha : f (i₀ n) = a := (e _ ne01).trans (ite_eq_left rfl)
  have hb : f (i₂ n) = b := by rw [e _ ne12.symm]; simp [g,ne02.symm]
  have zero (i) (r : i ≠ i₀ n) (s : i ≠ i₁ n) (t : i ≠ i₂ n) : f i = emptyDisk x _ :=
    by rw [e i s]; simp [g,r,t]
  exact ⟨τ,f,fun _ => rfl,ha,hb,zero⟩

end Two

/-! ## The order of the edges in dimension one -/

namespace Triangle
open Two Arche.Lessons.Fibrations.Boundary

/-- In dimension one, check the order explicitly for an increasing
identification of the interval. Mathlib writes paths in composition
order. Thus the product on the right traverses edge 2 and then edge 0. -/
theorem triangle (T : Chart 1) (t₀ : T.e 0 = corner 0) (t₁ : T.e 1 = corner 1)
    (τ : C(Δ 3,X)) (f : Fin 3 → Disk x 2) (faces : ∀ i, τ.comp (face i) = (f i).1) :
    piClass T (f 1) = piClass T (f 0) * piClass T (f 2) := by
  let L (t : Fin 1 → I) := Function.update t 0 (projIcc 0 1 zero_le_one (2 * t 0 : ℝ))
  let R (t : Fin 1 → I) := Function.update t 0 (projIcc 0 1 zero_le_one (2 * t 0 - 1 : ℝ))
  have lc : Continuous L := continuous_id.update _ (continuous_projIcc.comp (by fun_prop))
  have rc : Continuous R := continuous_id.update _ (continuous_projIcc.comp (by fun_prop))
  have all (t : Fin 1 → I) (a : I) : Function.update t 0 a = fun _ => a := by
    funext i; rw [Subsingleton.elim i 0,Function.update_self]
  let g (t : Fin 1 → I) := if (t 0:ℝ) ≤ 1/2 then face (2:Fin 3) (T.e (L t))
    else face (0:Fin 3) (T.e (R t))
  have ec (i : Fin 3) (j : Fin 2) : face i (corner j) = corner (i.succAbove j) :=
    aff_corner _ _ _
  have gc : Continuous g := by
    unfold g
    apply Continuous.if_le (by fun_prop) (by fun_prop) (by fun_prop) continuous_const
    intro t h
    have l : L t = 1 := by
      unfold L
      rw [all,projIcc_of_right_le _ (by linarith)]
      rfl
    have r : R t = 0 := by
      unfold R
      rw [all,projIcc_of_le_left _ (by linarith)]
      rfl
    rw [l,r,t₁,t₀,ec,ec]; rfl
  let a (t) := face (1:Fin 3) (T.e t)
  have edge (t) (ht : t ∈ Cube.boundary (Fin 1)) : g t = a t := by
    obtain ⟨i,w⟩ := ht
    rcases w with w | w
    · obtain rfl : t = 0 := funext fun k => by rw [Subsingleton.elim k i,w];rfl
      have l : L 0 = 0 := by
        unfold L
        rw [all,projIcc_of_le_left _ (by norm_num)]
        rfl
      unfold a g
      rw [ite_eq_left (by norm_num),l,t₀,ec,ec];rfl
    · obtain rfl : t = 1 := funext fun k => by rw [Subsingleton.elim k i,w];rfl
      have r : R 1 = 1 := by
        unfold R
        rw [all,projIcc_of_right_le _ (by norm_num)]
        rfl
      unfold a g
      rw [ite_eq_right (by norm_num),r,t₁,ec,ec];rfl
  let U (p : I × (Fin 1 → I)) : Δ 3 :=
    ⟨(1-(p.1:ℝ)) • (a p.2).1 + (p.1:ℝ) • (g p.2).1,
      convex_splx _ (a p.2).2 (g p.2).2 (sub_nonneg.mpr p.1.2.2) p.1.2.1 (by ring)⟩
  have b (y) : U (0,y) = a y := Subtype.ext (by simp [U])
  have d (y) : U (1,y) = g y := Subtype.ext (by simp [U])
  change cl (cube T (f 1)) = cl (cube T (f 0)) * cl (cube T (f 2))
  rw [cl_mul 0]
  refine Quotient.sound (show GenLoop.Homotopic (cube T (f 1))
    (GenLoop.transAt 0 (cube T (f 2)) (cube T (f 0))) from ?_)
  refine ⟨⟨⟨⟨fun p => τ (U p),by unfold U a;fun_prop⟩,
    fun y => (congrArg τ (b y)).trans (DFunLike.congr_fun (faces 1) _),
    fun y => (congrArg τ (d y)).trans ?_⟩,fun s y h => ?_⟩⟩
  · change τ (g y) = GenLoop.transAt _ _ _ _
    rw [trans_apply]
    unfold g
    split
    · exact DFunLike.congr_fun (faces 2) _
    · exact DFunLike.congr_fun (faces 0) _
  · have e : U (s,y) = a y := by
      apply Subtype.ext
      change (1-(s:ℝ)) • (a y).1 + (s:ℝ) • (g y).1 = _
      rw [edge y h,← add_smul,sub_add_cancel,one_smul]
    exact (congrArg τ e).trans (DFunLike.congr_fun (faces 1) _)

end Triangle

/-! ## Step 4. Well-definedness of the normalized class -/

namespace Image
open Prism Point Absolute

/-- The actual singular cycle of a based simplex. -/
def normalized (x : X) (φ : C(Δ k,X)) : Chain X k := unitC φ - pt x _

lemma bd_normal (x : X) (φ : C(Δ (k+1),X)) :
    bd ℤ X k (normalized x φ) =
      ∑ i : Fin (k+1), (-1:ℤ)^i.val • normalized x (φ.comp (face i)) := by
  simp only [normalized,pt,unitC,map_sub,bd_single,smul_sub,Finset.sum_sub_distrib]
  rfl

lemma norm_const (x : X) (k : ℕ) : normalized x (ContinuousMap.const (Δ k) x) = 0 := sub_self _

lemma closed (f : Disk x (n+1)) : bd ℤ X n (normalized x f.1) = 0 := by
  rw [bd_normal]
  exact Finset.sum_eq_zero fun i _ => by rw [(based_iff _).mp f.2 i,norm_const,smul_zero]

def z (f : Disk x (n+1)) : AZ X n := cycle (closed f)
def image (f : Disk x (n+1)) := project X n (z f)

lemma raw_z (f : Disk x (n+1)) : raw X n (z f) = normalized x f.1 := rfl

lemma z_null (x : X) : z (emptyDisk x (n+1)) = 0 := Subtype.ext (norm_const x _)

lemma image_null (x : X) : image (emptyDisk x (n+1)) = 0 := by
  rw [image,z_null,map_zero]

lemma descends (T : Chart n) (f g : Disk x (n+1)) (h : piClass T f = piClass T g) :
    image f = image g := by
  obtain ⟨b,e⟩ := Prism.relative ((class_iff T g f).mp h.symm)
  refine (project_eq _ _).mpr ⟨b,?_⟩
  rw [e,raw_z,raw_z,normalized,normalized,sub_sub_sub_cancel_right]

/-- Every homotopy class has a representative in the chosen simplex chart. -/
def hurewicz (T : Chart n) (a : π_ n X x) := image (represent T a).choose

lemma on_class (T : Chart n) (f : Disk x (n+1)) :
    hurewicz T (piClass T f) = image f := descends T _ _ (represent T _).choose_spec

end Image

/-! ## Addition by a horn filler -/

namespace Addition
open Prism Point Absolute Image Two

variable (T : Chart (n+1))

lemma three (τ : C(Δ (n+3),X)) (f : Fin (n+3) → Disk x (n+2))
    (faces : ∀ i, τ.comp (face i) = (f i).1)
    (w : ∀ i, i ≠ i₀ n → i ≠ i₁ n → i ≠ i₂ n → f i = emptyDisk x _) :
    image (f (i₀ n)) + image (f (i₂ n)) = image (f (i₁ n)) := by
  unfold Image.image
  rw [← map_add]
  refine (project_eq _ _).mpr ⟨normalized x τ,?_⟩
  rw [bd_normal,map_add,raw_z,raw_z,raw_z]
  simp only [faces]
  rw [← Finset.sum_subset (Finset.subset_univ ({i₀ n,i₁ n,i₂ n} : Finset _)) (by
    intro i _ z
    simp at z
    rw [w i z.1 z.2.1 z.2.2]
    simp [emptyDisk,norm_const])]
  have c : i₀ n ∉ ({i₁ n, i₂ n} : Finset _) :=
    fun m => (Finset.mem_insert.mp m).elim ne01 (fun v => ne02 (Finset.mem_singleton.mp v))
  have d : i₁ n ∉ ({i₂ n} : Finset _) := fun m => ne12 (Finset.mem_singleton.mp m)
  rw [Finset.sum_insert c,Finset.sum_insert d,Finset.sum_singleton,
    show (i₀ n).val = 0 from rfl,show (i₁ n).val = 1 from rfl,
    show (i₂ n).val = 2 from rfl,pow_zero,pow_one,neg_one_sq,one_smul,one_smul,neg_one_smul]
  abel

theorem addition (p q : π_ (n+1) X x) :
    hurewicz T (p*q) = hurewicz T p + hurewicz T q := by
  obtain ⟨rev,e⟩ := binary (x := x) T
  have go (a b : π_ (n+1) X x) : hurewicz T (ordered rev a b) = hurewicz T a + hurewicz T b := by
    obtain ⟨u,rfl⟩ := represent T a
    obtain ⟨v,rfl⟩ := represent T b
    obtain ⟨τ,f,d,ha,hb,w⟩ := Two.join u v
    rw [← ha,← hb,← e f τ d w,on_class,on_class,on_class]
    exact (three τ f d w).symm
  cases rev with
  | false => exact go p q
  | true => exact (go q p).trans (add_comm _ _)

def hMap (x : X) : (π_ (n+1) X x) →* Multiplicative (HAbs ℤ X (n+1)) where
  toFun p := Multiplicative.ofAdd (hurewicz T p)
  map_one' := by
    have e : (1 : π_ (n+1) X x) = piClass T (emptyDisk x _) := rfl
    change Multiplicative.ofAdd (hurewicz T _) = 1
    rw [e,on_class,image_null]; rfl
  map_mul' p q := congrArg Multiplicative.ofAdd (addition T p q)

end Addition

/-! ## Step 5. The inverse on homology -/

namespace ReadCycle
open Straighten Prism Deform Point Absolute Image AddPieces Signs

variable [PathConnectedSpace X] (h : ConnectedBelow x (n+1)) (T : Chart (n+1))

def basedEnd (h : ConnectedBelow x (n+1)) (φ : C(Δ (n+2),X)) : Disk x (n+2) :=
  ⟨rho h φ,(good_iff _).mp (rho_good h φ)⟩

lemma unchanged (h : ConnectedBelow x (n+1)) (f : Disk x (n+2)) :
    basedEnd h f.1 = f := Subtype.ext (rho_id h ((good_iff _).mpr f.2))

/-- The linear extension of the simplex class on the straightened chains. -/
def read (h : ConnectedBelow x (n+1)) (T : Chart (n+1)) :
    Chain X (n+2) →ₗ[ℤ] A n X x :=
  Finsupp.linearCombination ℤ fun φ => symb T (basedEnd h φ)

lemma read_unit (φ : C(Δ (n+2),X)) :
    read h T (unitC φ) = symb T (basedEnd h φ) := by simp [read,unitC]

lemma read_norm (f : Disk x (n+2)) :
    read h T (normalized x f.1) = symb T f := by
  change read h T (unitC f.1 - unitC (emptyDisk x (n+2)).1) = _
  rw [map_sub,read_unit,read_unit,unchanged,unchanged,symb_null,sub_zero]

lemma read_boundary (b : Chain X (n+3)) :
    read h T (bd ℤ X (n+2) b) = 0 := by
  refine hom_ext (f := read h T ∘ₗ bd ℤ X (n+2)) (g := 0) (fun τ => ?_) b
  simp only [LinearMap.comp_apply,LinearMap.zero_apply,bd_single,map_sum,map_smul,read_unit]
  exact alternating T (rho h τ) (fun i => basedEnd h (τ.comp (face i))) (rho_face h τ)

def q (h : ConnectedBelow x (n+1)) (T : Chart (n+1)) :
    HAbs ℤ X (n+1) →ₗ[ℤ] A n X x := by
  refine Submodule.liftQ _ (read h T ∘ₗ raw X (n+1)) ?_
  intro y m
  have e : project X _ y = project X _ 0 :=
    (Submodule.Quotient.mk_eq_zero _).mpr m |>.trans (map_zero _).symm
  obtain ⟨b,hb⟩ := (project_eq _ _).mp e
  rw [map_zero,sub_zero] at hb
  change read h T (raw X _ y) = 0
  rw [← hb,read_boundary]

lemma q_on (y : AZ X (n+1)) : q h T (project X _ y) = read h T (raw X _ y) := rfl

lemma q_image (f : Disk x (n+2)) : q h T (Image.image f) = symb T f := by
  rw [Image.image,q_on,raw_z,read_norm]

theorem left (a : π_ (n+1) X x) : q h T (hurewicz T a) = ab a := by
  obtain ⟨f,rfl⟩ := represent T a
  rw [on_class,q_image]
  rfl

end ReadCycle

/-! ## The two composites and the commutator kernel -/

namespace Recover
open Straighten Prism Deform Point Absolute Image AddPieces ReadCycle Addition

variable [PathConnectedSpace X] (h : ConnectedBelow x (n+1)) (T : Chart (n+1))

/-- The sum of the normalized, straightened simplices with the original
integer coefficients. -/
def normalizedSum (h : ConnectedBelow x (n+1)) : Chain X (n+2) →ₗ[ℤ] AZ X (n+1) :=
  Finsupp.linearCombination ℤ fun φ => Image.z (basedEnd h φ)

lemma sum_unit (φ : C(Δ (n+2),X)) :
    normalizedSum h (unitC φ) = Image.z (basedEnd h φ) := by simp [normalizedSum,unitC]

lemma residual (y : Chain X (n+2)) :
    ∃ a : ℤ, R h _ y - raw X _ (normalizedSum h y) = a • pt x (n+2) := by
  induction y using Finsupp.induction_linear with
  | zero => exact ⟨0,by simp⟩
  | add y z hy hz =>
    obtain ⟨a,p⟩ := hy
    obtain ⟨b,t⟩ := hz
    refine ⟨a+b,?_⟩
    rw [add_smul,← p,← t,map_add,map_add,map_add]
    abel
  | single φ a =>
    have e : (Finsupp.single φ a : Chain X (n+2)) = a • unitC φ := by simp [unitC]
    refine ⟨a,?_⟩
    rw [e,map_smul,map_smul,map_smul,R_unit,sum_unit,raw_z,normalized]
    change a • unitC (rho h φ) - a • (unitC (rho h φ) - _) = _
    rw [← smul_sub,sub_sub_cancel]

lemma same_class (y : AZ X (n+1)) :
    project X _ (normalizedSum h (raw X _ y)) = project X _ y := by
  let z := raw X _ y
  have e : bd ℤ X (n+1) z = 0 := abs_bd y
  obtain ⟨a,t⟩ := residual h z
  have l : bd ℤ X (n+1) (R h _ z - raw X _ (normalizedSum h z)) = 0 := by
    rw [map_sub,R_bd,e,map_zero,abs_bd,sub_zero]
  obtain ⟨b,w⟩ := constant_bounds a t l
  refine (project_eq _ _).mpr ⟨D h _ z - b,?_⟩
  rw [map_sub,w,difference h e]
  change _ = raw X _ (normalizedSum h z) - z
  abel

def descend (T : Chart (n+1)) (x : X) : A n X x →ₗ[ℤ] HAbs ℤ X (n+1) :=
  let L := Group.Abelianization.lift (hMap T x)
  AddMonoidHom.toIntLinearMap
    { toFun := fun a => Multiplicative.toAdd (L (Additive.toMul a))
      map_zero' := congrArg Multiplicative.toAdd (map_one L)
      map_add' := fun a b => congrArg Multiplicative.toAdd (map_mul L a.toMul b.toMul) }

omit [PathConnectedSpace X] in
lemma descend_class (a : π_ (n+1) X x) : descend T x (ab a) = hurewicz T a := rfl

lemma sum_eq (y : Chain X (n+2)) :
    descend T x (ReadCycle.read h T y) = project X _ (normalizedSum h y) := by
  refine hom_ext (f := descend T x ∘ₗ ReadCycle.read h T)
    (g := project X _ ∘ₗ normalizedSum h) (fun φ => ?_) y
  change descend T x (ReadCycle.read h T (unitC φ)) = project X _ (normalizedSum h (unitC φ))
  rw [read_unit,sum_unit,symb,descend_class,on_class]
  rfl

theorem right (y : HAbs ℤ X (n+1)) : descend T x (q h T y) = y := by
  obtain ⟨z,rfl⟩ := project_surj y
  rw [q_on,sum_eq,same_class]

include h in
theorem onto : Function.Surjective (hMap T x) := by
  intro y
  obtain ⟨a,e⟩ := Group.Abelianization.surjective_of _ (q h T y.toAdd).toMul
  have t : ab a = q h T y.toAdd := congrArg Additive.ofMul e
  have p := right h T y.toAdd
  rw [← t,descend_class] at p
  exact ⟨a,congrArg Multiplicative.ofAdd p⟩

include h in
theorem kernel : (hMap T x).ker = commutator (π_ (n+1) X x) := by
  refine le_antisymm ?_ (Group.Abelianization.commutator_le_ker _)
  rw [← Group.Abelianization.ker_of]
  intro a m
  have v := MonoidHom.mem_ker.mp m
  have w : hurewicz T a = 0 := congrArg Multiplicative.toAdd v
  apply MonoidHom.mem_ker.mpr
  have l := left h T a
  rw [w,map_zero] at l
  exact congrArg Additive.toMul l.symm

theorem higher (h : ConnectedBelow x (n+2)) (T : Chart (n+2)) :
    Function.Bijective (hMap T x) := by
  refine ⟨(MonoidHom.ker_eq_bot_iff _).mp ?_,onto h T⟩
  rw [kernel h T,commutator_eq_bot]

omit [PathConnectedSpace X] in
lemma absolute_vanishes (e : Subsingleton (HRed ℤ X (n+2))) :
    Subsingleton (HAbs ℤ X (n+1)) := by
  have t (a : HAbs ℤ X (n+1)) : a = 0 := by
    obtain ⟨y,rfl⟩ := project_surj a
    have m : raw X _ y ∈ Z (Pairs.all (Sing ℤ X)) (Pairs.none (Sing ℤ X)) (n+2) :=
      ⟨trivial,(Submodule.mem_bot ℤ).mpr (abs_bd y)⟩
    obtain ⟨b,_,u,hu,hb⟩ := mem_B.mp ((cls_zero _).mp (e.elim (cls m) 0))
    have l := (Submodule.mem_bot ℤ).mp hu
    subst u
    rw [← map_zero (project X (n+1))]
    refine (project_eq _ _).mpr ⟨b,?_⟩
    rw [map_zero,sub_zero]
    exact (add_zero (bd ℤ X (n+2) b)).symm.trans hb
  exact ⟨fun a b => (t a).trans (t b).symm⟩

end Recover

/-! ## Step 6. The acyclic CW complex -/

namespace Acyclic
open Straighten Prism Deform Point Absolute Image AddPieces ReadCycle Addition Recover
open Arche.Lessons.Cells Complex CubeSphere

variable [PathConnectedSpace X]

/-- If there were a first nonzero group above the fundamental group,
its Hurewicz map would be injective with zero codomain. -/
theorem vanish (h₁ : Subsingleton (π_ 1 X x)) (hH : ∀ k, Subsingleton (HRed ℤ X k))
    (k : ℕ) (hk : 1 ≤ k) : Subsingleton (π_ k X x) := by
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    match k with
    | 0 => omega
    | 1 => exact h₁
    | n+2 =>
      have e : ConnectedBelow x (n+2) := fun j u l => ih j l u
      obtain ⟨T⟩ := chart_exists (n+2)
      have a := absolute_vanishes (hH (n+3))
      have b := (higher e T).1
      exact ⟨fun p q => b (congrArg Multiplicative.ofAdd
        (a.elim (hurewicz T p) (hurewicz T q)))⟩

/-- Test the weak equivalence in the direction point → X. Only the
chosen point of X is then needed in the definition of WeakEquiv.
Apply Whitehead (b) to the identity of the given CW complex. -/
theorem point_equivalence (x : X) (C : CW.{u,v} X) (h₁ : Subsingleton (π_ 1 X x))
    (hH : ∀ k, Subsingleton (HRed ℤ X k)) :
    Nonempty (ContinuousMap.HomotopyEquiv X PUnit.{u+1}) := by
  let f : C(PUnit.{u+1},X) := ContinuousMap.const _ x
  have w : WeakEquiv f := by
    refine ⟨⟨fun _ _ _ => Subsingleton.elim _ _,fun y =>
      ⟨⟦PUnit.unit⟧,Subsingleton.elim _ _⟩⟩,fun k hk a => ?_⟩
    refine ⟨?_,fun y => ⟨⟦GenLoop.const⟧,(vanish h₁ hH k hk).elim _ _⟩⟩
    intro p q _
    induction p using Quotient.ind with | _ p => ?_
    induction q using Quotient.ind with | _ q => ?_
    exact congrArg (Quotient.mk _) (GenLoop.ext p q fun _ => Subsingleton.elim _ _)
  obtain ⟨g,b⟩ := Whitehead.classes_surj w C (ContinuousMap.id _)
  have e : g.comp f = ContinuousMap.id _ := ContinuousMap.ext fun _ => Subsingleton.elim _ _
  exact ⟨⟨g,f,b,by rw [e]⟩⟩

end Acyclic

/-! ## The theorem and its two lowest degrees -/

open Straighten Prism Point Absolute Image Addition Recover Acyclic
open Arche.Lessons.Cells.Complex

/-- The Hurewicz theorem. The positive degree is written n+1.
Singular.Chains counts vertices, so HRed k has degree k−1 (including
the augmentation). HAbs uses the unshifted degree. The target of hMap
is written multiplicatively only to package it as a group homomorphism
from Mathlib's cubical homotopy group. -/
theorem certificate (X : Type u) [TopologicalSpace X] [PathConnectedSpace X] (x : X) :
    (∀ n : ℕ, Nonempty (Chart (n+1)) ∧
      ((∀ k : ℕ, 1 ≤ k → k < n+1 → Subsingleton (π_ k X x)) →
        (∀ k : ℕ, k ≤ n+1 → Subsingleton (HRed ℤ X k)) ∧
        ∀ T : Chart (n+1),
          (∀ f : Disk x (n+2), raw X _ (Image.z f) = unitC f.1 - pt x (n+2) ∧
            (hMap T x (piClass T f)).toAdd = project X (n+1) (Image.z f)) ∧
          Function.Surjective (hMap T x) ∧
          (hMap T x).ker = commutator (π_ (n+1) X x) ∧
          (2 ≤ n+1 → Function.Bijective (hMap T x)))) ∧
    (CW.{u,v} X → Subsingleton (π_ 1 X x) → (∀ k, Subsingleton (HRed ℤ X k)) →
      Nonempty (ContinuousMap.HomotopyEquiv X PUnit.{u+1})) := by
  refine ⟨fun n => ⟨chart_exists _,fun h => ⟨?_,fun T => ⟨?_,onto h T,kernel h T,?_⟩⟩⟩,
    point_equivalence x⟩
  · intro k l
    cases k with
    | zero => exact reduced_bottom x
    | succ k => exact reduced_below h (Nat.lt_of_succ_le l)
  · intro f
    exact ⟨rfl,on_class T f⟩
  · intro l
    cases n with
    | zero => omega
    | succ n => exact higher h T

/-- At the first two degrees the vanishing assumption is, respectively,
empty or just simple connectivity for this path connected space. -/
theorem first_homology (X : Type u) [TopologicalSpace X] [PathConnectedSpace X] (x : X)
    (T : Chart 1) :
    Function.Surjective (hMap T x) ∧ (hMap T x).ker = commutator (π_ 1 X x) := by
  have h : ConnectedBelow x 1 := fun k a b => by omega
  exact ⟨onto h T,kernel h T⟩

theorem second_homology (X : Type u) [TopologicalSpace X] [PathConnectedSpace X] (x : X)
    (T : Chart 2) (e : Subsingleton (π_ 1 X x)) : Function.Bijective (hMap T x) := by
  apply higher
  intro k a b
  obtain rfl : k = 1 := by omega
  exact e

end Arche.Lessons.Astra.TopCellsLTopologyCategories1.Hurewicz
