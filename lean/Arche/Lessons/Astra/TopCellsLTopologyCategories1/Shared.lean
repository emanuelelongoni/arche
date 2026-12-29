import Arche.Lessons.Singular.Homotopy
import Arche.Lessons.Astra.CatModelLTopologyCategories1.Ball

/-! The singular subcomplex and simplex representatives of the homotopy groups. -/

noncomputable section
namespace Arche.Lessons.Astra.TopCellsLTopologyCategories1.Shared

open Set Topology
open Arche.Lessons.Singular Pairs Chains
open scoped unitInterval Topology.Homotopy
open Arche.Lessons.Cells.Complex Arche.Lessons.Cells.CubeSphere

universe u v
variable {X : Type u} [TopologicalSpace X] {x : X} {d n k : ℕ}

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
