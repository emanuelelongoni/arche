import Arche.Lessons.Astra.TopCellsLTopologyCategories1.Schedule

noncomputable section
namespace Arche.Lessons.Astra.TopCellsLTopologyCategories1.Straighten

open Set Topology
open Arche.Lessons.Singular Pairs Chains
open scoped unitInterval Topology.Homotopy
open Shared Faces Schedule

universe u v
variable {X : Type u} [TopologicalSpace X] {x : X} {d n k : ℕ}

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
