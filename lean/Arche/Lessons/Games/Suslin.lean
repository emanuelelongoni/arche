import Mathlib
import Arche.Lessons.Games.Analytic

namespace Arche.Lessons.Games.Suslin
open Set MeasureTheory Hierarchy Function PiNat
variable {X : Type*} [TopologicalSpace X]

def Sep (P Q : Set X) := ∃ C, MeasurableSet[borel X] C ∧ P ⊆ C ∧ Disjoint Q C

lemma assemble (P Q : ℕ → Set X) (h : ∀ i j, Sep (P i) (Q j)) :
    Sep (⋃ i, P i) (⋃ j, Q j) := by
  let := borel X
  unfold Sep at h
  choose C m l r using h
  refine ⟨⋃ i, ⋂ j, C i j,MeasurableSet.iUnion (fun i => MeasurableSet.iInter (m i)),
    iUnion_mono (fun i => subset_iInter (l i)),disjoint_left.mpr ?_⟩
  intro x hx hy
  obtain ⟨j,hj⟩ := mem_iUnion.mp hx
  obtain ⟨i,hi⟩ := mem_iUnion.mp hy
  exact disjoint_left.mp (r i j) hj (mem_iInter.mp hi j)

lemma branch (p : ℕ → N) (h : ∀ n, p (n+1) ∈ cylinder (p n) n) :
    ∃ x : N, ∀ n, cylinder x n = cylinder (p n) n := by
  let x := fun i => p (i+1) i
  refine ⟨x,fun n => mem_cylinder_iff_eq.mp (mem_cylinder_iff.mpr ?_)⟩
  intro i hi
  induction n, hi using Nat.le_induction with
  | base => rfl
  | succ n hn ih => exact ih.trans (mem_cylinder_iff.mp (h n) i hn).symm

lemma branches (f g : N → X) (bad : ¬Sep (range f) (range g)) :
    ∃ x y : N, ∀ n, ¬Sep (f '' cylinder x n) (g '' cylinder y n) := by
  let B := fun n => {p : N × N // ¬Sep (f '' cylinder p.1 n) (g '' cylinder p.2 n)}
  have step (n) (p : B n) : ∃ q : B (n+1),
      q.val.1 ∈ cylinder p.val.1 n ∧ q.val.2 ∈ cylinder p.val.2 n := by
    have e : ∃ i j : ℕ, ¬Sep (f '' cylinder (update p.val.1 n i) (n+1))
        (g '' cylinder (update p.val.2 n j) (n+1)) := by
      by_contra! h
      apply p.property
      rw [← iUnion_cylinder_update p.val.1 n,← iUnion_cylinder_update p.val.2 n,
        image_iUnion,image_iUnion]
      exact assemble _ _ h
    obtain ⟨i,j,h⟩ := e
    exact ⟨⟨(update p.val.1 n i,update p.val.2 n j),h⟩,
      update_mem_cylinder _ _ _,update_mem_cylinder _ _ _⟩
  choose nextPair hx hy using step
  let p : ∀ n, B n := Nat.rec (motive := B) ⟨(0,0),by simpa using bad⟩ nextPair
  obtain ⟨x,ex⟩ := branch (fun n => (p n).val.1) (fun n => hx n (p n))
  obtain ⟨y,ey⟩ := branch (fun n => (p n).val.2) (fun n => hy n (p n))
  refine ⟨x,y,fun n => ?_⟩
  rw [ex,ey]
  exact (p n).property

lemma near {f : N → X} (hf : Continuous f) {U : Set X} (op : IsOpen U)
    {x : N} (h : f x ∈ U) : ∃ n, ∀ m ≥ n, f '' cylinder x m ⊆ U := by
  obtain ⟨_,⟨y,n,rfl⟩,hx,sub⟩ := (isTopologicalBasis_cylinders (fun _ => ℕ)).isOpen_iff.mp
    (op.preimage hf) x h
  rw [← mem_cylinder_iff_eq.mp hx] at sub
  exact ⟨n,fun m hm => image_subset_iff.mpr ((cylinder_anti x hm).trans sub)⟩

variable [PolishSpace X]

lemma separate {A B : Set X} (ha : AnalyticSet A) (hb : AnalyticSet B)
    (dis : Disjoint A B) : Sep A B := by
  let := borel X
  have : BorelSpace X := ⟨rfl⟩
  rw [AnalyticSet] at ha hb
  rcases ha with rfl|⟨f,hf,rfl⟩
  · exact ⟨∅,MeasurableSet.empty,Subset.rfl,by simp⟩
  rcases hb with rfl|⟨g,hg,rfl⟩
  · exact ⟨univ,MeasurableSet.univ,subset_univ _,by simp⟩
  by_contra bad
  obtain ⟨x,y,fail⟩ := branches f g bad
  have ne := disjoint_iff_forall_ne.mp dis (mem_range_self x) (mem_range_self y)
  obtain ⟨U,V,u,v,xu,yv,d⟩ := t2_separation ne
  obtain ⟨m,l⟩ := near hf u xu
  obtain ⟨n,r⟩ := near hg v yv
  exact fail (max m n) ⟨U,u.measurableSet,l _ (le_max_left _ _),
    d.symm.mono_left (r _ (le_max_right _ _))⟩

lemma criterion (A : Set X) :
    MeasurableSet[borel X] A ↔ AnalyticSet A ∧ AnalyticSet Aᶜ := by
  refine ⟨Analytic.borelPair,?_⟩
  rintro ⟨ha,hb⟩
  obtain ⟨C,m,l,r⟩ := separate ha hb disjoint_compl_right
  have e : A = C := Subset.antisymm l fun x hx => by
    by_contra h
    exact disjoint_left.mp r h hx
  rwa [e]

/-- logic.games.suslin.proof -/
theorem cert (Z : Type*) [TopologicalSpace Z] [PolishSpace Z] :
    (∀ A B : Set Z, AnalyticSet A → AnalyticSet B → Disjoint A B →
      ∃ C, MeasurableSet[borel Z] C ∧ A ⊆ C ∧ B ∩ C = ∅) ∧
    (∀ A : Set Z, MeasurableSet[borel Z] A ↔ AnalyticSet A ∧ AnalyticSet Aᶜ) := by
  refine ⟨?_,criterion⟩
  intro A B ha hb d
  obtain ⟨C,m,l,r⟩ := separate ha hb d
  exact ⟨C,m,l,disjoint_iff_inter_eq_empty.mp r⟩

end Arche.Lessons.Games.Suslin
