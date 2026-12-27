import Arche.Lessons.Astra.CatModelLTopologyCategories1.Normal
import Arche.Lessons.Astra.CatModelLTopologyCategories1.Ball
import Arche.Lessons.Astra.CatModelLTopologyCategories1.Closed

/-! The cells of the realisation are the nondegenerate simplices. -/
namespace Arche.Lessons.Astra.CatModelLTopologyCategories1.Cells
open CategoryTheory Arche.Lessons.SimplicialSets.Simplices
open Arche.Lessons.SimplicialSets.Realisation Arche.Lessons.Cells.Complex
open scoped Simplicial
universe u

noncomputable def cw (X : SSet.{u}) : CW.{u,u} (Space X) := by
  choose θ pos using Ball.ball
  have uniq {m n : ℕ} (x : X.nonDegenerate m) (y : X.nonDegenerate n)
      (s : Simplex m) (t : Simplex n) (hs : Normal.Pos s) (ht : Normal.Pos t)
      (e : pt x.1 s = pt y.1 t) :
      (⟨⟨m,x⟩,s⟩ : Normal.Rep X) = ⟨⟨n,y⟩,t⟩ := by
    rw [← Normal.normal_pt x s hs, ← Normal.normal_pt y t ht, e]
  refine {
    Cell := fun n => ↥(X.nonDegenerate n)
    Φ := fun {n} x => ⟨fun z => pt x.1 (θ n z), (continuous_pt _).comp (θ n).continuous⟩
    cover := ?_
    inj := ?_
    border := ?_
    closed_attach := Closed.closed_attach θ pos ?_
    closed_union := Closed.closed_union θ pos }
  · rintro p
    obtain ⟨⟨⟨m,x⟩,s⟩,rfl⟩ := Quot.exists_rep p
    obtain ⟨c,_,w,hw⟩ := Closed.mem_sk θ pos m x s
    exact ⟨c,w,hw⟩
  · rintro ⟨m,x⟩ ⟨n,y⟩ z w hz hw h
    have e := uniq x y _ _ ((pos m z).mp hz) ((pos n w).mp hw) h
    let back : Normal.Rep X → Σ c : (Σ n, X.nonDegenerate n), D c.1 :=
      fun r => ⟨r.1,(θ r.1.1).symm r.2⟩
    simpa [back] using congrArg back e
  · intro n x z hz
    have h : ¬ ∀ i, 0 < (θ n z).1 i := fun hp => (lt_irrefl (1 : ℝ)) (hz ▸ (pos n z).mpr hp)
    obtain ⟨i,hi⟩ := not_forall.mp h
    have e := le_antisymm (not_lt.mp hi) ((θ n z).2.1 i)
    cases n with
    | zero =>
      have he : (θ 0 z).1 0 = 1 := by simpa using (θ 0 z).2.2
      rw [show i = 0 by omega, he] at e
      exact False.elim (one_ne_zero e)
    | succ n =>
      have hm := Closed.mem_sk θ pos n (pull (SimplexCategory.δ i) x.1) (drop i (θ _ z) e)
      rw [pt_pull, push_drop] at hm
      exact hm
  · intro m n x y s t hs ht e
    exact congrArg (fun r : Normal.Rep X => r.1.1) (uniq x y s t hs ht e)

end Arche.Lessons.Astra.CatModelLTopologyCategories1.Cells
