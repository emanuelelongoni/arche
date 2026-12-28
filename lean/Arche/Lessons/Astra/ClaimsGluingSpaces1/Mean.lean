import Mathlib

namespace Arche.Lessons.Astra.ClaimsGluingSpaces1.Mean

open Real

theorem certificate : ¬ ∃ M : Circle × Circle → Circle, Continuous M ∧
    (∀ x y, M (x,y) = M (y,x)) ∧ ∀ x, M (x,x) = x := by
  rintro ⟨M, hc, hs, hd⟩
  let f : C(ℝ × ℝ, Circle) := ⟨fun p => M (Circle.exp p.1, Circle.exp p.2),
    hc.comp (by fun_prop : Continuous (fun p : ℝ × ℝ => (Circle.exp p.1, Circle.exp p.2)))⟩
  have h0 : Circle.exp 0 = f (0,0) := (hd _).symm
  obtain ⟨g, ⟨g0, hg⟩, _⟩ :=
    Circle.isCoveringMap_exp.existsUnique_continuousMap_lifts f (0,0) 0 h0
  have e (x y : ℝ) : Circle.exp (g (x,y)) = M (Circle.exp x, Circle.exp y) :=
    congrFun hg (x,y)
  have diag : (fun x : ℝ => g (x,x)) = id := by
    apply Circle.isCoveringMap_exp.eq_of_comp_eq (by fun_prop) continuous_id _ 0 g0
    funext x
    exact (e x x).trans (hd _)
  let T := 2 * π
  have ht : Circle.exp T = Circle.exp 0 := Circle.exp_eq_exp.mpr ⟨1, by simp [T]⟩
  obtain ⟨m, hm⟩ := Circle.exp_eq_exp.mp (show Circle.exp (g (T,0)) = Circle.exp (g (0,0))
    by rw [e, e, ht])
  have shift : (fun x : ℝ => g (T,x)) = (fun x : ℝ => g (x,0) + m * T) := by
    apply Circle.isCoveringMap_exp.eq_of_comp_eq (by fun_prop) (by fun_prop) _ 0 hm
    funext x
    apply Eq.trans _ (Circle.exp_eq_exp.mpr ⟨m,rfl⟩).symm
    exact (e T x).trans (by rw [ht, hs]; exact (e x 0).symm)
  have ds : g (T,T) = T := congrFun diag T
  have st : g (T,T) = g (T,0) + m * T := congrFun shift T
  change g (T,0) = g (0,0) + m * T at hm
  have mt : 2 * (m : ℝ) = 1 := by
    apply mul_right_cancel₀ (show T ≠ 0 by unfold T; positivity)
    linarith
  have : 2 * m = 1 := by exact_mod_cast mt
  omega

end Arche.Lessons.Astra.ClaimsGluingSpaces1.Mean
