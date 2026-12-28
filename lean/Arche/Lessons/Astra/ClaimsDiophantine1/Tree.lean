import Arche.Lessons.Diophantine.Markov
namespace Arche.Lessons.Astra.ClaimsDiophantine1.Tree
open Set
noncomputable section
open Arche.Lessons.Diophantine.Markov

theorem certificate (x y z : ℤ) (hx : 0 < x) (hy : 0 < y) (hz : 0 < z)
    (h : x^2 + y^2 + z^2 = 3*x*y*z) :
    Relation.ReflTransGen (fun a b : T => IsSol a ∧ ∃ i, b = nb i a)
      (1,1,1) (x,y,z) := by
  have rev (a b : T) (ha : IsSol a) (p : Relation.ReflTransGen Down a b) :
      Relation.ReflTransGen (fun c d : T => IsSol c ∧ ∃ i, d = nb i c) b a := by
    induction p with
    | refl => exact .refl
    | @tail b c path step ih =>
      have hb : IsSol b := by
        clear step ih
        induction path with
        | refl => exact ha
        | tail _ s prev =>
          obtain ⟨⟨i,rfl⟩,_⟩ := s
          exact nb_sol prev i
      obtain ⟨⟨i,rfl⟩,_⟩ := step
      refine .head ⟨nb_sol hb i,i,?_⟩ ih
      fin_cases i <;> simp [nb]
  have sol : IsSol (x,y,z) := ⟨hx,hy,hz,h⟩
  exact rev _ _ sol (descent _ sol)
end
end Arche.Lessons.Astra.ClaimsDiophantine1.Tree
