import Arche.Lessons.Astra.ClassificationOrder1.Models
import Arche.Lessons.Astra.ClassificationOrder1.Central
import Arche.Lessons.Astra.ClassificationOrder1.Structure


namespace Arche.Lessons.Astra.ClassificationOrder1.Partitions

open Arche.Drills.Items TwentyAndTwentyEight TwentyEightGroups TwoRunsPSquaredQ Subgroup
variable {G : Type*} [Group G]
open Models

-- On the three abelian partitions, recover the number of cyclic factors
-- from the size of the subgroup killed by two.
def rankOrFour : Fin 5 → ℕ := ![1,2,3,2,6]

lemma invariant (i : Fin 5) (m : matchesGroup G i) :
    (Comm G ↔ i.val < 3) ∧
    (if i.val < 3 then Nat.log 2 (count G 2 + 1) else count G 4) = rankOrFour i := by
  constructor
  · fin_cases i
    · obtain ⟨e⟩ : Nonempty (G ≃* C 8) := m
      exact iff_of_true ((comm_congr e).mpr fun x y => mul_comm x y) (by decide)
    · obtain ⟨e⟩ : Nonempty (G ≃* C 4 × C 2) := m
      exact iff_of_true ((comm_congr e).mpr fun x y => mul_comm x y) (by decide)
    · obtain ⟨e⟩ : Nonempty (G ≃* E) := m
      exact iff_of_true ((comm_congr e).mpr fun x y => mul_comm x y) (by decide)
    · obtain ⟨e⟩ : Nonempty (G ≃* D) := m
      exact iff_of_false (mt (comm_congr e).mp (dihedral_not_comm (by decide))) (by decide)
    · obtain ⟨e⟩ : Nonempty (G ≃* Q) := m
      exact iff_of_false (mt (comm_congr e).mp (dicyclic_not_comm (by decide))) (by decide)
  have a : count G 2 = (row i).1 := congrArg Prod.fst (rows i m)
  have b : count G 4 = (row i).2 := congrArg Prod.snd (rows i m)
  rw [a,b]
  fin_cases i <;> decide

theorem certificate (n : Nat.card G = 8) : Classification G := by
  have ex : ∃ i, matchesGroup G i := by
    by_cases h : Comm G
    · have com : ∀ x y : G, x*y = y*x := h
      let inst : CommGroup G := { ‹Group G› with mul_comm := com }
      rcases Structure.abelian n with e|e|e
      · exact ⟨0,e⟩
      · exact ⟨1,e⟩
      · exact ⟨2,e⟩
    exact Models.last (Central.certificate n h)
  obtain ⟨a,b,c,d,e,f,g,h,k,l,_⟩ := complete ex
  obtain ⟨i,hi⟩ := ex
  refine ⟨a,b,c,d,e,f,g,h,k,l,i,hi,?_⟩
  intro j hj
  obtain ⟨u,v⟩ := invariant i hi
  obtain ⟨w,z⟩ := invariant j hj
  have key : ∀ i j : Fin 5, (i.val < 3 ↔ j.val < 3) → rankOrFour i = rankOrFour j → i = j := by decide
  apply key j i (w.symm.trans u)
  rw [← z,← v]
  simp only [w.symm.trans u]

end Arche.Lessons.Astra.ClassificationOrder1.Partitions
