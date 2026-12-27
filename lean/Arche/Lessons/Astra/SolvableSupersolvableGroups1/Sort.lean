import Arche.Lessons.Astra.SolvableSupersolvableGroups1.Shared
import Arche.Lessons.Astra.SolvableSupersolvableGroups1.Swap

namespace Arche.Lessons.Astra.SolvableSupersolvableGroups1.Sort

open Shared

variable {G : Type*} [Group G] {A B : Subgroup G} {l : List ℕ}

private def invs : List ℕ → ℕ
  | [] => 0
  | x :: xs => (xs.filter (· < x)).length + invs xs

private theorem firstNormal (h : Chain A B l) : A.Normal := by
  cases h with
  | nil ha | cons ha => exact ha

/-- A reversed adjacent pair can be exchanged while keeping the two endpoints.
The permutation witness preserves all comparisons against the preceding terms. -/
private theorem improve (h : Chain A B l) :
    l.Pairwise (· ≤ ·) ∨ ∃ m, Chain A B m ∧ l.Perm m ∧ invs m < invs l := by
  induction h with
  | nil => exact Or.inl (by simp)
  | @cons A B C q xs ha ba idx hq tail ih =>
    rcases ih with good | ⟨ys, chain, perm, less⟩
    · cases tail with
      | nil => exact Or.inl (by simp)
      | @cons _ D _ p zs hb db idx' hp suffix =>
        rcases le_or_gt q p with le | lt
        · left
          refine List.pairwise_cons.mpr ⟨?_,good⟩
          intro x hx
          rcases List.mem_cons.mp hx with rfl | hx
          · exact le
          · exact le.trans ((List.pairwise_cons.mp good).1 x hx)
        · right
          have hd := firstNormal suffix
          obtain ⟨Y,hy,dy,ya,py,qy⟩ := Swap.swap A B D db ba idx idx' hp hq lt
          refine ⟨p :: q :: zs, .cons ha ya py hp (.cons hy dy qy hq suffix),
            List.Perm.swap _ _ _, ?_⟩
          simp only [invs, List.filter_cons, decide_eq_true_eq, lt, not_lt_of_ge lt.le,
            ite_true, ite_false, List.length_cons]
          omega
    · right
      refine ⟨q :: ys, .cons ha ba idx hq chain, perm.cons q, ?_⟩
      rw [invs, invs, (perm.filter (· < q)).length_eq]
      exact Nat.add_lt_add_left less _

theorem sorted (h : Chain A B l) : ∃ m, Chain A B m ∧ m.Pairwise (· ≤ ·) := by
  classical
  have ex : ∃ n, ∃ m, Chain A B m ∧ invs m = n := ⟨_, l, h, rfl⟩
  obtain ⟨m,hm,minimal⟩ := Nat.find_spec ex
  refine ⟨m,hm,?_⟩
  rcases improve hm with good | ⟨k,hk,_,lt⟩
  · exact good
  · exact (lt.not_ge (minimal.le.trans (Nat.find_min' ex ⟨k,hk,rfl⟩))).elim

end Arche.Lessons.Astra.SolvableSupersolvableGroups1.Sort
