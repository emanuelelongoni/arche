import Mathlib

namespace Arche.Lessons.Geometric.Generators

variable {G I J : Type} [Group G]

lemma compareWords (S : Group.Generators G I) (T : Group.Generators G J)
    [Finite J] : ∃ C : ℕ, ∀ g, S.wordLength g ≤ C * T.wordLength g := by
  obtain ⟨C,hC⟩ := (Set.finite_range fun j => S.wordLength (T.val j)).bddAbove
  refine ⟨C, fun g => ?_⟩
  obtain ⟨w, hw, rfl⟩ := T.exists_isGeodesic g
  rw [hw.eq]
  clear hw
  induction w with
  | nil => simp
  | cons a w ih =>
    obtain ⟨j,b⟩ := a
    have hj : S.wordLength (T.val j) ≤ C := hC ⟨j,rfl⟩
    rw [T.wordProd_cons, List.length_cons, Nat.mul_succ, Nat.add_comm]
    apply (S.wordLength_mul_le _ _).trans
    exact Nat.add_le_add (by cases b <;> simpa using hj) ih

lemma both (S : Group.Generators G I) (T : Group.Generators G J)
    [Finite I] [Finite J] : ∃ C : ℕ, 1 ≤ C ∧ ∀ g,
    S.wordLength g ≤ C * T.wordLength g ∧ T.wordLength g ≤ C * S.wordLength g := by
  obtain ⟨a,ha⟩ := compareWords S T
  obtain ⟨b,hb⟩ := compareWords T S
  exact ⟨a+b+1, by omega, fun g =>
    ⟨(ha g).trans (Nat.mul_le_mul_right _ (by omega)),
     (hb g).trans (Nat.mul_le_mul_right _ (by omega))⟩⟩
def ball (S : Group.Generators G I) (n : ℕ) := {g | S.wordLength g ≤ n}

lemma finiteBall (S : Group.Generators G I) [Finite I] (n : ℕ) : (ball S n).Finite := by
  apply ((List.finite_length_le (I × Bool) n).image S.wordProd).subset
  intro g hg
  exact (S.wordLength_le_iff g).mp hg

/-- grp.geometric.generators.proof -/
theorem comparison (S : Group.Generators G I) (T : Group.Generators G J)
    [Finite I] [Finite J] : ∃ C : ℕ, 1 ≤ C ∧
    (∀ g h : G, S.wordLength (g⁻¹*h) ≤ C * T.wordLength (g⁻¹*h) ∧
      T.wordLength (g⁻¹*h) ≤ C * S.wordLength (g⁻¹*h)) ∧
    ∀ n, (ball S n).ncard ≤ (ball T (C*n)).ncard ∧
      (ball T n).ncard ≤ (ball S (C*n)).ncard := by
  obtain ⟨C,hC,h⟩ := both S T
  exact ⟨C,hC,fun g k => h (g⁻¹*k),fun n =>
    ⟨Set.ncard_le_ncard (fun g hg => (h g).2.trans (Nat.mul_le_mul_left C hg))
      (finiteBall T _),
     Set.ncard_le_ncard (fun g hg => (h g).1.trans (Nat.mul_le_mul_left C hg))
      (finiteBall S _)⟩⟩

end Arche.Lessons.Geometric.Generators
