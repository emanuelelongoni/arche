import Mathlib

namespace Arche.Lessons.Astra.ClaimsDevRingNearSpreadIsFiftyPossible1.Diagonal

open Matrix

def entries (i : Fin 100) : ℤ :=
  if i.val < 39 then 1 else if i.val < 40 then 5 else if i.val < 42 then 10
  else if i.val < 50 then 30 else 0

def A : Matrix (Fin 100) (Fin 100) ℤ := diagonal entries

noncomputable def rankOver (K : Type) [Field K] := (A.map (Int.castRingHom K)).rank

private theorem count (K : Type) [Field K] (k : ℕ) (hk : k < 100)
    (h : ∀ i, (entries i : K) ≠ 0 ↔ i.val < k) :
    rankOver K = k := by
  classical
  unfold rankOver
  have eq : A.map (Int.castRingHom K) = diagonal (fun i => (entries i : K)) := by
    ext i j
    by_cases he : i = j <;> simp [A, he]
  rw [eq, rank_diagonal, Fintype.card_subtype]
  have hs : Finset.univ.filter (fun i => (entries i : K) ≠ 0) = Finset.Iio (⟨k, hk⟩ : Fin 100) := by
    ext i
    simp [h, Fin.lt_def]
  rw [hs, Fin.card_Iio]

local instance : Fact (Nat.Prime 5) := ⟨by decide⟩

set_option maxHeartbeats 350000 in
theorem certificate :
    rankOver (ZMod 2) = 40 ∧
    rankOver (ZMod 3) = 42 ∧
    rankOver (ZMod 5) = 39 ∧
    rankOver ℝ = 50 := by
  refine ⟨count (ZMod 2) 40 (by decide) ?_, count (ZMod 3) 42 (by decide) ?_,
    count (ZMod 5) 39 (by decide) ?_, count ℝ 50 (by decide) ?_⟩
  all_goals
    intro i
    unfold entries
    split_ifs <;> norm_num <;> first | omega | (apply iff_of_true <;> first | decide | omega) | (apply iff_of_false <;> first | decide | omega)

end Arche.Lessons.Astra.ClaimsDevRingNearSpreadIsFiftyPossible1.Diagonal
