import Mathlib

namespace Arche.Lessons.Astra.ClaimsDevRingNearSpreadIsFiftyPossible1.Diagonal

open Matrix

def entries (i : Fin 100) : ℤ :=
  if i.val < 39 then 1 else if i.val < 40 then 5 else if i.val < 42 then 10
  else if i.val < 50 then 30 else 0

def A : Matrix (Fin 100) (Fin 100) ℤ := diagonal entries

private theorem count (K : Type) [Field K] (k : Fin 100)
    (h : ∀ i, (entries i : K) ≠ 0 ↔ i < k) :
    (A.map (Int.castRingHom K)).rank = k.val := by
  classical
  have eq : A.map (Int.castRingHom K) = diagonal (fun i => (entries i : K)) := by
    ext i j
    by_cases he : i = j <;> simp [A, he]
  rw [eq, rank_diagonal, Fintype.card_subtype]
  have hs : Finset.univ.filter (fun i => (entries i : K) ≠ 0) = Finset.Iio k := by
    ext i
    simp [h]
  rw [hs, Fin.card_Iio]

set_option maxHeartbeats 800000 in
theorem certificate :
    (A.map (Int.castRingHom (ZMod 2))).rank = 40 ∧
    (A.map (Int.castRingHom (ZMod 3))).rank = 42 ∧
    (A.map (Int.castRingHom (ZMod 5))).rank = 39 ∧
    (A.map (Int.castRingHom ℝ)).rank = 50 := by
  refine ⟨count (ZMod 2) 40 ?_, count (ZMod 3) 42 ?_, count (ZMod 5) 39 ?_, count ℝ 50 ?_⟩
  all_goals
    intro i
    unfold entries
    split_ifs <;> norm_num [Fin.lt_def] <;> try omega

end Arche.Lessons.Astra.ClaimsDevRingNearSpreadIsFiftyPossible1.Diagonal
