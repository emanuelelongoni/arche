import Arche.Lessons.Next.N1Near.Rank
import Mathlib

namespace Arche.Lessons.Astra.ClaimsDevRingNearSpreadIsFiftyPossible2.Seven

open Matrix Arche.Lessons.Next.N1Near.Rank

local instance : Fact (Nat.Prime 7) := ⟨by decide⟩

private theorem count {n : ℕ} (K : Type) [Field K] (d : Fin n → ℤ)
    (s : Finset (Fin n)) (h : ∀ i, (d i : K) ≠ 0 ↔ i ∈ s) :
    ((diagonal d).map (Int.castRingHom K)).rank = s.card := by
  classical
  have eq : (diagonal d).map (Int.castRingHom K) = diagonal (fun i => (d i : K)) := by
    ext i j
    by_cases he : i = j <;> simp [he]
  rw [eq, rank_diagonal, Fintype.card_subtype]
  congr 1
  ext i
  simp [h]

def first : Fin 5 → ℤ := fun i => if i = 4 then 7 else 1
def second : Fin 4 → ℤ := fun _ => 2

/-- Options 0, 3 and 4 are necessary. The two displayed diagonals
disprove options 1 and 2, respectively. -/
theorem certificate :
    (∀ {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ),
      (A.map (Int.castRingHom (ZMod 7))).rank = 4 →
      4 ≤ (A.map (Int.castRingHom ℝ)).rank ∧
      {p : ℕ | ∃ _ : Fact p.Prime, (A.map (Int.castRingHom (ZMod p))).rank < 4}.Finite ∧
      ∀ d : ℤ, IsMinor A 5 d → 7 ∣ d) ∧
    (((diagonal first).map (Int.castRingHom (ZMod 7))).rank = 4 ∧
      ((diagonal first).map (Int.castRingHom ℝ)).rank = 5) ∧
    (((diagonal second).map (Int.castRingHom (ZMod 7))).rank = 4 ∧
      ((diagonal second).map (Int.castRingHom (ZMod 2))).rank = 0) := by
  refine ⟨?_, ⟨?_, ?_⟩, ?_, ?_⟩
  · intro m n A h
    have q := (integers A).1 7
    rw [h] at q
    refine ⟨?_, (integers A).2.subset ?_, ?_⟩
    · obtain ⟨d, hd, hn⟩ := (image_rank _ _ _).mp q
      exact (image_rank _ _ _).mpr ⟨d, hd, by simpa using hn⟩
    · rintro p ⟨hp, ht⟩
      exact ⟨hp, ne_of_lt (ht.trans_le q)⟩
    · intro d hd
      suffices hz : (d : ZMod 7) = 0 by
        simpa using (ZMod.intCast_zmod_eq_zero_iff_dvd d 7).mp hz
      by_contra hn
      have := (image_rank (Int.castRingHom (ZMod 7)) A 5).mpr ⟨d, hd, hn⟩
      omega
  · refine (count (ZMod 7) first (Finset.univ.erase 4) ?_).trans (by decide)
    intro i
    by_cases hi : i = 4 <;> simp [first, hi]
    decide
  · refine (count ℝ first Finset.univ ?_).trans (by simp)
    intro i
    by_cases hi : i = 4 <;> norm_num [first, hi]
  · refine (count (ZMod 7) second Finset.univ ?_).trans (by simp)
    intro i
    simp only [second, Finset.mem_univ, iff_true]
    decide
  · refine (count (ZMod 2) second ∅ ?_).trans rfl
    intro i
    simp only [second, Finset.notMem_empty, iff_false, not_not]
    decide

end Arche.Lessons.Astra.ClaimsDevRingNearSpreadIsFiftyPossible2.Seven
