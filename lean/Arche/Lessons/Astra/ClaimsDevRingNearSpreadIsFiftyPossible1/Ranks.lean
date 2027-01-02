import Arche.Lessons.Next.N1Near.Rank

set_option autoImplicit false

namespace Arche.Lessons.Astra.ClaimsDevRingNearSpreadIsFiftyPossible1.Ranks

open Arche.Lessons.Next.N1Near.Rank

variable {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ)

/-- The first pause. A minor surviving reduction was nonzero over the integers,
and the same integer minors survive in both characteristic-zero fields. -/
theorem comparison (p : ℕ) [Fact p.Prime] :
    (A.map (Int.castRingHom (ZMod p))).rank ≤ (A.map (Int.castRingHom ℚ)).rank ∧
    (A.map (Int.castRingHom ℚ)).rank = (A.map (Int.castRingHom ℝ)).rank := by
  constructor
  · obtain ⟨d, hd, hn⟩ := (image_rank (Int.castRingHom (ZMod p)) A _).mp le_rfl
    have ne : d ≠ 0 := fun h => hn (by rw [h, map_zero])
    exact (image_rank _ A _).mpr ⟨d, hd, by simpa using ne⟩
  · exact eq_of_forall_le_iff fun r => by rw [image_rank, image_rank]; simp

/-- At the end of “Two vectors”. The exceptional primes divide a nonzero minor
of maximal size, and some prime attains the real rank. -/
theorem almostAll :
    {p : ℕ | ∃ _ : Fact p.Prime, (A.map (Int.castRingHom (ZMod p))).rank ≠
      (A.map (Int.castRingHom ℚ)).rank}.Finite ∧
    IsGreatest {r : ℕ | ∃ (p : ℕ) (_ : Fact p.Prime),
      (A.map (Int.castRingHom (ZMod p))).rank = r} (A.map (Int.castRingHom ℝ)).rank := by
  have fin := (integers A).2
  refine ⟨fin, ?_, ?_⟩
  · obtain ⟨N, hN⟩ := fin.bddAbove
    obtain ⟨p, hp, prime⟩ := Nat.exists_infinite_primes (N + 1)
    have : Fact p.Prime := ⟨prime⟩
    refine ⟨p, inferInstance, Eq.trans ?_ (comparison A p).2⟩
    exact by_contra fun h => (Nat.not_le_of_lt hp) (hN ⟨inferInstance, h⟩)
  · rintro _ ⟨p, hp, rfl⟩
    exact (comparison A p).1.trans_eq (comparison A p).2

end Arche.Lessons.Astra.ClaimsDevRingNearSpreadIsFiftyPossible1.Ranks
