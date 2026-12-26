import Arche.Lessons.Next.N1Near.Rank

set_option autoImplicit false

namespace Arche.Lessons.Astra.ClaimsDevRingNearSpreadIsFiftyPossible2.Drops

open Matrix Arche.Lessons.Next.N1Near.Rank

local instance : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩

def A : Matrix (Fin 2) (Fin 2) ℤ := !![3, 1; 1, 2]
def B : Matrix (Fin 2) (Fin 3) ℤ := !![2, 0, 1; 0, 3, 1]
def C : Matrix (Fin 3) (Fin 3) ℤ := !![1, 0, 0; 0, 6, 0; 0, 0, 0]

variable {m n : ℕ}

def drops (M : Matrix (Fin m) (Fin n) ℤ) : Set ℕ :=
  {p | ∃ _ : Fact p.Prime, (M.map (Int.castRingHom (ZMod p))).rank <
    (M.map (Int.castRingHom ℚ)).rank}

lemma full (K : Type*) [Field K] (M : Matrix (Fin n) (Fin n) ℤ) :
    (M.map (Int.castRingHom K)).rank = n ↔ (M.det : K) ≠ 0 := by
  rw [Int.cast_det, ← isUnit_iff_ne_zero, ← Matrix.isUnit_iff_isUnit_det,
    ← Matrix.mulVec_surjective_iff_isUnit, Matrix.mulVec_surjective_iff_rank_eq_card,
    Fintype.card_fin]
  rfl

theorem minorsB : IsMinor B 2 6 ∧ IsMinor B 2 2 ∧ IsMinor B 2 (-3) := by
  refine ⟨⟨.refl _, ⟨![0, 1], ?_⟩, ?_⟩, ⟨.refl _, ⟨![0, 2], ?_⟩, ?_⟩,
    ⟨.refl _, ⟨![1, 2], ?_⟩, ?_⟩⟩ <;> first | (unfold Function.Injective; decide) |
      (rw [det_fin_two]; decide)

theorem minorsC : IsMinor C 2 6 ∧ ∀ d, IsMinor C 2 d → d = 0 ∨ d = 6 ∨ d = -6 := by
  let i : Fin 2 ↪ Fin 3 := ⟨![0, 1], by unfold Function.Injective; decide⟩
  refine ⟨⟨i, i, by rw [det_fin_two]; decide⟩, ?_⟩
  rintro _ ⟨u, v, rfl⟩
  rw [det_fin_two]
  have h : ∀ a b c d : Fin 3,
      let D := C a c * C b d - C a d * C b c
      D = 0 ∨ D = 6 ∨ D = -6 := by decide
  exact h (u 0) (u 1) (v 0) (v 1)

theorem ranks (K : Type*) [Field K] :
    ((A.map (Int.castRingHom K)).rank = 2 ↔ (5 : K) ≠ 0) ∧
    (B.map (Int.castRingHom K)).rank = 2 ∧
    (C.map (Int.castRingHom K)).rank ≤ 2 ∧
    (2 ≤ (C.map (Int.castRingHom K)).rank ↔ (6 : K) ≠ 0) := by
  refine ⟨?_, le_antisymm (by simpa using (B.map (Int.castRingHom K)).rank_le_card_height) ?_,
    ?_, ?_⟩
  · rw [full, show A.det = 5 by rw [det_fin_two]; decide]
    norm_num
  · rw [image_rank]
    by_cases h : (2 : K) = 0
    · refine ⟨-3, minorsB.2.2, ?_⟩
      simp only [map_neg, map_ofNat]
      intro he
      exact one_ne_zero (show (1 : K) = 0 by linear_combination -he - h)
    · exact ⟨2, minorsB.2.1, by simpa using h⟩
  · have h := (C.map (Int.castRingHom K)).rank_le_card_height
    rw [Fintype.card_fin] at h
    have ne : (C.map (Int.castRingHom K)).rank ≠ 3 := by
      rw [Ne, full, show C.det = 0 by rw [det_fin_three]; decide]
      simp
    omega
  · rw [image_rank]
    constructor
    · rintro ⟨d, hd, hn⟩
      rcases minorsC.2 d hd with rfl | rfl | rfl
      · simp at hn
      · simpa using hn
      · simpa using hn
    · exact fun h => ⟨6, minorsC.1, by simpa using h⟩

theorem certificate :
    A.det = 5 ∧ (A.map (Int.castRingHom ℚ)).rank = 2 ∧
    (∀ K : Type, ∀ [Field K], (B.map (Int.castRingHom K)).rank = 2) ∧
    (C.map (Int.castRingHom ℚ)).rank = 2 ∧
    drops A = {5} ∧ drops B = ∅ ∧ drops C = {2, 3} ∧
    (drops A).ncard = 1 ∧ (drops B).ncard = 0 ∧ (drops C).ncard = 2 := by
  have a := (ranks ℚ).1.mpr (by norm_num)
  have c := le_antisymm (ranks ℚ).2.2.1 ((ranks ℚ).2.2.2.mpr (by norm_num))
  have da : drops A = {5} := by
    ext p
    constructor
    · rintro ⟨hp, h⟩
      rw [a] at h
      have z := not_ne_iff.mp (mt (ranks (ZMod p)).1.mpr h.ne)
      have hd : p ∣ 5 := (ZMod.natCast_eq_zero_iff 5 p).mp (by simpa using z)
      exact (Nat.prime_dvd_prime_iff_eq hp.out Nat.prime_five).mp hd
    · rintro (rfl : p = 5)
      refine ⟨inferInstance, ?_⟩
      rw [a]
      exact lt_of_le_of_ne (by simpa using (A.map (Int.castRingHom (ZMod 5))).rank_le_card_height)
        (mt (ranks (ZMod 5)).1.mp (by decide))
  have db : drops B = ∅ := by
    apply Set.eq_empty_of_forall_notMem
    rintro p ⟨hp, h⟩
    rw [(ranks ℚ).2.1, (ranks (ZMod p)).2.1] at h
    exact lt_irrefl _ h
  have dc : drops C = {2, 3} := by
    ext p
    constructor
    · rintro ⟨hp, h⟩
      rw [c] at h
      have z := not_ne_iff.mp (mt (ranks (ZMod p)).2.2.2.mpr (not_le.mpr h))
      have hd : p ∣ 2 * 3 := (ZMod.natCast_eq_zero_iff 6 p).mp (by simpa using z)
      exact (hp.out.dvd_mul.mp hd).imp (Nat.prime_dvd_prime_iff_eq hp.out Nat.prime_two).mp
        (Nat.prime_dvd_prime_iff_eq hp.out Nat.prime_three).mp
    · rintro (rfl | (rfl : p = 3)) <;> refine ⟨inferInstance, ?_⟩ <;>
        rw [c, ← not_le, (ranks _).2.2.2] <;> decide
  refine ⟨by rw [det_fin_two]; decide, a, fun K _ => (ranks K).2.1, c, da, db, dc, ?_⟩
  rw [da, db, dc]
  simp

end Arche.Lessons.Astra.ClaimsDevRingNearSpreadIsFiftyPossible2.Drops
