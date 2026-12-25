import Arche.Lessons.CharPoly.Nilpotent

set_option autoImplicit false

namespace Arche.Developments.HundredthPower.Claim4

open Polynomial

/-!
Certificate for the claim `m4` of `dev.lin.annihilate.nilpotent.hundredth-power`, stated in the
problem "One plus a nilpotent matrix".
-/

/-- Let `N` be a nilpotent `n` by `n` matrix over a field and `U = 1 + N`. The sum
`1 - N + N ^ 2 - ... + (-1) ^ (n - 1) N ^ (n - 1)` is the inverse of `U` on both sides. If the field
has characteristic `p > 0`, then `U ^ (p ^ k) = 1` as soon as `p ^ k ≥ n`. If it has
characteristic 0 and `N ≠ 0`, then no power `U ^ m` with `m ≥ 1` is `1`. -/
theorem certificate {K : Type*} [Field K] {n : ℕ} (N : Matrix (Fin n) (Fin n) K)
    (hN : IsNilpotent N) :
    ((1 + N) * ∑ i ∈ Finset.range n, (-1 : K) ^ i • N ^ i = 1 ∧
      (∑ i ∈ Finset.range n, (-1 : K) ^ i • N ^ i) * (1 + N) = 1) ∧
    (∀ p : ℕ, 0 < p → CharP K p → ∀ k : ℕ, n ≤ p ^ k → (1 + N) ^ p ^ k = 1) ∧
    (CharZero K → N ≠ 0 → ∀ m : ℕ, 1 ≤ m → (1 + N) ^ m ≠ 1) := by
  have hn : N ^ n = 0 := by
    obtain ⟨k, hk⟩ := hN
    have c := Arche.Lessons.CharPoly.Nilpotent.criterion N
    exact c.2.1 (c.1.1 ⟨k + 1, Nat.succ_pos _, by rw [pow_succ, hk, zero_mul]⟩)
  have hinv : (1 + N) * ∑ i ∈ Finset.range n, (-1 : K) ^ i • N ^ i = 1 := by
    have hs : ∑ i ∈ Finset.range n, (-1 : K) ^ i • N ^ i = ∑ i ∈ Finset.range n, (-N) ^ i :=
      Finset.sum_congr rfl fun i _ => by rw [← _root_.smul_pow, neg_one_smul]
    have h := mul_neg_geom_sum (-N) n
    rwa [sub_neg_eq_add, neg_pow, hn, mul_zero, sub_zero, ← hs] at h
  refine ⟨⟨hinv, mul_eq_one_comm.1 hinv⟩, ?_, ?_⟩
  · intro p hp hchar k hk
    rcases Nat.eq_zero_or_pos n with rfl | hpos
    · exact Subsingleton.elim _ _
    have : NeZero n := ⟨hpos.ne'⟩
    have : Fact p.Prime := ⟨(CharP.char_is_prime_or_zero K p).resolve_right hp.ne'⟩
    have : CharP (Matrix (Fin n) (Fin n) K) p := inferInstance
    rw [add_pow_char_pow_of_commute _ _ (Commute.one_left N), one_pow, pow_eq_zero_of_le hk hn,
      add_zero]
  · intro _ h0 m hm h
    obtain ⟨q, hq⟩ := add_pow_expansion (1 : K[X]) X m
    have e := congrArg (aeval N) hq
    have e' : N * aeval N (C (m : K) + X * q) = 0 := by
      simp only [map_add, map_mul, map_pow, map_one, aeval_X, one_pow, map_natCast, mul_one,
        h] at e ⊢
      have e2 : (m : Matrix (Fin n) (Fin n) K) * N + aeval N q * N ^ 2 = 0 := by
        rw [add_assoc] at e
        exact left_eq_add.1 e
      have cq : Commute N (aeval N q) := by
        simpa using (Commute.all X q).map (aeval N)
      rw [← e2, mul_add, (Nat.cast_commute m N).eq, pow_two, ← mul_assoc, ← mul_assoc,
        mul_assoc N N, cq.eq, ← mul_assoc, cq.eq, mul_assoc]
    have hu : IsUnit (aeval N (C (m : K) + X * q)) := by
      have hm0 : (m : K) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
      rw [map_add]
      refine IsNilpotent.isUnit_add_left_of_commute ?_ ((isUnit_C.2 hm0.isUnit).map (aeval N)) ?_
      · rw [map_mul, aeval_X]
        refine Commute.isNilpotent_mul_right ?_ hN
        simpa using (Commute.all X q).map (aeval N)
      · exact (Commute.all _ _).map (aeval N)
    exact h0 (hu.mul_left_eq_zero.1 e')

end Arche.Developments.HundredthPower.Claim4
