import Mathlib
namespace Arche.Lessons.Astra.ClaimsAQuestionOfYourOwn1.Powers

theorem odd_iff (n : ℕ) (hn : 0 < n) :
    (∃ d : ℕ, d ∣ n ∧ Odd d ∧ 1 < d) ↔ ¬ ∃ k : ℕ, n = 2^k := by
  constructor
  · rintro ⟨d,hd,⟨m,hm⟩,hlt⟩ ⟨k,rfl⟩
    obtain ⟨j,_,rfl⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hd
    cases j with
    | zero => simp at hlt
    | succ j => rw [pow_succ] at hm; omega
  · intro h
    obtain ⟨k,m,hm,he⟩ := Nat.exists_eq_two_pow_mul_odd hn.ne'
    refine ⟨m, he ▸ dvd_mul_left m (2^k), hm, ?_⟩
    have ne : m ≠ 1 := fun e => h ⟨k, by simpa [e] using he⟩
    obtain ⟨j,hj⟩ := hm
    omega

end Arche.Lessons.Astra.ClaimsAQuestionOfYourOwn1.Powers
