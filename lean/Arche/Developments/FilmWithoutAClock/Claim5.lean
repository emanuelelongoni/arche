import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Nat.Factorization.Induction
import Mathlib.Data.PNat.Prime
import Mathlib.Tactic

set_option autoImplicit false

namespace Arche.Developments.FilmWithoutAClock.Claim5

/-!
Certificate for the claim `m5` of `dev.phys.observers.scale-free.film-without-a-clock`, stated in the
problem "If the stone may climb back". `ℕ+` are the positive integers and `Nat.Primes` the primes.
-/

/-- `S` has positive values, `S(1) = 1`, `S(nk) = S(n) S(k)`, and `S(q) = c_q` for each prime `q`. -/
def IsList (c : Nat.Primes → ℝ) (S : ℕ+ → ℝ) : Prop :=
  (∀ n, 0 < S n) ∧ S 1 = 1 ∧ (∀ n k, S (n * k) = S n * S k) ∧ ∀ q : Nat.Primes, S q = c q

/-- `c_q^k` for a prime `q`, and `1` for other numbers. -/
noncomputable def factor (c : Nat.Primes → ℝ) (q k : ℕ) : ℝ :=
  if h : q.Prime then c ⟨q, h⟩ ^ k else 1

/-- The product of `c_q^a` over the prime powers `q^a` in the factorisation of `n`. -/
noncomputable def build (c : Nat.Primes → ℝ) (n : ℕ+) : ℝ :=
  (n : ℕ).factorization.prod (factor c)

lemma build_isList {c : Nat.Primes → ℝ} (hc : ∀ q, 0 < c q) : IsList c (build c) := by
  refine ⟨fun n => ?_, by simp [build], fun n k => ?_, fun q => ?_⟩
  · unfold build Finsupp.prod
    refine Finset.prod_pos fun q _ => ?_
    unfold factor
    split_ifs with h
    · exact pow_pos (hc _) _
    · exact one_pos
  · rw [build, PNat.mul_coe, Nat.factorization_mul n.ne_zero k.ne_zero, Finsupp.prod_add_index']
    · rfl
    · intro q; simp [factor]
    · intro q a b; unfold factor; split_ifs <;> simp [pow_add]
  · have e : ((q : ℕ+) : ℕ) = (q : ℕ) := rfl
    rw [build, e, q.2.factorization, Finsupp.prod_single_index (by simp [factor]), factor,
      dite_eq_left q.2, pow_one]
    rfl

lemma unique {c : Nat.Primes → ℝ} {S S' : ℕ+ → ℝ} (h : IsList c S) (h' : IsList c S') :
    S = S' := by
  have key (n : ℕ) : ∀ hn : 0 < n, S ⟨n, hn⟩ = S' ⟨n, hn⟩ := by
    induction n using induction_on_primes with
    | zero => intro hn; exact absurd hn (lt_irrefl 0)
    | one => intro _; exact h.2.1.trans h'.2.1.symm
    | prime_mul q n hq ih =>
      intro hn
      have hn0 : 0 < n := Nat.pos_of_mul_pos_left hn
      let m : ℕ+ := ⟨n, hn0⟩
      let r : Nat.Primes := ⟨q, hq⟩
      change S ((r : ℕ+) * m) = S' ((r : ℕ+) * m)
      rw [h.2.2.1, h'.2.2.1, h.2.2.2, h'.2.2.2]
      exact congrArg (c r * ·) (ih hn0)
  exact funext fun n => key n n.pos

/-- Claim `m5`. (1) For all positive numbers `c_q` there is exactly one such list. (2) For `c_2 = 4` and
`c_q = 1` for the other primes the first eight values are `1, 4, 1, 16, 1, 4, 1, 64`, and the list is
not `n^p` for any real `p`. -/
theorem certificate :
    (∀ c : Nat.Primes → ℝ, (∀ q, 0 < c q) → ∃! S : ℕ+ → ℝ, IsList c S) ∧
    ∀ S : ℕ+ → ℝ, IsList (fun q => if (q : ℕ) = 2 then 4 else 1) S →
      (S 1 = 1 ∧ S 2 = 4 ∧ S 3 = 1 ∧ S 4 = 16 ∧ S 5 = 1 ∧ S 6 = 4 ∧ S 7 = 1 ∧ S 8 = 64) ∧
      ¬∃ p : ℝ, ∀ n : ℕ+, S n = ((n : ℕ) : ℝ) ^ p := by
  refine ⟨fun c hc => ⟨build c, build_isList hc, fun S hS => unique hS (build_isList hc)⟩,
    fun S ⟨_, h1, hmul, hq⟩ => ?_⟩
  have s2 : S 2 = 4 := (hq ⟨2, Nat.prime_two⟩).trans (by norm_num)
  have s3 : S 3 = 1 := (hq ⟨3, Nat.prime_three⟩).trans (by norm_num)
  have s5 : S 5 = 1 := (hq ⟨5, Nat.prime_five⟩).trans (by norm_num)
  have s7 : S 7 = 1 := (hq ⟨7, by norm_num⟩).trans (by norm_num)
  have s4 : S 4 = 16 := by rw [show (4 : ℕ+) = 2 * 2 from rfl, hmul, s2]; norm_num
  have s6 : S 6 = 4 := by rw [show (6 : ℕ+) = 2 * 3 from rfl, hmul, s2, s3]; norm_num
  have s8 : S 8 = 64 := by rw [show (8 : ℕ+) = 2 * 4 from rfl, hmul, s2, s4]; norm_num
  refine ⟨⟨h1, s2, s3, s4, s5, s6, s7, s8⟩, ?_⟩
  rintro ⟨p, hp⟩
  have p2 := hp 2
  have p3 := hp 3
  rw [s2] at p2
  rw [s3] at p3
  have hp0 : p = 0 := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with h | h
    · exact (Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) h).ne p3.symm
    · exact (Real.one_lt_rpow (by norm_num) h).ne p3
  rw [hp0, Real.rpow_zero] at p2
  norm_num at p2

end Arche.Developments.FilmWithoutAClock.Claim5
