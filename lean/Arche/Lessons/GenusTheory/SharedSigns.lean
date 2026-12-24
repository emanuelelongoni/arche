import Mathlib
import Arche.Lessons.GenusTheory.SharedSymbol

/-! The signs `(n,D)_p` at the primes `p ∣ D` of a fundamental discriminant `D`: their residues,
and the relation between them that the product formula gives. -/

namespace Arche.Lessons.GenusTheory.SharedSigns
open SharedSymbol NumberTheorySymbols
noncomputable section

/-- `(n,D)_p = 1`: the equation `z² = nx² + Dy²` has a nontrivial solution in `ℚ_p`. -/
def S (D : ℤ) (p : ℕ) (n : ℤ) : Prop := ∀ [Fact p.Prime], Iso ℚ_[p] n D

open Classical in
/-- The sign `ε_p(n) = (n,D)_p`. -/
def eps (D : ℤ) (p : ℕ) (n : ℤ) : ℤˣ := if S D p n then 1 else -1

lemma eps_one {D n : ℤ} {p : ℕ} : eps D p n = 1 ↔ S D p n := by
  unfold eps; split_ifs with h <;> simp [h]

lemma eps_neg {D n : ℤ} {p : ℕ} : eps D p n = -1 ↔ ¬ S D p n := by
  rw [← eps_one]; rcases Int.units_eq_one_or (eps D p n) with h | h <;> rw [h] <;> decide

lemma eps_of_iff {D n n' : ℤ} {p : ℕ} (h : S D p n ↔ S D p n') : eps D p n = eps D p n' := by
  by_cases hs : S D p n
  · rw [eps_one.mpr hs, eps_one.mpr (h.mp hs)]
  · rw [eps_neg.mpr hs, eps_neg.mpr (h.not.mp hs)]

variable {D : ℤ}

/-- The primes that divide a fundamental discriminant. -/
lemma shape (h : D.IsFundamentalDiscr) {p : ℕ} (hp : p.Prime) (hd : (p : ℤ) ∣ D) :
    (p ≠ 2 ∧ ¬ (p : ℤ) ^ 2 ∣ D) ∨ (p = 2 ∧ ∃ e, D = 4 * e ∧ (e % 4 = 3 ∨ e % 4 = 2)) := by
  rcases hp.eq_two_or_odd' with rfl | o
  · right
    refine ⟨rfl, D / 4, ?_, ?_⟩
    · have := h.1; push_cast at hd; omega
    · have e : D = 4 * (D / 4) := by have := h.1; push_cast at hd; omega
      have := h.2.1 _ e
      omega
  · left; exact ⟨by rintro rfl; revert o; decide, h.2.2 p hp o⟩

/-- Odd `p`. -/
lemma S_odd (h : D.IsFundamentalDiscr) {p : ℕ} [hp : Fact p.Prime] (hd : (p : ℤ) ∣ D)
    (h2 : p ≠ 2) {n : ℤ} (hn : ¬ (p : ℤ) ∣ n) : S D p n ↔ IsSquare (n : ZMod p) := by
  have := iso_odd h2 hn hd (h.2.2 p hp.out (hp.out.odd_of_ne_two h2))
  exact ⟨fun h => this.mp h, fun h _ => this.mpr h⟩

lemma S_four {e n : ℤ} (hn : n % 2 = 1) (he : e % 4 = 3) : S (4 * e) 2 n ↔ n % 4 = 1 :=
  have := iso_two_four hn he
  ⟨fun h => this.mp h, fun h _ => this.mpr h⟩

lemma S_eight {e n : ℤ} (hn : n % 2 = 1) (he : e % 4 = 2) :
    S (4 * e) 2 n ↔ n % 8 = 1 ∨ n % 8 = (1 - e) % 8 :=
  have := iso_two_eight hn he
  ⟨fun h => this.mp h, fun h _ => this.mpr h⟩

/-- The part of `D` at `p`. -/
def M (D : ℤ) (p : ℕ) : ℤ := (p : ℤ) ^ (D.natAbs.factorization p)

lemma M_eq (h0 : D ≠ 0) {p j : ℕ} (hp : p.Prime) (h : (p : ℤ) ^ j ∣ D) (h' : ¬ (p : ℤ) ^ (j + 1) ∣ D) :
    M D p = (p : ℤ) ^ j := by
  have n0 : D.natAbs ≠ 0 := by omega
  have c (i : ℕ) : (p : ℤ) ^ i ∣ D ↔ i ≤ D.natAbs.factorization p := by
    rw [← hp.pow_dvd_iff_le_factorization n0, ← Int.natCast_dvd, Nat.cast_pow]
  rw [c] at h h'
  rw [M, show D.natAbs.factorization p = j by omega]

lemma M_odd (h : D.IsFundamentalDiscr) {p : ℕ} (hp : p.Prime) (hd : (p : ℤ) ∣ D) (h2 : p ≠ 2) :
    M D p = p := by
  simpa using M_eq h.ne_zero (j := 1) hp (by simpa using hd) (h.2.2 p hp (hp.odd_of_ne_two h2))

lemma M_four {e : ℤ} (he : e % 4 = 3) : M (4 * e) 2 = 4 := by
  simpa using M_eq (j := 2) (by omega) Nat.prime_two (by norm_num) (by norm_num; omega)

lemma M_eight {e : ℤ} (he : e % 4 = 2) : M (4 * e) 2 = 8 := by
  simpa using M_eq (j := 3) (by omega) Nat.prime_two (by norm_num; omega) (by norm_num; omega)

lemma M_coprime (D : ℤ) : ∀ i ∈ D.natAbs.primeFactors, ∀ j ∈ D.natAbs.primeFactors, i ≠ j →
    IsCoprime (M D i) (M D j) := fun _ hi _ hj ne =>
  (Nat.isCoprime_iff_coprime.mpr ((Nat.coprime_primes (Nat.prime_of_mem_primeFactors hi)
    (Nat.prime_of_mem_primeFactors hj)).mpr ne)).pow

/-- A congruence modulo all parts of `D` is a congruence modulo `D`. -/
lemma of_parts (h0 : D ≠ 0) {a b : ℤ} (h : ∀ p ∈ D.natAbs.primeFactors, a ≡ b [ZMOD M D p]) :
    a ≡ b [ZMOD D] := by
  rw [Int.modEq_iff_dvd]
  have : ((∏ p ∈ D.natAbs.primeFactors, p ^ D.natAbs.factorization p : ℕ) : ℤ) = D.natAbs :=
    congrArg _ (Nat.prod_factorization_pow_eq_self (by omega : D.natAbs ≠ 0))
  rw [← Int.natAbs_dvd, ← this]
  push_cast
  exact Finset.prod_dvd_of_coprime (fun i hi j hj ne => M_coprime D i hi j hj ne)
    fun p hp => (h p hp).dvd

lemma part_dvd (D : ℤ) (p : ℕ) : M D p ∣ D := by
  rw [M, ← Nat.cast_pow]; exact Int.natCast_dvd.mpr (Nat.ordProj_dvd _ _)

lemma p_dvd_M {p : ℕ} (hp : p ∈ D.natAbs.primeFactors) : (p : ℤ) ∣ M D p := by
  have := (Nat.prime_of_mem_primeFactors hp).factorization_pos_of_dvd
    (by have := Nat.mem_primeFactors.mp hp; exact this.2.2) (Nat.dvd_of_mem_primeFactors hp)
  exact dvd_pow_self _ this.ne'

/-- Part (a): the sign depends only on the residue. -/
lemma S_congr (h : D.IsFundamentalDiscr) {p : ℕ} (hp : p.Prime) (hd : (p : ℤ) ∣ D) {n n' : ℤ}
    (hn : ¬ (p : ℤ) ∣ n) (e : n ≡ n' [ZMOD M D p]) : S D p n ↔ S D p n' := by
  have : Fact p.Prime := ⟨hp⟩
  have hn' : ¬ (p : ℤ) ∣ n' := by
    have pm : (p : ℤ) ∣ M D p := p_dvd_M (Nat.mem_primeFactors.mpr
      ⟨hp, Int.natCast_dvd.mp hd, by have := h.ne_zero; omega⟩)
    rwa [← (e.of_dvd pm).dvd_iff]
  rcases shape h hp hd with ⟨h2, -⟩ | ⟨rfl, x, rfl, hx | hx⟩
  · rw [M_odd h hp hd h2] at e
    rw [S_odd h hd h2 hn, S_odd h hd h2 hn', (ZMod.intCast_eq_intCast_iff _ _ _).mpr e]
  · rw [M_four hx] at e
    push_cast at hn hn'
    rw [S_four (by omega) hx, S_four (by omega) hx, e]
  · rw [M_eight hx] at e
    push_cast at hn hn'
    rw [S_eight (by omega) hx, S_eight (by omega) hx, e]

/-- The sign is multiplicative. -/
lemma eps_mul (h : D.IsFundamentalDiscr) {p : ℕ} (hp : p.Prime) (hd : (p : ℤ) ∣ D) {n n' : ℤ}
    (hn : ¬ (p : ℤ) ∣ n) (hn' : ¬ (p : ℤ) ∣ n') : eps D p (n * n') = eps D p n * eps D p n' := by
  have : Fact p.Prime := ⟨hp⟩
  have key : ¬ S D p n → ¬ S D p n' → S D p (n * n') := by
    have hnn : ¬ (p : ℤ) ∣ n * n' := (Nat.prime_iff_prime_int.mp hp).dvd_mul.not.mpr (by tauto)
    rcases shape h hp hd with ⟨h2, -⟩ | ⟨rfl, x, rfl, hx | hx⟩
    · rw [S_odd h hd h2 hn, S_odd h hd h2 hn', S_odd h hd h2 hnn]
      intro a b
      have z {t : ℤ} (ht : ¬ (p : ℤ) ∣ t) : (t : ZMod p) ≠ 0 := by
        rwa [Ne, ZMod.intCast_zmod_eq_zero_iff_dvd]
      rw [← legendreSym.eq_neg_one_iff] at a b
      rw [← legendreSym.eq_one_iff p (z hnn), legendreSym.mul, a, b]; rfl
    all_goals
      push_cast at hn hn' hnn
      have o : (n * n') % 2 = 1 := by omega
    · rw [S_four (by omega) hx, S_four (by omega) hx, S_four o hx, Int.mul_emod]
      intro a b
      rw [show n % 4 = 3 by omega, show n' % 4 = 3 by omega]; rfl
    · rw [S_eight (by omega) hx, S_eight (by omega) hx, S_eight o hx, Int.mul_emod]
      intro a b
      have h1 : n % 8 = 3 ∨ n % 8 = 5 ∨ n % 8 = 7 := by omega
      have h2 : n' % 8 = 3 ∨ n' % 8 = 5 ∨ n' % 8 = 7 := by omega
      have h3 : x % 8 = 2 ∨ x % 8 = 6 := by omega
      rcases h1 with h1 | h1 | h1 <;> rcases h2 with h2 | h2 | h2 <;> rw [h1, h2] <;> omega
  have D0 : ((D : ℤ) : ℚ_[p]) ≠ 0 := by exact_mod_cast h.ne_zero
  have c {t : ℤ} (ht : ¬ (p : ℤ) ∣ t) : (t : ℚ_[p]) ≠ 0 := by
    have : t ≠ 0 := by rintro rfl; simp at ht
    exact_mod_cast this
  have m : S D p n → S D p n' → S D p (n * n') := fun a b _ => by
    push_cast; exact Iso.mul D0 a b
  have m1 : S D p n → S D p (n * n') → S D p n' := fun a b => fun {_} => by
    have b' : Iso ℚ_[p] ((n * n' : ℤ) : ℚ_[p]) D := b
    push_cast at b'; exact Iso.cancel D0 (c hn) b' a
  have m2 : S D p n' → S D p (n * n') → S D p n := fun a b => fun {_} => by
    have b' : Iso ℚ_[p] ((n * n' : ℤ) : ℚ_[p]) D := b
    push_cast at b'; rw [mul_comm] at b'; exact Iso.cancel D0 (c hn') b' a
  unfold eps
  by_cases a : S D p n <;> by_cases b : S D p n' <;> by_cases f : S D p (n * n') <;>
    simp only [a, b, f, ite_true, ite_false] <;> first | rfl | tauto

/-- The sign takes both values. -/
lemma eps_both (h : D.IsFundamentalDiscr) {p : ℕ} (hp : p.Prime) (hd : (p : ℤ) ∣ D) (s : ℤˣ) :
    ∃ n : ℤ, ¬ (p : ℤ) ∣ n ∧ eps D p n = s := by
  have : Fact p.Prime := ⟨hp⟩
  rcases Int.units_eq_one_or s with rfl | rfl
  · refine ⟨1, fun hh => hp.one_lt.ne' (by exact_mod_cast Int.eq_one_of_dvd_one (by positivity) hh),
      eps_one.mpr fun {_} => iso_square_left (s := 1) (by simp)⟩
  · simp only [eps_neg]
    rcases shape h hp hd with ⟨h2, -⟩ | ⟨rfl, x, rfl, hx | hx⟩
    · obtain ⟨a, ha⟩ := FiniteField.exists_nonsquare (F := ZMod p) (by rwa [ZMod.ringChar_zmod_n])
      obtain ⟨n, rfl⟩ := ZMod.intCast_surjective a
      have hn : ¬ (p : ℤ) ∣ n := by
        rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]; intro e; rw [e] at ha; exact ha IsSquare.zero
      exact ⟨n, hn, by rwa [S_odd h hd h2 hn]⟩
    · exact ⟨3, by norm_num, by rw [S_four (by norm_num) hx]; norm_num⟩
    · exact ⟨5, by norm_num, by rw [S_eight (by norm_num) hx]; omega⟩

/-! ### The product formula, for `(n,D)` with `n` a prime number of which `D` is a residue -/

lemma jacobi_prod (a : ℤ) (s : Finset ℕ) (hs : ∀ p ∈ s, p.Prime) :
    J(a | ∏ p ∈ s, p) = ∏ p ∈ s, J(a | p) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert p s hp ih =>
    rw [Finset.prod_insert hp, Finset.prod_insert hp, jacobiSym.mul_right' _
      (hs p (by simp)).ne_zero (Finset.prod_ne_zero_iff.mpr fun q hq => (hs q (by simp [hq])).ne_zero),
      ih fun q hq => hs q (by simp [hq])]

lemma eps_jacobi (h : D.IsFundamentalDiscr) {p : ℕ} (hp : p.Prime) (hd : (p : ℤ) ∣ D)
    (h2 : p ≠ 2) {n : ℤ} (hn : ¬ (p : ℤ) ∣ n) : (eps D p n : ℤ) = J(n | p) := by
  have : Fact p.Prime := ⟨hp⟩
  have z : (n : ZMod p) ≠ 0 := by rwa [Ne, ZMod.intCast_zmod_eq_zero_iff_dvd]
  rw [← jacobiSym.legendreSym.to_jacobiSym]
  rcases Int.units_eq_one_or (eps D p n) with e | e <;> rw [e]
  · rw [eps_one, S_odd h hd h2 hn] at e
    rw [(legendreSym.eq_one_iff p z).mpr e]; rfl
  · rw [eps_neg, S_odd h hd h2 hn] at e
    rw [(legendreSym.eq_neg_one_iff p).mpr e]; rfl

/-- The odd primes of `D` together, if `m` is the odd part of `|D|`. -/
lemma odd_part (h : D.IsFundamentalDiscr) {m : ℕ} (m0 : m % 2 = 1) (hm : (m : ℤ) ∣ D) {n : ℤ}
    (hn : ∀ p : ℕ, p.Prime → (p : ℤ) ∣ D → ¬ (p : ℤ) ∣ n) :
    ∏ p ∈ m.primeFactors, (eps D p n : ℤ) = J(n | m) := by
  have pr {p : ℕ} (hp : p ∈ m.primeFactors) : p.Prime ∧ (p : ℤ) ∣ D ∧ p ≠ 2 :=
    have q := Nat.dvd_of_mem_primeFactors hp
    ⟨Nat.prime_of_mem_primeFactors hp, (Int.natCast_dvd_natCast.mpr q).trans hm,
      by rintro rfl; omega⟩
  have sq : Squarefree m := by
    rw [Nat.squarefree_iff_prime_squarefree]
    intro p hp hq
    have o : Odd p := hp.odd_of_ne_two (by rintro rfl; have := (dvd_mul_right 2 2).trans hq; omega)
    exact h.2.2 p hp o (by rw [sq]; exact (by exact_mod_cast hq : (p : ℤ) * p ∣ m).trans hm)
  conv_rhs => rw [← Nat.prod_primeFactors_of_squarefree sq]
  rw [jacobi_prod _ _ fun p hp => (pr hp).1]
  exact Finset.prod_congr rfl fun p hp =>
    eps_jacobi h (pr hp).1 (pr hp).2.1 (pr hp).2.2 (hn p (pr hp).1 (pr hp).2.1)

lemma eps_int {p : ℕ} {n : ℤ} [Decidable (S D p n)] :
    (eps D p n : ℤ) = if S D p n then 1 else -1 := by
  split_ifs with h
  · rw [eps_one.mpr h]; rfl
  · rw [eps_neg.mpr h]; rfl

/-- For odd `n > 0` the product of the signs is the Jacobi symbol of `D` modulo `n`. -/
theorem product (h : D.IsFundamentalDiscr) (neg : D < 0) {n : ℕ} (o : n % 2 = 1)
    (hn : ∀ p : ℕ, p.Prime → (p : ℤ) ∣ D → ¬ (p : ℤ) ∣ n) :
    ∏ p ∈ D.natAbs.primeFactors, (eps D p n : ℤ) = J(D | n) := by
  classical
  have on : Odd n := Nat.odd_iff.mpr o
  by_cases h2 : D % 2 = 1
  · obtain ⟨m, rfl⟩ : ∃ m : ℕ, D = -m := ⟨D.natAbs, by omega⟩
    have m4 : m % 4 = 3 := by have := h.1; omega
    rw [show (-(m : ℤ)).natAbs = m by omega, odd_part h (by omega) (by simp) hn, neg_eq_neg_one_mul,
      jacobiSym.mul_left, jacobiSym.at_neg_one on]
    have : n % 4 = 1 ∨ n % 4 = 3 := by omega
    rcases this with r | r
    · rw [ZMod.χ₄_nat_one_mod_four r, one_mul, jacobiSym.quadratic_reciprocity_one_mod_four r
        (Nat.odd_iff.mpr (by omega))]
    · rw [ZMod.χ₄_nat_three_mod_four r, jacobiSym.quadratic_reciprocity_three_mod_four r m4]; ring
  · have dv : (2 : ℤ) ∣ D := by omega
    obtain ⟨-, x, rfl, hx⟩ := (shape h Nat.prime_two dv).resolve_left (by simp)
    have o' : (n : ℤ) % 2 = 1 := by omega
    have n2 : Int.gcd 2 n = 1 := by
      rw [show Int.gcd 2 n = Nat.gcd 2 n from rfl]; exact (Nat.coprime_two_left.mpr on)
    have four (y : ℤ) : J(4 * y | n) = J(y | n) := by
      rw [show (4 : ℤ) * y = 2 ^ 2 * y by ring, jacobiSym.mul_left, jacobiSym.sq_one' n2, one_mul]
    rw [four]
    have pf {j m : ℕ} (hj : j ≠ 0) (hm : m % 2 = 1) (e : (4 * x).natAbs = 2 ^ j * m) :
        ∏ p ∈ (4 * x).natAbs.primeFactors, (eps (4 * x) p n : ℤ) = eps (4 * x) 2 n * J(n | m) := by
      rw [e, Nat.primeFactors_mul (by positivity) (by omega), Nat.primeFactors_prime_pow hj
        Nat.prime_two, ← Finset.insert_eq, Finset.prod_insert (by
          intro q; have := Nat.dvd_of_mem_primeFactors q; omega),
        odd_part h hm (Int.natCast_dvd.mpr ⟨2 ^ j, by rw [e, mul_comm]⟩) hn]
    rcases hx with hx | hx
    · obtain ⟨m, rfl⟩ : ∃ m : ℕ, x = -m := ⟨x.natAbs, by omega⟩
      have m4 : m % 4 = 1 := by omega
      rw [pf (j := 2) (m := m) (by norm_num) (by omega) (by omega), eps_int, S_four o' hx,
        neg_eq_neg_one_mul (m : ℤ), jacobiSym.mul_left, jacobiSym.at_neg_one on,
        jacobiSym.quadratic_reciprocity_one_mod_four m4 on]
      have : n % 4 = 1 ∨ n % 4 = 3 := by omega
      rcases this with r | r
      · rw [ZMod.χ₄_nat_one_mod_four r, ite_eq_left (by omega)]
      · rw [ZMod.χ₄_nat_three_mod_four r, ite_eq_right (by omega)]
    · obtain ⟨m, rfl⟩ : ∃ m : ℕ, x = -(2 * m : ℕ) := ⟨x.natAbs / 2, by omega⟩
      have m2 : m % 2 = 1 := by omega
      rw [pf (j := 3) (m := m) (by norm_num) (by omega) (by omega), eps_int, S_eight o' hx,
        show (-((2 * m : ℕ) : ℤ)) = -2 * m by push_cast; ring, jacobiSym.mul_left,
        jacobiSym.at_neg_two on, ZMod.χ₈'_nat_eq_if_mod_eight,
        ← jacobiSym.quadratic_reciprocity_if m2 o, ite_eq_right (by omega : ¬ n % 2 = 0)]
      have a : n % 8 = 1 ∨ n % 8 = 3 ∨ n % 8 = 5 ∨ n % 8 = 7 := by omega
      have b : m % 4 = 1 ∨ m % 4 = 3 := by omega
      split_ifs <;> first | (ring; done) | (exfalso; omega)

/-- For `D ≡ 1` modulo `8` the signs of `2` have the product `1`. -/
theorem product_two (h : D.IsFundamentalDiscr) (neg : D < 0) (h8 : D % 8 = 1) :
    ∏ p ∈ D.natAbs.primeFactors, (eps D p 2 : ℤ) = 1 := by
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, D = -m := ⟨D.natAbs, by omega⟩
  rw [show (-(m : ℤ)).natAbs = m by omega, odd_part h (by omega) (by simp), jacobiSym.at_two
    (Nat.odd_iff.mpr (by omega)), ZMod.χ₈_nat_eq_if_mod_eight, ite_eq_right (by omega), ite_eq_left (by omega)]
  intro p hp hd h2
  have := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp (by exact_mod_cast h2)
  subst this; push_cast at hd; omega

end
end Arche.Lessons.GenusTheory.SharedSigns
