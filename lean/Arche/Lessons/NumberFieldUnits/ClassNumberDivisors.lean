import Arche.Lessons.NumberFieldUnits.ClassNumberIdeals
import Mathlib.NumberTheory.ArithmeticFunction.Zeta
import Mathlib.Tactic

/-! Step 2 of nt.units.class-number-formula.proof: the number of ideals of norm `n` in the integers
of a quadratic field is `∑_{d ∣ n} χ(d)`. -/

open Ideal
noncomputable section
namespace Arche.Lessons.NumberFieldUnits.ClassNumberDivisors
open ClassNumberIdeals (idealCount)

variable (A : Type*) [CommRing A] [IsDedekindDomain A]

/-- The function `χ`: `1`, `-1` or `0` at a prime `p`, if `(p)` is a product of two different prime
ideals, a prime ideal, or the square of a prime ideal, and multiplicative. -/
structure IsSplitting (χ : ℕ → ℤ) : Prop where
  one : χ 1 = 1
  mul : ∀ m n, χ (m*n) = χ m * χ n
  split : ∀ p : ℕ, p.Prime → (∃ P Q : Ideal A, P.IsPrime ∧ Q.IsPrime ∧ P ≠ Q ∧
    span {(p : A)} = P*Q) → χ p = 1
  inert : ∀ p : ℕ, p.Prime → (span {(p : A)}).IsPrime → χ p = -1
  ramified : ∀ p : ℕ, p.Prime → (∃ P : Ideal A, P.IsPrime ∧ span {(p : A)} = P^2) → χ p = 0

variable {A}

lemma norm_natCast [Module.Free ℤ A] [Module.Finite ℤ A] (rk : Module.finrank ℤ A = 2) (n : ℕ) : absNorm (span {(n : A)}) = n^2 := by
  rw [absNorm_span_singleton, show (n : A) = algebraMap ℤ A n by simp, Algebra.norm_algebraMap, rk,
    Int.natAbs_pow, Int.natAbs_natCast]

/-- For each prime `p` one of the three cases holds, with ideals of norm `p`, `p²` and `p`. -/
lemma cases [Module.Free ℤ A] [Module.Finite ℤ A] (rk : Module.finrank ℤ A = 2) {p : ℕ} (hp : p.Prime) :
    (∃ P Q : Ideal A, P.IsPrime ∧ Q.IsPrime ∧ P ≠ Q ∧ span {(p : A)} = P*Q ∧
      absNorm P = p ∧ absNorm Q = p) ∨
    (span {(p : A)}).IsPrime ∨
    ∃ P : Ideal A, P.IsPrime ∧ span {(p : A)} = P^2 ∧ absNorm P = p := by
  have n := norm_natCast (A := A) rk p
  have ne : span {(p : A)} ≠ ⊤ := by
    intro h; rw [h, absNorm_top] at n
    have := hp.one_lt; nlinarith
  obtain ⟨P, max, le⟩ := exists_le_maximal _ ne
  obtain ⟨Q, hQ⟩ := Ideal.dvd_iff_le.mpr le
  rw [hQ, map_mul] at n
  have nP : absNorm P ≠ 1 := fun h => max.ne_top (absNorm_eq_one_iff.mp h)
  rcases (Nat.dvd_prime_pow hp).mp (Dvd.intro _ n) with ⟨k, hk, e⟩
  interval_cases k
  · exact absurd (by simpa using e) nP
  · rw [pow_one] at e
    have nQ : absNorm Q = p := by
      rw [e, sq] at n; exact Nat.eq_of_mul_eq_mul_left hp.pos n
    have pQ : Q.IsPrime := isPrime_of_irreducible_absNorm (by rw [nQ]; exact hp)
    by_cases PQ : P = Q
    · exact .inr (.inr ⟨P, max.isPrime, by rw [hQ, ← PQ, sq], e⟩)
    · exact .inl ⟨P, Q, max.isPrime, pQ, PQ, hQ, e, nQ⟩
  · have nQ : absNorm Q = 1 := by
      rw [e] at n
      exact Nat.eq_of_mul_eq_mul_left (pow_pos hp.pos 2) (by rw [n, mul_one])
    refine .inr (.inl ?_)
    rw [hQ, absNorm_eq_one_iff.mp nQ, ← one_eq_top, mul_one]
    exact max.isPrime

lemma ne_bot_of_norm {I : Ideal A} {n : ℕ} (hn : n ≠ 0) (h : absNorm I = n) : I ≠ ⊥ :=
  fun e => hn (by rw [← h, e, absNorm_bot])

/-- Ideals of coprime norms are coprime. -/
lemma coprime_of_norm {I J : Ideal A} (h : (absNorm I).Coprime (absNorm J)) : IsCoprime I J := by
  rw [isCoprime_iff_sup_eq, ← absNorm_eq_one_iff]
  exact Nat.eq_one_of_dvd_coprimes h (absNorm_dvd_absNorm_of_le le_sup_left)
    (absNorm_dvd_absNorm_of_le le_sup_right)

/-- `a(mn) = a(m) a(n)` for coprime `m, n`, by unique factorisation. -/
lemma multiplicative [Module.Free ℤ A] [Module.Finite ℤ A] (rk : Module.finrank ℤ A = 2) {m n : ℕ} (m0 : m ≠ 0) (n0 : n ≠ 0)
    (co : m.Coprime n) : idealCount A (m*n) = idealCount A m * idealCount A n := by
  rw [idealCount, idealCount, idealCount, ← Nat.card_prod]
  symm
  let F : {I : Ideal A // absNorm I = m} × {I : Ideal A // absNorm I = n} →
      {I : Ideal A // absNorm I = m*n} := fun q => ⟨q.1*q.2, by rw [map_mul, q.1.2, q.2.2]⟩
  refine Nat.card_congr (Equiv.ofBijective F ⟨?_, ?_⟩)
  · rintro ⟨⟨I, hI⟩, ⟨J, hJ⟩⟩ ⟨⟨I', hI'⟩, ⟨J', hJ'⟩⟩ h
    have h : I*J = I'*J' := congrArg Subtype.val h
    have c1 : IsCoprime I J' := coprime_of_norm (by rw [hI, hJ']; exact co)
    have c2 : IsCoprime I' J := coprime_of_norm (by rw [hI', hJ]; exact co)
    have e : I = I' := by
      apply dvd_antisymm
      · exact c1.dvd_of_dvd_mul_right (h ▸ dvd_mul_right I J)
      · exact c2.dvd_of_dvd_mul_right (h ▸ dvd_mul_right I' J')
    subst e
    have := mul_left_cancel₀ (ne_bot_of_norm m0 hI) h
    subst this; rfl
  · rintro ⟨I, hI⟩
    -- the parts of `I` in `(m)` and in `(n)`
    have mem : span {((m*n : ℕ) : A)} ≤ I := by
      rw [← hI, span_singleton_le_iff_mem]; exact absNorm_mem I
    rw [Nat.cast_mul, ← span_singleton_mul_span_singleton] at mem
    obtain ⟨X, Y, hX, hY, e⟩ := exists_dvd_and_dvd_of_dvd_mul (Ideal.dvd_iff_le.mpr mem)
    have nX := map_dvd absNorm hX
    have nY := map_dvd absNorm hY
    rw [norm_natCast rk] at nX nY
    have nXY : absNorm X * absNorm Y = m*n := by rw [← map_mul, ← e, hI]
    have d1 : absNorm X ∣ m := (co.pow_left 2 |>.coprime_dvd_left nX).dvd_of_dvd_mul_right
      (nXY ▸ dvd_mul_right _ _)
    have d2 : absNorm Y ∣ n := (co.symm.pow_left 2 |>.coprime_dvd_left nY).dvd_of_dvd_mul_left
      (nXY ▸ dvd_mul_left _ _)
    have x1 := Nat.le_of_dvd (Nat.pos_of_ne_zero m0) d1
    have y1 := Nat.le_of_dvd (Nat.pos_of_ne_zero n0) d2
    have ex : absNorm X = m := by
      by_contra h
      have : absNorm X < m := by omega
      nlinarith [Nat.pos_of_ne_zero n0]
    have ey : absNorm Y = n := by
      rw [ex] at nXY; exact Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero m0) nXY
    exact ⟨(⟨X, ex⟩, ⟨Y, ey⟩), Subtype.ext e.symm⟩

/-- `a(p^k) = k+1` if `(p) = PQ`: the ideals are `P^i Q^(k-i)`. -/
lemma countSplit {p : ℕ} (hp : p.Prime) (k : ℕ) {P Q : Ideal A} (hP : P.IsPrime) (hQ : Q.IsPrime)
    (PQ : P ≠ Q) (e : span {(p : A)} = P*Q) (nP : absNorm P = p) (nQ : absNorm Q = p) :
    idealCount A (p^k) = k + 1 := by
  have P0 := ne_bot_of_norm hp.ne_zero nP
  have Q0 := ne_bot_of_norm hp.ne_zero nQ
  have pP := Ideal.prime_of_isPrime P0 hP
  have pQ := Ideal.prime_of_isPrime Q0 hQ
  let F : Fin (k+1) → {I : Ideal A // absNorm I = p^k} := fun i => ⟨P^i.val*Q^(k-i.val), by
    rw [map_mul, map_pow, map_pow, nP, nQ, ← pow_add, Nat.add_sub_cancel' (by omega)]⟩
  rw [idealCount, ← Nat.card_congr (Equiv.ofBijective F ⟨?_, ?_⟩), Nat.card_fin]
  · have ndvd : ¬ P ∣ Q := fun h => PQ (((Ideal.prime_of_isPrime P0 hP).irreducible.dvd_irreducible_iff_associated
      pQ.irreducible).mp h |> associated_iff_eq.mp)
    have aux (i j : ℕ) (x y : ℕ) (h : P^i*Q^x = P^j*Q^y) : i ≤ j := by
      have d : P^i ∣ P^j*Q^y := h ▸ dvd_mul_right _ _
      exact (pow_dvd_pow_iff P0 pP.not_isUnit).mp
        (pP.pow_dvd_of_dvd_mul_right i (fun h => ndvd (pP.dvd_of_dvd_pow h)) d)
    intro i j h
    have h := congrArg Subtype.val h
    exact Fin.ext (le_antisymm (aux _ _ _ _ h) (aux _ _ _ _ h.symm))
  · rintro ⟨I, hI⟩
    have d : I ∣ P^k*Q^k := by
      rw [← mul_pow, ← e, span_singleton_pow, Ideal.dvd_iff_le, span_singleton_le_iff_mem]
      have := absNorm_mem I
      rw [hI] at this
      exact_mod_cast this
    obtain ⟨X, Y, hX, hY, h⟩ := exists_dvd_and_dvd_of_dvd_mul d
    obtain ⟨i, -, hi⟩ := (dvd_prime_pow pP k).mp hX
    obtain ⟨j, -, hj⟩ := (dvd_prime_pow pQ k).mp hY
    rw [associated_iff_eq] at hi hj
    rw [h, hi, hj, map_mul, map_pow, map_pow, nP, nQ, ← pow_add] at hI
    have ij := Nat.pow_right_injective hp.two_le hI
    refine ⟨⟨i, by omega⟩, Subtype.ext ?_⟩
    change P^i*Q^(k-i) = I
    rw [h, hi, hj, show k - i = j by omega]

/-- The ideals of norm `p^k` are powers of `P` if `(p)` is a power of `P`. -/
lemma onlyPowers {p : ℕ} (k r : ℕ) {P : Ideal A} (hP : P.IsPrime) (P0 : P ≠ ⊥)
    (e : span {(p : A)} = P^r) {I : Ideal A} (hI : absNorm I = p^k) : ∃ i, I = P^i := by
  have d : I ∣ P^(r*k) := by
    rw [pow_mul, ← e, span_singleton_pow, Ideal.dvd_iff_le, span_singleton_le_iff_mem]
    have := absNorm_mem I
    rw [hI] at this
    exact_mod_cast this
  obtain ⟨i, -, hi⟩ := (dvd_prime_pow (Ideal.prime_of_isPrime P0 hP) _).mp d
  exact ⟨i, associated_iff_eq.mp hi⟩

/-- `a(p^k) = 1` if `(p) = P²`. -/
lemma countRamified {p : ℕ} (hp : p.Prime) (k : ℕ) {P : Ideal A} (hP : P.IsPrime)
    (e : span {(p : A)} = P^2) (nP : absNorm P = p) : idealCount A (p^k) = 1 := by
  rw [idealCount, Nat.card_eq_one_iff_unique]
  refine ⟨⟨?_⟩, ⟨⟨P^k, by rw [map_pow, nP]⟩⟩⟩
  have all (I : {I : Ideal A // absNorm I = p^k}) : I.val = P^k := by
    obtain ⟨i, hi⟩ := onlyPowers k 2 hP (ne_bot_of_norm hp.ne_zero nP) e I.2
    have := I.2
    rw [hi, map_pow, nP] at this
    rw [hi, Nat.pow_right_injective hp.two_le this]
  intro I J
  exact Subtype.ext ((all I).trans (all J).symm)

/-- `a(p^k)` is one or zero for even or odd `k` if `(p)` is prime. -/
lemma countInert [Module.Free ℤ A] [Module.Finite ℤ A] (rk : Module.finrank ℤ A = 2) {p : ℕ} (hp : p.Prime) (k : ℕ)
    (hP : (span {(p : A)}).IsPrime) : idealCount A (p^k) = if Even k then 1 else 0 := by
  have nP := norm_natCast (A := A) rk p
  have P0 := ne_bot_of_norm (pow_ne_zero 2 hp.ne_zero) nP
  have all (I : {I : Ideal A // absNorm I = p^k}) : ∃ i, I.val = span {(p : A)}^i ∧ k = 2*i := by
    obtain ⟨i, hi⟩ := onlyPowers k 1 hP P0 (pow_one _).symm I.2
    have := I.2
    rw [hi, map_pow, nP, ← pow_mul] at this
    exact ⟨i, hi, (Nat.pow_right_injective hp.two_le this).symm⟩
  rw [idealCount]
  split_ifs with h
  · obtain ⟨j, rfl⟩ := h
    rw [Nat.card_eq_one_iff_unique]
    refine ⟨⟨fun I J => ?_⟩, ⟨⟨span {(p : A)}^j, by rw [map_pow, nP, ← pow_mul]; congr 1; omega⟩⟩⟩
    obtain ⟨i, hi, e1⟩ := all I
    obtain ⟨i', hi', e2⟩ := all J
    exact Subtype.ext (by rw [hi, hi', show i = i' by omega])
  · rw [Nat.card_eq_zero]
    left
    constructor
    intro I
    obtain ⟨i, -, e⟩ := all I
    exact h ⟨i, by omega⟩

omit [IsDedekindDomain A] in
lemma chi_pow {χ : ℕ → ℤ} (h : IsSplitting A χ) (p k : ℕ) : χ (p^k) = χ p^k := by
  induction k with
  | zero => simpa using h.one
  | succ k ih => rw [pow_succ, h.mul, ih, pow_succ]

/-- `a(p^k) = 1 + χ(p) + ⋯ + χ(p)^k`. -/
lemma primePowers [Module.Free ℤ A] [Module.Finite ℤ A] (rk : Module.finrank ℤ A = 2) {χ : ℕ → ℤ} (h : IsSplitting A χ) {p : ℕ}
    (hp : p.Prime) (k : ℕ) : (idealCount A (p^k) : ℤ) = ∑ i ∈ Finset.range (k+1), χ p^i := by
  rcases cases (A := A) rk hp with ⟨P, Q, hP, hQ, ne, e, nP, nQ⟩ | hP | ⟨P, hP, e, nP⟩
  · rw [countSplit hp k hP hQ ne e nP nQ, h.split p hp ⟨P, Q, hP, hQ, ne, e⟩]
    simp
  · rw [countInert rk hp k hP, h.inert p hp hP, neg_one_geom_sum]
    by_cases ev : Even k
    · simp [ev, Nat.even_add_one]
    · simp [ev, Nat.even_add_one]
  · rw [countRamified hp k hP e nP, h.ramified p hp ⟨P, hP, e⟩, Finset.sum_range_succ']
    simp

open ArithmeticFunction in
/-- Step 2. `a(n) = ∑_{d ∣ n} χ(d)`. -/
theorem divisorSum [Module.Free ℤ A] [Module.Finite ℤ A] (rk : Module.finrank ℤ A = 2) {χ : ℕ → ℤ} (h : IsSplitting A χ) {n : ℕ}
    (hn : n ≠ 0) : (idealCount A n : ℤ) = ∑ d ∈ n.divisors, χ d := by
  let f : ArithmeticFunction ℤ := ⟨fun n => if n = 0 then 0 else (idealCount A n : ℤ), by simp⟩
  let g : ArithmeticFunction ℤ := ⟨fun n => if n = 0 then 0 else χ n, by simp⟩
  have fm : f.IsMultiplicative := by
    refine IsMultiplicative.iff_ne_zero.mpr ⟨?_, fun {m n} m0 n0 co => ?_⟩
    · change (if (1:ℕ) = 0 then (0:ℤ) else (idealCount A 1 : ℤ)) = 1
      have := primePowers rk h Nat.prime_two 0
      simpa using this
    · change (if m*n = 0 then (0:ℤ) else _) = (if m = 0 then 0 else _)*(if n = 0 then 0 else _)
      rw [ite_eq_right m0, ite_eq_right n0, ite_eq_right (mul_ne_zero m0 n0), multiplicative rk m0 n0 co]
      push_cast; rfl
  have gm : g.IsMultiplicative := by
    refine IsMultiplicative.iff_ne_zero.mpr ⟨by simp [g, h.one], fun {m n} m0 n0 _ => ?_⟩
    simp [g, m0, n0, h.mul]
  have e : f = ((zeta : ArithmeticFunction ℕ) : ArithmeticFunction ℤ)*g := by
    rw [fm.eq_iff_eq_on_prime_powers f _ (isMultiplicative_zeta.natCast.mul gm)]
    intro p k hp
    rw [coe_zeta_mul_apply, Nat.sum_divisors_prime_pow hp]
    change (if p^k = 0 then (0:ℤ) else _) = _
    rw [ite_eq_right (pow_ne_zero k hp.ne_zero), primePowers rk h hp]
    refine Finset.sum_congr rfl fun i _ => ?_
    change _ = if p^i = 0 then (0:ℤ) else _
    rw [ite_eq_right (pow_ne_zero i hp.ne_zero), chi_pow h]
  have := DFunLike.congr_fun e n
  rw [coe_zeta_mul_apply] at this
  have l : f n = idealCount A n := ite_eq_right hn
  rw [← l, this]
  refine Finset.sum_congr rfl fun d hd => ite_eq_right ?_
  exact (Nat.pos_of_mem_divisors hd).ne'
end Arche.Lessons.NumberFieldUnits.ClassNumberDivisors
