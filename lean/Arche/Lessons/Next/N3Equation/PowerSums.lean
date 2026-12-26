import Arche.Lessons.Next.N3Equation.PrimePowers
import Arche.Lessons.CharPoly.Triangular

/-! The power sums of the roots of `x³ = x + 1`, and the trace of a power of an integer matrix. -/

namespace Arche.Lessons.Next.N3Equation.PowerSums

open Polynomial

/-! ### Part (a) -/

/-- The numbers of part (a): the rule with its three first values. -/
def Q : ℕ → ℤ
  | 0 => 3
  | 1 => 0
  | 2 => 2
  | n + 3 => Q (n + 1) + Q n

section Roots
variable {α β γ : ℂ} (h : (X ^ 3 - X - 1 : ℂ[X]).roots = {α, β, γ})
include h

lemma cubic_eq : (X ^ 3 - X - 1 : ℂ[X]) = (X - C α) * (X - C β) * (X - C γ) := by
  have m : (X ^ 3 - X - 1 : ℂ[X]).Monic := by monicity!
  rw [(IsAlgClosed.splits _).eq_prod_roots_of_monic m, h]
  simp [mul_assoc]

/-- The coefficients of the product, and `x³ = x + 1` for the three roots. -/
lemma relations : α + β + γ = 0 ∧ α * β + α * γ + β * γ = -1 ∧
    α ^ 3 = α + 1 ∧ β ^ 3 = β + 1 ∧ γ ^ 3 = γ + 1 := by
  have e (x : ℂ) : x ^ 3 - x - 1 = (x - α) * (x - β) * (x - γ) := by
    simpa using congrArg (eval x) (cubic_eq h)
  have h0 := e 0
  have h1 := e 1
  have h2 := e (-1)
  refine ⟨by linear_combination (h1 + h2 - 2 * h0) / 2,
    by linear_combination -(h1 - h2) / 2, ?_, ?_, ?_⟩
  · linear_combination e α
  · linear_combination e β
  · linear_combination e γ

/-- `P(n) = αⁿ + βⁿ + γⁿ` satisfies the rule. -/
lemma power_sum (n : ℕ) : α ^ n + β ^ n + γ ^ n = Q n := by
  obtain ⟨s1, s2, ha, hb, hc⟩ := relations h
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 => norm_num [Q]
    | 1 => simpa [Q] using s1
    | 2 => simp only [Q]; push_cast; linear_combination (α + β + γ) * s1 - 2 * s2
    | n + 3 =>
      simp only [Q]
      push_cast
      rw [← ih n (by omega), ← ih (n + 1) (by omega)]
      -- multiply `α³ = α + 1` by `αⁿ`, and add the three equations
      linear_combination α ^ n * ha + β ^ n * hb + γ ^ n * hc

/-- Step 2. `P(p) ≡ P(1) = 0`. -/
lemma prime_dvd {p : ℕ} (hp : p.Prime) : (p : ℤ) ∣ Q p := by
  have m : (X ^ 3 - X - 1 : ℤ[X]).Monic := by monicity!
  obtain ⟨a, b, ha, hb, hab⟩ := PrimePowers.main (X ^ 3 - X - 1) m ![α, β, γ] (by
    simpa [Fin.univ_succ] using h) p hp
  have ea : a = Q p := by
    have := (power_sum h p).symm.trans (by simpa [Fin.sum_univ_three] using ha)
    exact_mod_cast this.symm
  have eb : b = 0 := by
    have := (relations h).1.symm.trans (by simpa [Fin.sum_univ_three] using hb)
    exact_mod_cast this.symm
  rw [ea, eb] at hab
  exact Int.modEq_zero_iff_dvd.mp hab

end Roots

/-! ### Part (c) -/

/-- The diagonal of a power of a triangular matrix. -/
lemma diag_pow {n : ℕ} {T : Matrix (Fin n) (Fin n) ℂ} (hT : T.IsUpperTriangular) (k : ℕ) :
    (T ^ k).IsUpperTriangular ∧ ∀ i, (T ^ k) i i = T i i ^ k := by
  induction k with
  | zero => exact ⟨by rw [pow_zero]; exact Matrix.blockTriangular_one, fun i => by simp⟩
  | succ k ih =>
    rw [pow_succ]
    refine ⟨ih.1.mul hT, fun i => ?_⟩
    have := congrFun (Matrix.IsUpperTriangular.diag_mul ih.1 hT) i
    rw [pow_succ, ← ih.2 i]
    exact this

/-- Similar matrices have similar powers, and the same trace. -/
lemma trace_similar {n : ℕ} (P : (Matrix (Fin n) (Fin n) ℂ)ˣ) (A : Matrix (Fin n) (Fin n) ℂ)
    (k : ℕ) : ((P⁻¹.val * A * P.val) ^ k).trace = (A ^ k).trace := by
  have e : (P⁻¹.val * A * P.val) ^ k = P⁻¹.val * A ^ k * P.val := by
    simpa using Units.conj_pow P⁻¹ A k
  rw [e, Matrix.trace_mul_comm, ← mul_assoc, P.mul_inv, one_mul]

/-- Step 3. -/
lemma trace_congruence {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ) {p : ℕ} (hp : p.Prime) :
    (A ^ p).trace ≡ A.trace [ZMOD p] := by
  let φ := Int.castRingHom ℂ
  let B : Matrix (Fin n) (Fin n) ℂ := φ.mapMatrix A
  -- over `ℂ` the matrix is similar to a triangular matrix `T`
  obtain ⟨P, hT, hchar⟩ := CharPoly.Triangular.triangular B (IsAlgClosed.splits _)
  set T := P⁻¹.val * B * P.val with hTdef
  have roots : (A.charpoly.map φ).roots = Finset.univ.val.map fun i => T i i := by
    rw [← Matrix.charpoly_map]
    change B.charpoly.roots = _
    rw [hchar, ← roots_multiset_prod_X_sub_C (Finset.univ.val.map fun i => T i i), Multiset.map_map]
    rfl
  obtain ⟨a, b, ha, hb, hab⟩ := PrimePowers.main A.charpoly A.charpoly_monic _ roots p hp
  have tr (k : ℕ) : ∑ i, T i i ^ k = ((A ^ k).trace : ℂ) := by
    calc ∑ i, T i i ^ k = (T ^ k).trace :=
          Finset.sum_congr rfl fun i _ => ((diag_pow hT k).2 i).symm
      _ = (B ^ k).trace := trace_similar P B k
      _ = _ := by
        rw [← map_pow]
        exact (AddMonoidHom.map_trace φ.toAddMonoidHom (A ^ k)).symm
  have ea : a = (A ^ p).trace := by exact_mod_cast ha.symm.trans (tr p)
  have eb : b = A.trace := by
    have := tr 1
    simp only [pow_one] at this
    exact_mod_cast hb.symm.trans this
  rwa [ea, eb] at hab

/-! ### The remark: `271441 = 521²` divides `P(271441)`

`αᵏ = a + bα + cα²` with natural numbers `a`, `b`, `c`, which are found by repeated squaring. -/

/-- The product of `a + bx + cx²` and `d + ex + fx²`, by `x³ = x + 1` and `x⁴ = x² + x`. -/
def times (u v : ℕ × ℕ × ℕ) : ℕ × ℕ × ℕ :=
  (u.1 * v.1 + (u.2.1 * v.2.2 + u.2.2 * v.2.1),
   u.1 * v.2.1 + u.2.1 * v.1 + (u.2.1 * v.2.2 + u.2.2 * v.2.1) + u.2.2 * v.2.2,
   u.1 * v.2.2 + u.2.1 * v.2.1 + u.2.2 * v.1 + u.2.2 * v.2.2)

/-- The exponent with the given binary digits, the first digit at the front. -/
def exponent (l : List Bool) : ℕ := l.foldl (fun k b => 2 * k + b.toNat) 0

/-- The coefficients of `x^k` for the exponent `k` with the given digits. -/
def coefficients (l : List Bool) : ℕ × ℕ × ℕ :=
  l.foldl (fun u b => if b then times (times u u) (0, 1, 0) else times u u) (1, 0, 0)

/-- The binary digits of `271441`. -/
def digits : List Bool :=
  [true, false, false, false, false, true, false, false, true, false, false, false, true, false,
    true, false, false, false, true]

/-- `a + bx + cx²`. -/
def value (x : ℂ) (u : ℕ × ℕ × ℕ) : ℂ := u.1 + u.2.1 * x + u.2.2 * x ^ 2

lemma value_times {x : ℂ} (hx : x ^ 3 = x + 1) (u v : ℕ × ℕ × ℕ) :
    value x (times u v) = value x u * value x v := by
  simp only [value, times]
  push_cast
  linear_combination (-((u.2.1 : ℂ) * v.2.2 + u.2.2 * v.2.1) - u.2.2 * v.2.2 * x) * hx

lemma value_coefficients {x : ℂ} (hx : x ^ 3 = x + 1) (l : List Bool) :
    value x (coefficients l) = x ^ exponent l := by
  induction l using List.reverseRecOn with
  | nil => simp [value, coefficients, exponent]
  | append_singleton l b ih =>
    simp only [coefficients, exponent, List.foldl_append, List.foldl_cons, List.foldl_nil]
      at ih ⊢
    cases b
    · simp only [Bool.false_eq_true, ite_false, value_times hx, ih, Bool.toNat_false]
      ring
    · simp only [ite_true, value_times hx, ih, Bool.toNat_true]
      simp only [value]
      push_cast
      ring

lemma exponent_digits : exponent digits = 271441 := by decide +kernel

lemma divides_digits :
    271441 ∣ 3 * (coefficients digits).1 + 2 * (coefficients digits).2.2 := by decide +kernel

lemma converse_false {α β γ : ℂ} (h : (X ^ 3 - X - 1 : ℂ[X]).roots = {α, β, γ}) :
    (271441 : ℤ) ∣ Q 271441 := by
  obtain ⟨-, -, ha, hb, hc⟩ := relations h
  have p1 := power_sum h 1
  have p2 := power_sum h 2
  have key : ((Q (exponent digits) : ℤ) : ℂ) =
      ((3 * (coefficients digits).1 + 2 * (coefficients digits).2.2 : ℕ) : ℂ) := by
    rw [← power_sum h, ← value_coefficients ha, ← value_coefficients hb, ← value_coefficients hc]
    generalize coefficients digits = u
    simp only [value]
    simp only [Q, pow_one] at p1 p2
    push_cast at p1 p2 ⊢
    linear_combination (u.2.1 : ℂ) * p1 + (u.2.2 : ℂ) * p2
  have key' : Q (exponent digits) =
      ((3 * (coefficients digits).1 + 2 * (coefficients digits).2.2 : ℕ) : ℤ) := by
    exact_mod_cast key
  rw [exponent_digits] at key'
  rw [key']
  exact_mod_cast divides_digits

/-- Certifies `x.fld.equation.power-sums.solution`. The numbers `α`, `β`, `γ` are the complex roots
of `x³ = x + 1`, each written as often as it occurs, and `P(n) = αⁿ + βⁿ + γⁿ`. The last part of the
first half is the remark on the converse of (b). -/
theorem main :
    (∀ α β γ : ℂ, (X ^ 3 - X - 1 : ℂ[X]).roots = {α, β, γ} →
      ∀ P : ℕ → ℂ, (∀ n, P n = α ^ n + β ^ n + γ ^ n) →
      -- (a)
      (P 0 = 3 ∧ P 1 = 0 ∧ P 2 = 2 ∧ (∀ n, P (n + 3) = P (n + 1) + P n) ∧
        (List.range 14).map P = [3, 0, 2, 3, 2, 5, 5, 7, 10, 12, 17, 22, 29, 39]) ∧
      -- (b)
      (∀ p : ℕ, p.Prime → ∃ m : ℤ, P p = p * m) ∧
      -- the remark
      (271441 = 521 ^ 2 ∧ ¬ Nat.Prime 271441 ∧ ∃ m : ℤ, P 271441 = 271441 * m)) ∧
    -- (c)
    ∀ (n : ℕ) (A : Matrix (Fin n) (Fin n) ℤ) (p : ℕ), p.Prime →
      (A ^ p).trace ≡ A.trace [ZMOD p] := by
  refine ⟨fun α β γ h P hP => ?_, fun n A p hp => trace_congruence A hp⟩
  have e (n : ℕ) : P n = Q n := (hP n).trans (power_sum h n)
  refine ⟨⟨by simp [e, Q], by simp [e, Q], by simp [e, Q], fun n => by simp [e, Q], ?_⟩, ?_, ?_⟩
  · simp only [List.range_succ, List.range_zero, List.nil_append, List.map_cons,
      List.map_nil, List.cons_append, e, Q]
    norm_num
  · intro p hp
    obtain ⟨m, hm⟩ := prime_dvd h hp
    exact ⟨m, by rw [e, hm]; push_cast; rfl⟩
  · refine ⟨by norm_num, by norm_num, ?_⟩
    obtain ⟨m, hm⟩ := converse_false h
    exact ⟨m, by rw [e, hm]; push_cast; rfl⟩

end Arche.Lessons.Next.N3Equation.PowerSums
