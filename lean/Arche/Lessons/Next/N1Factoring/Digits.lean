import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.RingTheory.Polynomial.Eisenstein.Criterion
import Mathlib.RingTheory.Int.Basic
import Mathlib.Tactic

/-!
# The digits of a prime number

The complex roots of the polynomial made of the digits have a distance greater than one from the
base, so a factor of positive degree has a value of absolute value greater than one there.
-/

namespace Arche.Lessons.Next.N1Factoring.Digits
open Polynomial Finset

/-- The polynomial `a_n X^n + ⋯ + a_1 X + a_0`. -/
noncomputable def poly (a : ℕ → ℕ) (n : ℕ) : ℤ[X] := ∑ i ∈ range (n + 1), C (a i : ℤ) * X ^ i

lemma poly_coeff (a : ℕ → ℕ) (n i : ℕ) :
    (poly a n).coeff i = if i ≤ n then (a i : ℤ) else 0 := by
  simp [poly, coeff_X_pow]

lemma poly_eval (a : ℕ → ℕ) (n : ℕ) (b : ℕ) :
    (poly a n).eval (b : ℤ) = ((∑ i ∈ range (n + 1), a i * b ^ i : ℕ) : ℤ) := by
  simp [poly, eval_finsetSum]

lemma poly_degree {a : ℕ → ℕ} {n : ℕ} (ha : 1 ≤ a n) : (poly a n).natDegree = n := by
  apply le_antisymm
  · rw [natDegree_le_iff_coeff_eq_zero]
    intro i hi
    rw [poly_coeff, ite_eq_right (by omega)]
  · apply le_natDegree_of_ne_zero
    rw [poly_coeff, ite_eq_left le_rfl]
    exact_mod_cast (show a n ≠ 0 by omega)

/-- The equation `f(α) = 0` divided by `α ^ n`. -/
lemma divided {a : ℕ → ℕ} {n : ℕ} {z : ℂ} (hz : z ≠ 0) (h : aeval z (poly a n) = 0) :
    ∑ k ∈ range (n + 1), (a (n - k) : ℂ) * z⁻¹ ^ k = 0 := by
  have e : aeval z (poly a n) = ∑ i ∈ range (n + 1), (a i : ℂ) * z ^ i := by
    simp [poly]
  rw [e, ← sum_range_reflect] at h
  have := congrArg (· * z⁻¹ ^ n) h
  simp only [zero_mul, sum_mul] at this
  rw [← this]
  refine sum_congr rfl fun k hk => ?_
  have kn : k ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hk)
  rw [show n + 1 - 1 - k = n - k by omega, mul_assoc]
  congr 1
  have s : z⁻¹ ^ n = z⁻¹ ^ (n - k) * z⁻¹ ^ k := by rw [← pow_add, Nat.sub_add_cancel kn]
  rw [s, ← mul_assoc, ← mul_pow, mul_inv_cancel₀ hz, one_pow, one_mul]

/-- The sum `Σ_{k ≥ 2} ρ^{-k} = 1 / (ρ (ρ - 1))`; each finite part is smaller. -/
lemma geometric {ρ : ℝ} (hρ : 1 < ρ) (N : ℕ) :
    ∑ k ∈ range N, ρ⁻¹ ^ (k + 2) < 1 / (ρ * (ρ - 1)) := by
  have p : 0 < ρ⁻¹ := by positivity
  have l : ρ⁻¹ < 1 := inv_lt_one_of_one_lt₀ hρ
  have s : HasSum (fun k : ℕ => ρ⁻¹ ^ (k + 2)) (1 / (ρ * (ρ - 1))) := by
    have g := (hasSum_geometric_of_lt_one p.le l).mul_right (ρ⁻¹ ^ 2)
    have v : (1 - ρ⁻¹)⁻¹ * ρ⁻¹ ^ 2 = 1 / (ρ * (ρ - 1)) := by
      have : ρ - 1 ≠ 0 := by linarith
      have : ρ ≠ 0 := by linarith
      field_simp
    rw [v] at g
    simpa only [pow_add] using g
  have t := s.summable.sum_le_tsum (range (N + 1)) (fun k _ => by positivity)
  rw [s.tsum_eq, sum_range_succ] at t
  have : 0 < ρ⁻¹ ^ (N + 2) := by positivity
  linarith

/-- Step 1. A root with positive real part and absolute value `ρ > 1` has `ρ (ρ - 1) < b - 1`. -/
lemma root_size {a : ℕ → ℕ} {n b : ℕ} (hn : 1 ≤ n) (hb : 3 ≤ b) (ha : ∀ i ≤ n, a i ≤ b - 1)
    (top : 1 ≤ a n) {z : ℂ} (h : aeval z (poly a n) = 0) (re : 0 < z.re) (big : 1 < ‖z‖) :
    ‖z‖ * (‖z‖ - 1) < b - 1 := by
  have hz : z ≠ 0 := by rintro rfl; simp at re
  have b1 : (0 : ℝ) < b - 1 := by
    have : (3 : ℝ) ≤ b := by exact_mod_cast hb
    linarith
  have d := divided hz h
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rw [sum_range_succ', sum_range_succ'] at d
  simp only [zero_add, pow_zero, mul_one, pow_one, Nat.sub_zero, Nat.add_sub_cancel] at d
  -- the first two terms have a real part of at least `1`
  have inv : 0 < (z⁻¹).re := by
    rw [Complex.inv_re]
    exact div_pos re (Complex.normSq_pos.mpr hz)
  have real : 1 ≤ ((a (m + 1) : ℂ) + a m * z⁻¹).re := by
    have t : (1 : ℝ) ≤ a (m + 1) := by exact_mod_cast top
    have : (0 : ℝ) ≤ a m * (z⁻¹).re := by positivity
    simp only [Complex.add_re, Complex.natCast_re, Complex.mul_re, Complex.natCast_im, zero_mul,
      sub_zero]
    linarith
  have one : 1 ≤ ‖(a (m + 1) : ℂ) + a m * z⁻¹‖ := real.trans (Complex.re_le_norm _)
  -- they are the negative of the rest
  have rest : ‖(a (m + 1) : ℂ) + a m * z⁻¹‖ =
      ‖∑ k ∈ range m, (a (m + 1 - (k + 1 + 1)) : ℂ) * z⁻¹ ^ (k + 1 + 1)‖ := by
    rw [← norm_neg]
    congr 1
    linear_combination -d
  -- the rest is bounded by the geometric series
  have le : ‖∑ k ∈ range m, (a (m + 1 - (k + 1 + 1)) : ℂ) * z⁻¹ ^ (k + 1 + 1)‖ ≤
      (b - 1) * ∑ k ∈ range m, ‖z‖⁻¹ ^ (k + 2) := by
    rw [mul_sum]
    refine (norm_sum_le _ _).trans (sum_le_sum fun k _ => ?_)
    rw [norm_mul, norm_pow, norm_inv, Complex.norm_natCast]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    have := ha (m + 1 - (k + 1 + 1)) (by omega)
    have c : a (m + 1 - (k + 1 + 1)) + 1 ≤ b := by omega
    have : ((a (m + 1 - (k + 1 + 1)) : ℝ)) + 1 ≤ b := by exact_mod_cast c
    linarith
  have lt := mul_lt_mul_of_pos_left (geometric big m) b1
  have pos : 0 < ‖z‖ * (‖z‖ - 1) := mul_pos (by linarith) (by linarith)
  rw [rest] at one
  have fin : 1 < (b - 1) * (1 / (‖z‖ * (‖z‖ - 1))) := one.trans_lt (le.trans_lt lt)
  rwa [mul_one_div, one_lt_div pos] at fin

/-- Step 2. Every complex root has a distance greater than `1` from the base. -/
lemma root_far {a : ℕ → ℕ} {n b : ℕ} (hn : 1 ≤ n) (hb : 3 ≤ b) (ha : ∀ i ≤ n, a i ≤ b - 1)
    (top : 1 ≤ a n) {z : ℂ} (h : aeval z (poly a n) = 0) : 1 < ‖(b : ℂ) - z‖ := by
  have b3 : (3 : ℝ) ≤ b := by exact_mod_cast hb
  by_cases re : 0 < z.re
  · have small : ‖z‖ < b - 1 := by
      by_cases one : ‖z‖ ≤ 1
      · linarith
      · by_contra! ge
        have s := root_size hn hb ha top h re (not_le.mp one)
        have : ((b : ℝ) - 1) * (b - 2) ≤ ‖z‖ * (‖z‖ - 1) :=
          mul_le_mul ge (by linarith) (by linarith) (by linarith)
        nlinarith
    have := norm_sub_norm_le (b : ℂ) z
    rw [Complex.norm_natCast] at this
    linarith
  · have := Complex.re_le_norm ((b : ℂ) - z)
    rw [Complex.sub_re, Complex.natCast_re] at this
    linarith

/-- A whole polynomial of positive degree whose complex roots all have a distance greater than `1`
from `b` has a value of absolute value greater than `1` at `b`: it is its leading coefficient times
the product of the `X - α`. -/
lemma value_big {g : ℤ[X]} (hg : 0 < g.natDegree) (b : ℕ)
    (far : ∀ z : ℂ, aeval z g = 0 → 1 < ‖(b : ℂ) - z‖) : 1 < |g.eval (b : ℤ)| := by
  have inj : Function.Injective (Int.castRingHom ℂ) := Int.cast_injective
  have gz : g ≠ 0 := by rintro rfl; simp at hg
  let G := g.map (Int.castRingHom ℂ)
  have Gz : G ≠ 0 := (Polynomial.map_ne_zero_iff inj).mpr gz
  have prod := (IsAlgClosed.splits G).eval_eq_prod_roots (b : ℂ)
  have lead : 1 ≤ ‖G.leadingCoeff‖ := by
    rw [leadingCoeff_map_of_injective inj, eq_intCast, Complex.norm_intCast]
    exact_mod_cast Int.one_le_abs (leadingCoeff_ne_zero.mpr gz)
  have card : G.roots ≠ 0 := by
    rw [← Multiset.card_pos, ← (IsAlgClosed.splits G).natDegree_eq_card_roots,
      natDegree_map_eq_of_injective inj]
    exact hg
  have each : ∀ z ∈ G.roots, 1 < ‖(b : ℂ) - z‖ := by
    intro z hz
    apply far
    have := (mem_roots Gz).mp hz
    rwa [IsRoot.def, eval_map, ← algebraMap_int_eq, ← aeval_def] at this
  have many : ∀ s : Multiset ℂ, (∀ z ∈ s, 1 < ‖(b : ℂ) - z‖) →
      1 ≤ ‖(s.map ((b : ℂ) - ·)).prod‖ ∧ (s ≠ 0 → 1 < ‖(s.map ((b : ℂ) - ·)).prod‖) := by
    intro s
    induction s using Multiset.induction with
    | empty => simp
    | cons z s ih =>
      intro h
      have h1 := h z (Multiset.mem_cons_self z s)
      have h2 := (ih fun w hw => h w (Multiset.mem_cons_of_mem hw)).1
      have : 1 < ‖((z ::ₘ s).map ((b : ℂ) - ·)).prod‖ := by
        rw [Multiset.map_cons, Multiset.prod_cons, norm_mul]
        nlinarith
      exact ⟨this.le, fun _ => this⟩
  have big := (many _ each).2 card
  have val : G.eval (b : ℂ) = ((g.eval (b : ℤ) : ℤ) : ℂ) := by
    simp [G]
  have total : 1 < ‖G.eval (b : ℂ)‖ := by
    rw [prod, norm_mul]
    nlinarith
  rw [val, Complex.norm_intCast] at total
  exact_mod_cast total

/-- Step 3, the constants: a constant factor of `f` that is not a unit would be `r` or `-r` and
divide the leading digit, which is smaller than `r`. -/
lemma no_constant {f g : ℤ[X]} {r b : ℕ} (pr : r.Prime) (hr : b ≤ r)
    (val : f.eval (b : ℤ) = r) (lp : 0 < f.leadingCoeff) (lb : f.leadingCoeff < b)
    (div : g ∣ f) (hg : ¬ IsUnit g) : 0 < g.natDegree := by
  by_contra d
  obtain ⟨c, rfl⟩ : ∃ c, g = C c := ⟨_, eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_not_pos d)⟩
  rw [isUnit_C, Int.isUnit_iff_natAbs_eq] at hg
  obtain ⟨h, rfl⟩ := div
  have cr : c ∣ (r : ℤ) := ⟨h.eval (b : ℤ), by rw [← val, eval_mul, eval_C]⟩
  have abs : c.natAbs = r := ((Nat.dvd_prime pr).mp (Int.natAbs_dvd_natAbs.mpr cr)).resolve_left hg
  have cl : c ∣ (C c * h).leadingCoeff := ⟨h.leadingCoeff, by rw [leadingCoeff_mul, leadingCoeff_C]⟩
  have := Int.le_of_dvd lp ((Int.natAbs_dvd).mpr cl)
  omega

/-- The theorem for a list of digits. -/
theorem irreducible {b r n : ℕ} (hb : 3 ≤ b) (hr : b ≤ r) (pr : r.Prime) {a : ℕ → ℕ}
    (ha : ∀ i ≤ n, a i ≤ b - 1) (top : 1 ≤ a n) (sum : r = ∑ i ∈ range (n + 1), a i * b ^ i) :
    Irreducible (poly a n) := by
  -- as `r ≥ b`, there are at least two digits
  have hn : 1 ≤ n := by
    by_contra h
    obtain rfl : n = 0 := by omega
    have := ha 0 le_rfl
    simp at sum
    omega
  have deg := poly_degree top
  have val : (poly a n).eval (b : ℤ) = r := by rw [poly_eval, ← sum]
  have lead : (poly a n).leadingCoeff = a n := by
    rw [leadingCoeff, deg, poly_coeff, ite_eq_left le_rfl]
  have lp : 0 < (poly a n).leadingCoeff := by rw [lead]; exact_mod_cast top
  have lb : (poly a n).leadingCoeff < b := by
    have := ha n le_rfl
    rw [lead]
    exact_mod_cast (show a n < b by omega)
  refine ⟨fun u => ?_, fun g h e => ?_⟩
  · have := natDegree_eq_zero_of_isUnit u
    omega
  by_contra! no
  have far {q : ℤ[X]} (hq : q ∣ poly a n) (z : ℂ) (hz : aeval z q = 0) : 1 < ‖(b : ℂ) - z‖ := by
    apply root_far hn hb ha top
    obtain ⟨s, hs⟩ := hq
    rw [hs, map_mul, hz, zero_mul]
  have dg : g ∣ poly a n := ⟨h, e⟩
  have dh : h ∣ poly a n := ⟨g, by rw [e, mul_comm]⟩
  have vg := value_big (no_constant pr hr val lp lb dg no.1) b (far dg)
  have vh := value_big (no_constant pr hr val lp lb dh no.2) b (far dh)
  have p : (r : ℤ) = g.eval (b : ℤ) * h.eval (b : ℤ) := by rw [← val, e, eval_mul]
  have q := congrArg Int.natAbs p
  rw [Int.natAbs_natCast, Int.natAbs_mul] at q
  rw [q] at pr
  rw [Int.abs_eq_natAbs] at vg vh
  rcases Nat.prime_mul_iff.mp pr with ⟨_, t⟩ | ⟨_, t⟩ <;> omega

/-- `X³ + 3` is irreducible, by the prime `3`. -/
lemma cube_add_three : Irreducible (X ^ 3 + 3 : ℤ[X]) := by
  have d : (X ^ 3 + 3 : ℤ[X]).natDegree = 3 := by compute_degree!
  have mon : (X ^ 3 + 3 : ℤ[X]).Monic := by monicity!
  have co (i : ℕ) : (X ^ 3 + 3 : ℤ[X]).coeff i =
      (if i = 3 then 1 else 0) + if i = 0 then 3 else 0 := by
    rw [coeff_add, coeff_X_pow, show (3 : ℤ[X]) = C 3 from (map_ofNat C 3).symm, coeff_C]
  have P : (Ideal.span {(3 : ℤ)}).IsPrime :=
    (Ideal.span_singleton_prime (by norm_num)).mpr Int.prime_three
  refine irreducible_of_eisenstein_criterion P ?_ ?_ ?_ ?_ mon.isPrimitive
  · rw [mon.leadingCoeff, Ideal.mem_span_singleton]; norm_num
  · intro i hi
    rw [degree_eq_natDegree mon.ne_zero, d] at hi
    have : i < 3 := by exact_mod_cast hi
    rw [co, ite_eq_right (by omega), Ideal.mem_span_singleton]
    split_ifs <;> norm_num
  · rw [← natDegree_pos_iff_degree_pos, d]; norm_num
  · rw [co, Ideal.span_singleton_pow, Ideal.mem_span_singleton]; norm_num

/-- ring.factoring.prime-digits.proof, with the example `2027` and the failure of the converse:
`1003 = 17 · 59` has the digits `1, 0, 0, 3` and `X³ + 3` is irreducible. -/
theorem primeDigits :
    (∀ (b r n : ℕ) (a : ℕ → ℕ), 3 ≤ b → b ≤ r → r.Prime → (∀ i ≤ n, a i ≤ b - 1) → 1 ≤ a n →
      r = ∑ i ∈ range (n + 1), a i * b ^ i →
      Irreducible (∑ i ∈ range (n + 1), C (a i : ℤ) * X ^ i : ℤ[X])) ∧
    (Nat.Prime 2027 ∧ Irreducible (2 * X ^ 3 + 2 * X + 7 : ℤ[X])) ∧
    (Irreducible (X ^ 3 + 3 : ℤ[X]) ∧ Nat.digits 10 1003 = [3, 0, 0, 1] ∧ 1003 = 17 * 59 ∧
      ¬ Nat.Prime 1003) := by
  have p : Nat.Prime 2027 := by norm_num
  refine ⟨fun b r n a hb hr pr ha top sum => irreducible hb hr pr ha top sum, ⟨p, ?_⟩,
    cube_add_three, by norm_num, by norm_num, by norm_num⟩
  let a : ℕ → ℕ := fun i => if i = 0 then 7 else if i = 1 then 2 else if i = 2 then 0 else 2
  have h := irreducible (b := 10) (n := 3) (a := a) (by norm_num) (by norm_num) p
    (by intro i _; simp only [a]; split_ifs <;> norm_num) (by simp [a])
    (by simp [a, sum_range_succ])
  have e : poly a 3 = 2 * X ^ 3 + 2 * X + 7 := by
    simp [poly, a, sum_range_succ]
    ring
  rwa [e] at h

end Arche.Lessons.Next.N1Factoring.Digits
