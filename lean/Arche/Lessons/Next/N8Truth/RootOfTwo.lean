import Arche.Lessons.Next.N8Truth.EvenOrOdd
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.Tactic

/-!
# Whole at one place only

Certificate for `x.logic.truth.root-of-two.solution`. The language, the counting rules, the sentence
"every number is even or odd" and the worlds of polynomials are those of `EvenOrOdd`.
-/

namespace Arche.Lessons.Next.N8Truth.RootOfTwo

open Arche.Lessons.First.W1Sentences Syntax Rules Lists Polynomial EvenOrOdd

universe w

/-- "There are no `x` and `y` with `y ≠ 0` and `x · x = y · y + y · y`." -/
def noRoot : Formula Count :=
  (Formula.ex 0 (.ex 1 ((Formula.eq y zero).not.and
    (.eq (mul x x) (add (mul y y) (mul y y)))))).not

theorem sentence_noRoot : IsSentence noRoot := by
  ext n
  simp only [noRoot, Formula.not, Formula.free, vars_add, vars_mul, vars_zero, x, y, Term.vars,
    Set.mem_sdiff, Set.mem_union, Set.mem_singleton_iff, Set.mem_empty_iff_false]
  tauto

theorem holds_noRoot {M : Type w} [Zero M] [One M] [Add M] [Mul M] [LT M] (v : ℕ → M) :
    noRoot.Holds (arith M) v ↔ ¬ ∃ a b : M, b ≠ 0 ∧ a * a = b * b + b * b := Iff.rfl

/-- There are no whole numbers with `a² = 2b²` and `b ≠ 0`. -/
theorem no_whole {a b : ℤ} (h : a * a = b * b + b * b) : b = 0 := by
  by_contra hb
  have hb' : (b : ℝ) ≠ 0 := Int.cast_ne_zero.2 hb
  have h' : (a : ℝ) * a = b * b + b * b := by exact_mod_cast h
  have h1 : ((a : ℝ) / b) ^ 2 = 2 := by
    field_simp
    linarith
  refine irrational_sqrt_two ⟨|(a : ℚ) / b|, ?_⟩
  rw [← h1, Real.sqrt_sq_eq_abs]
  push_cast
  rfl

theorem nat_noRoot : True' (arith ℕ) noRoot := by
  intro v
  rw [holds_noRoot]
  rintro ⟨a, b, hb, h⟩
  have h' : (a : ℤ) * a = b * b + b * b := by exact_mod_cast h
  exact hb (by exact_mod_cast no_whole h')

/-! ### Step 1: whole coefficients -/

theorem P_noRoot : True' (arith P) noRoot := by
  intro v
  rw [holds_noRoot]
  rintro ⟨p, q, hq, h⟩
  have h1 : p.1 * p.1 = C 2 * (q.1 * q.1) := by
    have e : p.1 * p.1 = q.1 * q.1 + q.1 * q.1 := congrArg (fun r : P => r.1) h
    rw [e, ← two_mul]
    rfl
  -- the leading coefficients
  have h2 := congrArg leadingCoeff h1
  simp only [leadingCoeff_mul, leadingCoeff_C] at h2
  exact hq (EvenOrOdd.ext (leadingCoeff_eq_zero.1 (no_whole (h2.trans (two_mul _)))))

/-! ### Step 2: real coefficients and a whole constant term -/

/-- The polynomials with real coefficients whose constant term is a whole number. Sums, differences and
products of such polynomials are of the same kind. -/
def wholeConstant : Subring ℝ[X] where
  carrier := {p | ∃ n : ℤ, p.coeff 0 = n}
  zero_mem' := ⟨0, by simp⟩
  one_mem' := ⟨1, by simp⟩
  add_mem' := by
    rintro p q ⟨m, hm⟩ ⟨n, hn⟩
    exact ⟨m + n, by rw [coeff_add, hm, hn, Int.cast_add]⟩
  mul_mem' := by
    rintro p q ⟨m, hm⟩ ⟨n, hn⟩
    exact ⟨m * n, by rw [mul_coeff_zero, hm, hn, Int.cast_mul]⟩
  neg_mem' := by
    rintro p ⟨m, hm⟩
    exact ⟨-m, by rw [coeff_neg, hm, Int.cast_neg]⟩

/-- `Q`: the number `0`, and the polynomials with real coefficients, whole constant term and positive
leading coefficient. -/
abbrev Q : Type := World wholeConstant

theorem Q_counts : Counts Q := world_counts fun c ⟨n, hn⟩ hc => by
  -- a constant in `Q` is a whole number
  rw [coeff_C_zero] at hn
  subst hn
  have h : 0 < n := by exact_mod_cast hc
  rcases (show n = 1 ∨ 1 < n by omega) with rfl | h
  · exact Or.inl Int.cast_one
  · exact Or.inr (by exact_mod_cast h)

/-! ### Step 3: even or odd, and the root of two -/

/-- `q = (p - r) / 2`, where `r` is `0` or `1` and `n - r` is even for the constant term `n` of `p`. -/
theorem half (p : Q) (n m : ℤ) (r : ℤ) (hn : p.1.coeff 0 = n) (hr : r = 0 ∨ r = 1)
    (hm : n = m + m + r) : ∃ q : Q, p.1 = q.1 + q.1 + C (r : ℝ) := by
  have hn' : (n : ℝ) = m + m + r := by exact_mod_cast hm
  let q : ℝ[X] := C (1 / 2) * (p.1 - C (r : ℝ))
  have h2 : p.1 = q + q + C (r : ℝ) := by
    have e : (C (1 / 2 : ℝ) + C (1 / 2) : ℝ[X]) = 1 := by rw [← C_add, ← C_1]; norm_num
    calc p.1 = 1 * (p.1 - C (r : ℝ)) + C (r : ℝ) := by ring
      _ = q + q + C (r : ℝ) := by rw [← e, add_mul]
  have h0 : q.coeff 0 = m := by
    simp only [q, coeff_C_mul, coeff_sub, coeff_C_zero, hn, hn']
    ring
  refine ⟨⟨q, ⟨m, h0⟩, ?_⟩, h2⟩
  by_cases hd : p.1.degree ≤ 0
  · -- `p` is the constant `n`, and `q` the constant `m ≥ 0`
    have hp : p.1 = C (n : ℝ) := by rw [← hn]; exact eq_C_of_degree_le_zero hd
    have hq : q = C (m : ℝ) := by
      simp only [q, hp, hn', ← C_sub, ← C_mul]
      congr 1
      ring
    have hn0 : 0 ≤ n := by
      rcases p.2.2 with h | h
      · rw [h, coeff_zero] at hn
        exact le_of_eq (by exact_mod_cast hn)
      · rw [Pos, hp, leadingCoeff_C] at h
        exact_mod_cast h.le
    rcases (show m = 0 ∨ 0 < m by omega) with rfl | h
    · exact Or.inl (by rw [hq, Int.cast_zero, C_0])
    · exact Or.inr (by rw [Pos, hq, leadingCoeff_C]; exact_mod_cast h)
  · -- `p` is no constant
    have hp : 0 < p.1.leadingCoeff := by
      rcases p.2.2 with h | h
      · exact absurd (by rw [h, degree_zero]; exact bot_le) hd
      · exact h
    refine Or.inr ?_
    have h3 : (C (r : ℝ)).degree < p.1.degree := degree_C_le.trans_lt (not_le.1 hd)
    rw [Pos, leadingCoeff_mul, leadingCoeff_C, leadingCoeff_sub_of_degree_lt h3]
    exact mul_pos (by norm_num) hp

theorem Q_evenOrOdd : True' (arith Q) evenOrOdd := by
  intro v
  rw [holds_evenOrOdd]
  intro p
  obtain ⟨n, hn⟩ := p.2.1
  rcases Int.even_or_odd' n with ⟨m, h | h⟩
  · obtain ⟨q, hq⟩ := half p n m 0 hn (Or.inl rfl) (by omega)
    exact ⟨q, Or.inl (EvenOrOdd.ext (by rw [hq, Int.cast_zero, C_0, add_zero, val_add]))⟩
  · obtain ⟨q, hq⟩ := half p n m 1 hn (Or.inr rfl) (by omega)
    exact ⟨q, Or.inr (EvenOrOdd.ext (by rw [hq, Int.cast_one, C_1, val_add, val_add, val_one]))⟩

/-- The multiples `cX` with `c > 0` lie in `Q`. -/
noncomputable def times (c : ℝ) (hc : 0 < c) : Q :=
  ⟨C c * X, ⟨0, by simp⟩, Or.inr (by rwa [Pos, leadingCoeff_mul, leadingCoeff_C, leadingCoeff_X, mul_one])⟩

theorem Q_root : times √2 (by positivity) * times √2 (by positivity) =
    times 1 one_pos * times 1 one_pos + times 1 one_pos * times 1 one_pos := by
  refine EvenOrOdd.ext ?_
  have e : (C √2 * C √2 : ℝ[X]) = 1 + 1 := by
    rw [← C_mul, Real.mul_self_sqrt (by norm_num), ← C_1, ← C_add]
    norm_num
  calc (C √2 * X) * (C √2 * X) = (C √2 * C √2) * (X * X) := by ring
    _ = (C 1 * X) * (C 1 * X) + (C 1 * X) * (C 1 * X) := by rw [e, C_1]; ring

theorem Q_not_noRoot (v : ℕ → Q) : ¬ noRoot.Holds (arith Q) v := by
  rw [holds_noRoot]
  refine not_not_intro ⟨_, _, fun h => ?_, Q_root⟩
  have h1 : (C 1 * X : ℝ[X]) = 0 := congrArg (fun q : Q => q.1) h
  rw [C_1, one_mul] at h1
  exact X_ne_zero h1

theorem model_insert {M : Type w} {S : Str Count M} {φ : Formula Count}
    (h : IsModel S countingRules) (k : True' S φ) : IsModel S (countingRules ∪ {φ}) := by
  rintro ψ (hψ | rfl)
  · exact h ψ hψ
  · exact k

/-- **x.logic.truth.root-of-two.solution.** `ε` is `evenOrOdd` and `ρ` is `noRoot`; both are sentences and
true in `ℕ`. (a) In `P` the counting rules and `ρ` are true and `ε` is false, so `ε` is not derivable from
the counting rules and `ρ`. (b) In `Q` the counting rules and `ε` are true and `ρ` is false, so `ρ` is not
derivable from the counting rules and `ε`. -/
theorem root_of_two :
    (IsSentence evenOrOdd ∧ IsSentence noRoot ∧ True' (arith ℕ) evenOrOdd ∧ True' (arith ℕ) noRoot) ∧
    (IsModel (arith P) (countingRules ∪ {noRoot}) ∧ (∀ v, ¬ evenOrOdd.Holds (arith P) v) ∧
      ¬ Derives (countingRules ∪ {noRoot}) evenOrOdd) ∧
    (IsModel (arith Q) (countingRules ∪ {evenOrOdd}) ∧ (∀ v, ¬ noRoot.Holds (arith Q) v) ∧
      ¬ Derives (countingRules ∪ {evenOrOdd}) noRoot) := by
  have hP := model_insert (model_of_counts P_counts) P_noRoot
  have hQ := model_insert (model_of_counts Q_counts) Q_evenOrOdd
  have : Nonempty P := ⟨0⟩
  have : Nonempty Q := ⟨0⟩
  exact ⟨⟨sentence_evenOrOdd, sentence_noRoot, even_or_odd.2.1.2, nat_noRoot⟩,
    ⟨hP, P_not_evenOrOdd, not_derives hP (P_not_evenOrOdd fun _ => 0)⟩,
    ⟨hQ, Q_not_noRoot, not_derives hQ (Q_not_noRoot fun _ => 0)⟩⟩

end Arche.Lessons.Next.N8Truth.RootOfTwo
