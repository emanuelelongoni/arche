import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Algebra.Polynomial.SpecificDegree
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.RingTheory.MvPolynomial.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic

noncomputable section
open Finset MvPolynomial
open scoped Classical
namespace Arche.Lessons.FiniteEquations.FalseCount

/-- The number of the solutions `(x, y)` of `f(x, y) = 0` in a field. -/
def N {F : Type*} [Field F] (f : MvPolynomial (Fin 2) F) : ℕ :=
  Nat.card {v : Fin 2 → F // eval v f = 0}

/-- nt.finite-equations.false-count: for each `d` there is a constant `C` such that for every prime `p`
and every `f` over `ℤ/p` of degree `d ≥ 1` the number of the solutions differs from `p` by at most
`C√p`. -/
def Claim : Prop := ∀ d : ℕ, 1 ≤ d → ∃ C : ℝ, ∀ p : ℕ, ∀ _ : Fact p.Prime,
  ∀ f : MvPolynomial (Fin 2) (ZMod p), f.totalDegree = d → |(N f : ℝ) - p| ≤ C * √p

/-- `f(x, y) = x² - ay²`. -/
def form {F : Type*} [Field F] (a : F) : MvPolynomial (Fin 2) F := X 0 ^ 2 - C a * X 1 ^ 2

section field
variable {F : Type*} [Field F]

lemma eval_form (a : F) (v : Fin 2 → F) : eval v (form a) = v 0 ^ 2 - a * v 1 ^ 2 := by
  simp [form]

lemma degree_form (a : F) : (form a).totalDegree = 2 := by
  refine le_antisymm ?_ ?_
  · refine (totalDegree_sub _ _).trans (max_le ?_ ?_)
    · rw [totalDegree_X_pow]
    · refine (totalDegree_mul _ _).trans ?_
      rw [totalDegree_C, totalDegree_X_pow]
  · have c : (form a).coeff (Finsupp.single 0 2) = 1 := by
      have ne : ¬ (Finsupp.single (0 : Fin 2) 2 = Finsupp.single 1 2) := by
        intro h
        have := DFunLike.congr_fun h 0
        simp at this
      simp [form, MvPolynomial.coeff_X_pow, MvPolynomial.coeff_C_mul, ne]
    have := le_totalDegree (p := form a) (s := Finsupp.single 0 2) (by
      rw [mem_support_iff, c]; exact one_ne_zero)
    simpa using this

/-- If `a = c²`, then `f = (x - cy)(x + cy)`. -/
lemma factors (c : F) : form (c ^ 2) = (X 0 - C c * X 1) * (X 0 + C c * X 1) := by
  rw [form, C_pow]; ring

/-- If `a` is no square, `f` cannot be factored: as a polynomial in `x` it is monic of degree `2`,
and a root `r(y)` would give the square root `r(1)` of `a`. -/
lemma irreducible_form {a : F} (h : ¬ IsSquare a) : Irreducible (form a) := by
  rw [← MulEquiv.irreducible_iff (finSuccEquiv F 1)]
  have e : finSuccEquiv F 1 (form a) =
      Polynomial.X ^ 2 - Polynomial.C (C a * X 0 ^ 2) := by
    have h1 : finSuccEquiv F 1 (X 1) = Polynomial.C (X 0) := finSuccEquiv_X_succ (n := 1) (j := 0)
    have h2 : finSuccEquiv F 1 (C a) = Polynomial.C (C a) := by
      simp [finSuccEquiv_apply]
    rw [form, map_sub, map_mul, map_pow, map_pow, finSuccEquiv_X_zero, h1, h2, map_mul, map_pow]
  rw [e]
  have deg := Polynomial.natDegree_X_pow_sub_C (n := 2) (a := (C a * X 0 ^ 2 : MvPolynomial (Fin 1) F))
  have mon := Polynomial.monic_X_pow_sub_C (C a * X 0 ^ 2 : MvPolynomial (Fin 1) F) two_ne_zero
  rw [mon.irreducible_iff_roots_eq_zero_of_degree_le_three (by rw [deg]) (by rw [deg]; norm_num)]
  refine Multiset.eq_zero_of_forall_notMem fun r hr => h ?_
  have hr := Polynomial.isRoot_of_mem_roots hr
  simp only [Polynomial.IsRoot, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X,
    Polynomial.eval_C] at hr
  have := congrArg (eval fun _ => (1 : F)) hr
  simp only [map_sub, map_pow, map_mul, eval_C, eval_X, map_zero, one_pow, mul_one] at this
  exact ⟨eval (fun _ => 1) r, by linear_combination -this⟩

/-- If `a = c²`, the solutions form the two lines `x = cy` and `x = -cy`. -/
lemma lines (c : F) (v : Fin 2 → F) :
    eval v (form (c ^ 2)) = 0 ↔ v 0 = c * v 1 ∨ v 0 = -(c * v 1) := by
  rw [eval_form, ← mul_pow, sub_eq_zero, sq_eq_sq_iff_eq_or_eq_neg]

/-- The two lines have one common point. -/
lemma common (h2 : (2 : F) ≠ 0) {c : F} (hc : c ≠ 0) (v : Fin 2 → F) :
    v 0 = c * v 1 ∧ v 0 = -(c * v 1) ↔ v = 0 := by
  constructor
  · rintro ⟨h, k⟩
    have : v 1 = 0 := by
      have : 2 * c * v 1 = 0 := by linear_combination k - h
      exact (mul_eq_zero.mp this).resolve_left (mul_ne_zero h2 hc)
    funext i
    fin_cases i
    · simpa [this] using h
    · exact this
  · rintro rfl; simp

/-- If `a` is no square, `(0, 0)` is the only solution. -/
lemma only {a : F} (h : ¬ IsSquare a) (v : Fin 2 → F) : eval v (form a) = 0 ↔ v = 0 := by
  rw [eval_form]
  constructor
  · intro e
    have y0 : v 1 = 0 := by
      by_contra y
      exact h ⟨v 0 / v 1, by field_simp; linear_combination -e⟩
    have x0 : v 0 = 0 := by simpa [y0] using e
    funext i
    fin_cases i
    · exact x0
    · exact y0
  · rintro rfl; simp

variable [Fintype F]

/-- A line `x = cy` has as many points as the field. -/
lemma line (c : F) : #{v : Fin 2 → F | v 0 = c * v 1} = Fintype.card F := by
  rw [← card_univ]
  refine card_bij' (fun v _ => v 1) (fun y _ => ![c * y, y]) (by simp) (by simp) ?_ (by simp)
  intro v hv
  funext i
  fin_cases i
  · exact (mem_filter.mp hv).2.symm
  · rfl

lemma countSquare (h2 : (2 : F) ≠ 0) {c : F} (hc : c ≠ 0) :
    N (form (c ^ 2)) = 2 * Fintype.card F - 1 := by
  rw [N, Nat.card_eq_fintype_card, Fintype.card_subtype]
  have u : (univ.filter fun v : Fin 2 → F => eval v (form (c ^ 2)) = 0) =
      (univ.filter fun v => v 0 = c * v 1) ∪ univ.filter fun v => v 0 = -c * v 1 := by
    ext v; simp only [mem_filter, mem_univ, true_and, mem_union, lines, neg_mul]
  have i : (univ.filter fun v : Fin 2 → F => v 0 = c * v 1) ∩ (univ.filter fun v => v 0 = -c * v 1) =
      {0} := by
    ext v
    simp only [mem_filter, mem_univ, true_and, mem_inter, mem_singleton, neg_mul, common h2 hc]
  have := card_union_add_card_inter (univ.filter fun v : Fin 2 → F => v 0 = c * v 1)
    (univ.filter fun v => v 0 = -c * v 1)
  rw [i, line, line, card_singleton] at this
  rw [u]
  omega

omit [Fintype F] in
lemma countNonsquare {a : F} (h : ¬ IsSquare a) : N (form a) = 1 := by
  rw [N, Nat.card_congr (Equiv.subtypeEquivRight (only h))]
  simp

end field

variable (p : ℕ) [Fact p.Prime]

lemma two (hp : p ≠ 2) : (2 : ZMod p) ≠ 0 := by
  have : (p : ℕ) ≠ 2 := hp
  intro h
  have d := (ZMod.natCast_eq_zero_iff 2 p).mp (by exact_mod_cast h)
  exact hp ((Nat.prime_dvd_prime_iff_eq Fact.out Nat.prime_two).mp d)

/-- In both cases `|N - p| = p - 1`. -/
lemma difference (hp : p ≠ 2) {a : ZMod p} (ha : a ≠ 0) : |(N (form a) : ℝ) - p| = p - 1 := by
  have one : (1 : ℝ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).one_le
  by_cases h : IsSquare a
  · obtain ⟨c, rfl⟩ := h
    rw [← sq, countSquare (two p hp) (by rintro rfl; simp at ha), ZMod.card,
      Nat.cast_sub (by have := (Fact.out : p.Prime).pos; omega), abs_of_nonneg] <;> push_cast <;> linarith
  · rw [countNonsquare h, abs_of_nonpos] <;> push_cast <;> linarith

/-- `p - 1` is larger than `C√p` for all large `p`. -/
lemma large (C : ℝ) : ∃ P : ℕ, ∀ p : ℕ, P ≤ p → C * √p < p - 1 := by
  obtain ⟨P, hP⟩ := exists_nat_ge ((|C| + 1) ^ 2 + 1)
  refine ⟨P, fun p hp => ?_⟩
  have h : (|C| + 1) ^ 2 + 1 ≤ (p : ℝ) := hP.trans (by exact_mod_cast hp)
  have s : (√(p : ℝ)) ^ 2 = p := Real.sq_sqrt (Nat.cast_nonneg p)
  have r : |C| + 1 ≤ √(p : ℝ) := Real.le_sqrt_of_sq_le (by linarith)
  have r1 : 1 < √(p : ℝ) := by
    rw [Real.lt_sqrt zero_le_one]
    nlinarith [abs_nonneg C]
  have : C * √(p : ℝ) ≤ |C| * √(p : ℝ) := mul_le_mul_of_nonneg_right (le_abs_self C) (Real.sqrt_nonneg _)
  nlinarith

/-- nt.finite-equations.false-count.witness. For an odd prime `p` and `a ≠ 0` the polynomial
`f = x² - ay²` of degree `2` is a product of two linear factors with `2p - 1` solutions, or `a` is no
square, `f` is irreducible over `ℤ/p` with one solution and becomes a product over the field with `p²`
elements. For each `C` both polynomials break the bound for every large `p`; so the claim is false. -/
theorem falseCount :
    (∀ p : ℕ, ∀ _ : Fact p.Prime, p ≠ 2 → ∀ a : ZMod p, a ≠ 0 →
      (form a).totalDegree = 2 ∧
      (∀ c, a = c ^ 2 → form a = (X 0 - C c * X 1) * (X 0 + C c * X 1) ∧
        (∀ v : Fin 2 → ZMod p, eval v (form a) = 0 ↔ v 0 = c * v 1 ∨ v 0 = -(c * v 1)) ∧
        (∀ v : Fin 2 → ZMod p, v 0 = c * v 1 ∧ v 0 = -(c * v 1) ↔ v = 0) ∧
        N (form a) = 2 * p - 1) ∧
      (¬ IsSquare a → (∀ v : Fin 2 → ZMod p, eval v (form a) = 0 ↔ v = 0) ∧ N (form a) = 1 ∧
        Irreducible (form a) ∧
        ∃ c : GaloisField p 2, map (algebraMap (ZMod p) (GaloisField p 2)) (form a) =
          (X 0 - C c * X 1) * (X 0 + C c * X 1)) ∧
      |(N (form a) : ℝ) - p| = p - 1) ∧
    (∀ K : ℝ, ∃ P : ℕ, ∀ p : ℕ, ∀ _ : Fact p.Prime, P ≤ p → p ≠ 2 → ∀ a : ZMod p, a ≠ 0 →
      K * √p < |(N (form a) : ℝ) - p|) ∧
    ¬ Claim := by
  have big (K : ℝ) : ∃ P : ℕ, ∀ p : ℕ, ∀ _ : Fact p.Prime, P ≤ p → p ≠ 2 → ∀ a : ZMod p, a ≠ 0 →
      K * √p < |(N (form a) : ℝ) - p| := by
    obtain ⟨P, hP⟩ := large K
    exact ⟨P, fun p _ h hp a ha => by rw [difference p hp ha]; exact hP p h⟩
  refine ⟨fun p _ hp a ha => ⟨degree_form a, ?_, ?_, difference p hp ha⟩, big, fun claim => ?_⟩
  · rintro c rfl
    have hc : c ≠ 0 := by rintro rfl; simp at ha
    exact ⟨factors c, lines c, common (two p hp) hc, by rw [countSquare (two p hp) hc, ZMod.card]⟩
  · intro h
    refine ⟨only h, countNonsquare h, irreducible_form h, ?_⟩
    have sq : IsSquare (algebraMap (ZMod p) (GaloisField p 2) a) := by
      have := Fintype.ofFinite (GaloisField p 2)
      have card : Fintype.card (GaloisField p 2) = p ^ 2 := by
        rw [← Nat.card_eq_fintype_card, GaloisField.card p 2 two_ne_zero]
      obtain ⟨m, hm⟩ := (Fact.out : p.Prime).eq_two_or_odd'.resolve_left hp
      have half : Fintype.card (GaloisField p 2) / 2 = (p - 1) * (m + 1) := by
        have : p ^ 2 = 2 * ((p - 1) * (m + 1)) + 1 := by rw [hm, Nat.add_sub_cancel]; ring
        rw [card, this]; omega
      rw [FiniteField.isSquare_iff (by rwa [ringChar.eq (GaloisField p 2) p])
        ((map_ne_zero _).mpr ha), half, ← map_pow, pow_mul, ZMod.pow_card_sub_one_eq_one ha,
        one_pow, map_one]
    obtain ⟨c, hc⟩ := sq
    refine ⟨c, ?_⟩
    rw [← factors, pow_two, ← hc]
    simp [form]
  · obtain ⟨K, hK⟩ := claim 2 (by norm_num)
    obtain ⟨P, hP⟩ := big K
    obtain ⟨p, hp, pp⟩ := Nat.exists_infinite_primes (P + 3)
    have : Fact p.Prime := ⟨pp⟩
    exact absurd (hK p this (form 1) (degree_form 1))
      (not_le_of_gt (hP p this (by omega) (by omega) 1 one_ne_zero))

end Arche.Lessons.FiniteEquations.FalseCount
