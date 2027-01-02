import Arche.Lessons.Next.N1Factoring.OddSquares
import Arche.Lessons.Next.N1Factoring.Patterns
import Mathlib.Tactic

set_option autoImplicit false

namespace Arche.Drills.Items.TwoWitnesses

/-!
Certificates for the drills of
`library/drills/dev.ring.factoring.degree-patterns.two-witnesses.yaml`.

`red p f` is the integer polynomial `f` with its coefficients taken modulo `p`, and `rat f` is `f`
with its coefficients read as rational numbers. A factor of `f` with rational coefficients is a
polynomial `g` over `ℚ` with `g ∣ rat f`. The first theorem says that `Irreducible` means over a
field what the drills say.
-/

open Polynomial
open Arche.Lessons.Next.N1Factoring
open Arche.Lessons.Next.N1Factoring.Patterns (red rat S)

/-! ### Irreducible polynomials -/

/-- Over a field, irreducible means: of positive degree and not a product of two polynomials of
positive degree. -/
theorem irreducible_iff {K : Type*} [Field K] (f : K[X]) :
    Irreducible f ↔ 0 < f.natDegree ∧
      ¬ ∃ g h : K[X], 0 < g.natDegree ∧ 0 < h.natDegree ∧ f = g * h := by
  constructor
  · intro hf
    refine ⟨hf.natDegree_pos, ?_⟩
    rintro ⟨g, h, hg, hh, rfl⟩
    rcases hf.isUnit_or_isUnit rfl with hu | hu
    · exact hg.ne' (natDegree_eq_zero_of_isUnit hu)
    · exact hh.ne' (natDegree_eq_zero_of_isUnit hu)
  · rintro ⟨hd, hn⟩
    have h0 : f ≠ 0 := by
      rintro rfl
      simp at hd
    have unit {t : K[X]} (t0 : t ≠ 0) (ht : t.natDegree = 0) : IsUnit t :=
      isUnit_iff_degree_eq_zero.2 (by rw [degree_eq_natDegree t0, ht]; rfl)
    refine ⟨fun hu => hd.ne' (natDegree_eq_zero_of_isUnit hu), fun {g h} e => ?_⟩
    have hg0 : g ≠ 0 := by
      rintro rfl
      exact h0 (by rw [e, zero_mul])
    have hh0 : h ≠ 0 := by
      rintro rfl
      exact h0 (by rw [e, mul_zero])
    by_contra hu
    rw [not_or] at hu
    exact hn ⟨g, h, Nat.pos_of_ne_zero fun h1 => hu.1 (unit hg0 h1),
      Nat.pos_of_ne_zero fun h1 => hu.2 (unit hh0 h1), e⟩

/-- A polynomial of degree `2` or `3` without a root in the field is irreducible. -/
theorem irreducible_of_no_root {K : Type*} [Field K] {f : K[X]}
    (hd : f.natDegree = 2 ∨ f.natDegree = 3) (hr : ∀ x : K, f.eval x ≠ 0) : Irreducible f :=
  irreducible_of_degree_le_three_of_not_isRoot (by rw [Finset.mem_Icc]; omega) hr

/-- A polynomial of degree `4` with leading coefficient `1` is irreducible if it has no root and is
not a product `(X ^ 2 + u X + v) (X ^ 2 + (a - u) X + (b - v - u (a - u)))`. -/
theorem quartic_irreducible {K : Type*} [Field K] (a b c d : K)
    (hr : ∀ x : K, x ^ 4 + a * x ^ 3 + b * x ^ 2 + c * x + d ≠ 0)
    (hq : ∀ u v : K, u * (b - v - u * (a - u)) + (a - u) * v = c →
      v * (b - v - u * (a - u)) ≠ d) :
    Irreducible (X ^ 4 + C a * X ^ 3 + C b * X ^ 2 + C c * X + C d) := by
  have hm : (X ^ 4 + C a * X ^ 3 + C b * X ^ 2 + C c * X + C d : K[X]).Monic := by monicity!
  have hd : (X ^ 4 + C a * X ^ 3 + C b * X ^ 2 + C c * X + C d : K[X]).natDegree = 4 := by
    compute_degree!
  refine Quartic.irreducible_of_not_factors hm (by omega) fun hf => ?_
  rcases Quartic.cases_four hm hd hf with ⟨r, h⟩ | ⟨g, k, hg, hk, dg, dk, e⟩
  · exact hr r (by simpa using h)
  · have eg := Quartic.monic_two hg dg
    have ek := Quartic.monic_two hk dk
    generalize g.coeff 1 = u at eg
    generalize g.coeff 0 = v at eg
    generalize k.coeff 1 = u' at ek
    generalize k.coeff 0 = w at ek
    have e' : (X ^ 4 + C a * X ^ 3 + C b * X ^ 2 + C c * X + C d : K[X]) =
        X ^ 4 + C (u + u') * X ^ 3 + C (v + w + u * u') * X ^ 2 + C (u * w + u' * v) * X
          + C (v * w) := by
      rw [e, eg, ek]
      simp only [map_add, map_mul]
      ring
    have c3 := congrArg (fun k : K[X] => k.coeff 3) e'
    have c2 := congrArg (fun k : K[X] => k.coeff 2) e'
    have c1 := congrArg (fun k : K[X] => k.coeff 1) e'
    have c0 := congrArg (fun k : K[X] => k.coeff 0) e'
    simp only [coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C] at c3 c2 c1 c0
    norm_num at c3 c2 c1 c0
    have hu : u' = a - u := by linear_combination -c3
    subst hu
    have hw : w = b - v - u * (a - u) := by linear_combination -c2
    subst hw
    exact hq u v c1.symm c0.symm

/-! ### Degree patterns -/

/-- Modulo `p`, the polynomial `f` is, up to a constant, a product of irreducible polynomials whose
degrees are the numbers in the list `D`, each as often as it stands there. -/
def Pattern (p : ℕ) (f : ℤ[X]) (D : Multiset ℕ) : Prop :=
  ∃ F : Multiset (ZMod p)[X], (∀ g ∈ F, Irreducible g) ∧ Associated F.prod (red p f) ∧
    F.map natDegree = D

/-- The sums of some of the numbers in `D`, the empty sum `0` included. -/
def sums (D : Multiset ℕ) : Finset ℕ := (D.powerset.map Multiset.sum).toFinset

theorem mem_sums {D : Multiset ℕ} {d : ℕ} : d ∈ sums D ↔ ∃ t ≤ D, t.sum = d := by
  simp [sums]

/-- A divisor of a product of irreducible polynomials is, up to a constant, a product of some of
them. -/
theorem divisor_of_prod {K : Type*} [Field K] (F : Multiset K[X]) :
    (∀ q ∈ F, Irreducible q) → ∀ g : K[X], g ∣ F.prod → ∃ t ≤ F, Associated g t.prod := by
  induction F using Multiset.induction_on with
  | empty =>
    intro _ g hg
    exact ⟨0, le_rfl, by simpa [associated_one_iff_isUnit, isUnit_iff_dvd_one] using hg⟩
  | cons q F ih =>
    intro hF g hg
    obtain ⟨k, e⟩ := hg
    have hq := hF q (Multiset.mem_cons_self q F)
    have ih' := ih fun r hr => hF r (Multiset.mem_cons_of_mem hr)
    rw [Multiset.prod_cons] at e
    rcases hq.prime.dvd_or_dvd (Dvd.intro _ e) with ⟨g', rfl⟩ | ⟨k', rfl⟩
    · obtain ⟨t, ht, ha⟩ := ih' g' ⟨k, mul_left_cancel₀ hq.ne_zero (by rw [e, mul_assoc])⟩
      exact ⟨q ::ₘ t, Multiset.cons_le_cons q ht, by
        rw [Multiset.prod_cons]
        exact ha.mul_left q⟩
    · obtain ⟨t, ht, ha⟩ := ih' g ⟨k', mul_left_cancel₀ hq.ne_zero (by rw [e]; ring)⟩
      exact ⟨t, ht.trans (Multiset.le_cons_self F q), ha⟩

/-- The degree of a factor with rational coefficients is a sum of some of the degrees of the
irreducible factors modulo `p`, if `p` does not divide the leading coefficient. -/
theorem degree_mem_sums {p : ℕ} [Fact p.Prime] {f : ℤ[X]} (hf : f ≠ 0)
    (hp : ¬ (p : ℤ) ∣ f.leadingCoeff) {D : Multiset ℕ} (h : Pattern p f D) {g : ℚ[X]}
    (hg : g ∣ rat f) : g.natDegree ∈ sums D := by
  obtain ⟨F, hF, ha, rfl⟩ := h
  obtain ⟨k, hk, hd⟩ := Patterns.degree_mem hf hg hp
  obtain ⟨t, ht, hkt⟩ := divisor_of_prod F hF k (hk.trans ha.symm.dvd)
  refine mem_sums.2 ⟨t.map natDegree, Multiset.map_le_map ht, ?_⟩
  rw [← hd, natDegree_eq_of_degree_eq (degree_eq_degree_of_associated hkt),
    natDegree_multiset_prod _ fun h0 => (hF 0 (Multiset.mem_of_le ht h0)).ne_zero rfl]

/-- A prime does not divide the leading coefficient `1`. -/
theorem not_dvd_lead {p : ℕ} (hp : p.Prime) {f : ℤ[X]} (hf : f.Monic) :
    ¬ (p : ℤ) ∣ f.leadingCoeff := by
  rw [hf.leadingCoeff]
  exact fun h => hp.one_lt.ne' (by exact_mod_cast Int.eq_one_of_dvd_one (by positivity) h)

/-- If the sums at `p` and at `q` have only `0` and the degree in common, the polynomial is
irreducible over the rational numbers. The case `p = q` is allowed. -/
theorem irreducible_of_two {p q : ℕ} (hp : p.Prime) (hq : q.Prime) {f : ℤ[X]} (hf : f.Monic)
    {D E : Multiset ℕ} (hD : Pattern p f D) (hE : Pattern q f E) (hn : 0 < f.natDegree)
    (h : ∀ d ∈ sums D, d ∈ sums E → d = 0 ∨ d = f.natDegree) : Irreducible (rat f) := by
  have : Fact p.Prime := ⟨hp⟩
  have : Fact q.Prime := ⟨hq⟩
  have hd : (rat f).natDegree = f.natDegree := hf.natDegree_map _
  rw [irreducible_iff, hd]
  refine ⟨hn, ?_⟩
  rintro ⟨g, k, hg, hk, e⟩
  have hs : g.natDegree + k.natDegree = f.natDegree := by
    rw [← natDegree_mul (by rintro rfl; simp at hg) (by rintro rfl; simp at hk), ← e, hd]
  have := h _ (degree_mem_sums hf.ne_zero (not_dvd_lead hp hf) hD ⟨k, e⟩)
    (degree_mem_sums hf.ne_zero (not_dvd_lead hq hf) hE ⟨k, e⟩)
  omega

/-- The degree is the sum of the numbers in the pattern. -/
theorem Pattern.sum_eq {p : ℕ} [Fact p.Prime] {f : ℤ[X]} (hf : f.Monic) {D : Multiset ℕ}
    (h : Pattern p f D) : f.natDegree = D.sum := by
  obtain ⟨F, hF, ha, rfl⟩ := h
  rw [← natDegree_multiset_prod _ fun h0 => (hF 0 h0).ne_zero rfl,
    natDegree_eq_of_degree_eq (degree_eq_degree_of_associated ha), hf.natDegree_map]

/-- Two irreducible factors. -/
theorem pattern_two {p : ℕ} {f : ℤ[X]} {a b : (ZMod p)[X]} {m n : ℕ} (ha : Irreducible a)
    (hb : Irreducible b) (da : a.natDegree = m) (db : b.natDegree = n) (e : red p f = a * b) :
    Pattern p f {m, n} :=
  ⟨{a, b}, by simp [ha, hb], by simp [e], by simp [da, db]⟩

/-- Three irreducible factors. -/
theorem pattern_three {p : ℕ} {f : ℤ[X]} {a b c : (ZMod p)[X]} {m n k : ℕ} (ha : Irreducible a)
    (hb : Irreducible b) (hc : Irreducible c) (da : a.natDegree = m) (db : b.natDegree = n)
    (dc : c.natDegree = k) (e : red p f = a * b * c) : Pattern p f {m, n, k} :=
  ⟨{a, b, c}, by simp [ha, hb, hc], by simp [e, mul_assoc], by simp [da, db, dc]⟩

instance : Fact (Nat.Prime 2) := ⟨by norm_num⟩
instance : Fact (Nat.Prime 3) := ⟨by norm_num⟩
instance : Fact (Nat.Prime 5) := ⟨by norm_num⟩
instance : Fact (Nat.Prime 7) := ⟨by norm_num⟩

/-- A number that is `0` in the field is `0` as a constant polynomial. -/
theorem const_zero {p : ℕ} (n : ℕ) (h : (n : ZMod p) = 0) : (n : (ZMod p)[X]) = 0 := by
  rw [← C_eq_natCast, h, C_0]

/-- Shows that a given polynomial of degree `2` or `3` over a small field is irreducible, by trying
all elements as roots. -/
macro "small_irreducible" : tactic =>
  `(tactic| (
    refine irreducible_of_no_root ?_ ?_
    · first
        | exact Or.inl (by compute_degree!)
        | exact Or.inr (by compute_degree!)
    · intro x
      simp only [eval_add, eval_sub, eval_mul, eval_pow, eval_X, eval_one, eval_ofNat]
      revert x
      decide))

/-! ### What each prime allows -/

/-- `allowed-degrees`: a factor with rational coefficients of a polynomial as in the drill has degree
`0`, `2`, `3` or `5`. One polynomial with the pattern `2, 3` modulo `7`, namely
`(X ^ 2 + 1) (X ^ 3 - 2)`, has factors of all four degrees. So among the options exactly these four
degrees are possible. -/
theorem allowed_degrees :
    (∀ f : ℤ[X], f.Monic → f.natDegree = 5 → Pattern 7 f {2, 3} →
      ∀ g : ℚ[X], g ∣ rat f → g.natDegree = 0 ∨ g.natDegree = 2 ∨ g.natDegree = 3 ∨
        g.natDegree = 5) ∧
    (∃ f : ℤ[X], f.Monic ∧ f.natDegree = 5 ∧ Pattern 7 f {2, 3} ∧
      ∀ d ∈ ({0, 2, 3, 5} : Finset ℕ), ∃ g : ℚ[X], g ∣ rat f ∧ g.natDegree = d) ∧
    (∀ d ∈ ({0, 1, 2, 3, 4, 5} : Finset ℕ),
      (∃ f : ℤ[X], f.Monic ∧ f.natDegree = 5 ∧ Pattern 7 f {2, 3} ∧
        ∃ g : ℚ[X], g ∣ rat f ∧ g.natDegree = d) ↔ d = 0 ∨ d = 2 ∨ d = 3 ∨ d = 5) := by
  have A : ∀ f : ℤ[X], f.Monic → f.natDegree = 5 → Pattern 7 f {2, 3} →
      ∀ g : ℚ[X], g ∣ rat f → g.natDegree = 0 ∨ g.natDegree = 2 ∨ g.natDegree = 3 ∨
        g.natDegree = 5 := by
    intro f hf _ hP g hg
    have h := degree_mem_sums hf.ne_zero (not_dvd_lead (by norm_num) hf) hP hg
    rw [show sums {2, 3} = {0, 2, 3, 5} by decide] at h
    simpa using h
  have B : ∃ f : ℤ[X], f.Monic ∧ f.natDegree = 5 ∧ Pattern 7 f {2, 3} ∧
      ∀ d ∈ ({0, 2, 3, 5} : Finset ℕ), ∃ g : ℚ[X], g ∣ rat f ∧ g.natDegree = d := by
    have hd : ((X ^ 2 + 1) * (X ^ 3 - 2) : ℤ[X]).natDegree = 5 := by compute_degree!
    have hm : ((X ^ 2 + 1) * (X ^ 3 - 2) : ℤ[X]).Monic := by monicity!
    have e : rat ((X ^ 2 + 1) * (X ^ 3 - 2)) = (X ^ 2 + 1) * (X ^ 3 - 2) := by simp [rat]
    refine ⟨(X ^ 2 + 1) * (X ^ 3 - 2), hm, hd,
      pattern_two (a := X ^ 2 + 1) (b := X ^ 3 - 2) (by small_irreducible) (by small_irreducible)
        (by compute_degree!) (by compute_degree!) (by simp [red]), ?_⟩
    intro d hd'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hd'
    rcases hd' with rfl | rfl | rfl | rfl
    · exact ⟨1, one_dvd _, natDegree_one⟩
    · exact ⟨X ^ 2 + 1, by rw [e]; exact dvd_mul_right _ _, by compute_degree!⟩
    · exact ⟨X ^ 3 - 2, by rw [e]; exact dvd_mul_left _ _, by compute_degree!⟩
    · exact ⟨_, dvd_rfl, by rw [rat, hm.natDegree_map, hd]⟩
  refine ⟨A, B, fun d _ => ⟨?_, fun h => ?_⟩⟩
  · rintro ⟨f, hf, h5, hP, g, hg, rfl⟩
    exact A f hf h5 hP g hg
  · obtain ⟨f, hf, h5, hP, h'⟩ := B
    exact ⟨f, hf, h5, hP, h' d (by simpa using h)⟩

/-- The patterns `D` modulo one prime and `E` modulo another prove irreducibility: every polynomial
with integer coefficients and leading coefficient `1` that has them is irreducible over the rational
numbers. -/
def Prove (D E : Multiset ℕ) : Prop :=
  ∀ f : ℤ[X], f.Monic → ∀ p q : ℕ, p.Prime → q.Prime → p ≠ q → Pattern p f D → Pattern q f E →
    Irreducible (rat f)

/-- The patterns `D` and `E` occur together, for a polynomial with integer coefficients and leading
coefficient `1` and two different primes. -/
def Occur (D E : Multiset ℕ) : Prop :=
  ∃ f : ℤ[X], f.Monic ∧ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ Pattern p f D ∧ Pattern q f E

/-- `which-prove`: the first, the third and the last case prove irreducibility, and these cases do
occur. The second and the fourth do not: `X (X ^ 3 - 2)` has the degrees `1, 3` modulo `7` and
`1, 1, 2` modulo `5`, and `(X ^ 2 + 1) (X ^ 2 + 2)` has `2, 2` modulo `7` and `1, 1, 2` modulo `3`.
Also the sums that the explanation names. -/
theorem which_prove :
    (Prove {1, 3} {2, 2} ∧ ¬ Prove {1, 3} {1, 1, 2} ∧
      (∀ f : ℤ[X], f.Monic → ∀ p : ℕ, p.Prime → Pattern p f {4} → Irreducible (rat f)) ∧
      ¬ Prove {2, 2} {1, 1, 2} ∧ Prove {2, 3} {1, 4}) ∧
    (Occur {1, 3} {2, 2} ∧ Occur {2, 3} {1, 4} ∧
      ∃ f : ℤ[X], f.Monic ∧ ∃ p : ℕ, p.Prime ∧ Pattern p f {4}) ∧
    (sums {1, 3} = {0, 1, 3, 4} ∧ sums {2, 2} = {0, 2, 4} ∧ 1 ∈ sums {1, 1, 2} ∧
      2 ∈ sums {1, 1, 2} ∧ sums {4} = {0, 4} ∧ sums {2, 3} = {0, 2, 3, 5} ∧
      sums {1, 4} = {0, 1, 4, 5}) := by
  have q3 : Irreducible (X ^ 4 + X + 2 : (ZMod 3)[X]) := by
    have := quartic_irreducible (0 : ZMod 3) 0 1 2 (by decide) (by decide)
    simpa [C_ofNat] using this
  have q2 : Irreducible (X ^ 4 + X + 1 : (ZMod 2)[X]) := by
    have := quartic_irreducible (0 : ZMod 2) 0 1 1 (by decide) (by decide)
    simpa using this
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide⟩
  · intro f hf p q hp hq _ hD hE
    have : Fact p.Prime := ⟨hp⟩
    have hn : f.natDegree = 4 := hD.sum_eq hf
    exact irreducible_of_two hp hq hf hD hE (by omega) (by rw [hn]; decide)
  · intro h
    refine ((irreducible_iff _).1 (h (X * (X ^ 3 - 2)) (by monicity!) 7 5 (by norm_num) (by norm_num)
      (by norm_num)
      (pattern_two (a := X) (b := X ^ 3 - 2) irreducible_X (by small_irreducible) natDegree_X
        (by compute_degree!) (by simp [red]))
      (pattern_three (a := X) (b := X - C 3) (c := X ^ 2 + 3 * X + 4) irreducible_X
        (irreducible_X_sub_C 3) (by small_irreducible) natDegree_X (natDegree_X_sub_C 3)
        (by compute_degree!) ?_))).2 ⟨X, X ^ 3 - 2, by simp, ?_, by simp [rat]⟩
    · have h5 := const_zero (p := 5) 5 (by decide)
      push_cast at h5
      simp only [red, Polynomial.map_mul, Polynomial.map_sub, Polynomial.map_pow, map_X,
        Polynomial.map_ofNat, C_ofNat]
      linear_combination (X ^ 2 + 2 * X) * h5
    · rw [show (X ^ 3 - 2 : ℚ[X]).natDegree = 3 by compute_degree!]
      norm_num
  · intro f hf p hp hD
    have : Fact p.Prime := ⟨hp⟩
    have hn : f.natDegree = 4 := hD.sum_eq hf
    exact irreducible_of_two hp hp hf hD hD (by omega) (by rw [hn]; decide)
  · intro h
    refine ((irreducible_iff _).1 (h ((X ^ 2 + 1) * (X ^ 2 + 2)) (by monicity!) 7 3 (by norm_num)
      (by norm_num) (by norm_num)
      (pattern_two (a := X ^ 2 + 1) (b := X ^ 2 + 2) (by small_irreducible) (by small_irreducible)
        (by compute_degree!) (by compute_degree!) (by simp [red]))
      (pattern_three (a := X - C 1) (b := X - C 2) (c := X ^ 2 + 1)
        (irreducible_X_sub_C 1) (irreducible_X_sub_C 2) (by small_irreducible)
        (natDegree_X_sub_C 1) (natDegree_X_sub_C 2)
        (by compute_degree!) ?_))).2 ⟨X ^ 2 + 1, X ^ 2 + 2, ?_, ?_, by simp [rat]⟩
    · have h3 := const_zero (p := 3) 3 (by decide)
      push_cast at h3
      simp only [red, Polynomial.map_mul, Polynomial.map_add, Polynomial.map_pow, map_X,
        Polynomial.map_ofNat, Polynomial.map_one, C_ofNat, C_1]
      linear_combination X * (X ^ 2 + 1) * h3
    · rw [show (X ^ 2 + 1 : ℚ[X]).natDegree = 2 by compute_degree!]
      norm_num
    · rw [show (X ^ 2 + 2 : ℚ[X]).natDegree = 2 by compute_degree!]
      norm_num
  · intro f hf p q hp hq _ hD hE
    have : Fact p.Prime := ⟨hp⟩
    have hn : f.natDegree = 5 := hD.sum_eq hf
    exact irreducible_of_two hp hq hf hD hE (by omega) (by rw [hn]; decide)
  · refine ⟨Patterns.ex, Patterns.ex_lead, 2, 3, by norm_num, by norm_num, by norm_num,
      pattern_two irreducible_X Patterns.cubic_irreducible natDegree_X (by compute_degree!)
        Patterns.ex_two,
      pattern_two Patterns.quadratic_irreducible Patterns.quadratic_irreducible'
        (by compute_degree!) (by compute_degree!) Patterns.ex_three⟩
  · refine ⟨X ^ 5 + 3 * X ^ 4 + 4 * X ^ 2 + 2 * X + 3, by monicity!, 2, 3, by norm_num,
      by norm_num, by norm_num,
      pattern_two (a := X ^ 2 + X + 1) (b := X ^ 3 + X + 1) (by small_irreducible)
        (by small_irreducible) (by compute_degree!) (by compute_degree!) ?_,
      pattern_two (a := X) (b := X ^ 4 + X + 2) irreducible_X q3 natDegree_X
        (by compute_degree!) ?_⟩
    · have h2 := const_zero (p := 2) 2 (by decide)
      push_cast at h2
      simp only [red, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, map_X,
        Polynomial.map_ofNat]
      linear_combination (X ^ 4 - X ^ 3 + X ^ 2 + 1) * h2
    · have h3 := const_zero (p := 3) 3 (by decide)
      push_cast at h3
      simp only [red, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, map_X,
        Polynomial.map_ofNat]
      linear_combination (X ^ 4 + X ^ 2 + 1) * h3
  · refine ⟨X ^ 4 + X + 1, by monicity!, 2, by norm_num, {X ^ 4 + X + 1}, by simpa using q2,
      by simp [red], ?_⟩
    rw [Multiset.map_singleton]
    congr 1
    compute_degree!

/-- `which-primes-count`: for `f = 6 X ^ 3 + X + 5` and each of the four primes, every factor of `f`
with integer coefficients keeps its degree modulo `p` exactly if `p` is `5` or `7`. Modulo `2` and
`3` already `f`, a factor of itself, drops to degree `1`. The rule holds for every polynomial with
integer coefficients: a prime that does not divide the leading coefficient of `f` does not divide
that of a factor, and the factor keeps its degree. -/
theorem which_primes_count :
    (∀ p ∈ ({2, 3, 5, 7} : Finset ℕ),
      (∀ g : ℤ[X], g ∣ 6 * X ^ 3 + X + 5 → (red p g).natDegree = g.natDegree) ↔
        p = 5 ∨ p = 7) ∧
    ((6 * X ^ 3 + X + 5 : ℤ[X]).natDegree = 3 ∧ (6 * X ^ 3 + X + 5 : ℤ[X]).leadingCoeff = 6 ∧
      (red 2 (6 * X ^ 3 + X + 5)).natDegree = 1 ∧ (red 3 (6 * X ^ 3 + X + 5)).natDegree = 1) ∧
    ∀ f g : ℤ[X], g ∣ f → ∀ p : ℕ, ¬ (p : ℤ) ∣ f.leadingCoeff →
      ¬ (p : ℤ) ∣ g.leadingCoeff ∧ (red p g).natDegree = g.natDegree := by
  have R : ∀ f g : ℤ[X], g ∣ f → ∀ p : ℕ, ¬ (p : ℤ) ∣ f.leadingCoeff →
      ¬ (p : ℤ) ∣ g.leadingCoeff ∧ (red p g).natDegree = g.natDegree := by
    rintro _ g ⟨k, rfl⟩ p hp
    have hg : ¬ (p : ℤ) ∣ g.leadingCoeff := fun h => hp (by
      rw [leadingCoeff_mul]
      exact h.mul_right _)
    refine ⟨hg, natDegree_map_of_leadingCoeff_ne_zero _ fun h0 => hg ?_⟩
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).1 (by simpa using h0)
  have hd : (6 * X ^ 3 + X + 5 : ℤ[X]).natDegree = 3 := by compute_degree!
  have hl : (6 * X ^ 3 + X + 5 : ℤ[X]).leadingCoeff = 6 := by
    rw [leadingCoeff, hd]
    simp [coeff_X, coeff_ofNat_mul]
  have h2 : (red 2 (6 * X ^ 3 + X + 5)).natDegree = 1 := by
    have e : red 2 (6 * X ^ 3 + X + 5) = X + 1 := by
      have h2 := const_zero (p := 2) 2 (by decide)
      push_cast at h2
      simp only [red, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, map_X,
        Polynomial.map_ofNat]
      linear_combination (3 * X ^ 3 + 2) * h2
    rw [e]
    compute_degree!
  have h3 : (red 3 (6 * X ^ 3 + X + 5)).natDegree = 1 := by
    have e : red 3 (6 * X ^ 3 + X + 5) = X + 2 := by
      have h3 := const_zero (p := 3) 3 (by decide)
      push_cast at h3
      simp only [red, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, map_X,
        Polynomial.map_ofNat]
      linear_combination (2 * X ^ 3 + 1) * h3
    rw [e]
    compute_degree!
  refine ⟨fun p hp => ?_, ⟨hd, hl, h2, h3⟩, R⟩
  simp only [Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with rfl | rfl | rfl | rfl
  · refine iff_of_false (fun h => ?_) (by norm_num)
    have := h _ dvd_rfl
    omega
  · refine iff_of_false (fun h => ?_) (by norm_num)
    have := h _ dvd_rfl
    omega
  · exact iff_of_true (fun g hg => (R _ g hg 5 (by rw [hl]; norm_num)).2) (by norm_num)
  · exact iff_of_true (fun g hg => (R _ g hg 7 (by rw [hl]; norm_num)).2) (by norm_num)

/-! ### What primes prove, and what not -/

/-- `true-for-all`: the first and the third statement hold for every polynomial of degree at least
`2` with integer coefficients and leading coefficient `1`. The second and the fourth fail for
`X ^ 4 + 1`, which is irreducible over the rational numbers and modulo every prime a product of two
factors of degree `2`. -/
theorem true_for_all :
    (∀ f : ℤ[X], f.Monic → 2 ≤ f.natDegree →
      (∃ p : ℕ, p.Prime ∧ Irreducible (red p f)) → Irreducible (rat f)) ∧
    (¬ ∀ f : ℤ[X], f.Monic → 2 ≤ f.natDegree →
      (∀ p : ℕ, p.Prime → ¬ Irreducible (red p f)) → ¬ Irreducible (rat f)) ∧
    (∀ f : ℤ[X], f.Monic → 2 ≤ f.natDegree →
      (∃ r : ℚ, (rat f).eval r = 0) → ∀ p : ℕ, p.Prime → ∃ x : ZMod p, (red p f).eval x = 0) ∧
    (¬ ∀ f : ℤ[X], f.Monic → 2 ≤ f.natDegree →
      Irreducible (rat f) → ∃ p : ℕ, p.Prime ∧ Irreducible (red p f)) ∧
    ((X ^ 4 + 1 : ℤ[X]).Monic ∧ (X ^ 4 + 1 : ℤ[X]).natDegree = 4 ∧
      Irreducible (rat (X ^ 4 + 1)) ∧
      ∀ p : ℕ, p.Prime → ∃ g k : (ZMod p)[X], g.natDegree = 2 ∧ k.natDegree = 2 ∧
        red p (X ^ 4 + 1) = g * k) := by
  have hm : (X ^ 4 + 1 : ℤ[X]).Monic := by monicity!
  have hd : (X ^ 4 + 1 : ℤ[X]).natDegree = 4 := by compute_degree!
  have hi : Irreducible (rat (X ^ 4 + 1)) :=
    (hm.isPrimitive.irreducible_iff_irreducible_map_fraction_map (K := ℚ)).1
      OddSquares.irreducible_one
  have hs : ∀ p : ℕ, p.Prime → ∃ g k : (ZMod p)[X], g.natDegree = 2 ∧ k.natDegree = 2 ∧
      red p (X ^ 4 + 1) = g * k := fun p hp => (OddSquares.everywhere_split.2 p hp).2.1
  have hn : ∀ p : ℕ, p.Prime → ¬ Irreducible (red p (X ^ 4 + 1)) := by
    intro p hp h
    have : Fact p.Prime := ⟨hp⟩
    obtain ⟨g, k, hg, hk, e⟩ := hs p hp
    exact ((irreducible_iff _).1 h).2 ⟨g, k, by omega, by omega, e⟩
  refine ⟨?_, fun h => h _ hm (by omega) hn hi, ?_, fun h => ?_, hm, hd, hi, hs⟩
  · rintro f hf h2 ⟨p, hp, h⟩
    have : Fact p.Prime := ⟨hp⟩
    have hP : Pattern p f {f.natDegree} :=
      ⟨{red p f}, by simpa using h, by simp, by simp [red, hf.natDegree_map]⟩
    refine irreducible_of_two hp hp hf hP hP (by omega) fun d h1 _ => ?_
    obtain ⟨t, ht, rfl⟩ := mem_sums.1 h1
    rcases Multiset.le_singleton.1 ht with rfl | rfl <;> simp
  · rintro f hf - ⟨r, hr⟩ p hp
    have : Fact p.Prime := ⟨hp⟩
    -- the factor `X - r` leaves a factor of degree `1`, and this has a root
    obtain ⟨g, hg, h1⟩ := Patterns.degree_mem hf.ne_zero (dvd_iff_isRoot.2 hr) (not_dvd_lead hp hf)
    rw [natDegree_X_sub_C] at h1
    obtain ⟨x, hx⟩ := exists_root_of_degree_eq_one (p := g) (by
      rw [degree_eq_natDegree (by rintro rfl; simp at h1), h1]
      rfl)
    exact ⟨x, hx.dvd hg⟩
  · obtain ⟨p, hp, h'⟩ := h _ hm (by omega) hi
    exact hn p hp h'

/-- `one-of-three-squares`: modulo `11` only `-2`, and modulo `13` only `-1` is a square. Also the
two lists of squares, and the statement for every odd prime. -/
theorem one_of_three_squares :
    (¬ IsSquare (-1 : ZMod 11) ∧ ¬ IsSquare (2 : ZMod 11) ∧ IsSquare (-2 : ZMod 11) ∧
      IsSquare (-1 : ZMod 13) ∧ ¬ IsSquare (2 : ZMod 13) ∧ ¬ IsSquare (-2 : ZMod 13)) ∧
    (∀ a : ZMod 11, IsSquare a ↔ a ∈ ({0, 1, 4, 9, 5, 3} : Finset (ZMod 11))) ∧
    (∀ a : ZMod 13, IsSquare a ↔ a ∈ ({0, 1, 4, 9, 3, 12, 10} : Finset (ZMod 13))) ∧
    ((-1 : ZMod 11) = 10 ∧ (-2 : ZMod 11) = 9 ∧ (-1 : ZMod 13) = 12 ∧ (-2 : ZMod 13) = 11) ∧
    ∀ p : ℕ, p.Prime → p ≠ 2 →
      IsSquare (-1 : ZMod p) ∨ IsSquare (2 : ZMod p) ∨ IsSquare (-2 : ZMod p) := by
  refine ⟨by decide, by decide, by decide, by decide, fun p hp h2 => ?_⟩
  rcases (OddSquares.everywhere_split.2 p hp).2.2 (hp.odd_of_ne_two h2) with
    ⟨s, h⟩ | ⟨s, h⟩ | ⟨s, h⟩
  · exact Or.inl ⟨s, by rw [← h, sq]⟩
  · exact Or.inr (Or.inl ⟨s, by rw [← h, sq]⟩)
  · exact Or.inr (Or.inr ⟨s, by rw [← h, sq]⟩)

end Arche.Drills.Items.TwoWitnesses
