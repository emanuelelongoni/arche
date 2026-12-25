import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Data.Int.NatPrime
import Mathlib.Tactic

/-!
# Irreducible by its values

In a factorisation `f = gh` a prime value of `f` makes one factor `1` or `-1` there, and a polynomial
of positive degree `d` takes these two values at most `2d` times.
-/

namespace Arche.Lessons.Next.N1Factoring.Values
open Polynomial

/-- The units of `ℤ[X]` are `1` and `-1`. -/
lemma unit_iff (g : ℤ[X]) : IsUnit g ↔ g = 1 ∨ g = -1 := by
  constructor
  · intro h
    obtain ⟨c, hc, rfl⟩ := Polynomial.isUnit_iff.mp h
    rcases Int.isUnit_iff.mp hc with rfl | rfl <;> simp
  · rintro (rfl | rfl) <;> simp

/-- The places where `g` has the value `1` or `-1`, as roots of `g - 1` and `g + 1`. -/
noncomputable def places (g : ℤ[X]) : Finset ℤ :=
  (g - C 1).roots.toFinset ∪ (g - C (-1)).roots.toFinset

/-- If `g` is not a unit, there are at most `2 deg g` places with the value `1` or `-1`,
and `places g` contains all of them. A constant that is not a unit has no such place. -/
lemma places_spec {g : ℤ[X]} (hg : ¬ IsUnit g) :
    (∀ m : ℤ, g.eval m = 1 ∨ g.eval m = -1 → m ∈ places g) ∧
      (places g).card ≤ 2 * g.natDegree := by
  constructor
  · intro m hm
    have ne (c : ℤ) (hc : c = 1 ∨ c = -1) : g - C c ≠ 0 := by
      intro e
      apply hg
      rw [unit_iff, sub_eq_zero.mp e]
      rcases hc with rfl | rfl <;> simp
    rw [places, Finset.mem_union, Multiset.mem_toFinset, Multiset.mem_toFinset,
      mem_roots (ne 1 (.inl rfl)), mem_roots (ne (-1) (.inr rfl)), IsRoot.def, IsRoot.def,
      eval_sub, eval_sub, eval_C, eval_C, sub_eq_zero, sub_eq_zero]
    exact hm
  · have bound (c : ℤ) : (g - C c).roots.toFinset.card ≤ g.natDegree :=
      (Multiset.toFinset_card_le _).trans ((card_roots' _).trans natDegree_sub_C.le)
    have := Finset.card_union_le (g - C 1).roots.toFinset (g - C (-1)).roots.toFinset
    have h1 := bound 1
    have h2 := bound (-1)
    unfold places
    omega

/-- A prime value makes one of the factors `1` or `-1` at this place. -/
lemma one_factor {g h : ℤ[X]} {m : ℤ} (p : ((g * h).eval m).natAbs.Prime) :
    (g.eval m = 1 ∨ g.eval m = -1) ∨ (h.eval m = 1 ∨ h.eval m = -1) := by
  rw [eval_mul, Int.natAbs_mul] at p
  rcases Nat.prime_mul_iff.mp p with ⟨_, e⟩ | ⟨_, e⟩
  · exact .inr (Int.natAbs_eq_iff.mp e)
  · exact .inl (Int.natAbs_eq_iff.mp e)

/-- A product of two factors that are not units has at most `2 deg f` places with a prime value. -/
lemma few_places {f g h : ℤ[X]} (hf : 0 < f.natDegree) (e : f = g * h) (hg : ¬ IsUnit g)
    (hh : ¬ IsUnit h) (S : Finset ℤ) (hS : ∀ m ∈ S, (f.eval m).natAbs.Prime) :
    S.card ≤ 2 * f.natDegree := by
  have fz : g * h ≠ 0 := by rw [← e]; rintro rfl; simp at hf
  have sub : S ⊆ places g ∪ places h := by
    intro m hm
    have p := hS m hm
    rw [e] at p
    rw [Finset.mem_union]
    exact (one_factor p).imp ((places_spec hg).1 m) ((places_spec hh).1 m)
  have deg : f.natDegree = g.natDegree + h.natDegree := by
    rw [e, natDegree_mul (left_ne_zero_of_mul fz) (right_ne_zero_of_mul fz)]
  have := Finset.card_le_card sub
  have := Finset.card_union_le (places g) (places h)
  have := (places_spec hg).2
  have := (places_spec hh).2
  omega

/-- The criterion of ring.factoring.prime-values. -/
theorem criterion (f : ℤ[X]) (hf : 0 < f.natDegree) (S : Finset ℤ)
    (hS : ∀ m ∈ S, (f.eval m).natAbs.Prime) (many : 2 * f.natDegree < S.card) :
    Irreducible f := by
  refine ⟨fun u => hf.ne' (natDegree_eq_zero_of_isUnit u), fun g h e => ?_⟩
  by_contra! no
  exact many.not_ge (few_places hf e no.1 no.2 S hS)

/-- `X - c` is not a unit. -/
lemma linear_not_unit (c : ℤ) : ¬ IsUnit (X - C c) := not_isUnit_X_sub_C c

lemma degree_two : ((X - 1) * (X - 5) : ℤ[X]).natDegree = 2 := by compute_degree!

lemma reducible_two : ¬ Irreducible ((X - 1) * (X - 5) : ℤ[X]) := fun h =>
  (h.isUnit_or_isUnit rfl).elim (by simpa using linear_not_unit 1)
    (by simpa using linear_not_unit 5)

/-- ring.factoring.prime-values.proof, with the two examples that show that `2n` cannot be made
smaller for `n = 1` and `n = 2`: each has `2n` places with a prime value and is not irreducible. -/
theorem primeValues :
    (∀ (f : ℤ[X]) (n : ℕ), f.natDegree = n → 1 ≤ n → ∀ S : Finset ℤ,
      (∀ m ∈ S, (f.eval m).natAbs.Prime) → 2 * n < S.card → Irreducible f) ∧
    ((2 * X : ℤ[X]).natDegree = 1 ∧ (2 * X : ℤ[X]).eval 1 = 2 ∧ (2 * X : ℤ[X]).eval (-1) = -2 ∧
      (∃ S : Finset ℤ, S.card = 2 * 1 ∧ ∀ m ∈ S, ((2 * X : ℤ[X]).eval m).natAbs.Prime) ∧
      ¬ Irreducible (2 * X : ℤ[X])) ∧
    (((X - 1) * (X - 5) : ℤ[X]).natDegree = 2 ∧
      ((X - 1) * (X - 5) : ℤ[X]).eval 0 = 5 ∧ ((X - 1) * (X - 5) : ℤ[X]).eval 2 = -3 ∧
      ((X - 1) * (X - 5) : ℤ[X]).eval 4 = -3 ∧ ((X - 1) * (X - 5) : ℤ[X]).eval 6 = 5 ∧
      (∃ S : Finset ℤ, S.card = 2 * 2 ∧
        ∀ m ∈ S, (((X - 1) * (X - 5) : ℤ[X]).eval m).natAbs.Prime) ∧
      ¬ Irreducible ((X - 1) * (X - 5) : ℤ[X])) := by
  refine ⟨?_, ⟨?_, by simp, by simp, ⟨{1, -1}, by decide, ?_⟩, ?_⟩,
    ⟨degree_two, by norm_num, by norm_num, by norm_num, by norm_num,
      ⟨{0, 2, 4, 6}, by decide, ?_⟩, reducible_two⟩⟩
  · rintro f n rfl hn S hS many
    exact criterion f hn S hS many
  · compute_degree!
  · intro m hm
    simp only [Finset.mem_insert, Finset.mem_singleton] at hm
    rcases hm with rfl | rfl <;> norm_num
  · intro h
    rcases h.isUnit_or_isUnit rfl with u | u
    · rw [unit_iff] at u
      rcases u with u | u <;> have := congrArg (eval 0) u <;> norm_num at this
    · exact not_isUnit_X u
  · intro m hm
    simp only [Finset.mem_insert, Finset.mem_singleton] at hm
    rcases hm with rfl | rfl | rfl | rfl <;> norm_num

/-- ring.factoring.false-one-prime.witness. The polynomial, its two factors that are not units,
the two prime values, and the factor that is `-1` or `1` there. The first line is the negation of
the claim. -/
theorem onePrime :
    (¬ ∀ f : ℤ[X], 0 < f.natDegree → (∃ m : ℤ, Prime (f.eval m) ∧ 0 < f.eval m) →
      Irreducible f) ∧
    ((X - 1) * (X - 5) : ℤ[X]) = X ^ 2 - 6 * X + 5 ∧
    ¬ IsUnit (X - 1 : ℤ[X]) ∧ ¬ IsUnit (X - 5 : ℤ[X]) ∧
    ((X - 1) * (X - 5) : ℤ[X]).eval 0 = 5 ∧ ((X - 1) * (X - 5) : ℤ[X]).eval 6 = 5 ∧
    Nat.Prime 5 ∧ (X - 1 : ℤ[X]).eval 0 = -1 ∧ (X - 5 : ℤ[X]).eval 6 = 1 := by
  refine ⟨fun all => reducible_two (all _ (by rw [degree_two]; norm_num) ⟨0, ?_⟩), by ring,
    by simpa using linear_not_unit 1, by simpa using linear_not_unit 5, by norm_num, by norm_num,
    by norm_num, by norm_num, by norm_num⟩
  have v : ((X - 1) * (X - 5) : ℤ[X]).eval 0 = 5 := by norm_num
  rw [v]
  exact ⟨by norm_num, by norm_num⟩

/-- Step 1: five prime values, and `5 > 2 · 2`. -/
lemma five_values : Irreducible (X ^ 2 + X + 41 : ℤ[X]) := by
  have d : (X ^ 2 + X + 41 : ℤ[X]).natDegree = 2 := by compute_degree!
  refine criterion _ (by omega) {0, 1, 2, 3, 4} ?_ (by rw [d]; decide)
  intro m hm
  simp only [Finset.mem_insert, Finset.mem_singleton] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl <;> norm_num

/-- The product `(X - 1)(X - 2) ⋯ (X - n)`. -/
noncomputable def P (n : ℕ) : ℤ[X] := ∏ i ∈ Finset.Icc 1 n, (X - C (i : ℤ))

lemma P_monic (n : ℕ) : (P n).Monic := monic_prod_of_monic _ _ fun _ _ => monic_X_sub_C _

lemma P_degree (n : ℕ) : (P n).natDegree = n := by
  unfold P
  rw [natDegree_prod_of_monic _ _ fun _ _ => monic_X_sub_C _]
  simp only [natDegree_X_sub_C]
  simp

lemma P_root {n i : ℕ} (hi : i ∈ Finset.Icc 1 n) : (P n).eval (i : ℤ) = 0 := by
  unfold P
  rw [eval_prod]
  exact Finset.prod_eq_zero hi (by simp)

/-- Step 2: a factorisation of `(X - 1) ⋯ (X - n) - 1` has `g + h = 0`, so `f = -g²`. -/
lemma minus_one {n : ℕ} (hn : 1 ≤ n) : Irreducible (P n - 1) := by
  have small : (1 : ℤ[X]).degree < (P n).degree := by
    rw [degree_one, degree_eq_natDegree (P_monic n).ne_zero, P_degree]
    exact_mod_cast hn
  have mon : (P n - 1).Monic := (P_monic n).sub_of_left small
  have deg : (P n - 1).natDegree = n := by
    rw [← C_1, natDegree_sub_C, P_degree]
  refine ⟨fun u => ?_, fun g h e => ?_⟩
  · have := natDegree_eq_zero_of_isUnit u
    omega
  by_contra! no
  obtain ⟨ug, uh⟩ := no
  have nz : g * h ≠ 0 := by rw [← e]; exact mon.ne_zero
  have gz := left_ne_zero_of_mul nz
  have hz := right_ne_zero_of_mul nz
  -- the leading coefficients are both `1` or both `-1`
  have lead : g.leadingCoeff * h.leadingCoeff = 1 := by
    rw [← leadingCoeff_mul, ← e]; exact mon
  -- so both factors have positive degree
  have pos {q : ℤ[X]} (hq : ¬ IsUnit q) (l : IsUnit q.leadingCoeff) : 0 < q.natDegree := by
    by_contra d
    apply hq
    have c := eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_not_pos d)
    rw [c, isUnit_C]
    rwa [c, leadingCoeff_C] at l
  have dg := pos ug (IsUnit.of_mul_eq_one _ lead)
  have dh := pos uh (IsUnit.of_mul_eq_one _ ((mul_comm _ _).trans lead))
  have sum : n = g.natDegree + h.natDegree := by rw [← natDegree_mul gz hz, ← e, deg]
  -- the values at `1, …, n` are opposite
  have opp : ∀ i ∈ Finset.Icc 1 n, (g + h).eval (i : ℤ) = 0 := by
    intro i hi
    have v := congrArg (eval (i : ℤ)) e
    rw [eval_sub, P_root hi, eval_one, eval_mul, zero_sub] at v
    rw [eval_add]
    rcases Int.mul_eq_neg_one_iff_eq_one_or_neg_one.mp v.symm with ⟨a, b⟩ | ⟨a, b⟩ <;>
      rw [a, b] <;> norm_num
  -- `g + h` has more roots than its degree
  have zero : g + h = 0 := by
    by_contra ne
    have sub : (Finset.Icc 1 n).image (Nat.cast : ℕ → ℤ) ⊆ (g + h).roots.toFinset := by
      intro x hx
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
      rw [Multiset.mem_toFinset, mem_roots ne]
      exact opp i hi
    have c := Finset.card_le_card sub
    rw [Finset.card_image_of_injective _ Nat.cast_injective, Nat.card_Icc] at c
    have := c.trans ((Multiset.toFinset_card_le _).trans (card_roots' _))
    have := natDegree_add_le g h
    omega
  -- so `f = -g²` has a negative leading coefficient
  rw [eq_neg_of_add_eq_zero_right zero, leadingCoeff_neg] at lead
  nlinarith [mul_self_nonneg g.leadingCoeff]

/-- Step 3: for `n = 4` the polynomial is a square, with `u = X² - 5X`. -/
lemma plus_one : P 4 + 1 = (X ^ 2 - 5 * X + 5) ^ 2 := by
  have p : P 4 = ((X - 1) * (X - 4)) * ((X - 2) * (X - 3)) := by
    simp only [P, Finset.prod_Icc_succ_top (show 1 ≤ 3 + 1 by norm_num),
      Finset.prod_Icc_succ_top (show 1 ≤ 2 + 1 by norm_num),
      Finset.prod_Icc_succ_top (show 1 ≤ 1 + 1 by norm_num), Finset.Icc_self,
      Finset.prod_singleton]
    push_cast
    rw [map_one, show (C 2 : ℤ[X]) = 2 from map_ofNat C 2, show (C 3 : ℤ[X]) = 3 from map_ofNat C 3,
      show (C 4 : ℤ[X]) = 4 from map_ofNat C 4]
    ring
  let u : ℤ[X] := X ^ 2 - 5 * X
  have a : ((X - 1) * (X - 4) : ℤ[X]) = u + 4 := by ring
  have b : ((X - 2) * (X - 3) : ℤ[X]) = u + 6 := by ring
  rw [p, a, b]
  calc (u + 4) * (u + 6) + 1 = u ^ 2 + 10 * u + 25 := by ring
    _ = (u + 5) ^ 2 := by ring

/-- x.ring.factoring.values.solution, all three parts. -/
theorem values :
    (((X ^ 2 + X + 41 : ℤ[X]).eval 0 = 41 ∧ (X ^ 2 + X + 41 : ℤ[X]).eval 1 = 43 ∧
      (X ^ 2 + X + 41 : ℤ[X]).eval 2 = 47 ∧ (X ^ 2 + X + 41 : ℤ[X]).eval 3 = 53 ∧
      (X ^ 2 + X + 41 : ℤ[X]).eval 4 = 61) ∧ Irreducible (X ^ 2 + X + 41 : ℤ[X])) ∧
    (∀ n : ℕ, 1 ≤ n → Irreducible (∏ i ∈ Finset.Icc 1 n, (X - C (i : ℤ)) - 1)) ∧
    (∏ i ∈ Finset.Icc 1 4, (X - C ((i : ℕ) : ℤ)) + 1 = (X ^ 2 - 5 * X + 5) ^ 2 ∧
      ¬ Irreducible (∏ i ∈ Finset.Icc 1 4, (X - C ((i : ℕ) : ℤ)) + 1)) := by
  refine ⟨⟨⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, five_values⟩,
    fun n hn => minus_one hn, plus_one, fun h => ?_⟩
  change Irreducible (P 4 + 1) at h
  rw [plus_one, sq] at h
  have d : (X ^ 2 - 5 * X + 5 : ℤ[X]).natDegree = 2 := by compute_degree!
  have u : IsUnit (X ^ 2 - 5 * X + 5 : ℤ[X]) := (h.isUnit_or_isUnit rfl).elim id id
  have := natDegree_eq_zero_of_isUnit u
  omega

end Arche.Lessons.Next.N1Factoring.Values
