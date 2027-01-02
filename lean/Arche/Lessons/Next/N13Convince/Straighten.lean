import Arche.Lessons.SumCheck.Clauses
import Arche.Lessons.Complexity.CookLevin
import Arche.Lessons.Complexity.NpFacts

/-!
# Why one does not simplify the polynomial

`straight g` is the polynomial `g` over `ℚ`, multiplied out, with every power `X_i^k`, `k ≥ 1`,
replaced by `X_i`. The polynomial of the clauses is `poly ℚ C` of `SumCheck.Counting`.
-/

namespace Arche.Lessons.Next.N13Convince.Straighten

open Finset MvPolynomial
open Arche.Lessons.SumCheck Arche.Lessons.SumCheck.Counting

variable {n : ℕ}

/-- The exponents after the replacement: `0` stays, and each `k ≥ 1` becomes `1`. -/
noncomputable def cut (s : Fin n →₀ ℕ) : Fin n →₀ ℕ := s.mapRange (fun k => min k 1) rfl

@[simp] lemma cut_apply (s : Fin n →₀ ℕ) (i : Fin n) : cut s i = min (s i) 1 := rfl

/-- The polynomial `f`: each term `a X^s` of `g` is replaced by `a X^(cut s)`. -/
noncomputable def straight (g : MvPolynomial (Fin n) ℚ) : MvPolynomial (Fin n) ℚ :=
  ∑ s ∈ g.support, monomial (cut s) (g.coeff s)

/-- The point `(1/2, …, 1/2)`. -/
def middle : Fin n → ℚ := fun _ => 1 / 2

lemma eval_term (x : Fin n → ℚ) (s : Fin n →₀ ℕ) (a : ℚ) :
    eval x (monomial s a) = a * ∏ i, x i ^ s i := by
  rw [eval_monomial, Finsupp.prod_fintype _ _ fun i => pow_zero _]

/-! ### Step 1: the corners -/

/-- For `x_i ∈ {0,1}` and `k ≥ 1` we have `x_i^k = x_i`, so no term changes its value. -/
theorem corners (g : MvPolynomial (Fin n) ℚ) (x : Fin n → ℚ) (hx : ∀ i, x i = 0 ∨ x i = 1) :
    eval x (straight g) = eval x g := by
  rw [straight, map_sum, eval_eq']
  refine sum_congr rfl fun s _ => ?_
  rw [eval_term]
  congr 1
  refine prod_congr rfl fun i _ => ?_
  rw [cut_apply]
  rcases Nat.eq_zero_or_pos (s i) with h | h
  · simp [h]
  · rw [min_eq_right h, pow_one]
    rcases hx i with e | e <;> simp [e, h.ne']

/-! ### Step 2: the middle -/

/-- In one variable `f` is `u + vX`, so its value at `1/2` is the mean of the values at 0 and 1. -/
lemma half (g : MvPolynomial (Fin n) ℚ) (x : Fin n → ℚ) (i : Fin n) :
    eval (Function.update x i (1 / 2)) (straight g) =
      (eval (Function.update x i 0) (straight g) + eval (Function.update x i 1) (straight g)) / 2 := by
  simp only [straight, map_sum, eval_term]
  rw [← sum_add_distrib, sum_div]
  refine sum_congr rfl fun s _ => ?_
  have split (b : ℚ) : ∏ j, Function.update x i b j ^ cut s j =
      b ^ cut s i * ∏ j ∈ univ.erase i, x j ^ cut s j := by
    rw [← mul_prod_erase _ _ (mem_univ i), Function.update_self]
    congr 1
    exact prod_congr rfl fun j hj => by rw [Function.update_of_ne (ne_of_mem_erase hj)]
  simp only [split]
  have : cut s i = 0 ∨ cut s i = 1 := by rw [cut_apply]; omega
  rcases this with h | h <;> rw [h] <;> ring

/-- The point with 1 at the places in `T`, 0 at the other places of `S`, and `x` outside `S`. -/
def corner (S T : Finset (Fin n)) (x : Fin n → ℚ) : Fin n → ℚ :=
  fun i => if i ∈ S then (if i ∈ T then 1 else 0) else x i

/-- Put `1/2` for one variable after the other: after the variables of `S` the value is the mean over
all choices of 0 and 1 for them. -/
lemma mean_of (g : MvPolynomial (Fin n) ℚ) (S : Finset (Fin n)) : ∀ x : Fin n → ℚ,
    eval (fun i => if i ∈ S then 1 / 2 else x i) (straight g) =
      (∑ T ∈ S.powerset, eval (corner S T x) (straight g)) / 2 ^ #S := by
  induction S using Finset.induction_on with
  | empty =>
    intro x
    have e : corner ∅ ∅ x = x := by funext i; simp [corner]
    simp [e]
  | insert a S ha ih =>
    intro x
    have point (b : ℚ) : Function.update (fun i => if i ∈ S then 1 / 2 else x i) a b =
        fun i => if i ∈ S then 1 / 2 else Function.update x a b i := by
      funext i
      by_cases h : i = a
      · subst h; simp [ha]
      · simp [Function.update_of_ne h]
    have start : (fun i => if i ∈ insert a S then 1 / 2 else x i) =
        Function.update (fun i => if i ∈ S then 1 / 2 else x i) a (1 / 2) := by
      funext i
      by_cases h : i = a
      · subst h; simp
      · simp [mem_insert, h]
    rw [start, half, point, point, ih, ih, sum_powerset_insert ha, card_insert_of_notMem ha,
      pow_succ, ← add_div, div_div]
    congr 2
    · refine sum_congr rfl fun T hT => ?_
      have hT : a ∉ T := fun h => ha (mem_powerset.mp hT h)
      congr 2; funext i
      by_cases h : i = a
      · subst h; simp [corner, ha, hT]
      · simp [corner, mem_insert, h]
    · refine sum_congr rfl fun T _ => ?_
      congr 2; funext i
      by_cases h : i = a
      · subst h; simp [corner, ha]
      · simp [corner, mem_insert, h]

/-- The value of `f` in the middle is the mean of the `2^n` values of `g` at the corners. -/
theorem mean (g : MvPolynomial (Fin n) ℚ) :
    eval middle (straight g) = (∑ σ : Fin n → Bool, eval (asNum σ) g) / 2 ^ n := by
  have h := mean_of g univ middle
  simp only [mem_univ, ite_true, card_univ, Fintype.card_fin] at h
  refine Eq.trans h ?_
  congr 1
  refine sum_nbij' (fun T i => decide (i ∈ T)) (fun σ => univ.filter fun i => σ i = true)
    (by simp) (by simp) (by intro T _; ext i; simp) (by intro σ _; funext i; simp) ?_
  intro T _
  have e : corner univ T middle = asNum fun i => decide (i ∈ T) := by
    funext i; simp [corner, asNum]
  rw [e]
  refine corners g _ fun i => ?_
  unfold asNum; split <;> simp

/-! ### Step 3: the example -/

lemma straight_eq_sum (g : MvPolynomial (Fin n) ℚ) {A : Finset (Fin n →₀ ℕ)} (h : g.support ⊆ A) :
    straight g = ∑ s ∈ A, monomial (cut s) (g.coeff s) :=
  sum_subset h fun s _ hs => by rw [notMem_support_iff.mp hs, map_zero]

lemma straight_add (g h : MvPolynomial (Fin n) ℚ) :
    straight (g + h) = straight g + straight h := by
  classical
  rw [straight_eq_sum (g + h) support_add, straight_eq_sum g subset_union_left,
    straight_eq_sum h subset_union_right, ← sum_add_distrib]
  refine sum_congr rfl fun s _ => ?_
  rw [← map_add]; rfl

lemma straight_monomial (s : Fin n →₀ ℕ) (a : ℚ) :
    straight (monomial s a) = monomial (cut s) a := by
  classical
  rw [straight_eq_sum _ (A := {s}) support_monomial_subset, sum_singleton, coeff_monomial,
    ite_eq_left rfl]

/-- A term in the three variables `a, b, c`. -/
noncomputable def term (r : ℚ) (i j k : ℕ) : MvPolynomial (Fin 3) ℚ :=
  C r * X 0 ^ i * X 1 ^ j * X 2 ^ k

lemma straight_term (r : ℚ) (i j k : ℕ) :
    straight (term r i j k) = term r (min i 1) (min j 1) (min k 1) := by
  have e (i j k : ℕ) : term r i j k =
      monomial (Finsupp.single 0 i + Finsupp.single 1 j + Finsupp.single 2 k) r := by
    simp only [term, X_pow_eq_monomial, C_mul_monomial, monomial_mul_monomial, mul_one]
  rw [e, straight_monomial, e]
  have : cut (Finsupp.single (0 : Fin 3) i + Finsupp.single 1 j + Finsupp.single 2 k) =
      Finsupp.single 0 (min i 1) + Finsupp.single 1 (min j 1) + Finsupp.single 2 (min k 1) := by
    refine Finsupp.ext fun l => ?_
    fin_cases l <;> simp
  rw [this]

/-- The clauses "`a` or `b`" and "not `a`, or `c`". -/
def two : List (List (Lit 3)) := [[(0, true), (1, true)], [(0, false), (2, true)]]

/-- The two factors of `g`. -/
lemma two_factors : poly ℚ two =
    (X 0 + X 1 - X 0 * X 1) * (1 - X 0 + X 0 * X 2) := by
  simp [poly, two, Counting.inner, hat]; ring

/-- `g = a + b - ab - a² + a²c - ab + a²b + abc - a²bc`. -/
lemma two_out : poly ℚ two = term 1 1 0 0 + term 1 0 1 0 + term (-1) 1 1 0 + term (-1) 2 0 0 +
    term 1 2 0 1 + term (-1) 1 1 0 + term 1 2 1 0 + term 1 1 1 1 + term (-1) 2 1 1 := by
  rw [two_factors]; simp only [term, map_neg, map_one]; ring

theorem two_straight : straight (poly ℚ two) = X 1 - X 0 * X 1 + X 0 * X 2 := by
  rw [two_out]
  simp only [straight_add, straight_term]
  norm_num [term]
  ring

/-! ### Step 4: the number of solutions, and `P = NP` -/

/-- `f(1/2, …, 1/2) = N / 2^n`. -/
theorem middle_eq (C : List (List (Lit n))) :
    eval middle (straight (poly ℚ C)) = number C / 2 ^ n := by
  rw [mean, number, card_filter]
  simp only [poly_value]
  push_cast
  rfl

theorem middle_zero (C : List (List (Lit n))) :
    eval middle (straight (poly ℚ C)) = 0 ↔ ¬ ∃ σ, Sat C σ := by
  rw [middle_eq, div_eq_zero_iff, or_iff_left (by positivity), Nat.cast_eq_zero, number,
    card_eq_zero, filter_eq_empty_iff]
  simp

section
open Arche.Lessons.Complexity Clauses
open TauCeti.Computability TauCeti.Propositional
open Loops (Word)
open Arche.Lessons.Complexity.ThreeSat (True')

/-- The value of `f` in the middle for the clauses `F` with numbers as variables. The variables that
occur in `F` get the numbers of their places in the list `vars F`. -/
noncomputable def value (F : Formula) (h : 1 ≤ (vars F).length) : ℚ :=
  eval middle (straight (poly ℚ (label h F)))

/-- The value could be computed fast: a polynomial-time function writes, for each list of clauses with
`n ≥ 1` variables and no variable twice in one clause, the value as a fraction of natural numbers. -/
def Fast : Prop := ∃ v : Formula → ℕ × ℕ, Poly v ∧
  ∀ F, (∀ C ∈ F, (C.map Prod.fst).Nodup) → ∀ h : 1 ≤ (vars F).length,
    (v F).2 ≠ 0 ∧ ((v F).1 : ℚ) / (v F).2 = value F h

/-- The clauses for a word, without clauses that contain a variable and its negation and without
repeated literals. A word that is not the code of clauses gives the empty clause. -/
def clean (w : Word) : Formula := (parse w).elim [[]] tidy

lemma clean_nodup (w : Word) : ∀ C ∈ clean w, (C.map Prod.fst).Nodup := by
  intro C hC
  unfold clean at hC
  cases h : parse w with
  | none => rw [h] at hC; simp at hC; simp [hC]
  | some F => rw [h] at hC; exact tidy_nodup hC

lemma clean_iff (w : Word) : w ∈ satLang ↔ ∃ σ : ℕ → Bool, ∀ C ∈ clean w, True' σ C := by
  unfold clean
  cases h : parse w with
  | none =>
    refine iff_of_false (fun hw => ?_) (by simp [True'])
    obtain ⟨F, rfl⟩ : w ∈ Set.range encodeCNF := by
      by_contra k; exact notMem_satLang_of_notMem_range k hw
    simp at h
  | some F =>
    obtain rfl := parse_eq_some_iff.mp h
    rw [encodeCNF_mem_satLang_iff, satisfiable_iff, Option.elim_some]
    simp only [models_cnfOfLists_iff, tidy_true]
    rfl

/-- SAT would be in P: clean the clauses and look whether the value in the middle is 0. If no variable
is left, then there is a solution exactly if there is no clause. -/
theorem sat_fast (H : Fast) : InP satLang := by
  obtain ⟨v, hv, H⟩ := H
  have hF : Poly clean := Poly.optElim (by fun_prop) (.const _) (s := fun _ F => tidy F)
    (poly_tidy (by fun_prop))
  refine inP_iff_poly.mpr ⟨fun w => if decide (vars (clean w) = []) then decide (clean w = [])
    else !decide ((v (clean w)).1 = 0), ?_, fun w => ?_⟩
  · exact Poly.ite ((poly_vars hF).eq (.const _)) (hF.eq (.const _))
      (((hv.comp hF).fst').eq (.const 0)).not
  · rw [clean_iff]
    by_cases h : vars (clean w) = []
    · simp only [h, decide_true, ite_true, decide_eq_true_eq]
      constructor
      · rintro ⟨σ, hσ⟩
        by_contra k
        obtain ⟨C, hC⟩ := List.exists_mem_of_ne_nil _ k
        obtain ⟨l, hl, -⟩ := hσ C hC
        have := mem_vars hC hl
        simp [h] at this
      · intro k; simp [k]
    · have pos : 1 ≤ (vars (clean w)).length := List.length_pos_of_ne_nil h
      obtain ⟨h₂, e⟩ := H _ (clean_nodup w) pos
      have z : (v (clean w)).1 = 0 ↔ value (clean w) pos = 0 := by
        rw [← e, div_eq_zero_iff, or_iff_left (by exact_mod_cast h₂), Nat.cast_eq_zero]
      have m : value (clean w) pos = 0 ↔ number (label pos (clean w)) = 0 := by
        rw [value, middle_eq, div_eq_zero_iff, or_iff_left (by positivity), Nat.cast_eq_zero]
      simp only [h, decide_false, Bool.false_eq_true, ite_false, Bool.not_eq_true',
        decide_eq_false_iff_not, z, m, number_label, not_not]

theorem p_eq_np (H : Fast) : {A : Language Bool | InP A} = {A | InNP A} :=
  NpFacts.p_eq_np CookLevin.sat_complete (sat_fast H)
end

/-- x.logic.interactive.straighten.solution. (a) `f = straight g` and `g` have the same values at the
points of `{0,1}^n`. (b) `f(1/2, …, 1/2)` is the mean of the `2^n` values of `g` there. (c) For the
clauses "`a` or `b`" and "not `a`, or `c`" one has `f = b - ab + ac` with the value `1/2` in the
middle; `g` has the value `9/16` there, with the two factors `3/4`, and `N = 4`. (d) For clauses the
value of `f` in the middle is `N/2^n`, and it is 0 exactly if there is no solution. If it could be
computed in polynomial time, then `P = NP`. -/
theorem straighten :
    (∀ (n : ℕ) (g : MvPolynomial (Fin n) ℚ),
      (∀ x : Fin n → ℚ, (∀ i, x i = 0 ∨ x i = 1) → eval x (straight g) = eval x g) ∧
      eval middle (straight g) = (∑ σ : Fin n → Bool, eval (asNum σ) g) / 2 ^ n) ∧
    (straight (poly ℚ two) = X 1 - X 0 * X 1 + X 0 * X 2 ∧
      eval middle (straight (poly ℚ two)) = 1 / 2 ∧ eval middle (poly ℚ two) = 9 / 16 ∧
      (∀ c ∈ two, eval middle (1 - Counting.inner ℚ c) = 3 / 4) ∧ number two = 4) ∧
    (∀ (n : ℕ) (C : List (List (Lit n))),
      eval middle (straight (poly ℚ C)) = number C / 2 ^ n ∧
      (eval middle (straight (poly ℚ C)) = 0 ↔ ¬ ∃ σ, Sat C σ)) ∧
    (Fast → {A : Language Bool | TauCeti.Computability.InP A} =
      {A | TauCeti.Computability.InNP A}) := by
  refine ⟨fun n g => ⟨corners g, mean g⟩, ⟨two_straight, ?_, ?_, ?_, by decide⟩,
    fun n C => ⟨middle_eq C, middle_zero C⟩, p_eq_np⟩
  · rw [two_straight]; norm_num [middle]
  · rw [two_factors]; norm_num [middle]
  · intro c hc
    simp only [two, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl <;> norm_num [Counting.inner, hat, middle]

end Arche.Lessons.Next.N13Convince.Straighten
