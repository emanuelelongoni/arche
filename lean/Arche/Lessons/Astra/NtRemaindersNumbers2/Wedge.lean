import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

namespace Arche.Lessons.Astra.NtRemaindersNumbers2.Wedge

abbrev Domain (k : ℕ) := {w : ℕ × ℕ // w.2 ≤ k * w.1}

def start (k x : ℕ) : ℕ := k * x.choose 2 + x

private theorem start_succ (k x : ℕ) : start k (x + 1) = start k x + k * x + 1 := by
  simp only [start, Nat.choose_succ_succ' x 1, Nat.choose_one_right]
  ring

theorem column_prefix (k x : ℕ) :
    (∑ i ∈ Finset.range x, (k * i + 1)) = start k x := by
  induction x with
  | zero => simp [start]
  | succ x ih =>
    rw [Finset.sum_range_succ, ih, start_succ]
    omega

private theorem le_start (k x : ℕ) : x ≤ start k x := by
  unfold start
  omega

private theorem start_mono (k : ℕ) : StrictMono (start k) :=
  strictMono_nat_of_lt_succ fun x => by rw [start_succ]; omega

def up (k : ℕ) (w : Domain k) : ℕ := start k w.val.1 + w.val.2

private theorem up_bounds (k : ℕ) (w : Domain k) :
    start k w.val.1 ≤ up k w ∧ up k w < start k (w.val.1 + 1) := by
  have hw := w.property
  rw [up, start_succ]
  omega

private theorem up_bijective (k : ℕ) : Function.Bijective (up k) := by
  constructor
  · intro a b same
    have ha := up_bounds k a
    have hb := up_bounds k b
    have cols : a.val.1 = b.val.1 := by
      rcases lt_trichotomy a.val.1 b.val.1 with h | h | h
      · have ordered := (start_mono k).monotone (Nat.succ_le_of_lt h)
        change start k (_ + 1) ≤ _ at ordered
        omega
      · exact h
      · have ordered := (start_mono k).monotone (Nat.succ_le_of_lt h)
        change start k (_ + 1) ≤ _ at ordered
        omega
    apply Subtype.ext
    apply Prod.ext cols
    unfold up at same
    rw [cols] at same
    omega
  · intro n
    have ex : ∃ x, n < start k (x + 1) := ⟨n, by have := le_start k (n + 1); omega⟩
    let x := Nat.find ex
    have high : n < start k (x + 1) := Nat.find_spec ex
    have low : start k x ≤ n := by
      cases hx : x with
      | zero => simp [start]
      | succ j =>
        by_contra! h
        have hj : n < start k (j + 1) := by simpa [hx] using h
        have min := Nat.find_min' ex hj
        change x ≤ j at min
        omega
    rw [start_succ] at high
    refine ⟨⟨(x, n - start k x), ?_⟩, ?_⟩
    · change n - start k x ≤ k * x
      omega
    · exact Nat.add_sub_of_le low

def reverse (k : ℕ) : Domain k ≃ Domain k where
  toFun w := ⟨(w.val.1, k * w.val.1 - w.val.2), Nat.sub_le ..⟩
  invFun w := ⟨(w.val.1, k * w.val.1 - w.val.2), Nat.sub_le ..⟩
  left_inv w := by
    apply Subtype.ext
    refine Prod.ext rfl ?_
    have hw := w.property
    change k * w.val.1 - (k * w.val.1 - w.val.2) = w.val.2
    omega
  right_inv w := by
    apply Subtype.ext
    refine Prod.ext rfl ?_
    have hw := w.property
    change k * w.val.1 - (k * w.val.1 - w.val.2) = w.val.2
    omega

def down (k : ℕ) (w : Domain k) : ℕ := up k (reverse k w)

theorem two_wedge : Function.Bijective (fun w : Domain 2 => w.val.1 ^ 2 + w.val.2) := by
  convert up_bijective 2 using 1
  funext w
  simp only [up, start, Nat.two_mul_choose_two]
  congr 1
  generalize w.val.1 = x
  cases x <;> simp [pow_two, Nat.add_one_mul, Nat.mul_add]

open MvPolynomial

private noncomputable def polynomial (k : ℕ) (a b : ℝ) : MvPolynomial (Fin 2) ℝ :=
  monomial (Finsupp.single 0 2) ((k : ℝ) / 2) +
    (monomial (Finsupp.single 0 1) a + monomial (Finsupp.single 1 1) b)

noncomputable def upPolynomial (k : ℕ) : MvPolynomial (Fin 2) ℝ :=
  polynomial k (1 - (k : ℝ) / 2) 1

noncomputable def downPolynomial (k : ℕ) : MvPolynomial (Fin 2) ℝ :=
  polynomial k (1 + (k : ℝ) / 2) (-1)

private theorem polynomial_degree (k : ℕ) (hk : 1 ≤ k) (a b : ℝ) :
    (polynomial k a b).totalDegree = 2 := by
  have coefficient : (k : ℝ) / 2 ≠ 0 := by positivity
  have quadratic : (monomial (Finsupp.single (0 : Fin 2) 2) ((k : ℝ) / 2)).totalDegree = 2 := by
    simp [totalDegree_monomial _ coefficient, Finsupp.sum_single_index]
  have linear : (monomial (Finsupp.single (0 : Fin 2) 1) a +
      monomial (Finsupp.single (1 : Fin 2) 1) b).totalDegree ≤ 1 := by
    refine (totalDegree_add _ _).trans ?_
    exact max_le
      (by simpa [Finsupp.sum_single_index] using totalDegree_monomial_le (Finsupp.single (0 : Fin 2) 1) a)
      (by simpa [Finsupp.sum_single_index] using totalDegree_monomial_le (Finsupp.single (1 : Fin 2) 1) b)
  unfold polynomial
  rw [totalDegree_add_eq_left_of_totalDegree_lt, quadratic]
  omega

private theorem polynomial_eval (k : ℕ) (a b x y : ℝ) :
    eval ![x, y] (polynomial k a b) = (k : ℝ) / 2 * x ^ 2 + (a * x + b * y) := by
  simp [polynomial, eval_monomial, Finsupp.prod_single_index]

private theorem cast_choose_two (x : ℕ) :
    (x.choose 2 : ℝ) = (x : ℝ) * ((x : ℝ) - 1) / 2 := by
  cases x with
  | zero => norm_num
  | succ x =>
    have h := congrArg (fun n : ℕ => (n : ℝ)) (Nat.two_mul_choose_two (x + 1))
    push_cast [Nat.add_sub_cancel] at h ⊢
    linarith

theorem up_formula (k : ℕ) (x y : ℝ) :
    eval ![x, y] (upPolynomial k) = (k : ℝ) * x * (x - 1) / 2 + x + y := by
  rw [upPolynomial, polynomial_eval]
  ring

theorem down_formula (k : ℕ) (x y : ℝ) :
    eval ![x, y] (downPolynomial k) = (k : ℝ) * x * (x - 1) / 2 + ((k : ℝ) + 1) * x - y := by
  rw [downPolynomial, polynomial_eval]
  ring

theorem wedge_quadratics (k : ℕ) (hk : 1 ≤ k) :
    (upPolynomial k).totalDegree = 2 ∧ (downPolynomial k).totalDegree = 2 ∧
    upPolynomial k ≠ downPolynomial k ∧
    Function.Bijective (up k) ∧ Function.Bijective (down k) ∧
    ∀ w : Domain k,
      eval ![(w.val.1 : ℝ), (w.val.2 : ℝ)] (upPolynomial k) = (up k w : ℝ) ∧
      eval ![(w.val.1 : ℝ), (w.val.2 : ℝ)] (downPolynomial k) = (down k w : ℝ) := by
  refine ⟨polynomial_degree k hk _ _, polynomial_degree k hk _ _, ?_,
    up_bijective k, (up_bijective k).comp (reverse k).bijective, ?_⟩
  · intro equal
    have h := congrArg (eval ![(0 : ℝ), 1]) equal
    norm_num [upPolynomial, downPolynomial, polynomial_eval] at h
  · intro w
    have hw := w.property
    constructor
    · rw [upPolynomial, polynomial_eval]
      push_cast [up, start, cast_choose_two]
      ring
    · rw [downPolynomial, polynomial_eval]
      change _ = ((start k w.val.1 + (k * w.val.1 - w.val.2) : ℕ) : ℝ)
      push_cast [start, Nat.cast_sub hw, cast_choose_two]
      ring

theorem solution :
    Function.Bijective (fun w : Domain 2 => w.val.1 ^ 2 + w.val.2) ∧
    ∀ k : ℕ, 1 ≤ k →
      (upPolynomial k).totalDegree = 2 ∧ (downPolynomial k).totalDegree = 2 ∧
      upPolynomial k ≠ downPolynomial k ∧
      Function.Bijective (up k) ∧ Function.Bijective (down k) ∧
      (∀ x, (∑ i ∈ Finset.range x, (k * i + 1)) = start k x) ∧
      ∀ w : Domain k,
        eval ![(w.val.1 : ℝ), (w.val.2 : ℝ)] (upPolynomial k) = (up k w : ℝ) ∧
        eval ![(w.val.1 : ℝ), (w.val.2 : ℝ)] (downPolynomial k) = (down k w : ℝ) ∧
        (up k w : ℝ) = (k : ℝ) * w.val.1 * ((w.val.1 : ℝ) - 1) / 2 + w.val.1 + w.val.2 ∧
        (down k w : ℝ) = (k : ℝ) * w.val.1 * ((w.val.1 : ℝ) - 1) / 2 +
          ((k : ℝ) + 1) * w.val.1 - w.val.2 := by
  refine ⟨two_wedge, ?_⟩
  intro k hk
  obtain ⟨upDegree, downDegree, distinct, upBijective, downBijective, values⟩ :=
    wedge_quadratics k hk
  refine ⟨upDegree, downDegree, distinct, upBijective, downBijective, column_prefix k, ?_⟩
  intro w
  exact ⟨(values w).1, (values w).2, (values w).1.symm.trans (up_formula k _ _),
    (values w).2.symm.trans (down_formula k _ _)⟩

end Arche.Lessons.Astra.NtRemaindersNumbers2.Wedge
