import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Data.Fintype.Powerset
import Mathlib.Tactic

/-!
Amplification for `BPP`. Words are lists of booleans. The random bits for an input `x` are a
word of length `m`, written as a function `Fin m → Bool`; a probability over the uniform
distribution is a count of such functions divided by `2^m`, and `k` independent uniform words
are a uniform function `Fin k → Fin m → Bool`. Polynomials are `Polynomial ℕ`. That the problems
`R` and `R'` can be decided in polynomial time is not formalised: `R'` is given explicitly as the
majority of `k` runs of `R`, with `k` a polynomial in `|x|`.
-/

namespace Arche.Lessons.Complexity.Amplify

open Finset Polynomial Classical

abbrev Word := List Bool

variable (L : Word → Prop) (R : Word → Word → Prop)

/-- The number of random words of length `m` with `(x,w) ∈ R`. -/
noncomputable def yes (m : ℕ) (x : Word) : ℕ :=
  (univ.filter (fun w : Fin m → Bool => R x (List.ofFn w))).card

/-- The probability that `R` errs for `x`, with random words of length `m`. -/
noncomputable def err (m : ℕ) (x : Word) : ℝ :=
  (univ.filter (fun w : Fin m → Bool => ¬ (R x (List.ofFn w) ↔ L x))).card / 2 ^ m

/-- The probability conditions of the definition of `BPP` for `R` and `p`
(that `R` is in `P` is not formalised). -/
def IsBPP (p : ℕ[X]) : Prop := ∀ x : Word,
  (L x → (2 : ℝ) / 3 ≤ yes R (p.eval x.length) x / 2 ^ (p.eval x.length)) ∧
  (¬ L x → (yes R (p.eval x.length) x : ℝ) / 2 ^ (p.eval x.length) ≤ 1 / 3)

lemma err_eq (m : ℕ) (x : Word) :
    err L R m x = if L x then (1 : ℝ) - (yes R m x : ℝ) / 2 ^ m else (yes R m x : ℝ) / 2 ^ m := by
  have hc := card_filter_add_card_filter_not (s := (univ : Finset (Fin m → Bool)))
    (fun w => R x (List.ofFn w))
  simp only [card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] at hc
  have h2 : (2 : ℝ) ^ m ≠ 0 := by positivity
  unfold err yes
  split_ifs with h
  · simp only [h, iff_true]
    rw [eq_sub_iff_add_eq, ← add_div, div_eq_one_iff_eq h2]
    exact_mod_cast (by omega : _ = 2 ^ m)
  · simp only [h, iff_false, not_not]

/-- The probability of an error is at most one third exactly under the conditions of `BPP`. -/
lemma isBPP_iff (p : ℕ[X]) : IsBPP L R p ↔ ∀ x, err L R (p.eval x.length) x ≤ 1 / 3 := by
  refine forall_congr' (fun x => ?_)
  rw [err_eq]
  by_cases h : L x
  · simp only [h, ite_true, true_implies, not_true_eq_false, false_implies, and_true]
    constructor <;> (intro _; linarith)
  · simp only [h, ite_false, false_implies, not_false_eq_true, true_implies, true_and]

/-! ### Step 1: the majority of `k` runs -/

/-- The majority answer of `k` runs with the random words `g i` is wrong. -/
def majWrong (x : Word) (k m : ℕ) (g : Fin k → Fin m → Bool) : Prop :=
  ¬ ((k < 2 * (univ.filter (fun i => R x (List.ofFn (g i)))).card) ↔ L x)

/-- If the majority is wrong, at least half of the runs are wrong. -/
lemma maj_sub (x : Word) (k m : ℕ) (g : Fin k → Fin m → Bool) (h : majWrong L R x k m g) :
    k ≤ 2 * (univ.filter (fun i => ¬ (R x (List.ofFn (g i)) ↔ L x))).card := by
  have hc := card_filter_add_card_filter_not (s := (univ : Finset (Fin k)))
    (fun i => R x (List.ofFn (g i)))
  simp only [card_univ, Fintype.card_fin] at hc
  unfold majWrong at h
  by_cases hL : L x
  · simp only [hL, iff_true, not_lt] at h ⊢; omega
  · simp only [hL, iff_false, not_not] at h ⊢; omega

/-- A pattern with `j ≥ k/2` wrong runs: `(e^j f^(k-j))^2 ≤ (e f)^k` when `e ≤ f`. -/
lemma pattern_sq (e f k j : ℕ) (hef : e ≤ f) (hj : k ≤ 2 * j) (hjk : j ≤ k) :
    (e ^ j * f ^ (k - j)) ^ 2 ≤ (e * f) ^ k := by
  obtain ⟨t, ht⟩ : ∃ t, 2 * j = k + t := ⟨2 * j - k, by omega⟩
  have htk : t ≤ k := by omega
  have e1 : j * 2 = k + t := by omega
  have e2 : (k - j) * 2 = k - t := by omega
  rw [mul_pow, ← pow_mul, ← pow_mul, e1, e2, pow_add, mul_pow]
  calc e ^ k * e ^ t * f ^ (k - t) ≤ e ^ k * f ^ t * f ^ (k - t) := by gcongr
    _ = e ^ k * f ^ k := by rw [mul_assoc, ← pow_add, Nat.add_sub_cancel' htk]

/-- Step 1, counted. Among the `N^k` choices of `k` elements of a set with `N` elements, of
which the "wrong" ones `E` are at most a third, those with at least half of the choices wrong
are at most `(8/9)^(k/2) N^k`: there are at most `2^k` patterns, and a pattern with `j ≥ k/2`
wrong places has `e^j f^(k-j) ≤ (e f)^(k/2) ≤ (2/9)^(k/2) N^k` choices. -/
lemma votes {Ω : Type} [Fintype Ω] [DecidableEq Ω] (E : Finset Ω)
    (hE : 3 * E.card ≤ Fintype.card Ω) (k : ℕ) :
    ((univ.filter (fun w : Fin k → Ω => k ≤ 2 * (univ.filter (fun i => w i ∈ E)).card)).card : ℝ)
      ≤ Real.sqrt ((8 / 9) ^ k) * (Fintype.card Ω : ℝ) ^ k := by
  set N := Fintype.card Ω
  set e := E.card
  set f := Eᶜ.card
  have hf : f = N - e := by simp [f, e, N, card_compl]
  have hef : e ≤ f := by omega
  let pat : (Fin k → Ω) → Finset (Fin k) := fun w => univ.filter (fun i => w i ∈ E)
  let T := (univ : Finset (Finset (Fin k))).filter (fun A => k ≤ 2 * A.card)
  -- the choices with a given pattern
  have fiber : ∀ A : Finset (Fin k), (univ.filter (fun w => pat w = A)).card = e ^ A.card * f ^ (k - A.card) := by
    intro A
    have : univ.filter (fun w => pat w = A) =
        Fintype.piFinset (fun i => if i ∈ A then E else Eᶜ) := by
      ext w
      simp only [mem_filter, mem_univ, true_and, Fintype.mem_piFinset, pat]
      constructor
      · rintro rfl i; by_cases h : w i ∈ E <;> simp [h]
      · intro h; ext i; specialize h i
        by_cases hi : i ∈ A <;> simp only [hi, ite_true, ite_false, mem_compl] at h <;> simp [h, hi]
    rw [this, Fintype.card_piFinset]
    have : ∀ i, (if i ∈ A then E else Eᶜ).card = if i ∈ A then e else f := by
      intro i; split_ifs <;> rfl
    simp only [this]
    rw [prod_ite, prod_const, prod_const]
    simp only [filter_mem_eq_inter, univ_inter]
    congr 2
    rw [filter_not, filter_mem_eq_inter, univ_inter, ← compl_eq_univ_sdiff, card_compl, Fintype.card_fin]
  have count : (univ.filter (fun w : Fin k → Ω => k ≤ 2 * (pat w).card)).card =
      ∑ A ∈ T, (univ.filter (fun w => pat w = A)).card := by
    rw [card_eq_sum_card_fiberwise (f := pat) (t := T)]
    · refine sum_congr rfl (fun A hA => ?_)
      congr 1; ext w
      simp only [mem_filter, mem_univ, true_and, T] at hA ⊢
      constructor
      · exact fun h => h.2
      · intro h; exact ⟨h ▸ hA, h⟩
    · intro w hw; simpa [T] using hw
  -- each pattern
  have term : ∀ A ∈ T, ((univ.filter (fun w => pat w = A)).card : ℝ) ≤
      Real.sqrt ((2 / 9) ^ k) * (N : ℝ) ^ k := by
    intro A hA
    simp only [mem_filter, mem_univ, true_and, T] at hA
    rw [fiber]
    have hAk : A.card ≤ k := by simpa using card_le_univ A
    have sq := pattern_sq e f k A.card hef hA hAk
    have nine : (9 : ℝ) * e * f ≤ 2 * N ^ 2 := by
      have : (f : ℝ) = N - e := by rw [hf]; push_cast [show e ≤ N by omega]; ring
      have h3 : (3 : ℝ) * e ≤ N := by exact_mod_cast hE
      rw [this]; nlinarith
    have : (((e ^ A.card * f ^ (k - A.card) : ℕ) : ℝ)) ^ 2 ≤ ((2 / 9) * (N : ℝ) ^ 2) ^ k := by
      have : (((e ^ A.card * f ^ (k - A.card)) ^ 2 : ℕ) : ℝ) ≤ ((e * f : ℕ) : ℝ) ^ k := by
        exact_mod_cast sq
      push_cast at this ⊢
      refine this.trans (pow_le_pow_left₀ (by positivity) ?_ k)
      linarith
    rw [mul_pow, ← pow_mul] at this
    rw [show Real.sqrt ((2 / 9) ^ k) * (N : ℝ) ^ k = Real.sqrt ((2 / 9) ^ k * (N : ℝ) ^ (2 * k)) by
      rw [Real.sqrt_mul (by positivity), show (N : ℝ) ^ (2 * k) = ((N : ℝ) ^ k) ^ 2 by ring,
        Real.sqrt_sq (by positivity)]]
    exact Real.le_sqrt_of_sq_le this
  have hT : (T.card : ℝ) ≤ 2 ^ k := by
    have := card_le_univ T
    simp only [Fintype.card_finset, Fintype.card_fin] at this
    exact_mod_cast this
  calc ((univ.filter (fun w : Fin k → Ω => k ≤ 2 * (pat w).card)).card : ℝ)
      = ∑ A ∈ T, ((univ.filter (fun w => pat w = A)).card : ℝ) := by rw [count]; push_cast; rfl
    _ ≤ ∑ A ∈ T, Real.sqrt ((2 / 9) ^ k) * (N : ℝ) ^ k := sum_le_sum term
    _ = T.card * (Real.sqrt ((2 / 9) ^ k) * (N : ℝ) ^ k) := by rw [sum_const, nsmul_eq_mul]
    _ ≤ 2 ^ k * (Real.sqrt ((2 / 9) ^ k) * (N : ℝ) ^ k) := by gcongr
    _ = Real.sqrt ((8 / 9) ^ k) * (N : ℝ) ^ k := by
      rw [← mul_assoc]; congr 1
      rw [show (8 / 9 : ℝ) ^ k = (2 ^ k) ^ 2 * (2 / 9) ^ k by
          rw [← pow_mul, mul_comm k 2, pow_mul, ← mul_pow]; norm_num,
        Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]

/-- Step 1. The majority of `k` independent runs is wrong with a probability of at most
`(8/9)^(k/2)`, in the square-root form. -/
lemma majority (p : ℕ[X]) (h : IsBPP L R p) (x : Word) (k : ℕ) :
    ((univ.filter (fun g : Fin k → Fin (p.eval x.length) → Bool => majWrong L R x k _ g)).card : ℝ)
      / (2 ^ p.eval x.length) ^ k ≤ Real.sqrt ((8 / 9) ^ k) := by
  set m := p.eval x.length
  let E : Finset (Fin m → Bool) := univ.filter (fun w => ¬ (R x (List.ofFn w) ↔ L x))
  have hE : 3 * E.card ≤ Fintype.card (Fin m → Bool) := by
    have := (isBPP_iff L R p).1 h x
    unfold err at this
    simp only [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
    rw [div_le_iff₀ (by positivity)] at this
    exact_mod_cast (by linarith : (3 : ℝ) * E.card ≤ 2 ^ m)
  have v := votes E hE k
  simp only [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] at v
  rw [div_le_iff₀ (by positivity)]
  push_cast at v
  refine le_trans (Nat.cast_le.2 (card_le_card (fun g hg => ?_))) v
  simp only [mem_filter, mem_univ, true_and, E] at hg ⊢
  exact maj_sub L R x k m g hg

/-! ### The amplified problem -/

/-- The majority of `K |x|` runs of `R`, the run `i` reading the bits `m i, …, m i + m - 1`
of `w`, with `m = p(|x|)`. -/
def amp (p : ℕ[X]) (K : ℕ → ℕ) : Word → Word → Prop := fun x w =>
  K x.length < 2 * (univ.filter (fun i : Fin (K x.length) =>
    R x (List.ofFn (fun j : Fin (p.eval x.length) => w.getD (j + p.eval x.length * i) false)))).card

/-- Cut a word of length `k m` into `k` words of length `m`. -/
def cut (k m : ℕ) : (Fin k → Fin m → Bool) ≃ (Fin (k * m) → Bool) :=
  (Equiv.curry _ _ _).symm.trans (Equiv.arrowCongr finProdFinEquiv (Equiv.refl _))

lemma cut_get (k m : ℕ) (g : Fin k → Fin m → Bool) (i : Fin k) (j : Fin m) :
    (List.ofFn (cut k m g)).getD (j + m * i) false = g i j := by
  have hlt : (j : ℕ) + m * i < k * m := (finProdFinEquiv (i, j)).2
  rw [List.getD_eq_getElem?_getD, List.getElem?_ofFn]
  simp only [hlt, ↓reduceDIte, Option.getD_some]
  simp [cut, Equiv.arrowCongr, Equiv.curry]
  have : (⟨(j : ℕ) + m * i, hlt⟩ : Fin (k * m)) = finProdFinEquiv (i, j) := rfl
  rw [this]
  have h := finProdFinEquiv.symm_apply_apply (i, j)
  simp only [finProdFinEquiv_symm_apply, Prod.mk.injEq] at h
  rw [h.1, h.2]

lemma card_transfer {α β : Type} [Fintype α] [Fintype β] (E : α ≃ β) (P : β → Prop)
    [DecidablePred P] : (univ.filter (fun a => P (E a))).card = (univ.filter P).card :=
  card_bij' (fun a _ => E a) (fun b _ => E.symm b) (by simp) (by simp) (by simp) (by simp)

/-- The error of the amplified problem is the error of the majority of `k` independent runs. -/
lemma err_amp (p : ℕ[X]) (K : ℕ → ℕ) (x : Word) :
    err L (amp R p K) (K x.length * p.eval x.length) x =
      ((univ.filter (fun g : Fin (K x.length) → Fin (p.eval x.length) → Bool =>
        majWrong L R x _ _ g)).card : ℝ) / (2 ^ p.eval x.length) ^ K x.length := by
  unfold err
  rw [← pow_mul, mul_comm (p.eval x.length)]
  congr 2
  rw [← card_transfer (cut _ _)]
  congr 1; ext g
  rw [mem_filter, mem_filter]
  simp only [mem_univ, true_and, majWrong, amp, cut_get]

/-- `(8/9)^6 < 1/2`. -/
lemma eight_ninths : ((8 : ℝ) / 9) ^ 6 < 1 / 2 := by norm_num

/-- Step 3, the numbers: `2 k^2 ≤ 2^(k/12)` for `k ≥ 2400`, by induction from `k = 2400`,
since `(1 + 1/k)^2 ≤ 1.002` and `2^(1/12) > 1.05`. -/
lemma growth (k : ℕ) (hk : 2400 ≤ k) : 2 * (k : ℝ) ^ 2 ≤ (2 : ℝ) ^ ((k : ℝ) / 12) := by
  induction k, hk using Nat.le_induction with
  | base =>
    rw [show ((2400 : ℕ) : ℝ) / 12 = ((200 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; norm_num
  | succ k hk ih =>
    have root : (1.05 : ℝ) < 2 ^ ((1 : ℝ) / 12) := by
      by_contra h; rw [not_lt] at h
      have := pow_le_pow_left₀ (by positivity) h 12
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)] at this
      norm_num at this
    have hk' : (2400 : ℝ) ≤ k := by exact_mod_cast hk
    have split : (2 : ℝ) ^ (((k + 1 : ℕ) : ℝ) / 12) = 2 ^ ((k : ℝ) / 12) * 2 ^ ((1 : ℝ) / 12) := by
      rw [← Real.rpow_add (by norm_num)]; push_cast; ring_nf
    have sq : ((k + 1 : ℕ) : ℝ) ^ 2 ≤ 1.002 * (k : ℝ) ^ 2 := by push_cast; nlinarith
    have pos : (0 : ℝ) ≤ 2 ^ ((k : ℝ) / 12) := by positivity
    rw [split]; nlinarith

/-- Step 3, the bound: for `k ≥ 2400` and `P ≤ k`, `(8/9)^(k/2) < 2^(-k/12) ≤ 1/(2 k^2) ≤ 1/(2 k P)`. -/
lemma step3 (k P : ℕ) (hk : 2400 ≤ k) (hP : P ≤ k) (hP1 : 1 ≤ P) :
    Real.sqrt ((8 / 9 : ℝ) ^ k) < 1 / (2 * ((k * P : ℕ) : ℝ)) := by
  have hk' : (2400 : ℝ) ≤ k := by exact_mod_cast hk
  have hkpos : (0 : ℝ) < k := by linarith
  have first : Real.sqrt ((8 / 9 : ℝ) ^ k) < 1 / (2 : ℝ) ^ ((k : ℝ) / 12) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num),
      show (k : ℝ) * (1 / 2) = 6 * ((k : ℝ) / 12) by ring, Real.rpow_mul (by norm_num),
      one_div ((2 : ℝ) ^ _), ← Real.inv_rpow (by norm_num)]
    exact Real.rpow_lt_rpow (by positivity) (by norm_num) (by positivity)
  have second := growth k hk
  have prod : ((k * P : ℕ) : ℝ) ≤ (k : ℝ) ^ 2 := by
    push_cast; rw [sq]; exact mul_le_mul_of_nonneg_left (by exact_mod_cast hP) hkpos.le
  refine first.trans_le ?_
  have hpos : 0 < k * P := Nat.mul_pos (by omega) hP1
  have : (0 : ℝ) < ((k * P : ℕ) : ℝ) := by exact_mod_cast hpos
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith

/-! ### Enlarging the number of random bits -/

/-- Two more random bits, which are ignored. -/
def pad (p : ℕ[X]) : Word → Word → Prop := fun x w =>
  R x (List.ofFn (fun j : Fin (p.eval x.length) => w.getD j false))

lemma err_pad (p : ℕ[X]) (x : Word) :
    err L (pad R p) ((p + 2).eval x.length) x = err L R (p.eval x.length) x := by
  set m := p.eval x.length
  have hm : (p + 2).eval x.length = m + 2 := by simp [m]
  unfold err
  rw [hm]
  have e := card_transfer (Fin.appendEquiv m 2)
    (fun w : Fin (m + 2) → Bool => ¬ (pad R p x (List.ofFn w) ↔ L x))
  have get : ∀ (g : Fin m → Bool) (h : Fin 2 → Bool),
      pad R p x (List.ofFn (Fin.appendEquiv m 2 (g, h))) ↔ R x (List.ofFn g) := by
    intro g h
    unfold pad
    have : (fun j : Fin (p.eval x.length) => (List.ofFn (Fin.appendEquiv m 2 (g, h))).getD j false) = g := by
      funext j
      rw [List.getD_eq_getElem?_getD, List.getElem?_ofFn]
      have hj : (j : ℕ) < m + 2 := by have := j.2; omega
      simp only [hj, ↓reduceDIte, Option.getD_some]
      simp [Fin.appendEquiv]
      exact Fin.append_left g h j
    rw [this]
  simp only [get] at e
  rw [← e]
  have : (univ.filter (fun gh : (Fin m → Bool) × (Fin 2 → Bool) => ¬ (R x (List.ofFn gh.1) ↔ L x))) =
      (univ.filter (fun g : Fin m → Bool => ¬ (R x (List.ofFn g) ↔ L x))) ×ˢ univ := by
    ext ⟨g, h⟩; simp
  rw [this, card_product, card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_bool]
  push_cast
  rw [pow_add]; field_simp; ring

/-- logic.complexity.bpp-amplify.proof. (a) The majority of `k` runs (`k` odd) errs with a
probability of at most `(8/9)^(k/2)`. (b) For every polynomial `q` the majority of
`12 (q + 1) + 13` runs has an error below `2^(-q)` (and below `1/4`); and after two ignored random bits, the
majority of `24 p + 2401` runs has an error below `1 / (2 p')`, with `p' ≥ 2`. In both cases
the new problem satisfies the conditions of `BPP`, with the polynomial `p' = k p`. -/
theorem certificate (p : ℕ[X]) (h : IsBPP L R p) :
    (∀ k : ℕ, Odd k → ∀ x : Word,
      ((Finset.univ.filter (fun g : Fin k → Fin (p.eval x.length) → Bool =>
        majWrong L R x k _ g)).card : ℝ) / (2 ^ p.eval x.length) ^ k ≤ (8 / 9 : ℝ) ^ ((k : ℝ) / 2)) ∧
    (∀ q : ℕ[X], ∃ (R' : Word → Word → Prop) (p' : ℕ[X]), IsBPP L R' p' ∧
      ∀ x : Word, err L R' (p'.eval x.length) x < (1 / 2) ^ q.eval x.length) ∧
    (∃ (R' : Word → Word → Prop) (p' : ℕ[X]), IsBPP L R' p' ∧
      ∀ x : Word, 2 ≤ p'.eval x.length ∧ err L R' (p'.eval x.length) x < 1 / (2 * p'.eval x.length)) := by
  have sqrt_rpow : ∀ k : ℕ, Real.sqrt ((8 / 9 : ℝ) ^ k) = (8 / 9 : ℝ) ^ ((k : ℝ) / 2) := by
    intro k
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; ring_nf
  refine ⟨fun k _ x => (majority L R p h x k).trans (sqrt_rpow k).le, fun q => ?_, ?_⟩
  · -- Step 2, with `q + 1` in place of `q` (so that the error is also at most `1/3`).
    let K : ℕ → ℕ := fun n => 12 * ((q + 1).eval n) + 13
    let p' : ℕ[X] := (C 12 * (q + 1) + C 13) * p
    have hp' : ∀ n, p'.eval n = K n * p.eval n := by intro n; simp [p', K]
    have bound : ∀ x : Word, err L (amp R p K) (p'.eval x.length) x < (1 / 2) ^ (q.eval x.length + 2) := by
      intro x
      rw [hp', err_amp]
      refine (majority L R p h x (K x.length)).trans_lt ?_
      have hq : (q + 1).eval x.length = q.eval x.length + 1 := by simp
      simp only [K, hq]
      set a := q.eval x.length + 1
      calc Real.sqrt ((8 / 9 : ℝ) ^ (12 * a + 13)) ≤ Real.sqrt ((8 / 9 : ℝ) ^ (12 * a + 12)) :=
            Real.sqrt_le_sqrt (pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega))
        _ = ((8 / 9 : ℝ) ^ 6) ^ (a + 1) := by
            rw [← pow_mul, show 12 * a + 12 = (6 * (a + 1)) * 2 by ring, pow_mul,
              Real.sqrt_sq (by positivity)]
        _ < (1 / 2) ^ (a + 1) := pow_lt_pow_left₀ eight_ninths (by norm_num) (by omega)
    refine ⟨amp R p K, p', (isBPP_iff L _ p').2 (fun x => ?_), fun x => ?_⟩
    · refine (bound x).le.trans ?_
      calc ((1 : ℝ) / 2) ^ (q.eval x.length + 2) ≤ (1 / 2) ^ 2 :=
            pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
        _ ≤ 1 / 3 := by norm_num
    · refine (bound x).trans_le (pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega))
  · -- Step 3: two more (ignored) random bits, then `24 p₁ + 2401` runs.
    let p₁ : ℕ[X] := p + 2
    have h₁ : IsBPP L (pad R p) p₁ := (isBPP_iff L _ _).2 (fun x => by
      rw [err_pad]; exact (isBPP_iff L R p).1 h x)
    let K : ℕ → ℕ := fun n => 24 * p₁.eval n + 2401
    let p' : ℕ[X] := (C 24 * p₁ + C 2401) * p₁
    have hp' : ∀ n, p'.eval n = K n * p₁.eval n := by intro n; simp [p', K]
    have bound : ∀ x : Word, 2 ≤ p'.eval x.length ∧
        err L (amp (pad R p) p₁ K) (p'.eval x.length) x < 1 / (2 * p'.eval x.length) := by
      intro x
      have hp1 : 2 ≤ p₁.eval x.length := by simp [p₁]
      have two : 2 ≤ p'.eval x.length := by rw [hp']; simp only [K]; nlinarith
      refine ⟨two, ?_⟩
      have hk : 2400 ≤ K x.length := by simp only [K]; omega
      have hpk : p₁.eval x.length ≤ K x.length := by simp only [K]; omega
      rw [hp', err_amp]
      have maj := majority L (pad R p) p₁ h₁ x (K x.length)
      generalize K x.length = k at maj hk hpk ⊢
      exact maj.trans_lt (step3 k _ hk hpk (by omega))
    refine ⟨amp (pad R p) p₁ K, p', (isBPP_iff L _ p').2 (fun x => ?_), bound⟩
    obtain ⟨two, b⟩ := bound x
    refine b.le.trans ?_
    have : (2 : ℝ) ≤ p'.eval x.length := by exact_mod_cast two
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith

end Arche.Lessons.Complexity.Amplify
