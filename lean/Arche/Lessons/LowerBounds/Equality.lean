import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.NumberTheory.Bertrand
import Mathlib.Algebra.Order.Ring.Star
import Arche.Lessons.LowerBounds.Fooling

/-!
# Equality with coins

The coins are finite sets with the uniform probability, so that a probability is a quotient of two
numbers of elements.
-/

namespace Arche.Lessons.LowerBounds.Equality

open Protocol Fooling

section Coins

variable {X Y Z Ω ΩA ΩB : Type*} [DecidableEq Z] [Fintype Ω] [Fintype ΩA] [Fintype ΩB]

/-- The error at `(x, y)` of a protocol with public coins: everybody sees `ω`, which is uniformly
distributed on `Ω`. -/
def publicError (P : Ω → Prot X Y Z) (f : X → Y → Z) (x : X) (y : Y) : ℚ :=
  (Finset.univ.filter fun ω => (P ω).run x y ≠ f x y).card / Fintype.card Ω

/-- The error at `(x, y)` of a protocol with private coins: Alice sees `x` and `α`, and Bob sees
`y` and `β`, where `(α, β)` is uniformly distributed on `ΩA × ΩB`. So `α` and `β` are
independent. -/
def privateError (P : Prot (X × ΩA) (Y × ΩB) Z) (f : X → Y → Z) (x : X) (y : Y) : ℚ :=
  (Finset.univ.filter fun c : ΩA × ΩB => P.run (x, c.1) (y, c.2) ≠ f x y).card /
    Fintype.card (ΩA × ΩB)

end Coins

variable {n : ℕ}

/-- The number of ones of `x` at the places in `T`, modulo `2`. -/
def bit (T : Finset (Fin n)) (x : Fin n → Bool) : Bool := decide (Odd (∑ i ∈ T, (x i).toNat))

/-- Put `l` into the set or take it out. This pairs `T` with `T ∪ {l}`. -/
def toggle (l : Fin n) (T : Finset (Fin n)) : Finset (Fin n) :=
  if l ∈ T then T.erase l else insert l T

theorem toggle_toggle (l : Fin n) (T : Finset (Fin n)) : toggle l (toggle l T) = T := by
  by_cases h : l ∈ T <;> simp [toggle, h]

theorem bit_insert {l : Fin n} {T : Finset (Fin n)} (h : l ∉ T) (x : Fin n → Bool) :
    bit (insert l T) x = xor (x l) (bit T x) := by
  rw [bit, bit, Finset.sum_insert h]
  cases x l <;> simp [Nat.odd_add, ← Nat.not_odd_iff_even]

theorem bit_toggle (l : Fin n) (T : Finset (Fin n)) (x : Fin n → Bool) :
    bit (toggle l T) x = xor (x l) (bit T x) := by
  by_cases h : l ∈ T
  · have := bit_insert (Finset.notMem_erase l T) x
    rw [Finset.insert_erase h] at this
    rw [toggle, ite_eq_left h, this]
    simp
  · rw [toggle, ite_eq_right h, bit_insert h]

/-- Step 1. If `x` and `y` differ at `l`, the bits agree for exactly one set of each pair, so for
half of all sets. -/
theorem half {x y : Fin n → Bool} {l : Fin n} (h : x l ≠ y l) :
    2 * (Finset.univ.filter fun T : Finset (Fin n) => bit T x = bit T y).card = 2 ^ n := by
  have flip : ∀ T, bit (toggle l T) x = bit (toggle l T) y ↔ ¬ bit T x = bit T y := by
    intro T
    rw [bit_toggle, bit_toggle]
    revert h
    cases x l <;> cases y l <;> cases bit T x <;> cases bit T y <;> simp
  have e : (Finset.univ.filter fun T : Finset (Fin n) => bit T x = bit T y).card =
      (Finset.univ.filter fun T : Finset (Fin n) => ¬ bit T x = bit T y).card := by
    refine Finset.card_nbij' (toggle l) (toggle l) ?_ ?_ (fun T _ => toggle_toggle l T)
      (fun T _ => toggle_toggle l T)
    · intro T hT
      have hT := (Finset.mem_filter.1 hT).2
      exact Finset.mem_filter.2 ⟨Finset.mem_univ _, fun e => (flip T).1 e hT⟩
    · intro T hT
      exact Finset.mem_filter.2 ⟨Finset.mem_univ _, (flip T).2 (Finset.mem_filter.1 hT).2⟩
  have t := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Finset (Fin n))))
    (fun T => bit T x = bit T y)
  rw [← e, Finset.card_univ, Fintype.card_finset, Fintype.card_fin] at t
  omega

/-- Step 1. The protocol for the sets `T 1, …, T k`: Alice sends `k` bits, and Bob compares. -/
def compare (k : ℕ) (T : Fin k → Finset (Fin n)) : Prot (Fin n → Bool) (Fin n → Bool) Bool :=
  Prot.answer k (fun x j => bit (T j) x) fun w y => decide (∀ j, w j = bit (T j) y)

theorem compare_run (k : ℕ) (T : Fin k → Finset (Fin n)) (x y : Fin n → Bool) :
    (compare k T).run x y = decide (∀ j, bit (T j) x = bit (T j) y) :=
  Prot.run_answer _ _ _ _ _

/-- Step 1. The error at `x ≠ y` is `2 ^ (-k)`, and at `x = y` it is `0`. -/
theorem compare_error (k : ℕ) (x y : Fin n → Bool) :
    publicError (compare k) (equality n) x y ≤ ((2 : ℚ) ^ k)⁻¹ := by
  by_cases hxy : x = y
  · subst hxy
    simp [publicError, compare_run, equality]
  · obtain ⟨l, hl⟩ := Function.ne_iff.1 hxy
    have e : (Finset.univ.filter fun T : Fin k → Finset (Fin n) =>
        (compare k T).run x y ≠ equality n x y) =
        Fintype.piFinset fun _ => Finset.univ.filter fun T => bit T x = bit T y := by
      ext T
      simp [compare_run, equality, hxy, Fintype.mem_piFinset]
    have h2 : (2 : ℚ) * (Finset.univ.filter fun T : Finset (Fin n) => bit T x = bit T y).card
        = 2 ^ n := by exact_mod_cast half hl
    rw [publicError, e, Fintype.card_piFinset, Fintype.card_fun, Fintype.card_finset,
      Fintype.card_fin, Fintype.card_fin, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    push_cast
    rw [← h2, mul_pow]
    have h3 : ((Finset.univ.filter fun T : Finset (Fin n) => bit T x = bit T y).card : ℚ) ≠ 0 := by
      intro h; rw [h, mul_zero] at h2; exact pow_ne_zero n two_ne_zero h2.symm
    apply le_of_eq
    field_simp

/-- Part (a) for every `n`. -/
theorem public_coins (n k : ℕ) :
    ∃ (Ω : Type) (_ : Fintype Ω) (_ : Nonempty Ω) (P : Ω → Prot (Fin n → Bool) (Fin n → Bool) Bool),
      (∀ ω, (P ω).cost = k + 1) ∧
      (∀ x y, publicError P (equality n) x y ≤ ((2 : ℚ) ^ k)⁻¹) ∧
      ∀ ω x, (P ω).run x x = true :=
  ⟨Fin k → Finset (Fin n), inferInstance, inferInstance, compare k,
    fun _ => Prot.cost_answer _ _ _, compare_error k, fun T x => by simp [compare_run]⟩

section Private

variable {p : ℕ} [Fact p.Prime]

/-- An element of the field with `p` elements, written with `k` bits. -/
def code (k : ℕ) (r : ZMod p) : Fin k → Bool := fun i => r.val.testBit i

theorem code_injective {k : ℕ} (hk : p ≤ 2 ^ k) : Function.Injective (code k : ZMod p → _) := by
  intro r s h
  refine ZMod.val_injective p (Nat.eq_of_testBit_eq fun i => ?_)
  by_cases hi : i < k
  · exact congrFun h ⟨i, hi⟩
  · have hb : 2 ^ k ≤ 2 ^ i := Nat.pow_le_pow_right two_pos (not_lt.1 hi)
    rw [Nat.testBit_lt_two_pow ((ZMod.val_lt r).trans_le (hk.trans hb)),
      Nat.testBit_lt_two_pow ((ZMod.val_lt s).trans_le (hk.trans hb))]

/-- The element `∑ x_i r ^ (i - 1)`, where the places are counted from `1`. -/
def value (x : Fin n → Bool) (r : ZMod p) : ZMod p :=
  ∑ i, (if x i = true then 1 else 0) * r ^ (i : ℕ)

/-- Step 2. Two different words have the same value for at most `n - 1` elements `r`. -/
theorem card_same {x y : Fin n → Bool} (h : x ≠ y) :
    (Finset.univ.filter fun r : ZMod p => value x r = value y r).card + 1 ≤ n := by
  let c : Fin n → ZMod p := fun i => (if x i = true then 1 else 0) - (if y i = true then 1 else 0)
  let q : Polynomial (ZMod p) := ∑ i : Fin n, Polynomial.C (c i) * Polynomial.X ^ (i : ℕ)
  have hdeg : q.degree < n := Polynomial.degree_sum_fin_lt c
  have hq : q ≠ 0 := by
    obtain ⟨l, hl⟩ := Function.ne_iff.1 h
    intro h0
    have h1 : q.coeff l = c l := by
      simp only [q, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
      rw [Finset.sum_eq_single l]
      · simp
      · intro i _ hi
        rw [ite_eq_right fun e => hi (Fin.ext e.symm), mul_zero]
      · simp
    rw [h0, Polynomial.coeff_zero] at h1
    revert h1 hl
    simp only [c]
    cases x l <;> cases y l <;> simp
  have hsub : (Finset.univ.filter fun r : ZMod p => value x r = value y r) ⊆ q.roots.toFinset := by
    intro r hr
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hq, Polynomial.IsRoot.def]
    have hr := (Finset.mem_filter.1 hr).2
    simp only [q, c, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_pow, Polynomial.eval_X, sub_mul, Finset.sum_sub_distrib]
    exact sub_eq_zero.2 hr
  have h1 := (Finset.card_le_card hsub).trans
    ((Multiset.toFinset_card_le _).trans (Polynomial.card_roots' q))
  have h2 := (Polynomial.natDegree_lt_iff_degree_lt hq).2 hdeg
  omega

open Classical in
/-- Step 2. Alice chooses `r` and sends `r` and the value of her word at `r`. Bob reads `r`,
computes the value of his word and compares. Only Alice uses coins. -/
noncomputable def fingerprint (n k p : ℕ) [Fact p.Prime] :
    Prot ((Fin n → Bool) × ZMod p) ((Fin n → Bool) × Unit) Bool :=
  Prot.answer (k + k)
    (fun a : (Fin n → Bool) × ZMod p => Fin.append (code k a.2) (code k (value a.1 a.2)))
    fun w (b : (Fin n → Bool) × Unit) =>
      decide (∃ r : ZMod p, w = Fin.append (code k r) (code k (value b.1 r)))

theorem fingerprint_run {k : ℕ} (hk : p ≤ 2 ^ k) (x y : Fin n → Bool) (r : ZMod p) (u : Unit) :
    (fingerprint n k p).run (x, r) (y, u) = true ↔ value x r = value y r := by
  classical
  rw [fingerprint, Prot.run_answer, decide_eq_true_eq]
  constructor
  · rintro ⟨s, h⟩
    have h1 : code k r = code k s := by
      funext i; simpa only [Fin.append_left] using congrFun h (Fin.castAdd k i)
    have h2 : code k (value x r) = code k (value y s) := by
      funext i; simpa only [Fin.append_right] using congrFun h (Fin.natAdd k i)
    rw [← code_injective hk h1] at h2
    exact code_injective hk h2
  · intro h
    exact ⟨r, by rw [h]⟩

end Private

/-- `logic.lower-bounds.equality.proof`. (a) For every `k` there is a protocol with public coins,
the cost `k + 1` and an error of at most `2 ^ (-k)`. (b) There is a protocol with private coins,
the cost `2 ⌈log₂ (6 n)⌉ + 1` and an error of less than `1 / 3`. Both never err if `x = y`. -/
theorem equality_coins {n : ℕ} (hn : 1 ≤ n) :
    (∀ k : ℕ, ∃ (Ω : Type) (_ : Fintype Ω) (_ : Nonempty Ω)
      (P : Ω → Prot (Fin n → Bool) (Fin n → Bool) Bool),
      (∀ ω, (P ω).cost = k + 1) ∧
      (∀ x y, publicError P (equality n) x y ≤ ((2 : ℚ) ^ k)⁻¹) ∧
      ∀ ω x, (P ω).run x x = true) ∧
    ∃ (ΩA ΩB : Type) (_ : Fintype ΩA) (_ : Fintype ΩB) (_ : Nonempty ΩA) (_ : Nonempty ΩB)
      (P : Prot ((Fin n → Bool) × ΩA) ((Fin n → Bool) × ΩB) Bool),
      P.cost = 2 * ⌈Real.logb 2 (6 * n)⌉₊ + 1 ∧
      (∀ x y, privateError P (equality n) x y < 1 / 3) ∧
      ∀ α β x, P.run (x, α) (x, β) = true := by
  refine ⟨public_coins n, ?_⟩
  obtain ⟨p, hp, h1, h2⟩ := Nat.exists_prime_lt_and_le_two_mul (3 * n) (by omega)
  have : Fact p.Prime := ⟨hp⟩
  have hlog : ⌈Real.logb 2 (6 * n)⌉₊ = Nat.clog 2 (6 * n) := by
    have := Real.natCeil_logb_natCast 2 (6 * n)
    push_cast at this
    exact this
  have hk : p ≤ 2 ^ Nat.clog 2 (6 * n) :=
    le_trans (by omega) (Nat.le_pow_clog one_lt_two (6 * n))
  refine ⟨ZMod p, Unit, inferInstance, inferInstance, inferInstance, inferInstance,
    fingerprint n (Nat.clog 2 (6 * n)) p, ?_, fun x y => ?_, fun r u x => ?_⟩
  · rw [hlog, fingerprint, Prot.cost_answer, two_mul]
  · by_cases hxy : x = y
    · subst hxy
      have : ∀ c : ZMod p × Unit, (fingerprint n (Nat.clog 2 (6 * n)) p).run (x, c.1) (x, c.2)
          = true := fun c => (fingerprint_run hk x x _ _).2 rfl
      simp [privateError, this, equality]
    · have hc : (Finset.univ.filter fun c : ZMod p × Unit =>
          (fingerprint n (Nat.clog 2 (6 * n)) p).run (x, c.1) (y, c.2) ≠ equality n x y).card ≤
          (Finset.univ.filter fun r : ZMod p => value x r = value y r).card := by
        refine Finset.card_le_card_of_injOn Prod.fst ?_ fun c _ d _ h => Prod.ext h rfl
        intro c hc
        have hc := (Finset.mem_filter.1 hc).2
        rw [equality, decide_eq_false hxy, Bool.ne_false_iff, fingerprint_run hk] at hc
        exact Finset.mem_filter.2 ⟨Finset.mem_univ _, hc⟩
      have hs := card_same (p := p) hxy
      have h3 : 3 * (Finset.univ.filter fun c : ZMod p × Unit =>
          (fingerprint n (Nat.clog 2 (6 * n)) p).run (x, c.1) (y, c.2) ≠ equality n x y).card
          < p := by omega
      have h4 : (3 : ℚ) * (Finset.univ.filter fun c : ZMod p × Unit =>
          (fingerprint n (Nat.clog 2 (6 * n)) p).run (x, c.1) (y, c.2) ≠ equality n x y).card
          < p := by exact_mod_cast h3
      have hp0 : (0 : ℚ) < p := by exact_mod_cast hp.pos
      rw [privateError, Fintype.card_prod, ZMod.card, Fintype.card_unit, mul_one,
        div_lt_div_iff₀ hp0 (by norm_num)]
      linarith
  · exact (fingerprint_run hk x x _ _).2 rfl

end Arche.Lessons.LowerBounds.Equality
