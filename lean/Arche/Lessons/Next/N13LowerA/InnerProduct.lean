import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.Real.Sqrt
import Arche.Lessons.LowerBounds.Fooling

/-! The inner product modulo `2`: coins hardly help. -/

namespace Arche.Lessons.Next.N13LowerA.InnerProduct

open Finset Arche.Lessons.LowerBounds.Protocol Arche.Lessons.LowerBounds.Fooling

variable {n : ℕ}

/-- The words of `n` bits. -/
abbrev Word (n : ℕ) := Fin n → Bool

/-- The remainder of `x_1 y_1 + ⋯ + x_n y_n` modulo `2`; `true` stands for `1`. -/
def ip (x y : Word n) : Bool := decide ((∑ i, (x i).toNat * (y i).toNat) % 2 = 1)

/-- The sign `(-1) ^ b`. -/
def sign (b : Bool) : ℝ := (-1) ^ b.toNat

theorem sign_ip (x y : Word n) : sign (ip x y) = ∏ i, (-1 : ℝ) ^ ((x i).toNat * (y i).toNat) := by
  rw [prod_pow_eq_pow_sum, sign, ip]
  rcases Nat.mod_two_eq_zero_or_one (∑ i, (x i).toNat * (y i).toNat) with h | h
  · rw [(Nat.even_iff.2 h).neg_one_pow]; simp [h]
  · rw [(Nat.odd_iff.2 h).neg_one_pow]; simp [h]

/-- The word `x` with the place `i` changed. -/
def change (x : Word n) (i : Fin n) : Word n := Function.update x i (!x i)

theorem sign_change (x y : Word n) (i : Fin n) :
    sign (ip (change x i) y) = sign (y i) * sign (ip x y) := by
  rw [sign_ip, sign_ip, ← mul_prod_erase _ _ (mem_univ i),
    ← mul_prod_erase _ (fun j => (-1 : ℝ) ^ ((x j).toNat * (y j).toNat)) (mem_univ i),
    prod_congr rfl fun j hj => by
      rw [show change x i j = x j from Function.update_of_ne (ne_of_mem_erase hj) _ _],
    ← mul_assoc]
  congr 1
  cases hx : x i <;> cases hy : y i <;> simp [change, sign, hx]

theorem sign_sq (b : Bool) : sign b * sign b = 1 := by cases b <;> simp [sign]

/-- Step 1. Different columns are orthogonal: the terms cancel in pairs. -/
theorem step1 (y y' : Word n) :
    ∑ x : Word n, sign (ip x y) * sign (ip x y') = if y = y' then 2 ^ n else 0 := by
  split_ifs with h
  · subst h
    simp [sign_sq]
  · obtain ⟨i, hi⟩ := Function.ne_iff.1 h
    refine sum_involution (fun x _ => change x i) (fun x _ => ?_) (fun x _ _ h => ?_)
      (fun x _ => mem_univ _) fun x _ => by simp [change]
    · rw [sign_change, sign_change]
      cases h1 : y i <;> cases h2 : y' i <;> simp_all [sign]
    · have := congrFun h i
      simp [change] at this

/-- Step 2. Part (a). -/
theorem step2 (A B : Finset (Word n)) :
    |∑ x ∈ A, ∑ y ∈ B, sign (ip x y)| ≤ √(2 ^ n * A.card * B.card) := by
  refine Real.abs_le_sqrt ?_
  calc (∑ x ∈ A, ∑ y ∈ B, sign (ip x y)) ^ 2
      ≤ A.card * ∑ x ∈ A, (∑ y ∈ B, sign (ip x y)) ^ 2 := sq_sum_le_card_mul_sum_sq
    _ ≤ A.card * ∑ x, (∑ y ∈ B, sign (ip x y)) ^ 2 := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => sq_nonneg _
    _ = A.card * ∑ y ∈ B, ∑ y' ∈ B, ∑ x, sign (ip x y) * sign (ip x y') := by
        congr 1
        simp_rw [sq, sum_mul_sum]
        rw [sum_comm]
        exact sum_congr rfl fun y _ => sum_comm
    _ = 2 ^ n * A.card * B.card := by
        simp_rw [step1]
        rw [sum_congr rfl fun y hy => by rw [sum_ite_eq, ite_eq_left hy], sum_const, nsmul_eq_mul]
        ring

/-- The probabilities of a finite probability space. -/
structure Probability (Ω : Type*) [Fintype Ω] where
  weight : Ω → ℝ
  nonneg : ∀ ω, 0 ≤ weight ω
  total : ∑ ω, weight ω = 1

/-- Two independent spaces drawn together. -/
def Probability.prod {Ω Ω' : Type*} [Fintype Ω] [Fintype Ω'] (μ : Probability Ω)
    (ν : Probability Ω') : Probability (Ω × Ω') where
  weight c := μ.weight c.1 * ν.weight c.2
  nonneg c := mul_nonneg (μ.nonneg _) (ν.nonneg _)
  total := by rw [Fintype.sum_prod_type]; simp_rw [← mul_sum, ν.total, mul_one, μ.total]

section Coins

variable {X Y Z Ω ΩA ΩB : Type*} [DecidableEq Z] [Fintype Ω] [Fintype ΩA] [Fintype ΩB]

/-- The error at `(x, y)` of a protocol with public coins. -/
def publicError (μ : Probability Ω) (P : Ω → Prot X Y Z) (f : X → Y → Z) (x : X) (y : Y) : ℝ :=
  ∑ ω ∈ univ.filter (fun ω => (P ω).run x y ≠ f x y), μ.weight ω

/-- The error at `(x, y)` of a protocol with private coins: Alice sees `x` and `α`, Bob sees `y`
and `β`, and `α` and `β` are independent. -/
def privateError (μ : Probability ΩA) (ν : Probability ΩB) (P : Prot (X × ΩA) (Y × ΩB) Z)
    (f : X → Y → Z) (x : X) (y : Y) : ℝ :=
  ∑ c ∈ univ.filter (fun c : ΩA × ΩB => P.run (x, c.1) (y, c.2) ≠ f x y),
    μ.weight c.1 * ν.weight c.2

/-- Step 3. If the error is at most `1/3` at every input, then for some outcome the answer is right
for at least two thirds of all pairs. -/
theorem step3 [Fintype X] [Fintype Y] (μ : Probability Ω) (P : Ω → Prot X Y Z) (f : X → Y → Z)
    (h : ∀ x y, publicError μ P f x y ≤ 1 / 3) :
    ∃ ω, 2 / 3 * (Fintype.card (X × Y) : ℝ) ≤
      (univ.filter fun s : X × Y => (P ω).run s.1 s.2 = f s.1 s.2).card := by
  have : Nonempty Ω := by
    by_contra hΩ
    rw [not_nonempty_iff] at hΩ
    simpa using μ.total
  -- for each pair the probability of a right answer is at least `2/3`
  have h1 : ∀ s : X × Y, 2 / 3 ≤
      ∑ ω ∈ univ.filter (fun ω => (P ω).run s.1 s.2 = f s.1 s.2), μ.weight ω := fun s => by
    have h2 := sum_filter_add_sum_filter_not univ (fun ω => (P ω).run s.1 s.2 = f s.1 s.2) μ.weight
    have h3 := h s.1 s.2
    rw [μ.total] at h2
    rw [publicError] at h3
    linarith
  -- so the expected number of the pairs with a right answer is at least `2/3` of all
  have h4 : 2 / 3 * (Fintype.card (X × Y) : ℝ) ≤ ∑ ω, μ.weight ω *
      (univ.filter fun s : X × Y => (P ω).run s.1 s.2 = f s.1 s.2).card := by
    calc 2 / 3 * (Fintype.card (X × Y) : ℝ) = ∑ _s : X × Y, (2 / 3 : ℝ) := by
          rw [sum_const, nsmul_eq_mul, card_univ, mul_comm]
      _ ≤ _ := sum_le_sum fun s _ => h1 s
      _ = _ := by
          simp_rw [sum_filter]
          rw [sum_comm]
          refine sum_congr rfl fun ω _ => ?_
          rw [← sum_filter, sum_const, nsmul_eq_mul, mul_comm]
  -- and some outcome reaches the mean
  obtain ⟨ω, -, hω⟩ := exists_max_image univ (fun ω =>
    (univ.filter fun s : X × Y => (P ω).run s.1 s.2 = f s.1 s.2).card) univ_nonempty
  refine ⟨ω, h4.trans ?_⟩
  calc _ ≤ ∑ ω', μ.weight ω' *
        ((univ.filter fun s : X × Y => (P ω).run s.1 s.2 = f s.1 s.2).card : ℝ) :=
        sum_le_sum fun ω' _ => mul_le_mul_of_nonneg_left
          (by exact_mod_cast hω ω' (mem_univ _)) (μ.nonneg _)
    _ = _ := by rw [← sum_mul, μ.total, one_mul]

end Coins

/-- Step 4, the sum over the rectangles of the leaves: the number of the right pairs minus the
number of the wrong ones is at most `√(2^n) √m 2^n`, where `m` is the number of the leaves. -/
theorem right_sub_wrong (P : Prot (Word n) (Word n) Bool) :
    ∑ s : Word n × Word n, (if P.run s.1 s.2 = ip s.1 s.2 then (1 : ℝ) else -1) ≤
      √(2 ^ n) * (√(Fintype.card P.Leaf) * 2 ^ n) := by
  classical
  choose A' B' h' using rectangle P
  let A : P.Leaf → Finset (Word n) := fun l => univ.filter (· ∈ A' l)
  let B : P.Leaf → Finset (Word n) := fun l => univ.filter (· ∈ B' l)
  have h : ∀ l, univ.filter (fun s : Word n × Word n => P.reach s.1 s.2 = l) = A l ×ˢ B l := by
    intro l; ext s; simp [A, B, h']
  -- the rectangles are disjoint and fill the whole table
  have hsum : ∑ l, ((A l).card : ℝ) * (B l).card = 2 ^ n * 2 ^ n := by
    have := card_eq_sum_card_fiberwise (f := fun s : Word n × Word n => P.reach s.1 s.2)
      (s := univ) (t := univ) fun _ _ => mem_univ _
    simp only [h, card_product, card_univ, Fintype.card_prod, Fintype.card_fun, Fintype.card_bool,
      Fintype.card_fin] at this
    exact_mod_cast this.symm
  -- on each of them the answer is constant
  have hleaf : ∀ l, ∑ s ∈ A l ×ˢ B l, (if P.run s.1 s.2 = ip s.1 s.2 then (1 : ℝ) else -1) ≤
      √(2 ^ n) * √((A l).card * (B l).card) := by
    intro l
    have h1 : ∑ s ∈ A l ×ˢ B l, (if P.run s.1 s.2 = ip s.1 s.2 then (1 : ℝ) else -1) =
        sign (P.label l) * ∑ x ∈ A l, ∑ y ∈ B l, sign (ip x y) := by
      rw [← sum_product', mul_sum]
      refine sum_congr rfl fun s hs => ?_
      rw [← h l, mem_filter] at hs
      rw [Prot.run, hs.2]
      cases P.label l <;> cases ip s.1 s.2 <;> simp [sign]
    have h2 : |sign (P.label l)| = 1 := by cases P.label l <;> simp [sign]
    rw [h1, ← Real.sqrt_mul (by positivity), ← mul_assoc]
    refine (le_abs_self _).trans ?_
    rw [abs_mul, h2, one_mul]
    exact step2 (A l) (B l)
  calc _ = ∑ l, ∑ s ∈ A l ×ˢ B l, (if P.run s.1 s.2 = ip s.1 s.2 then (1 : ℝ) else -1) := by
        simp_rw [← h]
        exact (sum_fiberwise _ _ _).symm
    _ ≤ ∑ l, √(2 ^ n) * √((A l).card * (B l).card) := sum_le_sum fun l _ => hleaf l
    _ = √(2 ^ n) * ∑ l, √1 * √(((A l).card : ℝ) * (B l).card) := by simp [mul_sum]
    _ ≤ √(2 ^ n) * (√(∑ _l : P.Leaf, (1 : ℝ)) * √(∑ l, ((A l).card : ℝ) * (B l).card)) :=
        mul_le_mul_of_nonneg_left (Real.sum_sqrt_mul_sqrt_le _ (fun _ => zero_le_one)
          fun _ => by positivity) (Real.sqrt_nonneg _)
    _ = _ := by
        rw [hsum, Real.sqrt_mul_self (by positivity), sum_const, nsmul_eq_mul, mul_one, card_univ]

/-- Step 4. A protocol with the labels `0` and `1` that is right for at least `2/3` of all pairs
costs at least `n - 3`. -/
theorem step4 (P : Prot (Word n) (Word n) Bool)
    (h : 2 / 3 * (Fintype.card (Word n × Word n) : ℝ) ≤
      (univ.filter fun s : Word n × Word n => P.run s.1 s.2 = ip s.1 s.2).card) :
    n ≤ P.cost + 3 := by
  have h1 := right_sub_wrong P
  rw [sum_ite, sum_const, sum_const, nsmul_eq_mul, nsmul_eq_mul, mul_one] at h1
  have h2 := card_filter_add_card_filter_not (s := (univ : Finset (Word n × Word n)))
    fun s => P.run s.1 s.2 = ip s.1 s.2
  have h3 : (Fintype.card (Word n × Word n) : ℝ) = 2 ^ n * 2 ^ n := by simp
  have h2' : ((univ.filter fun s : Word n × Word n => P.run s.1 s.2 = ip s.1 s.2).card : ℝ) +
      (univ.filter fun s : Word n × Word n => ¬ P.run s.1 s.2 = ip s.1 s.2).card =
        2 ^ n * 2 ^ n := by
    rw [← h3, ← card_univ]; exact_mod_cast h2
  rw [h3] at h
  have hN : (0 : ℝ) < 2 ^ n := by positivity
  -- `4 ^ n / 3 ≤ √(2 ^ n) √m 2 ^ n`
  have h4 : (2 : ℝ) ^ n * 2 ^ n / 3 ≤ √(2 ^ n) * (√(Fintype.card P.Leaf) * 2 ^ n) := by linarith
  have h5 : (2 : ℝ) ^ n / 3 ≤ √(2 ^ n) * √(Fintype.card P.Leaf) := by
    refine le_of_mul_le_mul_right ?_ hN
    linarith
  -- hence `m ≥ 2 ^ n / 9`
  have h6 := pow_le_pow_left₀ (by positivity) h5 2
  rw [mul_pow, Real.sq_sqrt hN.le, Real.sq_sqrt (by positivity)] at h6
  have h7 : (2 : ℝ) ^ n / 9 ≤ Fintype.card P.Leaf := by
    refine le_of_mul_le_mul_left ?_ hN
    linarith
  have h8 : (Fintype.card P.Leaf : ℝ) ≤ 2 ^ P.cost := by exact_mod_cast card_leaf_le P
  have h9 : (2 : ℝ) ^ n < 2 ^ (P.cost + 4) := by
    have : (0 : ℝ) < 2 ^ P.cost := by positivity
    rw [pow_add]; linarith
  have := (pow_lt_pow_iff_right₀ (one_lt_two (α := ℝ))).1 h9
  omega

section Lower

variable {Z Ω : Type*} [DecidableEq Z] [Fintype Ω]

/-- Steps 3 and 4 for public coins. The labels lie in a set that contains the values `0` and `1`;
another label is never right, so it is replaced by `0`. -/
theorem public_lower (v : Bool → Z) (hv : Function.Injective v) (μ : Probability Ω)
    (P : Ω → Prot (Word n) (Word n) Z)
    (h : ∀ x y, publicError μ P (fun x y => v (ip x y)) x y ≤ 1 / 3) {c : ℕ}
    (hc : ∀ ω, (P ω).cost ≤ c) : n ≤ c + 3 := by
  obtain ⟨ω, hω⟩ := step3 μ P _ h
  let Q : Prot (Word n) (Word n) Bool := (P ω).bind fun z => .leaf (decide (z = v true))
  have hQ : Q.cost = (P ω).cost := Prot.cost_bind _ _ (c := 0) fun _ => rfl
  have h1 : n ≤ Q.cost + 3 := by
    refine step4 Q (hω.trans ?_)
    refine Nat.cast_le.2 (card_le_card fun s hs => ?_)
    refine mem_filter.2 ⟨mem_univ _, ?_⟩
    have hs := (mem_filter.1 hs).2
    simp only [Q, Prot.run_bind, Prot.run_leaf, hs, hv.eq_iff]
    cases ip s.1 s.2 <;> rfl
  have := hc ω
  omega

end Lower

/-- `logic.lower-bounds.inner-product.proof`. Let `f(x, y)` be the remainder of `∑ x_i y_i` modulo
`2`. (a) The sum of `(-1) ^ f(x, y)` over a rectangle `A × B` is at most `√(2 ^ n |A| |B|)` in
absolute value. (b) A protocol for `f` with public or with private coins and an error of at most
`1/3` at every input costs at least `n - 3`. Without coins the cost `n + 1` is enough. -/
theorem inner_product (n : ℕ) (_hn : 1 ≤ n) :
    (∀ A B : Finset (Word n),
      |∑ x ∈ A, ∑ y ∈ B, (-1 : ℝ) ^ (ip x y).toNat| ≤ √(2 ^ n * A.card * B.card)) ∧
    (∀ (Z : Type) (_ : DecidableEq Z) (v : Bool → Z), Function.Injective v →
      (∀ (Ω : Type) (_ : Fintype Ω) (μ : Probability Ω) (P : Ω → Prot (Word n) (Word n) Z),
        (∀ x y, publicError μ P (fun x y => v (ip x y)) x y ≤ 1 / 3) →
          ∀ c : ℕ, (∀ ω, (P ω).cost ≤ c) → (n : ℤ) - 3 ≤ c) ∧
      ∀ (ΩA ΩB : Type) (_ : Fintype ΩA) (_ : Fintype ΩB) (μ : Probability ΩA)
        (ν : Probability ΩB) (P : Prot (Word n × ΩA) (Word n × ΩB) Z),
        (∀ x y, privateError μ ν P (fun x y => v (ip x y)) x y ≤ 1 / 3) →
          (n : ℤ) - 3 ≤ P.cost) ∧
    ∃ P : Prot (Word n) (Word n) Bool, P.Computes ip ∧ P.cost = n + 1 := by
  refine ⟨step2, fun Z _ v hv => ⟨fun Ω _ μ P h c hc => ?_, fun ΩA ΩB _ _ μ ν P h => ?_⟩,
    Prot.exists_send id Function.injective_id _⟩
  · have := public_lower v hv μ P h hc
    omega
  · -- both parts of the coins are drawn together
    have := public_lower v hv (μ.prod ν)
      (fun c => P.comap (fun x => (x, c.1)) fun y => (y, c.2)) (fun x y => by
        have := h x y
        simpa only [publicError, privateError, Prot.run_comap, Probability.prod] using this)
      (c := P.cost) fun c => (Prot.cost_comap _ _ P).le
    omega

end Arche.Lessons.Next.N13LowerA.InnerProduct
