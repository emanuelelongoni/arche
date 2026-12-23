import Arche.Lessons.Mixing.Distance

/-! The walk on the cube `{0,1}^n` that refreshes one coordinate in each step. -/

open Matrix Finset
open Arche.Lessons.Positive.Stationary
open Arche.Lessons.Mixing.Shared Arche.Lessons.Mixing.Distance
noncomputable section
namespace Arche.Lessons.Mixing.Hypercube
variable {n : ℕ}

abbrev Cube (n : ℕ) := Fin n → Bool

/-- Choose a coordinate `i` and a value `b` uniformly, and replace the coordinate by `b`. -/
def P (n : ℕ) : Matrix (Cube n) (Cube n) ℝ :=
  Matrix.of fun x y => ∑ i : Fin n, 1 / (n : ℝ) *
    ∑ b : Bool, 1 / 2 * if y = Function.update x i b then 1 else 0

/-- The uniform distribution. -/
def unif (n : ℕ) : Cube n → ℝ := fun _ => 1 / 2 ^ n

def sgn (b : Bool) : ℝ := if b then -1 else 1

lemma sgn_sq (b : Bool) : sgn b * sgn b = 1 := by cases b <;> simp [sgn]

/-- The character `χ_A`. -/
def chi (A : Finset (Fin n)) (x : Cube n) : ℝ := ∏ i ∈ A, sgn (x i)

lemma P_mul (f : Cube n → ℝ) (x : Cube n) :
    (P n *ᵥ f) x = ∑ i : Fin n, 1 / (n : ℝ) * ∑ b : Bool, 1 / 2 * f (Function.update x i b) := by
  simp only [mulVec, dotProduct, P, Matrix.of_apply, sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  simp_rw [mul_assoc, sum_mul, mul_assoc]
  rw [← mul_sum, sum_comm]
  congr 1
  refine sum_congr rfl fun b _ => ?_
  rw [← mul_sum]
  simp

lemma chain (hn : 1 ≤ n) : Chain (P n) := by
  have n0 : (n : ℝ) ≠ 0 := by positivity
  refine ⟨fun x y => ?_, fun x => ?_⟩
  · rw [P, Matrix.of_apply]
    positivity
  · have := P_mul (fun _ => 1) x
    simp only [mulVec, dotProduct, mul_one] at this
    rw [this]
    simp [n0]

lemma unif_mem (n : ℕ) : unif n ∈ simplex (Cube n) :=
  ⟨fun _ => by unfold unif; positivity, by simp [unif]⟩

/-- Step 1 for one step: `χ_A` is multiplied by `1 - |A|/n`. -/
lemma step (hn : 1 ≤ n) (A : Finset (Fin n)) :
    P n *ᵥ chi A = (1 - (A.card : ℝ) / n) • chi A := by
  have n0 : (n : ℝ) ≠ 0 := by positivity
  funext x
  rw [P_mul]
  have e (i : Fin n) : ∑ b : Bool, 1 / 2 * chi A (Function.update x i b) =
      chi A x - if i ∈ A then chi A x else 0 := by
    by_cases h : i ∈ A
    · have u (b) : chi A (Function.update x i b) = sgn b * ∏ j ∈ A.erase i, sgn (x j) := by
        rw [chi, ← mul_prod_erase _ _ h]
        congr 1
        · simp
        · exact prod_congr rfl fun j hj => by rw [Function.update_of_ne (ne_of_mem_erase hj)]
      simp [u, h, sgn]
    · have u (b) : chi A (Function.update x i b) = chi A x :=
        prod_congr rfl fun j hj => by
          rw [Function.update_of_ne (by rintro rfl; exact h hj)]
      simp [u, h]
  simp_rw [e]
  rw [← mul_sum, sum_sub_distrib]
  simp
  field_simp

/-- Step 1: `E(χ_A(X_t))` for the walk that starts at `x`. -/
lemma expect (hn : 1 ≤ n) (A : Finset (Fin n)) (t : ℕ) (x : Cube n) :
    ∑ y, (P n ^ t) x y * chi A y = (1 - (A.card : ℝ) / n) ^ t * chi A x := by
  have e : (P n ^ t) *ᵥ chi A = ((1 - (A.card : ℝ) / n) ^ t) • chi A := by
    induction t with
    | zero => simp
    | succ k ih => rw [pow_succ', ← mulVec_mulVec, ih, mulVec_smul, step hn, smul_smul, pow_succ]
  exact congrFun e x

/-- The sum of all characters at a point. -/
lemma sum_chi (x y : Cube n) : ∑ A, chi A x * chi A y = if x = y then 2 ^ n else 0 := by
  have e : ∑ A : Finset (Fin n), chi A x * chi A y = ∏ i, (1 + sgn (x i) * sgn (y i)) := by
    rw [prod_one_add, powerset_univ]
    exact sum_congr rfl fun A _ => prod_mul_distrib.symm
  rw [e]
  split_ifs with h
  · subst h; simp [sgn_sq, one_add_one_eq_two]
  · obtain ⟨i, hi⟩ := Function.ne_iff.mp h
    refine prod_eq_zero (mem_univ i) ?_
    revert hi
    cases x i <;> cases y i <;> simp [sgn]

/-- Orthogonality of the characters. -/
lemma ortho (A B : Finset (Fin n)) : ∑ x, chi A x * chi B x = if A = B then 2 ^ n else 0 := by
  have w (A : Finset (Fin n)) (x : Cube n) : chi A x = ∏ i, if i ∈ A then sgn (x i) else 1 := by
    simp [chi]
  simp_rw [w, ← prod_mul_distrib]
  rw [← Fintype.prod_sum (fun i b => (if i ∈ A then sgn b else 1) * if i ∈ B then sgn b else 1)]
  split_ifs with h
  · subst h
    have (i : Fin n) : ∑ b : Bool, ((if i ∈ A then sgn b else 1) * if i ∈ A then sgn b else 1) = 2 := by
      by_cases h : i ∈ A <;> simp [h, sgn, one_add_one_eq_two]
    rw [prod_congr rfl fun i _ => this i]; simp
  · obtain ⟨i, hi⟩ : ∃ i, ¬ (i ∈ A ↔ i ∈ B) := by
      by_contra! c; exact h (Finset.ext c)
    refine prod_eq_zero (mem_univ i) ?_
    by_cases a : i ∈ A <;> by_cases b : i ∈ B <;> simp_all [sgn]

/-- Step 2: the probabilities as a combination of characters. -/
lemma entry (hn : 1 ≤ n) (t : ℕ) (x y : Cube n) :
    (P n ^ t) x y = 1 / 2 ^ n * ∑ A, (1 - (A.card : ℝ) / n) ^ t * (chi A x * chi A y) := by
  have e : ∑ z, (P n ^ t) x z * ∑ A, chi A z * chi A y = 2 ^ n * (P n ^ t) x y := by
    simp_rw [sum_chi]; simp [mul_comm]
  have e' : ∑ z, (P n ^ t) x z * ∑ A, chi A z * chi A y =
      ∑ A, (1 - (A.card : ℝ) / n) ^ t * (chi A x * chi A y) := by
    simp_rw [mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun A _ => ?_
    simp_rw [← mul_assoc]
    rw [← sum_mul, expect hn]
  rw [← e', e]; field_simp

/-- Addition modulo 2. -/
def add (x y : Cube n) : Cube n := fun i => xor (x i) (y i)

lemma chi_add (A : Finset (Fin n)) (x y : Cube n) : chi A x * chi A y = chi A (add x y) := by
  rw [chi, chi, ← prod_mul_distrib]
  exact prod_congr rfl fun i _ => by simp only [add]; cases x i <;> cases y i <;> simp [sgn]

def zero (n : ℕ) : Cube n := fun _ => false

lemma chi_zero (A : Finset (Fin n)) : chi A (zero n) = 1 := by simp [chi, zero, sgn]

/-- The distance does not depend on the start. -/
lemma start (hn : 1 ≤ n) (t : ℕ) (x : Cube n) :
    tv ((P n ^ t) x) (unif n) = tv ((P n ^ t) (zero n)) (unif n) := by
  have m := pow_row_mem (chain hn) t
  rw [tv_eq_half (m x) (unif_mem n), tv_eq_half (m _) (unif_mem n)]
  congr 1
  have inv : Function.Involutive (add x) := fun y => by funext i; simp [add]
  refine Fintype.sum_equiv inv.toPerm _ _ fun y => ?_
  change _ = |(P n ^ t) (zero n) (add x y) - _|
  rw [entry hn, entry hn]
  have z : add (zero n) (add x y) = add x y := by funext i; simp [add, zero]
  simp only [chi_add, z, unif]

lemma d_eq (hn : 1 ≤ n) (t : ℕ) (x : Cube n) :
    d (P n) (unif n) t = tv ((P n ^ t) x) (unif n) :=
  le_antisymm (d_le fun y => ((start hn t y).trans (start hn t x).symm).le) (row_le_d _ _ t x)

lemma rate_nonneg (hn : 1 ≤ n) (A : Finset (Fin n)) : 0 ≤ 1 - (A.card : ℝ) / n := by
  have : (A.card : ℝ) ≤ n := by exact_mod_cast (card_le_univ A).trans (by simp)
  rw [sub_nonneg, div_le_one (by positivity)]
  exact this

/-- Step 2, Cauchy and Schwarz and orthogonality. -/
lemma square (hn : 1 ≤ n) (t : ℕ) :
    4 * d (P n) (unif n) t ^ 2 ≤
      ∑ A ∈ univ.erase (∅ : Finset (Fin n)), ((1 - (A.card : ℝ) / n) ^ t) ^ 2 := by
  let φ : Finset (Fin n) → ℝ := fun A => (1 - (A.card : ℝ) / n) ^ t
  let G : Cube n → ℝ := fun x => ∑ A ∈ univ.erase (∅ : Finset (Fin n)), φ A * chi A x
  have diff (x) : (P n ^ t) (zero n) x - unif n x = 1 / 2 ^ n * G x := by
    rw [entry hn, ← add_sum_erase _ _ (mem_univ (∅ : Finset (Fin n)))]
    simp only [chi_zero, one_mul, G, φ, unif]
    simp [chi]; ring
  have half := tv_eq_half (pow_row_mem (chain hn) t (zero n)) (unif_mem n)
  rw [← d_eq hn] at half
  have two : 2 * d (P n) (unif n) t = 1 / 2 ^ n * ∑ x, |G x| := by
    rw [half, mul_sum]
    simp_rw [diff, abs_mul]
    rw [← mul_sum, ← mul_sum, ← mul_assoc]
    simp
  have cs : (∑ x, |G x|) ^ 2 ≤ 2 ^ n * ∑ x, G x ^ 2 := by
    have := sq_sum_le_card_mul_sum_sq (s := univ) (f := fun x => |G x|)
    simpa using this
  have par : ∑ x, G x ^ 2 = 2 ^ n * ∑ A ∈ univ.erase (∅ : Finset (Fin n)), φ A ^ 2 := by
    simp only [G, sq, sum_mul_sum]
    rw [sum_comm, mul_sum]
    refine sum_congr rfl fun A hA => ?_
    rw [sum_comm]
    have e (B) : ∑ x, φ A * chi A x * (φ B * chi B x) =
        φ A * φ B * if A = B then 2 ^ n else 0 := by
      rw [← ortho, mul_sum]; exact sum_congr rfl fun x _ => by ring
    simp_rw [e]
    simp only [mul_ite, mul_zero, sum_ite_eq, hA, ite_true]
    ring
  calc 4 * d (P n) (unif n) t ^ 2 = (1 / 2 ^ n) ^ 2 * (∑ x, |G x|) ^ 2 := by
        rw [← mul_pow, ← two]; ring
    _ ≤ (1 / 2 ^ n) ^ 2 * (2 ^ n * ∑ x, G x ^ 2) := mul_le_mul_of_nonneg_left cs (by positivity)
    _ = _ := by
        rw [par, ← mul_assoc, ← mul_assoc]
        have : ((1 : ℝ) / 2 ^ n) ^ 2 * 2 ^ n * 2 ^ n = 1 := by field_simp
        rw [this, one_mul]

/-- Part (a). -/
lemma upper (hn : 1 ≤ n) (c : ℝ) (t : ℕ) (ht : 1 / 2 * n * Real.log n + c * n ≤ t) :
    d (P n) (unif n) t ≤ 1 / 2 * Real.sqrt (Real.exp (Real.exp (-2 * c)) - 1) := by
  have n0 : (0 : ℝ) < n := by positivity
  let q := Real.exp (-2 * t / n)
  have term (A : Finset (Fin n)) : ((1 - (A.card : ℝ) / n) ^ t) ^ 2 ≤ ∏ _i ∈ A, q := by
    have a : 1 - (A.card : ℝ) / n ≤ Real.exp (-((A.card : ℝ) / n)) := by
      have := Real.add_one_le_exp (-((A.card : ℝ) / n)); linarith
    rw [prod_const, ← pow_mul]
    refine (pow_le_pow_left₀ (rate_nonneg hn A) a _).trans (le_of_eq ?_)
    simp only [q]
    rw [← Real.exp_natCast_mul, ← Real.exp_natCast_mul]
    congr 1; push_cast; ring
  have tot : ∑ A ∈ univ.erase (∅ : Finset (Fin n)), ((1 - (A.card : ℝ) / n) ^ t) ^ 2 ≤
      (1 + q) ^ n - 1 := by
    have e : ∑ A : Finset (Fin n), ∏ _i ∈ A, q = (1 + q) ^ n := by
      rw [← powerset_univ, ← prod_one_add]; simp
    rw [← e, ← add_sum_erase _ _ (mem_univ (∅ : Finset (Fin n))), prod_empty, add_sub_cancel_left]
    exact sum_le_sum fun A _ => term A
  have b : (1 + q) ^ n ≤ Real.exp (n * q) := by
    rw [Real.exp_natCast_mul]
    exact pow_le_pow_left₀ (by positivity) (by linarith [Real.add_one_le_exp q]) n
  have nq : n * q ≤ Real.exp (-2 * c) := by
    have : (n : ℝ) * q = Real.exp (Real.log n + -2 * t / n) := by rw [Real.exp_add, Real.exp_log n0]
    rw [this, Real.exp_le_exp]
    have : Real.log n + 2 * c ≤ 2 * t / n := by rw [le_div_iff₀ n0]; linarith
    rw [neg_mul, neg_div]; linarith
  have key := (square hn t).trans (tot.trans (sub_le_sub_right (b.trans (Real.exp_le_exp.mpr nq)) 1))
  have : 2 * d (P n) (unif n) t ≤ Real.sqrt (Real.exp (Real.exp (-2 * c)) - 1) :=
    Real.le_sqrt_of_sq_le (by nlinarith)
  linarith

/-- The function `F = ∑ (-1)^{x_i}`. -/
def F (x : Cube n) : ℝ := ∑ i, sgn (x i)

/-- The first two moments of `F` in terms of the expectations of the characters. -/
lemma moments (μ : Cube n → ℝ) :
    ∑ x, μ x * F x = ∑ i, ∑ x, μ x * chi {i} x ∧
    ∑ x, μ x * F x ^ 2 = ∑ i, ∑ j, if i = j then ∑ x, μ x else ∑ x, μ x * chi {i, j} x := by
  constructor
  · simp only [F, mul_sum, chi, prod_singleton]
    exact sum_comm
  · have e (x) : μ x * F x ^ 2 = ∑ i, ∑ j, μ x * (sgn (x i) * sgn (x j)) := by
      rw [F, sq, sum_mul_sum, mul_sum]
      exact sum_congr rfl fun i _ => mul_sum _ _ _
    simp_rw [e]
    rw [sum_comm]
    refine sum_congr rfl fun i _ => ?_
    rw [sum_comm]
    refine sum_congr rfl fun j _ => ?_
    split_ifs with h
    · subst h; simp [sgn_sq]
    · simp [chi, prod_pair h]

/-- Step 3, for the walk that starts at `0`. -/
lemma walk_moments (h2 : 2 ≤ n) (t : ℕ) :
    ∑ x, (P n ^ t) (zero n) x * F x = n * (1 - 1 / (n : ℝ)) ^ t ∧
    ∑ x, (P n ^ t) (zero n) x * F x ^ 2 ≤ n + (n * (1 - 1 / (n : ℝ)) ^ t) ^ 2 := by
  have hn : 1 ≤ n := by omega
  have n0 : (0 : ℝ) < n := by positivity
  have r2 : (2 : ℝ) ≤ n := by exact_mod_cast h2
  obtain ⟨a, b⟩ := moments ((P n ^ t) (zero n))
  rw [a, b]
  constructor
  · simp [expect hn, chi_zero]
  · have e (i j : Fin n) : (if i = j then ∑ x, (P n ^ t) (zero n) x else
        ∑ x, (P n ^ t) (zero n) x * chi {i, j} x) ≤
        (if i = j then 1 else 0) + ((1 - 1 / (n : ℝ)) ^ t) ^ 2 := by
      split_ifs with h
      · rw [(pow_row_mem (chain hn) t (zero n)).2]
        linarith [sq_nonneg ((1 - 1 / (n : ℝ)) ^ t)]
      · rw [expect hn, chi_zero, card_pair h, zero_add, mul_one, ← pow_mul, mul_comm t 2, pow_mul]
        refine pow_le_pow_left₀ ?_ ?_ t
        · rw [sub_nonneg, div_le_one n0]; exact_mod_cast h2
        · have : (1 - 1 / (n : ℝ)) ^ 2 = 1 - 2 / n + (1 / n) ^ 2 := by ring
          rw [this]; push_cast; linarith [sq_nonneg (1 / (n : ℝ))]
    refine (sum_le_sum fun i _ => sum_le_sum fun j _ => e i j).trans (le_of_eq ?_)
    simp only [sum_add_distrib]
    simp; ring

/-- Step 3, for the uniform distribution. -/
lemma unif_moments : ∑ x, unif n x * F x = 0 ∧ ∑ x, unif n x * F x ^ 2 = n := by
  have z (A : Finset (Fin n)) (h : A ≠ ∅) : ∑ x, unif n x * chi A x = 0 := by
    have := ortho A ∅
    rw [ite_eq_right h] at this
    simp only [unif, ← mul_sum]
    have e : ∑ x, chi A x = 0 := by
      rw [← this]; exact sum_congr rfl fun x _ => by rw [show chi ∅ x = 1 from prod_empty, mul_one]
    rw [e, mul_zero]
  obtain ⟨a, b⟩ := moments (unif n)
  rw [a, b, (unif_mem n).2]
  constructor
  · exact sum_eq_zero fun i _ => z _ (singleton_nonempty i).ne_empty
  · have (i j : Fin n) : (if i = j then (1 : ℝ) else ∑ x, unif n x * chi {i, j} x) =
        if i = j then 1 else 0 := by
      split_ifs with h
      · rfl
      · exact z _ (insert_nonempty _ _).ne_empty
    simp [this]

/-- Chebyshev's inequality for a finite distribution. -/
lemma chebyshev {μ : Cube n → ℝ} (hμ : μ ∈ simplex (Cube n)) (f : Cube n → ℝ) (e V a : ℝ)
    (ha : 0 < a) (h1 : ∑ x, μ x * f x = e) (h2 : ∑ x, μ x * f x ^ 2 ≤ V + e ^ 2)
    (A : Finset (Cube n)) (hA : ∀ x ∈ A, a ≤ |f x - e|) : event μ A ≤ V / a ^ 2 := by
  rw [le_div_iff₀ (by positivity), event, sum_mul]
  have v : ∑ x, μ x * (f x - e) ^ 2 ≤ V := by
    have : ∑ x, μ x * (f x - e) ^ 2 = ∑ x, μ x * f x ^ 2 - 2 * e * ∑ x, μ x * f x +
        e ^ 2 * ∑ x, μ x := by
      simp only [mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
      exact sum_congr rfl fun x _ => by ring
    rw [this, h1, hμ.2]; linarith
  refine le_trans (le_trans (sum_le_sum fun x hx => ?_) (sum_le_sum_of_subset_of_nonneg
    (subset_univ A) fun x _ _ => mul_nonneg (hμ.1 x) (sq_nonneg _))) v
  refine mul_le_mul_of_nonneg_left ?_ (hμ.1 x)
  rw [← sq_abs (f x - e)]
  exact pow_le_pow_left₀ ha.le (hA x hx) 2

/-- Step 4. -/
lemma separate (h2 : 2 ≤ n) (t : ℕ) (m : ℝ) (hm : m = n * (1 - 1 / (n : ℝ)) ^ t) (pos : 0 < m) :
    1 - 8 * n / m ^ 2 ≤ d (P n) (unif n) t := by
  have hn : 1 ≤ n := by omega
  let μ := (P n ^ t) (zero n)
  have hμ : μ ∈ simplex (Cube n) := pow_row_mem (chain hn) t (zero n)
  let B : Finset (Cube n) := univ.filter fun x => m / 2 ≤ F x
  obtain ⟨w1, w2⟩ := walk_moments h2 t
  obtain ⟨u1, u2⟩ := unif_moments (n := n)
  have a : event (unif n) B ≤ n / (m / 2) ^ 2 :=
    chebyshev (unif_mem n) F 0 n (m / 2) (by positivity) u1 (by rw [u2]; simp) B fun x hx => by
      rw [sub_zero]; exact (mem_filter.mp hx).2.trans (le_abs_self _)
  have b : event μ Bᶜ ≤ n / (m / 2) ^ 2 :=
    chebyshev hμ F m n (m / 2) (by positivity) (hm ▸ w1) (hm ▸ w2) Bᶜ fun x hx => by
      have : F x < m / 2 := by simpa [B] using hx
      rw [abs_sub_comm]; exact le_trans (by linarith) (le_abs_self _)
  have s : event μ B + event μ Bᶜ = 1 := (sum_add_sum_compl B μ).trans hμ.2
  have e : (n : ℝ) / (m / 2) ^ 2 + n / (m / 2) ^ 2 = 8 * n / m ^ 2 := by field_simp; ring
  have := (le_abs_self _).trans ((event_le_tv μ (unif n) B).trans (row_le_d (P n) (unif n) t (zero n)))
  linarith

/-- `1 - s ≥ exp (-s - s²)` for `0 ≤ s ≤ 1/2`, by the derivative of `log (1-s) + s + s²`. -/
lemma log_bound (s : ℝ) (h0 : 0 ≤ s) (h1 : s ≤ 1 / 2) : Real.exp (-s - s ^ 2) ≤ 1 - s := by
  let g : ℝ → ℝ := fun s => Real.log (1 - s) + s + s ^ 2
  have dg (s : ℝ) (h : s ≤ 1 / 2) : HasDerivAt g (s * (1 - 2 * s) / (1 - s)) s := by
    have ne : 1 - s ≠ 0 := by linarith
    have a : HasDerivAt (fun s : ℝ => 1 - s) (-1) s := by simpa using (hasDerivAt_id s).const_sub 1
    have := ((a.log ne).add (hasDerivAt_id s)).add ((hasDerivAt_id s).pow 2)
    refine this.congr_deriv ?_
    simp only [id_eq]
    field_simp
    push_cast
    ring
  have mono : MonotoneOn g (Set.Icc 0 (1 / 2)) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc _ _)
    · exact fun x hx => (dg x hx.2).continuousAt.continuousWithinAt
    · intro x hx
      rw [interior_Icc] at hx
      exact (dg x hx.2.le).differentiableAt.differentiableWithinAt
    · intro x hx
      rw [interior_Icc] at hx
      rw [(dg x hx.2.le).deriv]
      have := hx.1; have := hx.2
      exact div_nonneg (mul_nonneg (by linarith) (by linarith)) (by linarith)
  have := mono ⟨le_rfl, by norm_num⟩ ⟨h0, h1⟩ h0
  simp only [g, sub_zero, Real.log_one, add_zero] at this
  rw [← Real.le_log_iff_exp_le (by linarith)]
  norm_num at this
  linarith

/-- `8 e^{1/e} ≤ 12`. -/
lemma number : Real.exp (1 / Real.exp 1) ≤ 3 / 2 := by
  have a : 1 / Real.exp 1 ≤ 4 * 0.092 := by
    rw [div_le_iff₀ (Real.exp_pos 1)]; linarith [Real.exp_one_gt_d9]
  have b : Real.exp 0.092 ≤ 1 / 0.908 := by
    rw [le_div_iff₀ (by norm_num)]
    have := Real.add_one_le_exp (-0.092 : ℝ)
    have e : Real.exp 0.092 * Real.exp (-0.092) = 1 := by rw [← Real.exp_add]; norm_num
    nlinarith [Real.exp_pos (0.092 : ℝ)]
  calc _ ≤ Real.exp ((4 : ℕ) * 0.092) := Real.exp_le_exp.mpr (by push_cast; exact a)
    _ = Real.exp 0.092 ^ 4 := Real.exp_natCast_mul _ _
    _ ≤ (1 / 0.908) ^ 4 := pow_le_pow_left₀ (Real.exp_pos _).le b 4
    _ ≤ _ := by norm_num

/-- Part (b), step 5. -/
lemma lower (h2 : 2 ≤ n) (c : ℝ) (hc : 0 ≤ c) (t : ℕ)
    (ht : (t : ℝ) ≤ 1 / 2 * n * Real.log n - c * n) :
    1 - 12 * Real.exp (-2 * c) ≤ d (P n) (unif n) t := by
  have n0 : (0 : ℝ) < n := by positivity
  have r2 : (2 : ℝ) ≤ n := by exact_mod_cast h2
  have s1 : 1 / (n : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) r2
  let m := n * (1 - 1 / (n : ℝ)) ^ t
  have pos : 0 < m := mul_pos n0 (pow_pos (by linarith) t)
  have first : 2 * t / (n : ℝ) ≤ Real.log n - 2 * c := by rw [div_le_iff₀ n0]; linarith
  have second : 2 * t / (n : ℝ) ^ 2 ≤ 1 / Real.exp 1 := by
    have a : 2 * t / (n : ℝ) ^ 2 ≤ Real.log n / n := by
      rw [sq, ← div_div]; exact div_le_div_of_nonneg_right (by linarith) n0.le
    refine a.trans ?_
    have ep := Real.exp_pos 1
    have := Real.log_le_sub_one_of_pos (div_pos n0 ep)
    rw [Real.log_div n0.ne' ep.ne', Real.log_exp] at this
    rw [div_le_div_iff₀ n0 ep, one_mul, ← le_div_iff₀ ep]
    linarith
  have ms : n * Real.exp (2 * c) * Real.exp (-(1 / Real.exp 1)) ≤ m ^ 2 := by
    have b := pow_le_pow_left₀ (Real.exp_pos _).le (log_bound (1 / n) (by positivity) s1) (2 * t)
    rw [← Real.exp_natCast_mul] at b
    have e : m ^ 2 = n ^ 2 * (1 - 1 / (n : ℝ)) ^ (2 * t) := by simp only [m]; ring
    rw [e]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left b (by positivity))
    have l : (n : ℝ) ^ 2 = n * Real.exp (Real.log n) := by rw [Real.exp_log n0]; ring
    rw [l, mul_assoc, mul_assoc, ← Real.exp_add, ← Real.exp_add]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) n0.le
    have : ((2 * t : ℕ) : ℝ) * (-(1 / (n : ℝ)) - (1 / n) ^ 2) = -(2 * t / n) - 2 * t / n ^ 2 := by
      push_cast; ring
    rw [this]; linarith
  refine le_trans ?_ (separate h2 t m rfl pos)
  have : 8 * n / m ^ 2 ≤ 12 * Real.exp (-2 * c) := by
    rw [div_le_iff₀ (by positivity)]
    calc 8 * (n : ℝ) = 8 * n * (Real.exp (-2 * c) * Real.exp (2 * c)) *
          (Real.exp (1 / Real.exp 1) * Real.exp (-(1 / Real.exp 1))) := by
          rw [← Real.exp_add, ← Real.exp_add]; ring_nf; simp
      _ = 8 * Real.exp (1 / Real.exp 1) * Real.exp (-2 * c) *
          (n * Real.exp (2 * c) * Real.exp (-(1 / Real.exp 1))) := by ring
      _ ≤ 8 * (3 / 2) * Real.exp (-2 * c) *
          (n * Real.exp (2 * c) * Real.exp (-(1 / Real.exp 1))) := by gcongr; exact number
      _ ≤ 8 * (3 / 2) * Real.exp (-2 * c) * m ^ 2 := by gcongr
      _ = _ := by ring
  linarith

/-- The uniform distribution is stationary. -/
lemma stationary (hn : 1 ≤ n) : unif n ᵥ* P n = unif n := by
  have sym (x y) : P n x y = P n y x := by
    have := entry hn 1 x y
    rw [pow_one] at this
    rw [this]
    have := entry hn 1 y x
    rw [pow_one] at this
    rw [this]
    simp only [mul_comm]
  funext y
  simp only [vecMul, dotProduct, unif, ← mul_sum, sym _ y, (chain hn).2 y, mul_one]

/-- prob.mixing.hypercube.proof -/
theorem hypercube (hn : 1 ≤ n) :
    Chain (P n) ∧ unif n ∈ simplex (Cube n) ∧ unif n ᵥ* P n = unif n ∧
    (∀ (t : ℕ) (x : Cube n), tv ((P n ^ t) x) (unif n) = d (P n) (unif n) t) ∧
    ∀ c : ℝ, 0 ≤ c → ∀ t : ℕ,
      (1 / 2 * n * Real.log n + c * n ≤ t →
        d (P n) (unif n) t ≤ 1 / 2 * Real.sqrt (Real.exp (Real.exp (-2 * c)) - 1)) ∧
      (2 ≤ n → (t : ℝ) ≤ 1 / 2 * n * Real.log n - c * n →
        1 - 12 * Real.exp (-2 * c) ≤ d (P n) (unif n) t) :=
  ⟨chain hn, unif_mem n, stationary hn, fun t x => (d_eq hn t x).symm,
    fun c hc t => ⟨upper hn c t, fun h2 => lower h2 c hc t⟩⟩

end Arche.Lessons.Mixing.Hypercube
