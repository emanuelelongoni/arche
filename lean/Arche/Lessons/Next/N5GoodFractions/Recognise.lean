import Arche.Lessons.First.W8Digits.Matrix

/-!
An equation that shows the digits (`nt.good-fractions.recognise`).

The digits `b₀; b₁, …, bₙ` are the first `n + 1` terms of a sequence `b : ℕ → ℤ` whose terms after
the first are at least `1`; the later terms are not used. `P b (k+1) / Q b (k+1)` is
`[b₀; b₁, …, b_k]`, and index zero stores the terms at `-1`. The rule for the partial quotients of a
real number `x` is `t x 0 = x`, `a x k = ⌊t x k⌋`, `t x (k+1) = 1 / (t x k - a x k)`.

For use in other files: `expansion` (a fraction has an expansion of each parity),
`expansion_unique` (only one), `columns` (step 1), `cf_eq` (step 2), `digits_of_matrix` (step 3).
-/

namespace Arche.Lessons.Next.N5GoodFractions.Recognise

open Arche.Lessons.First.W8Digits.Finite
open Arche.Lessons.First.W8Digits.Matrix
open Arche.Lessons.First.W8Division.Euclid (exists_run run_ends)
open Arche.Lessons.ContinuedFractions.EverySequence (P Q p_eq q_eq Q_pos Q_rec)
open Arche.Lessons.Approximation.ContinuedFraction (a t p q)

noncomputable section

/-! ### The two expansions of a fraction, as sequences -/

/-- The sequence with the digits `d; l` and then ones. -/
def toSeq (d : ℤ) (l : List ℤ) : ℕ → ℤ
  | 0 => d
  | k + 1 => l.getD k 1

lemma toSeq_pos {d : ℤ} {l : List ℤ} (hl : Allowed l) (k : ℕ) : 1 ≤ toSeq d l (k + 1) := by
  change 1 ≤ l.getD k 1
  rcases Nat.lt_or_ge k l.length with h | h
  · rw [List.getD_eq_getElem _ _ h]; exact hl _ (List.getElem_mem h)
  · rw [List.getD_eq_default _ _ h]

lemma tail_toSeq (d : ℤ) (l : List ℤ) : tail (toSeq d l) 0 l.length = l := by
  apply List.ext_getElem
  · simp [tail]
  · intro i h1 h2
    simp only [tail, List.getElem_map, List.getElem_range', zero_add, one_mul]
    rw [add_comm]
    exact List.getD_eq_getElem _ _ h2

lemma allowed_tail {b : ℕ → ℤ} (hb : ∀ k, 1 ≤ b (k + 1)) (n : ℕ) : Allowed (tail b 0 n) := by
  intro d hd
  obtain ⟨j, h1, -, rfl⟩ := mem_tail hd
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' h1
  exact hb k

/-- The two expansions of `u / v` are `D` and one that is one digit longer. -/
lemma two (u : ℤ) {v : ℤ} (hv : 1 ≤ v) : ∃ D E : ℤ × List ℤ, E.2.length = D.2.length + 1 ∧
    {F : ℤ × List ℤ | Allowed F.2 ∧ value F.1 F.2 = u / v} = {D, E} := by
  obtain ⟨c, r, h⟩ := exists_run (a := u) hv
  obtain ⟨N, h1, -, hN⟩ := run_ends hv h
  exact ⟨_, _, other_length _ _, two_ways hv h hN h1⟩

/-- A fraction has an expansion with even and one with odd `n`. -/
theorem expansion (u : ℤ) {v : ℤ} (hv : 1 ≤ v) {e : ℤ} (he : e = 1 ∨ e = -1) :
    ∃ (n : ℕ) (b : ℕ → ℤ), (∀ k, 1 ≤ b (k + 1)) ∧ (-1) ^ n = e ∧ seg b 0 n = u / v := by
  obtain ⟨D, E, hl, h⟩ := two u hv
  have mk (F : ℤ × List ℤ) (hF : F ∈ ({D, E} : Set (ℤ × List ℤ))) (h1 : (-1) ^ F.2.length = e) :
      ∃ (n : ℕ) (b : ℕ → ℤ), (∀ k, 1 ≤ b (k + 1)) ∧ (-1) ^ n = e ∧ seg b 0 n = u / v := by
    rw [← h] at hF
    refine ⟨F.2.length, toSeq F.1 F.2, toSeq_pos hF.1, h1, ?_⟩
    rw [seg, tail_toSeq]; exact hF.2
  by_cases h1 : (-1) ^ D.2.length = e
  · exact mk D (by simp) h1
  · refine mk E (by simp) ?_
    rw [hl, pow_succ]
    rcases neg_one_pow_eq_or ℤ D.2.length with h2 | h2 <;> rcases he with rfl | rfl <;>
      simp_all

/-- Two expansions of one fraction whose `n` have the same parity are equal. -/
theorem expansion_unique {b c : ℕ → ℤ} (hb : ∀ k, 1 ≤ b (k + 1)) (hc : ∀ k, 1 ≤ c (k + 1))
    {n m : ℕ} (hp : (-1 : ℤ) ^ n = (-1) ^ m) {u v : ℤ} (hv : 1 ≤ v) (h1 : seg b 0 n = u / v)
    (h2 : seg c 0 m = u / v) : n = m ∧ ∀ k ≤ n, b k = c k := by
  obtain ⟨D, E, hl, h⟩ := two u hv
  have m1 : (b 0, tail b 0 n) ∈ ({D, E} : Set (ℤ × List ℤ)) := h ▸ ⟨allowed_tail hb n, h1⟩
  have m2 : (c 0, tail c 0 m) ∈ ({D, E} : Set (ℤ × List ℤ)) := h ▸ ⟨allowed_tail hc m, h2⟩
  have len (s : ℕ → ℤ) (i : ℕ) : (tail s 0 i).length = i := by simp [tail]
  have eq : (b 0, tail b 0 n) = (c 0, tail c 0 m) := by
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at m1 m2
    rcases m1 with m1 | m1 <;> rcases m2 with m2 | m2
    · rw [m1, m2]
    · rw [← m1, ← m2, len, len] at hl
      rw [hl, pow_succ] at hp
      rcases neg_one_pow_eq_or ℤ n with h | h <;> rw [h] at hp <;> norm_num at hp
    · rw [← m1, ← m2, len, len] at hl
      rw [hl, pow_succ] at hp
      rcases neg_one_pow_eq_or ℤ m with h | h <;> rw [h] at hp <;> norm_num at hp
    · rw [m1, m2]
  obtain ⟨e0, e1⟩ := Prod.mk.inj eq
  have nm : n = m := by rw [← len b n, e1, len]
  subst nm
  refine ⟨rfl, fun k hk => ?_⟩
  rcases k with _ | k
  · exact e0
  · have := List.getElem_of_eq e1 (i := k) (by rw [len]; omega)
    simpa [tail, add_comm] using this

/-! ### Step 1 -/

lemma Q_mono {b : ℕ → ℤ} (hb : ∀ k, 1 ≤ b (k + 1)) (n : ℕ) : 0 ≤ Q b n ∧ Q b n ≤ Q b (n + 1) := by
  refine ⟨(Q_pos hb n).1, ?_⟩
  rcases n with _ | n
  · simp [Q]
  · linarith [Q_rec hb n, (Q_pos hb n).1]

/-- Two fractions in lowest terms with positive denominators and the same value. -/
lemma lowest {u v x y : ℤ} (hv : 0 < v) (hy : 0 < y) (h1 : IsCoprime u v) (h2 : IsCoprime x y)
    (h : (u / v : ℝ) = x / y) : u = x ∧ v = y := by
  have hv' : (v : ℝ) ≠ 0 := by exact_mod_cast hv.ne'
  have hy' : (y : ℝ) ≠ 0 := by exact_mod_cast hy.ne'
  rw [div_eq_div_iff hv' hy'] at h
  have e : u * y = x * v := by exact_mod_cast h
  have d1 : v ∣ y := h1.symm.dvd_of_dvd_mul_left ⟨x, by rw [e]; ring⟩
  have d2 : y ∣ v := h2.symm.dvd_of_dvd_mul_left ⟨u, by rw [← e]; ring⟩
  have vy : v = y := le_antisymm (Int.le_of_dvd hy d1) (Int.le_of_dvd hv d2)
  subst vy
  exact ⟨mul_right_cancel₀ hv.ne' e, rfl⟩

/-- An expansion of `u / v`, in lowest terms, has `(u, v)` as the first column. -/
lemma first_column {b : ℕ → ℤ} (hb : ∀ k, 1 ≤ b (k + 1)) {n : ℕ} {u v : ℤ} (hv : 1 ≤ v)
    (h : IsCoprime u v) (e : seg b 0 n = u / v) : P b (n + 1) = u ∧ Q b (n + 1) = v := by
  obtain ⟨f, q1⟩ := fraction hb n
  exact lowest (by omega) (by omega) (coprime b n) h (f.symm.trans e)

/-- Step 1. The matrix is the product of the matrices of digits, and the sign is `(-1)^(n+1)`. -/
theorem columns {u u' v v' : ℤ} (hv : 1 ≤ v) (h0 : 0 ≤ v') (h1 : v' ≤ v)
    (hd : u * v' - u' * v = 1 ∨ u * v' - u' * v = -1)
    (one : v = 1 → (v' = 1 → u * v' - u' * v = 1) ∧ (v' = 0 → u * v' - u' * v = -1)) :
    ∃ (n : ℕ) (b : ℕ → ℤ), (∀ k, 1 ≤ b (k + 1)) ∧
      P b (n + 1) = u ∧ P b n = u' ∧ Q b (n + 1) = v ∧ Q b n = v' ∧
      (-1) ^ (n + 1) = u * v' - u' * v := by
  rcases eq_or_lt_of_le hv with rfl | hv2
  · obtain ⟨o1, o0⟩ := one rfl
    obtain rfl | rfl : v' = 0 ∨ v' = 1 := by omega
    · have := o0 rfl
      refine ⟨0, toSeq u [], toSeq_pos (by simp [Allowed]), rfl, ?_, rfl, rfl, by rw [this]; rfl⟩
      change 1 = u'; omega
    · have := o1 rfl
      refine ⟨1, toSeq u' [], toSeq_pos (by simp [Allowed]), ?_, rfl, ?_, rfl, by rw [this]; rfl⟩
      · change 1 * u' + 1 = u; omega
      · rfl
  · -- `u` and `v` are coprime
    have co : IsCoprime u v := by
      rcases hd with h | h
      · exact ⟨v', -u', by linarith⟩
      · exact ⟨-v', u', by linarith⟩
    obtain ⟨n, b, hb, sgn, val⟩ := expansion u hv (e := -(u * v' - u' * v)) (by omega)
    obtain ⟨eP, eQ⟩ := first_column hb hv co val
    have det := determinant b n
    have sg : (-1 : ℤ) ^ (n + 1) = u * v' - u' * v := by rw [pow_succ, sgn]; ring
    rw [eP, eQ, sg] at det
    -- no second entry is divisible by `v`
    have nd (x w : ℤ) (h : u * w - x * v = u * v' - u' * v) : ¬ v ∣ w := by
      rintro ⟨c, rfl⟩
      have : v ∣ 1 := by
        rcases hd with g | g
        · exact ⟨u * c - x, by linarith⟩
        · exact ⟨-(u * c - x), by linarith⟩
      have := Int.le_of_dvd one_pos this
      omega
    have n1 := nd _ _ det
    have n2 := nd u' v' rfl
    obtain ⟨w0, w1⟩ := Q_mono hb n
    rw [eQ] at w1
    generalize hw : Q b n = w at *
    have pw : 0 < w := lt_of_le_of_ne w0 fun h => n1 (h ▸ dvd_zero v)
    have wq : w < v := lt_of_le_of_ne w1 fun h => n1 (h ▸ dvd_refl _)
    have pv : 0 < v' := lt_of_le_of_ne h0 fun h => n2 (h ▸ dvd_zero v)
    have vq : v' < v := lt_of_le_of_ne h1 fun h => n2 (h ▸ dvd_refl _)
    have dv : v ∣ w - v' := co.symm.dvd_of_dvd_mul_left ⟨P b n - u', by linarith⟩
    have wv : w = v' := by
      have := Int.eq_zero_of_abs_lt_dvd dv (by rw [abs_lt]; constructor <;> omega)
      omega
    subst wv
    refine ⟨n, b, hb, eP, ?_, eQ, ?_, sg⟩
    · exact mul_right_cancel₀ (by omega : v ≠ 0) (by linarith : P b n * v = u' * v)
    · exact hw

/-! ### Step 2 -/

/-- `x_i`, when the `m` digits `s i, …, s (i+m-1)` are left before `ω`. -/
def X (s : ℕ → ℤ) (ω : ℝ) : ℕ → ℕ → ℝ
  | 0, _ => ω
  | m + 1, i => s i + 1 / X s ω m (i + 1)

/-- `x_i = [s i; …, s (i+m), ω]`. -/
lemma X_cf (s : ℕ → ℤ) (ω : ℝ) (m : ℕ) : ∀ i,
    X s ω (m + 1) i = cf (s i) ((tail s i m).map (↑) ++ [ω]) := by
  induction m with
  | zero => intro i; rfl
  | succ m ih => intro i; rw [X, ih (i + 1), tail_succ]; rfl

lemma X_one_lt {s : ℕ → ℤ} (hs : ∀ k, 1 ≤ s (k + 1)) {ω : ℝ} (hω : 1 < ω) (m : ℕ) :
    ∀ i, 1 ≤ i → 1 < X s ω m i := by
  induction m with
  | zero => intro i _; exact hω
  | succ m ih =>
    intro i hi
    have h1 := ih (i + 1) (by omega)
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hi
    have h2 : (1 : ℝ) ≤ s (k + 1) := by exact_mod_cast hs k
    have : 0 < 1 / X s ω m (k + 1 + 1) := by positivity
    rw [X]; linarith

/-- The column `(x_i, 1)` is a multiple of the product of the matrices times `(ω, 1)`. -/
lemma X_column {s : ℕ → ℤ} (hs : ∀ k, 1 ≤ s (k + 1)) {ω : ℝ} (hω : 1 < ω) (m : ℕ) :
    ∀ i, ∃ c : ℝ, 0 < c ∧ prod s i m 0 0 * ω + prod s i m 0 1 = c * X s ω m i ∧
      prod s i m 1 0 * ω + prod s i m 1 1 = c := by
  induction m with
  | zero => intro i; exact ⟨1, one_pos, by simp [prod, X], by simp [prod]⟩
  | succ m ih =>
    intro i
    obtain ⟨c, c0, e0, e1⟩ := ih (i + 1)
    have x0 : 0 < X s ω m (i + 1) := by linarith [X_one_lt hs hω m (i + 1) (by omega)]
    refine ⟨c * X s ω m (i + 1), by positivity, ?_, ?_⟩
    · rw [prod_left, X]
      simp only [A, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_fin_one]
      push_cast
      have : c * X s ω m (i + 1) * (s i + 1 / X s ω m (i + 1)) = s i * (c * X s ω m (i + 1)) + c := by
        field_simp
      rw [this, ← e0]
      linear_combination e1
    · rw [prod_left]
      simp only [A, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_fin_one]
      push_cast
      linear_combination e0

/-- Step 2. `[b₀; b₁, …, bₙ, ω]` is the image of `ω` under the product of the matrices. -/
theorem cf_eq {b : ℕ → ℤ} (hb : ∀ k, 1 ≤ b (k + 1)) {ω : ℝ} (hω : 1 < ω) (n : ℕ) :
    cf (b 0) ((tail b 0 n).map (↑) ++ [ω]) =
      (P b (n + 1) * ω + P b n) / (Q b (n + 1) * ω + Q b n) := by
  obtain ⟨c, c0, e0, e1⟩ := X_column hb hω (n + 1) 0
  rw [product] at e0 e1
  simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one] at e0 e1
  rw [← X_cf, e0, e1, mul_div_cancel_left₀ _ c0.ne']

/-! ### Step 3 -/

lemma P_congr {s r : ℕ → ℤ} : ∀ k, (∀ i < k, s i = r i) → P s k = P r k ∧ Q s k = Q r k
  | 0, _ => ⟨rfl, rfl⟩
  | 1, h => ⟨h 0 one_pos, rfl⟩
  | k + 2, h => by
    obtain ⟨a1, a2⟩ := P_congr (k + 1) fun i hi => h i (by omega)
    obtain ⟨b1, b2⟩ := P_congr k fun i hi => h i (by omega)
    simp only [P, Q, a1, a2, b1, b2, h (k + 1) (by omega), and_self]

/-- Step 3. If `α` is the image of `ω > 1`, then the digits are the first partial quotients of `α`,
the columns are its convergents, and `ω` is its complete quotient `α_{n+1}`. -/
theorem digits_of_matrix {b : ℕ → ℤ} (hb : ∀ k, 1 ≤ b (k + 1)) {ω : ℝ} (hω : 1 < ω) {n : ℕ} {α : ℝ}
    (h : α = (P b (n + 1) * ω + P b n) / (Q b (n + 1) * ω + Q b n)) :
    (∀ k ≤ n, a α k = b k) ∧ t α (n + 1) = ω ∧ ∀ k ≤ n + 1, p α k = P b k ∧ q α k = Q b k := by
  have x (m i : ℕ) : 1 < X b ω m (i + 1) := X_one_lt hb hω m _ (by omega)
  have fl (m i : ℕ) : ⌊X b ω (m + 1) i⌋ = b i := by
    have h1 := x m i
    have h2 : 0 < 1 / X b ω m (i + 1) := by positivity
    have h3 : 1 / X b ω m (i + 1) < 1 := (div_lt_one (by linarith)).mpr h1
    rw [X]
    exact Int.floor_eq_iff.mpr ⟨by linarith, by linarith⟩
  have T : ∀ k ≤ n + 1, t α k = X b ω (n + 1 - k) k := by
    intro k
    induction k with
    | zero => intro _; rw [Nat.sub_zero, X_cf, cf_eq hb hω, ← h]; rfl
    | succ k ih =>
      intro hk
      have e : n + 1 - k = (n + 1 - (k + 1)) + 1 := by omega
      rw [t, ih (by omega), e, fl, X, add_sub_cancel_left, one_div_one_div]
  have D : ∀ k ≤ n, a α k = b k := by
    intro k hk
    rw [a, T k (by omega), show n + 1 - k = (n - k) + 1 by omega, fl]
  refine ⟨D, by rw [T _ le_rfl, Nat.sub_self]; rfl, fun k hk => ?_⟩
  rw [p_eq, q_eq]
  exact P_congr k fun i hi => D i (by omega)

/-- `nt.good-fractions.recognise`. The matrix with the columns `(u, v)` and `(u', v')` is the product
of the matrices of digits `b₀; b₁, …, bₙ`, and `α = [b₀; b₁, …, bₙ, ω]`. If `α` is irrational, these
are its first partial quotients, `u / v` is its convergent with the number `n`, the second column is
the convergent before, and `ω = α_{n+1}`. -/
theorem recognise {u u' v v' : ℤ} (hv : 1 ≤ v) (h0 : 0 ≤ v') (h1 : v' ≤ v)
    (hd : u * v' - u' * v = 1 ∨ u * v' - u' * v = -1)
    (one : v = 1 → (v' = 1 → u * v' - u' * v = 1) ∧ (v' = 0 → u * v' - u' * v = -1))
    {ω α : ℝ} (hω : 1 < ω) (hα : α = (u * ω + u') / (v * ω + v')) :
    ∃ (n : ℕ) (b : ℕ → ℤ), (∀ k, 1 ≤ b (k + 1)) ∧
      ((List.range (n + 1)).map fun k => !![b k, 1; 1, 0]).prod = !![u, u'; v, v'] ∧
      α = cf (b 0) (((List.range' 1 n).map b).map (↑) ++ [ω]) ∧
      (Irrational α → (∀ k ≤ n, a α k = b k) ∧
        (p α (n + 1) = u ∧ q α (n + 1) = v ∧ p α n = u' ∧ q α n = v') ∧ t α (n + 1) = ω) := by
  obtain ⟨n, b, hb, rfl, rfl, rfl, rfl, -⟩ := columns hv h0 h1 hd one
  obtain ⟨D, T, C⟩ := digits_of_matrix hb hω hα
  exact ⟨n, b, hb, (matrix hb).2.1 n, hα.trans (cf_eq hb hω n).symm, fun _ =>
    ⟨D, ⟨(C _ le_rfl).1, (C _ le_rfl).2, (C n (by omega)).1, (C n (by omega)).2⟩, T⟩⟩

/-- The remark: without the condition for `v = 1` the statement is false. The matrix with the rows
`0, 1` and `1, 1` and `ω = √2` give `√2 - 1`, whose partial quotients are `0, 2, 2, …`, and the
matrix is no product of matrices of digits. -/
theorem condition_needed :
    (((0 : ℤ) * √2 + (1 : ℤ)) / ((1 : ℤ) * √2 + (1 : ℤ)) : ℝ) = √2 - 1 ∧
    a (√2 - 1) 0 = 0 ∧ (∀ k, a (√2 - 1) (k + 1) = 2) ∧
    ¬ ∃ (n : ℕ) (b : ℕ → ℤ), (∀ k, 1 ≤ b (k + 1)) ∧
      ((List.range (n + 1)).map fun k => !![b k, 1; 1, 0]).prod = !![0, 1; 1, 1] := by
  have S := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  have L : 1 < √2 := by nlinarith [Real.sqrt_nonneg 2]
  have U : √2 < 2 := by nlinarith
  have F : ⌊√2 - 1⌋ = 0 := Int.floor_eq_iff.mpr (by push_cast; constructor <;> linarith)
  have G : ⌊√2 + 1⌋ = 2 := Int.floor_eq_iff.mpr (by push_cast; constructor <;> linarith)
  have T : ∀ k, t (√2 - 1) (k + 1) = √2 + 1 := by
    have e : 1 / (√2 - 1) = √2 + 1 := by
      rw [div_eq_iff (by linarith)]; nlinarith
    intro k
    induction k with
    | zero => rw [t, t, F, Int.cast_zero, sub_zero, e]
    | succ k ih => rw [t, ih, G]; push_cast; rw [show √2 + 1 - 2 = √2 - 1 by ring, e]
  refine ⟨?_, F, fun k => by rw [a, T, G], ?_⟩
  · push_cast
    rw [div_eq_iff (by linarith)]; nlinarith
  · rintro ⟨n, b, hb, h⟩
    rw [(matrix hb).2.1 n] at h
    have h10 := congrFun (congrFun h 1) 0
    have h11 := congrFun (congrFun h 1) 1
    have h00 := congrFun (congrFun h 0) 0
    have h01 := congrFun (congrFun h 0) 1
    simp at h00 h01 h10 h11
    rcases n with _ | _ | n
    · simp [Q] at h11
    · have := hb 0
      simp only [P, Q] at h00 h01 h10
      simp at h00 h01 h10
      rw [h10, h01] at h00
      omega
    · have := Q_rec hb (n + 0)
      have := (Q_pos hb n).2
      have e : n + 1 + 1 + 1 = (n + 1) + 2 := rfl
      have := Q_rec hb (n + 1)
      simp only [e] at h10
      have h11' : Q b (n + 1 + 1) = 1 := h11
      omega

end
end Arche.Lessons.Next.N5GoodFractions.Recognise
