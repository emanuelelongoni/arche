import Arche.Lessons.Complexity.StraightLine
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Data.Nat.Log

/-!
# Strassen's multiplication as a straight-line program

`two` is the program of part (a). The programs `power k` of part (b) run `two` on blocks.
-/

namespace Arche.Lessons.Complexity.Strassen

open StraightLine Matrix

/-- Names of the entries of two square matrices with rows and columns in `I`. -/
abbrev Entries (I : Type) := (I × I) ⊕ (I × I)

/-- The entries of `X` and `Y` as inputs of a program. -/
def load {R I : Type*} (X Y : Matrix I I R) : (I × I) ⊕ (I × I) → R :=
  Sum.elim (fun e => X e.1 e.2) fun e => Y e.1 e.2

section TwoByTwo
/-- An entry of the first matrix as an operand. -/
abbrev a {n : ℕ} (i j : Fin 2) : Src (Entries (Fin 2)) Empty n := .input (.inl (i, j))
/-- An entry of the second matrix as an operand. -/
abbrev b {n : ℕ} (i j : Fin 2) : Src (Entries (Fin 2)) Empty n := .input (.inr (i, j))
/-- The value of an earlier instruction as an operand. -/
abbrev v {n : ℕ} (j : Fin n) : Src (Entries (Fin 2)) Empty n := .value j

/-- Step 1: the seven products of sums. Values 2, 4, 6, 8, 10, 13, 16 are `m₁, …, m₇`. -/
def products : Prog (Entries (Fin 2)) Empty 17 :=
  .step (.step (.step (.step (.step (.step (.step (.step (.step (.step (.step (.step (.step
  (.step (.step (.step (.step .nil
    .add (a 0 0) (a 1 1)) .add (b 0 0) (b 1 1)) .mul (v 0) (v 1))
    .add (a 1 0) (a 1 1)) .mul (v 3) (b 0 0))
    .sub (b 0 1) (b 1 1)) .mul (a 0 0) (v 5))
    .sub (b 1 0) (b 0 0)) .mul (a 1 1) (v 7))
    .add (a 0 0) (a 0 1)) .mul (v 9) (b 1 1))
    .sub (a 1 0) (a 0 0)) .add (b 0 0) (b 0 1)) .mul (v 11) (v 12))
    .sub (a 0 1) (a 1 1)) .add (b 1 0) (b 1 1)) .mul (v 14) (v 15)

/-- Step 1: the four entries `m₁+m₄−m₅+m₇`, `m₃+m₅`, `m₂+m₄`, `m₁−m₂+m₃+m₆`, as the values
19, 20, 21 and 24. -/
def two : Circuit (Entries (Fin 2)) Empty (Fin 2 × Fin 2) where
  size := 25
  prog := .step (.step (.step (.step (.step (.step (.step (.step products
    .add (v 2) (v 8)) .sub (v 17) (v 10)) .add (v 18) (v 16))
    .add (v 6) (v 10))
    .add (v 4) (v 8))
    .sub (v 2) (v 4)) .add (v 22) (v 6)) .add (v 23) (v 13)
  out e := v (!![19, 20; 21, 24] e.1 e.2)

lemma two_counts : two.prog.count .mul = 7 ∧ two.prog.count .add + two.prog.count .sub = 18 := by
  decide

/-- Step 1: multiply out, without the commutative law. -/
theorem seven {A : Type*} [Ring A] (X Y : Matrix (Fin 2) (Fin 2) A) (c : Empty → A)
    (e : Fin 2 × Fin 2) : two.eval c (load X Y) e = (X * Y) e.1 e.2 := by
  let m₁ := (X 0 0 + X 1 1) * (Y 0 0 + Y 1 1)
  let m₂ := (X 1 0 + X 1 1) * Y 0 0
  let m₃ := X 0 0 * (Y 0 1 - Y 1 1)
  let m₄ := X 1 1 * (Y 1 0 - Y 0 0)
  let m₅ := (X 0 0 + X 0 1) * Y 1 1
  let m₆ := (X 1 0 - X 0 0) * (Y 0 0 + Y 0 1)
  let m₇ := (X 0 1 - X 1 1) * (Y 1 0 + Y 1 1)
  have c₁₁ : two.eval c (load X Y) (0, 0) = m₁ + m₄ - m₅ + m₇ := by
    simp [two, products, Circuit.eval, Src.read, Prog.value, Op.run, load, m₁, m₄, m₅, m₇]
  have c₁₂ : two.eval c (load X Y) (0, 1) = m₃ + m₅ := by
    simp [two, products, Circuit.eval, Src.read, Prog.value, Op.run, load, m₃, m₅]
  have c₂₁ : two.eval c (load X Y) (1, 0) = m₂ + m₄ := by
    simp [two, products, Circuit.eval, Src.read, Prog.value, Op.run, load, m₂, m₄]
  have c₂₂ : two.eval c (load X Y) (1, 1) = m₁ - m₂ + m₃ + m₆ := by
    simp [two, products, Circuit.eval, Src.read, Prog.value, Op.run, load, m₁, m₂, m₃, m₆]
  obtain ⟨i, j⟩ := e
  fin_cases i <;> fin_cases j <;> simp only [Matrix.mul_apply, Fin.sum_univ_two]
  · refine c₁₁.trans ?_
    unfold m₁ m₄ m₅ m₇
    noncomm_ring
  · refine c₁₂.trans ?_
    unfold m₃ m₅
    noncomm_ring
  · refine c₂₁.trans ?_
    unfold m₂ m₄
    noncomm_ring
  · refine c₂₂.trans ?_
    unfold m₁ m₂ m₃ m₆
    noncomm_ring
    exact add_comm _ _
end TwoByTwo

/-- Step 2: the numbers `T(k)`. -/
def cost : ℕ → ℕ
| 0 => 1
| k+1 => 7 * cost k + 18 * 4^k

/-- Step 2: `T(k) = 7·7^k − 6·4^k`. -/
lemma recurrence (k : ℕ) : cost k + 6*4^k = 7*7^k := by
  induction k with
  | zero => decide
  | succ k ih =>
    rw [cost, pow_succ, pow_succ]
    linarith

open Real
/-- Step 2: the solution of the recurrence at the next power of two, with constant 49. -/
theorem operations (n : ℕ) (hn : 0 < n) :
    n ≤ 2 ^ Nat.clog 2 n ∧
    (cost (Nat.clog 2 n) : ℝ) ≤ 49 * (n : ℝ) ^ logb 2 7 := by
  obtain ⟨lo,hi⟩ := padding n hn
  refine ⟨lo,?_⟩
  let k := Nat.clog 2 n
  have b : (cost k : ℝ) ≤ 7*7^k := by
    exact_mod_cast (show cost k ≤ 7*7^k by have h := recurrence k; omega)
  have e : (2 : ℝ) ^ logb 2 7 = 7 := rpow_logb (by norm_num) (by norm_num) (by norm_num)
  have p : 0 ≤ logb 2 7 := by
    unfold logb
    exact div_nonneg (log_nonneg (by norm_num)) (log_nonneg (by norm_num))
  calc
    _ ≤ 7*7^k := b
    _ = 7*((2 : ℝ)^k)^logb 2 7 := by rw [← Real.rpow_natCast_mul (by norm_num : (0:ℝ) ≤ 2), mul_comm (k:ℝ), Real.rpow_mul (by norm_num : (0:ℝ) ≤ 2), e, Real.rpow_natCast]
    _ ≤ 7*(2*(n:ℝ))^logb 2 7 := by
      gcongr
      exact_mod_cast hi
    _ = _ := by rw [Real.mul_rpow (by norm_num) (by positivity), e]; ring

noncomputable section

/-- Entry `e` of block `t`, as an entry of the large matrices. -/
def place (k : ℕ) (t : Entries (Fin 2) × Fin (2^k) × Fin (2^k)) : Entries (Fin (2^(k+1))) :=
  t.1.map (fun u => (halves k (u.1, t.2.1), halves k (u.2, t.2.2)))
    fun u => (halves k (u.1, t.2.1), halves k (u.2, t.2.2))

/-- Step 2: the program for size `2^k`. For `2^(k+1)` run the program `two` on four blocks. The
only constant, named by `Unit`, is 0, and it is not used here. -/
def power : (k : ℕ) → Circuit (Entries (Fin (2^k))) Unit (Fin (2^k) × Fin (2^k))
  | 0 => .layer fun e => (.mul, .inl (.inl e), .inl (.inr e))
  | k+1 => ((Circuit.inputs _ _).call (place k) (Circuit.blow (power k) two.prog)).wire fun e =>
      let r := (halves k).symm e.1
      let s := (halves k).symm e.2
      .inl (.inr (Circuit.entry (two.out (r.1, s.1)), r.2, s.2))

/-- Step 2: `T(0) = 1` and `T(k+1) = 7 T(k) + 18·4^k`. -/
lemma size_power (k : ℕ) : (power k).size = cost k := by
  induction k with
  | zero => simp [power, cost]
  | succ k ih =>
    rw [power, Circuit.size_wire, Circuit.size_call, Circuit.size_blow, ih, two_counts.1,
      two_counts.2, cost]
    simp only [Circuit.size_inputs, Fintype.card_prod, Fintype.card_fin, ← mul_pow]
    norm_num

/-- The blocks of a large matrix. -/
def cut {R : Type*} {k : ℕ} (X : Matrix (Fin (2^(k+1))) (Fin (2^(k+1))) R) :
    Matrix (Fin 2) (Fin 2) (Matrix (Fin (2^k)) (Fin (2^k)) R) :=
  fun u w => fun i j => X (halves k (u, i)) (halves k (w, j))

lemma cut_mul {R : Type*} [Ring R] {k : ℕ} (X Y : Matrix (Fin (2^(k+1))) (Fin (2^(k+1))) R) :
    cut X * cut Y = cut (X * Y) := by
  ext u w i j
  rw [Matrix.mul_apply, Matrix.sum_apply]
  simp only [cut, Matrix.mul_apply]
  rw [← (halves k).sum_comp, Fintype.sum_prod_type]

/-- Step 2: these programs multiply matrices, by step 1 in the ring of blocks. -/
lemma eval_power {R : Type*} [Ring R] (k : ℕ) (X Y : Matrix (Fin (2^k)) (Fin (2^k)) R)
    (e : Fin (2^k) × Fin (2^k)) :
    (power k).eval (fun _ => 0) (load X Y) e = (X * Y) e.1 e.2 := by
  induction k with
  | zero =>
    obtain ⟨i, j⟩ := e
    rw [power, Circuit.eval_layer, Matrix.mul_apply]
    have one (l : Fin (2^0)) : l = 0 := Subsingleton.elim (α := Fin 1) _ _
    rw [show (Finset.univ : Finset (Fin (2^0))) = {0} from rfl, Finset.sum_singleton, one i, one j]
    rfl
  | succ k ih =>
    rw [power, Circuit.eval_wire, Sum.elim_inl, Circuit.eval_call_new, Circuit.eval_inputs]
    have blocks : load X Y ∘ place k =
        fun t => load (cut X) (cut Y) t.1 t.2.1 t.2.2 := by
      funext ⟨t, i, j⟩
      cases t <;> rfl
    rw [blocks, Circuit.eval_blow _ _ ih]
    set r := (halves k).symm e.1 with hr
    set s := (halves k).symm e.2 with hs
    have use := seven (cut X) (cut Y) (fun t => t.elim) (r.1, s.1)
    have look : (Circuit.entry (two.out (r.1, s.1))).elim (load (cut X) (cut Y))
        (two.prog.value (fun t => t.elim) (load (cut X) (cut Y))) =
        two.eval (fun t => t.elim) (load (cut X) (cut Y)) (r.1, s.1) := rfl
    rw [look, use, cut_mul]
    simp [cut, hr, hs]

/-- Step 2: fill up a matrix with zeros. -/
def fill (n N : ℕ) (e : Fin N × Fin N) : Option (Fin n × Fin n) :=
  if h : e.1.val < n ∧ e.2.val < n then some (⟨e.1, h.1⟩, ⟨e.2, h.2⟩) else none

/-- Step 2: the program for size `n`. The constant 0 is read outside the given matrices. -/
def square (n : ℕ) (h : n ≤ 2^Nat.clog 2 n) : Circuit (Entries (Fin n)) Unit (Fin n × Fin n) :=
  (((Circuit.inputs _ _).wire (Sum.elim
      (fun e => (fill n _ e).elim (.inr ()) fun t => .inl (.inl t))
      fun e => (fill n _ e).elim (.inr ()) fun t => .inl (.inr t))).call id
    (power (Nat.clog 2 n))).wire fun e => .inl (.inr (e.1.castLE h, e.2.castLE h))

/-- The matrix filled up with zeros. -/
def padded {R : Type*} [Zero R] {n : ℕ} (N : ℕ) (X : Matrix (Fin n) (Fin n) R) :
    Matrix (Fin N) (Fin N) R := fun i j => (fill n N (i, j)).elim 0 fun t => X t.1 t.2

lemma padded_mul {R : Type*} [Ring R] {n N : ℕ} (h : n ≤ N) (X Y : Matrix (Fin n) (Fin n) R)
    (i j : Fin n) : (padded N X * padded N Y) (i.castLE h) (j.castLE h) = (X * Y) i j := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [Matrix.mul_apply, Matrix.mul_apply, Fin.sum_univ_add]
  simp [padded, fill]

lemma eval_square {R : Type*} [Ring R] (n : ℕ) (h : n ≤ 2^Nat.clog 2 n)
    (X Y : Matrix (Fin n) (Fin n) R) (e : Fin n × Fin n) :
    (square n h).eval (fun _ => 0) (load X Y) e = (X * Y) e.1 e.2 := by
  rw [square, Circuit.eval_wire, Sum.elim_inl, Circuit.eval_call_new]
  refine Eq.trans ?_ ((eval_power _ (padded _ X) (padded _ Y) (e.1.castLE h, e.2.castLE h)).trans
    (padded_mul h X Y e.1 e.2))
  congr 1
  funext t
  rcases t with t | t <;>
  · simp only [Function.comp_apply, id_eq, Circuit.eval_wire, Sum.elim_inl, Sum.elim_inr, load,
      padded]
    cases fill n _ t <;> rfl

/-- logic.complexity.strassen.proof. (a) The program `two` multiplies `2 × 2` matrices over every
ring with 7 multiplications and 18 additions and subtractions. (b) With `C = 49` there is for
every `n ≥ 1` one program of length at most `C n^(log₂ 7)` that multiplies `n × n` matrices
over every commutative ring; its only constant is 0. -/
theorem strassen :
    (two.prog.count .mul = 7 ∧ two.prog.count .add + two.prog.count .sub = 18 ∧
      ∀ (A : Type*) [Ring A] (c : Empty → A) (X Y : Matrix (Fin 2) (Fin 2) A) (i j : Fin 2),
        two.eval c (load X Y) (i, j) = (X * Y) i j) ∧
    ∃ C : ℝ, ∀ n : ℕ, 1 ≤ n → ∃ P : Circuit (Entries (Fin n)) Unit (Fin n × Fin n),
      (P.size : ℝ) ≤ C * (n : ℝ) ^ Real.logb 2 7 ∧
      ∀ (R : Type*) [CommRing R] (X Y : Matrix (Fin n) (Fin n) R) (i j : Fin n),
        P.eval (fun _ => 0) (load X Y) (i, j) = (X * Y) i j := by
  refine ⟨⟨two_counts.1, two_counts.2, fun A _ c X Y i j => seven X Y c (i, j)⟩, 49,
    fun n hn => ?_⟩
  obtain ⟨h, bound⟩ := operations n hn
  refine ⟨square n h, ?_, fun R _ X Y i j => eval_square n h X Y (i, j)⟩
  have len : (square n h).size = cost (Nat.clog 2 n) := by
    rw [square, Circuit.size_wire, Circuit.size_call, size_power]
    simp
  rwa [len]
end

end Arche.Lessons.Complexity.Strassen
