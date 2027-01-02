import Arche.Lessons.First.W6Polynomials.Universal
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Nat.Fib.Basic
import Mathlib.Data.ZMod.Basic

/-!
# The Fibonacci numbers in the powers of `X`

Certificate for `ring.free.eg-fibonacci`.  The numbers `F_n` are `Nat.fib n`; the first theorem
gives the recursion and the values of the prose.  The substitution of an element of a ring for `X`
is the certified `ring.free.universal`.
-/

universe u

namespace Arche.Lessons.First.W6Polynomials.Fibonacci

open Polynomial

/-- The numbers of the prose, by the recursion and by their first values. -/
theorem numbers : Nat.fib 0 = 0 ∧ Nat.fib 1 = 1 ∧
    (∀ n, 1 ≤ n → Nat.fib (n + 1) = Nat.fib n + Nat.fib (n - 1)) ∧
    (List.range 12).map Nat.fib = [0, 1, 1, 2, 3, 5, 8, 13, 21, 34, 55, 89] := by
  refine ⟨rfl, rfl, fun n hn => ?_, by decide⟩
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [Nat.add_sub_cancel, Nat.fib_add_two, add_comm]

/-- The polynomials `q_n` of the prose: `q₁ = 0` and `q_{n+1} = X q_n + F_n`. -/
noncomputable def q : ℕ → ℤ[X]
  | 0 => 0
  | 1 => 0
  | n + 2 => X * q (n + 1) + C (Nat.fib (n + 1) : ℤ)

theorem step (f g r : ℤ[X]) :
    X * (f * X + g + r * (X ^ 2 - X - 1)) = (f + g) * X + f + (X * r + f) * (X ^ 2 - X - 1) := by
  ring

/-- One computation: the powers of `X`, by induction. -/
theorem power (n : ℕ) (hn : 1 ≤ n) :
    (X : ℤ[X]) ^ n = C (Nat.fib n : ℤ) * X + C (Nat.fib (n - 1) : ℤ) + q n * (X ^ 2 - X - 1) := by
  induction n, hn using Nat.le_induction with
  | base => simp [q]
  | succ n hn ih =>
    have hq : q (n + 1) = X * q n + C (Nat.fib n : ℤ) := by
      obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
      rfl
    rw [pow_succ', ih, step, hq, numbers.2.2.1 n hn, Nat.add_sub_cancel, Nat.cast_add, C_add]

/-- There is a homomorphism `ℤ[X] → S` with `X ↦ s`, for every element `s` of every ring. -/
theorem substitution {S : Type*} [Ring S] (s : S) : ∃ F : ℤ[X] →+* S, F X = s := by
  obtain ⟨F, -, hF⟩ := (Universal.partA (Int.castRingHom S) s).1.2
    fun r => (Int.cast_commute r s).eq.symm
  exact ⟨F, hF⟩

/-- One computation, carried out in every ring. -/
theorem everywhere {S : Type*} [Ring S] (s : S) (hs : s ^ 2 = s + 1) (n : ℕ) (hn : 1 ≤ n) :
    s ^ n = (Nat.fib n : S) * s + (Nat.fib (n - 1) : S) := by
  obtain ⟨F, hF⟩ := substitution s
  have h := congrArg F (power n hn)
  have h0 : s ^ 2 - s - 1 = 0 := by rw [hs]; abel
  simpa only [map_pow, map_add, map_mul, map_sub, map_one, hF, h0, mul_zero, add_zero,
    Int.cast_natCast, map_natCast] using h

noncomputable def α : ℝ := (1 + √5) / 2

noncomputable def β : ℝ := (1 - √5) / 2

theorem sq_five : √5 ^ 2 = (5 : ℝ) := Real.sq_sqrt (by norm_num)

theorem α_sq : α ^ 2 = α + 1 := by
  unfold α; linear_combination sq_five / 4

theorem β_sq : β ^ 2 = β + 1 := by
  unfold β; linear_combination sq_five / 4

/-- Real numbers: subtract the two equations. -/
theorem binet (n : ℕ) (hn : 1 ≤ n) : (Nat.fib n : ℝ) = (α ^ n - β ^ n) / √5 := by
  have h5 : √5 ≠ (0 : ℝ) := Real.sqrt_ne_zero'.2 (by norm_num)
  have hd : α - β = √5 := by unfold α β; ring
  rw [eq_div_iff h5, everywhere α α_sq n hn, everywhere β β_sq n hn, ← hd]
  ring

/-- The matrix `A`. -/
def A : Matrix (Fin 2) (Fin 2) ℤ := !![1, 1; 1, 0]

theorem A_sq : A ^ 2 = !![2, 1; 1, 1] ∧ A ^ 2 = A + 1 := by
  constructor <;> decide

theorem A_pow (n : ℕ) (hn : 1 ≤ n) :
    A ^ n = !![(Nat.fib n + Nat.fib (n - 1) : ℤ), Nat.fib n; Nat.fib n, Nat.fib (n - 1)] ∧
    A ^ n = !![(Nat.fib (n + 1) : ℤ), Nat.fib n; Nat.fib n, Nat.fib (n - 1)] := by
  have h : A ^ n
      = !![(Nat.fib n + Nat.fib (n - 1) : ℤ), Nat.fib n; Nat.fib n, Nat.fib (n - 1)] := by
    rw [everywhere A A_sq.2 n hn, ← Matrix.diagonal_natCast, ← Matrix.diagonal_natCast]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [A, Matrix.diagonal_mul]
  refine ⟨h, ?_⟩
  rw [h, numbers.2.2.1 n hn, Nat.cast_add]

/-- Residues modulo 11: `8ⁿ - 4ⁿ = 4F_n`. -/
theorem residues (n : ℕ) (hn : 1 ≤ n) : (8 : ZMod 11) ^ n - 4 ^ n = 4 * Nat.fib n := by
  rw [everywhere (8 : ZMod 11) (by decide) n hn, everywhere (4 : ZMod 11) (by decide) n hn]
  ring

/-- Residues modulo 11: `10` is a period. -/
theorem period (n : ℕ) (hn : 1 ≤ n) : (Nat.fib (n + 10) : ZMod 11) = Nat.fib n := by
  have h4 : (4 : ZMod 11) ^ 10 = 1 := by
    rw [show 10 = 5 * 2 from rfl, pow_mul, show (4 : ZMod 11) ^ 5 = 1 by decide, one_pow]
  have h8 : (8 : ZMod 11) ^ 10 = 1 := by
    rw [show 10 = 5 * 2 from rfl, pow_mul, show (8 : ZMod 11) ^ 5 = -1 by decide]
    decide
  have h : (4 : ZMod 11) * Nat.fib (n + 10) = 4 * Nat.fib n := by
    rw [← residues (n + 10) (by omega), ← residues n hn, pow_add, pow_add, h4, h8, mul_one,
      mul_one]
  have h3 : (3 : ZMod 11) * 4 = 1 := by decide
  calc (Nat.fib (n + 10) : ZMod 11) = 3 * (4 * Nat.fib (n + 10)) := by
        rw [← mul_assoc, h3, one_mul]
    _ = Nat.fib n := by rw [h, ← mul_assoc, h3, one_mul]

/-- The group `V` of the integer sequences with `a_{n+2} = a_{n+1} + a_n`. -/
def V : AddSubgroup (ℕ → ℤ) where
  carrier := {a | ∀ n, a (n + 2) = a (n + 1) + a n}
  add_mem' := fun {a b} ha hb n => by
    simp only [Pi.add_apply, ha n, hb n]; ring
  zero_mem' := fun n => by simp
  neg_mem' := fun {a} ha n => by
    simp only [Pi.neg_apply, ha n]; ring

/-- The map `D` that drops the first entry. -/
def D : AddMonoid.End V :=
  AddMonoidHom.mk' (fun a => ⟨fun n => a.1 (n + 1), fun n => a.2 (n + 1)⟩) fun _ _ => rfl

theorem D_apply (a : V) (n : ℕ) : (D a).1 n = a.1 (n + 1) := rfl

theorem D_sq : D ^ 2 = D + 1 := by
  rw [pow_two]
  exact AddMonoidHom.ext fun a => Subtype.ext (funext fun n => a.2 n)

theorem D_pow_apply (n : ℕ) (a : V) (k : ℕ) : ((D ^ n) a).1 k = a.1 (n + k) := by
  induction n generalizing a k with
  | zero => rw [Nat.zero_add]; rfl
  | succ n ih =>
    rw [pow_succ]
    refine (ih (D a) k).trans ?_
    rw [D_apply, Nat.add_right_comm]

theorem natCast_apply (m : ℕ) (a : V) (k : ℕ) :
    ((m : AddMonoid.End V) a).1 k = (m : ℤ) * a.1 k := by
  rw [AddMonoid.End.natCast_apply]
  simp

/-- Maps on sequences: compare the first entries of both sides. -/
theorem sequences (a : V) (n : ℕ) (hn : 1 ≤ n) :
    a.1 n = Nat.fib n * a.1 1 + Nat.fib (n - 1) * a.1 0 := by
  have h := congrArg (fun T : AddMonoid.End V => (T a).1 0) (everywhere D D_sq n hn)
  calc a.1 n = ((D ^ n) a).1 0 := (D_pow_apply n a 0).symm
    _ = ((Nat.fib n : AddMonoid.End V) (D a)).1 0 + ((Nat.fib (n - 1) : AddMonoid.End V) a).1 0 := h
    _ = _ := by rw [natCast_apply, natCast_apply, D_apply]

/-- `ring.free.eg-fibonacci`. -/
theorem fibonacci :
    -- the numbers
    (Nat.fib 0 = 0 ∧ Nat.fib 1 = 1 ∧
      (∀ n, 1 ≤ n → Nat.fib (n + 1) = Nat.fib n + Nat.fib (n - 1)) ∧
      (List.range 12).map Nat.fib = [0, 1, 1, 2, 3, 5, 8, 13, 21, 34, 55, 89]) ∧
    -- one computation
    (∀ n, 1 ≤ n → ∃ p : ℤ[X],
      X ^ n = C (Nat.fib n : ℤ) * X + C (Nat.fib (n - 1) : ℤ) + p * (X ^ 2 - X - 1)) ∧
    (∀ (S : Type u) [Ring S] (s : S), s ^ 2 = s + 1 →
      (∃! _φ : ℤ →+* S, True) ∧ (∀ (φ : ℤ →+* S) (m : ℤ), s * φ m = φ m * s) ∧
      (∃ F : ℤ[X] →+* S, F X = s) ∧
      ∀ n, 1 ≤ n → s ^ n = (Nat.fib n : S) * s + (Nat.fib (n - 1) : S)) ∧
    -- real numbers
    (((1 + √5) / 2 : ℝ) ^ 2 = (1 + √5) / 2 + 1 ∧ ((1 - √5) / 2 : ℝ) ^ 2 = (1 - √5) / 2 + 1 ∧
      ∀ n, 1 ≤ n → (Nat.fib n : ℝ) = (((1 + √5) / 2) ^ n - ((1 - √5) / 2) ^ n) / √5) ∧
    -- matrices
    (A ^ 2 = !![2, 1; 1, 1] ∧ A ^ 2 = A + 1 ∧ ∀ n, 1 ≤ n →
      A ^ n = !![(Nat.fib n + Nat.fib (n - 1) : ℤ), Nat.fib n; Nat.fib n, Nat.fib (n - 1)] ∧
      A ^ n = !![(Nat.fib (n + 1) : ℤ), Nat.fib n; Nat.fib n, Nat.fib (n - 1)]) ∧
    -- residues modulo 11
    ((4 : ZMod 11) ^ 2 = 4 + 1 ∧ (8 : ZMod 11) ^ 2 = 8 + 1 ∧
      (∀ n, 1 ≤ n → (8 : ZMod 11) ^ n - 4 ^ n = 4 * Nat.fib n) ∧
      (4 : ZMod 11) ^ 5 = 1 ∧ (8 : ZMod 11) ^ 5 = -1 ∧ (8 : ZMod 11) ^ 10 = 1 ∧
      (∀ n, 1 ≤ n → (Nat.fib (n + 10) : ZMod 11) = Nat.fib n) ∧
      Nat.fib 10 = 55 ∧ (55 : ZMod 11) = 0 ∧ Nat.fib 11 = 89 ∧ (89 : ZMod 11) = 1) ∧
    -- maps on sequences
    (D ^ 2 = D + 1 ∧
      (∀ n, 1 ≤ n →
        D ^ n = (Nat.fib n : AddMonoid.End V) * D + (Nat.fib (n - 1) : AddMonoid.End V)) ∧
      ∀ a : ℕ → ℤ, (∀ n, a (n + 2) = a (n + 1) + a n) →
        ∀ n, 1 ≤ n → a n = Nat.fib n * a 1 + Nat.fib (n - 1) * a 0) := by
  refine ⟨numbers, fun n hn => ⟨q n, power n hn⟩, fun S _ s hs => ⟨?_, ?_, substitution s,
    everywhere s hs⟩, ⟨α_sq, β_sq, binet⟩, ⟨A_sq.1, A_sq.2, A_pow⟩, ?_,
    D_sq, everywhere D D_sq, fun a ha => sequences ⟨a, ha⟩⟩
  · exact ⟨Int.castRingHom S, trivial, fun φ _ => RingHom.ext_int φ _⟩
  · intro φ m
    rw [RingHom.ext_int φ (Int.castRingHom S)]
    exact (Int.cast_commute m s).eq.symm
  · exact ⟨by decide, by decide, residues, by decide, by decide, by decide, period,
      by decide, by decide, by decide, by decide⟩

end Arche.Lessons.First.W6Polynomials.Fibonacci
