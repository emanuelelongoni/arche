import Mathlib.Algebra.Ring.Basic
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Algebra.Order.Ring.Int
import Mathlib.Tactic.NormNum

/-! Roman III chapter 1 and Aluffi III.1.8–9. Both sources use unital rings here.
There is deliberately no Nontrivial or commutativity instance. -/

namespace Arche.ZeroDivisors

variable {R : Type*} [Ring R]

def aluffiLeft (a : R) : Prop := ∃ x : R, x ≠ 0 ∧ a * x = 0

/-- Subtract equal outputs, keeping the fixed factor on the left. -/
theorem subtractLeft (a : R) (h : ¬ aluffiLeft a) :
    Function.Injective (fun x => a * x) := by
  intro b c e
  have zero : a * (b - c) = 0 := (mul_sub a b c).trans (sub_eq_zero.mpr e)
  apply sub_eq_zero.mp
  by_contra ne
  exact h ⟨b - c, ne, zero⟩

/-- A witness collides with zero. -/
theorem collideLeft (a x : R) (hx : x ≠ 0) (e : a * x = 0) :
    ¬ Function.Injective (fun y => a * y) :=
  fun inj => hx (inj (e.trans (mul_zero a).symm))

theorem leftTest (a : R) : ¬ aluffiLeft a ↔ Function.Injective (fun x => a * x) := by
  refine ⟨subtractLeft a, ?_⟩
  rintro inj ⟨x, hx, e⟩
  exact collideLeft a x hx e inj

def romanLeft (a : R) : Prop := a ≠ 0 ∧ aluffiLeft a

/-- Zero is not a left zero divisor in Roman's sense, so the premise of the cancellation test holds for it.
Still, in a nonzero ring multiplication by zero sends 1 and 0 to the same element. -/
theorem nonzeroCase (h : (1 : R) ≠ 0) :
    aluffiLeft (0 : R) ∧ ¬ romanLeft (0 : R) ∧ ¬ Function.Injective (fun x : R => 0 * x) :=
  ⟨⟨1, h, zero_mul 1⟩, fun d => d.1 rfl, collideLeft 0 1 h (zero_mul 1)⟩

/-- Roman III, Example 1.3. -/
theorem collapse : (1 : R) = 0 ↔ ∀ x : R, x = 0 := by
  refine ⟨fun h x => ?_, fun h => h 1⟩
  calc x = x * 1 := (mul_one x).symm
       _ = x * 0 := congrArg (x * ·) h
       _ = 0 := mul_zero x

theorem singletonCase (h : (1 : R) = 0) (a : R) :
    a = 0 ∧ ¬ aluffiLeft a ∧ ¬ romanLeft a ∧ Function.Injective (fun x => a * x) := by
  have alone := collapse.mp h
  have noWitness : ¬ aluffiLeft a := by
    rintro ⟨x, hx, _⟩
    exact hx (alone x)
  exact ⟨alone a, noWitness, fun d => noWitness d.2,
    fun {b c} _ => (alone b).trans (alone c).symm⟩

/-- Aluffi III.1.8, the observation at zero, restricted to the left predicate. -/
theorem aluffiZero : aluffiLeft (0 : R) ↔ (1 : R) ≠ 0 :=
  ⟨fun witness h => (singletonCase h 0).2.1 witness, fun h => (nonzeroCase h).1⟩

theorem sameWitness (a : R) (ha : a ≠ 0) : romanLeft a ↔ aluffiLeft a :=
  ⟨fun d => d.2, fun w => ⟨ha, w⟩⟩

theorem restrictedTest (a : R) (ha : a ≠ 0) :
    Function.Injective (fun x => a * x) ↔ ¬ romanLeft a :=
  (leftTest a).symm.trans (not_congr (sameWitness a ha).symm)

theorem nonzeroTest (h : (1 : R) ≠ 0) (a : R) :
    Function.Injective (fun x => a * x) ↔ a ≠ 0 ∧ ¬ romanLeft a := by
  by_cases ha : a = 0
  · subst a
    exact ⟨fun inj => ((nonzeroCase h).2.2 inj).elim, fun d => (d.1 rfl).elim⟩
  · exact ⟨fun inj => ⟨ha, (restrictedTest a ha).mp inj⟩,
      fun d => (restrictedTest a ha).mpr d.2⟩

theorem romanTest (a : R) : Function.Injective (fun x => a * x) ↔
    ¬ romanLeft a ∧ (a ≠ 0 ∨ (1 : R) = 0) := by
  by_cases h : (1 : R) = 0
  · obtain ⟨_, _, neg, inj⟩ := singletonCase h a
    exact ⟨fun _ => ⟨neg, .inr h⟩, fun _ => inj⟩
  · rw [nonzeroTest h a]
    exact ⟨fun d => ⟨d.2, .inl d.1⟩, fun d => ⟨d.2.resolve_right h, d.1⟩⟩

def aluffiRight (a : R) : Prop := ∃ x : R, x ≠ 0 ∧ x * a = 0

def romanRight (a : R) : Prop := a ≠ 0 ∧ aluffiRight a

theorem subtractRight (a : R) (h : ¬ aluffiRight a) :
    Function.Injective (fun x => x * a) := by
  intro b c e
  have zero : (b - c) * a = 0 := (sub_mul b c a).trans (sub_eq_zero.mpr e)
  apply sub_eq_zero.mp
  by_contra ne
  exact h ⟨b - c, ne, zero⟩

theorem collideRight (a x : R) (hx : x ≠ 0) (e : x * a = 0) :
    ¬ Function.Injective (fun y => y * a) :=
  fun inj => hx (inj (e.trans (zero_mul a).symm))

theorem rightTest (a : R) : ¬ aluffiRight a ↔ Function.Injective (fun x => x * a) := by
  refine ⟨subtractRight a, ?_⟩
  rintro inj ⟨x, hx, e⟩
  exact collideRight a x hx e inj

/-- Detour. The output zero alone misses this collision on the integers. -/
theorem absolute : (∀ x : ℤ, |x| = 0 → x = 0) ∧ ¬ Function.Injective (fun x : ℤ => |x|) ∧
    |(1 : ℤ) + (-1)| = 0 ∧ |(1 : ℤ)| + |(-1 : ℤ)| = 2 := by
  refine ⟨fun _ => abs_eq_zero.mp, ?_, by norm_num, by norm_num⟩
  intro inj
  have wrong : (1 : ℤ) = -1 := inj (by norm_num)
  norm_num at wrong

abbrev Mat := Matrix (Fin 2) (Fin 2) ℤ

def P : Mat := !![1, 0; 0, 0]
def N : Mat := !![0, 0; 1, 0]
def Q : Mat := !![0, 0; 0, 1]

theorem entries : P ≠ 0 ∧ N ≠ 0 ∧ Q ≠ 0 := by
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
  · exact one_ne_zero (show (1 : ℤ) = 0 from congrArg (fun X : Mat => X 0 0) h)
  · exact one_ne_zero (show (1 : ℤ) = 0 from congrArg (fun X : Mat => X 1 0) h)
  · exact one_ne_zero (show (1 : ℤ) = 0 from congrArg (fun X : Mat => X 1 1) h)

/-- Expand the four row by column products separately in each order. -/
theorem forward : P * N = 0 := by
  rw [P, N, Matrix.mul_fin_two]
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

theorem backward : N * P = N := by
  rw [P, N, Matrix.mul_fin_two]
  rfl

/-- Right multiplication by P sends each row [u,v] to [u,0]. -/
theorem projectRow (X : Mat) (i : Fin 2) :
    (X * P) i 0 = X i 0 ∧ (X * P) i 1 = 0 := by
  constructor <;> rw [Matrix.mul_apply, Fin.sum_univ_two] <;> simp [P]

theorem column (X : Mat) : X * P = 0 ↔ ∀ i, X i 0 = 0 := by
  constructor
  · intro h i
    rw [← (projectRow X i).1, h]
    rfl
  · intro h
    ext i j
    fin_cases j
    · exact (projectRow X i).1.trans (h i)
    · exact (projectRow X i).2

theorem newWitness : Q * P = 0 := by
  apply (column Q).mpr
  intro i
  fin_cases i <;> rfl

theorem matrices :
    P ≠ 0 ∧ N ≠ 0 ∧ P * N = 0 ∧ N * P = N ∧ N * P ≠ 0 ∧ Q ≠ 0 ∧ Q * P = 0 ∧
    aluffiLeft P ∧ romanLeft P ∧ aluffiRight P ∧ romanRight P ∧
    ¬ Function.Injective (fun X => P * X) ∧ ¬ Function.Injective (fun X => X * P) := by
  obtain ⟨hp, hn, hq⟩ := entries
  have left : aluffiLeft P := ⟨N, hn, forward⟩
  have failed : N * P ≠ 0 := fun h => hn (backward.symm.trans h)
  have right : aluffiRight P := ⟨Q, hq, newWitness⟩
  exact ⟨hp, hn, forward, backward, failed, hq, newWitness,
    left, ⟨hp, left⟩, right, ⟨hp, right⟩, collideLeft P N hn forward, collideRight P Q hq newWitness⟩

end Arche.ZeroDivisors
