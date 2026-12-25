import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Tactic
import Arche.Lessons.CharPoly.Nilpotent

set_option autoImplicit false

namespace Arche.Drills.Items.HundredthPower

/-!
Certificates for the drills of `library/drills/dev.lin.annihilate.nilpotent.hundredth-power.yaml`.

The criterion `A` nilpotent iff `χ_A = t ^ n` iff `A ^ n = 0`, and the criterion by traces, are those of
`Arche.Lessons.CharPoly.Nilpotent`. A matrix acts on columns.
-/

open Polynomial Arche.Lessons.CharPoly

/-- `A` is nilpotent, in the words of the drills: `A ^ k = 0` for some `k ≥ 1`. -/
def Nilpotent {K : Type*} [Ring K] {n : ℕ} (A : Matrix (Fin n) (Fin n) K) : Prop :=
  ∃ k : ℕ, 1 ≤ k ∧ A ^ k = 0

/-- `M` is a difference `AB - BA` of matrices of the same size over the same ring. -/
def IsDifference {K : Type*} [Ring K] {n : ℕ} (M : Matrix (Fin n) (Fin n) K) : Prop :=
  ∃ A B : Matrix (Fin n) (Fin n) K, A * B - B * A = M

/-- **Which are nilpotent?** A real matrix of size `n` is nilpotent exactly if its characteristic
polynomial is `t ^ n`. The first, the third and the fifth matrix are nilpotent, the second and the
fourth are not. The characteristic polynomials are `t²`, `t² - 1`, `t²`, `t (t² + 1)` and `t³`; the
first and the third matrix have the trace and the determinant `0`; the fourth turns the plane of the
first two coordinates by a right angle and sends the third unit vector to `0`. -/
theorem which_are_nilpotent :
    let A₁ : Matrix (Fin 2) (Fin 2) ℝ := !![1, 1; -1, -1]
    let A₂ : Matrix (Fin 2) (Fin 2) ℝ := !![0, 1; 1, 0]
    let A₃ : Matrix (Fin 2) (Fin 2) ℝ := !![2, -4; 1, -2]
    let A₄ : Matrix (Fin 3) (Fin 3) ℝ := !![0, 1, 0; -1, 0, 0; 0, 0, 0]
    let A₅ : Matrix (Fin 3) (Fin 3) ℝ := !![0, 0, 0; 1, 0, 0; 1, 1, 0]
    (Nilpotent A₁ ∧ ¬ Nilpotent A₂ ∧ Nilpotent A₃ ∧ ¬ Nilpotent A₄ ∧ Nilpotent A₅) ∧
    (∀ (n : ℕ) (A : Matrix (Fin n) (Fin n) ℝ), Nilpotent A ↔ A.charpoly = X ^ n) ∧
    (A₁.charpoly = X ^ 2 ∧ A₂.charpoly = X ^ 2 - 1 ∧ A₃.charpoly = X ^ 2 ∧
      A₄.charpoly = X * (X ^ 2 + 1) ∧ A₅.charpoly = X ^ 3) ∧
    (A₁.trace = 0 ∧ A₁.det = 0 ∧ A₃.trace = 0 ∧ A₃.det = 0) ∧
    ∀ x y z : ℝ, A₄.mulVec ![x, y, z] = ![y, -x, 0] := by
  intro A₁ A₂ A₃ A₄ A₅
  have crit : ∀ (n : ℕ) (A : Matrix (Fin n) (Fin n) ℝ), Nilpotent A ↔ A.charpoly = X ^ n :=
    fun n A => (Nilpotent.criterion A).1
  have t₁ : A₁.trace = 0 := by norm_num [A₁, Matrix.trace_fin_two]
  have d₁ : A₁.det = 0 := by norm_num [A₁, Matrix.det_fin_two]
  have t₃ : A₃.trace = 0 := by norm_num [A₃, Matrix.trace_fin_two]
  have d₃ : A₃.det = 0 := by norm_num [A₃, Matrix.det_fin_two]
  have c₁ : A₁.charpoly = X ^ 2 := by simp [Matrix.charpoly_fin_two, t₁, d₁]
  have c₃ : A₃.charpoly = X ^ 2 := by simp [Matrix.charpoly_fin_two, t₃, d₃]
  have c₂ : A₂.charpoly = X ^ 2 - 1 := by
    have t : A₂.trace = 0 := by norm_num [A₂, Matrix.trace_fin_two]
    have d : A₂.det = -1 := by norm_num [A₂, Matrix.det_fin_two]
    rw [Matrix.charpoly_fin_two, t, d, C_neg, C_0, C_1]; ring
  have c₄ : A₄.charpoly = X * (X ^ 2 + 1) := by
    simp [A₄, Matrix.charpoly, Matrix.det_fin_three]; ring
  have c₅ : A₅.charpoly = X ^ 3 := by
    simp [A₅, Matrix.charpoly, Matrix.det_fin_three]; ring
  refine ⟨⟨(crit _ _).2 c₁, fun h => ?_, (crit _ _).2 c₃, fun h => ?_, (crit _ _).2 c₅⟩, crit,
    ⟨c₁, c₂, c₃, c₄, c₅⟩, ⟨t₁, d₁, t₃, d₃⟩, fun x y z => ?_⟩
  · have e := congrArg (eval 0) (c₂.symm.trans ((crit _ _).1 h))
    norm_num at e
  · have e := congrArg (eval 1) (c₄.symm.trans ((crit _ _).1 h))
    norm_num at e
  · ext i; fin_cases i <;> simp [A₄, Matrix.mulVec, dotProduct, Fin.sum_univ_three]

/-- The real matrix of size five that sends each unit vector to the one before it, and the first unit
vector to `0`. -/
def shift : Matrix (Fin 5) (Fin 5) ℝ :=
  !![0, 1, 0, 0, 0; 0, 0, 1, 0, 0; 0, 0, 0, 1, 0; 0, 0, 0, 0, 1; 0, 0, 0, 0, 0]

/-- **The seventh power is zero.** Let `A` be a real matrix of size five with `A ^ 7 = 0`. Then its
characteristic polynomial is `t ^ 5`, `A ^ 5 = 0`, `det (-I - A) = -1`, `det (I + A) = 1`, and
`I + A + A² + A³ + A⁴` is the inverse of `I - A`, on both sides. But `A ^ 4 = 0` can fail: it does for the
matrix that sends the first unit vector to `0` and each other one to the one before it. -/
theorem seventh_power :
    (∀ A : Matrix (Fin 5) (Fin 5) ℝ, A ^ 7 = 0 →
      A ^ 5 = 0 ∧ (1 + A).det = 1 ∧
      ((1 - A) * (1 + A + A ^ 2 + A ^ 3 + A ^ 4) = 1 ∧
        (1 + A + A ^ 2 + A ^ 3 + A ^ 4) * (1 - A) = 1) ∧
      A.charpoly = X ^ 5 ∧ (-1 - A).det = -1) ∧
    (¬ ∀ A : Matrix (Fin 5) (Fin 5) ℝ, A ^ 7 = 0 → A ^ 4 = 0) ∧
    (∀ a b c d e : ℝ, shift.mulVec ![a, b, c, d, e] = ![b, c, d, e, 0]) ∧
    shift ^ 7 = 0 ∧ shift ^ 4 ≠ 0 := by
  have s : ∀ a b c d e : ℝ, shift.mulVec ![a, b, c, d, e] = ![b, c, d, e, 0] := by
    intro a b c d e
    ext i; fin_cases i <;> simp [shift, Matrix.mulVec, dotProduct, Fin.sum_univ_five]
  have s4 : ∀ a b c d e : ℝ, (shift ^ 4).mulVec ![a, b, c, d, e] = ![e, 0, 0, 0, 0] := by
    intro a b c d e
    simp only [pow_succ, pow_zero, one_mul, ← Matrix.mulVec_mulVec, s]
  have s5 : shift ^ 5 = 0 := by
    refine Matrix.ext_of_mulVec_single fun i => ?_
    have e : ∀ v : Fin 5 → ℝ, v = ![v 0, v 1, v 2, v 3, v 4] := fun v => by
      ext j; fin_cases j <;> rfl
    rw [e (Pi.single i 1), pow_succ, ← Matrix.mulVec_mulVec, s, s4, Matrix.zero_mulVec]
    ext j; fin_cases j <;> rfl
  have s7 : shift ^ 7 = 0 := by rw [show 7 = 5 + 2 from rfl, pow_add, s5, zero_mul]
  have s40 : shift ^ 4 ≠ 0 := by
    intro h
    have := congrFun (s4 0 0 0 0 1) 0
    rw [h, Matrix.zero_mulVec] at this
    simp at this
  refine ⟨fun A h => ?_, fun h => s40 (h _ s7), s, s7, s40⟩
  have cp : A.charpoly = X ^ 5 := (Nilpotent.criterion A).1.1 ⟨7, by norm_num, h⟩
  have h5 : A ^ 5 = 0 := (Nilpotent.criterion A).2.1 cp
  have dn : (-1 - A).det = -1 := by
    have e := Matrix.eval_charpoly A (-1)
    rw [cp] at e
    simp only [map_neg, map_one, eval_pow, eval_X] at e
    rw [← e]; norm_num
  have dp : (1 + A).det = 1 := by
    have e : (-1 - A) = -(1 + A) := by abel
    rw [e, Matrix.det_neg] at dn
    norm_num at dn
    exact dn
  refine ⟨h5, dp, ⟨?_, ?_⟩, cp, dn⟩
  · calc _ = 1 - A ^ 5 := by noncomm_ring
      _ = 1 := by rw [h5, sub_zero]
  · calc _ = 1 - A ^ 5 := by noncomm_ring
      _ = 1 := by rw [h5, sub_zero]

/-- **Which conditions force a real matrix of size three to be nilpotent?** `tr A = tr A² = 0` does
not: the matrix that moves the three unit vectors in a circle has `A³ = I`. `tr A = tr A² = tr A³ = 0`
does. `tr A = 0 = det A` does not: take the diagonal matrix with `1, -1, 0`. If
`χ_A = (t - a)(t - b)(t - c)` with real `a, b, c`, then `tr A² = a² + b² + c²`; so `tr A² = 0` forces
`a = b = c = 0`, and `A` is nilpotent. -/
theorem which_force :
    (¬ ∀ A : Matrix (Fin 3) (Fin 3) ℝ, A.trace = 0 ∧ (A ^ 2).trace = 0 → Nilpotent A) ∧
    (∀ A : Matrix (Fin 3) (Fin 3) ℝ,
      A.trace = 0 ∧ (A ^ 2).trace = 0 ∧ (A ^ 3).trace = 0 → Nilpotent A) ∧
    (¬ ∀ A : Matrix (Fin 3) (Fin 3) ℝ, A.trace = 0 ∧ A.det = 0 → Nilpotent A) ∧
    (∀ A : Matrix (Fin 3) (Fin 3) ℝ, (A ^ 2).trace = 0 ∧
      (∃ a b c : ℝ, A.charpoly = (X - C a) * (X - C b) * (X - C c)) → Nilpotent A) ∧
    (let P : Matrix (Fin 3) (Fin 3) ℝ := !![0, 0, 1; 1, 0, 0; 0, 1, 0];
      P.trace = 0 ∧ (P ^ 2).trace = 0 ∧ P ^ 3 = 1 ∧ ¬ Nilpotent P) ∧
    (let D : Matrix (Fin 3) (Fin 3) ℝ := !![1, 0, 0; 0, -1, 0; 0, 0, 0];
      D.trace = 0 ∧ D.det = 0 ∧ ¬ Nilpotent D) ∧
    ∀ (A : Matrix (Fin 3) (Fin 3) ℝ) (a b c : ℝ),
      A.charpoly = (X - C a) * (X - C b) * (X - C c) →
      (A ^ 2).trace = a ^ 2 + b ^ 2 + c ^ 2 ∧ ((A ^ 2).trace = 0 → a = 0 ∧ b = 0 ∧ c = 0) := by
  have crit : ∀ A : Matrix (Fin 3) (Fin 3) ℝ, Nilpotent A ↔ A ^ 3 = 0 :=
    fun A => (Nilpotent.criterion A).1.trans (Nilpotent.criterion A).2
  have hP : let P : Matrix (Fin 3) (Fin 3) ℝ := !![0, 0, 1; 1, 0, 0; 0, 1, 0]
      P.trace = 0 ∧ (P ^ 2).trace = 0 ∧ P ^ 3 = 1 ∧ ¬ Nilpotent P := by
    intro P
    have h3 : P ^ 3 = 1 := by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [P, pow_succ, Matrix.mul_apply, Fin.sum_univ_three]
    refine ⟨by simp [P, Matrix.trace_fin_three], ?_, h3, fun h => ?_⟩
    · simp [P, pow_succ, Matrix.trace_fin_three]
    · exact one_ne_zero (h3.symm.trans ((crit P).1 h))
  have hD : let D : Matrix (Fin 3) (Fin 3) ℝ := !![1, 0, 0; 0, -1, 0; 0, 0, 0]
      D.trace = 0 ∧ D.det = 0 ∧ ¬ Nilpotent D := by
    intro D
    refine ⟨by simp [D, Matrix.trace_fin_three], by simp [D, Matrix.det_fin_three], fun h => ?_⟩
    have e := congrFun (congrFun ((crit D).1 h) 0) 0
    simp [D, pow_succ, Matrix.mul_apply, Fin.sum_univ_three] at e
  have sq : ∀ (A : Matrix (Fin 3) (Fin 3) ℝ) (a b c : ℝ),
      A.charpoly = (X - C a) * (X - C b) * (X - C c) →
      (A ^ 2).trace = a ^ 2 + b ^ 2 + c ^ 2 := by
    intro A a b c h
    have ev : ∀ t : ℝ, (Matrix.scalar (Fin 3) t - A).det = (t - a) * (t - b) * (t - c) := by
      intro t
      rw [← Matrix.eval_charpoly, h]; simp
    have e0 := ev 0
    have e1 := ev 1
    have e2 := ev (-1)
    simp [Matrix.det_fin_three] at e0 e1 e2
    have tr : A 0 0 + A 1 1 + A 2 2 = a + b + c := by linarith
    have mi : A 0 0 * A 1 1 + A 0 0 * A 2 2 + A 1 1 * A 2 2 - A 0 1 * A 1 0 - A 0 2 * A 2 0
        - A 1 2 * A 2 1 = a * b + a * c + b * c := by linarith
    simp only [sq, Matrix.trace_fin_three, Matrix.mul_apply, Fin.sum_univ_three]
    linear_combination (A 0 0 + A 1 1 + A 2 2 + a + b + c) * tr - 2 * mi
  have zero : ∀ a b c : ℝ, a ^ 2 + b ^ 2 + c ^ 2 = 0 → a = 0 ∧ b = 0 ∧ c = 0 := by
    intro a b c h
    refine ⟨?_, ?_, ?_⟩ <;> refine (pow_eq_zero_iff two_ne_zero).1 ?_ <;>
      linarith [sq_nonneg a, sq_nonneg b, sq_nonneg c]
  refine ⟨fun h => hP.2.2.2 (h _ ⟨hP.1, hP.2.1⟩), ?_, fun h => hD.2.2 (h _ ⟨hD.1, hD.2.1⟩), ?_,
    hP, hD, fun A a b c h => ⟨sq A a b c h, fun h0 => zero a b c ((sq A a b c h).symm.trans h0)⟩⟩
  · rintro A ⟨h1, h2, h3⟩
    have hn : IsNilpotent A := (Nilpotent.traces A).2 fun i hi hi3 => by
      interval_cases i
      · rwa [pow_one]
      · exact h2
      · exact h3
    obtain ⟨k, hk⟩ := hn
    exact ⟨k + 1, Nat.succ_pos k, by rw [pow_succ, hk, zero_mul]⟩
  · rintro A ⟨h2, a, b, c, h⟩
    obtain ⟨rfl, rfl, rfl⟩ := zero a b c ((sq A a b c h).symm.trans h2)
    refine (Nilpotent.criterion A).1.2 (h.trans ?_)
    simp only [C_0, sub_zero]; ring

/-- **The identity matrix of size six modulo a prime.** All its powers are `I`, with the trace `6`. For
a prime `p` the traces of all powers are `0` modulo `p` exactly if `p` divides `6`, that is, for `2` and
`3`; so they are for `2` and `3` and not for `5` and `7`. No power of `I` is `0`, for no prime. -/
theorem identity_of_size_six :
    let T (p : ℕ) : Prop := ∀ k : ℕ, 1 ≤ k → ((1 : Matrix (Fin 6) (Fin 6) (ZMod p)) ^ k).trace = 0
    (T 2 ∧ T 3 ∧ ¬ T 5 ∧ ¬ T 7) ∧
    ∀ p : ℕ, p.Prime →
      ((T p ↔ p ∣ 6) ∧ (p ∣ 6 ↔ p = 2 ∨ p = 3)) ∧
      ∀ k : ℕ, (1 : Matrix (Fin 6) (Fin 6) (ZMod p)) ^ k = 1 ∧
        ((1 : Matrix (Fin 6) (Fin 6) (ZMod p)) ^ k).trace = 6 ∧
        (1 : Matrix (Fin 6) (Fin 6) (ZMod p)) ^ k ≠ 0 := by
  intro T
  have tr : ∀ p k : ℕ, ((1 : Matrix (Fin 6) (Fin 6) (ZMod p)) ^ k).trace = 6 := by
    intro p k; simp [Matrix.trace_one]
  have key : ∀ p : ℕ, T p ↔ p ∣ 6 := by
    intro p
    have e : ((6 : ℕ) : ZMod p) = 0 ↔ p ∣ 6 := ZMod.natCast_eq_zero_iff 6 p
    rw [← e]
    constructor
    · intro h
      have := h 1 le_rfl
      rw [tr] at this
      exact_mod_cast this
    · intro h k _
      rw [tr]
      exact_mod_cast h
  refine ⟨⟨(key 2).2 (by norm_num), (key 3).2 (by norm_num), fun h => ?_, fun h => ?_⟩,
    fun p hp => ⟨⟨key p, ?_⟩, fun k => ⟨one_pow k, tr p k, ?_⟩⟩⟩
  · have := (key 5).1 h; omega
  · have := (key 7).1 h; omega
  · constructor
    · intro h
      have h' : p ∣ 2 * 3 := h
      rcases hp.dvd_mul.1 h' with h | h
      · exact Or.inl ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).1 h)
      · exact Or.inr ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).1 h)
    · rintro (rfl | rfl) <;> norm_num
  · have : Fact p.Prime := ⟨hp⟩
    rw [one_pow]
    exact one_ne_zero

/-- **Which real matrices of size two are differences `AB - BA`?** Exactly those of trace `0`. So the
identity and the diagonal matrix with `1, 0` are none, and the other three are, with the matrices `A` and
`B` of the explanation. For a diagonal `A` with entries `a₁, a₂` the entry of `AB - BA` in the place
`(i, j)` is `(aᵢ - aⱼ) bᵢⱼ`. -/
theorem which_are_differences :
    (¬ IsDifference !![(1 : ℝ), 0; 0, 1] ∧ IsDifference !![(1 : ℝ), 0; 0, -1] ∧
      IsDifference !![(0 : ℝ), 1; 0, 0] ∧ ¬ IsDifference !![(1 : ℝ), 0; 0, 0] ∧
      IsDifference !![(0 : ℝ), 1; 1, 0]) ∧
    (∀ M : Matrix (Fin 2) (Fin 2) ℝ, IsDifference M ↔ M.trace = 0) ∧
    (!![(0 : ℝ), 1; 0, 0] * !![0, 0; 1, 0] - !![0, 0; 1, 0] * !![0, 1; 0, 0] = !![1, 0; 0, -1] ∧
      !![(1 : ℝ), 0; 0, 0] * !![0, 1; 0, 0] - !![0, 1; 0, 0] * !![1, 0; 0, 0] = !![0, 1; 0, 0] ∧
      !![(1 : ℝ), 0; 0, 0] * !![0, 1; -1, 0] - !![0, 1; -1, 0] * !![1, 0; 0, 0]
        = !![0, 1; 1, 0]) ∧
    ∀ (a : Fin 2 → ℝ) (B : Matrix (Fin 2) (Fin 2) ℝ) (i j : Fin 2),
      (Matrix.diagonal a * B - B * Matrix.diagonal a) i j = (a i - a j) * B i j := by
  have key : ∀ M : Matrix (Fin 2) (Fin 2) ℝ, IsDifference M ↔ M.trace = 0 := by
    intro M
    constructor
    · rintro ⟨A, B, rfl⟩
      rw [Matrix.trace_sub, Matrix.trace_mul_comm, sub_self]
    · intro h
      rw [Matrix.trace_fin_two] at h
      have h' : M 1 1 = -M 0 0 := by linarith
      by_cases hy : M 0 1 = 0
      · by_cases hz : M 1 0 = 0
        · refine ⟨!![0, 1; 0, 0], !![0, 0; M 0 0, 0], ?_⟩
          ext i j; fin_cases i <;> fin_cases j <;> simp [hy, hz, h']
        · refine ⟨!![0, M 0 1; -M 1 0, 0], !![-1, M 0 0 / M 1 0; 0, 0], ?_⟩
          ext i j; fin_cases i <;> fin_cases j <;> simp [hy, h'] <;> field_simp
      · refine ⟨!![0, M 0 1; -M 1 0, 0], !![-1, 0; M 0 0 / M 0 1, 0], ?_⟩
        ext i j; fin_cases i <;> fin_cases j <;> simp [h'] <;> field_simp
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, key, ⟨?_, ?_, ?_⟩, fun a B i j => ?_⟩
  any_goals (rw [key, Matrix.trace_fin_two]; norm_num)
  any_goals (ext i j; fin_cases i <;> fin_cases j <;> norm_num [Matrix.mul_apply])
  rw [Matrix.sub_apply, Matrix.diagonal_mul, Matrix.mul_diagonal]; ring

/-- The derivative on the combinations of `1, x, x², x³, x⁴` modulo five, in this basis. -/
def derivativeMatrix : Matrix (Fin 5) (Fin 5) (ZMod 5) :=
  !![0, 1, 0, 0, 0; 0, 0, 2, 0, 0; 0, 0, 0, 3, 0; 0, 0, 0, 0, 4; 0, 0, 0, 0, 0]

/-- Multiplication by `x` on the combinations of `1, x, x², x³, x⁴` modulo five, where `x⁵` counts as
`0`, in this basis. -/
def timesX : Matrix (Fin 5) (Fin 5) (ZMod 5) :=
  !![0, 0, 0, 0, 0; 1, 0, 0, 0, 0; 0, 1, 0, 0, 0; 0, 0, 1, 0, 0; 0, 0, 0, 1, 0]

/-- The polynomial with the coefficients `v 0, …, v 4`. -/
noncomputable def poly (v : Fin 5 → ZMod 5) : (ZMod 5)[X] := ∑ i, C (v i) * X ^ (i : ℕ)

/-- **For which sizes is the identity a difference `AB - BA` modulo five?** Exactly for the sizes
divisible by `5`. So for `5` and `10`, and not for `1`, `2` and `12`. For size five the derivative and
multiplication by `x`, with `x⁵` counted as `0`, are such matrices; the two equations about polynomials
say that the matrices do this. For size `5m` one can put `m` such blocks on the diagonal. -/
theorem sizes_modulo_five :
    let S (n : ℕ) : Prop := IsDifference (1 : Matrix (Fin n) (Fin n) (ZMod 5))
    (¬ S 1 ∧ ¬ S 2 ∧ S 5 ∧ S 10 ∧ ¬ S 12) ∧
    (∀ n : ℕ, S n ↔ 5 ∣ n) ∧
    derivativeMatrix * timesX - timesX * derivativeMatrix = 1 ∧
    (∀ v, derivative (poly v) = poly (derivativeMatrix.mulVec v)) ∧
    (∀ v, X * poly v = poly (timesX.mulVec v) + C (v 4) * X ^ 5) ∧
    ∀ m : ℕ,
      Matrix.blockDiagonal (fun _ : Fin m => derivativeMatrix) *
          Matrix.blockDiagonal (fun _ : Fin m => timesX) -
        Matrix.blockDiagonal (fun _ : Fin m => timesX) *
          Matrix.blockDiagonal (fun _ : Fin m => derivativeMatrix) = 1 := by
  have five : derivativeMatrix * timesX - timesX * derivativeMatrix = 1 := by decide
  intro S
  have blocks : ∀ m : ℕ,
      Matrix.blockDiagonal (fun _ : Fin m => derivativeMatrix) *
          Matrix.blockDiagonal (fun _ : Fin m => timesX) -
        Matrix.blockDiagonal (fun _ : Fin m => timesX) *
          Matrix.blockDiagonal (fun _ : Fin m => derivativeMatrix) = 1 := by
    intro m
    rw [← Matrix.blockDiagonal_mul, ← Matrix.blockDiagonal_mul, ← Matrix.blockDiagonal_sub,
      ← Matrix.blockDiagonal_one]
    exact congrArg _ (funext fun _ => five)
  have key : ∀ n : ℕ, S n ↔ 5 ∣ n := by
    intro n
    constructor
    · rintro ⟨A, B, h⟩
      have e := congrArg Matrix.trace h
      rw [Matrix.trace_sub, Matrix.trace_mul_comm, sub_self, Matrix.trace_one,
        Fintype.card_fin] at e
      exact (ZMod.natCast_eq_zero_iff n 5).1 e.symm
    · rintro ⟨m, rfl⟩
      let f := Matrix.reindexAlgEquiv (ZMod 5) (ZMod 5) (finProdFinEquiv (m := 5) (n := m))
      refine ⟨f (Matrix.blockDiagonal fun _ => derivativeMatrix),
        f (Matrix.blockDiagonal fun _ => timesX), ?_⟩
      rw [← map_mul, ← map_mul, ← map_sub, blocks, map_one]
  refine ⟨⟨fun h => ?_, fun h => ?_, (key 5).2 (by norm_num), (key 10).2 (by norm_num),
    fun h => ?_⟩, key, five, fun v => ?_, fun v => ?_, blocks⟩
  · have := (key 1).1 h; omega
  · have := (key 2).1 h; omega
  · have := (key 12).1 h; omega
  · have c2 : (C (2 : ZMod 5) : (ZMod 5)[X]) = 2 := rfl
    have c3 : (C (3 : ZMod 5) : (ZMod 5)[X]) = 3 := rfl
    have c4 : (C (4 : ZMod 5) : (ZMod 5)[X]) = 4 := rfl
    simp [poly, derivativeMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_five, c2, c3, c4]
    ring
  · simp [poly, timesX, Matrix.mulVec, dotProduct, Fin.sum_univ_five]
    ring

end Arche.Drills.Items.HundredthPower
