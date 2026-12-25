import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Analysis.InnerProductSpace.GramMatrix
import Mathlib.Analysis.InnerProductSpace.Orientation
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic

set_option autoImplicit false

namespace Arche.Drills.Items.ParabolaAndLines

/-!
Certificates for the drills of `library/drills/dev.lin.nearest.steps.parabola-and-lines.yaml`.

`EuclideanSpace ℝ (Fin n)` is `ℝⁿ` with the usual product and length, and `!₂[a, b, c]` is the vector
`(a, b, c)`. The coordinate `x₁` is `x 0`.
-/

open Matrix Module Submodule

/-- The usual product of `ℝ³`, in coordinates. -/
theorem inner_three (x y : EuclideanSpace ℝ (Fin 3)) :
    inner ℝ x y = x 0 * y 0 + x 1 * y 1 + x 2 * y 2 := by
  simp [PiLp.inner_apply, Fin.sum_univ_three, mul_comm]

/-- The usual product of `ℝ²`, in coordinates. -/
theorem inner_two (x y : EuclideanSpace ℝ (Fin 2)) : inner ℝ x y = x 0 * y 0 + x 1 * y 1 := by
  simp [PiLp.inner_apply, Fin.sum_univ_two, mul_comm]

/-- A vector has the length `1` exactly if its product with itself is `1`. -/
theorem norm_one_iff {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] (x : V) :
    ‖x‖ = 1 ↔ inner ℝ x x = 1 := by
  rw [real_inner_self_eq_norm_sq, pow_eq_one_iff_of_nonneg (norm_nonneg x) two_ne_zero]

/-! ### Take the shadow away -/

/-- **One step.** Let `u = (1, 2, 2)` and `v = (3, 0, 3)`. A vector `r` has the form `v - a u` and is
perpendicular to `u` exactly if `r = (2, -2, 1)`, and the factor is `a = 1`. In every real inner product
space, `v - a u` is perpendicular to `u ≠ 0` exactly for `a = ⟨v, u⟩ / ⟨u, u⟩`. For `v = (6, 0, 6)`, with
the same `u`, the factor is `2` and the vector is `(4, -4, 2)`. -/
theorem one_step :
    (∀ x y : EuclideanSpace ℝ (Fin 3), inner ℝ x y = x 0 * y 0 + x 1 * y 1 + x 2 * y 2) ∧
    (∀ {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] (u v : V) (a : ℝ), u ≠ 0 →
      (inner ℝ (v - a • u) u = 0 ↔ a = inner ℝ v u / inner ℝ u u)) ∧
    let u : EuclideanSpace ℝ (Fin 3) := !₂[1, 2, 2]
    let v : EuclideanSpace ℝ (Fin 3) := !₂[3, 0, 3]
    (∀ r, (∃ a : ℝ, r = v - a • u) ∧ inner ℝ r u = 0 ↔ r = !₂[2, -2, 1]) ∧
    (∀ a : ℝ, inner ℝ (v - a • u) u = 0 ↔ a = 1) ∧
    (inner ℝ v u = 3 + 0 + 6 ∧ inner ℝ u u = 1 + 4 + 4 ∧ (3 + 0 + 6) / (1 + 4 + 4) = (1 : ℝ) ∧
      v - u = !₂[2, -2, 1] ∧ inner ℝ !₂[2, -2, 1] u = 2 - 4 + 2 ∧ (2 - 4 + 2 : ℝ) = 0) ∧
    ∀ r, (∃ a : ℝ, r = !₂[6, 0, 6] - a • u) ∧ inner ℝ r u = 0 ↔ r = !₂[4, -4, 2] := by
  refine ⟨inner_three, ?_, ?_⟩
  · intro V _ _ u v a hu
    have : inner ℝ u u ≠ 0 := inner_self_ne_zero.2 hu
    rw [inner_sub_left, real_inner_smul_left, eq_div_iff this, sub_eq_zero, eq_comm]
  intro u v
  have e1 : v - (1 : ℝ) • u = !₂[2, -2, 1] := by ext i; fin_cases i <;> norm_num [u, v]
  have e2 : !₂[6, 0, 6] - (2 : ℝ) • u = !₂[4, -4, 2] := by ext i; fin_cases i <;> norm_num [u]
  have h1 : ∀ a : ℝ, inner ℝ (v - a • u) u = 0 ↔ a = 1 := fun a => by
    rw [inner_three]; simp only [u, v]; simp
    constructor <;> intro h <;> linarith
  have h2 : ∀ a : ℝ, inner ℝ (!₂[6, 0, 6] - a • u) u = 0 ↔ a = 2 := fun a => by
    rw [inner_three]; simp only [u]; simp
    constructor <;> intro h <;> linarith
  refine ⟨fun r => ⟨?_, fun h => ⟨⟨1, h.trans e1.symm⟩, ?_⟩⟩, h1,
    ⟨?_, ?_, by norm_num, by rw [← e1, one_smul], ?_, by norm_num⟩,
    fun r => ⟨?_, fun h => ⟨⟨2, h.trans e2.symm⟩, ?_⟩⟩⟩
  · rintro ⟨⟨a, rfl⟩, h⟩
    rw [(h1 a).1 h, e1]
  · rw [h, ← e1]; exact (h1 1).2 rfl
  · rw [inner_three]; norm_num [u, v]
  · rw [inner_three]; norm_num [u]
  · rw [inner_three]; norm_num [u]
  · rintro ⟨⟨a, rfl⟩, h⟩
    rw [(h2 a).1 h, e2]
  · rw [h, ← e2]; exact (h2 2).2 rfl

section Polynomials
open Polynomial

/-- The product of two real polynomials: the integral of `f(x) g(x)` from `-1` to `1`. -/
noncomputable def prod (f g : ℝ[X]) : ℝ := ∫ x in (-1 : ℝ)..1, f.eval x * g.eval x

/-- `p` has the form `a + bx`, and no polynomial of this form has a smaller integral of the square of the
difference from `f`. -/
def Best (f p : ℝ[X]) : Prop :=
  (∃ a b : ℝ, p = C a + C b * X) ∧
    ∀ a b : ℝ, ∫ x in (-1 : ℝ)..1, (f.eval x - p.eval x) ^ 2 ≤
      ∫ x in (-1 : ℝ)..1, (f.eval x - a - b * x) ^ 2

/-- The integral of the drill, for all `a` and `b`. -/
theorem integral_cube (a b : ℝ) : ∫ x in (-1 : ℝ)..1, (x ^ 3 - a - b * x) ^ 2 =
    8 / 175 + 2 * a ^ 2 + 2 / 3 * (b - 3 / 5) ^ 2 := by
  have e : ∀ x : ℝ, (x ^ 3 - a - b * x) ^ 2 =
      x ^ 6 - 2 * b * x ^ 4 - 2 * a * x ^ 3 + b ^ 2 * x ^ 2 + 2 * a * b * x ^ 1 + a ^ 2 := fun x => by ring
  simp_rw [e]
  rw [intervalIntegral.integral_add, intervalIntegral.integral_add, intervalIntegral.integral_add,
    intervalIntegral.integral_sub, intervalIntegral.integral_sub]
  · simp only [intervalIntegral.integral_const_mul, integral_pow,
      intervalIntegral.integral_const]
    norm_num
    ring
  all_goals exact Continuous.intervalIntegrable (by fun_prop) _ _

/-- **A cube and lines.** Among the polynomials `a + bx` the one nearest to `x³` is `(3/5)x`, and no other
is; so all five options are decided. The integral is `8/175 + 2a² + (2/3)(b - 3/5)²`. The products of the
explanation are proved too: `1` and `x` are perpendicular, `x³` is perpendicular to `1`, and the factor
along `x` is `(2/5) / (2/3) = 3/5`. -/
theorem a_cube_and_lines :
    (¬ Best (X ^ 3) 0 ∧ Best (X ^ 3) (C (3 / 5) * X) ∧ ¬ Best (X ^ 3) X ∧
      ¬ Best (X ^ 3) (C (1 / 3) * X) ∧ ¬ Best (X ^ 3) (C (1 / 4))) ∧
    (∀ p, Best (X ^ 3) p ↔ p = C (3 / 5) * X) ∧
    (∀ a b : ℝ, ∫ x in (-1 : ℝ)..1, (x ^ 3 - a - b * x) ^ 2 =
      8 / 175 + 2 * a ^ 2 + 2 / 3 * (b - 3 / 5) ^ 2) ∧
    (∀ f p : ℝ[X], prod (f - p) (f - p) = ∫ x in (-1 : ℝ)..1, (f.eval x - p.eval x) ^ 2) ∧
    prod 1 X = 0 ∧ prod (X ^ 3) 1 = 0 ∧ prod (X ^ 3) X = 2 / 5 ∧ prod X X = 2 / 3 ∧
    (2 / 5) / (2 / 3) = (3 / 5 : ℝ) := by
  have key : ∀ p, Best (X ^ 3) p ↔ p = C (3 / 5) * X := by
    intro p
    have val : ∀ a b : ℝ, ∫ x in (-1 : ℝ)..1, ((X ^ 3 : ℝ[X]).eval x - (C a + C b * X).eval x) ^ 2 =
        8 / 175 + 2 * a ^ 2 + 2 / 3 * (b - 3 / 5) ^ 2 := fun a b => by
      rw [← integral_cube]
      congr 1
      ext x
      simp only [eval_pow, eval_X, eval_add, eval_C, eval_mul]
      ring
    have val' : ∀ a b : ℝ, ∫ x in (-1 : ℝ)..1, ((X ^ 3 : ℝ[X]).eval x - a - b * x) ^ 2 =
        8 / 175 + 2 * a ^ 2 + 2 / 3 * (b - 3 / 5) ^ 2 := fun a b => by
      rw [← integral_cube]; simp only [eval_pow, eval_X]
    constructor
    · rintro ⟨⟨a, b, rfl⟩, h⟩
      have h := h 0 (3 / 5)
      rw [val, val'] at h
      have ha : a = 0 := by nlinarith [sq_nonneg a, sq_nonneg (b - 3 / 5)]
      have hb : b - 3 / 5 = 0 := by nlinarith [sq_nonneg a, sq_nonneg (b - 3 / 5)]
      rw [ha, sub_eq_zero.1 hb]; simp
    · rintro rfl
      refine ⟨⟨0, 3 / 5, by simp⟩, fun a b => ?_⟩
      have := val 0 (3 / 5)
      rw [C_0, zero_add] at this
      rw [this, val']
      nlinarith [sq_nonneg a, sq_nonneg (b - 3 / 5)]
  have ne : ∀ p : ℝ[X], p.eval 1 ≠ 3 / 5 → ¬ Best (X ^ 3) p := fun p hp h =>
    hp (by rw [(key p).1 h]; simp)
  refine ⟨⟨ne _ (by norm_num), (key _).2 rfl, ne _ (by norm_num), ne _ (by norm_num),
    ne _ (by norm_num)⟩, key, integral_cube, fun f p => ?_, ?_, ?_, ?_, ?_, by norm_num⟩
  · simp only [prod, eval_sub, sq]
  · simp [prod]
  · simp only [prod, eval_pow, eval_X, eval_one, mul_one, integral_pow]; norm_num
  · simp only [prod, eval_pow, eval_X, ← pow_succ, integral_pow]; norm_num
  · simp only [prod, eval_X, ← sq, integral_pow]; norm_num

end Polynomials

/-! ### Complete the list -/

section Bases
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- If the dimension is `n + 1`, every orthonormal list of `n + 1` vectors is an orthonormal basis. -/
theorem full_list {n : ℕ} (hV : finrank ℝ V = n + 1) {v : Fin (n + 1) → V} (hv : Orthonormal ℝ v) :
    ∃ B : OrthonormalBasis (Fin (n + 1)) ℝ V, ⇑B = v := by
  have : FiniteDimensional ℝ V := finite_of_finrank_pos (by omega)
  obtain ⟨B, hB⟩ := Orthonormal.exists_orthonormalBasis_extension_of_card_eq
    (ι := Fin (n + 1)) (by simpa using hV) (v := v) (s := Set.univ)
    (hv.comp _ Subtype.val_injective)
  exact ⟨B, funext fun i => hB i trivial⟩

/-- If the dimension is `n + 1`, every set of orthonormal vectors lies in an orthonormal basis. -/
theorem complete_list {n : ℕ} (hV : finrank ℝ V = n + 1) {s : Set V}
    (hs : Orthonormal ℝ ((↑) : s → V)) :
    ∃ B : OrthonormalBasis (Fin (n + 1)) ℝ V, s ⊆ Set.range B := by
  have : FiniteDimensional ℝ V := finite_of_finrank_pos (by omega)
  obtain ⟨u, b, hsu, hb⟩ := hs.exists_orthonormalBasis_extension
  have hc : Fintype.card u = n + 1 := by
    rw [← hV, finrank_eq_card_basis b.toBasis]
  refine ⟨b.reindex (Fintype.equivFinOfCardEq hc), fun x hx => ?_⟩
  exact ⟨Fintype.equivFinOfCardEq hc ⟨x, hsu hx⟩, by simp [hb]⟩

end Bases

/-- **The third vector.** The two given vectors have the length `1` and are perpendicular. Together with
`(1/3)(2, a, b)` they are an orthonormal basis of `ℝ³` exactly if `a = -2` and `b = 1`. The two equations
of the explanation, without the common factor `1/9`, and the length are proved too. Without the condition
that the first coordinate is `2/3` there are exactly two vectors that complete the list, this one and its
negative. -/
theorem the_third_vector :
    let u : EuclideanSpace ℝ (Fin 3) := (1 / 3 : ℝ) • !₂[1, 2, 2]
    let v : EuclideanSpace ℝ (Fin 3) := (1 / 3 : ℝ) • !₂[2, 1, -2]
    let w : ℝ → ℝ → EuclideanSpace ℝ (Fin 3) := fun a b => (1 / 3 : ℝ) • !₂[2, a, b]
    (∀ x y : EuclideanSpace ℝ (Fin 3), inner ℝ x y = x 0 * y 0 + x 1 * y 1 + x 2 * y 2) ∧
    (‖u‖ = 1 ∧ ‖v‖ = 1 ∧ inner ℝ u v = 0) ∧
    (∀ a b : ℝ, (∃ B : OrthonormalBasis (Fin 3) ℝ (EuclideanSpace ℝ (Fin 3)), ⇑B = ![u, v, w a b]) ↔
      a = -2 ∧ b = 1) ∧
    (∀ a b : ℝ, (inner ℝ u (w a b) = 0 ↔ 2 + 2 * a + 2 * b = 0) ∧
      (inner ℝ v (w a b) = 0 ↔ 4 + a - 2 * b = 0) ∧
      (2 + 2 * a + 2 * b = 0 ∧ 4 + a - 2 * b = 0 ↔ a = -2 ∧ b = 1)) ∧
    ‖w (-2) 1‖ = 1 ∧
    ∀ x, (∃ B : OrthonormalBasis (Fin 3) ℝ (EuclideanSpace ℝ (Fin 3)), ⇑B = ![u, v, x]) ↔
      x = w (-2) 1 ∨ x = -w (-2) 1 := by
  intro u v w
  have one : ∀ x : EuclideanSpace ℝ (Fin 3), ‖x‖ = 1 ↔ x 0 * x 0 + x 1 * x 1 + x 2 * x 2 = 1 :=
    fun x => by rw [norm_one_iff, inner_three]
  have hu : ‖u‖ = 1 := by rw [one]; norm_num [u]
  have hv : ‖v‖ = 1 := by rw [one]; norm_num [v]
  have huv : inner ℝ u v = 0 := by rw [inner_three]; norm_num [u, v]
  have iu : ∀ x, inner ℝ u x = (x 0 + 2 * x 1 + 2 * x 2) / 3 := fun x => by
    rw [inner_three]; simp [u]; ring
  have iv : ∀ x, inner ℝ v x = (2 * x 0 + x 1 - 2 * x 2) / 3 := fun x => by
    rw [inner_three]; simp [v]; ring
  have basis : ∀ x, (∃ B : OrthonormalBasis (Fin 3) ℝ (EuclideanSpace ℝ (Fin 3)), ⇑B = ![u, v, x]) ↔
      inner ℝ u x = 0 ∧ inner ℝ v x = 0 ∧ ‖x‖ = 1 := by
    intro x
    constructor
    · rintro ⟨B, hB⟩
      have h := B.orthonormal
      rw [hB] at h
      exact ⟨h.2 (i := 0) (j := 2) (by decide), h.2 (i := 1) (j := 2) (by decide), h.1 2⟩
    · rintro ⟨h1, h2, h3⟩
      refine full_list (by simp) ⟨fun i => ?_, fun i j hij => ?_⟩
      · fin_cases i <;> simp [hu, hv, h3]
      · have h1' : inner ℝ x u = 0 := by rw [real_inner_comm, h1]
        have h2' : inner ℝ x v = 0 := by rw [real_inner_comm, h2]
        have huv' : inner ℝ v u = 0 := by rw [real_inner_comm, huv]
        fin_cases i <;> fin_cases j <;> first | exact absurd rfl hij | simpa
  have two : ∀ x, (∃ B : OrthonormalBasis (Fin 3) ℝ (EuclideanSpace ℝ (Fin 3)), ⇑B = ![u, v, x]) ↔
      x = w (-2) 1 ∨ x = -w (-2) 1 := by
    intro x
    rw [basis, iu, iv, one]
    constructor
    · rintro ⟨h1, h2, h3⟩
      have e0 : x 0 = 2 * x 2 := by linarith
      have e1 : x 1 = -2 * x 2 := by linarith
      rw [e0, e1] at h3
      have : (x 2 - 1 / 3) * (x 2 + 1 / 3) = 0 := by linarith
      rcases mul_eq_zero.1 this with h | h
      · left; ext i; fin_cases i <;> simp [w] <;> linarith
      · right; ext i; fin_cases i <;> simp [w] <;> linarith
    · rintro (rfl | rfl) <;> norm_num [w]
  have eqs : ∀ a b : ℝ, 2 + 2 * a + 2 * b = 0 ∧ 4 + a - 2 * b = 0 ↔ a = -2 ∧ b = 1 := fun a b =>
    ⟨fun h => ⟨by linarith [h.1, h.2], by linarith [h.1, h.2]⟩, by rintro ⟨rfl, rfl⟩; norm_num⟩
  have eu : ∀ a b : ℝ, inner ℝ u (w a b) = 0 ↔ 2 + 2 * a + 2 * b = 0 := fun a b => by
    rw [iu]; simp [w]; constructor <;> intro h <;> linarith
  have ev : ∀ a b : ℝ, inner ℝ v (w a b) = 0 ↔ 4 + a - 2 * b = 0 := fun a b => by
    rw [iv]; simp [w]; constructor <;> intro h <;> linarith
  have len : ‖w (-2) 1‖ = 1 := by rw [one]; norm_num [w]
  refine ⟨inner_three, ⟨hu, hv, huv⟩, fun a b => ?_, fun a b => ⟨eu a b, ev a b, eqs a b⟩, len, two⟩
  rw [basis, eu, ev]
  constructor
  · rintro ⟨h1, h2, -⟩
    exact (eqs a b).1 ⟨h1, h2⟩
  · intro h
    obtain ⟨h1, h2⟩ := (eqs a b).2 h
    exact ⟨h1, h2, by rw [h.1, h.2]; exact len⟩

/-- **Which statements hold in dimension four?** The first, the third and the fourth, in every real inner
product space of dimension `4`; and the other two fail in every one of them, not only in some. The second
fails for a basis in which no two vectors are perpendicular. In the fifth, one orthonormal basis has to
contain both vectors. The reasons are proved too: an orthonormal list is independent, every set of
orthonormal vectors lies in an orthonormal basis, a vector of length `1` is an orthonormal list with one
member, and two different members of an orthonormal basis are perpendicular. There is such a space. -/
theorem which_lists_complete :
    (∀ {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V], finrank ℝ V = 4 →
      (∀ v : Fin 4 → V, Orthonormal ℝ v → ∃ B : Basis (Fin 4) ℝ V, ⇑B = v) ∧
      (¬ ∀ b : Basis (Fin 4) ℝ V, Orthonormal ℝ fun i => ‖b i‖⁻¹ • b i) ∧
      (∀ x : V, ‖x‖ = 1 → ∃ B : OrthonormalBasis (Fin 4) ℝ V, ∃ i, B i = x) ∧
      (¬ ∃ v : Fin 5 → V, Orthonormal ℝ v) ∧
      (¬ ∀ x y : V, ‖x‖ = 1 → ‖y‖ = 1 → LinearIndependent ℝ ![x, y] →
        ∃ B : OrthonormalBasis (Fin 4) ℝ V, ∃ i j, B i = x ∧ B j = y) ∧
      (∀ (n : ℕ) (v : Fin n → V), Orthonormal ℝ v → LinearIndependent ℝ v) ∧
      (∀ s : Set V, Orthonormal ℝ ((↑) : s → V) →
        ∃ B : OrthonormalBasis (Fin 4) ℝ V, s ⊆ Set.range B) ∧
      (∀ x : V, ‖x‖ = 1 → Orthonormal ℝ ![x]) ∧
      (∃ b : Basis (Fin 4) ℝ V, ∀ i j, inner ℝ (b i) (b j) ≠ 0) ∧
      ∀ (B : OrthonormalBasis (Fin 4) ℝ V) (i j : Fin 4), B i ≠ B j → inner ℝ (B i) (B j) = 0) ∧
    finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 4 := by
  refine ⟨?_, by simp⟩
  intro V _ _ hV
  have : FiniteDimensional ℝ V := finite_of_finrank_pos (by omega)
  have perp : ∀ (B : OrthonormalBasis (Fin 4) ℝ V) (i j : Fin 4), B i ≠ B j →
      inner ℝ (B i) (B j) = 0 := fun B i j h => B.orthonormal.2 fun e => h (e ▸ rfl)
  let e : OrthonormalBasis (Fin 4) ℝ V := (stdOrthonormalBasis ℝ V).reindex (finCongr hV)
  have ee : ∀ i j, inner ℝ (e i) (e j) = if i = j then (1 : ℝ) else 0 := fun i j =>
    e.inner_eq_ite i j
  -- A basis in which no two vectors are perpendicular.
  have slanted : ∃ b : Basis (Fin 4) ℝ V, ∀ i j, inner ℝ (b i) (b j) ≠ 0 := by
    let f : Fin 4 → V := ![e 0, e 0 + e 1, e 0 + e 2, e 0 + e 3]
    have li : LinearIndependent ℝ f := by
      rw [Fintype.linearIndependent_iff]
      intro g hg
      have t : ∀ k, inner ℝ (e k) (∑ i, g i • f i) = 0 := fun k => by rw [hg, inner_zero_right]
      simp only [Fin.sum_univ_four, f, inner_add_right, inner_smul_right, cons_val, ee] at t
      have t0 := t 0
      have t1 := t 1
      have t2 := t 2
      have t3 := t 3
      simp at t0 t1 t2 t3
      intro i
      fin_cases i <;> simp <;> linarith
    refine ⟨basisOfLinearIndependentOfCardEqFinrank li (by simp [hV]), fun i j => ?_⟩
    rw [coe_basisOfLinearIndependentOfCardEqFinrank]
    by_cases hij : i = j
    · subst hij
      exact inner_self_ne_zero.2 (li.ne_zero i)
    fin_cases i <;> fin_cases j <;>
      first | exact absurd rfl hij | simp [f, inner_add_left, inner_add_right, ee]
  have single : ∀ x : V, ‖x‖ = 1 → Orthonormal ℝ ((↑) : ({x} : Set V) → V) := fun x hx =>
    ⟨fun i => by rw [i.2]; exact hx, fun i j h => (h (Subsingleton.elim i j)).elim⟩
  refine ⟨fun v hv => ?_, fun h => ?_, fun x hx => ?_, ?_, fun h => ?_,
    fun _ _ hv => hv.linearIndependent, fun s hs => complete_list hV hs, fun x hx => ?_, slanted, perp⟩
  · obtain ⟨B, hB⟩ := full_list hV hv
    exact ⟨B.toBasis, by simpa using hB⟩
  · obtain ⟨b, hb⟩ := slanted
    have : inner ℝ (‖b 0‖⁻¹ • b 0) (‖b 1‖⁻¹ • b 1) = 0 := (h b).2 (by decide)
    rw [real_inner_smul_left, inner_smul_right] at this
    simp [hb, b.ne_zero] at this
  · obtain ⟨B, hB⟩ := complete_list hV (single x hx)
    exact ⟨B, hB rfl⟩
  · rintro ⟨v, hv⟩
    have := hv.linearIndependent.fintype_card_le_finrank
    simp [hV] at this
  · let y : V := (3 / 5 : ℝ) • e 0 + (4 / 5 : ℝ) • e 1
    have ey : inner ℝ (e 0) y = 3 / 5 := by simp [y, inner_add_right, inner_smul_right, ee]
    have ny : ‖y‖ = 1 := by
      rw [norm_one_iff]
      simp only [y, inner_add_right, inner_add_left, inner_smul_right, real_inner_smul_left, ee]
      norm_num
    have li : LinearIndependent ℝ ![e 0, y] := by
      rw [LinearIndependent.pair_iff]
      intro s t hst
      have h0 : inner ℝ (e 0) (s • e 0 + t • y) = 0 := by rw [hst, inner_zero_right]
      have h1 : inner ℝ (e 1) (s • e 0 + t • y) = 0 := by rw [hst, inner_zero_right]
      simp [y, inner_add_right, inner_smul_right, ee] at h0 h1
      exact ⟨by rw [h1] at h0; linarith, h1⟩
    obtain ⟨B, i, j, hi, hj⟩ := h (e 0) y (e.orthonormal.1 0) ny li
    have ne : B i ≠ B j := fun h => by
      rw [hi, hj] at h
      rw [← h, ee] at ey
      norm_num at ey
    have := perp B i j ne
    rw [hi, hj, ey] at this
    norm_num at this
  · exact ⟨fun i => by simpa using hx, fun i j h => (h (Subsingleton.elim i j)).elim⟩

/-! ### Bounds and tables -/

/-- The length of the column `j` of a real matrix of size three. -/
noncomputable def len (A : Matrix (Fin 3) (Fin 3) ℝ) (j : Fin 3) : ℝ :=
  ‖(WithLp.toLp 2 (A.col j) : EuclideanSpace ℝ (Fin 3))‖

/-- The columns of `A` have the lengths `2`, `3` and `5`. -/
def Lengths (A : Matrix (Fin 3) (Fin 3) ℝ) : Prop := len A 0 = 2 ∧ len A 1 = 3 ∧ len A 2 = 5

/-- The length in coordinates. -/
theorem len_eq (A : Matrix (Fin 3) (Fin 3) ℝ) (j : Fin 3) :
    len A j = √(A 0 j ^ 2 + A 1 j ^ 2 + A 2 j ^ 2) := by
  simp [len, EuclideanSpace.norm_eq, Fin.sum_univ_three]

/-- Hadamard's inequality for real matrices of size three. -/
theorem hadamard (A : Matrix (Fin 3) (Fin 3) ℝ) : |A.det| ≤ len A 0 * len A 1 * len A 2 := by
  have : Fact (finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 3) := ⟨by simp⟩
  let b := EuclideanSpace.basisFun (Fin 3) ℝ
  let c : Fin 3 → EuclideanSpace ℝ (Fin 3) := fun j => WithLp.toLp 2 (A.col j)
  have h := b.toBasis.orientation.abs_volumeForm_apply_le c
  rw [b.toBasis.orientation.volumeForm_robust' b, Fin.prod_univ_three, Basis.det_apply] at h
  have e : b.toBasis.toMatrix c = A := by
    ext i j
    simp [Basis.toMatrix_apply, b, c]
  rwa [e] at h

/-- **The largest determinant.** Among the real matrices of size three whose columns have the lengths `2`,
`3` and `5` the largest determinant is `30`, and the smallest absolute value of a determinant is `0`; both
values are taken. The diagonal matrix with `2, 3, 5` has these lengths and the determinant `30`. If all
columns are multiples of one vector, the determinant is `0`, and there is such a matrix with these
lengths. Hadamard's inequality is proved for every real matrix of size three. -/
theorem largest_determinant :
    IsGreatest {d : ℝ | ∃ A : Matrix (Fin 3) (Fin 3) ℝ, Lengths A ∧ A.det = d} 30 ∧
    IsLeast {d : ℝ | ∃ A : Matrix (Fin 3) (Fin 3) ℝ, Lengths A ∧ |A.det| = d} 0 ∧
    (∀ (A : Matrix (Fin 3) (Fin 3) ℝ) (j : Fin 3), len A j = √(A 0 j ^ 2 + A 1 j ^ 2 + A 2 j ^ 2)) ∧
    (∀ A : Matrix (Fin 3) (Fin 3) ℝ, |A.det| ≤ len A 0 * len A 1 * len A 2) ∧
    (Lengths (diagonal ![2, 3, 5]) ∧ (diagonal ![2, 3, 5] : Matrix (Fin 3) (Fin 3) ℝ).det = 30) ∧
    (∀ (u s : Fin 3 → ℝ), (of fun i j => s j * u i).det = 0) ∧
    ∃ u s : Fin 3 → ℝ, Lengths (of fun i j => s j * u i) := by
  have r2 : √(2 ^ 2 : ℝ) = 2 := Real.sqrt_sq (by norm_num)
  have r3 : √(3 ^ 2 : ℝ) = 3 := Real.sqrt_sq (by norm_num)
  have r5 : √(5 ^ 2 : ℝ) = 5 := Real.sqrt_sq (by norm_num)
  have d1 : Lengths (diagonal ![2, 3, 5]) := by
    refine ⟨?_, ?_, ?_⟩ <;> rw [len_eq] <;> simp
  have d2 : (diagonal ![2, 3, 5] : Matrix (Fin 3) (Fin 3) ℝ).det = 30 := by
    rw [det_diagonal, Fin.prod_univ_three]; norm_num
  have z : ∀ (u s : Fin 3 → ℝ), (of fun i j => s j * u i).det = 0 := fun u s => by
    rw [det_fin_three]; simp only [of_apply]; ring
  have ex : Lengths (of fun i j => ![2, 3, 5] j * ![1, 0, 0] i) := by
    refine ⟨?_, ?_, ?_⟩ <;> rw [len_eq] <;> simp
  refine ⟨⟨⟨_, d1, d2⟩, ?_⟩, ⟨⟨_, ex, by rw [z, abs_zero]⟩, ?_⟩, len_eq, hadamard, ⟨d1, d2⟩, z,
    ⟨_, _, ex⟩⟩
  · rintro _ ⟨A, ⟨h0, h1, h2⟩, rfl⟩
    have := hadamard A
    rw [h0, h1, h2] at this
    linarith [le_abs_self A.det]
  · rintro _ ⟨A, -, rfl⟩
    exact abs_nonneg _

section Tables

/-- The table of the products of `v` and `w`. -/
def table {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] (v w : V) :
    Matrix (Fin 2) (Fin 2) ℝ := !![inner ℝ v v, inner ℝ v w; inner ℝ v w, inner ℝ w w]

/-- Two vectors are independent exactly if the determinant of their table is not `0`. -/
theorem table_iff {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] (v w : V) :
    LinearIndependent ℝ ![v, w] ↔ (table v w).det ≠ 0 := by
  have e : table v w = gram ℝ ![v, w] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [table, real_inner_comm]
  rw [e, det_gram_ne_zero_iff_linearIndependent]

/-- Two vectors with the table `M` must be independent, whatever real inner product space they lie in. -/
def Must (M : Matrix (Fin 2) (Fin 2) ℝ) : Prop :=
  ∀ (V : Type) [NormedAddCommGroup V] [InnerProductSpace ℝ V] (v w : V), table v w = M →
    LinearIndependent ℝ ![v, w]

/-- **Which tables force independence?** The first and the fourth, in every real inner product space. With
one of the other three tables the vectors are always dependent: `w = 2v`, `w = -v` and `w = 0`. Two vectors
are independent exactly if the determinant of their table is not `0`, and the determinants are `1`, `0`,
`0`, `4` and `0`. Each of the five tables belongs to two vectors of `ℝ²`, and the vectors of the first are
independent and not perpendicular. -/
theorem which_tables :
    (Must !![2, 3; 3, 5] ∧ ¬ Must !![1, 2; 2, 4] ∧ ¬ Must !![3, -3; -3, 3] ∧ Must !![1, 0; 0, 4] ∧
      ¬ Must !![5, 0; 0, 0]) ∧
    (∀ {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] (v w : V),
      (LinearIndependent ℝ ![v, w] ↔ (table v w).det ≠ 0) ∧
      (table v w = !![2, 3; 3, 5] → LinearIndependent ℝ ![v, w] ∧ inner ℝ v w ≠ 0) ∧
      (table v w = !![1, 2; 2, 4] → w = (2 : ℝ) • v ∧ ¬ LinearIndependent ℝ ![v, w]) ∧
      (table v w = !![3, -3; -3, 3] → w = -v ∧ ¬ LinearIndependent ℝ ![v, w]) ∧
      (table v w = !![1, 0; 0, 4] → LinearIndependent ℝ ![v, w]) ∧
      (table v w = !![5, 0; 0, 0] → w = 0 ∧ ¬ LinearIndependent ℝ ![v, w])) ∧
    ((!![2, 3; 3, 5] : Matrix (Fin 2) (Fin 2) ℝ).det = 1 ∧
      (!![1, 2; 2, 4] : Matrix (Fin 2) (Fin 2) ℝ).det = 0 ∧
      (!![3, -3; -3, 3] : Matrix (Fin 2) (Fin 2) ℝ).det = 0 ∧
      (!![1, 0; 0, 4] : Matrix (Fin 2) (Fin 2) ℝ).det = 4 ∧
      (!![5, 0; 0, 0] : Matrix (Fin 2) (Fin 2) ℝ).det = 0) ∧
    ∀ M ∈ ({!![2, 3; 3, 5], !![1, 2; 2, 4], !![3, -3; -3, 3], !![1, 0; 0, 4], !![5, 0; 0, 0]} :
      Set (Matrix (Fin 2) (Fin 2) ℝ)), ∃ v w : EuclideanSpace ℝ (Fin 2), table v w = M := by
  have d1 : (!![2, 3; 3, 5] : Matrix (Fin 2) (Fin 2) ℝ).det = 1 := by rw [det_fin_two_of]; norm_num
  have d2 : (!![1, 2; 2, 4] : Matrix (Fin 2) (Fin 2) ℝ).det = 0 := by rw [det_fin_two_of]; norm_num
  have d3 : (!![3, -3; -3, 3] : Matrix (Fin 2) (Fin 2) ℝ).det = 0 := by
    rw [det_fin_two_of]; norm_num
  have d4 : (!![1, 0; 0, 4] : Matrix (Fin 2) (Fin 2) ℝ).det = 4 := by rw [det_fin_two_of]; norm_num
  have d5 : (!![5, 0; 0, 0] : Matrix (Fin 2) (Fin 2) ℝ).det = 0 := by rw [det_fin_two_of]; norm_num
  have t1 : table (!₂[1, 1] : EuclideanSpace ℝ (Fin 2)) !₂[1, 2] = !![2, 3; 3, 5] := by
    simp only [table, inner_two]; norm_num
  have t2 : table (!₂[1, 0] : EuclideanSpace ℝ (Fin 2)) !₂[2, 0] = !![1, 2; 2, 4] := by
    simp only [table, inner_two]; norm_num
  have t3 : table (!₂[√3, 0] : EuclideanSpace ℝ (Fin 2)) !₂[-√3, 0] = !![3, -3; -3, 3] := by
    simp only [table, inner_two]; norm_num
  have t4 : table (!₂[1, 0] : EuclideanSpace ℝ (Fin 2)) !₂[0, 2] = !![1, 0; 0, 4] := by
    simp only [table, inner_two]; norm_num
  have t5 : table (!₂[2, 1] : EuclideanSpace ℝ (Fin 2)) !₂[0, 0] = !![5, 0; 0, 0] := by
    simp only [table, inner_two]; norm_num
  have no : ∀ {M : Matrix (Fin 2) (Fin 2) ℝ} (v w : EuclideanSpace ℝ (Fin 2)), table v w = M →
      M.det = 0 → ¬ Must M := fun v w h h0 h' => (table_iff v w).1 (h' _ v w h) (h ▸ h0)
  refine ⟨⟨fun V _ _ v w h => ?_, no _ _ t2 d2, no _ _ t3 d3, fun V _ _ v w h => ?_, no _ _ t5 d5⟩,
    ?_, ⟨d1, d2, d3, d4, d5⟩, ?_⟩
  · rw [table_iff, h, d1]; norm_num
  · rw [table_iff, h, d4]; norm_num
  · intro V _ _ v w
    have entries : ∀ {a b c : ℝ}, table v w = !![a, b; b, c] →
        inner ℝ v v = a ∧ inner ℝ v w = b ∧ inner ℝ w w = c := fun h =>
      ⟨by simpa [table] using congrFun (congrFun h 0) 0,
        by simpa [table] using congrFun (congrFun h 0) 1,
        by simpa [table] using congrFun (congrFun h 1) 1⟩
    refine ⟨table_iff v w, fun h => ⟨?_, ?_⟩, fun h => ⟨?_, ?_⟩, fun h => ⟨?_, ?_⟩, fun h => ?_,
      fun h => ⟨?_, ?_⟩⟩
    · rw [table_iff, h, d1]; norm_num
    · rw [(entries h).2.1]; norm_num
    · obtain ⟨h1, h2, h3⟩ := entries h
      rw [← sub_eq_zero, ← inner_self_eq_zero (𝕜 := ℝ)]
      simp only [inner_sub_left, inner_sub_right, real_inner_smul_left, inner_smul_right,
        real_inner_comm v w, h1, h2, h3]
      norm_num
    · rw [table_iff, h, d2]; simp
    · obtain ⟨h1, h2, h3⟩ := entries h
      rw [← sub_eq_zero, ← inner_self_eq_zero (𝕜 := ℝ)]
      simp only [inner_sub_left, inner_sub_right, inner_neg_left, inner_neg_right,
        real_inner_comm v w, h1, h2, h3]
      norm_num
    · rw [table_iff, h, d3]; simp
    · rw [table_iff, h, d4]; norm_num
    · exact inner_self_eq_zero.1 (entries h).2.2
    · rw [table_iff, h, d5]; simp
  · rintro M (rfl | rfl | rfl | rfl | rfl)
    exacts [⟨_, _, t1⟩, ⟨_, _, t2⟩, ⟨_, _, t3⟩, ⟨_, _, t4⟩, ⟨_, _, t5⟩]

end Tables

end Arche.Drills.Items.ParabolaAndLines
