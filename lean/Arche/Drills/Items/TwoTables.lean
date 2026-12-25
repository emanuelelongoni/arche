import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Card
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.RingTheory.Polynomial.DegreeLT
import Mathlib.Tactic

set_option autoImplicit false

namespace Arche.Drills.Items.TwoTables

/-!
Certificates for the drills of `library/drills/dev.lin.bases.matrix.two-tables.yaml`.

`LinearMap.toMatrix b c T` is the matrix of `T` with respect to the bases `b` (source) and `c`
(target): its `j`-th column holds the coordinates of `T (b j)` in `c`. The plane over a field `K` is
`Fin 2 → K`, with the points `![x, y]`, and `Pi.basisFun K (Fin 2)` is its standard basis. Rows and
columns are counted from `0`, and `!![a, b; c, d]` has the rows `a, b` and `c, d`.
-/

open Module Matrix Polynomial

universe u v

section General
variable {K : Type*} [Field K]

/-- A table is the matrix of `T` exactly when its columns hold the coordinates of the images of the
basis vectors. -/
lemma toMatrix_eq_iff {V Y ι κ : Type*} [AddCommGroup V] [Module K V] [AddCommGroup Y] [Module K Y]
    [Fintype ι] [DecidableEq ι] [Fintype κ] (b : Basis ι K V) (c : Basis κ K Y)
    (T : V →ₗ[K] Y) (A : Matrix κ ι K) :
    LinearMap.toMatrix b c T = A ↔ ∀ j, T (b j) = ∑ i, A i j • c i := by
  constructor
  · rintro rfl j
    simp only [LinearMap.toMatrix_apply, c.sum_repr]
  · intro h
    ext i j
    rw [LinearMap.toMatrix_apply, h j, c.repr_sum_self]

/-- Two independent vectors of the plane, as a basis. -/
noncomputable def pairBasis {s : Fin 2 → Fin 2 → K} (h : LinearIndependent K s) :
    Basis (Fin 2) K (Fin 2 → K) := by
  classical exact basisOfPiSpaceOfLinearIndependent h

@[simp] lemma pairBasis_apply {s : Fin 2 → Fin 2 → K} (h : LinearIndependent K s) (i : Fin 2) :
    pairBasis h i = s i := by
  simp [pairBasis]

/-- Two vectors of the plane with `u₀w₁ - u₁w₀ ≠ 0` are a basis. -/
lemma exists_basis (x y : Fin 2 → K) (h : x 0 * y 1 - x 1 * y 0 ≠ 0) :
    ∃ B : Basis (Fin 2) K (Fin 2 → K), B 0 = x ∧ B 1 = y := by
  have hi : LinearIndependent K ![x, y] := by
    rw [LinearIndependent.pair_iff]
    intro s t hst
    have h0 : s * x 0 + t * y 0 = 0 := by simpa using congrFun hst 0
    have h1 : s * x 1 + t * y 1 = 0 := by simpa using congrFun hst 1
    constructor
    · refine (mul_eq_zero.1 ?_).resolve_right h
      linear_combination y 1 * h0 - y 0 * h1
    · refine (mul_eq_zero.1 ?_).resolve_right h
      linear_combination x 0 * h1 - x 1 * h0
  exact ⟨pairBasis hi, by simp, by simp⟩

/-- The matrix in the standard basis has the images of `(1, 0)` and `(0, 1)` as its columns. -/
lemma toMatrix_std (T : (Fin 2 → K) →ₗ[K] (Fin 2 → K)) (a b c d : K)
    (h0 : T ![1, 0] = ![a, c]) (h1 : T ![0, 1] = ![b, d]) :
    LinearMap.toMatrix (Pi.basisFun K (Fin 2)) (Pi.basisFun K (Fin 2)) T = !![a, b; c, d] := by
  have e0 : (Pi.single 0 1 : Fin 2 → K) = ![1, 0] := by ext i; fin_cases i <;> simp
  have e1 : (Pi.single 1 1 : Fin 2 → K) = ![0, 1] := by ext i; fin_cases i <;> simp
  rw [toMatrix_eq_iff]
  intro j
  fin_cases j
  · simp [Fin.sum_univ_two, e0, e1, h0]
  · simp [Fin.sum_univ_two, e0, e1, h1]

end General

/-! ### Column by column -/

/-- The turn of the real plane by the angle `α` about `0`. -/
noncomputable def turn (α : ℝ) : (Fin 2 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ) where
  toFun p := ![Real.cos α * p 0 - Real.sin α * p 1, Real.sin α * p 0 + Real.cos α * p 1]
  map_add' p q := by ext i; fin_cases i <;> simp <;> ring
  map_smul' r p := by ext i; fin_cases i <;> simp <;> ring

/-- A turn that sends `(1, 0)` to `(0, 1)` sends `(x, y)` to `(-y, x)`. -/
lemma turn_apply {α : ℝ} (h : turn α ![1, 0] = ![0, 1]) (p : Fin 2 → ℝ) :
    turn α p = ![-p 1, p 0] := by
  have hc : Real.cos α = 0 := by simpa [turn] using congrFun h 0
  have hs : Real.sin α = 1 := by simpa [turn] using congrFun h 1
  simp [turn, hc, hs]

/-- The turn by `π / 2` sends `(1, 0)` to `(0, 1)`. -/
lemma turn_right : turn (Real.pi / 2) ![1, 0] = ![0, 1] := by simp [turn]

/-- Drill `dev.lin.bases.matrix.two-tables/quarter-turn`. The turn by `π / 2` sends `(1, 0)` to
`(0, 1)`. Every turn about `0` that does so sends `(0, 1)` to `(-1, 0)` and has the matrix with the rows
`0, -1` and `1, 0` in the standard basis. The last part shows that it does turn by a right angle: every
image is perpendicular to its vector and has the same length. -/
theorem quarter_turn :
    turn (Real.pi / 2) ![1, 0] = ![0, 1] ∧
    ∀ α : ℝ, turn α ![1, 0] = ![0, 1] →
      turn α ![0, 1] = ![-1, 0] ∧
      LinearMap.toMatrix (Pi.basisFun ℝ (Fin 2)) (Pi.basisFun ℝ (Fin 2)) (turn α) =
        !![0, -1; 1, 0] ∧
      ∀ p : Fin 2 → ℝ, p ⬝ᵥ turn α p = 0 ∧ turn α p ⬝ᵥ turn α p = p ⬝ᵥ p := by
  refine ⟨turn_right, fun α h => ?_⟩
  have h1 : turn α ![0, 1] = ![-1, 0] := by simp [turn_apply h]
  refine ⟨h1, toMatrix_std _ _ _ _ _ h h1, fun p => ?_⟩
  rw [turn_apply h]
  simp only [dotProduct, Fin.sum_univ_two, cons_val_zero, cons_val_one]
  constructor <;> ring

/-- The derivative, as a map from the space of the rational polynomials of degree less than `3` to
itself. -/
noncomputable def deriv3 : degreeLT ℚ 3 →ₗ[ℚ] degreeLT ℚ 3 :=
  (derivative (R := ℚ)).restrict fun p hp => by
    rw [mem_degreeLT] at hp ⊢
    exact (degree_derivative_le).trans_lt hp

/-- Drill `dev.lin.bases.matrix.two-tables/derivative-as-matrix`. The space consists of the polynomials
`a + bx + cx²`, and `1, x, x²` is a basis of it. In this basis the derivative has the second matrix of
the drill, and not the first or the third. The other parts are the explanation, that the derivatives of
`1, x, x²` are `0, 1, 2x`, and the two notes: the first matrix sends the coordinates of `x²` to `0`, and
the third sends the coordinates of `x` to themselves, while the right matrix sends them to those of `2x`
and of `1`. -/
theorem derivative_as_matrix :
    (∀ p : ℚ[X], p ∈ degreeLT ℚ 3 ↔ ∃ a b c : ℚ, p = C a + C b * X + C c * X ^ 2) ∧
    (∀ p : degreeLT ℚ 3, (deriv3 p : ℚ[X]) = derivative (p : ℚ[X])) ∧
    (∃ b : Basis (Fin 3) ℚ (degreeLT ℚ 3),
      (b 0 : ℚ[X]) = 1 ∧ (b 1 : ℚ[X]) = X ∧ (b 2 : ℚ[X]) = X ^ 2) ∧
    (∀ b : Basis (Fin 3) ℚ (degreeLT ℚ 3),
      (b 0 : ℚ[X]) = 1 → (b 1 : ℚ[X]) = X → (b 2 : ℚ[X]) = X ^ 2 →
      LinearMap.toMatrix b b deriv3 ≠ !![0, 0, 0; 1, 0, 0; 0, 2, 0] ∧
      LinearMap.toMatrix b b deriv3 = !![0, 1, 0; 0, 0, 2; 0, 0, 0] ∧
      LinearMap.toMatrix b b deriv3 ≠ !![0, 0, 0; 0, 1, 0; 0, 0, 2]) ∧
    (derivative (1 : ℚ[X]) = 0 ∧ derivative (X : ℚ[X]) = 1 ∧
      derivative (X ^ 2 : ℚ[X]) = C 2 * X) ∧
    ((!![0, 0, 0; 1, 0, 0; 0, 2, 0] : Matrix (Fin 3) (Fin 3) ℚ) *ᵥ ![0, 0, 1] = ![0, 0, 0] ∧
      (!![0, 1, 0; 0, 0, 2; 0, 0, 0] : Matrix (Fin 3) (Fin 3) ℚ) *ᵥ ![0, 0, 1] = ![0, 2, 0]) ∧
    ((!![0, 0, 0; 0, 1, 0; 0, 0, 2] : Matrix (Fin 3) (Fin 3) ℚ) *ᵥ ![0, 1, 0] = ![0, 1, 0] ∧
      (!![0, 1, 0; 0, 0, 2; 0, 0, 0] : Matrix (Fin 3) (Fin 3) ℚ) *ᵥ ![0, 1, 0] = ![1, 0, 0]) := by
  have c2 : (C 2 : ℚ[X]) = 1 + 1 := by rw [one_add_one_eq_two]; rfl
  have d2 : derivative (X ^ 2 : ℚ[X]) = C 2 * X := by simp [c2]
  refine ⟨fun p => ⟨fun hp => ⟨p.coeff 0, p.coeff 1, p.coeff 2, ?_⟩, ?_⟩, fun p => rfl,
    ⟨degreeLT.basis ℚ 3, by simp, by simp, by simp⟩, fun b h0 h1 h2 => ?_,
    ⟨by simp, by simp, d2⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · have hp' : p.natDegree < 3 := by
      rcases eq_or_ne p 0 with rfl | h
      · simp
      · exact (natDegree_lt_iff_degree_lt h).2 (mem_degreeLT.1 hp)
    conv_lhs => rw [p.as_sum_range_C_mul_X_pow' hp']
    simp [Finset.sum_range_succ]
  · rintro ⟨a, b, c, rfl⟩
    rw [mem_degreeLT]
    have : (C a + C b * X + C c * X ^ 2 : ℚ[X]) = C c * X ^ 2 + C b * X + C a := by ring
    rw [this]
    exact degree_quadratic_le.trans_lt (by norm_num)
  · have key : LinearMap.toMatrix b b deriv3 = !![0, 1, 0; 0, 0, 2; 0, 0, 0] := by
      rw [toMatrix_eq_iff]
      intro j
      apply Subtype.ext
      change derivative (b j : ℚ[X]) = _
      fin_cases j
      · simp [Fin.sum_univ_three, h0]
      · simp [Fin.sum_univ_three, h0, h1]
      · simp [Fin.sum_univ_three, h1, h2, smul_eq_C_mul, c2]
    refine ⟨fun h => ?_, key, fun h => ?_⟩
    · have := congrFun (congrFun (key.symm.trans h) 0) 1
      simp at this
    · have := congrFun (congrFun (key.symm.trans h) 0) 1
      simp at this
  all_goals ext i; fin_cases i <;> simp [mulVec, dotProduct, Fin.sum_univ_three]

/-! ### One after the other -/

/-- The reflection `(x, y) ↦ (x, -y)` of the real plane. -/
def reflect : (Fin 2 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ) where
  toFun p := ![p 0, -p 1]
  map_add' p q := by ext i; fin_cases i <;> simp; ring
  map_smul' r p := by ext i; fin_cases i <;> simp

/-- Drill `dev.lin.bases.matrix.two-tables/turn-then-reflect`. Let `R` be a turn about `0` that sends
`(1, 0)` to `(0, 1)`; the turn by `π / 2` is one. First `R` and then `S` sends `(1, 0)` to `(0, -1)`.
First `S` and then `R` sends it to `(0, 1)`. The steps between are those of the explanation. So the two
maps are different, and so are the two products of their matrices, which are the matrices of the two
maps. -/
theorem turn_then_reflect :
    turn (Real.pi / 2) ![1, 0] = ![0, 1] ∧
    ∀ α : ℝ, turn α ![1, 0] = ![0, 1] →
      (reflect ∘ₗ turn α) ![1, 0] = ![0, -1] ∧
      (turn α ∘ₗ reflect) ![1, 0] = ![0, 1] ∧
      reflect ![0, 1] = ![0, -1] ∧ reflect ![1, 0] = ![1, 0] ∧
      reflect ∘ₗ turn α ≠ turn α ∘ₗ reflect ∧
      (LinearMap.toMatrix' reflect * LinearMap.toMatrix' (turn α) =
          LinearMap.toMatrix' (reflect ∘ₗ turn α) ∧
        LinearMap.toMatrix' (turn α) * LinearMap.toMatrix' reflect =
          LinearMap.toMatrix' (turn α ∘ₗ reflect)) ∧
      LinearMap.toMatrix' reflect * LinearMap.toMatrix' (turn α) ≠
        LinearMap.toMatrix' (turn α) * LinearMap.toMatrix' reflect := by
  refine ⟨turn_right, fun α h => ?_⟩
  have s1 : reflect ![0, 1] = ![0, -1] := by simp [reflect]
  have s2 : reflect ![1, 0] = ![1, 0] := by simp [reflect]
  have a1 : (reflect ∘ₗ turn α) ![1, 0] = ![0, -1] := by rw [LinearMap.comp_apply, h, s1]
  have a2 : (turn α ∘ₗ reflect) ![1, 0] = ![0, 1] := by rw [LinearMap.comp_apply, s2, h]
  have ne : reflect ∘ₗ turn α ≠ turn α ∘ₗ reflect := by
    intro e
    rw [e, a2] at a1
    have := congrFun a1 1
    norm_num at this
  refine ⟨a1, a2, s1, s2, ne,
    ⟨(LinearMap.toMatrix'_comp _ _).symm, (LinearMap.toMatrix'_comp _ _).symm⟩, fun e => ne ?_⟩
  rw [← LinearMap.toMatrix'_comp, ← LinearMap.toMatrix'_comp] at e
  exact LinearMap.toMatrix'.injective e

/-! ### Old names and new names -/

/-- The matrix with the columns `(2, 1)` and `(1, 1)` makes of the coordinates of a point in the basis
of these two vectors the point itself. -/
lemma back {K : Type*} [Field K] (B : Basis (Fin 2) K (Fin 2 → K)) (h0 : B 0 = ![2, 1])
    (h1 : B 1 = ![1, 1]) (p : Fin 2 → K) : !![2, 1; 1, 1] *ᵥ ⇑(B.repr p) = p := by
  conv_rhs => rw [← B.sum_repr p, Fin.sum_univ_two, h0, h1]
  ext i; fin_cases i <;> simp [mulVec, dotProduct, Fin.sum_univ_two]; ring

/-- Drill `dev.lin.bases.matrix.two-tables/which-way`. Over every field `u = (2, 1)` and `w = (1, 1)` are
a basis of the plane. Let `P` have the columns `u` and `w`. Then `P` times the column of `a` and `b` is
the point `a u + b w`. So `P` makes of the coordinates of a point in the basis `u, w` the point itself,
in standard coordinates, and the inverse matrix goes the other way. The second option is wrong: for
`a = 1`, `b = 0` the product is `(2, 1)`, but the point `(1, 0)` has the coordinates `1, -1` in the basis
`u, w`. Over the real numbers the second option is wrong for all `a, b` that are not both `0`. -/
theorem which_way :
    (∀ (K : Type u) [Field K],
      (∃ B : Basis (Fin 2) K (Fin 2 → K), B 0 = ![2, 1] ∧ B 1 = ![1, 1]) ∧
      (∀ a b : K, !![2, 1; 1, 1] *ᵥ ![a, b] = a • ![2, 1] + b • ![1, 1]) ∧
      ∀ B : Basis (Fin 2) K (Fin 2 → K), B 0 = ![2, 1] → B 1 = ![1, 1] →
        (∀ p : Fin 2 → K, !![2, 1; 1, 1] *ᵥ ⇑(B.repr p) = p) ∧
        IsUnit (!![2, 1; 1, 1] : Matrix (Fin 2) (Fin 2) K) ∧
        (∀ p : Fin 2 → K, (!![2, 1; 1, 1] : Matrix (Fin 2) (Fin 2) K)⁻¹ *ᵥ p = ⇑(B.repr p)) ∧
        ⇑(B.repr ![1, 0]) = ![1, -1] ∧
        !![2, 1; 1, 1] *ᵥ ![1, 0] ≠ ⇑(B.repr ![1, 0])) ∧
    ∀ B : Basis (Fin 2) ℝ (Fin 2 → ℝ), B 0 = ![2, 1] → B 1 = ![1, 1] →
      ∀ a b : ℝ, !![2, 1; 1, 1] *ᵥ ![a, b] = ⇑(B.repr ![a, b]) ↔ a = 0 ∧ b = 0 := by
  have main : ∀ (K : Type u) [Field K] (a b : K),
      !![2, 1; 1, 1] *ᵥ ![a, b] = a • ![2, 1] + b • ![1, 1] := by
    intro K _ a b
    ext i; fin_cases i <;> simp [mulVec, dotProduct, Fin.sum_univ_two]; ring
  refine ⟨fun K _ => ⟨exists_basis _ _ (by norm_num), main K, fun B h0 h1 => ?_⟩,
    fun B h0 h1 a b => ⟨fun h => ?_, ?_⟩⟩
  · have hu : IsUnit (!![2, 1; 1, 1] : Matrix (Fin 2) (Fin 2) K) := by
      rw [isUnit_iff_isUnit_det, det_fin_two_of]; norm_num
    have hinv : ∀ p : Fin 2 → K,
        (!![2, 1; 1, 1] : Matrix (Fin 2) (Fin 2) K)⁻¹ *ᵥ p = ⇑(B.repr p) := by
      intro p
      conv_lhs => rw [← back B h0 h1 p]
      rw [mulVec_mulVec, nonsing_inv_mul _ ((isUnit_iff_isUnit_det _).1 hu), one_mulVec]
    have hc : ⇑(B.repr ![1, 0]) = ![1, -1] := by
      have : (![1, 0] : Fin 2 → K) = !![2, 1; 1, 1] *ᵥ ![1, -1] := by
        ext i; fin_cases i <;> simp [mulVec, dotProduct, Fin.sum_univ_two]; norm_num
      rw [← hinv, this, mulVec_mulVec, nonsing_inv_mul _ ((isUnit_iff_isUnit_det _).1 hu),
        one_mulVec]
    refine ⟨back B h0 h1, hu, hinv, hc, fun h => ?_⟩
    rw [hc, main] at h
    have h' : (2 : K) = 1 := by simpa using congrFun h 0
    exact one_ne_zero (α := K) (by linear_combination h')
  · have h2 := back B h0 h1 ![a, b]
    rw [← h] at h2
    have e0 := congrFun h2 0
    have e1 := congrFun h2 1
    simp [mulVec, dotProduct, Fin.sum_univ_two] at e0 e1
    constructor <;> linarith
  · rintro ⟨rfl, rfl⟩
    have : (![0, 0] : Fin 2 → ℝ) = 0 := by ext i; fin_cases i <;> rfl
    rw [this, map_zero, mulVec_zero]
    rfl

/-- Drill `dev.lin.bases.matrix.two-tables/stretch-in-another-basis`. Over every field in which `2` is not
`0`, and so over the real numbers, there is exactly one linear map of the plane that sends `(1, 1)` to
`3 (1, 1)` and `(1, -1)` to itself, and its matrix in the standard basis has the rows `2, 1` and `1, 2`.
The other parts are the steps of the explanation. -/
theorem stretch_in_another_basis (K : Type u) [Field K] (h2 : (2 : K) ≠ 0) :
    (∃! T : (Fin 2 → K) →ₗ[K] (Fin 2 → K),
      T ![1, 1] = (3 : K) • ![1, 1] ∧ T ![1, -1] = ![1, -1]) ∧
    (∀ T : (Fin 2 → K) →ₗ[K] (Fin 2 → K),
      T ![1, 1] = (3 : K) • ![1, 1] → T ![1, -1] = ![1, -1] →
      LinearMap.toMatrix (Pi.basisFun K (Fin 2)) (Pi.basisFun K (Fin 2)) T = !![2, 1; 1, 2] ∧
      T ![1, 0] = (3 / 2 : K) • ![1, 1] + (1 / 2 : K) • ![1, -1] ∧ T ![1, 0] = ![2, 1] ∧
      T ![0, 1] = (3 / 2 : K) • ![1, 1] - (1 / 2 : K) • ![1, -1] ∧ T ![0, 1] = ![1, 2]) ∧
    (![1, 0] : Fin 2 → K) = (1 / 2 : K) • ![1, 1] + (1 / 2 : K) • ![1, -1] ∧
    (![0, 1] : Fin 2 → K) = (1 / 2 : K) • ![1, 1] - (1 / 2 : K) • ![1, -1] := by
  have s0 : (![1, 0] : Fin 2 → K) = (1 / 2 : K) • ![1, 1] + (1 / 2 : K) • ![1, -1] := by
    ext i; fin_cases i <;> simp; field_simp; norm_num
  have s1 : (![0, 1] : Fin 2 → K) = (1 / 2 : K) • ![1, 1] - (1 / 2 : K) • ![1, -1] := by
    ext i; fin_cases i <;> simp; field_simp; norm_num
  have main : ∀ T : (Fin 2 → K) →ₗ[K] (Fin 2 → K),
      T ![1, 1] = (3 : K) • ![1, 1] → T ![1, -1] = ![1, -1] →
      LinearMap.toMatrix (Pi.basisFun K (Fin 2)) (Pi.basisFun K (Fin 2)) T = !![2, 1; 1, 2] ∧
      T ![1, 0] = (3 / 2 : K) • ![1, 1] + (1 / 2 : K) • ![1, -1] ∧ T ![1, 0] = ![2, 1] ∧
      T ![0, 1] = (3 / 2 : K) • ![1, 1] - (1 / 2 : K) • ![1, -1] ∧ T ![0, 1] = ![1, 2] := by
    intro T ha hb
    have t0 : T ![1, 0] = (3 / 2 : K) • ![1, 1] + (1 / 2 : K) • ![1, -1] := by
      rw [s0, map_add, map_smul, map_smul, ha, hb, smul_smul]
      congr 2; ring
    have t1 : T ![0, 1] = (3 / 2 : K) • ![1, 1] - (1 / 2 : K) • ![1, -1] := by
      rw [s1, map_sub, map_smul, map_smul, ha, hb, smul_smul]
      congr 2; ring
    have t0' : T ![1, 0] = ![2, 1] := by
      rw [t0]; ext i; fin_cases i <;> simp <;> field_simp <;> norm_num
    have t1' : T ![0, 1] = ![1, 2] := by
      rw [t1]; ext i; fin_cases i <;> simp <;> field_simp <;> norm_num
    exact ⟨toMatrix_std T _ _ _ _ t0' t1', t0, t0', t1, t1'⟩
  refine ⟨⟨Matrix.toLin' !![2, 1; 1, 2], ⟨?_, ?_⟩, fun T hT => ?_⟩, main, s0, s1⟩
  · ext i; fin_cases i <;> simp [mulVec, dotProduct, Fin.sum_univ_two] <;> norm_num
  · ext i; fin_cases i <;> simp [mulVec, dotProduct, Fin.sum_univ_two] <;> norm_num
  · have := (main T hT.1 hT.2).1
    apply LinearMap.toMatrix'.injective
    exact this.trans (LinearMap.toMatrix'.apply_symm_apply _).symm

/-! ### Of the map, or of the basis? -/

/-- Drill `dev.lin.bases.matrix.two-tables/survives-a-change`. The first part holds for every linear map
`T : V → V` of a vector space with a finite basis, over every field, and for any two bases: `A² = 0`
holds for one matrix exactly when it holds for the other, and so do "`A` has an inverse" and "`A` is the
identity matrix". The second part is the reason: these three say that `T ∘ T = 0`, that `T` is an
isomorphism, and that `T` sends each vector to itself. The third part refutes the other two options over
every field, by the map of the explanation: its matrix in the standard basis has the entry `0` in the
upper left corner and a column of zeros, and its matrix in the basis `(1, 0), (1, 1)` has the columns
`(-1, 1)` and `(-1, 1)`, and no entry `0`. -/
theorem survives_a_change :
    (∀ (K : Type u) (V : Type v) [Field K] [AddCommGroup V] [Module K V] (n m : ℕ)
      (b : Basis (Fin n) K V) (b' : Basis (Fin m) K V) (T : V →ₗ[K] V),
      n = m ∧
      (LinearMap.toMatrix b b T ^ 2 = 0 ↔ LinearMap.toMatrix b' b' T ^ 2 = 0) ∧
      (IsUnit (LinearMap.toMatrix b b T) ↔ IsUnit (LinearMap.toMatrix b' b' T)) ∧
      (LinearMap.toMatrix b b T = 1 ↔ LinearMap.toMatrix b' b' T = 1)) ∧
    (∀ (K : Type u) (V : Type v) [Field K] [AddCommGroup V] [Module K V] (n : ℕ)
      (b : Basis (Fin n) K V) (T : V →ₗ[K] V),
      (LinearMap.toMatrix b b T ^ 2 = 0 ↔ T ∘ₗ T = 0) ∧
      (IsUnit (LinearMap.toMatrix b b T) ↔ Function.Bijective T) ∧
      (LinearMap.toMatrix b b T = 1 ↔ ∀ x, T x = x)) ∧
    ∀ (K : Type u) [Field K], ∃ (T : (Fin 2 → K) →ₗ[K] (Fin 2 → K))
      (B : Basis (Fin 2) K (Fin 2 → K)),
      T ![1, 0] = ![0, 1] ∧ T ![0, 1] = 0 ∧ B 0 = ![1, 0] ∧ B 1 = ![1, 1] ∧
      T (B 0) = -B 0 + B 1 ∧ T (B 1) = -B 0 + B 1 ∧
      LinearMap.toMatrix (Pi.basisFun K (Fin 2)) (Pi.basisFun K (Fin 2)) T = !![0, 0; 1, 0] ∧
      LinearMap.toMatrix B B T = !![-1, -1; 1, 1] ∧
      (LinearMap.toMatrix (Pi.basisFun K (Fin 2)) (Pi.basisFun K (Fin 2)) T 0 0 = 0 ∧
        LinearMap.toMatrix B B T 0 0 ≠ 0) ∧
      ((∃ j, ∀ i, LinearMap.toMatrix (Pi.basisFun K (Fin 2)) (Pi.basisFun K (Fin 2)) T i j = 0) ∧
        ¬ ∃ j, ∀ i, LinearMap.toMatrix B B T i j = 0) ∧
      ∀ i j, LinearMap.toMatrix B B T i j ≠ 0 := by
  have reason : ∀ (K : Type u) (V : Type v) [Field K] [AddCommGroup V] [Module K V] (n : ℕ)
      (b : Basis (Fin n) K V) (T : V →ₗ[K] V),
      (LinearMap.toMatrix b b T ^ 2 = 0 ↔ T ∘ₗ T = 0) ∧
      (IsUnit (LinearMap.toMatrix b b T) ↔ Function.Bijective T) ∧
      (LinearMap.toMatrix b b T = 1 ↔ ∀ x, T x = x) := by
    intro K V _ _ _ n b T
    refine ⟨?_, ?_, ?_⟩
    · rw [pow_two, ← LinearMap.toMatrix_comp, LinearEquiv.map_eq_zero_iff]
    · rw [← Module.End.isUnit_iff]
      exact MulEquiv.isUnit_map (LinearMap.toMatrixAlgEquiv b)
    · rw [← LinearMap.toMatrix_id b, (LinearMap.toMatrix b b).injective.eq_iff, LinearMap.ext_iff]
      rfl
  refine ⟨fun K V _ _ _ n m b b' T => ?_, reason, fun K _ => ?_⟩
  · obtain ⟨h1, h2, h3⟩ := reason K V n b T
    obtain ⟨h1', h2', h3'⟩ := reason K V m b' T
    exact ⟨by simpa using Fintype.card_congr (b.indexEquiv b'), h1.trans h1'.symm,
      h2.trans h2'.symm, h3.trans h3'.symm⟩
  · obtain ⟨B, b0, b1⟩ := exists_basis (K := K) ![1, 0] ![1, 1] (by simp)
    let T : (Fin 2 → K) →ₗ[K] (Fin 2 → K) := Matrix.toLin' !![0, 0; 1, 0]
    have t0 : T ![1, 0] = ![0, 1] := by
      ext i; fin_cases i <;> simp [T]
    have t1 : T ![0, 1] = ![0, 0] := by
      ext i; fin_cases i <;> simp [T]
    have t2 : T ![1, 1] = ![0, 1] := by
      ext i; fin_cases i <;> simp [T]
    have c0 : T (B 0) = -B 0 + B 1 := by rw [b0, b1, t0]; simp
    have c1 : T (B 1) = -B 0 + B 1 := by rw [b0, b1, t2]; simp
    have m1 := toMatrix_std T _ _ _ _ t0 t1
    have m2 : LinearMap.toMatrix B B T = !![-1, -1; 1, 1] := by
      rw [toMatrix_eq_iff]
      intro j
      fin_cases j
      · simpa [Fin.sum_univ_two] using c0
      · simpa [Fin.sum_univ_two] using c1
    have nz : ∀ i j, LinearMap.toMatrix B B T i j ≠ 0 := by
      rw [m2]
      intro i j
      fin_cases i <;> fin_cases j <;> simp
    refine ⟨T, B, t0, by rw [t1]; simp, b0, b1, c0, c1, m1, m2, ⟨by rw [m1]; rfl, nz 0 0⟩,
      ⟨⟨1, fun i => ?_⟩, fun ⟨j, hj⟩ => nz 0 j (hj 0)⟩, nz⟩
    rw [m1]
    fin_cases i <;> rfl

/-! ### How many bases? -/

/-- The bases of the plane with a fixed order correspond to the independent pairs of vectors. -/
noncomputable def basisEquiv (K : Type*) [Field K] :
    Basis (Fin 2) K (Fin 2 → K) ≃ {s : Fin 2 → Fin 2 → K // LinearIndependent K s} where
  toFun b := ⟨b, b.linearIndependent⟩
  invFun s := pairBasis s.2
  left_inv b := by apply Basis.eq_of_apply_eq; intro i; simp
  right_inv s := Subtype.ext (funext fun i => pairBasis_apply s.2 i)

/-- Drill `dev.lin.bases.matrix.two-tables/count-bases`. Over every field with three elements the plane
has `9` vectors, `48` bases with a fixed order, and there are `48` invertible matrices with two rows and
two columns. The other parts are the explanation: `8` vectors are not `0`; each of them has `3`
multiples, and exactly `6` vectors can follow it in a basis; and a matrix is invertible
exactly when its columns are a basis, which is then the only one with these columns. -/
theorem count_bases (K : Type u) [Field K] (hK : Nat.card K = 3) :
    Nat.card (Fin 2 → K) = 9 ∧
    Nat.card (Basis (Fin 2) K (Fin 2 → K)) = 48 ∧
    Nat.card {M : Matrix (Fin 2) (Fin 2) K // IsUnit M} = 48 ∧
    Nat.card {x : Fin 2 → K // x ≠ 0} = 8 ∧
    (∀ x : Fin 2 → K, x ≠ 0 → Nat.card (Submodule.span K {x}) = 3 ∧
      Nat.card {y : Fin 2 → K // ∃ b : Basis (Fin 2) K (Fin 2 → K), b 0 = x ∧ b 1 = y} = 6) ∧
    (∀ M : Matrix (Fin 2) (Fin 2) K,
      IsUnit M ↔ ∃! b : Basis (Fin 2) K (Fin 2 → K), ∀ j, b j = M.col j) := by
  have : Finite K := Nat.finite_of_card_ne_zero (by omega)
  have : Fintype K := Fintype.ofFinite K
  have hF : Fintype.card K = 3 := by rw [← Nat.card_eq_fintype_card, hK]
  have h9 : Nat.card (Fin 2 → K) = 9 := by simp [hF]
  refine ⟨h9, ?_, ?_, ?_, fun x hx => ?_, fun M => ?_⟩
  · rw [Nat.card_congr (basisEquiv K), card_linearIndependent (by simp)]
    simp [Fin.prod_univ_two, hF]
  · let f : GL (Fin 2) K → {M : Matrix (Fin 2) (Fin 2) K // IsUnit M} := fun g => ⟨g, g.isUnit⟩
    have hf : Function.Bijective f :=
      ⟨fun g h e => Units.ext (congrArg Subtype.val e), fun ⟨_, g, hg⟩ => ⟨g, Subtype.ext hg⟩⟩
    rw [← Nat.card_congr (Equiv.ofBijective f hf)]
    refine (card_GL_field 2).trans ?_
    simp [Fin.prod_univ_two, hF]
  · have := Set.ncard_compl ({0} : Set (Fin 2 → K))
    rw [h9, Set.ncard_singleton] at this
    exact this
  · have h3 : Nat.card (Submodule.span K {x}) = 3 := by
      rw [← Nat.card_congr (LinearEquiv.toSpanNonzeroSingleton K _ x hx).toEquiv, hK]
    refine ⟨h3, ?_⟩
    have e : {y : Fin 2 → K | ∃ b : Basis (Fin 2) K (Fin 2 → K), b 0 = x ∧ b 1 = y} =
        (Submodule.span K {x} : Set (Fin 2 → K))ᶜ := by
      ext y
      have hp := LinearIndependent.pair_iff' (K := K) (y := y) hx
      simp only [Set.mem_ofPred_eq, Set.mem_compl_iff, SetLike.mem_coe,
        Submodule.mem_span_singleton, not_exists]
      refine Iff.trans ?_ hp
      constructor
      · rintro ⟨b, rfl, rfl⟩
        convert b.linearIndependent using 1
        ext i; fin_cases i <;> rfl
      · intro h
        exact ⟨pairBasis h, by simp, by simp⟩
    have hc := Set.ncard_compl (Submodule.span K {x} : Set (Fin 2 → K))
    rw [h9, ← e] at hc
    have h3' : (Submodule.span K {x} : Set (Fin 2 → K)).ncard = 3 := h3
    rw [h3'] at hc
    exact hc
  · rw [← linearIndependent_col_iff_isUnit]
    constructor
    · intro h
      refine ⟨pairBasis h, fun j => by simp, fun b hb => ?_⟩
      apply Basis.eq_of_apply_eq
      intro j
      rw [hb j]; simp
    · rintro ⟨b, hb, -⟩
      have : M.col = b := funext fun j => (hb j).symm
      rw [this]
      exact b.linearIndependent

end Arche.Drills.Items.TwoTables
