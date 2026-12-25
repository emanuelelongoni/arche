import Arche.Lessons.First.L2Annihilate.Vector
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.Trace
import Mathlib.Tactic

set_option autoImplicit false

namespace Arche.Drills.Items.MoveTheList

/-!
Certificates for the drills of `library/drills/dev.lin.annihilate.cyclic.move-the-list.yaml`.

A matrix acts on columns, `aeval T f` is `f(T)`, and `e₁, e₂, e₃` are `Pi.single 0 1`, `Pi.single 1 1`,
`Pi.single 2 1`. That some vector has the minimal polynomial of the whole operator is taken from
`Arche.Lessons.First.L2Annihilate.Vector`.
-/

open Polynomial Module Matrix
open Arche.Lessons.First.L2Annihilate

/-! ### Lists with a rule -/

/-- The list `x` follows the rule `x (m+2) = x (m+1) + 2 x m`. -/
def Follows (x : ℕ → ℝ) : Prop := ∀ m, x (m + 2) = x (m + 1) + 2 * x m

/-- The list that begins with `p, q` and follows the rule. -/
def listFrom (p q : ℝ) : ℕ → ℝ
  | 0 => p
  | 1 => q
  | m + 2 => listFrom p q (m + 1) + 2 * listFrom p q m

/-- Two lists that follow the rule and agree in the places `0` and `1` are equal. -/
theorem eq_of_first_two {x y : ℕ → ℝ} (hx : Follows x) (hy : Follows y) (h0 : x 0 = y 0)
    (h1 : x 1 = y 1) : x = y := by
  have h : ∀ m, x m = y m ∧ x (m + 1) = y (m + 1) := by
    intro m
    induction m with
    | zero => exact ⟨h0, h1⟩
    | succ m ih => exact ⟨ih.2, by rw [hx m, hy m, ih.1, ih.2]⟩
  exact funext fun m => (h m).1

/-- **The rule `x (m+2) = x (m+1) + 2 x m` with the beginning `3, 3`.** There is exactly one such list.
It is `a 2^m + b (-1)^m` exactly for `a = 2` and `b = 1`, and `x 5 = 63`. The lists `2^m` and `(-1)^m`
follow the rule, whose polynomial is `t² - t - 2 = (t - 2)(t + 1)`. -/
theorem solve_the_rule :
    (∀ x : ℕ → ℝ, x 0 = 3 → x 1 = 3 → Follows x →
      (∀ a b : ℝ, (∀ m, x m = a * 2 ^ m + b * (-1) ^ m) ↔ a = 2 ∧ b = 1) ∧ x 5 = 63) ∧
    (∃! x : ℕ → ℝ, x 0 = 3 ∧ x 1 = 3 ∧ Follows x) ∧
    (Follows fun m => 2 ^ m) ∧ (Follows fun m => (-1) ^ m) ∧
    (X ^ 2 - X - 2 : ℝ[X]) = (X - 2) * (X + 1) := by
  have sol : ∀ a b : ℝ, Follows fun m => a * 2 ^ m + b * (-1) ^ m := fun a b m => by ring
  refine ⟨fun x h0 h1 hx => ⟨fun a b => ⟨fun h => ?_, ?_⟩, ?_⟩,
    ⟨listFrom 3 3, ⟨rfl, rfl, fun _ => rfl⟩, fun y hy =>
      eq_of_first_two hy.2.2 (fun _ => rfl) hy.1 hy.2.1⟩,
    fun m => by ring, fun m => by ring, by ring⟩
  · have e0 := h 0
    have e1 := h 1
    rw [h0] at e0
    rw [h1] at e1
    constructor <;> linarith
  · rintro ⟨rfl, rfl⟩ m
    exact congrFun (eq_of_first_two hx (sol 2 1) (by norm_num [h0]) (by norm_num [h1])) m
  · rw [hx 3, hx 2, hx 1, hx 0, h0, h1]; norm_num

/-- **A list from `e` and its shift.** Let `e` and `y` follow the rule, `e` with the beginning `0, 1`
and `y` with the beginning `4, 5`. Then `e` goes on with `1, 3, 5, 11`, its shift follows the rule, and
`y = a e + b e⁺` holds in all places exactly for `a = 1` and `b = 4`. Such lists exist. -/
theorem from_the_shifts :
    (∀ e y : ℕ → ℝ, e 0 = 0 → e 1 = 1 → Follows e → y 0 = 4 → y 1 = 5 → Follows y →
      (e 2 = 1 ∧ e 3 = 3 ∧ e 4 = 5 ∧ e 5 = 11) ∧ (Follows fun m => e (m + 1)) ∧
      ∀ a b : ℝ, (∀ m, y m = a * e m + b * e (m + 1)) ↔ a = 1 ∧ b = 4) ∧
    ∃ e y : ℕ → ℝ, (e 0 = 0 ∧ e 1 = 1 ∧ Follows e) ∧ y 0 = 4 ∧ y 1 = 5 ∧ Follows y := by
  refine ⟨fun e y e0 e1 he y0 y1 hy => ?_,
    listFrom 0 1, listFrom 4 5, ⟨rfl, rfl, fun _ => rfl⟩, rfl, rfl, fun _ => rfl⟩
  have e2 : e 2 = 1 := by rw [he 0, e0, e1]; norm_num
  have e3 : e 3 = 3 := by rw [he 1, e1, e2]; norm_num
  have e4 : e 4 = 5 := by rw [he 2, e2, e3]; norm_num
  have e5 : e 5 = 11 := by rw [he 3, e3, e4]; norm_num
  refine ⟨⟨e2, e3, e4, e5⟩, fun m => he (m + 1), fun a b => ⟨fun h => ?_, ?_⟩⟩
  · have h0 := h 0
    have h1 := h 1
    norm_num [e0, e1, e2, y0, y1] at h0 h1
    constructor <;> linarith
  · rintro ⟨rfl, rfl⟩ m
    refine congrFun (eq_of_first_two (y := fun m => 1 * e m + 4 * e (m + 1)) hy (fun m => ?_) ?_ ?_) m
    · linear_combination he m + 4 * he (m + 1)
    · norm_num [e0, e1, y0]
    · norm_num [e1, e2, y1]

/-! ### Cyclic vectors -/

section Cyclic

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

/-- `v` is cyclic for `T`: the vectors `v, T v, …, T^(n-1) v` are a basis, where `n` is the dimension of
the space. -/
def IsCyclic (T : End K V) (v : V) : Prop :=
  ∃ b : Basis (Fin (finrank K V)) K V, ∀ i, b i = (T ^ (i : ℕ)) v

/-- There is a cyclic vector exactly if no polynomial `f ≠ 0` of degree less than the dimension gives
`f(T) = 0`. -/
theorem exists_isCyclic_iff [FiniteDimensional K V] (T : End K V) :
    (∃ v, IsCyclic T v) ↔ ∀ f : K[X], f ≠ 0 → f.natDegree < finrank K V → aeval T f ≠ 0 := by
  obtain ⟨⟨m, hm, -⟩, each, -, -⟩ := Vector.vector (finrank K V) rfl T
  constructor
  · rintro ⟨v, hv⟩ f f0 hd hf
    obtain ⟨a, ha, -⟩ := each v
    have da := (Vector.basis_iff rfl ha).1 hv
    have := natDegree_le_of_dvd ((Vector.kills_iff ha f).1 (by rw [hf, LinearMap.zero_apply])) f0
    omega
  · intro h
    obtain ⟨v, hv⟩ := Vector.cyclic_vector hm
    refine ⟨v, (Vector.basis_iff rfl hv).2 (le_antisymm ?_ ?_)⟩
    · simpa using (Vector.independent hv).fintype_card_le_finrank
    · by_contra hlt
      exact h m hm.1.ne_zero (not_le.1 hlt) ((hm.2 m).2 dvd_rfl)

/-- In `K^n` the vector `v` is cyclic exactly if the matrix with the columns `v, T v, …, T^(n-1) v` has
a determinant different from `0`. -/
theorem isCyclic_iff_det {n : ℕ} (T : End K (Fin n → K)) (v : Fin n → K) :
    IsCyclic T v ↔ (Matrix.of fun i j : Fin n => (T ^ (j : ℕ)) v i).det ≠ 0 := by
  have hn : finrank K (Fin n → K) = n := by simp
  have key : IsCyclic T v ↔ LinearIndependent K fun j : Fin n => (T ^ (j : ℕ)) v := by
    unfold IsCyclic
    rw [hn]
    constructor
    · rintro ⟨b, hb⟩
      have := b.linearIndependent
      rwa [show (⇑b) = fun j : Fin n => (T ^ (j : ℕ)) v from funext hb] at this
    · intro h
      have top := h.span_eq_top_of_card_eq_finrank' (by simp)
      exact ⟨Basis.mk h top.ge, fun i => Basis.mk_apply _ _ i⟩
  rw [key, ← isUnit_iff_ne_zero, ← Matrix.isUnit_iff_isUnit_det,
    ← Matrix.linearIndependent_col_iff_isUnit]
  rfl

/-- The criterion for a matrix `A` of size `n`: there is a cyclic vector exactly if no polynomial
`f ≠ 0` of degree less than `n` gives `f(A) = 0`. -/
theorem exists_isCyclic_matrix_iff {n : ℕ} (A : Matrix (Fin n) (Fin n) K) :
    (∃ v, IsCyclic A.mulVecLin v) ↔ ∀ f : K[X], f ≠ 0 → f.natDegree < n → aeval A f ≠ 0 := by
  have e : ∀ f : K[X], aeval A.mulVecLin f = 0 ↔ aeval A f = 0 := fun f => by
    have h : aeval A.mulVecLin f = Matrix.toLinAlgEquiv' (aeval A f) :=
      Polynomial.aeval_algHom_apply (Matrix.toLinAlgEquiv' (R := K) (n := Fin n)).toAlgHom A f
    rw [h, map_eq_zero_iff _ (Matrix.toLinAlgEquiv' (R := K) (n := Fin n)).injective]
  rw [exists_isCyclic_iff]
  simp only [ne_eq, e, finrank_fin_fun]

end Cyclic

/-- **Cyclic vectors of `T(x, y, z) = (x, 2y, 3z)`.** The vectors `v, T v, T² v` for `v = (a, b, c)` have
the determinant `abc · 2`, so `v` is cyclic exactly if `a, b, c` are all different from `0`. Of the five
vectors `(1, 1, 1)` and `(2, -1, 5)` are cyclic, and `(1, 0, 1)`, `(0, 0, 1)`, `(1, 2, 0)` are not. There
is exactly one such linear map. -/
theorem which_vectors :
    (∀ T : End ℝ (Fin 3 → ℝ), (∀ x y z, T ![x, y, z] = ![x, 2 * y, 3 * z]) →
      (IsCyclic T ![1, 1, 1] ∧ ¬ IsCyclic T ![1, 0, 1] ∧ IsCyclic T ![2, -1, 5] ∧
        ¬ IsCyclic T ![0, 0, 1] ∧ ¬ IsCyclic T ![1, 2, 0]) ∧
      ∀ a b c : ℝ,
        (Matrix.of fun i j : Fin 3 => (T ^ (j : ℕ)) ![a, b, c] i).det = a * b * c * 2 ∧
        (IsCyclic T ![a, b, c] ↔ a ≠ 0 ∧ b ≠ 0 ∧ c ≠ 0)) ∧
    ∃! T : End ℝ (Fin 3 → ℝ), ∀ x y z, T ![x, y, z] = ![x, 2 * y, 3 * z] := by
  constructor
  · intro T hT
    have d : ∀ a b c : ℝ,
        (Matrix.of fun i j : Fin 3 => (T ^ (j : ℕ)) ![a, b, c] i).det = a * b * c * 2 := by
      intro a b c
      have h2 : (T ^ 2) ![a, b, c] = ![a, 2 * (2 * b), 3 * (3 * c)] := by
        rw [pow_two, mul_apply_eq_comp, hT, hT]
      simp [Matrix.det_fin_three, h2, hT]
      ring
    have c : ∀ a b c : ℝ, IsCyclic T ![a, b, c] ↔ a ≠ 0 ∧ b ≠ 0 ∧ c ≠ 0 := by
      intro a b c
      rw [isCyclic_iff_det, d]
      simp [and_assoc]
    refine ⟨?_, fun a b c' => ⟨d a b c', c a b c'⟩⟩
    simp only [c]
    norm_num
  · refine ⟨(Matrix.diagonal ![1, 2, 3]).mulVecLin, fun x y z => ?_, fun T hT => ?_⟩
    · ext i; fin_cases i <;> simp [Matrix.mulVec_diagonal]
    · refine LinearMap.ext fun v => ?_
      have hv : v = ![v 0, v 1, v 2] := by ext i; fin_cases i <;> rfl
      rw [hv, hT]
      ext i; fin_cases i <;> simp [Matrix.mulVec_diagonal]

/-- **Which matrices have a cyclic vector?** Over every field a matrix of size `n` has one exactly if no
polynomial `f ≠ 0` of degree less than `n` gives `f(A) = 0`. The first, the third and the fifth matrix
have none, and they satisfy `t - 1`, `(t - 1)(t - 2)` and `(t - 2)²`. For the second and the fourth
`(0, 1)` is a cyclic vector. -/
theorem which_operators :
    let A₁ : Matrix (Fin 2) (Fin 2) ℝ := !![1, 0; 0, 1]
    let A₂ : Matrix (Fin 2) (Fin 2) ℝ := !![1, 1; 0, 1]
    let A₃ : Matrix (Fin 3) (Fin 3) ℝ := !![1, 0, 0; 0, 1, 0; 0, 0, 2]
    let A₄ : Matrix (Fin 2) (Fin 2) ℝ := !![0, -1; 1, 0]
    let A₅ : Matrix (Fin 3) (Fin 3) ℝ := !![2, 1, 0; 0, 2, 0; 0, 0, 2]
    ((¬ ∃ v, IsCyclic A₁.mulVecLin v) ∧ (∃ v, IsCyclic A₂.mulVecLin v) ∧
      (¬ ∃ v, IsCyclic A₃.mulVecLin v) ∧ (∃ v, IsCyclic A₄.mulVecLin v) ∧
      ¬ ∃ v, IsCyclic A₅.mulVecLin v) ∧
    (aeval A₁ (X - C 1 : ℝ[X]) = 0 ∧ aeval A₃ ((X - C 1) * (X - C 2) : ℝ[X]) = 0 ∧
      aeval A₅ ((X - C 2) ^ 2 : ℝ[X]) = 0) ∧
    (IsCyclic A₂.mulVecLin ![0, 1] ∧ IsCyclic A₄.mulVecLin ![0, 1]) ∧
    ∀ {K : Type*} [Field K] {n : ℕ} (A : Matrix (Fin n) (Fin n) K),
      (∃ v, IsCyclic A.mulVecLin v) ↔
        ∀ f : K[X], f ≠ 0 → f.natDegree < n → aeval A f ≠ 0 := by
  intro A₁ A₂ A₃ A₄ A₅
  have lin : ∀ {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (r : ℝ),
      aeval A (X - C r) = A - r • (1 : Matrix (Fin n) (Fin n) ℝ) := fun A r => by
    rw [map_sub, aeval_X, aeval_C, Algebra.algebraMap_eq_smul_one]
  have s1 : aeval A₁ (X - C 1 : ℝ[X]) = 0 := by
    rw [lin]
    ext i j; fin_cases i <;> fin_cases j <;> simp [A₁]
  have s3 : aeval A₃ ((X - C 1) * (X - C 2) : ℝ[X]) = 0 := by
    rw [map_mul, lin, lin]
    ext i j; fin_cases i <;> fin_cases j <;> norm_num [A₃, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.one_apply]
  have s5 : aeval A₅ ((X - C 2) ^ 2 : ℝ[X]) = 0 := by
    rw [map_pow, lin, pow_two]
    ext i j; fin_cases i <;> fin_cases j <;> norm_num [A₅, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.one_apply]
  have c2 : IsCyclic A₂.mulVecLin ![0, 1] := by
    rw [isCyclic_iff_det]
    simp [Matrix.det_fin_two, A₂]
  have c4 : IsCyclic A₄.mulVecLin ![0, 1] := by
    rw [isCyclic_iff_det]
    simp [Matrix.det_fin_two, A₄]
  refine ⟨⟨fun h => ?_, ⟨_, c2⟩, fun h => ?_, ⟨_, c4⟩, fun h => ?_⟩, ⟨s1, s3, s5⟩, ⟨c2, c4⟩,
    fun A => exists_isCyclic_matrix_iff A⟩
  · exact (exists_isCyclic_matrix_iff A₁).1 h _ (X_sub_C_ne_zero 1) (by rw [natDegree_X_sub_C]; simp) s1
  · refine (exists_isCyclic_matrix_iff A₃).1 h _
      (mul_ne_zero (X_sub_C_ne_zero 1) (X_sub_C_ne_zero 2)) ?_ s3
    rw [natDegree_mul (X_sub_C_ne_zero 1) (X_sub_C_ne_zero 2), natDegree_X_sub_C, natDegree_X_sub_C]
    norm_num
  · refine (exists_isCyclic_matrix_iff A₅).1 h _ (pow_ne_zero 2 (X_sub_C_ne_zero 2)) ?_ s5
    rw [natDegree_pow, natDegree_X_sub_C]
    norm_num

/-! ### Reading the last column -/

/-- **The equation of a companion matrix of size three.** `C³ = a C² + b C + c I` holds exactly for
`a = 7`, `b = -14`, `c = 8`. The matrix sends `e₁` to `e₂`, `e₂` to `e₃` and `e₃` to
`8 e₁ - 14 e₂ + 7 e₃`. -/
theorem read_the_equation :
    let C : Matrix (Fin 3) (Fin 3) ℝ := !![0, 0, 8; 1, 0, -14; 0, 1, 7]
    (∀ a b c : ℝ, C ^ 3 = a • C ^ 2 + b • C + c • (1 : Matrix (Fin 3) (Fin 3) ℝ) ↔
      a = 7 ∧ b = -14 ∧ c = 8) ∧
    C *ᵥ ![1, 0, 0] = ![0, 1, 0] ∧ C *ᵥ ![0, 1, 0] = ![0, 0, 1] ∧
    C *ᵥ ![0, 0, 1] = (8 : ℝ) • ![1, 0, 0] - (14 : ℝ) • ![0, 1, 0] + (7 : ℝ) • ![0, 0, 1] := by
  intro C
  have h2 : C ^ 2 = !![0, 8, 56; 0, -14, -90; 1, 7, 35] := by
    rw [pow_two]
    ext i j; fin_cases i <;> fin_cases j <;> norm_num [C, Matrix.mul_apply, Fin.sum_univ_succ]
  have h3 : C ^ 3 = !![8, 56, 280; -14, -90, -434; 7, 35, 155] := by
    rw [pow_succ, h2]
    ext i j; fin_cases i <;> fin_cases j <;> norm_num [C, Matrix.mul_apply, Fin.sum_univ_succ]
  refine ⟨fun a b c => ⟨fun h => ?_, ?_⟩, ?_, ?_, ?_⟩
  · rw [h3, h2] at h
    have h0 := congrFun (congrFun h 0) 0
    have h1 := congrFun (congrFun h 1) 0
    have h2 := congrFun (congrFun h 2) 0
    simp [C] at h0 h1 h2
    exact ⟨h2.symm, h1.symm, h0.symm⟩
  · rintro ⟨rfl, rfl, rfl⟩
    rw [h3, h2]
    ext i j; fin_cases i <;> fin_cases j <;> norm_num [C]
  all_goals
    ext i; fin_cases i <;> norm_num [C, Matrix.mulVec, dotProduct, Fin.sum_univ_succ]

/-- **Trace and determinant from one vector.** Let `v, T v` be a basis of a real space, and let
`T² v = 3 v - 2 T v`. In this basis `T` has the matrix with the rows `(0, 3)` and `(1, -2)`. So the trace
is `-2`, the determinant is `-3`, and the characteristic polynomial is `t² + 2t - 3`. The last part says
that the hypotheses can be met. -/
theorem trace_and_determinant :
    (∀ {V : Type*} [AddCommGroup V] [Module ℝ V] (T : End ℝ V) (v : V) (b : Basis (Fin 2) ℝ V),
      b 0 = v → b 1 = T v → (T ^ 2) v = (3 : ℝ) • v - (2 : ℝ) • T v →
      LinearMap.toMatrix b b T = !![0, 3; 1, -2] ∧
      LinearMap.trace ℝ V T = -2 ∧ LinearMap.det T = -3 ∧
      (LinearMap.toMatrix b b T).charpoly = X ^ 2 + 2 * X - 3) ∧
    ∃ (T : End ℝ (Fin 2 → ℝ)) (v : Fin 2 → ℝ) (b : Basis (Fin 2) ℝ (Fin 2 → ℝ)),
      b 0 = v ∧ b 1 = T v ∧ (T ^ 2) v = (3 : ℝ) • v - (2 : ℝ) • T v := by
  constructor
  · intro V _ _ T v b h0 h1 h
    have t0 : T (b 0) = b 1 := by rw [h0, h1]
    have t1 : T (b 1) = (3 : ℝ) • b 0 - (2 : ℝ) • b 1 := by
      rw [h1, h0, ← h, pow_two, mul_apply_eq_comp]
    have hM : LinearMap.toMatrix b b T = !![0, 3; 1, -2] := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [LinearMap.toMatrix_apply, t0, t1]
    refine ⟨hM, ?_, ?_, ?_⟩
    · rw [LinearMap.trace_eq_matrix_trace ℝ b, hM]; simp [Matrix.trace_fin_two]
    · rw [← LinearMap.det_toMatrix b, hM]; simp [Matrix.det_fin_two]
    · rw [hM, Matrix.charpoly_fin_two]
      have c2 : (C (-2 : ℝ) : ℝ[X]) = -2 := by rw [C_neg]; rfl
      have c3 : (C (-3 : ℝ) : ℝ[X]) = -3 := by rw [C_neg]; rfl
      have t : (!![0, 3; 1, -2] : Matrix (Fin 2) (Fin 2) ℝ).trace = -2 := by
        simp [Matrix.trace_fin_two]
      have d : (!![0, 3; 1, -2] : Matrix (Fin 2) (Fin 2) ℝ).det = -3 := by
        simp [Matrix.det_fin_two]
      rw [t, d, c2, c3]; ring
  · refine ⟨(!![0, 3; 1, -2] : Matrix (Fin 2) (Fin 2) ℝ).mulVecLin, ![1, 0], Pi.basisFun ℝ (Fin 2),
      ?_, ?_, ?_⟩
    · ext i; fin_cases i <;> simp
    · ext i; fin_cases i <;> simp
    · rw [pow_two, mul_apply_eq_comp]
      ext i; fin_cases i <;> norm_num [Matrix.mulVec, dotProduct, Fin.sum_univ_succ]

/-! ### Only polynomials? -/

/-- **Polynomials in the diagonal matrix with `1, 1, 2`.** `f(T)` is the diagonal matrix with
`f(1), f(1), f(2)`, and already `f = a₀ + a₁ t` takes any two given values at `1` and `2`. So the first,
the third and the fifth matrix are polynomials in `T`, and the second and the fourth are not. All five
commute with `T`; so not everything that commutes with `T` is a polynomial in `T`. -/
theorem polynomials_in_a_matrix :
    let T : Matrix (Fin 3) (Fin 3) ℝ := diagonal ![1, 1, 2]
    let E : Matrix (Fin 3) (Fin 3) ℝ := !![0, 1, 0; 0, 0, 0; 0, 0, 0]
    ((∃ f : ℝ[X], aeval T f = diagonal ![3, 3, 0]) ∧ (¬ ∃ f : ℝ[X], aeval T f = diagonal ![1, 2, 3]) ∧
      (∃ f : ℝ[X], aeval T f = diagonal ![0, 0, 1]) ∧ (¬ ∃ f : ℝ[X], aeval T f = E) ∧
      ∃ f : ℝ[X], aeval T f = diagonal ![5, 5, 5]) ∧
    (∀ f : ℝ[X], aeval T f = diagonal ![f.eval 1, f.eval 1, f.eval 2]) ∧
    (∀ p q : ℝ, ∃ a₀ a₁ : ℝ, (C a₀ + C a₁ * X).eval 1 = p ∧ (C a₀ + C a₁ * X).eval 2 = q) ∧
    (Commute (diagonal ![3, 3, 0]) T ∧ Commute (diagonal ![1, 2, 3]) T ∧
      Commute (diagonal ![0, 0, 1]) T ∧ Commute E T ∧ Commute (diagonal ![5, 5, 5]) T) ∧
    ¬ ∀ M, Commute M T → ∃ f : ℝ[X], aeval T f = M := by
  intro T E
  have val : ∀ f : ℝ[X], aeval T f = diagonal ![f.eval 1, f.eval 1, f.eval 2] := by
    intro f
    have h : aeval T f = diagonal (aeval (![1, 1, 2] : Fin 3 → ℝ) f) :=
      Polynomial.aeval_algHom_apply (Matrix.diagonalAlgHom ℝ) (![1, 1, 2] : Fin 3 → ℝ) f
    rw [h]
    congr 1
    ext i
    rw [Polynomial.aeval_fn_apply]
    fin_cases i <;> simp [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map]
  have free : ∀ p q : ℝ, ∃ a₀ a₁ : ℝ,
      (C a₀ + C a₁ * X).eval 1 = p ∧ (C a₀ + C a₁ * X).eval 2 = q := fun p q =>
    ⟨2 * p - q, q - p, by simp; ring, by simp; ring⟩
  have get : ∀ p q : ℝ, ∃ f : ℝ[X], aeval T f = diagonal ![p, p, q] := by
    intro p q
    obtain ⟨a, b, h1, h2⟩ := free p q
    exact ⟨_, by rw [val, h1, h2]⟩
  have no2 : ¬ ∃ f : ℝ[X], aeval T f = diagonal ![1, 2, 3] := by
    rintro ⟨f, h⟩
    rw [val] at h
    have h0 := congrFun (congrFun h 0) 0
    have h1 := congrFun (congrFun h 1) 1
    simp at h0 h1
    linarith
  have no4 : ¬ ∃ f : ℝ[X], aeval T f = E := by
    rintro ⟨f, h⟩
    rw [val] at h
    have h0 := congrFun (congrFun h 0) 1
    simp [E] at h0
  have cd : ∀ d : Fin 3 → ℝ, Commute (diagonal d) T := fun d => by
    rw [commute_iff_eq, diagonal_mul_diagonal, diagonal_mul_diagonal]
    simp only [mul_comm]
  have cE : Commute E T := by
    rw [commute_iff_eq]
    ext i j; fin_cases i <;> fin_cases j <;> simp [E, T]
  exact ⟨⟨get 3 0, no2, get 0 1, no4, get 5 5⟩, val, free, ⟨cd _, cd _, cd _, cE, cd _⟩,
    fun h => no4 (h E cE)⟩

/-- **How many matrices commute?** Over the field with two elements exactly `8` matrices of size three
commute with `C`: `C` sends `e₁` to `e₂` and `e₂` to `e₃`, the matrices that commute with `C` are the
`a + b C + c C²`, and such a matrix has the first column `(a, b, c)`. All `16` matrices of size two
commute with the identity. -/
theorem how_many_commute :
    let C : Matrix (Fin 3) (Fin 3) (ZMod 2) := !![0, 0, 1; 1, 0, 1; 0, 1, 0]
    Nat.card {M : Matrix (Fin 3) (Fin 3) (ZMod 2) // M * C = C * M} = 8 ∧
    Nat.card {M : Matrix (Fin 2) (Fin 2) (ZMod 2) // M * 1 = 1 * M} = 16 ∧
    (C *ᵥ ![1, 0, 0] = ![0, 1, 0] ∧ (C ^ 2) *ᵥ ![1, 0, 0] = ![0, 0, 1]) ∧
    (∀ M, M * C = C * M ↔ ∃ a b c : ZMod 2, M = a • 1 + b • C + c • C ^ 2) ∧
    ∀ a b c : ZMod 2, (a • 1 + b • C + c • C ^ 2) *ᵥ ![1, 0, 0] = ![a, b, c] := by
  intro C
  have h2 : C ^ 2 = !![0, 1, 0; 0, 1, 1; 1, 0, 1] := by decide
  have col : ∀ a b c : ZMod 2, (a • 1 + b • C + c • C ^ 2) *ᵥ ![1, 0, 0] = ![a, b, c] := by
    intro a b c
    rw [h2]
    ext i; fin_cases i <;> simp [C, Matrix.mulVec, dotProduct, Fin.sum_univ_succ]
  have comm : ∀ a b c : ZMod 2, (a • 1 + b • C + c • C ^ 2) * C = C * (a • 1 + b • C + c • C ^ 2) := by
    intro a b c
    simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, one_mul, mul_one, ← pow_succ,
      ← pow_succ']
  have form : ∀ M, M * C = C * M → M = M 0 0 • 1 + M 1 0 • C + M 2 0 • C ^ 2 := by
    intro M h
    have e : ∀ i j, (M * C) i j = (C * M) i j := fun i j => by rw [h]
    have a0 := e 0 0
    have a1 := e 1 0
    have a2 := e 2 0
    have b0 := e 0 1
    have b1 := e 1 1
    have b2 := e 2 1
    simp [C, Matrix.mul_apply, Fin.sum_univ_succ] at a0 a1 a2 b0 b1 b2
    rw [h2]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [C, a0, a1, a2, b0, b1, b2, add_comm]
  let eq : {M : Matrix (Fin 3) (Fin 3) (ZMod 2) // M * C = C * M} ≃ (Fin 3 → ZMod 2) :=
    { toFun := fun M i => M.1 i 0
      invFun := fun p => ⟨p 0 • 1 + p 1 • C + p 2 • C ^ 2, comm _ _ _⟩
      left_inv := fun M => Subtype.ext (form M.1 M.2).symm
      right_inv := fun p => by
        change (fun i => (p 0 • 1 + p 1 • C + p 2 • C ^ 2 : Matrix (Fin 3) (Fin 3) (ZMod 2)) i 0) = p
        rw [h2]
        ext i; fin_cases i <;> simp [C] }
  refine ⟨?_, ?_, ⟨by decide, by decide⟩, fun M => ⟨fun h => ⟨_, _, _, form M h⟩, ?_⟩, col⟩
  · rw [Nat.card_congr eq]; simp
  · rw [Nat.card_congr (Equiv.subtypeUnivEquiv fun M => by rw [mul_one, one_mul])]
    simp [Matrix, Nat.card_eq_fintype_card]
  · rintro ⟨a, b, c, rfl⟩
    exact comm a b c

end Arche.Drills.Items.MoveTheList
