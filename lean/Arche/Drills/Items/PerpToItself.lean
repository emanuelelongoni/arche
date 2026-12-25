import Arche.Lessons.First.L2Nearest.Forms
import Arche.Lessons.First.L2Nearest.SelfPerp
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.Tactic

set_option autoImplicit false

namespace Arche.Drills.Items.PerpToItself

/-!
Certificates for the drills of `library/drills/dev.lin.nearest.form.perpendicular-to-itself.yaml`.

A list `(x₁, x₂)` is a function on `Fin 2`, so `x₁` is `x 0` and `x₂` is `x 1`. `perp b U` is `U^⊥`, the
space of all `v` with `b(v,u) = 0` for all `u ∈ U`. `gram b f` is the table with the entries
`b(fᵢ, fⱼ)`. `dot K n` is the form `x₁y₁ + ⋯ + xₙyₙ` on `Kⁿ`. `K ∙ v` is the line of `v`.
-/

open Module Matrix Arche.Lessons.First.L2Nearest.Forms Arche.Lessons.First.L2Nearest.SelfPerp
open LinearMap (BilinForm)

/-! ### Bilinear, perpendicular -/

/-- Bilinear, as the drill says it: linear in `x` for fixed `y`, and linear in `y` for fixed `x`. -/
def Bilinear (f : (Fin 2 → ℝ) → (Fin 2 → ℝ) → ℝ) : Prop :=
  (∀ y, IsLinearMap ℝ fun x => f x y) ∧ ∀ x, IsLinearMap ℝ fun y => f x y

/-- Every sum of terms `c xᵢ yⱼ` is bilinear. -/
theorem bilinear_sum (c : Fin 2 → Fin 2 → ℝ) :
    Bilinear fun x y => ∑ i, ∑ j, c i j * (x i * y j) := by
  constructor <;> intro z <;> constructor <;> intros <;>
    simp only [Fin.sum_univ_two, Pi.add_apply, Pi.smul_apply, smul_eq_mul] <;> ring

/-- **Which are bilinear?** `x₁y₂`, `x₁y₁ - 3x₂y₂` and `0` are, and `x₁ + y₁`, `x₁x₂y₁` and `|x₁y₁|` are
not. Every sum of terms `c xᵢyⱼ` is bilinear, and the first three are such sums. Doubling `y` does not
always double `x₁ + y₁`; doubling `x` makes `x₁x₂y₁` four times as large; and `|x₁y₁|` is the same for
`x` and `-x`. -/
theorem which_are_bilinear :
    (Bilinear (fun x y => x 0 * y 1) ∧ Bilinear (fun x y => x 0 * y 0 - 3 * (x 1 * y 1)) ∧
      ¬ Bilinear (fun x y => x 0 + y 0) ∧ ¬ Bilinear (fun x y => x 0 * x 1 * y 0) ∧
      Bilinear (fun _ _ => 0) ∧ ¬ Bilinear (fun x y => |x 0 * y 0|)) ∧
    ((∀ c : Fin 2 → Fin 2 → ℝ, Bilinear fun x y => ∑ i, ∑ j, c i j * (x i * y j)) ∧
      (∃ c : Fin 2 → Fin 2 → ℝ, ∀ x y : Fin 2 → ℝ,
        x 0 * y 1 = ∑ i, ∑ j, c i j * (x i * y j)) ∧
      (∃ c : Fin 2 → Fin 2 → ℝ, ∀ x y : Fin 2 → ℝ,
        x 0 * y 0 - 3 * (x 1 * y 1) = ∑ i, ∑ j, c i j * (x i * y j)) ∧
      ∃ c : Fin 2 → Fin 2 → ℝ, ∀ x y : Fin 2 → ℝ, 0 = ∑ i, ∑ j, c i j * (x i * y j)) ∧
    (∃ x y : Fin 2 → ℝ, x 0 + ((2 : ℝ) • y) 0 ≠ 2 * (x 0 + y 0)) ∧
    (∀ x y : Fin 2 → ℝ,
      ((2 : ℝ) • x) 0 * ((2 : ℝ) • x) 1 * y 0 = 4 * (x 0 * x 1 * y 0)) ∧
    ∀ x y : Fin 2 → ℝ, |(-x) 0 * y 0| = |x 0 * y 0| := by
  have c1 : ∀ x y : Fin 2 → ℝ,
      x 0 * y 1 = ∑ i, ∑ j, !![0, 1; 0, 0] i j * (x i * y j) := by
    intro x y; simp [Fin.sum_univ_two]
  have c2 : ∀ x y : Fin 2 → ℝ,
      x 0 * y 0 - 3 * (x 1 * y 1) = ∑ i, ∑ j, !![1, 0; 0, -3] i j * (x i * y j) := by
    intro x y; simp [Fin.sum_univ_two]; ring
  have c3 : ∀ x y : Fin 2 → ℝ,
      0 = ∑ i, ∑ j, (0 : Matrix (Fin 2) (Fin 2) ℝ) i j * (x i * y j) := by
    intro x y; simp
  have of_sum : ∀ (f : (Fin 2 → ℝ) → (Fin 2 → ℝ) → ℝ) (c : Fin 2 → Fin 2 → ℝ),
      (∀ x y, f x y = ∑ i, ∑ j, c i j * (x i * y j)) → Bilinear f := by
    intro f c hf
    rw [show f = _ from funext₂ hf]
    exact bilinear_sum c
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ⟨bilinear_sum, ⟨_, c1⟩, ⟨_, c2⟩, ⟨_, c3⟩⟩, ?_, ?_, ?_⟩
  · exact of_sum _ _ c1
  · exact of_sum _ _ c2
  · intro h
    have := (h.2 ![1, 0]).map_smul 2 ![0, 0]
    norm_num at this
  · intro h
    have := (h.1 ![1, 0]).map_smul 2 ![1, 1]
    norm_num at this
  · exact of_sum _ _ c3
  · intro h
    have := (h.1 ![1, 0]).map_smul (-1) ![1, 0]
    norm_num at this
  · exact ⟨![1, 0], ![0, 0], by norm_num⟩
  · intro x y
    simp only [Pi.smul_apply, smul_eq_mul]
    ring
  · intro x y
    rw [Pi.neg_apply, neg_mul, abs_neg]

/-- The form `b(x, y) = x₁y₁ - x₂y₂` on the real plane. -/
def minus : BilinForm ℝ (Fin 2 → ℝ) :=
  LinearMap.mk₂ ℝ (fun x y => x 0 * y 0 - x 1 * y 1)
    (fun _ _ _ => by simp only [Pi.add_apply]; ring)
    (fun _ _ _ => by simp only [Pi.smul_apply, smul_eq_mul]; ring)
    (fun _ _ _ => by simp only [Pi.add_apply]; ring)
    (fun _ _ _ => by simp only [Pi.smul_apply, smul_eq_mul]; ring)

/-- **Which pairs are perpendicular for `x₁y₁ - x₂y₂`?** The five values are `5, 0, 0, 2, 0`, so the
second, the third and the fifth pair are perpendicular, and the first and the fourth are not. The form
is symmetric, so the order in a pair does not matter. -/
theorem perpendicular_pairs :
    (∀ x y, minus x y = x 0 * y 0 - x 1 * y 1) ∧ (∀ x y, minus x y = minus y x) ∧
    (minus ![1, 2] ![1, -2] = 5 ∧ minus ![1, 2] ![2, 1] = 0 ∧ minus ![1, 1] ![1, 1] = 0 ∧
      minus ![1, 1] ![1, -1] = 2 ∧ minus ![1, 0] ![0, 1] = 0) ∧
    minus ![1, 2] ![1, -2] ≠ 0 ∧ minus ![1, 1] ![1, -1] ≠ 0 := by
  have h : ∀ x y, minus x y = x 0 * y 0 - x 1 * y 1 := fun _ _ => rfl
  refine ⟨h, fun x y => by rw [h, h]; ring, ?_⟩
  simp only [h]
  norm_num

/-! ### The table of a form -/

/-- **The table in a new basis.** For `b(x, y) = x₁y₁ + x₂y₂` on the real plane there is a basis
`f₁ = (1, 1)`, `f₂ = (1, 2)`, and its table has `b(f₁, f₁) = 2`, `b(f₁, f₂) = 3`, `b(f₂, f₂) = 5` and
the determinant `1`. In the standard basis the table is `I`. For the matrix `P` with the columns `f₁`,
`f₂` one has `det P = 1`, and for every form and every new basis the determinant changes by the factor
`(det P)²`. -/
theorem new_table :
    (∀ x y, dot ℝ 2 x y = x 0 * y 0 + x 1 * y 1) ∧
    (∃ f : Basis (Fin 2) ℝ (Fin 2 → ℝ), f 0 = ![1, 1] ∧ f 1 = ![1, 2]) ∧
    (∀ f : Basis (Fin 2) ℝ (Fin 2 → ℝ), f 0 = ![1, 1] → f 1 = ![1, 2] →
      dot ℝ 2 (f 0) (f 0) = 2 ∧ dot ℝ 2 (f 0) (f 1) = 3 ∧ dot ℝ 2 (f 1) (f 1) = 5 ∧
      (gram (dot ℝ 2) f).det = 1 ∧
      (Pi.basisFun ℝ (Fin 2)).toMatrix f = !![1, 1; 1, 2]) ∧
    gram (dot ℝ 2) (Pi.basisFun ℝ (Fin 2)) = 1 ∧ (!![1, 1; 1, 2] : Matrix _ _ ℝ).det = 1 ∧
    ∀ (b : BilinForm ℝ (Fin 2 → ℝ)) (f : Basis (Fin 2) ℝ (Fin 2 → ℝ)),
      (gram b f).det =
        ((Pi.basisFun ℝ (Fin 2)).toMatrix f).det ^ 2 * (gram b (Pi.basisFun ℝ (Fin 2))).det := by
  have h : ∀ x y, dot ℝ 2 x y = x 0 * y 0 + x 1 * y 1 := fun x y => by
    rw [dot_apply, Fin.sum_univ_two]
  refine ⟨h, ?_, ?_, ?_, ?_, fun b f => ((gram_matrix (Pi.basisFun ℝ (Fin 2))).2.1 b f).2.2⟩
  · have hi : LinearIndependent ℝ ![(![1, 1] : Fin 2 → ℝ), ![1, 2]] := by
      rw [LinearIndependent.pair_iff]
      intro s t hst
      have h0 := congrFun hst 0
      have h1 := congrFun hst 1
      simp at h0 h1
      constructor <;> linarith
    exact ⟨basisOfLinearIndependentOfCardEqFinrank hi (by simp), by simp, by simp⟩
  · intro f h0 h1
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · rw [h, h0]; norm_num
    · rw [h, h0, h1]; norm_num
    · rw [h, h1]; norm_num
    · rw [det_fin_two]
      simp only [gram, of_apply, h, h0, h1]
      norm_num
    · ext i j
      fin_cases i <;> fin_cases j <;> simp [Basis.toMatrix_apply, h0, h1]
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [gram, h]
  · rw [det_fin_two_of]; norm_num

/-- Some `x ≠ 0` has `xᵀ G y = 0` for all `y`. -/
def Blind (G : Matrix (Fin 2) (Fin 2) ℝ) : Prop :=
  ∃ x : Fin 2 → ℝ, x ≠ 0 ∧ ∀ y : Fin 2 → ℝ, x ⬝ᵥ (G *ᵥ y) = 0

/-- There is such an `x` exactly if `det G = 0`. -/
theorem blind_iff (G : Matrix (Fin 2) (Fin 2) ℝ) : Blind G ↔ G.det = 0 := by
  rw [← exists_vecMul_eq_zero_iff]
  refine exists_congr fun x => and_congr_right fun _ => ?_
  simp only [dotProduct_mulVec]
  exact ⟨fun h => dotProduct_eq_zero_iff.1 h, fun h y => by rw [h, zero_dotProduct]⟩

/-- **For which tables is some `x ≠ 0` perpendicular to every `y`?** For the first and the fourth, and
not for the other three. For every real `G` of size two there is such an `x` exactly if the rows of `G`
are dependent, and exactly if `det G = 0`. The determinants are `0, -1, 1, 0, -3`. The vector `(2, -1)`
serves for the first matrix and `(0, 1)` for the fourth. -/
theorem which_see_everything :
    (Blind !![1, 2; 2, 4] ∧ ¬ Blind !![0, 1; 1, 0] ∧ ¬ Blind !![0, 1; -1, 0] ∧
      Blind !![1, 0; 0, 0] ∧ ¬ Blind !![1, 2; 2, 1]) ∧
    (∀ G : Matrix (Fin 2) (Fin 2) ℝ,
      (Blind G ↔ ¬ LinearIndependent ℝ G.row) ∧ (Blind G ↔ G.det = 0)) ∧
    ((!![1, 2; 2, 4] : Matrix _ _ ℝ).det = 0 ∧ (!![0, 1; 1, 0] : Matrix _ _ ℝ).det = -1 ∧
      (!![0, 1; -1, 0] : Matrix _ _ ℝ).det = 1 ∧ (!![1, 0; 0, 0] : Matrix _ _ ℝ).det = 0 ∧
      (!![1, 2; 2, 1] : Matrix _ _ ℝ).det = -3) ∧
    (∀ y : Fin 2 → ℝ, ![2, -1] ⬝ᵥ (!![1, 2; 2, 4] *ᵥ y) = 0) ∧
    ∀ y : Fin 2 → ℝ, ![0, 1] ⬝ᵥ (!![1, 0; 0, 0] *ᵥ y) = 0 := by
  refine ⟨?_, fun G => ⟨?_, blind_iff G⟩, ?_, fun y => ?_, fun y => ?_⟩
  · simp only [blind_iff, det_fin_two_of]
    norm_num
  · rw [blind_iff, linearIndependent_row_iff_isUnit, isUnit_iff_isUnit_det, isUnit_iff_ne_zero,
      not_not]
  · simp only [det_fin_two_of]
    norm_num
  · simp [dotProduct, mulVec, Fin.sum_univ_two]; ring
  · simp [dotProduct, mulVec, Fin.sum_univ_two]

/-! ### Counting dimensions -/

/-- A form on `ℝ⁷` for the example: `x₁y₂ + x₂y₁ + x₃y₄ + x₄y₃ + x₅y₅ + x₆y₆ + x₇y₇`. -/
def seven : BilinForm ℝ (Fin 7 → ℝ) :=
  LinearMap.mk₂ ℝ (fun x y => x 0 * y 1 + x 1 * y 0 + x 2 * y 3 + x 3 * y 2 + x 4 * y 4 + x 5 * y 5 +
      x 6 * y 6)
    (fun _ _ _ => by simp only [Pi.add_apply]; ring)
    (fun _ _ _ => by simp only [Pi.smul_apply, smul_eq_mul]; ring)
    (fun _ _ _ => by simp only [Pi.add_apply]; ring)
    (fun _ _ _ => by simp only [Pi.smul_apply, smul_eq_mul]; ring)

/-- The lists `(a, 0, b, 0, c, 0, 0)`. -/
def three : (Fin 3 → ℝ) →ₗ[ℝ] (Fin 7 → ℝ) where
  toFun a := ![a 0, 0, a 1, 0, a 2, 0, 0]
  map_add' a b := by ext i; fin_cases i <;> simp
  map_smul' c a := by ext i; fin_cases i <;> simp

/-- The lists `(a, 0, b, 0, 0, 0, 0)`. -/
def two : (Fin 2 → ℝ) →ₗ[ℝ] (Fin 7 → ℝ) where
  toFun a := ![a 0, 0, a 1, 0, 0, 0, 0]
  map_add' a b := by ext i; fin_cases i <;> simp
  map_smul' c a := by ext i; fin_cases i <;> simp

/-- The hypotheses of the drill on dimensions can be met. -/
theorem seven_example : (∀ v w, seven v w = seven w v) ∧ perp seven ⊤ = ⊥ ∧
    finrank ℝ (LinearMap.range three) = 3 ∧
    finrank ℝ ↥(LinearMap.range three ⊓ perp seven (LinearMap.range three)) = 2 := by
  have h : ∀ x y, seven x y = x 0 * y 1 + x 1 * y 0 + x 2 * y 3 + x 3 * y 2 + x 4 * y 4 + x 5 * y 5 +
      x 6 * y 6 := fun _ _ => rfl
  have i3 : Function.Injective three := fun a b hab => by
    ext i
    fin_cases i
    · exact congrFun hab 0
    · exact congrFun hab 2
    · exact congrFun hab 4
  have i2 : Function.Injective two := fun a b hab => by
    ext i
    fin_cases i
    · exact congrFun hab 0
    · exact congrFun hab 2
  refine ⟨fun v w => by rw [h, h]; ring, ?_, ?_, ?_⟩
  · refine eq_bot_iff.2 fun x hx => ?_
    have e : ∀ i, seven x (Pi.single i 1) = 0 := fun i => hx _ trivial
    have e0 := e 0
    have e1 := e 1
    have e2 := e 2
    have e3 := e 3
    have e4 := e 4
    have e5 := e 5
    have e6 := e 6
    simp [h] at e0 e1 e2 e3 e4 e5 e6
    refine (Submodule.mem_bot ℝ).2 (funext fun i => ?_)
    fin_cases i <;> assumption
  · rw [LinearMap.finrank_range_of_inj i3, finrank_fin_fun]
  · have : LinearMap.range three ⊓ perp seven (LinearMap.range three) = LinearMap.range two := by
      ext x
      constructor
      · rintro ⟨⟨a, rfl⟩, hx⟩
        have h2 : a 2 = 0 := by simpa [h, three] using hx (three ![0, 0, 1]) ⟨_, rfl⟩
        exact ⟨![a 0, a 1], by ext i; fin_cases i <;> simp [two, three, h2]⟩
      · rintro ⟨a, rfl⟩
        refine ⟨⟨![a 0, a 1, 0], by ext i; fin_cases i <;> simp [two, three]⟩, ?_⟩
        rintro _ ⟨c, rfl⟩
        simp [h, two, three]
    rw [this, LinearMap.finrank_range_of_inj i2, finrank_fin_fun]

/-- **From the dimensions alone.** Let `b` be a symmetric bilinear form on a real space `V` of dimension
`7` such that only `0` is perpendicular to all of `V`. If `dim U = 3` and `dim (U ∩ U^⊥) = 2`, then
`dim U^⊥ = 4` and `dim (U + U^⊥) = 5`. There are such `V`, `b` and `U`. -/
theorem from_dimensions :
    (∀ {V : Type*} [AddCommGroup V] [Module ℝ V] (b : BilinForm ℝ V) (U : Submodule ℝ V),
      finrank ℝ V = 7 → (∀ v w, b v w = b w v) → (∀ v, (∀ w, b v w = 0) → v = 0) →
      finrank ℝ U = 3 → finrank ℝ ↥(U ⊓ perp b U) = 2 →
      finrank ℝ (perp b U) = 4 ∧ finrank ℝ ↥(U ⊔ perp b U) = 5) ∧
    ∃ (b : BilinForm ℝ (Fin 7 → ℝ)) (U : Submodule ℝ (Fin 7 → ℝ)),
      finrank ℝ (Fin 7 → ℝ) = 7 ∧ (∀ v w, b v w = b w v) ∧ (∀ v, (∀ w, b v w = 0) → v = 0) ∧
      finrank ℝ U = 3 ∧ finrank ℝ ↥(U ⊓ perp b U) = 2 := by
  constructor
  · intro V _ _ b U hV hs hb hU hi
    have : FiniteDimensional ℝ V := FiniteDimensional.of_finrank_pos (by omega)
    have hn : perp b ⊤ = ⊥ := eq_bot_iff.2 fun v hv => hb v fun w => hv w trivial
    have d := (nondegenerate (Or.inl hs) hn U).1
    have s := Submodule.finrank_sup_add_finrank_inf_eq U (perp b U)
    omega
  · obtain ⟨h1, h2, h3, h4⟩ := seven_example
    refine ⟨seven, LinearMap.range three, finrank_fin_fun ℝ, h1, fun v hv => ?_, h3, h4⟩
    have : v ∈ perp seven ⊤ := fun w _ => hv w
    rwa [h2] at this

/-- The form `b(x, y) = x₁y₁` on `ℝ³`. -/
def little : BilinForm ℝ (Fin 3 → ℝ) :=
  LinearMap.mk₂ ℝ (fun x y => x 0 * y 0)
    (fun _ _ _ => by simp only [Pi.add_apply]; ring)
    (fun _ _ _ => by simp only [Pi.smul_apply, smul_eq_mul]; ring)
    (fun _ _ _ => by simp only [Pi.add_apply]; ring)
    (fun _ _ _ => by simp only [Pi.smul_apply, smul_eq_mul]; ring)

/-- A subspace of `ℝ³` that consists of the `v` with `v₁ = 0` has the dimension `2`. -/
theorem finrank_plane (W : Submodule ℝ (Fin 3 → ℝ)) (hW : ∀ v, v ∈ W ↔ v 0 = 0) :
    finrank ℝ W = 2 := by
  let g : (Fin 2 → ℝ) →ₗ[ℝ] (Fin 3 → ℝ) :=
    { toFun := fun a => ![0, a 0, a 1]
      map_add' := fun a b => by ext i; fin_cases i <;> simp
      map_smul' := fun c a => by ext i; fin_cases i <;> simp }
  have hg : Function.Injective g := fun a b hab => by
    ext i
    fin_cases i
    · exact congrFun hab 1
    · exact congrFun hab 2
  have : W = LinearMap.range g := by
    ext v
    rw [hW]
    constructor
    · intro h
      exact ⟨![v 1, v 2], by ext i; fin_cases i <;> simp [g, h]⟩
    · rintro ⟨a, rfl⟩
      rfl
  rw [this, LinearMap.finrank_range_of_inj hg, finrank_fin_fun]

/-- **A form that sees little.** For `b(x, y) = x₁y₁` on `ℝ³` the space `U^⊥` has the dimension `2` for
the line of `(1, 0, 0)`, `3` for the line of `(0, 1, 0)`, and `2` for `U = ℝ³`. In the first and the
third case it consists of the `v` with `v₁ = 0`, and in the second it is everything. So the form is
degenerate, and in the last two cases the dimensions of `U` and `U^⊥` do not add up to `3`. -/
theorem a_form_that_sees_little :
    (∀ x y, little x y = x 0 * y 0) ∧
    (finrank ℝ (perp little (ℝ ∙ ![1, 0, 0])) = 2 ∧
      finrank ℝ (perp little (ℝ ∙ ![0, 1, 0])) = 3 ∧ finrank ℝ (perp little ⊤) = 2) ∧
    ((∀ v, v ∈ perp little (ℝ ∙ ![1, 0, 0]) ↔ v 0 = 0) ∧ perp little (ℝ ∙ ![0, 1, 0]) = ⊤ ∧
      ∀ v, v ∈ perp little ⊤ ↔ v 0 = 0) ∧
    perp little ⊤ ≠ ⊥ ∧
    finrank ℝ (ℝ ∙ (![0, 1, 0] : Fin 3 → ℝ)) + finrank ℝ (perp little (ℝ ∙ ![0, 1, 0])) ≠ 3 ∧
    finrank ℝ (⊤ : Submodule ℝ (Fin 3 → ℝ)) + finrank ℝ (perp little ⊤) ≠ 3 := by
  have h : ∀ x y, little x y = x 0 * y 0 := fun _ _ => rfl
  have line : ∀ u v, v ∈ perp little (ℝ ∙ u) ↔ little v u = 0 := by
    intro u v
    refine ⟨fun hv => hv u (Submodule.mem_span_singleton_self u), fun hv w hw => ?_⟩
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 hw
    rw [map_smul, hv, smul_zero]
  have h1 : ∀ v, v ∈ perp little (ℝ ∙ ![1, 0, 0]) ↔ v 0 = 0 := fun v => by simp [line, h]
  have h2 : perp little (ℝ ∙ ![0, 1, 0]) = ⊤ := eq_top_iff.2 fun v _ => by simp [line, h]
  have h3 : ∀ v, v ∈ perp little ⊤ ↔ v 0 = 0 := fun v =>
    ⟨fun hv => by simpa [h] using hv ![1, 0, 0] trivial, fun hv w _ => by rw [h, hv, zero_mul]⟩
  have d1 := finrank_plane _ h1
  have d3 := finrank_plane _ h3
  have d2 : finrank ℝ (perp little (ℝ ∙ ![0, 1, 0])) = 3 := by rw [h2, finrank_top, finrank_fin_fun]
  refine ⟨h, ⟨d1, d2, d3⟩, ⟨h1, h2, h3⟩, ?_, ?_, ?_⟩
  · intro hb
    rw [hb, finrank_bot] at d3
    omega
  · have hne : (![0, 1, 0] : Fin 3 → ℝ) ≠ 0 := fun e => by simpa using congrFun e 1
    rw [d2, finrank_span_singleton hne]
    omega
  · rw [d3, finrank_top, finrank_fin_fun]
    omega

/-! ### Side by side, or on top of each other? -/

/-- Lists of length three with entries in the field with two elements. -/
abbrev Bits := Fin 3 → ZMod 2

/-- Every list is a sum `u + w` with `u ∈ U` and `w ∈ U^⊥`. -/
def Fills (U : Submodule (ZMod 2) Bits) : Prop :=
  ∀ x : Bits, ∃ u ∈ U, ∃ w ∈ perp (dot (ZMod 2) 3) U, x = u + w

/-- `U` and `U^⊥` make up the whole space exactly if they have only `0` in common. -/
theorem fills_iff (U : Submodule (ZMod 2) Bits) :
    Fills U ↔ U ⊓ perp (dot (ZMod 2) 3) U = ⊥ := by
  have h1 : Fills U ↔ U ⊔ perp (dot (ZMod 2) 3) U = ⊤ := by
    rw [Submodule.eq_top_iff']
    refine forall_congr' fun x => ?_
    rw [Submodule.mem_sup]
    exact exists_congr fun u => and_congr_right fun _ => exists_congr fun w =>
      and_congr_right fun _ => eq_comm
  have d : finrank (ZMod 2) U + finrank (ZMod 2) (perp (dot (ZMod 2) 3) U) = 3 :=
    dot_dimensions (ZMod 2) 3 U
  have s : finrank (ZMod 2) ↥(U ⊔ perp (dot (ZMod 2) 3) U) +
      finrank (ZMod 2) ↥(U ⊓ perp (dot (ZMod 2) 3) U) =
      finrank (ZMod 2) U + finrank (ZMod 2) (perp (dot (ZMod 2) 3) U) :=
    Submodule.finrank_sup_add_finrank_inf_eq U (perp (dot (ZMod 2) 3) U)
  rw [h1]
  constructor
  · intro h
    rw [h, finrank_top, finrank_fin_fun] at s
    exact Submodule.finrank_eq_zero.1 (by omega)
  · intro h
    rw [h, finrank_bot] at s
    exact Submodule.eq_top_of_finrank_eq (by rw [finrank_fin_fun]; omega)

/-- **For which `U` do `U` and `U^⊥` make up the whole?** Over the field with two elements, for lists of
length three and the form `x₁y₁ + x₂y₂ + x₃y₃`: for the lines of `(1, 0, 0)` and `(1, 1, 1)` and for the
space of all lists with an even number of ones, and neither for the line of `(1, 1, 0)` nor for the space
of all lists with `x₁ = x₂`. For every `U` this is so exactly if `U` and `U^⊥` have only `0` in common.
`(1, 1, 0)` is perpendicular to itself, and `(1, 0, 0)` and `(1, 1, 1)` are not. The lists with an even
number of ones are the perpendicular space of the line of `(1, 1, 1)`, and that line is theirs. In the
last space `(1, 1, 0)` is perpendicular to all of `U`. -/
theorem which_split :
    (∀ x y : Bits, dot (ZMod 2) 3 x y = x 0 * y 0 + x 1 * y 1 + x 2 * y 2) ∧
    ∃ E S : Submodule (ZMod 2) Bits,
      (∀ x, x ∈ E ↔ Even (Finset.univ.filter fun i => x i = 1).card) ∧ (∀ x, x ∈ S ↔ x 0 = x 1) ∧
      (Fills (ZMod 2 ∙ ![1, 0, 0]) ∧ ¬ Fills (ZMod 2 ∙ ![1, 1, 0]) ∧ Fills (ZMod 2 ∙ ![1, 1, 1]) ∧
        Fills E ∧ ¬ Fills S) ∧
      (∀ U, Fills U ↔ U ⊓ perp (dot (ZMod 2) 3) U = ⊥) ∧
      (dot (ZMod 2) 3 ![1, 1, 0] ![1, 1, 0] = 0 ∧ dot (ZMod 2) 3 ![1, 0, 0] ![1, 0, 0] ≠ 0 ∧
        dot (ZMod 2) 3 ![1, 1, 1] ![1, 1, 1] ≠ 0) ∧
      (E = perp (dot (ZMod 2) 3) (ZMod 2 ∙ ![1, 1, 1]) ∧
        perp (dot (ZMod 2) 3) E = ZMod 2 ∙ ![1, 1, 1]) ∧
      ![1, 1, 0] ∈ S ∧ ![1, 1, 0] ∈ perp (dot (ZMod 2) 3) S := by
  have h : ∀ x y : Bits, dot (ZMod 2) 3 x y = x 0 * y 0 + x 1 * y 1 + x 2 * y 2 := fun x y => by
    rw [dot_apply, Fin.sum_univ_three]
  have line : ∀ u v : Bits, v ∈ perp (dot (ZMod 2) 3) (ZMod 2 ∙ u) ↔ dot (ZMod 2) 3 v u = 0 := by
    intro u v
    refine ⟨fun hv => hv u (Submodule.mem_span_singleton_self u), fun hv w hw => ?_⟩
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 hw
    rw [map_smul, hv, smul_zero]
  -- a line makes up the whole with its perpendicular space if its vector is not perpendicular to itself
  have good : ∀ u : Bits, dot (ZMod 2) 3 u u ≠ 0 → Fills (ZMod 2 ∙ u) := by
    intro u hu
    refine (fills_iff _).2 (eq_bot_iff.2 ?_)
    rintro v ⟨hv, hv'⟩
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 hv
    have := (line _ _).1 hv'
    rw [map_smul, LinearMap.smul_apply, smul_eq_mul] at this
    rw [(mul_eq_zero.1 this).resolve_right hu, zero_smul]
    exact Submodule.zero_mem _
  have bad : ∀ U : Submodule (ZMod 2) Bits, ![1, 1, 0] ∈ U →
      ![1, 1, 0] ∈ perp (dot (ZMod 2) 3) U → ¬ Fills U := by
    intro U h1 h2 hf
    have : (![1, 1, 0] : Bits) ∈ U ⊓ perp (dot (ZMod 2) 3) U := ⟨h1, h2⟩
    rw [(fills_iff U).1 hf, Submodule.mem_bot] at this
    exact absurd (congrFun this 0) (by decide)
  have a1 : dot (ZMod 2) 3 ![1, 1, 0] ![1, 1, 0] = 0 := by rw [h]; decide
  have a2 : dot (ZMod 2) 3 ![1, 0, 0] ![1, 0, 0] ≠ 0 := by rw [h]; decide
  have a3 : dot (ZMod 2) 3 ![1, 1, 1] ![1, 1, 1] ≠ 0 := by rw [h]; decide
  have back : perp (dot (ZMod 2) 3) (perp (dot (ZMod 2) 3) (ZMod 2 ∙ ![1, 1, 1])) =
      ZMod 2 ∙ ![1, 1, 1] :=
    (nondegenerate (Or.inl (dot_symm (ZMod 2) 3)) (dot_nondegenerate (ZMod 2) 3) _).2
  let S : Submodule (ZMod 2) Bits :=
    { carrier := {x | x 0 = x 1}
      add_mem' := fun {a b} ha hb => by
        change a 0 + b 0 = a 1 + b 1
        rw [show a 0 = a 1 from ha, show b 0 = b 1 from hb]
      zero_mem' := rfl
      smul_mem' := fun c a ha => congrArg (c * ·) ha }
  have hS : ∀ x, x ∈ S ↔ x 0 = x 1 := fun _ => Iff.rfl
  have s1 : ![1, 1, 0] ∈ S := rfl
  have s2 : ![1, 1, 0] ∈ perp (dot (ZMod 2) 3) S := by
    intro u hu
    have two : ∀ a : ZMod 2, 1 * a + 1 * a + 0 = 0 := by decide
    rw [h, (hS u).1 hu]
    simpa using two (u 1)
  refine ⟨h, perp (dot (ZMod 2) 3) (ZMod 2 ∙ ![1, 1, 1]), S, fun x => ?_, hS,
    ⟨good _ a2, bad _ (Submodule.mem_span_singleton_self _) ((line _ _).2 a1), good _ a3, ?_,
      bad _ s1 s2⟩, fills_iff, ⟨a1, a2, a3⟩, ⟨rfl, back⟩, s1, s2⟩
  · rw [line, h]
    revert x
    decide
  · rw [fills_iff, back, inf_comm]
    exact (fills_iff _).1 (good _ a3)

end Arche.Drills.Items.PerpToItself
