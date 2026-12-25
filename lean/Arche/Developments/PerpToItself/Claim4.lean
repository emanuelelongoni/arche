import Mathlib.Algebra.Field.ZMod
import Mathlib.FieldTheory.Finiteness
import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
import Mathlib.LinearAlgebra.Matrix.DotProduct
import Mathlib.LinearAlgebra.Matrix.ToLin

set_option autoImplicit false

namespace Arche.Developments.PerpToItself.Claim4

/-!
Certificate for the claim `m4` of `dev.lin.nearest.form.perpendicular-to-itself`, stated in the
problem "Errors that betray themselves".

The field with two elements is `ZMod 2`, and `v ⬝ᵥ w` is the standard form. The places 1 to 7 of
the text are the elements 0 to 6 of `Fin 7`, so the place `j` of the text is `j - 1` here.
-/

open Module

/-- The lists of seven zeros and ones. -/
abbrev Word := Fin 7 → ZMod 2

/-- The three lists `h₁`, `h₂`, `h₃`. -/
def h : Fin 3 → Word :=
  ![![0, 0, 0, 1, 1, 1, 1], ![0, 1, 1, 0, 0, 1, 1], ![1, 0, 1, 0, 1, 0, 1]]

/-- The lists that are perpendicular to all lists in `U`, for the standard form. -/
def perp (U : Submodule (ZMod 2) Word) : Submodule (ZMod 2) Word where
  carrier := {v | ∀ u ∈ U, v ⬝ᵥ u = 0}
  zero_mem' := fun u _ => zero_dotProduct u
  add_mem' := fun {a b} ha hb u hu => by rw [add_dotProduct, ha u hu, hb u hu, add_zero]
  smul_mem' := fun c a ha u hu => by rw [smul_dotProduct, ha u hu, smul_zero]

/-- The space `C` of the lists that are sent: those perpendicular to `h₁`, `h₂` and `h₃`. -/
def C : Submodule (ZMod 2) Word where
  carrier := {v | ∀ i, v ⬝ᵥ h i = 0}
  zero_mem' := fun i => zero_dotProduct (h i)
  add_mem' := fun {a b} ha hb i => by rw [add_dotProduct, ha i, hb i, add_zero]
  smul_mem' := fun c a ha i => by rw [smul_dotProduct, ha i, smul_zero]

/-- The standard form as a bilinear form of Mathlib. -/
def std : LinearMap.BilinForm (ZMod 2) Word := dotProductBilin (ZMod 2) (ZMod 2)

/-- The standard form is nondegenerate. -/
theorem std_nondegenerate : std.Nondegenerate :=
  ⟨fun v h => dotProduct_eq_zero v h,
    fun v h => dotProduct_eq_zero v fun w => (dotProduct_comm v w).trans (h w)⟩

/-- The standard form is symmetric, so perpendicular does not depend on the order. -/
theorem std_isRefl : std.IsRefl := fun v w h => (dotProduct_comm w v).trans h

/-- `perp` is the orthogonal space of Mathlib. -/
theorem perp_eq (U : Submodule (ZMod 2) Word) : perp U = std.orthogonal U := by
  ext v
  exact forall₂_congr fun u _ => by rw [dotProduct_comm]; rfl

/-- `C` is the perpendicular space of the span of `h₁`, `h₂`, `h₃`. -/
theorem C_eq : C = perp (Submodule.span (ZMod 2) (Set.range h)) := by
  ext v
  constructor
  · intro hv u hu
    induction hu using Submodule.span_induction with
    | mem x hx => obtain ⟨i, rfl⟩ := hx; exact hv i
    | zero => exact dotProduct_zero v
    | add x y _ _ hx hy => rw [dotProduct_add, hx, hy, add_zero]
    | smul c x _ hx => rw [dotProduct_smul, hx, smul_zero]
  · exact fun hv i => hv _ (Submodule.subset_span ⟨i, rfl⟩)

/-- The three lists are independent. -/
theorem linearIndependent_h : LinearIndependent (ZMod 2) h := by
  rw [Fintype.linearIndependent_iff]
  decide

/-- The span of the three lists has dimension 3. -/
theorem finrank_span : finrank (ZMod 2) (Submodule.span (ZMod 2) (Set.range h)) = 3 := by
  rw [finrank_span_eq_card linearIndependent_h, Fintype.card_fin]

/-- The perpendicular space of `C` is the span of the three lists. -/
theorem perp_C : perp C = Submodule.span (ZMod 2) (Set.range h) := by
  rw [C_eq, perp_eq, perp_eq,
    LinearMap.BilinForm.orthogonal_orthogonal std_nondegenerate std_isRefl]

/-- The products of a unit vector with the three lists are binary digits. -/
theorem digits (j : Fin 7) :
    4 * (Pi.single j 1 ⬝ᵥ h 0 : ZMod 2).val + 2 * (Pi.single j 1 ⬝ᵥ h 1 : ZMod 2).val +
      (Pi.single j 1 ⬝ᵥ h 2 : ZMod 2).val = (j : ℕ) + 1 := by
  simp only [single_dotProduct, one_mul]
  revert j
  decide

/-- The claim `m4`. -/
theorem certificate :
    -- `C` has 16 lists
    Nat.card C = 16 ∧
    -- if the place `j` of `c` is changed, the three products are the binary digits of the
    -- number of this place (which is `j + 1`, because `Fin 7` counts from 0)
    (∀ c ∈ C, ∀ j : Fin 7,
      4 * (Function.update c j (c j + 1) ⬝ᵥ h 0).val +
        2 * (Function.update c j (c j + 1) ⬝ᵥ h 1).val +
        (Function.update c j (c j + 1) ⬝ᵥ h 2).val = (j : ℕ) + 1) ∧
    -- the perpendicular space of `C` is spanned by the three lists, has dimension 3 and lies in `C`
    perp C = Submodule.span (ZMod 2) {h 0, h 1, h 2} ∧
    finrank (ZMod 2) (perp C) = 3 ∧
    perp C ≤ C := by
  have hr : Set.range h = {h 0, h 1, h 2} := by
    ext x
    simp [Fin.exists_fin_succ, eq_comm]
  refine ⟨?_, fun c hc j => ?_, hr ▸ perp_C, perp_C ▸ finrank_span, ?_⟩
  · rw [natCard_eq_pow_finrank (K := ZMod 2), Nat.card_zmod, C_eq, perp_eq,
      LinearMap.BilinForm.finrank_orthogonal std_nondegenerate, finrank_span, finrank_fin_fun]
    norm_num
  · have hu : Function.update c j (c j + 1) = c + Pi.single j 1 := by
      ext i
      by_cases hij : i = j
      · subst hij; simp
      · simp [hij]
    simp only [hu, add_dotProduct, hc _, zero_add]
    exact digits j
  · rw [perp_C, Submodule.span_le]
    rintro _ ⟨i, rfl⟩ k
    revert i k
    decide

end Arche.Developments.PerpToItself.Claim4
