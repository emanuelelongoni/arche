import TauCeti.LinearAlgebra.Matrix.SpecialLinearGroup.Transvection
import Mathlib.LinearAlgebra.Matrix.Basis
import Mathlib.LinearAlgebra.Determinant
import Mathlib.Tactic

/-!
# Turning a frame by slides

An ordered basis is a family `v : Fin n → (Fin n → F)`, and `columns v` is the matrix with the
vectors of the family as columns.
-/

namespace Arche.Lessons.Next.N11Invertible.Slides

open Matrix Relation

variable {F : Type*} [Field F] {n : ℕ}

/-- One slide: a multiple `c • v i` of one vector is added to another vector `v j`. -/
def Slide (v w : Fin n → Fin n → F) : Prop :=
  ∃ i j : Fin n, i ≠ j ∧ ∃ c : F, w = Function.update v j (v j + c • v i)

/-- Slides lead from `v` to `w`. -/
def Leads : (Fin n → Fin n → F) → (Fin n → Fin n → F) → Prop := ReflTransGen Slide

/-- The matrix with the vectors of the family as columns. -/
def columns (v : Fin n → Fin n → F) : Matrix (Fin n) (Fin n) F := of fun r k => v k r

/-- The family of the columns of a matrix. -/
def family (X : Matrix (Fin n) (Fin n) F) : Fin n → Fin n → F := fun k r => X r k

/-! ### Part (a) -/

/-- The three slides from `(u, v)` to `(v, -u)`. -/
theorem three_slides (u v : Fin 2 → F) :
    Slide ![u, v] ![u + v, v] ∧ Slide ![u + v, v] ![u + v, -u] ∧ Slide ![u + v, -u] ![v, -u] := by
  refine ⟨⟨1, 0, by decide, 1, ?_⟩, ⟨0, 1, by decide, -1, ?_⟩, ⟨1, 0, by decide, 1, ?_⟩⟩ <;>
    · funext k r
      fin_cases k <;> simp

/-! ### Part (c) -/

/-- Adding `c` times the column `i` to the column `j` is multiplication by `E_ij(c)` from the
right. -/
lemma slide_right (X : Matrix (Fin n) (Fin n) F) (i j : Fin n) (c : F) :
    family (X * transvection i j c)
      = Function.update (family X) j (family X j + c • family X i) := by
  funext k r
  by_cases h : k = j
  · subst h; simp [family]
  · simp [family, h]

/-- A slide can be undone by a slide. -/
lemma slide_symm {v w : Fin n → Fin n → F} (h : Slide v w) : Slide w v := by
  obtain ⟨i, j, hij, c, rfl⟩ := h
  refine ⟨i, j, hij, -c, ?_⟩
  funext k
  by_cases h : k = j
  · subst h; simp [hij]
  · simp [h]

lemma leads_symm {v w : Fin n → Fin n → F} (h : Leads v w) : Leads w v := by
  induction h with
  | refl => exact .refl
  | tail _ h ih => exact .head (slide_symm h) ih

/-- Multiplying by a product of the matrices `E_ij(c)`, that is by any matrix of determinant one,
is a sequence of slides. -/
lemma leads_mul (s : SpecialLinearGroup (Fin n) F) :
    ∀ X : Matrix (Fin n) (Fin n) F, Leads (family X) (family (X * s.1)) := by
  have hs : s ∈ Subgroup.closure (Set.range (TransvectionStruct.toSpecialLinearGroup :
      TransvectionStruct (Fin n) F → SpecialLinearGroup (Fin n) F)) := by
    rw [SpecialLinearGroup.closure_range_toSpecialLinearGroup_eq_top_of_field]
    exact Subgroup.mem_top s
  induction hs using Subgroup.closure_induction with
  | mem s hs =>
    obtain ⟨t, rfl⟩ := hs
    exact fun X => .single ⟨t.i, t.j, t.hij, t.c, slide_right X t.i t.j t.c⟩
  | one =>
    intro X
    rw [SpecialLinearGroup.coe_one, Matrix.mul_one]
    exact .refl
  | mul a b _ _ ha hb =>
    intro X
    have := (ha X).trans (hb (X * a.1))
    rwa [Matrix.mul_assoc] at this
  | inv a _ ha =>
    intro X
    have := leads_symm (ha (X * (a⁻¹).1))
    have e : X * (a⁻¹).1 * a.1 = X := by
      rw [Matrix.mul_assoc]
      have : (a⁻¹).1 * a.1 = 1 := congrArg Subtype.val (inv_mul_cancel a)
      rw [this, Matrix.mul_one]
    rwa [e] at this

/-- Slides keep the determinant of the columns. -/
lemma leads_det {v w : Fin n → Fin n → F} (h : Leads v w) :
    det (columns v) = det (columns w) := by
  induction h with
  | refl => rfl
  | tail _ h ih =>
    obtain ⟨i, j, hij, c, rfl⟩ := h
    rename_i w _
    have e : columns (Function.update w j (w j + c • w i)) = columns w * transvection i j c := by
      have := slide_right (columns w) i j c
      ext r k
      exact (congrFun (congrFun this k) r).symm
    rw [ih, e, det_mul, det_transvection_of_ne _ _ hij, mul_one]

/-- The columns of a basis form an invertible matrix. -/
lemma det_basis (b : Module.Basis (Fin n) F (Fin n → F)) : IsUnit (det (columns b)) := by
  have : columns b = (Pi.basisFun F (Fin n)).toMatrix b := by
    ext r k; simp [columns, Module.Basis.toMatrix_apply]
  rw [this, ← Module.Basis.det_apply]
  exact (Pi.basisFun F (Fin n)).isUnit_det b

/-- Part (c): slides lead from the first basis to the second exactly if the matrices of the columns
have the same determinant. -/
theorem leads_iff (b b' : Module.Basis (Fin n) F (Fin n → F)) :
    Leads b b' ↔ det (columns b) = det (columns b') := by
  refine ⟨leads_det, fun h => ?_⟩
  have hX := det_basis b
  have hd : det ((columns b)⁻¹ * columns b') = 1 := by
    rw [det_mul, ← h, ← det_mul, nonsing_inv_mul _ hX, det_one]
  have := leads_mul ⟨_, hd⟩ (columns b)
  rwa [← Matrix.mul_assoc, mul_nonsing_inv _ hX, Matrix.one_mul] at this

/-! ### Part (b) -/

/-- Slides exchange the two vectors of a basis of the plane exactly if `1 + 1 = 0`. -/
theorem exchange_iff (b : Module.Basis (Fin 2) F (Fin 2 → F)) :
    Leads ![b 0, b 1] ![b 1, b 0] ↔ (1 + 1 : F) = 0 := by
  have h1 : (![b 0, b 1] : Fin 2 → Fin 2 → F) = b := by funext k; fin_cases k <;> rfl
  have h2 : (![b 1, b 0] : Fin 2 → Fin 2 → F) = b.reindex (Equiv.swap 0 1) := by
    funext k; fin_cases k <;> simp
  -- Exchanging the columns changes the sign of the determinant.
  have sign : det (columns ![b 1, b 0]) = -det (columns ![b 0, b 1]) := by
    simp [det_fin_two, columns]
  have ne : det (columns ![b 0, b 1]) ≠ 0 := by rw [h1]; exact (det_basis b).ne_zero
  constructor
  · intro h
    rw [h1, h2, leads_iff, ← h1, ← h2, sign] at h
    have : (1 + 1) * det (columns ![b 0, b 1]) = 0 := by linear_combination h
    exact (mul_eq_zero.1 this).resolve_right ne
  · -- If `-1 = 1`, the slides of part (a) already do it.
    intro h
    obtain ⟨s1, s2, s3⟩ := three_slides (b 0) (b 1)
    have e : -b 0 = b 0 := by
      funext r; rw [Pi.neg_apply]; linear_combination (-(b 0 r)) * h
    have := ((ReflTransGen.single s1).tail s2).tail s3
    rwa [e] at this

/-- Certifies `x.grp.invertible.slides.solution`, over any field. (a) The three slides from `(u, v)`
to `(v, -u)`. (b) For a basis `(u, v)` of the plane, slides lead to `(v, u)` exactly if `1 + 1 = 0`.
(c) For two ordered bases of `F ^ n`, `n ≥ 2`, slides lead from one to the other exactly if the
matrices with the vectors as columns have the same determinant. -/
theorem solution (F : Type*) [Field F] :
    (∀ u v : Fin 2 → F, Slide ![u, v] ![u + v, v] ∧ Slide ![u + v, v] ![u + v, -u] ∧
      Slide ![u + v, -u] ![v, -u]) ∧
    (∀ b : Module.Basis (Fin 2) F (Fin 2 → F),
      Leads ![b 0, b 1] ![b 1, b 0] ↔ (1 + 1 : F) = 0) ∧
    (∀ n, 2 ≤ n → ∀ b b' : Module.Basis (Fin n) F (Fin n → F),
      Leads b b' ↔ det (columns b) = det (columns b')) :=
  ⟨three_slides, exchange_iff, fun _ _ => leads_iff⟩

end Arche.Lessons.Next.N11Invertible.Slides
