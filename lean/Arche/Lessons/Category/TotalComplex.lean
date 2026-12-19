import Mathlib.CategoryTheory.Abelian.Basic
import Mathlib.Algebra.Category.Grp.Preadditive
import Mathlib.Algebra.DirectSum.Basic
import Mathlib.Data.Int.Interval

open CategoryTheory CategoryTheory.Limits

/-! Composition is in diagram order. The prose composite g f is written f ≫ g. -/

namespace Arche.Lessons.Category.TotalComplex

set_option autoImplicit false
noncomputable section
universe w u

/-- mod.columns.total-complex, signed cochain data. -/
structure DoubleComplex (C : Type u) [Category.{w} C] [Preadditive C] where
  X : ℤ → ℤ → C
  h : ∀ p q, X p q ⟶ X (p+1) q
  v : ∀ p q, X p q ⟶ X p (q+1)
  hh : ∀ p q, h p q ≫ h (p+1) q = 0
  vv : ∀ p q, v p q ≫ v p (q+1) = 0
  anti : ∀ p q, h p q ≫ v (p+1) q + v p q ≫ h p (q+1) = 0

/-- mod.columns.total-complex, indices at degree k. -/
abbrev Diagonal (k : ℤ) := {x : ℤ × ℤ // x.1 + x.2 = k}

section
variable {C : Type u} [Category.{w} C] [Preadditive C]

/-- mod.columns.total-complex, universal property of a diagonal sum. -/
structure DiagonalSum (M : DoubleComplex C) (k : ℤ) where
  T : C
  ι : ∀ p q, p + q = k → (M.X p q ⟶ T)
  universal : ∀ (Y : C) (f : ∀ p q, p + q = k → (M.X p q ⟶ Y)),
    ∃! g : T ⟶ Y, ∀ p q e, ι p q e ≫ g = f p q e

variable {M : DoubleComplex C} (S : ∀ k, DiagonalSum M k) (k : ℤ)

/-- mod.columns.total-complex, the prescribed family. -/
def moves (p q : ℤ) (e : p + q = k) : M.X p q ⟶ (S (k+1)).T :=
  M.h p q ≫ (S (k+1)).ι (p+1) q (by omega) +
  M.v p q ≫ (S (k+1)).ι p (q+1) (by omega)

/-- mod.columns.total-complex, select the unique extension. -/
def total : (S k).T ⟶ (S (k+1)).T :=
  ((S k).universal _ (moves S k)).exists.choose

/-- mod.columns.total-complex, uniqueness of the total differential. -/
theorem total_unique (g : (S k).T ⟶ (S (k+1)).T)
    (hg : ∀ p q e, (S k).ι p q e ≫ g = moves S k p q e) : g = total S k :=
  ((S k).universal _ (moves S k)).unique hg
    ((S k).universal _ (moves S k)).exists.choose_spec

/-- mod.columns.square-zero.proof, step 1, uniqueness on injections. -/
theorem reduce {Y : C} (g g' : (S k).T ⟶ Y)
    (h : ∀ p q e, (S k).ι p q e ≫ g = (S k).ι p q e ≫ g') : g = g' :=
  ((S k).universal Y (fun p q e => (S k).ι p q e ≫ g')).unique h (fun _ _ _ => rfl)

variable (p q : ℤ) (e : p + q = k)

/-- mod.columns.total-complex and mod.columns.square-zero.proof, step 2, first move. -/
theorem total_ι : (S k).ι p q e ≫ total S k =
    M.h p q ≫ (S (k+1)).ι (p+1) q (by omega) +
    M.v p q ≫ (S (k+1)).ι p (q+1) (by omega) :=
  ((S k).universal _ (moves S k)).exists.choose_spec p q e

/-- mod.columns.square-zero.proof, step 3, distribute at both intermediate positions. -/
theorem second : (S k).ι p q e ≫ total S k ≫ total S (k+1) =
    ((M.h p q ≫ M.h (p+1) q) ≫ (S (k+1+1)).ι (p+1+1) q (by omega) +
     (M.h p q ≫ M.v (p+1) q) ≫ (S (k+1+1)).ι (p+1) (q+1) (by omega)) +
    ((M.v p q ≫ M.h p (q+1)) ≫ (S (k+1+1)).ι (p+1) (q+1) (by omega) +
     (M.v p q ≫ M.v p (q+1)) ≫ (S (k+1+1)).ι p (q+1+1) (by omega)) := by
  rw [← Category.assoc, total_ι, Preadditive.add_comp, Category.assoc,
    Category.assoc (M.v p q), total_ι, total_ι, Preadditive.comp_add, Preadditive.comp_add]
  simp only [Category.assoc]

/-- mod.columns.square-zero.proof, step 4, factor the common injection without any complex law. -/
theorem collect : (S k).ι p q e ≫ total S k ≫ total S (k+1) =
    (M.h p q ≫ M.h (p+1) q) ≫ (S (k+1+1)).ι (p+1+1) q (by omega) +
    (M.h p q ≫ M.v (p+1) q + M.v p q ≫ M.h p (q+1)) ≫
      (S (k+1+1)).ι (p+1) (q+1) (by omega) +
    (M.v p q ≫ M.v p (q+1)) ≫ (S (k+1+1)).ι p (q+1+1) (by omega) := by
  rw [second, Preadditive.add_comp, ← add_assoc, add_assoc _ _ ((M.v p q ≫ M.h p (q+1)) ≫ _)]

/-- mod.columns.square-zero.proof, step 5, one law per endpoint. -/
theorem laws : (S k).ι p q e ≫ total S k ≫ total S (k+1) = 0 := by
  rw [collect, M.hh, M.anti, M.vv, zero_comp, zero_comp, zero_comp, add_zero, add_zero]

/-- mod.columns.square-zero.proof, step 5, return to step 1. -/
theorem square_zero : total S k ≫ total S (k+1) = 0 := by
  apply reduce S k
  intro i j a
  rw [laws, comp_zero]

/-- mod.columns.square-zero, part 1, arbitrary chosen sums. -/
theorem squareZero : total S k ≫ total S (k+1) = 0 := square_zero S k

/-- mod.columns.square-zero.proof, step 6, support on a diagonal. -/
def support (M : DoubleComplex C) (k : ℤ) : Set (Diagonal k) :=
  {i | ¬ IsZero (M.X i.val.1 i.val.2)}

/-- mod.columns.square-zero.proof, step 6, extend the finite biproduct by zero maps. -/
theorem exists_sum [HasFiniteBiproducts C] (hf : (support M k).Finite) :
    Nonempty (DiagonalSum M k) := by
  classical
  let := hf.fintype
  let A : support M k → C := fun i => M.X i.val.val.1 i.val.val.2
  let inj (i : Diagonal k) : M.X i.val.1 i.val.2 ⟶ biproduct A :=
    if h : i ∈ support M k then biproduct.ι A ⟨i, h⟩ else 0
  refine ⟨⟨biproduct A, fun i j a => inj ⟨(i,j), a⟩, ?_⟩⟩
  intro Y f
  let b : ∀ i, A i ⟶ Y := fun i => f _ _ i.val.property
  refine ⟨biproduct.desc b, ?_, ?_⟩
  · intro i j a
    unfold inj
    split
    · exact biproduct.ι_desc b _
    · rename_i h
      exact (show IsZero (M.X i j) from Classical.byContradiction h).eq_of_src _ _
  · intro g hg
    apply biproduct.hom_ext'
    rintro ⟨⟨⟨i,j⟩,a⟩,h⟩
    have H := hg i j a
    unfold inj at H
    rw [dite_eq_left h] at H
    rw [biproduct.ι_desc]
    exact H

/-- mod.columns.square-zero.proof, step 6, empty support forces any sum to be zero. -/
theorem empty_sum (s : DiagonalSum M k)
    (hz : ∀ i j, i + j = k → IsZero (M.X i j)) : IsZero s.T := by
  apply (IsZero.iff_id_eq_zero _).mpr
  apply (s.universal s.T (fun _ _ _ => 0)).unique
  · exact fun i j a => (hz i j a).eq_of_src _ _
  · exact fun i j a => (hz i j a).eq_of_src _ _

/-- mod.columns.square-zero.proof, step 7, embed the support into the integer interval. -/
theorem bounded (hb : ∀ i j, 0 < i ∨ 0 < j → IsZero (M.X i j)) :
    (support M k).Finite := by
  apply Set.Finite.of_finite_image (f := fun i : Diagonal k => i.val.1)
  · apply (Set.finite_Icc k 0).subset
    rintro _ ⟨⟨⟨i,j⟩,a⟩,h,rfl⟩
    change i + j = k at a
    have hn : ¬ (0 < i ∨ 0 < j) := fun b => h (hb i j b)
    change k ≤ i ∧ i ≤ 0
    omega
  · rintro ⟨⟨i,j⟩,a⟩ _ ⟨⟨i',j'⟩,a'⟩ _ h
    change i + j = k at a
    change i' + j' = k at a'
    change i = i' at h
    have : j = k - i := by omega
    exact Subtype.ext (Prod.ext h (show j = j' by omega))
end

section
variable (M : DoubleComplex AddCommGrpCat.{u}) (k : ℤ)

/-- mod.columns.total-complex, underlying groups on the diagonal. -/
abbrev groups (i : Diagonal k) : Type u := M.X i.val.1 i.val.2

/-- mod.columns.total-complex, the usual direct sum satisfies the stated universal property. -/
def groupSum : DiagonalSum M k where
  T := AddCommGrpCat.of (DirectSum (Diagonal k) (groups M k))
  ι p q e := AddCommGrpCat.ofHom (DirectSum.of (groups M k) ⟨(p,q),e⟩)
  universal Y f := by
    let b : ∀ i, groups M k i →+ Y := fun i => (f _ _ i.property).hom
    refine ⟨AddCommGrpCat.ofHom (DirectSum.toAddMonoid b), ?_, ?_⟩
    · intro p q e
      apply AddCommGrpCat.hom_ext
      exact AddMonoidHom.ext (DirectSum.toAddMonoid_of b ⟨(p,q),e⟩)
    · intro g hg
      apply AddCommGrpCat.hom_ext
      apply DirectSum.addHom_ext
      rintro ⟨⟨p,q⟩,e⟩ x
      exact (DFunLike.congr_fun (congrArg AddCommGrpCat.Hom.hom (hg p q e)) x).trans
        (DirectSum.toAddMonoid_of b ⟨(p,q),e⟩ x).symm

variable (p q : ℤ) (e : p + q = k) (x : M.X p q)

/-- mod.columns.square-zero.proof, on elements, step 2. -/
theorem first_element :
    total (groupSum M) k ((groupSum M k).ι p q e x) =
      (groupSum M (k+1)).ι (p+1) q (by omega) (M.h p q x) +
      (groupSum M (k+1)).ι p (q+1) (by omega) (M.v p q x) :=
  DFunLike.congr_fun (congrArg AddCommGrpCat.Hom.hom (total_ι (groupSum M) k p q e)) x

/-- mod.columns.square-zero.proof, on elements, step 4 before cancellation. -/
theorem collect_element :
    total (groupSum M) (k+1) (total (groupSum M) k ((groupSum M k).ι p q e x)) =
      (groupSum M (k+1+1)).ι (p+1+1) q (by omega) (M.h (p+1) q (M.h p q x)) +
      (groupSum M (k+1+1)).ι (p+1) (q+1) (by omega)
        (M.v (p+1) q (M.h p q x) + M.h p (q+1) (M.v p q x)) +
      (groupSum M (k+1+1)).ι p (q+1+1) (by omega) (M.v p (q+1) (M.v p q x)) :=
  DFunLike.congr_fun (congrArg AddCommGrpCat.Hom.hom (collect (groupSum M) k p q e)) x

/-- mod.columns.square-zero.proof, on elements, extend step 5 by finite sums. -/
theorem on_elements (y : DirectSum (Diagonal k) (groups M k)) :
    total (groupSum M) (k+1) (total (groupSum M) k y) = 0 := by
  let d : DirectSum (Diagonal k) (groups M k) →+ (groupSum M (k+1+1)).T :=
    (total (groupSum M) k ≫ total (groupSum M) (k+1)).hom
  change d y = 0
  induction y using DirectSum.induction_on with
  | zero => exact map_zero d
  | of i z =>
    exact DFunLike.congr_fun (congrArg AddCommGrpCat.Hom.hom
      (laws (groupSum M) k i.val.1 i.val.2 i.property)) z
  | add a b ha hb => rw [map_add, ha, hb, add_zero]
end

/-- mod.columns.square-zero, part 2 including the sufficient bound. -/
theorem abelian {C : Type u} [Category.{w} C] [Abelian C] (M : DoubleComplex C) :
    ((∀ k, (support M k).Finite) →
      (∀ k, Nonempty (DiagonalSum M k)) ∧
      (∀ (S : ∀ k, DiagonalSum M k) (k : ℤ), total S k ≫ total S (k+1) = 0)) ∧
    ((∀ p q, 0 < p ∨ 0 < q → IsZero (M.X p q)) → ∀ k, (support M k).Finite) := by
  let : HasFiniteBiproducts C := Abelian.hasFiniteBiproducts
  exact ⟨fun hf => ⟨fun k => exists_sum k (hf k), fun S k => squareZero S k⟩,
    fun hb k => bounded k hb⟩

/-- mod.columns.square-zero, both parts with independent category hypotheses. -/
theorem total_complex :
    (∀ (C : Type u) [Category.{w} C] [Preadditive C] (M : DoubleComplex C)
      (S : ∀ k, DiagonalSum M k) (k : ℤ), total S k ≫ total S (k+1) = 0) ∧
    (∀ (C : Type u) [Category.{w} C] [Abelian C] (M : DoubleComplex C),
      ((∀ k, (support M k).Finite) →
        (∀ k, Nonempty (DiagonalSum M k)) ∧
        (∀ (S : ∀ k, DiagonalSum M k) (k : ℤ), total S k ≫ total S (k+1) = 0)) ∧
      ((∀ p q, 0 < p ∨ 0 < q → IsZero (M.X p q)) → ∀ k, (support M k).Finite)) :=
  ⟨fun _ _ _ _ S k => squareZero S k, fun _ _ _ M => abelian M⟩

end
end Arche.Lessons.Category.TotalComplex

