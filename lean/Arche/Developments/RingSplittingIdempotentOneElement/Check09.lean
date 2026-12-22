import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Matrix.Mul
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Algebra.Ring.Subring.Basic
import Mathlib.Algebra.Ring.Prod
import Mathlib.Algebra.Ring.Equiv
import Mathlib.Algebra.Field.Rat

namespace Arche.Developments.RingSplittingIdempotentOneElement.Check09

universe u v w

abbrev M := Matrix (Fin 2) (Fin 2) ℤ

/-- `R` is isomorphic, as a ring, to a product of two nonzero rings. -/
def IsProduct (R : Type) [Ring R] : Prop :=
  ∃ (A B : Type) (_ : Ring A) (_ : Ring B),
    Nontrivial A ∧ Nontrivial B ∧ Nonempty (R ≃+* A × B)

/-- A ring whose only central idempotents are `0` and `1` is isomorphic to no product of two
nonzero rings. -/
theorem not_product (R : Type u) [Ring R]
    (h : ∀ e : R, e * e = e → (∀ r, e * r = r * e) → e = 0 ∨ e = 1)
    (A : Type v) (B : Type w) [Ring A] [Ring B] [Nontrivial A] [Nontrivial B] :
    IsEmpty (R ≃+* A × B) := by
  refine ⟨fun φ => ?_⟩
  have idem : φ.symm (1, 0) * φ.symm (1, 0) = φ.symm (1, 0) := by
    rw [← map_mul]; simp
  have central : ∀ r, φ.symm (1, 0) * r = r * φ.symm (1, 0) := by
    intro r
    apply φ.injective
    rw [map_mul, map_mul, φ.apply_symm_apply]
    ext <;> simp
  rcases h _ idem central with h0 | h1
  · have := congrArg (fun x => (φ x).1) h0
    simp at this
  · have := congrArg (fun x => (φ x).2) h1
    simp at this

theorem zmod27 : ∀ e : ZMod 27, e * e = e → (∀ r, e * r = r * e) → e = 0 ∨ e = 1 := by
  intro e he _
  revert e
  decide

theorem rat : ∀ e : ℚ, e * e = e → (∀ r, e * r = r * e) → e = 0 ∨ e = 1 := by
  intro e he _
  have : e * (e - 1) = 0 := by rw [mul_sub, mul_one, he, sub_self]
  rcases mul_eq_zero.mp this with h | h
  · exact Or.inl h
  · exact Or.inr (sub_eq_zero.mp h)

/-- The upper triangular `2 × 2` integer matrices. -/
def U : Subring M where
  carrier := {A | A 1 0 = 0}
  zero_mem' := by simp
  one_mem' := by simp
  add_mem' := by
    intro A B hA hB
    simp only [Set.mem_ofPred_eq, Matrix.add_apply] at *
    rw [hA, hB, add_zero]
  neg_mem' := by
    intro A hA
    simp only [Set.mem_ofPred_eq, Matrix.neg_apply] at *
    rw [hA, neg_zero]
  mul_mem' := by
    intro A B hA hB
    simp only [Set.mem_ofPred_eq] at *
    simp [Matrix.mul_apply, Fin.sum_univ_two, hA, hB]

theorem upper : ∀ e : U, e * e = e → (∀ r, e * r = r * e) → e = 0 ∨ e = 1 := by
  intro e he hc
  have low : (e : M) 1 0 = 0 := e.2
  have hP := congrArg Subtype.val
    (hc ⟨!![1, 0; 0, 0], show (!![1, 0; 0, 0] : M) 1 0 = 0 by simp⟩)
  have hV := congrArg Subtype.val
    (hc ⟨!![0, 1; 0, 0], show (!![0, 1; 0, 0] : M) 1 0 = 0 by simp⟩)
  change (e : M) * !![1, 0; 0, 0] = !![1, 0; 0, 0] * (e : M) at hP
  change (e : M) * !![0, 1; 0, 0] = !![0, 1; 0, 0] * (e : M) at hV
  have hb : (e : M) 0 1 = 0 := by
    have := congrFun (congrFun hP 0) 1
    simpa [Matrix.mul_apply, Fin.sum_univ_two, eq_comm] using this
  have had : (e : M) 0 0 = (e : M) 1 1 := by
    have := congrFun (congrFun hV 0) 1
    simpa [Matrix.mul_apply, Fin.sum_univ_two] using this
  have sq : (e : M) 0 0 * (e : M) 0 0 = (e : M) 0 0 := by
    have := congrFun (congrFun (congrArg Subtype.val he) 0) 0
    simpa [Matrix.mul_apply, Fin.sum_univ_two, low, hb] using this
  have : (e : M) 0 0 * ((e : M) 0 0 - 1) = 0 := by rw [mul_sub, mul_one, sq, sub_self]
  rcases mul_eq_zero.mp this with h | h
  · refine Or.inl (Subtype.ext ?_)
    ext i j
    fin_cases i <;> fin_cases j <;> simp [low, hb, ← had, h]
  · have h' := sub_eq_zero.mp h
    refine Or.inr (Subtype.ext ?_)
    ext i j
    fin_cases i <;> fin_cases j <;> simp [low, hb, ← had, h']

/-- The pairs `(u, v)` of integers with `3 ∣ u - v`. -/
def S : Subring (ℤ × ℤ) where
  carrier := {p | 3 ∣ p.1 - p.2}
  zero_mem' := by simp
  one_mem' := by simp
  add_mem' := by
    intro a b ha hb
    simp only [Set.mem_ofPred_eq, Prod.fst_add, Prod.snd_add] at *
    omega
  neg_mem' := by
    intro a ha
    simp only [Set.mem_ofPred_eq, Prod.fst_neg, Prod.snd_neg] at *
    omega
  mul_mem' := by
    intro a b ha hb
    simp only [Set.mem_ofPred_eq, Prod.fst_mul, Prod.snd_mul] at *
    have h : a.1 * b.1 - a.2 * b.2 = (a.1 - a.2) * b.1 + a.2 * (b.1 - b.2) := by
      rw [sub_mul, mul_sub, sub_add_sub_cancel]
    rw [h]
    exact dvd_add (Dvd.dvd.mul_right ha _) (Dvd.dvd.mul_left hb _)

theorem pairs : ∀ e : S, e * e = e → (∀ r, e * r = r * e) → e = 0 ∨ e = 1 := by
  intro e he _
  have mem : 3 ∣ (e : ℤ × ℤ).1 - (e : ℤ × ℤ).2 := e.2
  have zo : ∀ x : ℤ, x * x = x → x = 0 ∨ x = 1 := by
    intro x hx
    have : x * (x - 1) = 0 := by rw [mul_sub, mul_one, hx, sub_self]
    rcases mul_eq_zero.mp this with h | h
    · exact Or.inl h
    · exact Or.inr (sub_eq_zero.mp h)
  have h := congrArg Subtype.val he
  rcases zo _ (congrArg Prod.fst h) with h1 | h1 <;>
    rcases zo _ (congrArg Prod.snd h) with h2 | h2
  · exact Or.inl (Subtype.ext (Prod.ext h1 h2))
  · rw [h1, h2] at mem; omega
  · rw [h1, h2] at mem; omega
  · exact Or.inr (Subtype.ext (Prod.ext h1 h2))

/-- The diagonal `2 × 2` integer matrices. -/
def D : Subring M where
  carrier := {A | A 0 1 = 0 ∧ A 1 0 = 0}
  zero_mem' := by simp
  one_mem' := by simp
  add_mem' := by
    rintro A B ⟨h1, h2⟩ ⟨k1, k2⟩
    constructor <;> simp [h1, h2, k1, k2]
  neg_mem' := by
    rintro A ⟨h1, h2⟩
    constructor <;> simp [h1, h2]
  mul_mem' := by
    rintro A B ⟨h1, h2⟩ ⟨k1, k2⟩
    constructor <;> simp [Matrix.mul_apply, Fin.sum_univ_two, h1, h2, k1, k2]

def diagonalEquiv : D ≃+* ℤ × ℤ where
  toFun A := ((A : M) 0 0, (A : M) 1 1)
  invFun p := ⟨!![p.1, 0; 0, p.2],
    show (!![p.1, 0; 0, p.2] : M) 0 1 = 0 ∧ (!![p.1, 0; 0, p.2] : M) 1 0 = 0 by simp⟩
  left_inv A := by
    obtain ⟨h1, h2⟩ := A.2
    apply Subtype.ext
    ext i j
    fin_cases i <;> fin_cases j <;> simp [h1, h2]
  right_inv p := by simp
  map_add' A B := by simp
  map_mul' A B := by
    obtain ⟨h1, h2⟩ := A.2
    obtain ⟨k1, k2⟩ := B.2
    ext <;> simp [Matrix.mul_apply, Fin.sum_univ_two, h1, h2, k1, k2]

/-- `ℤ/28`, the diagonal matrices and `ℚ × ℚ` are products of two nonzero rings. For all
nonzero rings `A`, `B`, none of `ℤ/27`, `ℚ`, the upper triangular matrices `U` and the
pairs `S` is isomorphic to `A × B`. -/
theorem certificate :
    (∀ (A : Type u) (B : Type v) [Ring A] [Ring B] [Nontrivial A] [Nontrivial B],
      IsEmpty (ZMod 27 ≃+* A × B)) ∧
    IsProduct (ZMod 28) ∧
    (∀ (A : Type u) (B : Type v) [Ring A] [Ring B] [Nontrivial A] [Nontrivial B],
      IsEmpty (ℚ ≃+* A × B)) ∧
    IsProduct D ∧
    (∀ (A : Type u) (B : Type v) [Ring A] [Ring B] [Nontrivial A] [Nontrivial B],
      IsEmpty (U ≃+* A × B)) ∧
    (∀ (A : Type u) (B : Type v) [Ring A] [Ring B] [Nontrivial A] [Nontrivial B],
      IsEmpty (S ≃+* A × B)) ∧
    IsProduct (ℚ × ℚ) := by
  refine ⟨fun A B _ _ _ _ => not_product _ zmod27 A B, ?_,
    fun A B _ _ _ _ => not_product _ rat A B, ?_,
    fun A B _ _ _ _ => not_product _ upper A B,
    fun A B _ _ _ _ => not_product _ pairs A B, ?_⟩
  · exact ⟨ZMod 4, ZMod 7, inferInstance, inferInstance,
      ZMod.nontrivial_iff.mpr (by decide), ZMod.nontrivial_iff.mpr (by decide),
      ⟨ZMod.chineseRemainder (by decide : Nat.Coprime 4 7)⟩⟩
  · exact ⟨ℤ, ℤ, inferInstance, inferInstance, inferInstance, inferInstance, ⟨diagonalEquiv⟩⟩
  · exact ⟨ℚ, ℚ, inferInstance, inferInstance, inferInstance, inferInstance,
      ⟨RingEquiv.refl _⟩⟩

end Arche.Developments.RingSplittingIdempotentOneElement.Check09
