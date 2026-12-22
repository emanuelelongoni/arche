import Mathlib.GroupTheory.SpecificGroups.Alternating
import Mathlib.GroupTheory.SpecificGroups.Quaternion
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Data.Rat.Cast.Defs
import Mathlib.Algebra.Group.Subgroup.Ker

namespace Arche.Developments.CosetsNormalSubgroupsBlocksThatMultiply.Check07

open DihedralGroup QuaternionGroup
set_option maxRecDepth 4096
set_option maxHeartbeats 800000

-- Choose the diagonal reflection as the distinguished reflection sr 0.
def reflection : Subgroup (DihedralGroup 4) where
  carrier := {x | x = 1 ∨ x = sr 0}
  one_mem' := Or.inl rfl
  mul_mem' := by
    intro x y hx hy
    change x*y = 1 ∨ x*y = sr 0
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> decide
  inv_mem' := by
    intro x hx
    change x⁻¹ = 1 ∨ x⁻¹ = sr 0
    rcases hx with rfl | rfl <;> decide

-- In Q₈, a 2 is the square of the order-four generator, i.e. −1.
def signs : Subgroup (QuaternionGroup 2) where
  carrier := {x | x = 1 ∨ x = a 2}
  one_mem' := Or.inl rfl
  mul_mem' := by
    intro x y hx hy
    change x*y = 1 ∨ x*y = a 2
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> decide
  inv_mem' := by
    intro x hx
    change x⁻¹ = 1 ∨ x⁻¹ = a 2
    rcases hx with rfl | rfl <;> decide

-- The group of maps q ↦ u q + v of ℚ with u ≠ 0, under composition from right to left.
def affine : Subgroup (Equiv.Perm ℚ) where
  carrier := {f | ∃ u v : ℚ, u ≠ 0 ∧ ∀ q, f q = u*q + v}
  one_mem' := ⟨1, 0, one_ne_zero, fun q => by simp⟩
  mul_mem' := by
    rintro f g ⟨u, v, hu, hf⟩ ⟨w, z, hw, hg⟩
    refine ⟨u*w, u*z + v, mul_ne_zero hu hw, fun q => ?_⟩
    rw [Equiv.Perm.mul_apply, hg, hf]
    ring
  inv_mem' := by
    rintro f ⟨u, v, hu, hf⟩
    refine ⟨u⁻¹, -(u⁻¹*v), inv_ne_zero hu, fun q => ?_⟩
    rw [Equiv.Perm.inv_eq_iff_eq, hf]
    field_simp
    ring

-- The translations by the elements of an additive subgroup B of ℚ.
def translations (B : AddSubgroup ℚ) : Subgroup affine where
  carrier := {f | ∃ b ∈ B, ∀ q, f.val q = q + b}
  one_mem' := ⟨0, B.zero_mem, fun q => by simp⟩
  mul_mem' := by
    rintro f g ⟨b, hb, hf⟩ ⟨c, hc, hg⟩
    refine ⟨c + b, B.add_mem hc hb, fun q => ?_⟩
    change f.val (g.val q) = _
    rw [hg, hf, add_assoc]
  inv_mem' := by
    rintro f ⟨b, hb, hf⟩
    refine ⟨-b, B.neg_mem hb, fun q => ?_⟩
    change f.val⁻¹ q = _
    rw [Equiv.Perm.inv_eq_iff_eq, hf]
    ring

def allTranslations := translations ⊤
def integerTranslations := translations (Int.castAddHom ℚ).range

-- The conjugate of a translation by b by a map of slope u is the translation by u b.
private theorem conjugate (f t : affine) (u v b : ℚ) (hf : ∀ q, f.val q = u*q + v)
    (ht : ∀ q, t.val q = q + b) (q : ℚ) : (f*t*f⁻¹).val q = q + u*b := by
  change f.val (t.val (f.val⁻¹ q)) = _
  have e : f.val (f.val⁻¹ q) = q := f.val.apply_symm_apply q
  rw [hf] at e
  rw [ht, hf]
  linarith

def halving : affine :=
  ⟨⟨fun q => q/2, fun q => 2*q, fun q => by ring, fun q => by ring⟩,
    1/2, 0, by norm_num, fun q => by change q/2 = _; ring⟩

def shift : affine :=
  ⟨Equiv.addRight 1, 1, 1, one_ne_zero, fun q => by simp⟩

theorem certificate :
    (alternatingGroup (Fin 3)).Normal ∧ ¬ reflection.Normal ∧
    ¬ integerTranslations.Normal ∧ allTranslations.Normal ∧ signs.Normal := by
  refine ⟨inferInstance, ?_, ?_, ?_, ?_⟩
  · intro hn
    have h := hn.conj_mem (sr 0) (Or.inr rfl) (r 1)
    exact (by decide : ¬ ((r 1 * sr 0 * (r 1)⁻¹ : DihedralGroup 4) = 1 ∨
      (r 1 * sr 0 * (r 1)⁻¹ : DihedralGroup 4) = sr 0)) h
  · intro hn
    have hs : shift ∈ integerTranslations := ⟨1, ⟨1, by simp⟩, fun _ => rfl⟩
    obtain ⟨b, ⟨m, rfl⟩, hb⟩ := hn.conj_mem shift hs halving
    have e := conjugate halving shift (1/2) 0 1 (fun q => by change q/2 = _; ring)
      (fun _ => rfl) 0
    rw [hb 0] at e
    have h : (2 : ℚ)*m = 1 := by
      simp only [Int.coe_castAddHom] at e
      linarith
    have : 2*m = 1 := by exact_mod_cast h
    omega
  · constructor
    rintro t ⟨b, _, ht⟩ f
    obtain ⟨u, v, _, hf⟩ := f.property
    exact ⟨u*b, AddSubgroup.mem_top _, conjugate f t u v b hf ht⟩
  · have central : ∀ g : QuaternionGroup 2, g * a 2 = a 2 * g := by decide
    constructor
    intro h hh g
    change h = 1 ∨ h = a 2 at hh
    rcases hh with rfl | rfl
    · simp
    · rw [central, mul_inv_cancel_right]
      exact Or.inr rfl

#print axioms certificate
end Arche.Developments.CosetsNormalSubgroupsBlocksThatMultiply.Check07
