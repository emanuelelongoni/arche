import Arche.Lessons.Astra.GrpSmallSimpleSmallGapsAlgebra2.Orders
import Arche.Lessons.Astra.GrpSmallSimpleSmallGapsAlgebra2.Sign
import Arche.Lessons.Characters.InducedFormula
import Arche.Lessons.GroupProofs.ExtensionsCharacters2.LinearCharacters

/-! Step 1. Compute the difference of the two induced characters by counting the fibres of conjugation. -/

noncomputable section
namespace Arche.Lessons.Astra.GrpSmallSimpleSmallGapsAlgebra2.Induction

open Function Subgroup Representation Module Finset
open scoped Classical ComplexConjugate
open Arche.Lessons.Characters
open Arche.Lessons.Astra Arche.Lessons.PGroups
open Arche.Lessons.Astra.GrpSmallSimpleSmallGapsAlgebra2 Arche.Lessons.Astra.GrpSmallSimpleSmallGapsAlgebra2.Shared


open InducedFormula
open Arche.Lessons.GroupProofs.ExtensionsCharacters2.LinearCharacters (scalar scalar_character)
variable {G : Type*} [Group G] [Fintype G] {t : G}

def theta (S : Subgroup G) (μ : S →* ℂˣ) : G → ℂ := fun x =>
  (coind S.subtype (scalar 1)).character x - (coind S.subtype (scalar μ)).character x

theorem extended (S : Subgroup G) (μ : S →* ℂˣ) (z : G) :
    extChar S (scalar 1) z - extChar S (scalar μ) z =
      ∑ y : S, if z = y.val then 1 - (μ y : ℂ) else 0 := by
  by_cases h : z ∈ S
  · rw [sum_eq_single (⟨z,h⟩ : S)]
    · simp [extChar,h,scalar_character]
    · intro y _ ne
      exact ite_eq_right (fun e => ne (Subtype.ext e.symm))
    · simp
  · have ne (y : S) : z ≠ y.val := fun e => h (e.symm ▸ y.property)
    simp [extChar,h,ne]

theorem formula_sum (S : Subgroup G) (μ : S →* ℂˣ) (x : G) :
    theta S μ x = (Nat.card S : ℂ)⁻¹ *
      ∑ y : S, ((univ.filter fun g => g*x*g⁻¹ = y.val).card : ℂ) * (1 - (μ y : ℂ)) := by
  unfold theta
  rw [formula,formula,← mul_sub,← sum_sub_distrib,Fintype.card_eq_nat_card]
  simp_rw [extended S μ]
  rw [sum_comm]
  congr 1
  apply sum_congr rfl
  intro y _
  rw [← sum_filter,sum_const,nsmul_eq_mul]

theorem evaluation (sz : Nat.card (C t) = 4)
    (iso : Nonempty (C t ≃* Klein)) (all : ∀ x : G, orderOf x = 2 → IsConj t x)
    (μ : C t →* ℂˣ) (sg : ∀ x, μ x = 1 ∨ μ x = -1) (ex : ∃ x, μ x = -1) (x : G) :
    theta (C t) μ x = if ConjClasses.mk x = ConjClasses.mk t then 4 else 0 := by
  rw [formula_sum,sz]
  have ord (y : C t) (h : y ≠ 1) : orderOf y.val = 2 :=
    Orders.in_S iso _ y.property (fun e => h (Subtype.ext e))
  split
  · rename_i h
    have cx := ConjClasses.mk_eq_mk_iff_isConj.mp h
    rw [sum_congr rfl (g := fun y : C t => (4:ℂ) * (1 - (μ y : ℂ))) (fun y _ => by
      by_cases k : y = 1
      · simp [k]
      · rw [Sign.fiber (cx.trans (all _ (ord y k))),cardC cx,sz]; norm_num)]
    rw [← mul_sum,(Sign.values μ sg ex sz).1]
    norm_num
  · rename_i h
    rw [sum_eq_zero, mul_zero]
    intro y _
    by_cases k : y = 1
    · simp [k]
    · have ne (g : G) : g*x*g⁻¹ ≠ y.val := by
        intro e
        exact h (ConjClasses.mk_eq_mk_iff_isConj.mpr
          ((isConj_iff.mpr ⟨g,e⟩).trans (all _ (ord y k)).symm))
      simp [ne]

/-- Every coefficient of the induced difference is an integer, the difference
of the dimensions of two spaces of intertwiners. -/
theorem integral (S : Subgroup G) (μ : S →* ℂˣ) {V : Type*} [AddCommGroup V]
    [Module ℂ V] [FiniteDimensional ℂ V] (ρ : Representation ℂ G V) :
    ∃ z : ℤ, (z : ℂ) = (Nat.card G : ℂ)⁻¹ * ∑ x, theta S μ x * ρ.character x⁻¹ := by
  let := invertibleOfNonzero (show (Nat.card G : ℂ) ≠ 0 by exact_mod_cast Nat.card_pos.ne')
  let A := coind S.subtype (scalar 1)
  let B := coind S.subtype (scalar μ)
  refine ⟨(finrank ℂ (IntertwiningMap ρ A) : ℤ) - finrank ℂ (IntertwiningMap ρ B),?_⟩
  simp only [Int.cast_sub,Int.cast_natCast,theta,sub_mul,sum_sub_distrib,mul_sub]
  rw [card_inv_mul_sum_char_mul_char_eq_finrank,card_inv_mul_sum_char_mul_char_eq_finrank]

end Arche.Lessons.Astra.GrpSmallSimpleSmallGapsAlgebra2.Induction
