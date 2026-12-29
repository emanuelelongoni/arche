import Arche.Lessons.Astra.GrpSmallSimpleSmallGapsAlgebra2.Shared

/-! Step 2. Once the trivial term is set aside, exactly three coefficients survive and each is a sign. -/

noncomputable section
namespace Arche.Lessons.Astra.GrpSmallSimpleSmallGapsAlgebra2.Support

open Function Subgroup Representation Module Finset
open scoped Classical ComplexConjugate
open Arche.Lessons.Astra Arche.Lessons.PGroups
open Arche.Lessons.Astra.GrpSmallSimpleSmallGapsAlgebra2 Arche.Lessons.Astra.GrpSmallSimpleSmallGapsAlgebra2.Shared


variable {ι : Type*} [Fintype ι] {j : ι} {z : ι → ℤ}

def support (z : ι → ℤ) (j : ι) := (univ.erase j).filter fun i => z i ≠ 0

structure Three (z : ι → ℤ) (j : ι) where
  a : ι
  b : ι
  c : ι
  ab : a ≠ b
  ac : a ≠ c
  bc : b ≠ c
  list : support z j = {a,b,c}
  sign : ∀ i ∈ support z j, z i = 1 ∨ z i = -1

theorem three (triv : z j = 1) (norm : ∑ i, (z i)^2 = 4) :
    Nonempty (Three z j) := by
  have sum : ∑ i ∈ support z j, (z i)^2 = 3 := by
    rw [support,sum_filter]
    have f (i) : (if z i ≠ 0 then (z i)^2 else 0) = (z i)^2 := by
      by_cases h : z i = 0 <;> simp [h]
    simp_rw [f]
    rw [← add_sum_erase _ _ (mem_univ j),triv] at norm
    omega
  have sg (i) (hi : i ∈ support z j) : z i = 1 ∨ z i = -1 := by
    have ne := (mem_filter.mp hi).2
    have le := single_le_sum (f := fun i => (z i)^2) (fun i _ => sq_nonneg _) hi
    rw [sum] at le
    have lo : -1 ≤ z i := by
      by_contra! h
      nlinarith [show z i ≤ -2 by omega]
    have up : z i ≤ 1 := by
      by_contra! h
      nlinarith [show 2 ≤ z i by omega]
    omega
  have card : (support z j).card = 3 := by
    rw [sum_congr rfl (g := fun _ => (1:ℤ)) (fun i hi => sq_eq_one_iff.mpr (sg i hi)),
      sum_const,nsmul_eq_mul,mul_one] at sum
    exact_mod_cast sum
  obtain ⟨a,b,c,ab,ac,bc,e⟩ := card_eq_three.mp card
  exact ⟨⟨a,b,c,ab,ac,bc,e,sg⟩⟩

namespace Three

variable (s : Three z j)

theorem members : s.a ∈ support z j ∧ s.b ∈ support z j ∧ s.c ∈ support z j := by
  simp [s.list]

theorem reduce {A : Type*} [AddCommMonoid A] (g : ι → A) (zero : ∀ i, z i = 0 → g i = 0) :
    ∑ i, g i = g j + (g s.a + (g s.b + g s.c)) := by
  have e : ∑ i ∈ univ.erase j, g i = ∑ i ∈ support z j, g i := by
    rw [support,sum_filter]
    exact sum_congr rfl fun i _ => by by_cases h : z i = 0 <;> simp [h,zero i]
  rw [← add_sum_erase _ _ (mem_univ j),e,s.list,sum_insert (by simp [s.ab,s.ac]),
    sum_insert (by simp [s.bc]),sum_singleton]

theorem outside (i : ι) (h : i ≠ j) (ha : i ≠ s.a) (hb : i ≠ s.b) (hc : i ≠ s.c) :
    z i = 0 := by
  by_contra n
  have hi : i ∈ support z j := mem_filter.mpr ⟨mem_erase.mpr ⟨h,mem_univ _⟩,n⟩
  simp [s.list,ha,hb,hc] at hi

end Three

end Arche.Lessons.Astra.GrpSmallSimpleSmallGapsAlgebra2.Support
