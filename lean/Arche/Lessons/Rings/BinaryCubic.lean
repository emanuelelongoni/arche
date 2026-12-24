import Arche.Lessons.Rings.SplittingFamilies

noncomputable section
namespace Arche.SplitFamily
open Polynomial IntermediateField

def binary : (ZMod 2)[X] := X^3 + X + 1

variable {E : Type*} [Field E] [Algebra (ZMod 2) E] [IsAlgClosed E]

omit [IsAlgClosed E] in
theorem binaryTest (x : E) : x ∈ binary.rootSet E ↔ x^3+x+1 = 0 := by
  have hn : binary ≠ 0 := by
    intro h
    simpa [binary] using congrArg (eval 0) h
  rw [mem_rootSet_of_ne hn]
  simp [binary]

theorem binaryField (a : E) (ha : a ∈ binary.rootSet E) :
    a ≠ a^2 ∧ a ≠ a+a^2 ∧ a^2 ≠ a+a^2 ∧
    binary.rootSet E = {a,a^2,a+a^2} ∧ Minimal (splitsOver {binary}) (adjoin (ZMod 2) {a}) := by
  let : CharP E 2 := charP_of_injective_ringHom (algebraMap (ZMod 2) E).injective 2
  have h := (binaryTest a).mp ha
  have h0 : a ≠ 0 := by intro e; simp [e] at h
  have h1 : a ≠ 1 := by intro e; simp [e, CharTwo.add_self_eq_zero] at h
  have diff : a^2 ≠ a := by
    intro e
    exact h1 (mul_left_cancel₀ h0 (by rw [mul_one,← sq,e]))
  have h2 : (a^2)^3+a^2+1 = 0 := by
    have e := congrArg (fun y : E => y^2) h
    simpa only [CharTwo.add_sq,← pow_mul,one_pow,zero_pow,ne_eq,OfNat.ofNat_ne_zero,
      not_false_eq_true, show 3*2 = 2*3 by decide] using e
  have q (x : E) : x^3+x+1 = (x-a)*(x^2+a*x+a^2+1) := by linear_combination h
  rw [q] at h2
  have v := (mul_eq_zero.mp h2).resolve_left (sub_ne_zero.mpr diff)
  have f (x : E) : x^2+a*x+a^2+1 = (x-a^2)*(x-(a+a^2)) := by
    rw [CharTwo.sub_eq_add,CharTwo.sub_eq_add]
    linear_combination v + (-x*a^2-(a^2)^2-a*a^2) * CharTwo.two_eq_zero (R := E)
  have roots : binary.rootSet E = {a,a^2,a+a^2} := by
    ext x
    rw [binaryTest,q,f]
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff,mul_eq_zero,sub_eq_zero]
  refine ⟨diff.symm,by simp [h0],by simp [h0],roots,single _ _ ?_⟩
  apply le_antisymm
  · have m := mem_adjoin_simple_self (ZMod 2) a
    apply adjoin_le_iff.mpr
    rw [roots]
    simp only [Set.insert_subset_iff, Set.singleton_subset_iff, SetLike.mem_coe]
    exact ⟨m,pow_mem m 2,add_mem m (pow_mem m 2)⟩
  · exact adjoin_le_iff.mpr (Set.singleton_subset_iff.mpr (subset_adjoin _ _ ha))

end Arche.SplitFamily
