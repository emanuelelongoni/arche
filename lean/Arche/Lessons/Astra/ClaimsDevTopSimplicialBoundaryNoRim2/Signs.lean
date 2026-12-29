import Arche.Lessons.Simplicial.Components

namespace Arche.Lessons.Astra.ClaimsDevTopSimplicialBoundaryNoRim2.Signs
open Arche.Lessons.Simplicial.Chains

variable {V : Type}

theorem signs_of_a_tetrahedron (a b c d : V) :
    diff ℤ false 4 (word ℤ [a,b,c,d]) = word ℤ [b,c,d] - word ℤ [a,c,d] +
      word ℤ [a,b,d] - word ℤ [a,b,c] := by
  simp only [diff, show 1 < (4 : ℕ) by decide, or_true, ite_true, word, d_join, d_one]
  simp only [mul_zero, sub_zero, mul_sub, mul_one]
  abel

private lemma twice {a b : V} (h : a ≠ b) :
    vtx ℤ b + vtx ℤ b - (vtx ℤ a + vtx ℤ a) ≠ 0 := by
  unfold vtx
  rw [sub_ne_zero, ← map_add, ← map_add, Ne, ExteriorAlgebra.ι_inj]
  intro e
  have := DFunLike.congr_fun e a
  simp [h] at this

theorem closed_sum (a b c : V) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    diff ℤ false 2 (word ℤ [a,b] + word ℤ [b,c] + word ℤ [a,c]) ≠ 0 ∧
    diff ℤ false 2 (word ℤ [a,b] - word ℤ [b,c] + word ℤ [a,c]) ≠ 0 ∧
    diff ℤ false 2 (word ℤ [a,b] + word ℤ [b,c] - word ℤ [a,c]) = 0 ∧
    diff ℤ false 2 (word ℤ [a,b] - word ℤ [b,c] - word ℤ [a,c]) ≠ 0 := by
  simp only [map_add, map_sub, Arche.Lessons.Simplicial.Components.edgeDiff]
  refine ⟨?_, ?_, by abel, ?_⟩
  · exact ne_of_eq_of_ne (by abel) (twice hac)
  · exact ne_of_eq_of_ne (by abel) (twice hab)
  · exact ne_of_eq_of_ne (by abel) (twice hbc.symm)

/-- With both maps unsigned, take each of the three sides once and
add its two endpoints in the free vertex module. -/
noncomputable def unsigned (R : Type) [CommRing R] (a b c : V) : V →₀ R :=
  let side' := fun x y : V => Finsupp.single x (1:R) + Finsupp.single y 1
  side' b c + side' a c + side' a b

lemma unsigned_zero (R : Type) [CommRing R] {a b c : V} (hab : a ≠ b) (hac : a ≠ c) :
    unsigned R a b c = 0 ↔ (2:R) = 0 := by
  classical
  constructor
  · intro h
    have := DFunLike.congr_fun h a
    simpa [unsigned, hab, hac, hab.symm, hac.symm, one_add_one_eq_two] using this
  · intro h
    have z (x : V) : Finsupp.single x (1:R) + Finsupp.single x 1 = 0 := by
      rw [← Finsupp.single_add, one_add_one_eq_two, h, Finsupp.single_zero]
    unfold unsigned
    dsimp
    abel_nf
    simp only [two_smul, z, add_zero]

theorem all_plus (a b c : V) (hab : a ≠ b) (hac : a ≠ c) :
    unsigned ℤ a b c ≠ 0 ∧ unsigned (ZMod 2) a b c = 0 ∧
    unsigned (ZMod 3) a b c ≠ 0 ∧ unsigned ℚ a b c ≠ 0 := by
  simp only [Ne, unsigned_zero _ hab hac]
  exact ⟨by norm_num, by decide, by decide, by norm_num⟩


end Arche.Lessons.Astra.ClaimsDevTopSimplicialBoundaryNoRim2.Signs
