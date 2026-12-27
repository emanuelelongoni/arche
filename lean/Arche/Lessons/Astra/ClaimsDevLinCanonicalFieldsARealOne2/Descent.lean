import Arche.Lessons.Next.LinCanonical.RationalForm
import Arche.Lessons.First.W7Extensions.FalseFinite
import Mathlib

namespace Arche.Lessons.Astra.ClaimsDevLinCanonicalFieldsARealOne2.Descent
open Matrix Polynomial
open scoped Classical
open Arche.Lessons.Next.LinCanonical.RationalForm

abbrev M (n : ℕ) := Matrix (Fin n) (Fin n) ℚ
variable {n : ℕ}
noncomputable def cubic : ℚ[X] := X^3 - C 2

lemma irr : Irreducible cubic := by
  unfold cubic
  exact_mod_cast Arche.Lessons.First.W7Extensions.FalseFinite.irreducible_X_pow_sub
    Nat.prime_two (show 3 ≠ 0 by decide)

lemma root (A : M n) (h : A^3 = 2 • (1 : M n)) : aeval A cubic = 0 := by
  simp [cubic,h,two_smul, show (2 : ℚ) = 1 + 1 by norm_num]

/-- On every cyclic piece the polynomial is either zero or invertible.
Bézout gives the same rank test directly on the entire space. -/
lemma ranks (A : M n) (h : A^3 = 2 • (1 : M n)) (p : ℚ[X]) :
    (aeval A p).rank = if cubic ∣ p then 0 else n := by
  classical
  split_ifs with hd
  · obtain ⟨g,rfl⟩ := hd
    rw [map_mul,root A h,zero_mul,rank_zero]
  obtain ⟨u,v,e⟩ := irr.coprime_iff_not_dvd.mpr hd
  have ev := congrArg (aeval A) e
  rw [map_add,map_mul,map_mul,root A h,mul_zero,zero_add,map_one] at ev
  have r := rank_mul_le_right (aeval A v) (aeval A p)
  rw [ev,rank_one,Fintype.card_fin] at r
  exact le_antisymm (rank_le_width _) r

lemma counter :
    (1 : M 1).rank = (2 : M 1).rank ∧ ¬ Arche.Lessons.ModulesPid.RationalForm.Similar (1 : M 1) (2 : M 1) := by
  constructor
  · rw [rank_one, rank_of_isUnit _ (by
      rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, Matrix.det_fin_one]
      norm_num [show (2 : M 1) = 1 + 1 from one_add_one_eq_two.symm])]
  · rintro ⟨P,Q,l,r,e⟩
    rw [one_mul, mul_two] at e
    have hp : P = 0 := by exact add_left_cancel (show P + P = P + 0 by rw [← e, add_zero])
    rw [hp,zero_mul] at l
    exact zero_ne_one l

theorem go_down (A B : M n) :
    ((∃ P : GL (Fin n) ℂ, A.map (algebraMap ℚ ℂ) * P.val =
      P.val * B.map (algebraMap ℚ ℂ)) → Arche.Lessons.ModulesPid.RationalForm.Similar A B) ∧
    (Arche.Lessons.ModulesPid.RationalForm.Similar (A.map (algebraMap ℚ ℝ)) (B.map (algebraMap ℚ ℝ)) → Arche.Lessons.ModulesPid.RationalForm.Similar A B) ∧
    ((1 : M 1).rank = (2 : M 1).rank ∧ ¬ Arche.Lessons.ModulesPid.RationalForm.Similar (1 : M 1) (2 : M 1)) ∧
    (A^3 = 2 • (1 : M n) → B^3 = 2 • (1 : M n) → Arche.Lessons.ModulesPid.RationalForm.Similar A B) ∧
    (0 < n → A^3 = 2 • (1 : M n) → minpoly ℚ A = cubic) := by
  refine ⟨?_, descend (algebraMap ℚ ℝ), counter, ?_, ?_⟩
  · rintro ⟨P,h⟩
    exact descend (algebraMap ℚ ℂ) ⟨P.val,P.inv,P.mul_inv,P.inv_mul,h⟩
  · intro ha hb
    exact similar_of_all_ranks fun p => (ranks A ha p).trans (ranks B hb p).symm
  · intro hn ha
    let : Nonempty (Fin n) := ⟨⟨0,hn⟩⟩
    exact (minpoly.eq_of_irreducible_of_monic irr (root A ha)
      (monic_X_pow_sub_C _ (by decide : 3 ≠ 0))).symm

end Arche.Lessons.Astra.ClaimsDevLinCanonicalFieldsARealOne2.Descent

