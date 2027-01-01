import Arche.Lessons.Astra.ClaimsDevCombLozengesTriangleNoOneArranged1.Bijection
import Arche.Lessons.Astra.ClaimsDevCombLozengesTriangleNoOneArranged1.Transfer
import Arche.Lessons.LatticePaths.MacMahon

/-! Count the actual tilings by identifying the unmarked path determinant
with the plane-partition determinant already evaluated in Archē. -/

namespace Arche.Lessons.Astra.ClaimsDevCombLozengesTriangleNoOneArranged1.Enumeration

open Arche.Lessons.Astra.ClaimsDevCombLozengesTriangleNoOneArranged1.Shared
open Arche.Lessons.Tilings.Lozenges Arche.Lessons.Tilings.Lozenges.Tri Finset
open scoped Classical

noncomputable section

open Arche.Lessons.Astra.ClaimsDevCombLozengesTriangleNoOneArranged1.Transfer
open Arche.Lessons.LatticePaths.MacMahon hiding product

theorem same_count (a b c : ℕ) (ha : 1 ≤ a) (hc : 1 ≤ c) :
    Nat.card (Tiling a b c) = Nat.card (PlanePartition a b c) := by
  have E := unmarked (packed_mono 0 c).monotone (packed_mono a c) (a+b)
  rw [total_family] at E
  have h : (Nat.card (Tiling a b c) : ℝ) =
      (rows (packed 0 c) (fun u j => ways (a+b) u (packed a c j))).det := by
    rw [Nat.card_congr (Bijection.equiv a b c ha hc), Nat.card_eq_fintype_card, ← E]
    simp
  have hc' := congrArg (Rat.castHom ℝ) (step2 a b c)
  rw [RingHom.map_det,map_natCast] at hc'
  apply Nat.cast_injective (R := ℝ)
  rw [h,hc']
  congr 1
  ext i j
  simp only [rows,Matrix.of_apply,ways,packed,Nat.cast_zero,zero_add,RingHom.mapMatrix_apply,
    Matrix.map_apply,binomial]
  split_ifs
  · rw [show ((a : ℤ)+j.val-i.val).toNat = a+j.val-i.val by omega,map_natCast]
  · omega
  · omega
  · exact (map_zero _).symm

private theorem telescopes (i j : ℕ) (hi : 1 ≤ i) (hj : 1 ≤ j) (c : ℕ) :
    (∏ k ∈ Icc 1 c, ((i : ℚ)+j+k-1)/(i+j+k-2)) =
      ((i : ℚ)+j+c-1)/(i+j-1) := by
  have hi' : (1 : ℚ) ≤ i := by exact_mod_cast hi
  have hj' : (1 : ℚ) ≤ j := by exact_mod_cast hj
  have h : 0 < (i : ℚ)+j-1 := by linarith
  induction c with
  | zero => simp [h.ne']
  | succ c ih =>
    rw [prod_Icc_succ_top (by omega),ih]
    have h' : (0 : ℚ) < i+j+c-1 := by linarith [Nat.cast_nonneg (α := ℚ) c]
    rw [show (i : ℚ)+j+(c+1 : ℕ)-2 = i+j+c-1 by push_cast; ring]
    field_simp

theorem count (a b c : ℕ) (ha : 1 ≤ a) (hb : 1 ≤ b) (hc : 1 ≤ c) :
    Finite (Tiling a b c) ∧ Nonempty (Tiling a b c) ∧
    (Nat.card (Tiling a b c) : ℚ) = product a b c := by
  have h : (Nat.card (Tiling a b c) : ℚ) = product a b c := by
    rw [same_count a b c ha hc,macMahon.1 a b c ha hb hc,product]
    exact prod_congr rfl fun i hi => prod_congr rfl fun j hj =>
      telescopes i j (mem_Icc.mp hi).1 (mem_Icc.mp hj).1 c
  have pos : 0 < (Nat.card (Tiling a b c) : ℚ) := by
    rw [h,product]
    refine prod_pos fun i hi => prod_pos fun j hj => ?_
    have hi' : (1 : ℚ) ≤ i := by exact_mod_cast (mem_Icc.mp hi).1
    have hj' : (1 : ℚ) ≤ j := by exact_mod_cast (mem_Icc.mp hj).1
    have hc' : (1 : ℚ) ≤ c := by exact_mod_cast hc
    exact div_pos (by linarith) (by linarith)
  obtain ⟨ne,fin⟩ := Nat.card_pos_iff.mp (show 0 < Nat.card (Tiling a b c) by exact_mod_cast pos)
  exact ⟨fin,ne,h⟩

theorem twenty_tilings : Nat.card (Tiling 2 2 2) = 20 :=
  (same_count 2 2 2 (by decide) (by decide)).trans macMahon.2

/-- Cancel the rational denominators once, then evaluate twenty products
of natural factorials in the kernel. -/
theorem exact_count : Nat.card (Tiling 20 20 20) =
    15903582500804731054469166508153509542504015776668691671980315420897593303913451678609559537356540537072433389911708414257469432313587968 := by
  rw [same_count _ _ _ (by decide) (by decide)]
  apply Nat.cast_injective (R := ℚ)
  rw [step2,step4,prod_div_distrib,div_eq_iff]
  · norm_cast
  · exact prod_ne_zero_iff.mpr fun k _ => by positivity

theorem digits :
    (Nat.card (Tiling 20 20 20) : ℚ) =
      (∏ i ∈ Icc 1 (20 : ℕ), ∏ j ∈ Icc 1 (20 : ℕ), ((i : ℚ) + j + 19) / (i + (j : ℚ) - 1)) ∧
    10 ^ 136 ≤ Nat.card (Tiling 20 20 20) ∧ Nat.card (Tiling 20 20 20) < 10 ^ 137 := by
  refine ⟨?_,?_⟩
  · rw [(count 20 20 20 (by decide) (by decide) (by decide)).2.2,product]
    refine prod_congr rfl fun i _ => prod_congr rfl fun j _ => ?_
    push_cast
    ring
  · rw [exact_count]
    decide

end

end Arche.Lessons.Astra.ClaimsDevCombLozengesTriangleNoOneArranged1.Enumeration
