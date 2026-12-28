import Mathlib

namespace Arche.Lessons.Astra.ClaimsRank1.Stones
open Matrix Finset

abbrev I := Fin 13

/-- Adding the all-ones row to each of the balance equations gives
the omitted stone plus twice the left pan. This matrix is the identity mod 2. -/
def table (s : I → Finset I) : Matrix I I ℤ :=
  1 + Matrix.of fun i j => if j ∈ s i then 2 else 0

def realTable (s : I → Finset I) := (Int.castRingHom ℝ).mapMatrix (table s)

lemma invertible_table (s : I → Finset I) : (realTable s).det ≠ 0 := by
  have eq : (Int.castRingHom (ZMod 2)).mapMatrix (table s) = 1 := by
    ext i j
    by_cases h : j ∈ s i <;> simp [table,Matrix.one_apply,h,show (2 : ZMod 2) = 0 by decide]
  have nz : (table s).det ≠ 0 := by
    intro h
    have e := (Int.castRingHom (ZMod 2)).map_det (table s)
    rw [eq,det_one,h,map_zero] at e
    exact zero_ne_one e
  rw [realTable,← RingHom.map_det]
  change ((table s).det : ℝ) ≠ 0
  exact_mod_cast nz

lemma row (s : I → Finset I) (x : I → ℝ) (i : I) :
    (realTable s *ᵥ x) i = x i + 2 * ∑ j ∈ s i, x j := by
  rw [realTable,table,map_add,map_one,add_mulVec,one_mulVec]
  simp [mulVec,dotProduct,ite_mul,Finset.mul_sum]

theorem certificate (x : I → ℝ)
    (h : ∀ i, ∃ s t : Finset I, Disjoint s t ∧ s ∪ t = univ.erase i ∧
       s.card = 6 ∧ t.card = 6 ∧ ∑ j ∈ s, x j = ∑ j ∈ t, x j) :
    ∀ i j, x i = x j := by
  choose s t hd he hs _ht hx using h
  let c := (∑ j, x j) / 13
  have eq : realTable s *ᵥ x = realTable s *ᵥ (fun _ => c) := by
    funext i
    have sum := add_sum_erase univ x (mem_univ i)
    rw [← he i,sum_union (hd i),← hx i] at sum
    rw [row,row,sum_const,hs i,nsmul_eq_mul]
    unfold c
    norm_num
    linarith
  have e := mulVec_injective_of_det_ne_zero (invertible_table s) eq
  exact fun i j => (congrFun e i).trans (congrFun e j).symm

end Arche.Lessons.Astra.ClaimsRank1.Stones
