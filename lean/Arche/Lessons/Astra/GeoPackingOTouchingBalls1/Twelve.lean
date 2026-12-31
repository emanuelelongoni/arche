import Arche.Lessons.Astra.GeoPackingOTouchingBalls1.Space
import Arche.Lessons.Astra.GeoPackingOTouchingBalls1.Pole
import Arche.Lessons.Packing.PositivePolynomials

set_option autoImplicit false
namespace Arche.Lessons.Astra.GeoPackingOTouchingBalls1.Twelve
noncomputable section

open Arche.Lessons.Approximation.Legendre
open Arche.Lessons.Packing.PositivePolynomials
open Arche.Lessons.Pde.MeanValue (E)
open scoped RealInnerProductSpace
open Space Finset

lemma far {ι : Type*} [Fintype ι] (p : E 3) (y : ι → E 3) (hp : ‖p‖ = 1)
    (hy : ∀ i, ‖y i‖ = 1) (sep : ∀ i j, i ≠ j → ⟪y i, y j⟫ ≤ 1 / 2)
    (strict : ∀ i, 1 / Real.sqrt 2 < ⟪p, y i⟫) :
    ∑ i, F (-⟪p, y i⟫) < 270 := by
  have small := Pole.few p y hp hy sep (by simp [E]) strict
  have near (i) := (strict i).le
  have h (i) := F_left (near i) ((real_inner_le_norm p (y i)).trans (by simp [hp, hy]))
  rcases Nat.eq_zero_or_pos (Fintype.card ι) with e | pos
  · have := Fintype.card_eq_zero_iff.mp e
    norm_num
  have := Fintype.card_pos_iff.mp pos
  rcases (show Fintype.card ι = 1 ∨ Fintype.card ι = 2 ∨ Fintype.card ι = 3 by omega) with e|e|e
  · have lt := sum_lt_sum_of_nonempty univ_nonempty (fun i _ => (h i).1)
    simpa [e] using lt
  · have b := Pole.pair p y hp hy sep near e q₂ 1950 (-2225) 599
      (fun x => by unfold q₂; ring) (by norm_num)
    exact lt_trans (sum_lt_sum_of_nonempty univ_nonempty (fun i _ => (h i).2.1))
      (lt_of_le_of_lt b (max_lt (max_lt pairs.1 pairs.2.1) pairs.2.2))
  · have b := Pole.triple p y hp hy sep near e q₃ 1400 (-1325) 238
      (fun x => by unfold q₃; ring) (by norm_num)
    exact lt_trans (sum_lt_sum_of_nonempty univ_nonempty (fun i _ => (h i).2.2))
      (lt_of_le_of_lt b (max_lt (max_lt triples.1 triples.2.1) triples.2.2))

lemma angles {N : ℕ} (x : Fin N → E 3) (hx : ∀ i, ‖x i‖ = 1)
    (sep : ∀ i j, i ≠ j → ⟪x i, x j⟫ ≤ 1 / 2) : N ≤ 12 := by
  classical
  by_cases hn : N = 0
  · omega
  have : NeZero N := ⟨hn⟩
  have row (i : Fin N) : ∑ j, F ⟪x i, x j⟫ < 1365 := by
    let s := univ.erase i
    let a := fun j => 1 / Real.sqrt 2 < ⟪-x i, x j⟫
    let t := s.filter a
    have low : (∑ j ∈ s.filter (fun j => ¬a j), F ⟪x i, x j⟫) ≤ 0 := by
      refine sum_nonpos fun j hj => ?_
      obtain ⟨hj, h⟩ := mem_filter.mp hj
      have hh := le_of_not_gt h
      rw [inner_neg_left] at hh
      exact (F_neg (by linarith : -(1 / Real.sqrt 2) ≤ ⟪x i, x j⟫)
        (sep _ _ (ne_of_mem_erase hj).symm)).le
    have hi : ∑ j ∈ t, F ⟪x i, x j⟫ < 270 := by
      have b := far (-x i) (fun j : ↥t => x j) (by simp [hx]) (fun j => hx _)
        (fun j k h => sep _ _ (fun e => h (Subtype.ext e))) (fun j => (mem_filter.mp j.2).2)
      simpa only [inner_neg_left, neg_neg, ← sum_attach t, attach_eq_univ] using b
    rw [← add_sum_erase _ _ (mem_univ i), real_inner_self_eq_norm_sq, hx, one_pow, F_one]
    rw [← sum_filter_add_sum_filter_not s a]
    unfold t at hi
    linarith
  have up := sum_lt_sum_of_nonempty univ_nonempty (fun i _ => row i)
  simp only [F, sum_add_distrib, ← mul_sum, sum_const, card_univ, Fintype.card_fin,
    nsmul_eq_mul] at up
  have pos (k : ℕ) := positive (n := 3) le_rfl (Shared.isP k) x hx
  by_contra h
  have : (13 : ℝ) ≤ N := by exact_mod_cast (show 13 ≤ N by omega)
  nlinarith only [up, pos 1, pos 2, pos 3, pos 4, pos 9, this]

private def codes : Fin 12 → Fin 3 → ℤ :=
  ![![1,1,0], ![1,-1,0], ![-1,1,0], ![-1,-1,0],
    ![1,0,1], ![1,0,-1], ![-1,0,1], ![-1,0,-1],
    ![0,1,1], ![0,1,-1], ![0,-1,1], ![0,-1,-1]]

def points (i : Fin 12) : E 3 :=
  (1 / Real.sqrt 2 : ℝ) • WithLp.toLp 2 (fun j => (codes i j : ℝ))

private lemma dot (i j : Fin 12) :
    ⟪points i, points j⟫ = ((codes i ⬝ᵥ codes j : ℤ) : ℝ) / 2 := by
  rw [points, points, real_inner_smul_left, real_inner_smul_right,
    EuclideanSpace.inner_eq_star_dotProduct, ← mul_assoc, ← sq, div_pow,
    Real.sq_sqrt (by norm_num)]
  simp [dotProduct, mul_comm, div_eq_mul_inv]

lemma example12 : (∀ i, ‖points i‖ = 1) ∧
    ∀ i j, i ≠ j → ⟪points i, points j⟫ ≤ 1 / 2 := by
  have check : ∀ i j, codes i ⬝ᵥ codes j ≤ if i = j then 2 else 1 := by decide
  have eq : ∀ i, codes i ⬝ᵥ codes i = 2 := by decide
  constructor
  · intro i
    have := dot i i
    rw [real_inner_self_eq_norm_sq, eq] at this
    norm_num at this
    rcases this with ok | bad
    · exact ok
    · linarith [norm_nonneg (points i)]
  · intro i j h
    have le := check i j
    rw [ite_eq_right h] at le
    rw [dot]
    exact div_le_div_of_nonneg_right (by exact_mod_cast le) (by norm_num)

open Shared

theorem certificate :
    (∀ a C, Touching a C → C.Finite ∧ C.ncard ≤ 12) ∧
    (∀ a, ∃ C, Touching a C ∧ C.ncard = 12) ∧
    (∀ {n : ℕ} (x : Fin n → E 3), Code x → n ≤ 12) ∧
    (∃ x : Fin 12 → E 3, Code x) := by
  have bound {n : ℕ} (x : Fin n → E 3) (h : Code x) := angles x h.1 h.2
  exact ⟨transfer bound, attain points example12, bound, points, example12⟩

end
end Arche.Lessons.Astra.GeoPackingOTouchingBalls1.Twelve
