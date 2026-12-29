import Arche.Lessons.Astra.GrpSmallSimpleSmallGapsAlgebra2.Shared

/-! Step 5. The signed degrees, the class product equation and the order leave one possibility. -/

noncomputable section
namespace Arche.Lessons.Astra.GrpSmallSimpleSmallGapsAlgebra2.Numbers

open Set Function Subgroup
open Arche.Lessons.Astra Arche.Lessons.PGroups
open Arche.Lessons.Astra.GrpSmallSimpleSmallGapsAlgebra2 Arche.Lessons.Astra.GrpSmallSimpleSmallGapsAlgebra2.Shared


/-- The three constraints on each signed degree. -/
structure Allowed (N : ℕ) (e : ℤ) : Prop where
  residue : 4 ∣ e - 1
  nontrivial : e ≠ 1
  bound : e^2 ≤ (N : ℤ)

variable {N r : ℕ} {a b c : ℤ}

theorem split_sign (h : Allowed N a) : 5 ≤ a ∨ -a = 3 ∨ 7 ≤ -a := by
  obtain ⟨d,n,_⟩ := h
  omega

theorem two_positive (big : 32 ≤ N) (ha : 5 ≤ a) (hb : 5 ≤ b)
    (sum : a + b - c = -1)
    (eq : (N : ℝ) * (1 + 1/(a:ℝ) + 1/(b:ℝ) - 1/(c:ℝ)) = 32) : False := by
  have pa : (0:ℝ) < a := by exact_mod_cast (show 0 < a by omega)
  have pb : (0:ℝ) < b := by exact_mod_cast (show 0 < b by omega)
  have ac : (a:ℝ) < c := by exact_mod_cast (show a < c by omega)
  have gt := one_div_lt_one_div_of_lt pa ac
  have pos := one_div_pos.mpr pb
  have h : (1:ℝ) < 1 + 1/(a:ℝ) + 1/(b:ℝ) - 1/(c:ℝ) := by linarith
  have l : (32:ℝ) ≤ N := by exact_mod_cast big
  have := mul_lt_mul_of_pos_left h (show (0:ℝ) < N by linarith)
  linarith

theorem large (ord : N = 12*r) (odd : ¬2 ∣ r) (ha : a^2 ≤ (N : ℤ))
    (hb : 7 ≤ b) (bc : b ≤ c) (sum : a - b - c = -1)
    (eq : (N : ℝ) * (1 + 1/(a:ℝ) - 1/(b:ℝ) - 1/(c:ℝ)) = 32) : False := by
  have b7 : (7:ℝ) ≤ b := by exact_mod_cast hb
  have le : (b:ℝ) ≤ c := by exact_mod_cast bc
  have ba : (b:ℝ) < a := by exact_mod_cast (show b < a by omega)
  have bp : (0:ℝ) < b := by linarith
  have cp : (0:ℝ) < c := by linarith
  have low : (5:ℝ)/7 ≤ 1 + 1/(a:ℝ) - 1/(b:ℝ) - 1/(c:ℝ) := by
    linarith [one_div_le_one_div_of_le (by norm_num : (0:ℝ)<7) b7,
      one_div_le_one_div_of_le bp le, one_div_pos.mpr (bp.trans ba)]
  have up : 1 + 1/(a:ℝ) - 1/(b:ℝ) - 1/(c:ℝ) < 1 := by
    linarith [one_div_lt_one_div_of_lt bp ba,one_div_pos.mpr cp]
  have np : (0:ℝ) < N := by
    have : 0 < N := by omega
    positivity
  have l : (32:ℝ) < N := by linarith [mul_lt_mul_of_pos_left up np]
  have u : (N:ℝ) < 45 := by linarith [mul_le_mul_of_nonneg_left low np.le]
  have n : N = 36 := by
    have : 32 < N := by exact_mod_cast l
    have : N < 45 := by exact_mod_cast u
    omega
  have aa : 13 ≤ a := by omega
  rw [n] at ha
  norm_num at ha
  nlinarith


theorem mixed (ord : N = 12*r) (hc : 7 ≤ c)
    (eq : (N : ℝ) * (1 + 1/((c:ℝ)+2) - 1/3 - 1/(c:ℝ)) = 32) : False := by
  have pos : (7:ℝ) ≤ c := by exact_mod_cast hc
  have cp : (0:ℝ) < c := by linarith
  have cp' : (0:ℝ) < c+2 := by linarith
  have e : 1 + 1/((c:ℝ)+2) - 1/3 - 1/(c:ℝ) = 2/3 - 2/((c:ℝ)*(c+2)) := by
    field_simp
    ring
  rw [e] at eq
  have ge : (63:ℝ) ≤ (c:ℝ)*(c+2) := by nlinarith
  have low : (40:ℝ)/63 ≤ 2/3 - 2/((c:ℝ)*(c+2)) := by
    linarith [div_le_div_of_nonneg_left (by norm_num : (0:ℝ) ≤ 2) (by norm_num : (0:ℝ)<63) ge]
  have up : 2/3 - 2/((c:ℝ)*(c+2)) < 2/3 := by
    linarith [show (0:ℝ) < 2/((c:ℝ)*(c+2)) by positivity]
  have np : (0:ℝ) < N := by
    have ne : N ≠ 0 := by intro h; simp [h] at eq
    positivity
  have l : (48:ℝ) < N := by linarith [mul_lt_mul_of_pos_left up np]
  have u : (N:ℝ) < 51 := by linarith [mul_le_mul_of_nonneg_left low np.le]
  have : 48 < N := by exact_mod_cast l
  have : N < 51 := by exact_mod_cast u
  omega

theorem ordered (ord : N = 12*r) (odd : ¬2 ∣ r) (ha : a^2 ≤ (N : ℤ))
    (hb : b = 3 ∨ 7 ≤ b) (hc : c = 3 ∨ 7 ≤ c) (bc : b ≤ c) (sum : a - b - c = -1)
    (eq : (N : ℝ) * (1 + 1/(a:ℝ) - 1/(b:ℝ) - 1/(c:ℝ)) = 32) :
    N = 60 ∧ a = 5 ∧ b = 3 ∧ c = 3 := by
  rcases hb with rfl|b7
  · rcases hc with rfl|c7
    · have h : a = 5 := by omega
      subst a
      norm_num at eq
      have n : (N:ℝ) = 60 := by linarith
      exact ⟨by exact_mod_cast n,rfl,rfl,rfl⟩
    · have h : a = c+2 := by omega
      subst a
      exact (mixed ord c7 (by push_cast at eq; exact eq)).elim
  · exact (large ord odd ha b7 bc sum eq).elim

theorem one_positive (ord : N = 12*r) (odd : ¬2 ∣ r) (ha : Allowed N a)
    (hb : -b = 3 ∨ 7 ≤ -b) (hc : -c = 3 ∨ 7 ≤ -c) (sum : a + b + c = -1)
    (eq : (N : ℝ) * (1 + 1/(a:ℝ) + 1/(b:ℝ) + 1/(c:ℝ)) = 32) : N = 60 := by
  rcases le_total (-b) (-c) with bc|cb
  · exact (ordered ord odd ha.bound hb hc bc (by omega) (by
      push_cast; simp only [div_neg,sub_eq_add_neg,neg_neg]; exact eq)).1
  · exact (ordered ord odd ha.bound hc hb cb (by omega) (by
      push_cast; rw [div_neg,div_neg]
      convert eq using 2; ring)).1

theorem solve (ord : N = 12*r) (odd : ¬2 ∣ r) (gt : 1 < r)
    (ha : Allowed N a) (hb : Allowed N b) (hc : Allowed N c) (sum : a + b + c = -1)
    (eq : (N : ℝ) * (1 + 1/(a:ℝ) + 1/(b:ℝ) + 1/(c:ℝ)) = 32) : N = 60 := by
  have big : 32 ≤ N := by omega
  rcases split_sign ha with x|x <;> rcases split_sign hb with y|y <;>
    rcases split_sign hc with z|z
  · omega
  · exact (two_positive (c := -c) big x y (by omega) (by
      push_cast; rw [div_neg,sub_neg_eq_add]; exact eq)).elim
  · exact (two_positive (c := -b) big x z (by omega) (by
      push_cast; rw [div_neg,sub_neg_eq_add]; convert eq using 2; ring)).elim
  · exact one_positive ord odd ha y z sum eq
  · exact (two_positive (c := -a) big y z (by omega) (by
      push_cast; rw [div_neg,sub_neg_eq_add]; convert eq using 2; ring)).elim
  · exact one_positive ord odd hb x z (by omega) (by convert eq using 2; ring)
  · exact one_positive ord odd hc x y (by omega) (by convert eq using 2; ring)
  · omega

end Arche.Lessons.Astra.GrpSmallSimpleSmallGapsAlgebra2.Numbers
