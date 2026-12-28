import Arche.Lessons.Next.N9Lost.Clock

set_option autoImplicit false
namespace Arche.Lessons.Astra.ClaimsDevModLostSolutionsFourOnTheCircle2.Lifts
noncomputable section

open Arche.Lessons.Next.N9Lost.Clock

def row (n : ℕ) (x : ℚ) (m : ℤ) := (n : ℚ)*x = m ∧ n • cls x = 0

lemma checkRow {n : ℕ} {x : ℚ} {m : ℤ} (h : (n : ℚ)*x = m) : row n x m := by
  refine ⟨h,?_⟩
  rw [← map_nsmul,nsmul_eq_mul,cls_zero]
  exact ⟨m,h.symm⟩

theorem miss : row 8 (1/4) 2 ∧ row 8 (7/4) 14 ∧ row 6 0 0 ∧ row 3 (-1/3) (-1) ∧
    cls (7/4) = cls (3/4) ∧ cls (1/4) ≠ cls (7/4) := by
  refine ⟨checkRow (by norm_num),checkRow (by norm_num),checkRow (by norm_num),
    checkRow (by norm_num),(cls_eq _ _).mpr ⟨1,by norm_num⟩,?_⟩
  rw [ne_eq,cls_eq]
  rintro ⟨k,h⟩
  have : 2*k = (-3 : ℤ) := by exact_mod_cast (show 2*(k : ℚ) = -3 by linarith)
  omega

def occurs (e : ℚ) := ∃ x : ℚ, cls x = cls (1/3) ∧ 6*x = e

theorem lifts : (∀ e : ℚ, occurs e ↔ ∃ k : ℤ, e = 2 + 6*(k : ℚ)) ∧
    occurs 2 ∧ occurs 8 ∧ ¬ occurs 0 := by
  have eq (e : ℚ) : occurs e ↔ ∃ k : ℤ, e = 2 + 6*(k : ℚ) := by
    constructor
    · rintro ⟨x,h,rfl⟩
      obtain ⟨k,rfl⟩ := (cls_eq _ _).mp h
      exact ⟨k,by ring⟩
    · rintro ⟨k,rfl⟩
      exact ⟨1/3+k,(cls_eq _ _).mpr ⟨k,rfl⟩,by ring⟩
  refine ⟨eq,(eq _).mpr ⟨0,by norm_num⟩,(eq _).mpr ⟨1,by norm_num⟩,?_⟩
  rw [eq]
  rintro ⟨k,h⟩
  have : 0 = 2 + 6*k := by exact_mod_cast h
  omega

end
end Arche.Lessons.Astra.ClaimsDevModLostSolutionsFourOnTheCircle2.Lifts
