import Mathlib
import Arche.Lessons.First.L2Nearest.Projection

namespace Arche.Lessons.Astra.ClaimsLinNearestProjection2.Recording

open Arche.Lessons.First.L2Nearest.Projection
open Submodule

abbrev V := EuclideanSpace ℝ (Fin 4)

noncomputable def v : V := !₂[6,0,-2,-4]
noncomputable def a : V := !₂[1,1,-1,-1]
noncomputable def b : V := !₂[1,-1,1,-1]
noncomputable def p : V := (3 : ℝ) • a + (2 : ℝ) • b

/-- A nearest point, with the strict comparison against all other candidates. -/
def Nearest (S : Set V) (q : V) : Prop :=
  q ∈ span ℝ S ∧ (∀ u ∈ span ℝ S, ‖v-q‖ ≤ ‖v-u‖) ∧
    ∀ u ∈ span ℝ S, ‖v-u‖ ≤ ‖v-q‖ → u = q

private lemma nearest_of_tests (S : Set V) (q : V) (hq : q ∈ span ℝ S)
    (test : ∀ u ∈ S, inner ℝ u (v-q) = 0) : Nearest S q := by
  refine ⟨hq,foot_nearest (v := v) hq ?_⟩
  have incl : span ℝ S ≤ LinearMap.ker (innerₗ V (v-q)) := by
    apply Submodule.span_le.mpr
    intro u hu
    change inner ℝ (v-q) u = 0
    rw [real_inner_comm,test u hu]
  intro u hu
  exact inner_eq_zero_symm.mp (show inner ℝ (v-q) u = 0 from incl hu)

/-- The recording, its two measured components, and what happens if a third
perpendicular pattern is added. -/
theorem certificate :
    inner ℝ a v = 12 ∧ inner ℝ b v = 8 ∧ inner ℝ a a = 4 ∧ inner ℝ b b = 4 ∧
    inner ℝ a b = 0 ∧ p = !₂[5,1,-1,-5] ∧ v-p = !₂[1,-1,-1,1] ∧
    inner ℝ a (v-p) = 0 ∧ inner ℝ b (v-p) = 0 ∧
    ‖v‖^2 = 56 ∧ ‖p‖^2 = 52 ∧ ‖v-p‖^2 = 4 ∧ ‖v‖^2 = ‖p‖^2 + ‖v-p‖^2 ∧
    Nearest {a,b} p ∧
    ∀ c : V, c ≠ 0 → inner ℝ a c = 0 → inner ℝ b c = 0 →
      Nearest {a,b,c} (p + (inner ℝ c (v-p) / inner ℝ c c) • c) := by
  have hp : p = !₂[5,1,-1,-5] := by
    ext i
    fin_cases i <;> norm_num [p,a,b]
  have hr : v-p = !₂[1,-1,-1,1] := by
    rw [hp]
    ext i
    fin_cases i <;> norm_num [v]
  have ha : inner ℝ a (v-p) = 0 := by
    rw [hr]
    norm_num [a,EuclideanSpace.inner_eq_star_dotProduct,dotProduct,Fin.sum_univ_succ]
  have hb : inner ℝ b (v-p) = 0 := by
    rw [hr]
    norm_num [b,EuclideanSpace.inner_eq_star_dotProduct,dotProduct,Fin.sum_univ_succ]
  have mem (S : Set V) (ha' : a ∈ S) (hb' : b ∈ S) : p ∈ span ℝ S :=
    (span ℝ S).add_mem ((span ℝ S).smul_mem _ (subset_span ha'))
      ((span ℝ S).smul_mem _ (subset_span hb'))
  refine ⟨?_,?_,?_,?_,?_,hp,hr,ha,hb,?_,?_,?_,?_,?_,?_⟩
  case' refine_10 =>
    apply nearest_of_tests _ _ (mem _ (by simp) (by simp))
    simp [ha,hb]
  case' refine_11 =>
    intro c hc hac hbc
    let t := inner ℝ c (v-p) / inner ℝ c c
    let S : Set V := {a,b,c}
    refine nearest_of_tests S (p + t • c) ((span ℝ S).add_mem
      (mem _ (by simp [S]) (by simp [S])) ((span ℝ S).smul_mem _ (subset_span (by simp [S])))) ?_
    have hcc : inner ℝ c c ≠ 0 := fun h => hc (inner_self_eq_zero.mp h)
    intro u hu
    rw [← sub_sub, inner_sub_right, real_inner_smul_right]
    rcases hu with rfl | rfl | rfl
    · simp [ha,hac]
    · simp [hb,hbc]
    · simp only [t,div_mul_cancel₀ _ hcc,sub_self]
  all_goals
    simp only [← real_inner_self_eq_norm_sq,EuclideanSpace.inner_eq_star_dotProduct]
    norm_num [a,b,v,p,dotProduct,Fin.sum_univ_succ]

end Arche.Lessons.Astra.ClaimsLinNearestProjection2.Recording
