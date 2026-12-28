import Arche.Lessons.Astra.ClaimsDevAnaGridReachNewsTooLate1.Checks
import Arche.Lessons.Astra.ClaimsDevAnaGridReachNewsTooLate1.Accuracy

namespace Arche.Lessons.Astra.ClaimsDevAnaGridReachNewsTooLate1.Table
open Shared Evolve Checks

def Rounded (n : ℕ) (both : Bool) (value tol : ℝ) : Prop :=
  ∃ m, IsGreatest (Set.range (error n both)) m ∧ |m - value| < tol

lemma rounded (n : ℕ) (hn : casesN n) (both : Bool) (a b : ℤ) (h : Bracket n both a b)
    (value tol : ℝ) (ha : value - tol = (a:ℝ)/200) (hb : value + tol = (b:ℝ)/200) :
    Rounded n both value tol := by
  obtain ⟨m,e,u,v⟩ := Accuracy.accurate Cos.c Cos.bound n hn both a b h.1 h.2
  exact ⟨m,e,abs_lt.mpr ⟨by linarith,by linarith⟩⟩

theorem certificate :
    Rounded 10 false 0.27 0.005 ∧
    Rounded 10 true 0.55 0.005 ∧
    Rounded 20 false 0.16 0.005 ∧
    Rounded 20 true 0.26 0.005 ∧
    Rounded 40 false 0.09 0.005 ∧
    Rounded 40 true 0.21 0.005 ∧
    Rounded 80 false 0.05 0.005 ∧
    Rounded 80 true 1.3 0.05 ∧
    Rounded 160 false 0.02 0.005 ∧
    Rounded 160 true 1700 50 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact rounded 10 (by unfold casesN; omega) _ _ _ test0 _ _ (by norm_num) (by norm_num)
  · exact rounded 10 (by unfold casesN; omega) _ _ _ test1 _ _ (by norm_num) (by norm_num)
  · exact rounded 20 (by unfold casesN; omega) _ _ _ test2 _ _ (by norm_num) (by norm_num)
  · exact rounded 20 (by unfold casesN; omega) _ _ _ test3 _ _ (by norm_num) (by norm_num)
  · exact rounded 40 (by unfold casesN; omega) _ _ _ test4 _ _ (by norm_num) (by norm_num)
  · exact rounded 40 (by unfold casesN; omega) _ _ _ test5 _ _ (by norm_num) (by norm_num)
  · exact rounded 80 (by unfold casesN; omega) _ _ _ test6 _ _ (by norm_num) (by norm_num)
  · exact rounded 80 (by unfold casesN; omega) _ _ _ test7 _ _ (by norm_num) (by norm_num)
  · exact rounded 160 (by unfold casesN; omega) _ _ _ test8 _ _ (by norm_num) (by norm_num)
  · exact rounded 160 (by unfold casesN; omega) _ _ _ test9 _ _ (by norm_num) (by norm_num)

end Arche.Lessons.Astra.ClaimsDevAnaGridReachNewsTooLate1.Table
