import Arche.Lessons.Astra.ClaimsDevAnaGridReachNewsTooLate1.Rows
namespace Arche.Lessons.Astra.ClaimsDevAnaGridReachNewsTooLate1.Checks
open Shared Rows Evolve

set_option maxRecDepth 8192
set_option maxHeartbeats 8000000

def Bracket (n : ℕ) (both : Bool) (a b : ℤ) : Prop :=
    (∀ j, 200*(|approx Cos.c n both n j - 4^n * initial Cos.c n (j - (↑(n/2 : ℕ) : ℤ))| +
      (6^n + 4^n)) < b * (D * 4^n)) ∧
    ∃ j, a * (D * 4^n) < 200*(|approx Cos.c n both n j -
      4^n * initial Cos.c n (j - (↑(n/2 : ℕ) : ℤ))| - (6^n + 4^n))

lemma test0 : Bracket 10 false 53 55 := by
  refine ⟨Rows.global _ _ _ (by decide +kernel) (by decide +kernel),offset 10 19,?_⟩
  rw [eq_delta]
  decide +kernel

lemma test1 : Bracket 10 true 109 111 := by
  refine ⟨Rows.global _ _ _ (by decide +kernel) (by decide +kernel),offset 10 18,?_⟩
  rw [eq_delta]
  decide +kernel

lemma test2 : Bracket 20 false 31 33 := by
  refine ⟨Rows.global _ _ _ (by decide +kernel) (by decide +kernel),offset 20 38,?_⟩
  rw [eq_delta]
  decide +kernel

lemma test3 : Bracket 20 true 51 53 := by
  refine ⟨Rows.global _ _ _ (by decide +kernel) (by decide +kernel),offset 20 38,?_⟩
  rw [eq_delta]
  decide +kernel

lemma test4 : Bracket 40 false 17 19 := by
  refine ⟨Rows.global _ _ _ (by decide +kernel) (by decide +kernel),offset 40 76,?_⟩
  rw [eq_delta]
  decide +kernel

lemma test5 : Bracket 40 true 41 43 := by
  refine ⟨Rows.global _ _ _ (by decide +kernel) (by decide +kernel),offset 40 77,?_⟩
  rw [eq_delta]
  decide +kernel

lemma test6 : Bracket 80 false 9 11 := by
  refine ⟨Rows.global _ _ _ (by decide +kernel) (by decide +kernel),offset 80 152,?_⟩
  rw [eq_delta]
  decide +kernel

lemma test7 : Bracket 80 true 250 270 := by
  refine ⟨Rows.global _ _ _ (by decide +kernel) (by decide +kernel),offset 80 153,?_⟩
  rw [eq_delta]
  decide +kernel

lemma test8 : Bracket 160 false 3 5 := by
  refine ⟨Rows.global _ _ _ (by decide +kernel) (by decide +kernel),offset 160 304,?_⟩
  rw [eq_delta]
  decide +kernel

lemma test9 : Bracket 160 true 330000 350000 := by
  refine ⟨Rows.global _ _ _ (by decide +kernel) (by decide +kernel),offset 160 292,?_⟩
  rw [eq_delta]
  decide +kernel

