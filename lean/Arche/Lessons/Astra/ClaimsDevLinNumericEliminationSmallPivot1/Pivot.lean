import Mathlib
import Arche.Lessons.Next.C4Numeric.SmallPivot


namespace Arche.Lessons.Astra.ClaimsDevLinNumericEliminationSmallPivot1.Pivot

open Arche.Lessons.Next.C4Numeric.Digits Arche.Lessons.Next.C4Numeric.SmallPivot

lemma uniqueOfMem {x : ℝ} (h : x ∈ Fl 10 3) : ∃! y, Nearest 10 3 x y :=
  ⟨x, (nearest_self h x).mpr rfl, fun y => (nearest_self h y).mp⟩

lemma large (x : ℝ) (lo : -9999 ≤ x) (hi : x ≤ -9998) : ∃! y, Nearest 10 3 x y := by
  obtain ⟨y,hy⟩ := exists_nearest (by norm_num : 2 ≤ 10) (by norm_num : 1 ≤ 3) x
  have H := round_large (x := -x) (by linarith) (by linarith)
  exact ⟨y,hy,fun z hz => neg_injective ((H _).mp hz.neg |>.trans ((H _).mp hy.neg).symm)⟩

lemma small (x : ℝ) (lo : 0.9998 ≤ x) (hi : x ≤ 0.9999) : ∃! y, Nearest 10 3 x y :=
  ⟨1, (round_one lo hi _).mpr rfl, fun y => (round_one lo hi y).mp⟩

theorem m1 :
    (∀ x y : ℝ, (0.0001*x+y = 1 ∧ x+y = 2) ↔ x = 10000/9999 ∧ y = 9998/9999) ∧
    (∀ rd, IsRounding 10 3 rd →
      solve rd 0.0001 1 1 1 1 2 = ⟨10000,-10000,-10000,1,0⟩ ∧
      solve rd 1 1 0.0001 1 2 1 = ⟨0.0001,1,1,1,1⟩) ∧
    (∀ x ∈ ([10000,-9999,-9998,1,0,0.0001,0.0002,0.9999,0.9998] : List ℝ),
      ∃! y, Nearest 10 3 x y) := by
  refine ⟨exact_answer, fun _ h => ⟨as_it_stands h, exchanged h⟩, ?_⟩
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact uniqueOfMem (mem3 100 2 (by decide) (by decide) (by norm_num))
  · exact large _ (by norm_num) (by norm_num)
  · exact large _ (by norm_num) (by norm_num)
  · exact uniqueOfMem (mem3 100 (-2) (by decide) (by decide) (by norm_num))
  · exact uniqueOfMem (Or.inl rfl)
  · exact uniqueOfMem (mem3 100 (-6) (by decide) (by decide) (by norm_num))
  · exact uniqueOfMem (mem3 200 (-6) (by decide) (by decide) (by norm_num))
  · exact small _ (by norm_num) (by norm_num)
  · exact small _ (by norm_num) (by norm_num)

theorem m2 (rd : ℝ → ℝ) (h : IsRounding 10 3 rd) :
    rd (rd (1000+4)+4) = 1000 ∧ rd (1000+rd (4+4)) = 1010 := by
  have l : rd (1000+4) = 1000 :=
    (near3 100 1 (mem3 100 1 (by decide) (by decide) (by norm_num)) (by norm_num)
      (by decide) (by norm_num) (by norm_num) _).mp (h _)
  have r : rd (4+4) = 4+4 := h.fix (mem3 800 (-2) (by decide) (by decide) (by norm_num))
  rw [l,r,l]
  exact ⟨rfl,(near3 101 1 (mem3 101 1 (by decide) (by decide) (by norm_num)) (by norm_num)
    (by decide) (by norm_num) (by norm_num) _).mp (h _)⟩

end Arche.Lessons.Astra.ClaimsDevLinNumericEliminationSmallPivot1.Pivot
