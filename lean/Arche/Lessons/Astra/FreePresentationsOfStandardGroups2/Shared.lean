import Arche.Lessons.Astra.FreePresentationsOfStandardGroups1.Symmetric

namespace Arche.Lessons.Astra.FreePresentationsOfStandardGroups2.Shared
open Arche.Lessons.Astra.FreePresentationsOfStandardGroups1.Symmetric

def Low (m : ℕ) (w : List ℕ) : Prop := ∀ i ∈ w, i < m

def val (n : ℕ) (w : List ℕ) : W n := (w.map (s n)).prod

@[simp] lemma app (n : ℕ) (u v : List ℕ) : val n (u ++ v) = val n u * val n v := by
  simp [val]

@[simp] lemma cons (n i : ℕ) (u : List ℕ) : val n (i :: u) = s n i * val n u := rfl

@[simp] lemma nil (n : ℕ) : val n [] = 1 := rfl

lemma commute {m n : ℕ} {w : List ℕ} (h : Low m w) (hm : m+1 < n) :
    s n (m+1) * val n w = val n w * s n (m+1) := by
  induction w with
  | nil => simp
  | cons i w ih =>
    rw [cons,← mul_assoc,← far (show i+2 ≤ m+1 from by have := h i (by simp); omega) hm,
      mul_assoc,ih (fun j hj => h j (by simp [hj])),mul_assoc]

end Arche.Lessons.Astra.FreePresentationsOfStandardGroups2.Shared
