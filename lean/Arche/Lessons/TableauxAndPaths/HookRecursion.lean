import Mathlib

namespace Arche.Lessons.TableauxAndPaths.HookRecursion

open Finset
-- w boxes in the current row, d rows below it (including padding).
-- L j counts boxes in lower row j, H c counts lower rows reaching column c.
def hook (w : ℕ) (H : ℕ → ℕ) (c : ℕ) := w-c + H c
def gap (w : ℕ) (L : ℕ → ℕ) (j : ℕ) := w-L j+j+1

/-- comb.tableaux.hook.proof-by-a-recursion. Row factorization by partitioning the factorial into hooks and gaps. -/
theorem certificate (w d : ℕ) (L H : ℕ → ℕ)
    (width : ∀ j < d, L j ≤ w) (height : ∀ c < w, H c ≤ d)
    (rows : Antitone L) (cols : Antitone H)
    (incidence : ∀ j < d, ∀ c < w, j < H c ↔ c < L j) :
    (∏ c ∈ range w, hook w H c) * (∏ j ∈ range d, gap w L j) =
      (w+d).factorial := by
  have hi : Set.InjOn (hook w H) ↑(range w) := by
    intro a ha b hb eq
    simp only [mem_coe, mem_range] at ha hb
    unfold hook at eq
    rcases le_total a b with h|h
    · have := cols h; omega
    · have := cols h; omega
  have gi : Set.InjOn (gap w L) ↑(range d) := by
    intro a ha b hb eq
    simp only [mem_coe, mem_range] at ha hb
    unfold gap at eq
    rcases le_total a b with h|h
    · have := rows h; omega
    · have := rows h; omega
  let A := (range w).image (hook w H)
  let B := (range d).image (gap w L)
  have dis : Disjoint A B := by
    rw [disjoint_left]
    intro x hx hy
    obtain ⟨c,hc,rfl⟩ := mem_image.mp hx
    obtain ⟨j,hj,e⟩ := mem_image.mp hy
    have hc' := mem_range.mp hc
    have hj' := mem_range.mp hj
    have := incidence j hj' c hc'
    have := width j hj'
    unfold hook gap at e
    omega
  have full : A ∪ B = Icc 1 (w+d) := by
    apply eq_of_subset_of_card_le
    · intro x hx
      rw [mem_Icc]
      rcases mem_union.mp hx with ha|hb
      · obtain ⟨c,hc,rfl⟩ := mem_image.mp ha
        have h := mem_range.mp hc
        have := height c h
        unfold hook
        omega
      · obtain ⟨j,hj,rfl⟩ := mem_image.mp hb
        have := mem_range.mp hj
        unfold gap
        omega
    · rw [card_union_of_disjoint dis, Nat.card_Icc, card_image_of_injOn hi,
        card_image_of_injOn gi, card_range, card_range]
      omega
  have facts (n : ℕ) : ∏ i ∈ Icc 1 n, i = n.factorial := by
    induction n with
    | zero => simp
    | succ n ih =>
      have ins : Icc 1 (n+1) = insert (n+1) (Icc 1 n) := by
        ext x
        simp only [mem_insert, mem_Icc]
        omega
      rw [ins, prod_insert (by simp), ih, Nat.factorial_succ]
  rw [← facts, ← full, prod_union dis, prod_image hi, prod_image gi]

end Arche.Lessons.TableauxAndPaths.HookRecursion
