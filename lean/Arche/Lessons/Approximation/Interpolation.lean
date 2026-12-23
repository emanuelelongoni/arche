import Mathlib

open Polynomial Set
namespace Arche.Lessons.Approximation.Interpolation

/-- Consecutive zeros give distinct interior zeros of the next derivative. -/
lemma roll {a b : ℝ} (g : ℕ → ℝ → ℝ) (m k : ℕ)
    (hd : ∀ j < m, ∀ t ∈ Icc a b, HasDerivWithinAt (g (k+j)) (g (k+j+1) t) (Icc a b) t)
    (z : Fin (m+1) → ℝ) (hz : StrictMono z)
    (h : ∀ i, z i ∈ Icc a b ∧ g k (z i) = 0) :
    ∃ t ∈ Icc a b, g (k+m) t = 0 := by
  induction m generalizing k with
  | zero => exact ⟨z 0, h 0⟩
  | succ m ih =>
    have d := hd 0 (by omega)
    simp only [Nat.add_zero] at d
    have step (i : Fin (m+1)) :
        ∃ t ∈ Ioo (z i.castSucc) (z i.succ), g (k+1) t = 0 := by
      have sub := Icc_subset_Icc (h i.castSucc).1.1 (h i.succ).1.2
      apply exists_hasDerivAt_eq_zero (hz (show i.castSucc < i.succ from Fin.castSucc_lt_succ))
        (fun t ht => (d t (sub ht)).continuousWithinAt.mono sub)
        ((h _).2.trans (h _).2.symm)
      intro t ht
      exact (d t (sub (Ioo_subset_Icc_self ht))).hasDerivAt
        (Icc_mem_nhds ((h _).1.1.trans_lt ht.1) (ht.2.trans_le (h _).1.2))
    choose y hy ey using step
    rw [show k + (m+1) = k+1+m by omega]
    refine ih (k+1) ?_ y ?_ ?_
    · intro j hj
      rw [show k+1+j = k+(j+1) by omega]
      exact hd (j+1) (by omega)
    · intro i j hij
      exact (hy i).2.trans_le ((hz.monotone (show i.succ ≤ j.castSucc by exact hij)).trans
        (hy j).1.le)
    · intro i
      exact ⟨⟨(h _).1.1.trans (hy i).1.le, (hy i).2.le.trans (h _).1.2⟩, ey i⟩

/-- ana.approx.interpolation.proof. F lists the successive interval derivatives. -/
theorem remainder {a b : ℝ} (n : ℕ) (s : Finset ℝ) (hs : s.card = n+1)
    (hi : ∀ t ∈ s, t ∈ Icc a b) (F : ℕ → ℝ → ℝ)
    (hd : ∀ j < n+1, ∀ t ∈ Icc a b, HasDerivWithinAt (F j) (F (j+1) t) (Icc a b) t)
    (p : ℝ[X]) (hp : p.natDegree ≤ n) (he : ∀ t ∈ s, p.eval t = F 0 t)
    (x : ℝ) (hx : x ∈ Icc a b) :
    ∃ t ∈ Icc a b, F 0 x - p.eval x =
      F (n+1) t / (n+1).factorial * ∏ u ∈ s, (x-u) := by
  classical
  let w : ℝ[X] := ∏ u ∈ s, (X - C u)
  have ew (t : ℝ) : w.eval t = ∏ u ∈ s, (t-u) := by simp [w, eval_prod]
  have zero (t) (ht : t ∈ s) : w.eval t = 0 := by
    rw [ew]; exact Finset.prod_eq_zero ht (sub_self t)
  by_cases h : x ∈ s
  · exact ⟨x, hx, by rw [he x h, ← ew, zero x h, mul_zero, sub_self]⟩
  have nz : w.eval x ≠ 0 := by
    rw [ew]
    exact Finset.prod_ne_zero_iff.mpr fun u hu => sub_ne_zero.mpr (by rintro rfl; contradiction)
  let c := (F 0 x - p.eval x) / w.eval x
  have ec : c * w.eval x = F 0 x - p.eval x := div_mul_cancel₀ _ nz
  let g := fun j t => F j t - (derivative^[j] p).eval t - c * (derivative^[j] w).eval t
  have card : (insert x s).card = n+1+1 := by rw [Finset.card_insert_of_notMem h, hs]
  obtain ⟨t, ht, et⟩ := roll g (n+1) 0 (by
    intro j hj u hu
    simp only [g, Nat.zero_add, Function.iterate_succ_apply']
    exact ((hd j hj u hu).sub ((derivative^[j] p).hasDerivAt u).hasDerivWithinAt).sub
      (((derivative^[j] w).hasDerivAt u).hasDerivWithinAt.const_mul c))
    _ ((insert x s).orderEmbOfFin card).strictMono (by
      intro i
      generalize hy : (insert x s).orderEmbOfFin card i = y
      have mem := (insert x s).orderEmbOfFin_mem card i
      rw [hy] at mem
      rcases Finset.mem_insert.mp mem with rfl | m
      · exact ⟨hx, by simp [g, ec]⟩
      · exact ⟨hi _ m, by simp [g, zero _ m, he _ m]⟩)
  have dw : derivative^[n+1] w = ((n+1).factorial : ℝ[X]) := by
    unfold w
    rw [iterate_derivative_prod_X_sub_C hs.ge, hs, Nat.sub_self]
    simp
  simp only [g, Nat.zero_add, iterate_derivative_eq_zero (Nat.lt_succ_of_le hp),
    eval_zero, sub_zero, dw, eval_natCast] at et
  refine ⟨t, ht, ?_⟩
  rw [← ew, ← ec, sub_eq_zero.mp et, mul_div_cancel_right₀ _ (by positivity)]

end Arche.Lessons.Approximation.Interpolation
