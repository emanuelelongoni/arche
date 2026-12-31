import Arche.Lessons.Fractals.SelfSimilar
import Mathlib
namespace Arche.Lessons.Astra.ClaimsDevAnaFractalsMeasureTwoCopies3.Gaps

open Metric MeasureTheory Set Arche.Lessons.Fractals.SelfSimilar

theorem certificate {n : ℕ} (r b : Fin (n+2) → ℝ) (g : ℝ)
    (hr : ∀ i, 0 < r i) (hc : ∀ i, r i < 1)
    (first : b 0 = 0) (last : b (Fin.last (n+1)) = 1 - r (Fin.last (n+1)))
    (lo : ∀ i, 0 ≤ b i) (hi : ∀ i, b i + r i ≤ 1)
    (gap : ∀ i : Fin (n+1), b i.succ - (b i.castSucc + r i.castSucc) = g)
    (K : Set ℝ) (cl : IsClosed K) (bd : Bornology.IsBounded K) (ne : K.Nonempty)
    (fixK : K = ⋃ i, (fun x : ℝ => r i * x + b i) '' K) :
    (∃! s : ℝ, ∑ i, r i ^ s = 1) ∧
    (∀ s : ℝ, ∑ i, r i ^ s = 1 →
      ((∑ i, r i) ≤ 1 → dimH K = ENNReal.ofReal s) ∧
      ((∑ i, r i) < 1 → s < 1 ∧ ∀ i, r i < r i ^ s)) ∧
    (1 ≤ (∑ i, r i) → K = Icc 0 1) := by
  have total : (∑ i, r i) + ((n+1 : ℕ) : ℝ) * g = 1 := by
    have h := Finset.sum_congr (s₁ := Finset.univ) rfl (fun i _ => gap i)
    rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h
    rw [Fin.sum_univ_castSucc]
    linarith [Fin.sum_univ_castSucc b, Fin.sum_univ_succ b]
  have pos : (0 : ℝ) < ((n+1 : ℕ) : ℝ) := by positivity
  let S := fun i (x : ℝ) => r i * x + b i
  have sim : ∀ i x y, dist (S i x) (S i y) = r i * dist x y := by
    intro i x y
    simp only [S, Real.dist_eq, add_sub_add_right_eq_sub, ← mul_sub, abs_mul, abs_of_pos (hr i)]
  have comp := (Metric.isCompact_iff_isClosed_bounded.mpr ⟨cl,bd⟩)
  have inside (i) : MapsTo (S i) (Ioo 0 1) (Ioo 0 1) := by
    rintro x ⟨a,c⟩
    constructor <;> dsimp [S] <;> linarith [mul_pos (hr i) a,lo i,mul_lt_mul_of_pos_left c (hr i),hi i]
  refine ⟨exponent hr hc, fun s eq => ⟨?_,?_⟩,?_⟩
  · intro small
    have gp : 0 ≤ g := by
      by_contra! ng
      linarith [mul_neg_of_pos_of_neg pos ng]
    have mono : Monotone b := Fin.monotone_iff_le_succ.mpr fun i => by
      linarith [gap i, hr i.castSucc]
    have sep (i j) (ij : i < j) : Disjoint (S i '' Ioo 0 1) (S j '' Ioo 0 1) := by
      let k : Fin (n+1) := ⟨i.val, by omega⟩
      have ik : k.castSucc = i := Fin.ext rfl
      have h := gap k
      rw [ik] at h
      have le := mono (show k.succ ≤ j by exact ij)
      rw [Set.disjoint_left]
      rintro _ ⟨x,hx,rfl⟩ ⟨y,hy,e⟩
      dsimp [S] at e
      linarith [mul_lt_mul_of_pos_left hx.2 (hr i), mul_pos (hr j) hy.1]
    have dis : ∀ i j, i ≠ j → Disjoint (S i '' Ioo 0 1) (S j '' Ioo 0 1) :=
      fun i j h => (lt_or_gt_of_ne h).elim (sep i j) (fun l => (sep j i l).symm)
    exact ((selfSimilar hr hc sim _ isOpen_Ioo (nonempty_Ioo.mpr zero_lt_one)
      (isBounded_Ioo 0 1) inside dis).2.2 K comp ne fixK s eq).2.2
  · intro small
    have anti : StrictAnti fun t : ℝ => ∑ i, r i ^ t := fun _ _ h =>
      Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun i _ =>
        Real.rpow_lt_rpow_of_exponent_gt (hr i) (hc i) h
    have lt : s < 1 := by
      by_contra! h
      have e := anti.antitone h
      simp only [Real.rpow_one, eq] at e
      exact small.not_ge e
    refine ⟨lt,fun i => ?_⟩
    simpa using Real.rpow_lt_rpow_of_exponent_gt (hr i) (hc i) lt
  · intro large
    have gn : g ≤ 0 := by
      by_contra! pg
      linarith [mul_pos pos pg]
    have maps (i) : MapsTo (S i) (Icc 0 1) (Icc 0 1) := by
      rintro x ⟨a,c⟩
      constructor <;> dsimp [S] <;>
        linarith [mul_nonneg (hr i).le a, lo i, mul_le_mul_of_nonneg_left c (hr i).le, hi i]
    have fixed : Icc 0 1 = copies S (Icc 0 1) := by
      ext x
      rw [copies, mem_iUnion]
      constructor
      · rintro ⟨a,c⟩
        by_contra miss
        have skip (i) (le : b i ≤ x) : b i + r i < x := by
          by_contra! h
          apply miss
          refine ⟨i,(x - b i) / r i,⟨div_nonneg (sub_nonneg.mpr le) (hr i).le,
            (div_le_iff₀ (hr i)).mpr (by linarith)⟩,?_⟩
          dsimp [S]
          rw [mul_div_cancel₀ _ (hr i).ne', sub_add_cancel]
        have past (i) : b i + r i < x := by
          induction i using Fin.induction with
          | zero => exact skip 0 (by linarith)
          | succ j ih => exact skip j.succ (by linarith [gap j])
        linarith [past (Fin.last (n+1))]
      · rintro ⟨i,y,hy,rfl⟩
        exact maps i hy
    have nn : (Icc (0:ℝ) 1).Nonempty := nonempty_Icc.mpr zero_le_one
    obtain ⟨_,_,_,_,_,_,uniq⟩ := attractor S r hr hc sim _ nn (isBounded_Icc 0 1) maps
    exact (uniq K comp ne fixK).symm.trans (uniq _ isCompact_Icc nn fixed)
end Arche.Lessons.Astra.ClaimsDevAnaFractalsMeasureTwoCopies3.Gaps
