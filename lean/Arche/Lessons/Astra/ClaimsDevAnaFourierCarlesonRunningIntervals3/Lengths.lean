import Mathlib

namespace Arche.Lessons.Astra.ClaimsDevAnaFourierCarlesonRunningIntervals3.Lengths

open Set Filter Topology
noncomputable section

/-- Index i denotes the (i+1)-st length, so H k includes exactly k terms. -/
def H (l : ℕ → ℝ) (k : ℕ) := ∑ i ∈ Finset.range k, l i
def hit (l : ℕ → ℝ) (x : ℝ) (i : ℕ) :=
  ∃ m : ℤ, x + m ∈ Ico (H l i) (H l (i+1))

def squares (i : ℕ) : ℝ := 1 / ((i : ℝ)+1)^2
def halves (i : ℕ) : ℝ := (1/2 : ℝ)^(i+1)

lemma unique {l : ℕ → ℝ} (pos : ∀ i, 0 < l i) {y : ℝ} {i j : ℕ}
    (hi : y ∈ Ico (H l i) (H l (i+1))) (hj : y ∈ Ico (H l j) (H l (j+1))) :
    i = j := by
  have mono : Monotone (H l) := fun _ _ h =>
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono h) fun k _ _ => (pos k).le
  rcases lt_trichotomy i j with h|h|h
  · exact False.elim ((hi.2.trans_le (mono h)).not_ge hj.1)
  · exact h
  · exact False.elim ((hj.2.trans_le (mono h)).not_ge hi.1)

lemma bound (n : ℕ) : H squares (n+1) ≤ 2 - 1 / ((n:ℝ)+1) := by
  induction n with
  | zero => norm_num [H,squares]
  | succ n ih =>
    rw [show H squares (n+1+1) = H squares (n+1) + squares (n+1) from Finset.sum_range_succ _ _]
    refine (add_le_add_left ih _).trans ?_
    simp only [squares, Nat.cast_add, Nat.cast_one]
    have hn : 0 ≤ (n:ℝ) := by positivity
    field_simp
    nlinarith

lemma geom (n : ℕ) : H halves n = 1 - (1/2:ℝ)^n := by
  induction n with
  | zero => simp [H]
  | succ n ih =>
    rw [show H halves (n+1) = H halves n + halves n from Finset.sum_range_succ _ _, ih]
    unfold halves
    rw [pow_succ]
    ring

lemma lift_bounds {l : ℕ → ℝ} (pos : ∀ i, 0 < l i) {x : ℝ} {m b : ℤ} {i : ℕ}
    (h : x + m ∈ Ico (H l i) (H l (i+1))) (hb : H l (i+1) ≤ b) :
    0 ≤ ⌊x⌋ + m ∧ ⌊x⌋ + m < b := by
  have hn : 0 ≤ H l i := Finset.sum_nonneg fun k _ => (pos k).le
  have h₀ := hn.trans h.1
  have h₁ := h.2.trans_le hb
  have h₂ : (-1:ℝ) < ↑(⌊x⌋ + m) := by
    push_cast
    linarith [Int.fract_add_floor x, Int.fract_lt_one x]
  have h₃ : (↑(⌊x⌋ + m) : ℝ) < b := by
    push_cast
    linarith [Int.fract_add_floor x, Int.fract_nonneg x]
  have : (-1:ℤ) < ⌊x⌋ + m := by exact_mod_cast h₂
  exact ⟨by omega, by exact_mod_cast h₃⟩

theorem certificate :
    (∀ x : ℝ, (∃ i, hit squares x i) ∧
      ∀ i j k, hit squares x i → hit squares x j → hit squares x k →
        i = j ∨ i = k ∨ j = k) ∧
    (∀ x : ℝ, ∃! i, hit halves x i) := by
  constructor
  · intro x
    constructor
    · refine ⟨0, -⌊x⌋, ?_⟩
      simpa [H, squares, Int.fract, sub_eq_add_neg] using
        (show Int.fract x ∈ Ico (0:ℝ) 1 from ⟨Int.fract_nonneg x, Int.fract_lt_one x⟩)
    · rintro i j k ⟨p,hp⟩ ⟨q,hq⟩ ⟨r,hr⟩
      have pos : ∀ n, 0 < squares n := by intro n; unfold squares; positivity
      have cap (n : ℕ) : H squares (n+1) ≤ ((2:ℤ):ℝ) := by
        push_cast
        exact (bound n).trans (sub_le_self _ (by positivity))
      have a := lift_bounds pos hp (cap i)
      have b := lift_bounds pos hq (cap j)
      have c := lift_bounds pos hr (cap k)
      rcases (show p = q ∨ p = r ∨ q = r by omega) with e|e|e
      · subst q; exact Or.inl (unique pos hp hq)
      · subst r; exact Or.inr (Or.inl (unique pos hp hr))
      · subst r; exact Or.inr (Or.inr (unique pos hq hr))
  · intro x
    have tend : Tendsto (H halves) atTop (𝓝 1) := by
      rw [funext geom]
      simpa using (tendsto_const_nhds (x := (1:ℝ)) (f := atTop)).sub
        (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1/2:ℝ)) (by norm_num) (by norm_num))
    have ex : ∃ n, Int.fract x < H halves n :=
      (tend.eventually (Ioi_mem_nhds (Int.fract_lt_one x))).exists
    let n := Nat.find ex
    have hi : Int.fract x < H halves n := Nat.find_spec ex
    have hn : 0 < n := by
      by_contra! h
      rw [show n = 0 by omega, geom] at hi
      norm_num at hi
      exact (Int.fract_nonneg x).not_gt hi
    have lo : H halves (n-1) ≤ Int.fract x :=
      le_of_not_gt (Nat.find_min ex (show n-1 < n by omega))
    have h : Int.fract x ∈ Ico (H halves (n-1)) (H halves (n-1+1)) :=
      ⟨lo, by rwa [Nat.sub_add_cancel hn]⟩
    refine ⟨n-1, ⟨-⌊x⌋, by simpa [Int.fract, sub_eq_add_neg] using h⟩, ?_⟩
    rintro j ⟨m,hm⟩
    have pos : ∀ i, 0 < halves i := by intro i; unfold halves; positivity
    have a := lift_bounds (b := 1) pos hm (by rw [geom]; push_cast; exact sub_le_self _ (by positivity))
    rw [show m = -⌊x⌋ by omega, Int.cast_neg, ← sub_eq_add_neg] at hm
    exact unique pos hm h

end
end Arche.Lessons.Astra.ClaimsDevAnaFourierCarlesonRunningIntervals3.Lengths
