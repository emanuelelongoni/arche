import Mathlib

namespace Arche.Lessons.Astra.ClaimsDevAnaGridFrontsNothingLeftToAverage2.Look
noncomputable section

def slope (l c r : ℝ) :=
  if (c-l)*(r-c) ≤ 0 then 0 else if |c-l| ≤ |r-c| then c-l else r-c

def step (r : ℝ) (u : ℤ → ℝ) (j : ℤ) :=
  (1-r)*u j + r*u (j-1) -
    r*(1-r)/2 * (slope (u (j-1)) (u j) (u (j+1)) - slope (u (j-2)) (u (j-1)) (u j))

lemma small (a b c : ℝ) :
    |slope a b c| ≤ |b-a| ∧ |slope a b c| ≤ |c-b| := by
  unfold slope
  split
  · simp
  split
  · exact ⟨le_rfl, by assumption⟩
  · exact ⟨le_of_not_ge (by assumption), le_rfl⟩

lemma between (r : ℝ) (hr : r ∈ Set.Icc (0:ℝ) 1) (u : ℤ → ℝ) (j : ℤ) :
    step r u j ∈ Set.uIcc (u j) (u (j-1)) := by
  let d := slope (u (j-1)) (u j) (u (j+1)) - slope (u (j-2)) (u (j-1)) (u j)
  have hd : |d| ≤ 2*|u j - u (j-1)| := by
    rw [two_mul]
    exact (abs_sub _ _).trans (add_le_add (small _ _ _).1 (small _ _ _).2)
  have h0 := hr.1
  have h1 := sub_nonneg.mpr hr.2
  have hq : 0 ≤ r*(1-r)/2 := by positivity
  have bound := abs_le.mp hd
  have hb := mul_le_mul_of_nonneg_left bound.1 hq
  have ht := mul_le_mul_of_nonneg_left bound.2 hq
  change (1-r)*u j + r*u (j-1) - r*(1-r)/2 * d ∈ _
  rcases le_total (u j) (u (j-1)) with h|h
  · rw [Set.uIcc_of_le h, Set.mem_Icc]
    rw [abs_of_nonpos (sub_nonpos.mpr h)] at hb ht
    constructor
    · linarith [mul_nonneg (sq_nonneg r) (sub_nonneg.mpr h)]
    · linarith [mul_nonneg (sq_nonneg (1-r)) (sub_nonneg.mpr h)]
  · rw [Set.uIcc_of_ge h, Set.mem_Icc]
    rw [abs_of_nonneg (sub_nonneg.mpr h)] at hb ht
    constructor
    · linarith [mul_nonneg (sq_nonneg (1-r)) (sub_nonneg.mpr h)]
    · linarith [mul_nonneg (sq_nonneg r) (sub_nonneg.mpr h)]

lemma falling (r : ℝ) (hr : r ∈ Set.Icc (0:ℝ) 1) (u : ℤ → ℝ) (hu : Antitone u) :
    Antitone (step r u) := by
  have h (j : ℤ) : step r u j ∈ Set.Icc (u j) (u (j-1)) := by
    rw [← Set.uIcc_of_le (hu (by omega : j-1 ≤ j))]
    exact between r hr u j
  intro i j hij
  rcases hij.eq_or_lt with he|hl
  · rw [he]
  exact (h j).2.trans ((hu (by omega : i ≤ j-1)).trans (h i).1)

def front (k j : ℤ) : ℝ := if j ≤ k then 1 else 0

lemma nonlinear (r : ℝ) (hr : r ∈ Set.Ioo (0:ℝ) 1) :
    step r (front (-1) + front 0) 0 ≠ step r (front (-1)) 0 + step r (front 0) 0 := by
  have hp := mul_pos hr.1 (sub_pos.mpr hr.2)
  norm_num [step, front, slope]
  linarith

lemma noFixed (r : ℝ) (hr : r ∈ Set.Ioo (0:ℝ) 1) :
    ¬ ∃ (s : Finset ℤ) (a : ℤ → ℝ), ∀ (u : ℤ → ℝ) (j : ℤ),
      step r u j = ∑ m ∈ s, a m * u (j-m) := by
  rintro ⟨s,a,h⟩
  apply nonlinear r hr
  simp only [h, Pi.add_apply, mul_add, Finset.sum_add_distrib]

theorem certificate :
    (∀ (r : ℝ) (u v : ℤ → ℝ) (j : ℤ),
      u (j-2) = v (j-2) → u (j-1) = v (j-1) → u j = v j → u (j+1) = v (j+1) →
      step r u j = step r v j) ∧
    (∀ r ∈ Set.Icc (0:ℝ) 1, ∀ (u : ℤ → ℝ) (j : ℤ),
      step r u j ∈ Set.uIcc (u j) (u (j-1))) ∧
    (∀ r ∈ Set.Icc (0:ℝ) 1, ∀ u, Antitone u → Antitone (step r u)) ∧
    (∀ r ∈ Set.Ioo (0:ℝ) 1,
      step r (front (-1) + front 0) 0 ≠ step r (front (-1)) 0 + step r (front 0) 0 ∧
      ¬ ∃ (s : Finset ℤ) (a : ℤ → ℝ), ∀ (u : ℤ → ℝ) (j : ℤ),
        step r u j = ∑ m ∈ s, a m * u (j-m)) ∧
    (1/2 : ℝ) ∈ Set.Ioo (0:ℝ) 1 ∧ ¬ ∃ k : ℤ, (k : ℝ) = 1/2 := by
  refine ⟨?_, between, falling, fun r hr => ⟨nonlinear r hr, noFixed r hr⟩, by norm_num, ?_⟩
  · intro r u v j ha hb hc hd
    rw [step, step, ha, hb, hc, hd]
  · rintro ⟨k, hk⟩
    have h : (0 : ℤ) < k := by exact_mod_cast (show (0 : ℝ) < k by linarith)
    have h' : k < (1 : ℤ) := by exact_mod_cast (show (k : ℝ) < 1 by linarith)
    omega

end
end Arche.Lessons.Astra.ClaimsDevAnaGridFrontsNothingLeftToAverage2.Look
