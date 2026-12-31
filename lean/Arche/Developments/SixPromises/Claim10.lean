import Arche.Lessons.RealLine.Compact

set_option autoImplicit false

namespace Arche.Developments.SixPromises.Claim10

/-!
Certificate for the claim `m10` of `dev.ana.line.equivalent-forms.six-promises`, stated in the section
"Does anybody get wet?". The unit is the metre. The list is counted from 0 here, so the umbrella
`U_n` of the claim is `umbrella q (n - 1)`.
-/

open Set Arche.Lessons.RealLine

/-- The width of the umbrella number `n`: `1, 1/2, 1/4, …` millimetres. -/
noncomputable def width (n : ℕ) : ℝ := (1 / 2) ^ n / 1000

/-- The umbrella number `n` over the list `q`: the open interval of the length `width n` with the
middle `q n`. -/
noncomputable def umbrella (q : ℕ → ℝ) (n : ℕ) : Set ℝ := Ioo (q n - width n / 2) (q n + width n / 2)

/-- `q` is a list of the fractions from `0` to `1`: these, and nothing else, occur in it. -/
def ListsFractions (q : ℕ → ℝ) : Prop := range q = {x | x ∈ Icc (0 : ℝ) 1 ∧ ∃ r : ℚ, (r : ℝ) = x}

theorem width_pos (n : ℕ) : 0 < width n := by unfold width; positivity

/-- The sum of the widths of all umbrellas is 2 millimetres. -/
theorem width_sum : HasSum width (2 / 1000) := hasSum_geometric_two.div_const 1000

theorem mem_umbrella (q : ℕ → ℝ) (n : ℕ) : q n ∈ umbrella q n := by
  have := width_pos n
  constructor <;> linarith

/-- Whatever the list is, in every piece that is 2 millimetres long, with its two ends, there is a
point under no umbrella. -/
theorem somebody_wet (q : ℕ → ℝ) (c : ℝ) : ∃ x ∈ Icc c (c + 2 / 1000), ∀ n, x ∉ umbrella q n := by
  by_contra! h
  have e : (fun n => q n + width n / 2 - (q n - width n / 2)) = width := by ext n; ring
  have := Compact.lengthCover (show c < c + 2 / 1000 by norm_num)
    (fun n => q n - width n / 2) (fun n => q n + width n / 2)
    (fun n => by linarith [width_pos n]) h
  rw [e, width_sum.tsum_eq] at this
  rcases this with h | h
  · exact h width_sum.summable
  · linarith

/-- The claim `m10`. -/
theorem certificate :
    -- there are such lists
    (∃ q, ListsFractions q) ∧
    ∀ q : ℕ → ℝ, ListsFractions q →
      -- the lengths (with `n + 1` for the `n` of the claim), and their sum
      (∀ n : ℕ, width n = 2 ^ (1 - ((n : ℤ) + 1)) / 1000) ∧ HasSum width (2 / 1000) ∧
      -- every closed interval of this length contains a point outside all of them
      (∀ c, ∃ x ∈ Icc c (c + 2 / 1000), ∀ n, x ∉ umbrella q n) ∧
      -- every fraction from 0 to 1 is in one of them
      (∀ r : ℚ, (r : ℝ) ∈ Icc (0 : ℝ) 1 → ∃ n, (r : ℝ) ∈ umbrella q n) ∧
      -- finitely many of them never contain all these fractions
      (∀ F : Finset ℕ, ∃ r : ℚ, (r : ℝ) ∈ Icc (0 : ℝ) 1 ∧ ∀ n ∈ F, (r : ℝ) ∉ umbrella q n) := by
  constructor
  · have c : {x : ℝ | x ∈ Icc (0 : ℝ) 1 ∧ ∃ r : ℚ, (r : ℝ) = x}.Countable :=
      (countable_range ((↑) : ℚ → ℝ)).mono fun x hx => hx.2
    obtain ⟨q, hq⟩ := c.exists_eq_range ⟨0, ⟨le_rfl, zero_le_one⟩, 0, by simp⟩
    exact ⟨q, hq.symm⟩
  · intro q hq
    refine ⟨fun n => ?_, width_sum, somebody_wet q, fun r hr => ?_, fun F => ?_⟩
    · rw [show (1 : ℤ) - (n + 1) = -n by ring, zpow_neg, zpow_natCast, width, one_div, inv_pow]
    · obtain ⟨n, hn⟩ : (r : ℝ) ∈ range q := by rw [hq]; exact ⟨hr, r, rfl⟩
      exact ⟨n, hn ▸ mem_umbrella q n⟩
    · by_contra! h
      -- then the umbrellas in `F` with their ends cover everything
      have closed : IsClosed (⋃ n ∈ F, Icc (q n - width n / 2) (q n + width n / 2)) :=
        F.finite_toSet.isClosed_biUnion fun _ _ => isClosed_Icc
      have all : ∀ x ∈ Icc (0 : ℝ) 1,
          ∃ n ∈ F, x ∈ Icc (q n - width n / 2) (q n + width n / 2) := by
        intro x hx
        by_contra no
        have hx' : x ∈ (⋃ n ∈ F, Icc (q n - width n / 2) (q n + width n / 2))ᶜ := by
          simpa only [mem_compl_iff, mem_iUnion, exists_prop] using no
        obtain ⟨e, he, ball⟩ := Metric.isOpen_iff.1 closed.isOpen_compl x hx'
        obtain ⟨r, h1, h2⟩ := exists_rat_btwn (show max 0 (x - e) < min 1 (x + e) by
          rw [max_lt_iff, lt_min_iff, lt_min_iff]
          refine ⟨⟨one_pos, ?_⟩, ?_, ?_⟩ <;> linarith [hx.1, hx.2])
        rw [max_lt_iff] at h1
        rw [lt_min_iff] at h2
        obtain ⟨n, hn, hr⟩ := h r ⟨h1.1.le, h2.1.le⟩
        refine ball (show (r : ℝ) ∈ Metric.ball x e from ?_)
          (mem_iUnion₂.2 ⟨n, hn, hr.1.le, hr.2.le⟩)
        rw [Metric.mem_ball, Real.dist_eq, abs_lt]
        constructor <;> linarith
      -- made twice as wide, they cover it without their ends
      have := Compact.lengthCover (ι := F) zero_lt_one
        (fun n => q n - width n) (fun n => q n + width n)
        (fun n => by linarith [width_pos n]) (fun x hx => by
          obtain ⟨n, hn, h1, h2⟩ := all x hx
          have := width_pos n
          exact ⟨⟨n, hn⟩, by dsimp only; linarith, by dsimp only; linarith⟩)
      rcases this with h | h
      · exact h Summable.of_finite
      · rw [tsum_fintype, Finset.sum_coe_sort F fun n => q n + width n - (q n - width n)] at h
        have e : ∑ n ∈ F, (q n + width n - (q n - width n)) = 2 * ∑ n ∈ F, width n := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun n _ => by ring
        have := sum_le_hasSum F (fun n _ => (width_pos n).le) width_sum
        linarith

end Arche.Developments.SixPromises.Claim10
