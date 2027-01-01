import Arche.Developments.SixPromises.Claim10

set_option autoImplicit false

namespace Arche.Developments.SixPromises.Claim14

/-!
Certificate for the claim `m14` of `dev.ana.line.equivalent-forms.six-promises`, the problem "The wet
points". The umbrellas are those of `Claim10`.
-/

open Set Arche.Lessons.RealLine Claim10

/-- The wet points: those from `0` to `1` under no umbrella. -/
def wet (q : ℕ → ℝ) : Set ℝ := {x | x ∈ Icc (0 : ℝ) 1 ∧ ∀ n, x ∉ umbrella q n}

/-- The claim `m14`, for every list `q` of the fractions from `0` to `1`. -/
theorem certificate (q : ℕ → ℝ) (hq : ListsFractions q) :
    -- the wet points contain no interval of positive length, not even one without its ends
    (∀ a b : ℝ, a < b → ¬ Ioo a b ⊆ wet q) ∧
    -- and they are not countable: no list contains them all
    ¬ (wet q).Countable ∧ ∀ p : ℕ → ℝ, ∃ x ∈ wet q, ∀ n, x ≠ p n := by
  -- a second set of umbrellas over a list of all wet points
  have second : ∀ p : ℕ → ℝ, ∃ x ∈ wet q, ∀ n, x ≠ p n := by
    intro p
    by_contra! h
    let l : ℕ ⊕ ℕ → ℝ := Sum.elim (fun n => q n - width n / 2) fun n => p n - width n / 2
    let r : ℕ ⊕ ℕ → ℝ := Sum.elim (fun n => q n + width n / 2) fun n => p n + width n / 2
    have e : (fun i => r i - l i) = Sum.elim width width := by
      ext (n | n) <;> simp only [l, r, Sum.elim_inl, Sum.elim_inr] <;> ring
    have total : HasSum (fun i => r i - l i) (2 / 1000 + 2 / 1000) := by
      rw [e]
      exact HasSum.sum width_sum width_sum
    have pos : ∀ i, l i < r i := by
      rintro (n | n) <;> simp only [l, r, Sum.elim_inl, Sum.elim_inr] <;> linarith [width_pos n]
    have cover : ∀ x ∈ Icc (0 : ℝ) 1, ∃ i, x ∈ Ioo (l i) (r i) := by
      intro x hx
      by_cases dry : ∃ n, x ∈ umbrella q n
      · obtain ⟨n, hn⟩ := dry
        exact ⟨Sum.inl n, hn⟩
      · obtain ⟨n, rfl⟩ := h x ⟨hx, not_exists.1 dry⟩
        exact ⟨Sum.inr n, mem_umbrella p n⟩
    rcases Compact.lengthCover zero_lt_one l r pos cover with no | lt
    · exact no total.summable
    · rw [total.tsum_eq] at lt
      norm_num at lt
  refine ⟨fun a b hab sub => ?_, fun c => ?_, second⟩
  · obtain ⟨r, h1, h2⟩ := exists_rat_btwn hab
    obtain ⟨hr, no⟩ := sub ⟨h1, h2⟩
    obtain ⟨n, hn⟩ : (r : ℝ) ∈ range q := by rw [hq]; exact ⟨hr, r, rfl⟩
    exact no n (hn ▸ mem_umbrella q n)
  · obtain ⟨y, hy, -⟩ := second q
    obtain ⟨p, hp⟩ := c.exists_eq_range ⟨y, hy⟩
    obtain ⟨x, hx, ne⟩ := second p
    rw [hp] at hx
    obtain ⟨n, rfl⟩ := hx
    exact ne n rfl

end Arche.Developments.SixPromises.Claim14
