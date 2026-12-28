import Arche.Lessons.Ramsey.Infinite
namespace Arche.Lessons.Astra.ClaimsRamsey1.Sequence

theorem certificate (a : ℕ → ℝ) : ∃ u : ℕ → ℕ,
    StrictMono u ∧ (Monotone (a ∘ u) ∨ StrictAnti (a ∘ u)) := by
  classical
  let f (i j : ℕ) := decide (a (min i j) ≤ a (max i j))
  obtain ⟨s,hs,c,H⟩ := Ramsey.Infinite.successive f
    (by intro i j; simp [f,min_comm i j,max_comm i j])
  let p := fun i => i ∈ s
  let u := Nat.nth p
  have h : StrictMono u := Nat.nth_strictMono (p := p) hs
  have m (i : ℕ) : u i ∈ s := Nat.nth_mem_of_infinite (p := p) hs i
  have same {i j : ℕ} (l : i < j) : decide (a (u i) ≤ a (u j)) = c := by
    simpa only [f,min_eq_left (h l).le,max_eq_right (h l).le] using
      H _ (m i) _ (m j) (h l).ne
  refine ⟨u,h,?_⟩
  cases c
  · right
    intro i j l
    exact lt_of_not_ge (of_decide_eq_false (same l))
  · left
    intro i j l
    rcases l.eq_or_lt with rfl|l
    · exact le_rfl
    exact of_decide_eq_true (same l)

end Arche.Lessons.Astra.ClaimsRamsey1.Sequence
