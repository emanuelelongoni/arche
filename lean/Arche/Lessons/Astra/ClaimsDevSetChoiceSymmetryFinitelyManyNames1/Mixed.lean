import Mathlib

open Set

namespace Arche.Lessons.Astra.ClaimsDevSetChoiceSymmetryFinitelyManyNames1.Mixed

noncomputable section

abbrev Atom := (ℕ × ZMod 2) ⊕ (ℕ × ZMod 3)

def act (p : ℕ → ZMod 2) (t : ℕ → ZMod 3) : Atom → Atom
  | .inl (n, x) => .inl (n, x + p n)
  | .inr (n, x) => .inr (n, x + t n)

def HasSupport (f : ℕ → Atom) : Prop :=
  ∃ (D₂ D₃ : Finset ℕ), ∀ (p : ℕ → ZMod 2) (t : ℕ → ZMod 3),
    (∀ n ∈ D₂, p n = 0) → (∀ n ∈ D₃, t n = 0) → ∀ i, act p t (f i) = f i

def member (a b n : ℕ) : (Fin a × ZMod 2) ⊕ (Fin b × ZMod 3) → Atom
  | .inl (i, x) => .inl (n * a + i.val, x)
  | .inr (i, x) => .inr (n * b + i.val, x)

def block (a b n : ℕ) : Set Atom := Set.range (member a b n)

private theorem member_inj (a b n : ℕ) : Function.Injective (member a b n) := by
  rintro (⟨i,x⟩ | ⟨i,x⟩) (⟨j,y⟩ | ⟨j,y⟩) h
  · simp only [member, Sum.inl.injEq, Prod.mk.injEq, add_right_inj] at h
    obtain ⟨h, rfl⟩ := h
    rw [Fin.ext h]
  · cases h
  · cases h
  · simp only [member, Sum.inr.injEq, Prod.mk.injEq, add_right_inj] at h
    obtain ⟨h, rfl⟩ := h
    rw [Fin.ext h]

private theorem block_size (a b n : ℕ) : (block a b n).ncard = 2 * a + 3 * b := by
  rw [block, ncard_range_of_injective (member_inj a b n)]
  simp [Nat.mul_comm]

private theorem act_mem_block {a b n : ℕ} (p : ℕ → ZMod 2) (t : ℕ → ZMod 3) {x : Atom}
    (hx : x ∈ block a b n) : act p t x ∈ block a b n := by
  obtain ⟨⟨i, y⟩ | ⟨i, y⟩, rfl⟩ := hx
  · exact ⟨.inl (i, y + p (n * a + i.val)), rfl⟩
  · exact ⟨.inr (i, y + t (n * b + i.val)), rfl⟩

private theorem act_block (a b n : ℕ) (p : ℕ → ZMod 2) (t : ℕ → ZMod 3) :
    act p t '' block a b n = block a b n := by
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact act_mem_block p t hy
  · intro hx
    refine ⟨act (-p) (-t) x, act_mem_block (-p) (-t) hx, ?_⟩
    rcases x with (⟨n, x⟩ | ⟨n, x⟩)
    · change Sum.inl (n, x + (-p n) + p n) = Sum.inl (n, x)
      rw [add_assoc, neg_add_cancel, add_zero]
    · change Sum.inr (n, x + (-t n) + t n) = Sum.inr (n, x)
      rw [add_assoc, neg_add_cancel, add_zero]

private theorem no_block_choice (a b : ℕ) :
    ¬ ∃ f : ℕ → Atom, HasSupport f ∧ ∀ n, f n ∈ block a b n := by
  classical
  rintro ⟨f, ⟨D₂, D₃, h⟩, hf⟩
  let n := (D₂ ∪ D₃).sup id + 1
  have large₂ (k : ℕ) (hk : k ∈ D₂) : k < n :=
    Nat.lt_succ_of_le (Finset.le_sup (f := id) (Finset.mem_union.mpr (Or.inl hk)))
  have large₃ (k : ℕ) (hk : k ∈ D₃) : k < n :=
    Nat.lt_succ_of_le (Finset.le_sup (f := id) (Finset.mem_union.mpr (Or.inr hk)))
  have gt_mul {m : ℕ} (hm : 1 ≤ m) : n ≤ n * m := by
    simpa using Nat.mul_le_mul_left n hm
  obtain ⟨⟨i, y⟩ | ⟨i, y⟩, hmem⟩ := hf n
  · let row := n * a + i.val
    have le : n ≤ row := (gt_mul (Nat.succ_le_of_lt (Nat.lt_of_le_of_lt (Nat.zero_le _) i.isLt))).trans (Nat.le_add_right _ _)
    have not_mem : row ∉ D₂ := fun hk => (Nat.not_lt_of_ge le) (large₂ _ hk)
    let p : ℕ → ZMod 2 := fun k => if k = row then 1 else 0
    have he := h p (fun _ => 0) (fun k hk =>
      ite_eq_right (show k ≠ row by rintro rfl; exact not_mem hk)) (by simp) n
    change Sum.inl (row, y) = f n at hmem
    rw [← hmem] at he
    simp [act, p] at he
  · let row := n * b + i.val
    have le : n ≤ row := (gt_mul (Nat.succ_le_of_lt (Nat.lt_of_le_of_lt (Nat.zero_le _) i.isLt))).trans (Nat.le_add_right _ _)
    have not_mem : row ∉ D₃ := fun hk => (Nat.not_lt_of_ge le) (large₃ _ hk)
    let t : ℕ → ZMod 3 := fun k => if k = row then 1 else 0
    have he := h (fun _ => 0) t (by simp) (fun k hk =>
      ite_eq_right (show k ≠ row by rintro rfl; exact not_mem hk)) n
    change Sum.inr (row, y) = f n at hmem
    rw [← hmem] at he
    simp [act, t] at he

theorem mixed_choice (m : ℕ) (hm : 2 ≤ m) :
    ∃ B : ℕ → Set Atom, (∀ n, (B n).ncard = m) ∧
      (∀ p t n, act p t '' B n = B n) ∧
      ¬ ∃ f : ℕ → Atom, HasSupport f ∧ ∀ n, f n ∈ B n := by
  have h : ∃ a b : ℕ, 2 * a + 3 * b = m := by
    by_cases h : m % 2 = 0
    · exact ⟨m / 2, 0, by omega⟩
    · exact ⟨(m - 3) / 2, 1, by omega⟩
  obtain ⟨a, b, rfl⟩ := h
  exact ⟨block a b, block_size a b, fun p t n => act_block a b n p t, no_block_choice a b⟩

end

end Arche.Lessons.Astra.ClaimsDevSetChoiceSymmetryFinitelyManyNames1.Mixed
