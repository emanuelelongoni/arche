import Mathlib


namespace Arche.Lessons.Astra.PermutationsGeneratorsOfSn1.Shared

open Equiv Equiv.Perm Subgroup

variable {n : ℕ} [NeZero n]

def spokes (n : ℕ) [NeZero n] : Set (Perm (Fin n)) :=
  {σ | ∃ i : Fin n, i ≠ 0 ∧ σ = swap 0 i}

def steps (n : ℕ) : Set (Perm (Fin n)) :=
  {σ | ∃ i j : Fin n, j.val = i.val + 1 ∧ σ = swap i j}

def Generates (n : ℕ) [NeZero n] : Prop :=
  closure {σ : Perm (Fin n) | σ.IsSwap} = ⊤ ∧ closure (spokes n) = ⊤ ∧ closure (steps n) = ⊤

omit [NeZero n] in
theorem relabel {H : Subgroup (Perm (Fin n))} {f : Perm (Fin n)} {a b : Fin n}
    (hf : f ∈ H) (hab : swap a b ∈ H) : swap (f a) (f b) ∈ H := by
  have := H.mul_mem (H.mul_mem hf hab) (H.inv_mem hf)
  rwa [mul_swap_eq_swap_mul, mul_inv_cancel_right] at this

theorem spoke (i : Fin n) : swap 0 i ∈ closure (spokes n) := by
  by_cases h : i = 0
  · rw [h, swap_self]; exact one_mem _
  exact subset_closure ⟨i,h,rfl⟩

theorem trade (a b : Fin n) : swap a b ∈ closure (spokes n) := by
  by_cases h : b = 0
  · rw [h,swap_comm]; exact spoke a
  by_cases e : b = a
  · rw [e,swap_self]; exact one_mem _
  have := relabel (spoke a) (spoke b)
  rwa [swap_apply_left, swap_apply_of_ne_of_ne h e] at this

theorem fromSpokes (h : closure (spokes n) = ⊤) : Generates n := by
  refine ⟨?_, h, ?_⟩
  · apply top_unique
    rw [← h]
    apply Subgroup.closure_mono
    rintro _ ⟨i,hi,rfl⟩
    exact swap_isSwap_iff.mpr hi.symm
  · apply top_unique
    rw [← h, closure_le]
    rintro _ ⟨i,hi,rfl⟩
    suffices ∀ k (hk : k < n), k ≠ 0 → swap 0 (⟨k,hk⟩ : Fin n) ∈ closure (steps n) from
      this i.val i.isLt (Fin.val_ne_zero_iff.mpr hi)
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      intro hk _
      let a : Fin n := ⟨k,by omega⟩
      let b : Fin n := ⟨k+1,hk⟩
      have hab : swap a b ∈ closure (steps n) := subset_closure ⟨a,b,rfl,rfl⟩
      by_cases e : k = 0
      · rwa [show a = 0 by ext; simp [a,e]] at hab
      have hx := relabel hab (ih a.isLt e)
      change swap (swap a b 0) (swap a b a) ∈ _ at hx
      rw [swap_apply_left, swap_apply_of_ne_of_ne (show (0 : Fin n) ≠ a by exact Ne.symm (Fin.val_ne_zero_iff.mp e))
        (show (0 : Fin n) ≠ b by exact Ne.symm (Fin.val_ne_zero_iff.mp (Nat.succ_ne_zero k)))] at hx
      exact hx

theorem fromSteps (h : closure (steps n) = ⊤) : Generates n := by
  refine ⟨?_,?_,h⟩ <;> apply top_unique <;> rw [← h, closure_le]
  · rintro _ ⟨i,j,hij,rfl⟩
    exact subset_closure (show (swap i j).IsSwap from swap_isSwap_iff.mpr (show i ≠ j by omega))
  · rintro _ ⟨i,j,_,rfl⟩
    exact trade i j

end Arche.Lessons.Astra.PermutationsGeneratorsOfSn1.Shared
