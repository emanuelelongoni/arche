import Arche.Lessons.Astra.PermutationsGeneratorsOfSn1.Cycles


namespace Arche.Lessons.Astra.PermutationsGeneratorsOfSn1.Two

open Equiv Equiv.Perm Subgroup Shared

variable {n : ℕ}

lemma rotate [NeZero n] (i j : Fin n) : (finRotate n ^ j.val) i = i + j := by
  rw [Perm.coe_pow, ← finCycle_eq_finRotate_iterate]
  rfl

theorem full [NeZero n] (hn : 2 ≤ n) :
    closure ({swap (0 : Fin n) 1, finRotate n} : Set (Perm (Fin n))) = ⊤ := by
  let H := closure ({swap (0 : Fin n) 1, finRotate n} : Set (Perm (Fin n)))
  have hs : swap (0 : Fin n) 1 ∈ H := subset_closure (by simp)
  have hr : finRotate n ∈ H := subset_closure (by simp)
  apply top_unique
  rw [← (Cycles.certificate hn).2.2, closure_le]
  rintro _ ⟨i,j,hij,rfl⟩
  have hx := relabel (H.pow_mem hr i.val) hs
  have e : i + 1 = j := Fin.ext ((Fin.val_add_one_of_lt' (by omega : i.val + 1 < n)).trans hij.symm)
  rwa [rotate, rotate, zero_add, add_comm, e] at hx

/-- Fix letter zero and cycle the remaining letters in increasing order. -/
def tailCycle (n : ℕ) : Perm (Fin (n+1)) :=
  decomposeFin.symm (0, finRotate n)

lemma tail_zero (j : ℕ) : (tailCycle n ^ j) 0 = 0 := by
  induction j with
  | zero => rfl
  | succ j ih => rw [pow_succ', Perm.mul_apply, ih]; simp [tailCycle]

lemma tail_succ (j : ℕ) (i : Fin n) :
    (tailCycle n ^ j) i.succ = ((finRotate n ^ j) i).succ := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [pow_succ', pow_succ' (finRotate n), Perm.mul_apply, ih, Perm.mul_apply]
    simp [tailCycle]

theorem tail (hn : 2 ≤ n) (k : Fin (n+1)) (hk : k ≠ 0) :
    closure ({swap 0 k, tailCycle n} : Set (Perm (Fin (n+1)))) = ⊤ := by
  have : NeZero n := ⟨by omega⟩
  let H := closure ({swap 0 k, tailCycle n} : Set (Perm (Fin (n+1))))
  have hs : swap 0 k ∈ H := subset_closure (by simp)
  have hr : tailCycle n ∈ H := subset_closure (by simp)
  apply top_unique
  rw [← (Cycles.certificate (by omega : 2 ≤ n+1)).2.1, closure_le]
  rintro _ ⟨i,hi,rfl⟩
  obtain ⟨a,ha⟩ := Fin.exists_succ_eq_of_ne_zero hk
  obtain ⟨b,hb⟩ := Fin.exists_succ_eq_of_ne_zero hi
  have hx := relabel (H.pow_mem hr (b-a).val) hs
  rwa [tail_zero, ← ha, tail_succ, rotate, add_sub_cancel, hb] at hx

theorem certificate [NeZero n] (hn : 2 ≤ n) :
    closure ({swap (0 : Fin n) 1, finRotate n} : Set (Perm (Fin n))) = ⊤ ∧
    (∀ m : ℕ, 2 ≤ m → ∀ k : Fin (m+1), k ≠ 0 →
      closure ({swap 0 k, tailCycle m} : Set (Perm (Fin (m+1)))) = ⊤) :=
  ⟨full hn, fun _ h => tail h⟩

end Arche.Lessons.Astra.PermutationsGeneratorsOfSn1.Two
