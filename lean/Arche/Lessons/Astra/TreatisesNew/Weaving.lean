import Arche.Developments.Treatises.Bells

namespace Arche.Lessons.Astra.TreatisesNew.Weaving

open Arche.Developments.Treatises.Bells Equiv Nat

def woven {n : ℕ} (w : ℕ → Perm (Fin n)) (k : ℕ) :=
  ins (spot n k) (w (k / (n + 1)))

/-- Any periodic adjacent walk listing each order once gives one on one more bell. -/
theorem step {n : ℕ} (hn : 2 ≤ n) (w : ℕ → Perm (Fin n))
    (period : ∀ i, w (i + n !) = w i)
    (adj : ∀ i, Exchange (w i) (w (i + 1)))
    (once : Function.Bijective fun i : Fin (n !) => w i) :
    (∀ i, woven w (i + (n + 1)!) = woven w i) ∧
    (∀ i, Exchange (woven w i) (woven w (i + 1))) ∧
    Function.Bijective (fun i : Fin ((n + 1)!) => woven w i) := by
  refine ⟨?_, weave adj, ?_⟩
  · intro i
    have even : n ! % 2 = 0 := Nat.mod_eq_zero_of_dvd (Nat.dvd_factorial (by omega) hn)
    have parity : (i / (n + 1) + n !) % 2 = i / (n + 1) % 2 := by omega
    simp only [woven, spot, factorial_succ, Nat.add_mul_div_left _ _ (by omega : 0 < n + 1),
      Nat.add_mul_mod_self_left, period, parity]
  apply (Fintype.bijective_iff_injective_and_card _).2
  refine ⟨?_, by simp [Fintype.card_perm]⟩
  intro i j he
  change ins (spot n i) (w (i / (n + 1) : ℕ)) = ins (spot n j) (w (j / (n + 1) : ℕ)) at he
  have pos : spot n i = spot n j := by
    apply (ins (spot n j) (w (j / (n + 1) : ℕ))).injective
    rw [ins_self, ← he, ins_self]
  rw [pos] at he
  have bound (k : Fin ((n + 1)!)) : k.val / (n + 1) < n ! := by
    rw [Nat.div_lt_iff_lt_mul (by omega), mul_comm, ← factorial_succ]
    exact k.isLt
  have q : i.val / (n + 1) = j.val / (n + 1) := by
    apply congrArg Fin.val (a₁ := (⟨_, bound i⟩ : Fin (n !))) (a₂ := ⟨_, bound j⟩)
    apply once.injective
    apply Equiv.ext
    intro x
    have h := congrArg (fun r : Perm (Fin (n + 1)) => r ((spot n j).succAbove x)) he
    simpa only [ins_succAbove, Fin.castSucc_inj] using h
  have p := congrArg Fin.val pos
  simp only [spot, q] at p
  have hi := Nat.mod_lt i.val (by omega : 0 < n + 1)
  have hj := Nat.mod_lt j.val (by omega : 0 < n + 1)
  have r : i.val % (n + 1) = j.val % (n + 1) := by
    split at p <;> simp only at p <;> omega
  apply Fin.ext
  have h := Nat.mod_add_div i.val (n + 1)
  rw [r, q, Nat.mod_add_div] at h
  exact h.symm

end Arche.Lessons.Astra.TreatisesNew.Weaving
