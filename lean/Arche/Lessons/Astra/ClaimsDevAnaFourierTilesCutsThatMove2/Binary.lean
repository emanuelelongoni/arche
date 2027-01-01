import Mathlib

open Set

namespace Arche.Lessons.Astra.ClaimsDevAnaFourierTilesCutsThatMove2.Binary

private theorem kernels : ∀ a b c : Fin 5,
    c < b → b < a → 2 ^ a.val + 2 ^ b.val + 2 ^ c.val = (22 : ℕ) →
    a.val = 4 ∧ b.val = 2 ∧ c.val = 1 := by
  decide +kernel

theorem pieces_of_twenty_two :
    (2 ^ 4 + 2 ^ 2 + 2 ^ 1 = (22 : ℕ)) ∧
    ∀ a b c : ℕ, c < b → b < a → 2 ^ a + 2 ^ b + 2 ^ c = 22 →
      (0, 0 + 2 ^ a, 0 + 2 ^ a + 2 ^ b) = (0, 16, 20) ∧
      0 + 2 ^ a + 2 ^ b + 2 ^ c = 22 ∧ (2 ^ b ∣ 2 ^ a) ∧
      (2 ^ c ∣ 2 ^ a + 2 ^ b) := by
  refine ⟨by decide, ?_⟩
  intro a b c hcb hba he
  have ha : a < 5 := by
    by_contra hn
    have hg : (2 : ℕ) ^ 5 ≤ 2 ^ a := pow_le_pow_right₀ (by decide) (by omega)
    have le : (2 : ℕ) ^ a ≤ 22 := by
      rw [← he]
      exact (Nat.le_add_right _ _).trans (Nat.le_add_right _ _)
    norm_num at hg
    omega
  obtain ⟨rfl, rfl, rfl⟩ := kernels ⟨a, ha⟩ ⟨b, by omega⟩ ⟨c, by omega⟩ hcb hba he
  decide

def weight {ι : Type*} (value : ι → ℕ) (s : Finset ι) : ℕ :=
  ∑ e ∈ s, (2 : ℕ) ^ value e

private theorem count31 : ∀ s : Finset (Fin 7), weight Fin.val s = 31 → s.card = 5 := by
  decide +kernel
private theorem count32 : ∀ s : Finset (Fin 7), weight Fin.val s = 32 → s.card = 1 := by
  decide +kernel
private theorem count48 : ∀ s : Finset (Fin 7), weight Fin.val s = 48 → s.card = 2 := by
  decide +kernel
private theorem count100 : ∀ s : Finset (Fin 7), weight Fin.val s = 100 → s.card = 3 := by
  decide +kernel

def Needs (n k : ℕ) : Prop :=
  (∃ s : Finset ℕ, weight id s = n) ∧
  ∀ s : Finset ℕ, weight id s = n → s.card = k

private theorem needs_of_small {n k : ℕ} (hn : n ≤ 100) (existsSum : ∃ s : Finset ℕ, weight id s = n)
    (check : ∀ s : Finset (Fin 7), weight Fin.val s = n → s.card = k) : Needs n k := by
  refine ⟨existsSum, fun s hs => ?_⟩
  have exp_lt (i : ℕ) (hi : i ∈ s) : i < 7 := by
    have le : (2 : ℕ) ^ i ≤ weight id s :=
      Finset.single_le_sum (f := fun j => 2 ^ id j) (fun _ _ => Nat.zero_le _) hi
    by_contra! h
    have too : (2 : ℕ) ^ 7 ≤ 2 ^ i := pow_le_pow_right₀ (by decide) h
    rw [hs] at le
    norm_num at too
    omega
  let em : {i // i ∈ s} ↪ Fin 7 :=
    ⟨fun i => ⟨i.val, exp_lt i.val i.property⟩, fun _ _ e => Subtype.ext (congrArg Fin.val e)⟩
  have hmap : weight Fin.val (s.attach.map em) = n := by
    rw [weight, Finset.sum_map]
    change (∑ i ∈ s.attach, (2 : ℕ) ^ id i.val) = n
    rw [Finset.sum_attach s (fun j => (2 : ℕ) ^ id j)]
    exact hs
  simpa using check (s.attach.map em) hmap

theorem dearest_cut : Needs 31 5 ∧ Needs 32 1 ∧ Needs 48 2 ∧ Needs 100 3 := by
  exact ⟨needs_of_small (by decide) ⟨{4,3,2,1,0}, by decide +kernel⟩ count31,
    needs_of_small (by decide) ⟨{5}, by decide +kernel⟩ count32,
    needs_of_small (by decide) ⟨{5,4}, by decide +kernel⟩ count48,
    needs_of_small (by decide) ⟨{6,5,2}, by decide +kernel⟩ count100⟩

end Arche.Lessons.Astra.ClaimsDevAnaFourierTilesCutsThatMove2.Binary
