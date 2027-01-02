import Mathlib
namespace Arche.Lessons.Astra.ZooKleinFourAndElementaryAbelian1.Words
open Finset
abbrev Word (n : ℕ) := Fin n → ZMod 2
variable {n : ℕ}
def wt (u : Word n) := ∑ i, (u i).val
def dist (u v : Word n) : ℕ := ∑ i, if u i ≠ v i then 1 else 0

lemma overlap (u v : Word n) : wt (u+v) + 2 * wt (u*v) = wt u + wt v := by
  unfold wt
  rw [mul_sum, ← sum_add_distrib, ← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  exact (by decide : ∀ a b : ZMod 2, (a+b).val + 2*(a*b).val = a.val+b.val) (u i) (v i)

def parity : Word n →+ ZMod 2 where
  toFun u := wt u
  map_zero' := by simp [wt]
  map_add' u v := by
    have h := congrArg (Nat.cast : ℕ → ZMod 2) (overlap u v)
    push_cast at h
    simpa [show (2 : ZMod 2) = 0 by decide] using h

lemma diff (u v : Word n) : wt (u+v) = dist u v := by
  apply sum_congr rfl
  intro i _
  exact (by decide : ∀ a b : ZMod 2, (a+b).val = if a ≠ b then 1 else 0) (u i) (v i)

lemma twice (u : Word n) : u+u = 0 := by
  funext i
  exact (by decide : ∀ a : ZMod 2, a+a=0) (u i)

theorem certificate (hn : 1 ≤ n) :
    (∀ u v : Word n, ∀ i, ((u+v) i = 1 ↔ u i ≠ v i) ∧
      ((u*v) i = 1 ↔ u i = 1 ∧ v i = 1)) ∧
    (∀ u : Word n, u + u = 0 ∧ (u ≠ 0 → addOrderOf u = 2)) ∧
    Nat.card (Word n) = 2^n ∧
    (∀ u v : Word n, wt (u+v) = dist u v ∧ wt (u+v) = wt u + wt v - 2*wt (u*v)) ∧
    Function.Surjective (parity (n := n)) ∧
    (∀ u : Word n, u ∈ parity.ker ↔ Even (wt u)) ∧
    (parity (n := n)).ker.index = 2 ∧ Nat.card (parity (n := n)).ker = 2^(n-1) ∧
    ∀ u v w : Word n, dist u w ≤ dist u v + dist v w := by
  have card : Nat.card (Word n) = 2^n := by
    simp [Word, Nat.card_eq_fintype_card, ZMod.card]
  have onto : Function.Surjective (parity (n := n)) := by
    intro a
    let i : Fin n := ⟨0,hn⟩
    refine ⟨fun j => if j = i then a else 0, ?_⟩
    change (↑(∑ j : Fin n, (if j = i then a else 0).val) : ZMod 2) = a
    simp [apply_ite ZMod.val]
  have idx : (parity (n := n)).ker.index = 2 := by
    rw [AddSubgroup.index_ker, AddMonoidHom.range_eq_top.mpr onto]
    simp [Nat.card_eq_fintype_card, ZMod.card]
  refine ⟨fun u v i => ?_, fun u => ⟨twice u, addOrderOf_eq_prime (by rw [two_nsmul, twice])⟩,
    card, fun u v => ⟨diff u v, ?_⟩, onto, fun u => ?_, idx, ?_, ?_⟩
  · exact (by decide : ∀ a b : ZMod 2, (a+b=1 ↔ a ≠ b) ∧ (a*b=1 ↔ a=1 ∧ b=1)) (u i) (v i)
  · have := overlap u v
    omega
  · exact (ZMod.natCast_eq_zero_iff (wt u) 2).trans even_iff_two_dvd.symm
  · have h := (parity (n := n)).ker.index_mul_card
    rw [idx, card] at h
    have h' : 2^n = 2^(n-1)*2 := by rw [← pow_succ, Nat.sub_add_cancel hn]
    omega
  · intro u v w
    rw [← diff, ← diff, ← diff]
    have h := overlap (u+v) (v+w)
    rw [← add_assoc, add_assoc u v v, twice, add_zero] at h
    omega
end Arche.Lessons.Astra.ZooKleinFourAndElementaryAbelian1.Words
