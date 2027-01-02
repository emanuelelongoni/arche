import Arche.Lessons.PGroups.AutOnFrattiniQuotient
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Card

namespace Arche.Lessons.Astra.PgroupsAutomorphisms1.Kernel

open Arche.Lessons.PGroups.AutOnFrattiniQuotient Subgroup

theorem certificate {G : Type*} [Group G] [Finite G] {p n d : ℕ} (hp : p.Prime)
    (hn : Nat.card G = p ^ n) (hd : Group.rank G = d) :
    Nat.card (MulAut G) ∣ p ^ (d * (n-d)) * Nat.card (GL (Fin d) (ZMod p)) ∧
    Nat.card (GL (Fin d) (ZMod p)) = ∏ i : Fin d, (p ^ d - p ^ i.val) := by
  let := Fact.mk hp
  constructor
  · subst d
    have h := stabiliser_of_a_chain hp hn
    obtain ⟨c⟩ := h.basis
    obtain ⟨e,_⟩ := h.linear c
    have order := (ρ G).ker.card_mul_index
    rw [index_ker] at order
    rw [← order, ← h.card_pow, ← Nat.card_congr e.toEquiv]
    exact mul_dvd_mul h.bound (ρ G).range.card_subgroup_dvd_card
  · rw [Matrix.card_GL_field]
    simp

end Arche.Lessons.Astra.PgroupsAutomorphisms1.Kernel
