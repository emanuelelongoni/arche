import Mathlib.GroupTheory.Sylow
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.GroupTheory.Perm.Cycle.Concrete

namespace Arche.Developments.SylowConjugacyConjugateAndCounted.Check03

open Subgroup Equiv MulAction
open scoped Pointwise

abbrev X := Perm (Fin 3)
def B := stabilizer X (2 : Fin 3)
def t : X := c[1,2]
def u : X := c[0,1,2]
def v : X := c[0,2]

theorem certificate :
    (∀ {G : Type*} [Group G] (P H : Subgroup G) (g : G) (h : H),
      (((h : G)*g : G ⧸ P) = g ↔ g⁻¹*(h : G)*g ∈ P) ∧
      (g⁻¹*(h : G)*g ∈ P ↔ (h : G) ∈ MulAut.conj g • P) ∧
      (∀ x ∈ P, MulAut.conj x • P = P) ∧
      (∀ a : G, (g : G ⧸ P) = a → MulAut.conj g • P = MulAut.conj a • P)) ∧
    u⁻¹*t*u ∈ B ∧ u*t*u⁻¹ ∉ B ∧ v⁻¹*t*v ∈ B ∧ t*v ∉ B ∧
    t ∉ MulAut.conj u⁻¹ • B ∧ t ∉ B ∧ ¬ B.Normal ∧ ¬ zpowers t ≤ B := by
  constructor
  · intro G _ P H g h
    refine ⟨?_, ?_, fun _ hx => conj_smul_eq_self_of_mem hx, ?_⟩
    · rw [eq_comm, QuotientGroup.eq, mul_assoc]
    · rw [mem_pointwise_smul_iff_inv_smul_mem, ← map_inv, MulAut.smul_def,
        MulAut.conj_apply, inv_inv]
    · intro a e
      have hx := conj_smul_eq_self_of_mem (QuotientGroup.eq.mp e)
      calc
        _ = MulAut.conj g • (MulAut.conj (g⁻¹*a) • P) := by rw [hx]
        _ = _ := by rw [← mul_smul, ← map_mul, mul_inv_cancel_left]
  · have h : t ∉ B := by change t 2 ≠ 2; decide
    refine ⟨?_, ?_, ?_, ?_, ?_, h, ?_, fun le => h (le (mem_zpowers t))⟩
    · change (u⁻¹*t*u) 2 = 2; decide
    · change (u*t*u⁻¹) 2 ≠ 2; decide
    · change (v⁻¹*t*v) 2 = 2; decide
    · change (t*v) 2 ≠ 2; decide
    · rw [mem_pointwise_smul_iff_inv_smul_mem, ← map_inv, inv_inv]
      change (u*t*u⁻¹) 2 ≠ 2; decide
    · intro hn
      have ht := hn.conj_mem (c[0,1] : X) (by change (c[0,1] : X) 2 = 2; decide) u
      rw [show u * (c[0,1] : X) * u⁻¹ = t by decide] at ht
      exact h ht
#print axioms certificate
end Arche.Developments.SylowConjugacyConjugateAndCounted.Check03
