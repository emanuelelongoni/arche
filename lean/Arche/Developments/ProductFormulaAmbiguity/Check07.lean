import Mathlib.Algebra.Group.Subgroup.Lattice
import Mathlib.Algebra.Group.Subgroup.Pointwise
import Mathlib.Algebra.Group.Subgroup.ZPowers.Basic
import Mathlib.GroupTheory.Perm.Fin

set_option autoImplicit false

namespace Arche.Developments.ProductFormulaAmbiguity.Check07

open Pointwise

/-- The symmetric group on three letters. -/
abbrev S3 := Equiv.Perm (Fin 3)

/-!
Certificate for the check `dev.grp.cosets.product-formula.ambiguity.check-07`.

If hgk = h'gk' with h, h' in H and k, k' in K, then h⁻¹h' lies in H ∩ gKg⁻¹
(not H ∩ K): it equals g(kk'⁻¹)g⁻¹. In S3 the intersection with K itself can fail.
-/

/-- The correct answer: h⁻¹h' lies in H and equals g(kk'⁻¹)g⁻¹, hence lies in gKg⁻¹
(explicitly, and as membership in Mathlib's conjugate subgroup). -/
theorem in_conjugate : ∀ (G : Type) [Group G] (H K : Subgroup G) (g h h' k k' : G),
    h ∈ H → h' ∈ H → k ∈ K → k' ∈ K → h * g * k = h' * g * k' →
    h⁻¹ * h' ∈ H ∧ h⁻¹ * h' = g * (k * k'⁻¹) * g⁻¹ ∧
      (∃ y ∈ K, h⁻¹ * h' = g * y * g⁻¹) ∧ h⁻¹ * h' ∈ H ⊓ (MulAut.conj g • K) := by
  intro G _ H K g h h' k k' hh hh' hk hk' he
  have heq : h⁻¹ * h' = g * (k * k'⁻¹) * g⁻¹ := by
    have : h' * g = h * g * (k * k'⁻¹) := by
      calc h' * g = h' * g * k' * k'⁻¹ := by group
        _ = h * g * k * k'⁻¹ := by rw [← he]
        _ = h * g * (k * k'⁻¹) := by group
    calc h⁻¹ * h' = h⁻¹ * (h' * g) * g⁻¹ := by group
      _ = h⁻¹ * (h * g * (k * k'⁻¹)) * g⁻¹ := by rw [this]
      _ = g * (k * k'⁻¹) * g⁻¹ := by group
  have hy : k * k'⁻¹ ∈ K := K.mul_mem hk (K.inv_mem hk')
  refine ⟨H.mul_mem (H.inv_mem hh) hh', heq, ⟨k * k'⁻¹, hy, heq⟩,
    ⟨H.mul_mem (H.inv_mem hh) hh', ?_⟩⟩
  rw [heq]
  exact ⟨k * k'⁻¹, hy, by simp [MulAut.conj_apply, mul_assoc]⟩

/-- The tempting answer H ∩ K is wrong: in S3 there are H, K, g and such h, h', k, k'
with h⁻¹h' not in K. -/
theorem not_in_K : ∃ (H K : Subgroup S3) (g h h' k k' : S3), h ∈ H ∧ h' ∈ H ∧ k ∈ K ∧
    k' ∈ K ∧ h * g * k = h' * g * k' ∧ h⁻¹ * h' ∉ K := by
  refine ⟨⊤, Subgroup.zpowers (Equiv.swap 0 1), Equiv.swap 0 2, 1, Equiv.swap 1 2, 1,
    Equiv.swap 0 1, trivial, trivial, Subgroup.one_mem _, Subgroup.mem_zpowers _, ?_, ?_⟩
  · decide
  · intro hmem
    obtain ⟨n, hn⟩ := Subgroup.mem_zpowers_iff.mp hmem
    have h2 : (Equiv.swap (0 : Fin 3) 1) ^ 2 = 1 := by decide
    have hmod : (Equiv.swap (0 : Fin 3) 1) ^ n = (Equiv.swap (0 : Fin 3) 1) ^ (n % 2) := by
      conv_lhs => rw [← Int.emod_add_mul_ediv n 2, zpow_add, zpow_mul, zpow_two, ← sq]
      simp [h2]
    have hcases : n % 2 = 0 ∨ n % 2 = 1 := by omega
    rw [hmod] at hn
    rcases hcases with h | h <;> rw [h] at hn <;> revert hn <;> decide

/-- Both parts of the check. -/
theorem certificate :
    (∀ (G : Type) [Group G] (H K : Subgroup G) (g h h' k k' : G),
      h ∈ H → h' ∈ H → k ∈ K → k' ∈ K → h * g * k = h' * g * k' →
      h⁻¹ * h' ∈ H ∧ h⁻¹ * h' = g * (k * k'⁻¹) * g⁻¹ ∧
        (∃ y ∈ K, h⁻¹ * h' = g * y * g⁻¹) ∧ h⁻¹ * h' ∈ H ⊓ (MulAut.conj g • K)) ∧
    (∃ (H K : Subgroup S3) (g h h' k k' : S3), h ∈ H ∧ h' ∈ H ∧ k ∈ K ∧
      k' ∈ K ∧ h * g * k = h' * g * k' ∧ h⁻¹ * h' ∉ K) :=
  ⟨in_conjugate, not_in_K⟩

end Arche.Developments.ProductFormulaAmbiguity.Check07
