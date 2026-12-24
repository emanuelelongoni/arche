import Mathlib.Algebra.Group.Subgroup.Lattice
import Mathlib.Algebra.Group.Subgroup.ZPowers.Basic
import Mathlib.GroupTheory.Perm.Fin

set_option autoImplicit false

namespace Arche.Developments.DoubleCosetsCount.Check02

/-!
Certificate for the check `dev.grp.cosets.double-cosets.count.check-02`.

For `x ∈ H ∩ gKg⁻¹` (stated as `x ∈ H` and `g⁻¹ x g ∈ K`), the pair `(h x, g⁻¹ x⁻¹ g k)`
lies in `H × K` and has `(h x) g (g⁻¹ x⁻¹ g k) = h g k`; conversely `h g k = h' g k'` forces
`k' = g⁻¹ x⁻¹ g k` with `x = h⁻¹ h'`. The three other options are refuted by instances in `S₃`.
-/

abbrev S3 := Equiv.Perm (Fin 3)

/-- The correct option works. -/
theorem option_a {G : Type} [Group G] (H K : Subgroup G) (g h k x : G) (hh : h ∈ H) (hk : k ∈ K)
    (hx : x ∈ H) (hxK : g⁻¹ * x * g ∈ K) :
    h * x ∈ H ∧ g⁻¹ * x⁻¹ * g * k ∈ K ∧ (h * x) * g * (g⁻¹ * x⁻¹ * g * k) = h * g * k := by
  refine ⟨H.mul_mem hh hx, ?_, by group⟩
  have e : g⁻¹ * x⁻¹ * g = (g⁻¹ * x * g)⁻¹ := by group
  rw [e]
  exact K.mul_mem (K.inv_mem hxK) hk

/-- The correct option is forced. -/
theorem forced {G : Type} [Group G] (g h h' k k' : G) (e : h * g * k = h' * g * k') :
    k' = g⁻¹ * (h⁻¹ * h')⁻¹ * g * k := by
  calc k' = (h' * g)⁻¹ * (h' * g * k') := by group
    _ = (h' * g)⁻¹ * (h * g * k) := by rw [e]
    _ = g⁻¹ * (h⁻¹ * h')⁻¹ * g * k := by group

/-- Option 2 fails. -/
theorem option2_wrong :
    ∃ (H K : Subgroup S3) (g h k x : S3), h ∈ H ∧ k ∈ K ∧ x ∈ H ∧ g⁻¹ * x * g ∈ K ∧
      (h * x) * g * (x⁻¹ * k) ≠ h * g * k := by
  refine ⟨Subgroup.zpowers (Equiv.swap 0 1), Subgroup.zpowers (Equiv.swap 0 2),
    Equiv.swap 1 2, 1, 1, Equiv.swap 0 1, Subgroup.one_mem _, Subgroup.one_mem _,
    Subgroup.mem_zpowers _, ?_, by decide⟩
  have e : (Equiv.swap (1 : Fin 3) 2)⁻¹ * Equiv.swap 0 1 * Equiv.swap 1 2 = Equiv.swap 0 2 := by
    decide
  rw [e]; exact Subgroup.mem_zpowers _

/-- Option 3 fails. -/
theorem option3_wrong :
    ∃ (H K : Subgroup S3) (g h k x : S3), h ∈ H ∧ k ∈ K ∧ x ∈ H ∧ g⁻¹ * x * g ∈ K ∧
      (h * x) * g * (g * x⁻¹ * g⁻¹ * k) ≠ h * g * k := by
  refine ⟨Subgroup.zpowers (Equiv.swap 0 1), Subgroup.zpowers (Equiv.swap 0 2),
    finRotate 3, 1, 1, Equiv.swap 0 1, Subgroup.one_mem _, Subgroup.one_mem _,
    Subgroup.mem_zpowers _, ?_, by decide⟩
  have e : (finRotate 3)⁻¹ * Equiv.swap 0 1 * finRotate 3 = Equiv.swap 0 2 := by decide
  rw [e]; exact Subgroup.mem_zpowers _

/-- Option 4 fails. -/
theorem option4_wrong :
    ∃ (H K : Subgroup S3) (g h k x : S3), h ∈ H ∧ k ∈ K ∧ x ∈ H ∧ g⁻¹ * x * g ∈ K ∧
      (h * x) * g * (k * g⁻¹ * x⁻¹ * g) ≠ h * g * k := by
  refine ⟨Subgroup.zpowers (Equiv.swap 0 1), ⊤, Equiv.swap 1 2, 1, (finRotate 3)⁻¹,
    Equiv.swap 0 1, Subgroup.one_mem _, trivial, Subgroup.mem_zpowers _, trivial, by decide⟩

/-- The certificate for check 02. -/
theorem certificate :
    (∀ (G : Type) [Group G] (H K : Subgroup G) (g h k x : G), h ∈ H → k ∈ K → x ∈ H →
      g⁻¹ * x * g ∈ K →
      h * x ∈ H ∧ g⁻¹ * x⁻¹ * g * k ∈ K ∧ (h * x) * g * (g⁻¹ * x⁻¹ * g * k) = h * g * k) ∧
    (∀ (G : Type) [Group G] (g h h' k k' : G), h * g * k = h' * g * k' →
      k' = g⁻¹ * (h⁻¹ * h')⁻¹ * g * k) ∧
    (∃ (H K : Subgroup S3) (g h k x : S3), h ∈ H ∧ k ∈ K ∧ x ∈ H ∧ g⁻¹ * x * g ∈ K ∧
      (h * x) * g * (x⁻¹ * k) ≠ h * g * k) ∧
    (∃ (H K : Subgroup S3) (g h k x : S3), h ∈ H ∧ k ∈ K ∧ x ∈ H ∧ g⁻¹ * x * g ∈ K ∧
      (h * x) * g * (g * x⁻¹ * g⁻¹ * k) ≠ h * g * k) ∧
    (∃ (H K : Subgroup S3) (g h k x : S3), h ∈ H ∧ k ∈ K ∧ x ∈ H ∧ g⁻¹ * x * g ∈ K ∧
      (h * x) * g * (k * g⁻¹ * x⁻¹ * g) ≠ h * g * k) :=
  ⟨fun _ _ H K g h k x hh hk hx hxK => option_a H K g h k x hh hk hx hxK,
    fun _ _ g h h' k k' e => forced g h h' k k' e,
    option2_wrong, option3_wrong, option4_wrong⟩

end Arche.Developments.DoubleCosetsCount.Check02
