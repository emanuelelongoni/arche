import Arche.Lessons.Nilpotent.ClassOfInnerAutomorphisms
import Mathlib.Tactic

/-!
# A group in which every subgroup is normal has class at most two

The inner automorphisms of such a group send each element to a power of itself, and any two
automorphisms of that kind commute.
-/

namespace Arche.Lessons.Nilpotent.DedekindGroupsClass

open Subgroup ClassOfInnerAutomorphisms

variable {G : Type*} [Group G]

/-- A power automorphism sends every element into the cyclic subgroup it generates. -/
def IsPowerAutomorphism (α : MulAut G) : Prop := ∀ x : G, α x ∈ zpowers x

/-- If every subgroup is normal, then every inner automorphism is a power automorphism. -/
theorem isPowerAutomorphism_conj (h : ∀ H : Subgroup G, H.Normal) (g : G) :
    IsPowerAutomorphism (MulAut.conj g) := fun x =>
  (h (zpowers x)).conj_mem x (mem_zpowers x) g

/-- Two power automorphisms commute. The exponents depend on the element. -/
theorem IsPowerAutomorphism.commute {α β : MulAut G} (hα : IsPowerAutomorphism α)
    (hβ : IsPowerAutomorphism β) : α * β = β * α := by
  ext x
  obtain ⟨m, hm⟩ := mem_zpowers_iff.1 (hα x)
  obtain ⟨k, hk⟩ := mem_zpowers_iff.1 (hβ x)
  calc α (β x) = α (x ^ k) := by rw [hk]
    _ = (x ^ m) ^ k := by rw [map_zpow, hm]
    _ = (x ^ k) ^ m := by rw [← zpow_mul, ← zpow_mul, mul_comm]
    _ = β (x ^ m) := by rw [map_zpow, hk]
    _ = β (α x) := by rw [hm]

/-- Certifies `grp.nilpotent.dedekind-groups.proof-power-automorphisms-commute`: a group, finite or
not, in which every subgroup is normal is nilpotent of class at most `2`. -/
theorem power_automorphisms_commute (G : Type*) [Group G] (h : ∀ H : Subgroup G, H.Normal) :
    Group.IsNilpotent G ∧ Group.nilpotencyClass G ≤ 2 := by
  have inn : ∀ a b : Inn G, a * b = b * a := by
    rintro ⟨_, x, rfl⟩ ⟨_, y, rfl⟩
    exact Subtype.ext
      ((isPowerAutomorphism_conj h x).commute (isPowerAutomorphism_conj h y))
  exact ((through_the_central_quotient G).2.2.1.out 1 2).2 inn

end Arche.Lessons.Nilpotent.DedekindGroupsClass
