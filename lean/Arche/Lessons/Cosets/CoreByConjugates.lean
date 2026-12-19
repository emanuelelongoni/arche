import Arche.Lessons.Cosets.Conjugation
import Arche.Lessons.Cosets.NormalSubgroups
import Arche.Lessons.Foundations.SubgroupMeets

set_option autoImplicit false

namespace Arche.Lessons.Cosets.CoreByConjugates

open Conjugation NormalSubgroups

universe u

variable {G : Type u} [Group G]

/-- `grp.cosets.core`, step 1 of the construction. Intersect all conjugates of H. -/
def conjugateIntersection (H : Subgroup G) : Subgroup G :=
  ⨅ g : G, conjugateSubgroupByImage g H

/-- `grp.cosets.core.proof-conjugate-family`, step 1. Identify the subgroup
given by the intersection test with the meet. -/
theorem carrier (H : Subgroup G) :
    (conjugateIntersection H : Set G) = ⋂ g : G, conjugateSubset g (H : Set G) := by
  obtain ⟨D, hD, _⟩ := Foundations.SubgroupMeets.test (fun g : G => conjugateSubgroupByImage g H)
  have eq : conjugateIntersection H = D := by
    ext y
    change y ∈ (⨅ g : G, conjugateSubgroupByImage g H) ↔ y ∈ (D : Set G)
    rw [hD, Subgroup.mem_iInf]
    rfl
  rw [eq, hD]
  exact Set.ext fun _ => Set.mem_iInter.symm

/-- `grp.cosets.core.proof-conjugate-family`, step 1. The identity term is H. -/
theorem inside (H : Subgroup G) : conjugateIntersection H ≤ H := by
  intro y hy
  have hall : y ∈ (conjugateIntersection H : Set G) := hy
  rw [carrier] at hall
  obtain ⟨z, hz, e⟩ := Set.mem_iInter.mp hall 1
  rw [conjugateElement, one_mul, inv_one, mul_one] at e
  exact e ▸ hz

/-- `grp.cosets.core.proof-conjugate-family`, step 2. The index g moves to xg. -/
theorem moves_term (H : Subgroup G) (x g : G) :
    conjugateSubgroupByImage x (conjugateSubgroupByImage g H) =
      conjugateSubgroupByImage (x * g) H :=
  SetLike.coe_injective (conjugationCompositionOnSets x g H)

/-- `grp.cosets.core.proof-conjugate-family`, step 2. Left translation permutes G. -/
theorem reindex (H : Subgroup G) (x : G) :
    (⨅ g : G, conjugateSubgroupByImage (x * g) H) = ⨅ g : G, conjugateSubgroupByImage g H :=
  (Equiv.mulLeft x).iInf_comp (g := fun g => conjugateSubgroupByImage g H)

/-- `grp.cosets.core.proof-conjugate-family`, step 2. Conjugation fixes the meet. -/
theorem fixed (H : Subgroup G) (x : G) :
    conjugateSubgroupByImage x (conjugateIntersection H) = conjugateIntersection H := by
  calc
    _ = ⨅ g : G, conjugateSubgroupByImage x (conjugateSubgroupByImage g H) :=
      conjugationOfIntersectionsByImage x (fun g => conjugateSubgroupByImage g H)
    _ = ⨅ g : G, conjugateSubgroupByImage (x * g) H := iInf_congr (moves_term H x)
    _ = conjugateIntersection H := reindex H x

/-- `grp.cosets.core.proof-conjugate-family`, step 2. Invariance gives normality. -/
theorem normal (H : Subgroup G) : (conjugateIntersection H).Normal :=
  (normalityByCycleOfImplications _).1.mpr fun x =>
    congrArg (fun K : Subgroup G => (K : Set G)) (fixed H x)

/-- `grp.cosets.core.proof-conjugate-family`, step 3. Conjugate N ≤ H at every index. -/
theorem maximal (H N : Subgroup G) (hn : N.Normal) (h : N ≤ H) :
    N ≤ conjugateIntersection H := by
  apply le_iInf
  intro g
  calc
    N = conjugateSubgroupByImage g N :=
      SetLike.coe_injective ((normalityByCycleOfImplications N).1.mp hn g).symm
    _ ≤ conjugateSubgroupByImage g H := Set.image_mono (f := conjugateElement g)
      (show (N : Set G) ⊆ H from h)

/-- `grp.cosets.core.proof-conjugate-family`, steps 1–3. The intersection is
the greatest normal subgroup inside H, as claimed by `grp.cosets.core`. -/
theorem core_by_conjugates (H : Subgroup G) :
    (conjugateIntersection H : Set G) = (⋂ g : G, conjugateSubset g (H : Set G)) ∧
      IsGreatest {N : Subgroup G | N.Normal ∧ N ≤ H} (conjugateIntersection H) :=
  ⟨carrier H, ⟨normal H, inside H⟩, fun N h => maximal H N h.1 h.2⟩

end Arche.Lessons.Cosets.CoreByConjugates
