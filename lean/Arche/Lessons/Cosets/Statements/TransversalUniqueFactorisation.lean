import Mathlib

namespace Arche.Lessons.Cosets.Statements.TransversalUniqueFactorisation

open MulOpposite
open scoped Pointwise

variable {G : Type*} [Group G]

/-- Every left coset contains exactly one point of `T`. -/
def IsLeftTransversal (H : Subgroup G) (T : Set G) : Prop :=
  ∀ g : G, ∃! t : T, (t : G) ∈ g • (H : Set G)

/-- Every right coset contains exactly one point of `T`. -/
def IsRightTransversal (H : Subgroup G) (T : Set G) : Prop :=
  ∀ g : G, ∃! t : T, (t : G) ∈ op g • (H : Set G)

/-- The family of left cosets, with each coset represented by its underlying set. -/
abbrev LeftCosets (H : Subgroup G) := ↥(Set.range fun g : G => g • (H : Set G))

private theorem leftMembership (H : Subgroup G) (g t : G) :
    t ∈ g • (H : Set G) ↔ t • (H : Set G) = g • (H : Set G) :=
  (mem_leftCoset_iff g).trans ((leftCoset_eq_iff H).symm.trans eq_comm)

private theorem rightMembership (H : Subgroup G) (g t : G) :
    t ∈ op g • (H : Set G) ↔ op t • (H : Set G) = op g • (H : Set G) :=
  (mem_rightCoset_iff g).trans ((rightCoset_eq_iff H).symm.trans eq_comm)

/-- Source: grp.cosets.transversal-unique-factorisation. Left and right transversals
give the respective unique ordered factorisations, and left representatives index the cosets. -/
theorem transversalUniqueFactorisation (H : Subgroup G) (T : Set G) :
    (IsLeftTransversal H T ↔ ∀ g : G, ∃! p : T × H, (p.1 : G) * (p.2 : G) = g) ∧
    (IsLeftTransversal H T → ∃ e : T ≃ LeftCosets H,
      ∀ t : T, (e t : Set G) = (t : G) • (H : Set G)) ∧
    (IsRightTransversal H T ↔ ∀ g : G, ∃! p : H × T, (p.1 : G) * (p.2 : G) = g) := by
  have ownLeft (g : G) : g ∈ g • (H : Set G) := (leftMembership H g g).mpr rfl
  have ownRight (g : G) : g ∈ op g • (H : Set G) := (rightMembership H g g).mpr rfl
  refine ⟨?_, ?_, ?_⟩
  · constructor
    · intro transv g
      obtain ⟨t, ht, unique⟩ := transv g
      have same := (leftMembership H g t).mp ht
      have gm : g ∈ (t : G) • (H : Set G) := same.symm ▸ ownLeft g
      obtain ⟨h, hh, hg⟩ := gm
      refine ⟨(t, ⟨h, hh⟩), hg, ?_⟩
      rintro ⟨u, k⟩ hk
      have gm : g ∈ (u : G) • (H : Set G) := ⟨k, k.property, hk⟩
      have e := unique u ((leftMembership H g u).mpr ((leftMembership H u g).mp gm).symm)
      subst u
      exact Prod.ext rfl (Subtype.ext (mul_left_cancel (hk.trans hg.symm)))
    · intro factor g
      obtain ⟨⟨t, h⟩, hg, _⟩ := factor g
      have gm : g ∈ (t : G) • (H : Set G) := ⟨h, h.property, hg⟩
      have same := (leftMembership H t g).mp gm
      refine ⟨t, (leftMembership H g t).mpr same.symm, ?_⟩
      intro u hu
      have um : (u : G) ∈ (t : G) • (H : Set G) := same ▸ hu
      obtain ⟨k, hk, hku⟩ := um
      obtain ⟨_, _, unique⟩ := factor u
      exact congrArg Prod.fst ((unique (u, 1) (mul_one _)).trans
        (unique (t, ⟨k, hk⟩) hku).symm)
  · intro transv
    let f (t : T) : LeftCosets H := ⟨(t : G) • (H : Set G), ⟨t, rfl⟩⟩
    refine ⟨Equiv.ofBijective f ⟨?_, ?_⟩, fun _ => rfl⟩
    · intro t u e
      have same : (t : G) • (H : Set G) = (u : G) • (H : Set G) :=
        congrArg Subtype.val e
      obtain ⟨_, _, unique⟩ := transv t
      exact (unique t (ownLeft t)).trans (unique u ((leftMembership H t u).mpr same.symm)).symm
    · rintro ⟨_, g, rfl⟩
      obtain ⟨t, ht, _⟩ := transv g
      exact ⟨t, Subtype.ext ((leftMembership H g t).mp ht)⟩
  · constructor
    · intro transv g
      obtain ⟨t, ht, unique⟩ := transv g
      have same := (rightMembership H g t).mp ht
      have gm : g ∈ op (t : G) • (H : Set G) := same.symm ▸ ownRight g
      obtain ⟨h, hh, hg⟩ := gm
      refine ⟨(⟨h, hh⟩, t), hg, ?_⟩
      rintro ⟨k, u⟩ hk
      have gm : g ∈ op (u : G) • (H : Set G) := ⟨k, k.property, hk⟩
      have e := unique u ((rightMembership H g u).mpr ((rightMembership H u g).mp gm).symm)
      subst u
      exact Prod.ext (Subtype.ext (mul_right_cancel (hk.trans hg.symm))) rfl
    · intro factor g
      obtain ⟨⟨h, t⟩, hg, _⟩ := factor g
      have gm : g ∈ op (t : G) • (H : Set G) := ⟨h, h.property, hg⟩
      have same := (rightMembership H t g).mp gm
      refine ⟨t, (rightMembership H g t).mpr same.symm, ?_⟩
      intro u hu
      have um : (u : G) ∈ op (t : G) • (H : Set G) := same ▸ hu
      obtain ⟨k, hk, hku⟩ := um
      obtain ⟨_, _, unique⟩ := factor u
      exact congrArg Prod.snd ((unique (1, u) (one_mul _)).trans
        (unique (⟨k, hk⟩, t) hku).symm)

end Arche.Lessons.Cosets.Statements.TransversalUniqueFactorisation
