import Mathlib.GroupTheory.Sylow

namespace Arche.Lessons.Sylow.FixedAmongConjugates
open MulAction Subgroup
variable {G : Type*} [Group G] [Finite G] {p : ℕ} [hp : Fact p.Prime]

theorem conjugacy (S : Sylow p G) :
    Nat.card (orbit G S) ≡ 1 [MOD p] ∧
    (∀ T : Subgroup G, IsPGroup p T → ∃ g : G, T ≤ (g • S).toSubgroup) ∧
    (∀ T : Sylow p G, ∃ g : G, T = g • S) := by
  -- s1: the orbit subtype inherits conjugation restricted to each T.
  let Ω := orbit G S
  -- s2: pass to the ambient action and absorb T in the Sylow it normalizes.
  have fixed (T : Subgroup G) (ht : IsPGroup p T) (R : Ω) :
      R ∈ fixedPoints T Ω ↔ T ≤ R.val.toSubgroup := by
    calc
      _ ↔ R.val ∈ fixedPoints T (Sylow p G) := forall_congr' fun _ => Subtype.ext_iff
      _ ↔ T ≤ normalizer R.val := T.sylow_mem_fixedPoints_iff
      _ ↔ T ≤ R.val.toSubgroup := by
        rw [← inf_eq_left, ht.inf_normalizer_sylow R.val, inf_eq_left]
  -- s3
  have count (T : Subgroup G) (ht : IsPGroup p T) :
      Nat.card Ω ≡ Nat.card (fixedPoints T Ω) [MOD p] :=
    ht.card_modEq_card_fixedPoints Ω
  -- s4
  have single : fixedPoints S.toSubgroup Ω = {⟨S, mem_orbit_self S⟩} := by
    ext R
    rw [fixed _ S.isPGroup, Set.mem_singleton_iff]
    constructor
    · exact fun h => Subtype.ext (Sylow.ext (S.maximal_isPGroup.eq_of_ge R.val.isPGroup h))
    · rintro rfl
      exact le_rfl
  have one := count _ S.isPGroup
  rw [single, Nat.card_unique (α := ({⟨S, mem_orbit_self S⟩} : Set Ω))] at one
  -- s5
  have inside (T : Subgroup G) (ht : IsPGroup p T) : ∃ g : G, T ≤ (g • S).toSubgroup := by
    have hc := (count T ht).symm.trans one
    have nz : Nat.card (fixedPoints T Ω) ≠ 0 := by
      intro h
      rw [h] at hc
      exact hp.out.not_dvd_one (Nat.modEq_zero_iff_dvd.mp hc.symm)
    obtain ⟨R,hR⟩ := (Nat.card_pos_iff.mp (Nat.pos_of_ne_zero nz)).1.some
    obtain ⟨g,hg⟩ := R.property
    exact ⟨g, by change g • S = R.val at hg; rw [hg]; exact (fixed T ht R).mp hR⟩
  -- s6
  refine ⟨one, inside, fun T => ?_⟩
  obtain ⟨g,hg⟩ := inside _ T.isPGroup
  exact ⟨g, Sylow.ext (T.maximal_isPGroup.eq_of_ge (g • S).isPGroup hg).symm⟩

#print axioms conjugacy
end Arche.Lessons.Sylow.FixedAmongConjugates
