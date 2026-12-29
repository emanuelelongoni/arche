import Mathlib.GroupTheory.GroupAction.Quotient
import Mathlib.GroupTheory.Perm.Cycle.Type
import Mathlib.GroupTheory.SpecificGroups.Cyclic.Subgroup
import Mathlib.GroupTheory.Subgroup.Simple
import Mathlib.GroupTheory.Sylow

namespace Arche.Lessons.Astra.GrpFusionSmallGapsAlgebra1.Transfer

private lemma coset_sign {G : Type*} [Group G] [Finite G] (S : Sylow 2 G)
    (M : Subgroup G) (hMS : M ≤ S.toSubgroup) (hi : M.relIndex S.toSubgroup = 2)
    (t : G) (ht : orderOf t = 2) (avoid : ∀ g : G, g⁻¹ * t * g ∉ M) :
    ∃ χ : G →* ℤˣ, χ t = -1 := by
  classical
  let : Fintype (G ⧸ M) := Fintype.ofFinite _
  let action := MulAction.toPermHom G (G ⧸ M)
  have nofix (q : G ⧸ M) : action t q ≠ q := by
    refine Quotient.inductionOn q fun g h => ?_
    change ((t * g : G) : G ⧸ M) = (g : G ⧸ M) at h
    exact avoid g (by simpa only [mul_assoc] using QuotientGroup.eq.mp h.symm)
  have : IsEmpty (Function.fixedPoints (action t)) :=
    ⟨fun q => nofix q.val q.property⟩
  have emptyFixed : Fintype.card (Function.fixedPoints (action t)) = 0 :=
    Fintype.card_of_isEmpty
  have two : (action t) ^ 2 = 1 := by
    rw [← map_pow, ← ht, pow_orderOf_eq_one, map_one]
  have idx : Fintype.card (G ⧸ M) = 2 * S.toSubgroup.index := by
    rw [← Nat.card_eq_fintype_card, ← Subgroup.index, ← Subgroup.relIndex_mul_index hMS, hi]
  have odd : Odd S.toSubgroup.index := Nat.not_even_iff_odd.mp
    (fun h => S.not_dvd_index (even_iff_two_dvd.mp h))
  refine ⟨Equiv.Perm.sign.comp action, ?_⟩
  change Equiv.Perm.sign (action t) = -1
  rw [Equiv.Perm.sign_of_pow_two_eq_one two, emptyFixed, Nat.sub_zero,
    idx, Nat.mul_comm, Nat.mul_div_cancel _ (by decide : 0 < 2), odd.neg_one_pow]

/-- The kernel of the sign of the left-coset action has index two and excludes the involution. -/
private theorem thompsonTransfer {G : Type*} [Group G] [Finite G] (S : Sylow 2 G)
    (M : Subgroup G) (hMS : M ≤ S.toSubgroup) (hi : M.relIndex S.toSubgroup = 2)
    (t : G) (ht : orderOf t = 2) (avoid : ∀ g : G, g⁻¹ * t * g ∉ M) :
    ∃ N : Subgroup G, N.Normal ∧ N.index = 2 ∧ t ∉ N := by
  obtain ⟨χ, hχ⟩ := coset_sign S M hMS hi t ht avoid
  have onto : Function.Surjective χ := by
    intro u
    rcases Int.units_eq_one_or u with rfl | rfl
    · exact ⟨1, map_one χ⟩
    · exact ⟨t, hχ⟩
  refine ⟨χ.ker, inferInstance, ?_, ?_⟩
  · rw [Subgroup.index_ker, χ.range_eq_top.mpr onto, Subgroup.card_top,
      Nat.card_eq_fintype_card, Fintype.card_units_int]
  · simp [MonoidHom.mem_ker, hχ]

/-- In a nonabelian finite simple group the conjugacy class meets every such subgroup. -/
private theorem conjugate_in_simple {G : Type*} [Group G] [Finite G] [IsSimpleGroup G]
    (nonabelian : ¬ IsMulCommutative G) (S : Sylow 2 G)
    (M : Subgroup G) (hMS : M ≤ S.toSubgroup) (hi : M.relIndex S.toSubgroup = 2)
    (t : G) (ht : orderOf t = 2) :
    ∃ g : G, g⁻¹ * t * g ∈ M := by
  by_contra! h
  obtain ⟨N, hN, index, excludes⟩ := thompsonTransfer S M hMS hi t ht h
  have := hN
  have hn : N = ⊥ :=
    (IsSimpleGroup.eq_bot_or_eq_top_of_normal N).resolve_right (fun top => excludes (top ▸ trivial))
  have card : Nat.card G = 2 := by simpa [hn] using index
  exact nonabelian (isCyclic_of_prime_card card).isMulCommutative

/-- Thompson's index-two criterion together with its simple-group consequence. -/
theorem certificate {G : Type*} [Group G] [Finite G] (S : Sylow 2 G)
    (M : Subgroup G) (hMS : M ≤ S.toSubgroup) (hi : M.relIndex S.toSubgroup = 2)
    (t : G) (ht : orderOf t = 2) :
    ((∀ g : G, g⁻¹ * t * g ∉ M) → ∃ N : Subgroup G, N.Normal ∧ N.index = 2 ∧ t ∉ N) ∧
    (IsSimpleGroup G → ¬ IsMulCommutative G → ∃ g : G, g⁻¹ * t * g ∈ M) := by
  refine ⟨thompsonTransfer S M hMS hi t ht, ?_⟩
  intro simple nonabelian
  exact conjugate_in_simple nonabelian S M hMS hi t ht

end Arche.Lessons.Astra.GrpFusionSmallGapsAlgebra1.Transfer
