import Mathlib.GroupTheory.Nilpotent
import Mathlib.Tactic

/-!
# The class of a group and the class of its inner automorphism group

`Inn G` is the image of `x ↦ c_x`, where `c_x g = x g x⁻¹`, inside the automorphism group.
Mathlib gives a group that is not nilpotent the class `0`, so "class at most `c`" is always written
together with nilpotency.
-/

namespace Arche.Lessons.Nilpotent.ClassOfInnerAutomorphisms

open Subgroup
open scoped commutatorElement

variable (G : Type*) [Group G]

/-- The group of inner automorphisms. -/
abbrev Inn : Subgroup (MulAut G) := (MulAut.conj : G →* MulAut G).range

/-- Nilpotent of class at most `c`. -/
def ClassAtMost (G : Type*) [Group G] (c : ℕ) : Prop :=
  Group.IsNilpotent G ∧ Group.nilpotencyClass G ≤ c

variable {G}

/-- Class at most `c` means `γ_{c+1} = 1`; Mathlib numbers the lower series from `0`. -/
theorem classAtMost_iff (c : ℕ) :
    ClassAtMost G c ↔ (⊤ : Subgroup G).lowerCentralSeries c = ⊥ := by
  constructor
  · rintro ⟨hn, h⟩
    exact lowerCentralSeries_eq_bot_iff_nilpotencyClass_le.2 h
  · intro h
    have hn : Group.IsNilpotent G := nilpotent_iff_lowerCentralSeries.2 ⟨c, h⟩
    exact ⟨hn, lowerCentralSeries_eq_bot_iff_nilpotencyClass_le.1 h⟩

theorem classAtMost_one_iff : ClassAtMost G 1 ↔ ∀ x y : G, x * y = y * x := by
  rw [classAtMost_iff, lowerCentralSeries_one_eq_bot_iff]
  exact ⟨fun h => h.is_comm.comm, fun h => ⟨⟨h⟩⟩⟩

theorem conj_eq_one_iff (z : G) : MulAut.conj z = 1 ↔ z ∈ center G := by
  rw [mem_center_iff, MulEquiv.ext_iff]
  refine forall_congr' fun g => ?_
  rw [MulAut.conj_apply, MulAut.one_apply, mul_inv_eq_iff_eq_mul, eq_comm]

/-- `γ_{c+2} = 1` says that `γ_{c+1}` is central. -/
theorem series_succ_eq_bot_iff (c : ℕ) :
    (⊤ : Subgroup G).lowerCentralSeries (c + 1) = ⊥ ↔
      (⊤ : Subgroup G).lowerCentralSeries c ≤ center G := by
  rw [lowerCentralSeries_succ, commutator_eq_bot_iff_le_centralizer, coe_top, centralizer_univ]

/-! ### Through the central quotient -/

/-- `Inn G` is a copy of `G/Z(G)`. -/
noncomputable def quotientEquivInn : G ⧸ center G ≃* Inn G :=
  (QuotientGroup.quotientMulEquivOfEq (by
    ext z; rw [MonoidHom.mem_ker, conj_eq_one_iff])).trans
    (QuotientGroup.quotientKerEquivRange (MulAut.conj : G →* MulAut G))

/-- Isomorphic groups have the same class. -/
theorem classAtMost_congr {H : Type*} [Group H] (e : G ≃* H) (c : ℕ) :
    ClassAtMost G c ↔ ClassAtMost H c := by
  have key : ((⊤ : Subgroup G).lowerCentralSeries c).map e.toMonoidHom =
      (⊤ : Subgroup H).lowerCentralSeries c := by
    rw [map_lowerCentralSeries, map_top_of_surjective _ e.surjective]
  rw [classAtMost_iff, classAtMost_iff, ← key, map_eq_bot_iff_of_injective _ e.injective]

/-- The two directions for `G/Z(G)`. -/
theorem classAtMost_quotient_center (c : ℕ) :
    ClassAtMost G (c + 1) ↔ ClassAtMost (G ⧸ center G) c := by
  constructor
  · intro h
    rw [classAtMost_iff, series_succ_eq_bot_iff] at h
    rw [classAtMost_iff, ← map_top_of_surjective _ (QuotientGroup.mk'_surjective (center G)),
      ← map_lowerCentralSeries, Subgroup.map_eq_bot_iff, QuotientGroup.ker_mk']
    exact h
  · rintro ⟨hn, h⟩
    have hk : (QuotientGroup.mk' (center G)).ker ≤ center G := (QuotientGroup.ker_mk' _).le
    exact ⟨isNilpotent_of_ker_le_center _ hk,
      (Group.nilpotencyClass_le_of_ker_le_center _ hk).trans (Nat.add_le_add_right h 1)⟩

/-- Certifies `grp.nilpotent.class-via-inner-automorphisms.proof-through-the-central-quotient`. -/
theorem through_the_central_quotient (G : Type*) [Group G] :
    (∀ c : ℕ, ClassAtMost G (c + 1) ↔ ClassAtMost (Inn G) c) ∧
    (Group.IsNilpotent G ↔ Group.IsNilpotent (Inn G)) ∧
    [ClassAtMost G 2, ∀ a b : Inn G, a * b = b * a, commutator G ≤ center G].TFAE ∧
    ((∀ x y : G, x * y = y * x) ↔ ∀ x : G, MulAut.conj x = 1) := by
  have main (c : ℕ) : ClassAtMost G (c + 1) ↔ ClassAtMost (Inn G) c :=
    (classAtMost_quotient_center c).trans (classAtMost_congr quotientEquivInn c)
  refine ⟨main, ⟨fun h => ?_, fun h => ?_⟩, ?_, ?_⟩
  · exact ((main _).1 ⟨h, Nat.le_succ _⟩).1
  · exact ((main _).2 ⟨h, le_rfl⟩).1
  · tfae_have 1 ↔ 2 := (main 1).trans classAtMost_one_iff
    tfae_have 1 ↔ 3 := by
      rw [classAtMost_quotient_center 1, classAtMost_one_iff,
        ← Normal.quotient_commutative_iff_commutator_le]
      exact ⟨fun h => ⟨⟨h⟩⟩, fun h => h.is_comm.comm⟩
    tfae_finish
  · rw [← classAtMost_one_iff, main 0, classAtMost_iff, lowerCentralSeries_zero]
    constructor
    · intro h x
      have hx : (⟨_, x, rfl⟩ : Inn G) ∈ (⊤ : Subgroup (Inn G)) := mem_top _
      rw [h, mem_bot] at hx
      exact congrArg Subtype.val hx
    · intro h
      rw [eq_bot_iff]
      rintro ⟨_, x, rfl⟩ -
      exact mem_bot.2 (Subtype.ext (h x))

/-! ### Composing conjugations -/

/-- Certifies `grp.nilpotent.class-via-inner-automorphisms.proof-compose-conjugations`: the class-two
clause, from `c_x c_y = c_{xy}` alone. -/
theorem compose_conjugations (G : Type*) [Group G] :
    [∀ a b : Inn G, a * b = b * a, commutator G ≤ center G, ClassAtMost G 2].TFAE := by
  -- the commutator of two inner automorphisms is inner, defined by a commutator
  have compose (x y : G) :
      MulAut.conj x * MulAut.conj y * (MulAut.conj x)⁻¹ * (MulAut.conj y)⁻¹
        = MulAut.conj (x * y * x⁻¹ * y⁻¹) := by simp only [map_mul, map_inv]
  tfae_have 1 ↔ 2 := by
    have step : (∀ a b : Inn G, a * b = b * a) ↔ ∀ x y : G, x * y * x⁻¹ * y⁻¹ ∈ center G := by
      simp only [← conj_eq_one_iff, ← compose]
      constructor
      · intro h x y
        have := congrArg Subtype.val (h ⟨_, x, rfl⟩ ⟨_, y, rfl⟩)
        exact commutatorElement_eq_one_iff_mul_comm.2 this
      · rintro h ⟨_, x, rfl⟩ ⟨_, y, rfl⟩
        exact Subtype.ext (commutatorElement_eq_one_iff_mul_comm.1 (h x y))
    rw [step, commutator_eq_closure, closure_le]
    constructor
    · rintro h _ ⟨x, y, rfl⟩
      exact h x y
    · exact fun h x y => h ⟨x, y, rfl⟩
  tfae_have 2 ↔ 3 := by
    rw [classAtMost_iff, series_succ_eq_bot_iff, top_lowerCentralSeries_one]
  tfae_finish

end Arche.Lessons.Nilpotent.ClassOfInnerAutomorphisms
