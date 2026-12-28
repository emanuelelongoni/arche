import Mathlib.GroupTheory.Coset.Card
import Mathlib.GroupTheory.GroupAction.Quotient
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Tactic

/-!
# The partition into cosets, inversion of cosets, and Lagrange's theorem by a free action

A left coset is the set `g • H`, a right coset is the set `op g • H`, and the coset spaces are sets
of subsets of the group. Nothing is assumed finite unless it is said.
-/

namespace Arche.Lessons.GroupProofs.Cosets.CosetPartitionInversion

open MulOpposite
open scoped Pointwise

variable {G : Type*} [Group G]

/-- The set of left cosets of `H`, each a subset of the group. -/
def LeftCosets (H : Subgroup G) : Set (Set G) := Set.range fun g : G => g • (H : Set G)

/-- The set of right cosets of `H`, each a subset of the group. -/
def RightCosets (H : Subgroup G) : Set (Set G) := Set.range fun g : G => op g • (H : Set G)

/-- An element of a coset represents it. -/
theorem coset_eq_of_mem (H : Subgroup G) {a t : G} (ht : t ∈ a • (H : Set G)) :
    a • (H : Set G) = t • (H : Set G) :=
  (leftCoset_eq_iff H).mpr ((mem_leftCoset_iff a).mp ht)

/-- `grp.cosets.left-cosets-partition.proof`. The blocks are non-empty, they cover the group, and
two different blocks are disjoint. As in the prose, `e ∈ H` puts `a` into `aH`, and a common element
`t` of `aH` and `bH` identifies both with `tH`. -/
theorem left_cosets_partition (H : Subgroup G) :
    (∀ C ∈ LeftCosets H, C.Nonempty) ∧ ⋃₀ LeftCosets H = Set.univ ∧
      ∀ C ∈ LeftCosets H, ∀ D ∈ LeftCosets H, C ≠ D → Disjoint C D := by
  have own (a : G) : a ∈ a • (H : Set G) := ⟨1, H.one_mem, mul_one a⟩
  refine ⟨?_, ?_, ?_⟩
  · rintro _ ⟨a, rfl⟩
    exact ⟨a, own a⟩
  · exact Set.eq_univ_of_forall fun a => ⟨_, ⟨a, rfl⟩, own a⟩
  · rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩ different
    refine Set.disjoint_left.mpr fun t ha hb => different ?_
    exact (coset_eq_of_mem H ha).trans (coset_eq_of_mem H hb).symm

/-- The claim of `grp.cosets.left-right-bijection`: the formula for the set of inverses of `gH`, the
bijection `C ↦ C⁻¹` between the two coset spaces, and the equality of their cardinals. -/
def LeftRightClaim (H : Subgroup G) : Prop :=
  (∀ g : G, (g • (H : Set G))⁻¹ = op g⁻¹ • (H : Set G)) ∧
  Set.BijOn (fun C : Set G => C⁻¹) (LeftCosets H) (RightCosets H) ∧
  Cardinal.mk (LeftCosets H) = Cardinal.mk (RightCosets H)

/-- The two criteria for equality of cosets reduce to the same membership. -/
theorem representatives_agree (H : Subgroup G) (a b : G) :
    a • (H : Set G) = b • (H : Set G) ↔ op a⁻¹ • (H : Set G) = op b⁻¹ • (H : Set G) := by
  calc a • (H : Set G) = b • (H : Set G) ↔ a⁻¹ * b ∈ H := leftCoset_eq_iff H
    _ ↔ a⁻¹ * (b⁻¹)⁻¹ ∈ H := by rw [inv_inv]
    _ ↔ op b⁻¹ • (H : Set G) = op a⁻¹ • (H : Set G) := (rightCoset_eq_iff H).symm
    _ ↔ _ := eq_comm

/-- The map `φ` on left cosets, defined by a representative. -/
noncomputable def byRepresentative (H : Subgroup G) (C : LeftCosets H) : RightCosets H :=
  ⟨op (C.2.choose)⁻¹ • (H : Set G), _, rfl⟩

/-- `φ` is well defined: every name `a` of the coset gives the value `H a⁻¹`. -/
theorem byRepresentative_apply (H : Subgroup G) (a : G) :
    byRepresentative H ⟨a • (H : Set G), a, rfl⟩ = ⟨op a⁻¹ • (H : Set G), a⁻¹, rfl⟩ := by
  have any : ∃ g : G, g • (H : Set G) = a • (H : Set G) := ⟨a, rfl⟩
  exact Subtype.ext ((representatives_agree H _ _).mp any.choose_spec)

theorem byRepresentative_bijective (H : Subgroup G) : Function.Bijective (byRepresentative H) := by
  constructor
  · rintro ⟨_, a, rfl⟩ ⟨_, b, rfl⟩ same
    have same' := (byRepresentative_apply H a).symm.trans (same.trans (byRepresentative_apply H b))
    exact Subtype.ext ((representatives_agree H a b).mpr (congrArg Subtype.val same'))
  · rintro ⟨_, c, rfl⟩
    refine ⟨⟨c⁻¹ • (H : Set G), c⁻¹, rfl⟩, (byRepresentative_apply H c⁻¹).trans (Subtype.ext ?_)⟩
    change op c⁻¹⁻¹ • (H : Set G) = op c • (H : Set G)
    rw [inv_inv]

/-- `grp.cosets.left-right-bijection.proof-check-representatives`. The map `φ(aH) = H a⁻¹` is
defined on representatives; the two coset criteria show that it is well defined and injective, and
`Hc = φ(c⁻¹H)` that it is onto. The last remark of the prose identifies it with set inversion. -/
theorem left_right_bijection_by_representatives (H : Subgroup G) : LeftRightClaim H := by
  have inverses (a : G) : (a • (H : Set G))⁻¹ = op a⁻¹ • (H : Set G) := by
    ext x
    constructor
    · rintro ⟨h, hh, eq⟩
      have eq' : a * h = x⁻¹ := eq
      exact ⟨h⁻¹, H.inv_mem hh, by
        change h⁻¹ * a⁻¹ = x
        rw [← mul_inv_rev, eq', inv_inv]⟩
    · rintro ⟨h, hh, eq⟩
      have eq' : h * a⁻¹ = x := eq
      exact ⟨h⁻¹, H.inv_mem hh, by
        change a * h⁻¹ = x⁻¹
        rw [← eq', mul_inv_rev, inv_inv]⟩
  have isInversion (C : LeftCosets H) : (byRepresentative H C : Set G) = (C : Set G)⁻¹ := by
    obtain ⟨_, a, rfl⟩ := C
    exact (congrArg Subtype.val (byRepresentative_apply H a)).trans (inverses a).symm
  obtain ⟨injective, onto⟩ := byRepresentative_bijective H
  refine ⟨inverses, ⟨?_, ?_, ?_⟩,
    Cardinal.mk_congr (Equiv.ofBijective _ (byRepresentative_bijective H))⟩
  · intro C hC
    have := (byRepresentative H ⟨C, hC⟩).2
    rwa [isInversion] at this
  · intro C hC D hD same
    have : byRepresentative H ⟨C, hC⟩ = byRepresentative H ⟨D, hD⟩ :=
      Subtype.ext (by rw [isInversion, isInversion]; exact same)
    exact congrArg Subtype.val (injective this)
  · intro D hD
    obtain ⟨C, hC⟩ := onto ⟨D, hD⟩
    exact ⟨C, C.2, (isInversion C).symm.trans (congrArg Subtype.val hC)⟩

/-- `grp.cosets.left-right-bijection.proof-inversion-swaps-sides`. The rules for products of subsets
give `(gH)⁻¹ = H⁻¹g⁻¹ = Hg⁻¹` and `(Hg)⁻¹ = g⁻¹H`; set inversion is its own inverse, so it is a
bijection from each coset space to the other, and no representative is chosen. -/
theorem left_right_bijection_by_set_inversion (H : Subgroup G) : LeftRightClaim H := by
  have left (g : G) : g • (H : Set G) = {g} * (H : Set G) := Set.singleton_mul.symm
  have right (g : G) : op g • (H : Set G) = (H : Set G) * {g} := Set.mul_singleton.symm
  have invLeft (g : G) : (g • (H : Set G))⁻¹ = op g⁻¹ • (H : Set G) := by
    rw [left, right, mul_inv_rev, inv_coe_set, Set.inv_singleton]
  have invRight (g : G) : (op g • (H : Set G))⁻¹ = g⁻¹ • (H : Set G) := by
    rw [left, right, mul_inv_rev, inv_coe_set, Set.inv_singleton]
  have there : Set.MapsTo (fun C : Set G => C⁻¹) (LeftCosets H) (RightCosets H) := by
    rintro _ ⟨g, rfl⟩
    exact ⟨g⁻¹, (invLeft g).symm⟩
  have back : Set.MapsTo (fun C : Set G => C⁻¹) (RightCosets H) (LeftCosets H) := by
    rintro _ ⟨g, rfl⟩
    exact ⟨g⁻¹, (invRight g).symm⟩
  have bijection : Set.BijOn (fun C : Set G => C⁻¹) (LeftCosets H) (RightCosets H) :=
    Set.InvOn.bijOn ⟨fun C _ => inv_inv C, fun C _ => inv_inv C⟩ there back
  exact ⟨invLeft, bijection, Cardinal.mk_congr (bijection.equiv _)⟩

/-- Sorting a finite set into fibres of equal size. -/
theorem card_of_equal_fibres {A B : Type*} [Finite A] [Finite B] (f : A → B) (n : ℕ)
    (size : ∀ b, Nat.card {a // f a = b} = n) : Nat.card A = Nat.card B * n := by
  classical
  let : Fintype B := Fintype.ofFinite B
  rw [← Nat.card_congr (Equiv.sigmaFiberEquiv f), Nat.card_sigma]
  simp [size, Nat.card_eq_fintype_card]

/-- The counting form of the orbit-stabiliser theorem, by counting the fibres of `m ↦ m • x`. -/
theorem orbit_stabiliser_count {M X : Type*} [Group M] [Finite M] [MulAction M X] (x : X) :
    Nat.card M = Nat.card (MulAction.orbit M x) * Nat.card (MulAction.stabilizer M x) := by
  let f : M → MulAction.orbit M x := fun m => ⟨m • x, m, rfl⟩
  have onto : Function.Surjective f := by
    rintro ⟨_, m, rfl⟩
    exact ⟨m, rfl⟩
  have : Finite (MulAction.orbit M x) := Finite.of_surjective f onto
  refine card_of_equal_fibres f _ fun y => ?_
  obtain ⟨h, rfl⟩ := onto y
  refine Nat.card_congr
    { toFun := fun g => ⟨h⁻¹ * g.1, ?_⟩
      invFun := fun k => ⟨h * k.1, Subtype.ext ?_⟩
      left_inv := fun g => Subtype.ext (mul_inv_cancel_left h g.1)
      right_inv := fun k => Subtype.ext (inv_mul_cancel_left h k.1) }
  · have same : g.1 • x = h • x := congrArg Subtype.val g.2
    rw [MulAction.mem_stabilizer_iff, mul_smul, same, inv_smul_smul]
  · change (h * k.1) • x = h • x
    rw [mul_smul, MulAction.mem_stabilizer_iff.mp k.2]

/-- `grp.cosets.lagrange.proof-free-action`. `H` acts on the set `G` by `h • g = hg`. The orbits are
the right cosets and the stabilisers are trivial, so each orbit has `|H|` elements; the orbits
partition `G`, which counts the right cosets, and the bijection between left and right cosets
transfers the count to the left cosets. -/
theorem lagrange_by_free_action [Finite G] (H : Subgroup G) :
    (Equivalence fun a b : G => a⁻¹ * b ∈ H) ∧
    (∀ a : G, {b : G | a⁻¹ * b ∈ H} = a • (H : Set G)) ∧
    (∀ a b : G, a⁻¹ * b ∈ H ↔ a • (H : Set G) = b • (H : Set G)) ∧
    Nat.card G = Nat.card (LeftCosets H) * Nat.card H ∧
    Nat.card H ∣ Nat.card G ∧
    Nat.card (LeftCosets H) = Nat.card G / Nat.card H ∧
    Nat.card (RightCosets H) = Nat.card G / Nat.card H := by
  have criterion (a b : G) : a⁻¹ * b ∈ H ↔ a • (H : Set G) = b • (H : Set G) :=
    (leftCoset_eq_iff H).symm
  -- the action by left multiplication
  have action (h : H) (g : G) : h • g = (h : G) * g := rfl
  have orbit (g : G) : MulAction.orbit H g = op g • (H : Set G) := by
    ext x
    exact ⟨fun ⟨h, eq⟩ => ⟨h, h.2, eq⟩, fun ⟨h, hh, eq⟩ => ⟨⟨h, hh⟩, eq⟩⟩
  have free (g : G) : MulAction.stabilizer H g = ⊥ := by
    refine (Subgroup.eq_bot_iff_forall _).mpr fun h fixes => Subtype.ext ?_
    have eq : (h : G) * g = g := (action h g).symm.trans (MulAction.mem_stabilizer_iff.mp fixes)
    exact mul_eq_right.mp eq
  have orbitSize (g : G) : Nat.card (MulAction.orbit H g) = Nat.card H := by
    have count := orbit_stabiliser_count (M := H) g
    rw [free, Subgroup.card_bot, mul_one] at count
    exact count.symm
  -- the orbits partition the group
  have rightCount : Nat.card G = Nat.card (RightCosets H) * Nat.card H := by
    have : Finite (RightCosets H) := Set.finite_range _
    refine card_of_equal_fibres (fun g : G => (⟨op g • (H : Set G), g, rfl⟩ : RightCosets H)) _ ?_
    rintro ⟨_, a, rfl⟩
    rw [← orbitSize a]
    refine Nat.card_congr (Equiv.subtypeEquivRight fun g => ?_)
    refine Subtype.ext_iff.trans ?_
    change op g • (H : Set G) = op a • (H : Set G) ↔ _
    rw [← orbit, ← orbit]
    exact MulAction.orbit_eq_iff
  have sides : Nat.card (LeftCosets H) = Nat.card (RightCosets H) :=
    congrArg Cardinal.toNat (left_right_bijection_by_set_inversion H).2.2
  have leftCount : Nat.card G = Nat.card (LeftCosets H) * Nat.card H := by rw [sides, rightCount]
  have right : Nat.card (RightCosets H) = Nat.card G / Nat.card H :=
    (Nat.div_eq_of_eq_mul_left Nat.card_pos rightCount).symm
  refine ⟨⟨fun a => (criterion a a).mpr rfl, fun h => ?_, fun h k => ?_⟩, fun a => ?_, criterion,
    leftCount, ⟨_, rightCount.trans (mul_comm _ _)⟩, sides.trans right, right⟩
  · exact (criterion _ _).mpr ((criterion _ _).mp h).symm
  · exact (criterion _ _).mpr (((criterion _ _).mp h).trans ((criterion _ _).mp k))
  · exact Set.ext fun b => (mem_leftCoset_iff a).symm

/-- `grp.cosets.index.proof-inversion-bijection`. The rule `C ↦ C⁻¹`, which sends `gH` to `Hg⁻¹`, is
a bijection between the two sets of cosets, so they have the same cardinal. The closing remark of
the proof, the value `|G| / |H|` for a finite group, is included. -/
theorem index_left_right (H : Subgroup G) :
    Cardinal.mk (LeftCosets H) = Cardinal.mk (RightCosets H) ∧
    (Finite G → Nat.card (LeftCosets H) = Nat.card G / Nat.card H) := by
  have bijection := (left_right_bijection_by_representatives H).2.1
  refine ⟨Cardinal.mk_congr (Equiv.ofBijective
    (fun C : LeftCosets H => (⟨(C : Set G)⁻¹, bijection.mapsTo C.2⟩ : RightCosets H)) ⟨?_, ?_⟩), ?_⟩
  · exact fun C D same => Subtype.ext (bijection.injOn C.2 D.2 (congrArg Subtype.val same))
  · rintro ⟨D, hD⟩
    obtain ⟨C, hC, eq⟩ := bijection.surjOn hD
    exact ⟨⟨C, hC⟩, Subtype.ext eq⟩
  · intro finite
    exact (lagrange_by_free_action H).2.2.2.2.2.1

end Arche.Lessons.GroupProofs.Cosets.CosetPartitionInversion
