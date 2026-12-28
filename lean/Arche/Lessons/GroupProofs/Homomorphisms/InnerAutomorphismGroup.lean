import Arche.Lessons.GroupProofs.Cosets.QuotientsByCentreAndCyclic
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.Tactic

/-!
# The group of inner automorphisms

`Inn G` is the image of the homomorphism that sends `g` to conjugation by `g`. It is normal in the group of
automorphisms and isomorphic to the quotient by the centre, once by the first isomorphism theorem and once by
building the map on cosets. It is never cyclic unless it is trivial, again with two proofs.
-/

namespace Arche.Lessons.GroupProofs.Homomorphisms.InnerAutomorphismGroup

open Subgroup

/-- Conjugation by `g`, as an automorphism: `c g x = g * x * g⁻¹`. -/
abbrev c {G : Type*} [Group G] : G →* MulAut G := MulAut.conj

/-- The inner automorphisms, as the image of `c`. -/
def Inn (G : Type*) [Group G] : Subgroup (MulAut G) := (c : G →* MulAut G).range

/-- The conjugation by `g`, as an element of `Inn G`. -/
def inn {G : Type*} [Group G] (g : G) : Inn G := ⟨c g, g, rfl⟩

/-- Part 3 of the atom on conjugations: `c g` is the identity exactly when `g` is central. -/
theorem c_eq_one_iff {G : Type*} [Group G] (g : G) : c g = 1 ↔ g ∈ center G := by
  rw [mem_center_iff]
  constructor
  · intro h x
    have hx : g * x * g⁻¹ = x := DFunLike.congr_fun h x
    exact (mul_inv_eq_iff_eq_mul.mp hx).symm
  · intro h
    ext x
    change g * x * g⁻¹ = x
    rw [← h x, mul_inv_cancel_right]

/-- `Inn G` is trivial exactly when every conjugation is the identity, that is, when every element is
central, that is, when `G` is abelian. -/
theorem inn_trivial_iff (G : Type*) [Group G] :
    Subsingleton (Inn G) ↔ ∀ x y : G, x * y = y * x := by
  have h₁ : Subsingleton (Inn G) ↔ ∀ g : G, c g = 1 := by
    constructor
    · intro _ g
      exact congrArg Subtype.val (Subsingleton.elim (inn g) 1)
    · rintro h
      refine ⟨?_⟩
      rintro ⟨_, a, rfl⟩ ⟨_, b, rfl⟩
      exact Subtype.ext ((h a).trans (h b).symm)
  rw [h₁]
  simp only [c_eq_one_iff, mem_center_iff]
  exact forall_comm

/-! ## The quotient by the centre -/

/-- `grp.homs.inner-automorphisms.proof-first-isomorphism`. The image of a homomorphism is a subgroup; the
computation `f (a * y * a⁻¹) = f a * x * (f a)⁻¹` for `y = f⁻¹ x`; and the first isomorphism theorem for `c`
as a map onto `Inn G`, whose kernel is the centre. -/
theorem inner_automorphisms (G : Type*) [Group G] :
    ((Inn G : Set (MulAut G)) = {φ | ∃ g : G, ∀ x, φ x = g * x * g⁻¹}) ∧
    ((∀ (f : MulAut G) (a : G), f * c a * f⁻¹ = c (f a)) ∧
      (∀ f : MulAut G, (fun φ : MulAut G => f * φ * f⁻¹) '' (Inn G : Set (MulAut G)) = Inn G) ∧
      (Inn G).Normal) ∧
    ((∃ θ : G ⧸ center G ≃* Inn G, ∀ g : G, (θ (g : G ⧸ center G) : MulAut G) = c g) ∧
      (Finite G → Nat.card (Inn G) = Nat.card G / Nat.card (center G)) ∧
      (center G = ⊥ → ∃ e : G ≃* Inn G, ∀ g : G, (e g : MulAut G) = c g)) := by
  have conj (f : MulAut G) (a : G) : f * c a * f⁻¹ = c (f a) := by
    ext x
    obtain ⟨y, rfl⟩ := f.surjective x
    change f (a * f⁻¹ (f y) * a⁻¹) = f a * f y * (f a)⁻¹
    rw [MulAut.inv_apply_self, map_mul, map_mul, map_inv]
  have stable (f : MulAut G) {φ : MulAut G} (h : φ ∈ Inn G) : f * φ * f⁻¹ ∈ Inn G := by
    obtain ⟨a, rfl⟩ := h
    exact ⟨f a, (conj f a).symm⟩
  let c₀ : G →* Inn G := c.rangeRestrict
  have surj : Function.Surjective c₀ := c.rangeRestrict_surjective
  have ker : c₀.ker = center G := by
    ext g
    rw [MonoidHom.mem_ker, ← c_eq_one_iff]
    exact Subtype.ext_iff
  have iso : ∃ θ : G ⧸ center G ≃* Inn G, ∀ g : G, (θ (g : G ⧸ center G) : MulAut G) = c g :=
    ⟨(QuotientGroup.quotientMulEquivOfEq ker.symm).trans
      (QuotientGroup.quotientKerEquivOfSurjective c₀ surj), fun _ => rfl⟩
  refine ⟨?_, ⟨conj, fun f => ?_, ⟨fun φ h f => stable f h⟩⟩, iso, fun _ => ?_, fun h => ?_⟩
  · ext φ
    constructor
    · rintro ⟨g, rfl⟩
      exact ⟨g, fun _ => rfl⟩
    · rintro ⟨g, h⟩
      exact ⟨g, MulEquiv.ext fun x => (h x).symm⟩
  · refine Set.Subset.antisymm ?_ fun φ h => ?_
    · rintro _ ⟨φ, h, rfl⟩
      exact stable f h
    · refine ⟨f⁻¹ * φ * f, ?_, by group⟩
      have := stable f⁻¹ h
      rwa [inv_inv] at this
  · obtain ⟨θ, -⟩ := iso
    rw [← Nat.card_congr θ.toEquiv, card_eq_card_quotient_mul_card_subgroup (center G),
      Nat.mul_div_cancel _ Nat.card_pos]
  · have inj : Function.Injective c₀ := (MonoidHom.ker_eq_bot_iff c₀).mp (ker.trans h)
    exact ⟨MulEquiv.ofBijective c₀ ⟨inj, surj⟩, fun _ => rfl⟩

/-- Two conjugations are equal exactly when the elements lie in the same coset of the centre. -/
theorem c_eq_c_iff {G : Type*} [Group G] (g h : G) :
    c g = c h ↔ (g : G ⧸ center G) = (h : G ⧸ center G) := by
  calc c g = c h ↔ (c h)⁻¹ * c g = 1 := by rw [inv_mul_eq_one, eq_comm]
    _ ↔ c (h⁻¹ * g) = 1 := by rw [map_mul, map_inv]
    _ ↔ h⁻¹ * g ∈ center G := c_eq_one_iff _
    _ ↔ (h : G ⧸ center G) = (g : G ⧸ center G) := QuotientGroup.eq.symm
    _ ↔ (g : G ⧸ center G) = (h : G ⧸ center G) := eq_comm

/-- `grp.homs.inner-automorphisms.proof-cosets-of-centre`. The map is defined on cosets by
`c_eq_c_iff` read from right to left, and is injective by `c_eq_c_iff` read from left to right. -/
theorem central_quotient_by_cosets (G : Type*) [Group G] :
    ∃ θ : G ⧸ center G ≃* Inn G, ∀ g : G, (θ (g : G ⧸ center G) : MulAut G) = c g := by
  let θ : G ⧸ center G → Inn G := Quotient.lift (inn (G := G)) fun g h hgh =>
    Subtype.ext ((c_eq_c_iff g h).mpr (Quotient.sound hgh))
  have val (g : G) : θ (g : G ⧸ center G) = inn g := rfl
  have inj : Function.Injective θ := by
    intro p q hpq
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective p
    obtain ⟨h, rfl⟩ := QuotientGroup.mk_surjective q
    exact (c_eq_c_iff g h).mp (congrArg Subtype.val hpq)
  have surj : Function.Surjective θ := by
    rintro ⟨_, g, rfl⟩
    exact ⟨g, rfl⟩
  have mul (p q : G ⧸ center G) : θ (p * q) = θ p * θ q := by
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective p
    obtain ⟨h, rfl⟩ := QuotientGroup.mk_surjective q
    rw [← QuotientGroup.mk_mul, val, val, val]
    exact Subtype.ext (map_mul c g h)
  exact ⟨{ Equiv.ofBijective θ ⟨inj, surj⟩ with map_mul' := mul }, fun _ => rfl⟩

/-! ## The inner automorphisms are never cyclic and non-trivial -/

/-- The whole claim: cyclic implies trivial, trivial means abelian, and no `Inn G` is cyclic of order
`n ≥ 2` or infinite cyclic. -/
def InnNotCyclic (G : Type*) [Group G] : Prop :=
  (IsCyclic (Inn G) → Subsingleton (Inn G)) ∧
  (Subsingleton (Inn G) ↔ ∀ x y : G, x * y = y * x) ∧
  (∀ n : ℕ, 2 ≤ n → IsEmpty (Inn G ≃* Multiplicative (ZMod n))) ∧
  IsEmpty (Inn G ≃* Multiplicative ℤ)

/-- The last two clauses follow from the first, since the groups named there are cyclic and not trivial. -/
theorem claim_of_abelian {G : Type*} [Group G]
    (h : IsCyclic (Inn G) → ∀ x y : G, x * y = y * x) : InnNotCyclic G := by
  have h' : IsCyclic (Inn G) → Subsingleton (Inn G) := fun hc => (inn_trivial_iff G).mpr (h hc)
  refine ⟨h', inn_trivial_iff G, fun n hn => ⟨fun e => ?_⟩, ⟨fun e => ?_⟩⟩
  · have : Fact (1 < n) := ⟨hn⟩
    have := h' (isCyclic_of_surjective e.symm e.symm.surjective)
    exact not_subsingleton (Multiplicative (ZMod n)) e.symm.toEquiv.subsingleton
  · have := h' (isCyclic_of_surjective e.symm e.symm.surjective)
    exact not_subsingleton (Multiplicative ℤ) e.symm.toEquiv.subsingleton

/-- `grp.homs.inn-not-cyclic.proof-through-central-quotient`. Cyclicity is carried to `G / Z(G)`, and a group
whose quotient by the centre is cyclic is abelian. -/
theorem inn_not_cyclic_through_quotient (G : Type*) [Group G] : InnNotCyclic G := by
  refine claim_of_abelian fun hc => ?_
  obtain ⟨θ, -⟩ := (inner_automorphisms G).2.2.1
  have : IsCyclic (G ⧸ center G) := isCyclic_of_surjective θ.symm θ.symm.surjective
  exact ((Cosets.QuotientsByCentreAndCyclic.cyclicCentreQuotient_by_powers G).1 this).1

/-- `grp.homs.inn-not-cyclic.proof-inside-inn`. If `c a` generates, then `x = a ^ m * z` and `y = a ^ n * w`
with `z` and `w` central, and both products are `a ^ (m + n) * z * w`. -/
theorem inn_not_cyclic_inside (G : Type*) [Group G] : InnNotCyclic G := by
  refine claim_of_abelian fun hc => ?_
  obtain ⟨⟨_, a, rfl⟩, ha⟩ := hc.exists_generator
  have split (x : G) : ∃ m : ℤ, ∃ z ∈ center G, x = a ^ m * z := by
    obtain ⟨m, hm⟩ := mem_zpowers_iff.mp (ha (inn x))
    have hm : (c a) ^ m = c x := congrArg Subtype.val hm
    refine ⟨m, a ^ (-m) * x, ?_, by group⟩
    rw [← c_eq_one_iff, zpow_neg, map_mul, map_inv, map_zpow, hm, inv_mul_cancel]
  intro x y
  obtain ⟨m, z, hz, rfl⟩ := split x
  obtain ⟨n, w, hw, rfl⟩ := split y
  rw [mem_center_iff] at hz hw
  calc a ^ m * z * (a ^ n * w) = a ^ m * (z * a ^ n) * w := by simp only [mul_assoc]
    _ = a ^ (m + n) * (z * w) := by rw [← hz, zpow_add]; simp only [mul_assoc]
    _ = a ^ (n + m) * (w * z) := by rw [add_comm, hw z]
    _ = a ^ n * (w * a ^ m) * z := by rw [← hw (a ^ m), zpow_add]; simp only [mul_assoc]
    _ = a ^ n * w * (a ^ m * z) := by simp only [mul_assoc]

end Arche.Lessons.GroupProofs.Homomorphisms.InnerAutomorphismGroup
