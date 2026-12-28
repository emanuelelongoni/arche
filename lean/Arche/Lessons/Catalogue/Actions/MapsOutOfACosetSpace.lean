import Mathlib.GroupTheory.GroupAction.Hom
import Mathlib.GroupTheory.GroupAction.Quotient
import Mathlib.Tactic

/-! Equivariant maps out of `G/H` correspond to the points fixed by `H`. -/

namespace Arche.Lessons.Catalogue.Actions.MapsOutOfACosetSpace

open MulAction

variable {G X : Type*} [Group G] [MulAction G X] {H : Subgroup G}

/-- Part 1: the map `gH ↦ gx` for a point `x` fixed by `H`. -/
def mapOf (x : X) (hx : x ∈ fixedPoints H X) : G ⧸ H →[G] X where
  toFun := Quotient.lift (fun g : G => g • x) (by
    intro g g' e
    have e : g⁻¹ * g' ∈ H := QuotientGroup.leftRel_apply.mp e
    have fix : (g⁻¹ * g') • x = x := hx ⟨_, e⟩
    calc g • x = g • (g⁻¹ * g') • x := by rw [fix]
      _ = g' • x := by rw [← mul_smul, mul_inv_cancel_left])
  map_smul' k c := by
    induction c using QuotientGroup.induction_on with
    | H g => exact mul_smul k g x

lemma mapOf_apply (x : X) (hx : x ∈ fixedPoints H X) (g : G) :
    mapOf x hx (g : G ⧸ H) = g • x := rfl

/-- Part 2: the image of the base coset is fixed by `H`. -/
lemma base_fixed (f : G ⧸ H →[G] X) : f ((1 : G) : G ⧸ H) ∈ fixedPoints H X := by
  intro h
  change (h : G) • f ((1 : G) : G ⧸ H) = _
  rw [← map_smul]
  congr 1
  change (((h : G) * 1 : G) : G ⧸ H) = _
  exact (QuotientGroup.eq.mpr (by simp)).symm

lemma determined (f : G ⧸ H →[G] X) (g : G) : f (g : G ⧸ H) = g • f ((1 : G) : G ⧸ H) := by
  rw [← map_smul]
  congr 1
  change _ = ((g * 1 : G) : G ⧸ H)
  rw [mul_one]

lemma ext_coset {f f' : G ⧸ H →[G] X} (h : ∀ g : G, f (g : G ⧸ H) = f' (g : G ⧸ H)) : f = f' := by
  ext c
  induction c using QuotientGroup.induction_on with
  | H g => exact h g

/-- Part 3: the stabiliser of `aK` is `aKa⁻¹`. -/
lemma coset_fixed (K : Subgroup G) (a : G) :
    ((a : G ⧸ K) ∈ fixedPoints H (G ⧸ K)) ↔ ∀ h ∈ H, a⁻¹ * h * a ∈ K := by
  have one (h : G) : h • (a : G ⧸ K) = a ↔ a⁻¹ * h * a ∈ K := by
    change ((h * a : G) : G ⧸ K) = a ↔ _
    rw [eq_comm, QuotientGroup.eq, mul_assoc]
  exact ⟨fun f h hh => (one h).mp (f ⟨h, hh⟩), fun f h => (one h).mpr (f h h.2)⟩

/-- Atom: `grp.actions.maps-between-coset-spaces.proof-determined-by-the-image-of-the-base-coset`.
The base coset `H` is the class of `1`. -/
theorem maps_out_of_a_coset_space (G : Type*) [Group G] (H : Subgroup G) :
    (∀ (X : Type*) [MulAction G X],
      (∀ x ∈ fixedPoints H X, ∃ f : G ⧸ H →[G] X, ∀ g : G, f (g : G ⧸ H) = g • x) ∧
      (∀ f : G ⧸ H →[G] X, ∀ g : G, f (g : G ⧸ H) = g • f ((1 : G) : G ⧸ H)) ∧
      ∃ fixed : ∀ f : G ⧸ H →[G] X, f ((1 : G) : G ⧸ H) ∈ fixedPoints H X,
        Function.Bijective fun f : G ⧸ H →[G] X =>
          (⟨f ((1 : G) : G ⧸ H), fixed f⟩ : fixedPoints H X)) ∧
    ∀ K : Subgroup G,
      (∀ a : G, ((a : G ⧸ K) ∈ fixedPoints H (G ⧸ K)) ↔ ∀ h ∈ H, a⁻¹ * h * a ∈ K) ∧
      (∀ a : G, (∀ h ∈ H, a⁻¹ * h * a ∈ K) →
        ∃! f : G ⧸ H →[G] G ⧸ K, ∀ g : G, f (g : G ⧸ H) = ((g * a : G) : G ⧸ K)) ∧
      (∀ f : G ⧸ H →[G] G ⧸ K, ∃! c : G ⧸ K, ∃ a : G, (a : G ⧸ K) = c ∧
        (∀ h ∈ H, a⁻¹ * h * a ∈ K) ∧ ∀ g : G, f (g : G ⧸ H) = ((g * a : G) : G ⧸ K)) ∧
      (Nonempty (G ⧸ H →[G] G ⧸ K) ↔
        ∃ a : G, H ≤ K.map (MulAut.conj a).toMonoidHom) := by
  refine ⟨fun X _ => ⟨fun x hx => ⟨mapOf x hx, mapOf_apply x hx⟩, determined, base_fixed, ?_, ?_⟩,
    fun K => ⟨coset_fixed K, ?_, ?_, ?_⟩⟩
  · intro f f' e
    have e : f ((1 : G) : G ⧸ H) = f' ((1 : G) : G ⧸ H) := congrArg Subtype.val e
    exact ext_coset fun g => by rw [determined f, determined f', e]
  · rintro ⟨x, hx⟩
    exact ⟨mapOf x hx, Subtype.ext (one_smul G x)⟩
  · intro a ha
    refine ⟨mapOf (a : G ⧸ K) ((coset_fixed K a).mpr ha), fun g => rfl, fun f hf => ?_⟩
    exact ext_coset fun g => hf g
  · intro f
    obtain ⟨a, ha⟩ := QuotientGroup.mk_surjective (f ((1 : G) : G ⧸ H))
    refine ⟨a, ⟨a, rfl, (coset_fixed K a).mp ?_, fun g => ?_⟩, ?_⟩
    · have := base_fixed f
      rwa [← ha] at this
    · rw [determined f, ← ha]
      rfl
    · rintro _ ⟨b, rfl, -, hb⟩
      have := hb 1
      rw [one_mul] at this
      exact this.symm.trans ha.symm
  · have conj (a : G) : (∀ h ∈ H, a⁻¹ * h * a ∈ K) ↔ H ≤ K.map (MulAut.conj a).toMonoidHom := by
      refine forall₂_congr fun h _ => ?_
      constructor
      · intro m
        refine ⟨_, m, ?_⟩
        change a * (a⁻¹ * h * a) * a⁻¹ = h
        group
      · rintro ⟨k, hk, rfl⟩
        change a⁻¹ * (a * k * a⁻¹) * a ∈ K
        have : a⁻¹ * (a * k * a⁻¹) * a = k := by group
        rwa [this]
    constructor
    · rintro ⟨f⟩
      obtain ⟨a, ha⟩ := QuotientGroup.mk_surjective (f ((1 : G) : G ⧸ H))
      have := base_fixed f
      rw [← ha] at this
      exact ⟨a, (conj a).mp ((coset_fixed K a).mp this)⟩
    · rintro ⟨a, ha⟩
      exact ⟨mapOf (a : G ⧸ K) ((coset_fixed K a).mpr ((conj a).mpr ha))⟩

end Arche.Lessons.Catalogue.Actions.MapsOutOfACosetSpace
