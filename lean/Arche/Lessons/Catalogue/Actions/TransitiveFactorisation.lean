import Mathlib.GroupTheory.GroupAction.Quotient
import Mathlib.GroupTheory.Index
import Mathlib.Tactic

/-! A subgroup `H` of a transitive group `G` is transitive exactly when `G = H G_x`. The general
statement by correcting an element of `G` by one of the stabiliser, and the finite one by counting
the orbit of `H`. -/

namespace Arche.Lessons.Catalogue.Actions.TransitiveFactorisation

open MulAction
open scoped Pointwise

/-- Transitive: the set is not empty and has a single orbit. -/
def Transitive (G X : Type*) [Group G] [MulAction G X] : Prop :=
  Nonempty X ∧ ∀ x y : X, ∃ g : G, g • x = y

variable {G X : Type*} [Group G] [MulAction G X]

/-- The orbit of `x` under `H` and the stabiliser of `x` in `H`, which is `H ∩ G_x`. -/
lemma orbitCount (H : Subgroup G) (x : X) :
    (orbit H x).ncard * Nat.card (H ⊓ stabilizer G x : Subgroup G) = Nat.card H := by
  have b : Nat.card (stabilizer H x) = Nat.card (H ⊓ stabilizer G x : Subgroup G) :=
    Nat.card_congr
      { toFun := fun k => ⟨k.val.val, k.val.property, k.property⟩
        invFun := fun k => ⟨⟨k.val, k.property.1⟩, k.property.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
  rw [← b, ← Nat.card_coe_set_eq, ← Nat.card_prod]
  exact Nat.card_congr (orbitProdStabilizerEquivGroup H x)

/-- The product formula `|HK| |H ∩ K| = |H| |K|`: `HK` is a union of cosets of `K`, and their
number is the size of the orbit of `K` under `H`. -/
lemma productCount (H K : Subgroup G) :
    ((H : Set G) * (K : Set G)).ncard * Nat.card (H ⊓ K : Subgroup G) =
      Nat.card H * Nat.card K := by
  have a := orbitCount H ((1 : G) : G ⧸ K)
  rw [stabilizer_quotient] at a
  have c : orbit H ((1 : G) : G ⧸ K) = (fun g : G => (g : G ⧸ K)) '' (H : Set G) := by
    ext y
    constructor
    · rintro ⟨h, rfl⟩
      exact ⟨h.val, h.property, congrArg _ (mul_one h.val).symm⟩
    · rintro ⟨h, hh, rfl⟩
      exact ⟨⟨h, hh⟩, congrArg (fun g : G => (g : G ⧸ K)) (mul_one h)⟩
  have b := Subgroup.card_mul_eq_card_subgroup_mul_card_quotient K (H : Set G)
  rw [Nat.card_coe_set_eq, Nat.card_coe_set_eq, ← c] at b
  rw [b, ← a]; ring

/-- The factorisation `G = H G_x`, an equality of sets. -/
def Factors (H : Subgroup G) (x : X) : Prop :=
  (H : Set G) * (stabilizer G x : Set G) = Set.univ

lemma factors_of_transitive {H : Subgroup G} (h : Transitive H X) :
    Transitive G X ∧ ∀ x : X, Factors H x := by
  refine ⟨⟨h.1, fun x y => ?_⟩, fun x => Set.eq_univ_of_forall fun g => ?_⟩
  · obtain ⟨k, hk⟩ := h.2 x y
    exact ⟨k.val, hk⟩
  · obtain ⟨k, hk⟩ := h.2 x (g • x)
    have e : k.val • x = g • x := hk
    refine ⟨k.val, k.property, k.val⁻¹ * g, ?_, mul_inv_cancel_left _ _⟩
    change (k.val⁻¹ * g) • x = x
    rw [mul_smul, ← e, inv_smul_smul]

lemma transitive_of_factors {H : Subgroup G} (h : Transitive G X) {x : X} (f : Factors H x) :
    Transitive H X := by
  have reach (y : X) : ∃ k : H, k • x = y := by
    obtain ⟨g, rfl⟩ := h.2 x y
    obtain ⟨k, hk, s, hs, rfl⟩ := f.ge (Set.mem_univ g)
    refine ⟨⟨k, hk⟩, ?_⟩
    change k • x = (k * s) • x
    rw [mul_smul, show s • x = x from hs]
  refine ⟨h.1, fun y z => ?_⟩
  obtain ⟨a, rfl⟩ := reach y
  obtain ⟨b, rfl⟩ := reach z
  exact ⟨b * a⁻¹, by rw [mul_smul, inv_smul_smul]⟩

/-- Atom: `grp.actions.transitive-subgroup-factorisation.proof-correct-by-a-stabiliser-element`.
Parts 1, 2 and 3 of the criterion; the division in part 3 is exact by Lagrange's theorem. -/
theorem correctByStabiliserElement (H : Subgroup G) :
    (Transitive H X ↔ Transitive G X ∧ ∀ x : X, Factors H x) ∧
    (∀ x : X, Transitive G X → Factors H x → Transitive H X ∧ ∀ y : X, Factors H y) ∧
    (∀ K : Subgroup G,
      (Transitive H (G ⧸ K) ↔ (H : Set G) * (K : Set G) = Set.univ) ∧
      (Finite G → (Transitive H (G ⧸ K) ↔
        Nat.card H / Nat.card (H ⊓ K : Subgroup G) = K.index))) := by
  refine ⟨⟨factors_of_transitive, ?_⟩, ?_, fun K => ?_⟩
  · rintro ⟨tr, f⟩
    obtain ⟨x⟩ := tr.1
    exact transitive_of_factors tr (f x)
  · intro x tr f
    have t := transitive_of_factors tr f
    exact ⟨t, (factors_of_transitive t).2⟩
  · have tr : Transitive G (G ⧸ K) := ⟨⟨((1 : G) : G ⧸ K)⟩, fun x y => exists_smul_eq G x y⟩
    have st : stabilizer G ((1 : G) : G ⧸ K) = K := stabilizer_quotient K
    have main : Transitive H (G ⧸ K) ↔ (H : Set G) * (K : Set G) = Set.univ := by
      have e : Factors H ((1 : G) : G ⧸ K) ↔ (H : Set G) * (K : Set G) = Set.univ := by
        unfold Factors; rw [st]
      rw [← e]
      exact ⟨fun t => (factors_of_transitive t).2 _, transitive_of_factors tr⟩
    refine ⟨main, fun fin => ?_⟩
    have size : (H : Set G) * (K : Set G) = Set.univ ↔
        ((H : Set G) * (K : Set G)).ncard = Nat.card G := by
      rw [Set.eq_univ_iff_ncard]
    have product : ((H : Set G) * (K : Set G)).ncard * Nat.card (H ⊓ K : Subgroup G) =
        Nat.card H * Nat.card K := productCount H K
    obtain ⟨m, hm⟩ : Nat.card (H ⊓ K : Subgroup G) ∣ Nat.card H :=
      Subgroup.card_dvd_of_le inf_le_left
    have p : 0 < Nat.card (H ⊓ K : Subgroup G) := Nat.card_pos
    have q : 0 < Nat.card K := Nat.card_pos
    have idx := K.index_mul_card
    have value : ((H : Set G) * (K : Set G)).ncard = m * Nat.card K := by
      apply Nat.eq_of_mul_eq_mul_right p
      rw [product, hm]; ring
    rw [main, size, value, ← idx, hm, Nat.mul_div_cancel_left _ p]
    exact ⟨Nat.eq_of_mul_eq_mul_right q, fun h => by rw [h]⟩

/-- Atom: `grp.actions.transitive-subgroup-factorisation.proof-count-with-the-product-formula`.
For a finite group acting transitively: `|Hx| = |H G_x| / |G_x|`, compared with `|Gx|`. -/
theorem countWithProductFormula [Finite G] (H : Subgroup G) (tr : Transitive G X) :
    (Transitive H X ↔ ∃ x : X, Factors H x) ∧ (Transitive H X ↔ ∀ x : X, Factors H x) := by
  have finX : Finite X := by
    obtain ⟨x⟩ := tr.1
    exact Finite.of_surjective (fun g : G => g • x) (tr.2 x)
  -- the orbit of `H` counted by the product formula
  have orbitH (x : X) : (orbit H x).ncard * Nat.card (stabilizer G x) =
      ((H : Set G) * (stabilizer G x : Set G)).ncard := by
    have a := orbitCount H x
    have c : ((H : Set G) * (stabilizer G x : Set G)).ncard *
        Nat.card (H ⊓ stabilizer G x : Subgroup G) = Nat.card H * Nat.card (stabilizer G x) :=
      productCount H (stabilizer G x)
    apply Nat.eq_of_mul_eq_mul_right
      (Nat.card_pos : 0 < Nat.card (H ⊓ stabilizer G x : Subgroup G))
    rw [c, ← a]; ring
  have orbitG (x : X) : Nat.card X * Nat.card (stabilizer G x) = Nat.card G := by
    rw [← Nat.card_congr (orbitProdStabilizerEquivGroup G x), Nat.card_prod,
      show orbit G x = Set.univ from Set.eq_univ_of_forall (tr.2 x),
      Nat.card_congr (Equiv.Set.univ X)]
  -- equality of the two counts
  have key (x : X) : orbit H x = Set.univ ↔ Factors H x := by
    unfold Factors
    rw [Set.eq_univ_iff_ncard, Set.eq_univ_iff_ncard, ← orbitH, ← orbitG x]
    exact ⟨fun h => by rw [h], Nat.eq_of_mul_eq_mul_right Nat.card_pos⟩
  have whole (x : X) : Transitive H X ↔ orbit H x = Set.univ := by
    constructor
    · exact fun h => Set.eq_univ_of_forall (h.2 x)
    · intro h
      refine ⟨tr.1, fun y z => ?_⟩
      have hy : y ∈ orbit H x := h ▸ Set.mem_univ y
      have hz : z ∈ orbit H x := h ▸ Set.mem_univ z
      rw [← orbit_eq_iff.mpr hy] at hz
      exact hz
  obtain ⟨x₀⟩ := tr.1
  have every : Transitive H X → ∀ x : X, Factors H x := fun h x => (key x).mp ((whole x).mp h)
  have one : (∃ x : X, Factors H x) → Transitive H X :=
    fun ⟨x, h⟩ => (whole x).mpr ((key x).mpr h)
  exact ⟨⟨fun h => ⟨x₀, every h x₀⟩, one⟩, every, fun h => one ⟨x₀, h x₀⟩⟩

end Arche.Lessons.Catalogue.Actions.TransitiveFactorisation
