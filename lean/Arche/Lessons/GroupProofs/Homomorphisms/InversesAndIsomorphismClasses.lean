import Mathlib.Algebra.Group.Subgroup.Basic
import Mathlib.Algebra.Group.End
import Mathlib.Order.Setoid.Partition
import Mathlib.Tactic

/-!
# Inverses of isomorphisms, isomorphism classes, inversion and squaring

An isomorphism is a bijective map that preserves products; nothing else is built in, so that the inverse
has to be shown to preserve products. From that, being isomorphic is an equivalence relation. The last
theorem says when inversion and squaring preserve products.
-/

namespace Arche.Lessons.GroupProofs.Homomorphisms.InversesAndIsomorphismClasses

/-- The product rule, which defines a homomorphism. -/
def PreservesProducts {G H : Type*} [Group G] [Group H] (f : G → H) : Prop :=
  ∀ a b : G, f (a * b) = f a * f b

/-- An isomorphism: a bijective homomorphism. -/
def IsIsomorphism {G H : Type*} [Group G] [Group H] (f : G → H) : Prop :=
  Function.Bijective f ∧ PreservesProducts f

/-- Two groups are isomorphic if there is an isomorphism from the first to the second. -/
def Isomorphic (G H : Type*) [Group G] [Group H] : Prop := ∃ f : G → H, IsIsomorphism f

/-- `grp.homs.inverse-of-isomorphism.proof-pull-back-through-f`. Part 1: `g x * g y` and `g (x * y)` have the
same image under `f`. Part 2: the image is closed under the operations, and the corestriction is bijective
and preserves products. -/
theorem inverses_and_embeddings {G H : Type*} [Group G] [Group H] (f : G → H)
    (hf : PreservesProducts f) :
    (Function.Bijective f →
      (∃ g : H → G, Function.LeftInverse g f ∧ Function.RightInverse g f) ∧
      ∀ g : H → G, Function.LeftInverse g f → Function.RightInverse g f → IsIsomorphism g) ∧
    (Function.Injective f →
      ∃ K : Subgroup H, (K : Set H) = Set.range f ∧
        ∃ f₀ : G → K, (∀ a, (f₀ a : H) = f a) ∧ IsIsomorphism f₀) := by
  refine ⟨fun bij => ⟨Function.bijective_iff_has_inverse.mp bij, fun g hgf hfg => ⟨?_, ?_⟩⟩,
    fun inj => ?_⟩
  · exact Function.bijective_iff_has_inverse.mpr ⟨f, hfg, hgf⟩
  · intro x y
    apply bij.1
    calc f (g (x * y)) = x * y := hfg _
      _ = f (g x) * f (g y) := by rw [hfg x, hfg y]
      _ = f (g x * g y) := (hf _ _).symm
  · have one : f 1 = 1 := by
      have h := hf 1 1
      rw [mul_one] at h
      exact (mul_eq_left.mp h.symm)
    have inv (a : G) : f a⁻¹ = (f a)⁻¹ := by
      refine eq_inv_of_mul_eq_one_left ?_
      rw [← hf, inv_mul_cancel, one]
    let K : Subgroup H :=
      { carrier := Set.range f
        one_mem' := ⟨1, one⟩
        mul_mem' := by
          rintro _ _ ⟨a, rfl⟩ ⟨b, rfl⟩
          exact ⟨a * b, hf a b⟩
        inv_mem' := by
          rintro _ ⟨a, rfl⟩
          exact ⟨a⁻¹, inv a⟩ }
    refine ⟨K, rfl, fun a => ⟨f a, a, rfl⟩, fun _ => rfl, ⟨?_, ?_⟩, ?_⟩
    · intro a b h
      exact inj (congrArg Subtype.val h)
    · rintro ⟨_, a, rfl⟩
      exact ⟨a, rfl⟩
    · intro a b
      exact Subtype.ext (hf a b)

/-- The identity map. -/
theorem iso_refl (G : Type*) [Group G] : Isomorphic G G :=
  ⟨id, Function.bijective_id, fun _ _ => rfl⟩

/-- The inverse map, by the previous theorem. -/
theorem iso_symm (G H : Type*) [Group G] [Group H] : Isomorphic G H → Isomorphic H G := by
  rintro ⟨f, bij, hf⟩
  obtain ⟨⟨g, h₁, h₂⟩, key⟩ := (inverses_and_embeddings f hf).1 bij
  exact ⟨g, key g h₁ h₂⟩

/-- The composite. -/
theorem iso_trans (G H K : Type*) [Group G] [Group H] [Group K] :
    Isomorphic G H → Isomorphic H K → Isomorphic G K := by
  rintro ⟨f, bf, hf⟩ ⟨h, bh, hh⟩
  refine ⟨h ∘ f, bh.comp bf, fun a b => ?_⟩
  calc h (f (a * b)) = h (f a * f b) := by rw [hf]
    _ = h (f a) * h (f b) := hh _ _

/-- `grp.homs.isomorphism-equivalence.proof-identity-inverse-composite`. The identity, the inverse (by the
previous theorem) and the composite; then the classes of a family of groups partition its index set. -/
theorem isomorphic_equivalence :
    (∀ (G : Type*) [Group G], Isomorphic G G) ∧
    (∀ (G H : Type*) [Group G] [Group H], Isomorphic G H → Isomorphic H G) ∧
    (∀ (G H K : Type*) [Group G] [Group H] [Group K],
      Isomorphic G H → Isomorphic H K → Isomorphic G K) ∧
    (∀ (I : Type*) (G : I → Type*) [∀ i, Group (G i)],
      Equivalence (fun i j => Isomorphic (G i) (G j)) ∧
      Setoid.IsPartition {C : Set I | ∃ i, C = {j | Isomorphic (G i) (G j)}}) := by
  refine ⟨iso_refl, iso_symm, iso_trans, fun I G _ => ?_⟩
  have eqv : Equivalence (fun i j => Isomorphic (G i) (G j)) :=
    ⟨fun i => iso_refl (G i), fun {i j} => iso_symm (G i) (G j), fun {i j k} => iso_trans (G i) (G j) (G k)⟩
  refine ⟨eqv, ?_, fun i => ⟨{j | Isomorphic (G i) (G j)}, ⟨⟨i, rfl⟩, eqv.refl i⟩, ?_⟩⟩
  · rintro ⟨i, hi⟩
    have : i ∈ (∅ : Set I) := hi ▸ eqv.refl i
    exact this
  · rintro _ ⟨⟨k, rfl⟩, hk⟩
    ext j
    exact ⟨fun h => eqv.trans (eqv.symm hk) h, fun h => eqv.trans hk h⟩

/-- `grp.homs.inversion-automorphism.proof-cancel`. Both product rules are compared with the twisted rules
`(a * b)⁻¹ = b⁻¹ * a⁻¹` and `(a * b) ^ 2 = a * (b * a) * b`, and cancelled. -/
theorem inversion_and_squaring (G : Type*) [Group G] :
    (Function.Bijective (fun x : G => x⁻¹) ∧
      Function.LeftInverse (fun x : G => x⁻¹) (fun x : G => x⁻¹) ∧
      Function.RightInverse (fun x : G => x⁻¹) (fun x : G => x⁻¹) ∧
      (IsIsomorphism (fun x : G => x⁻¹) ↔ ∀ a b : G, a * b = b * a)) ∧
    (PreservesProducts (fun x : G => x ^ 2) ↔ ∀ a b : G, a * b = b * a) := by
  have twice : Function.LeftInverse (fun x : G => x⁻¹) (fun x : G => x⁻¹) := fun x => inv_inv x
  have bij : Function.Bijective (fun x : G => x⁻¹) :=
    Function.bijective_iff_has_inverse.mpr ⟨_, twice, twice⟩
  have pair₁ (a b : G) : (a * b)⁻¹ = a⁻¹ * b⁻¹ ↔ a * b = b * a := by
    rw [← mul_inv_rev b a, inv_inj]
  have pair₂ (a b : G) : (a * b) ^ 2 = a ^ 2 * b ^ 2 ↔ a * b = b * a := by
    have h₁ : (a * b) ^ 2 = a * (b * a) * b := by simp only [pow_two, mul_assoc]
    have h₂ : a ^ 2 * b ^ 2 = a * (a * b) * b := by simp only [pow_two, mul_assoc]
    rw [h₁, h₂, mul_left_inj, mul_right_inj, eq_comm]
  refine ⟨⟨bij, twice, twice, ?_⟩, ?_⟩
  · exact ⟨fun h a b => (pair₁ a b).mp (h.2 a b), fun h => ⟨bij, fun a b => (pair₁ a b).mpr (h a b)⟩⟩
  · exact forall₂_congr pair₂

end Arche.Lessons.GroupProofs.Homomorphisms.InversesAndIsomorphismClasses
