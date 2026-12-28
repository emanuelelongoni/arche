import Mathlib.GroupTheory.Index
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.Tactic

/-! # The automorphisms of the action of `G` on `G/H` -/

namespace Arche.Lessons.Catalogue.Actions.CosetSpaceAutomorphisms

open Subgroup

variable {G : Type*} [Group G] (H : Subgroup G)

/-- `Aut_G(G/H)`: the bijections of `G/H` that commute with the action of `G`, under composition. -/
def Aut : Subgroup (Equiv.Perm (G ⧸ H)) where
  carrier := {σ | ∀ (g : G) (x : G ⧸ H), σ (g • x) = g • σ x}
  one_mem' _ _ := rfl
  mul_mem' {σ τ} hσ hτ g x := by
    change σ (τ (g • x)) = g • σ (τ x)
    rw [hτ, hσ]
  inv_mem' {σ} hσ g x := by
    rw [Equiv.Perm.inv_eq_iff_eq, hσ]
    exact congrArg (g • ·) (σ.apply_symm_apply x).symm

variable {H}

/-- The rule `gH ↦ gn⁻¹H` is well defined when `n` normalises `H`. -/
def shift (n : normalizer (H : Set G)) : G ⧸ H → G ⧸ H :=
  Quotient.map' (fun g => g * (n : G)⁻¹) fun a b h => by
    rw [QuotientGroup.leftRel_apply] at h ⊢
    have := (mem_normalizer_iff.mp n.2 _).mp h
    simpa [mul_assoc] using this

lemma shift_mk (n : normalizer (H : Set G)) (g : G) :
    shift n (g : G ⧸ H) = ((g * (n : G)⁻¹ : G) : G ⧸ H) := rfl

lemma shift_mul (n m : normalizer (H : Set G)) (x : G ⧸ H) :
    shift (n * m) x = shift n (shift m x) := by
  induction x using QuotientGroup.induction_on with
  | H g => simp only [shift_mk, coe_mul, mul_inv_rev, mul_assoc]

lemma shift_one (x : G ⧸ H) : shift 1 x = x := by
  induction x using QuotientGroup.induction_on with
  | H g => simp [shift_mk]

variable (H)

/-- The homomorphism `n ↦ α_n`. -/
def alpha : normalizer (H : Set G) →* Aut H where
  toFun n := ⟨⟨shift n, shift n⁻¹, fun x => by rw [← shift_mul, inv_mul_cancel, shift_one],
    fun x => by rw [← shift_mul, mul_inv_cancel, shift_one]⟩, fun g x => by
      induction x using QuotientGroup.induction_on with
      | H a =>
        change ((g * a * (n : G)⁻¹ : G) : G ⧸ H) = ((g * (a * (n : G)⁻¹) : G) : G ⧸ H)
        rw [mul_assoc]⟩
  map_one' := Subtype.ext (Equiv.ext shift_one)
  map_mul' n m := Subtype.ext (Equiv.ext (shift_mul n m))

lemma alpha_mk (n : normalizer (H : Set G)) (g : G) :
    (alpha H n : Equiv.Perm (G ⧸ H)) (g : G ⧸ H) = ((g * (n : G)⁻¹ : G) : G ⧸ H) := rfl

lemma alpha_ker : (alpha H).ker = H.subgroupOf (normalizer (H : Set G)) := by
  ext n
  rw [MonoidHom.mem_ker, mem_subgroupOf]
  constructor
  · intro h
    have e := alpha_mk H n 1
    rw [h] at e
    have e : ((1 : G) : G ⧸ H) = ((1 * (n : G)⁻¹ : G) : G ⧸ H) := e
    rw [QuotientGroup.eq] at e
    simpa using e
  · intro h
    refine Subtype.ext (Equiv.ext fun x => ?_)
    induction x using QuotientGroup.induction_on with
    | H g =>
      rw [alpha_mk]
      change _ = (g : G ⧸ H)
      rw [QuotientGroup.eq]
      simpa using h

lemma alpha_surjective : Function.Surjective (alpha H) := by
  rintro ⟨σ, hσ⟩
  obtain ⟨b, hb⟩ := QuotientGroup.mk_surjective (σ ((1 : G) : G ⧸ H))
  have formula : ∀ g : G, σ (g : G ⧸ H) = ((g * b : G) : G ⧸ H) := by
    intro g
    have := hσ g ((1 : G) : G ⧸ H)
    rw [← hb] at this
    change σ ((g * 1 : G) : G ⧸ H) = _ at this
    rwa [mul_one] at this
  -- `σ` is injective, so `H` and `bH` have the same stabiliser
  have norm : b ∈ normalizer (H : Set G) := by
    rw [mem_normalizer_iff'']
    intro h
    have same : ((1 : G) : G ⧸ H) = (h : G ⧸ H) ↔ ((1 * b : G) : G ⧸ H) = ((h * b : G) : G ⧸ H) := by
      rw [← formula, ← formula, σ.injective.eq_iff]
    rw [QuotientGroup.eq, QuotientGroup.eq] at same
    simpa [mul_assoc] using same
  refine ⟨⟨b, norm⟩⁻¹, Subtype.ext (Equiv.ext fun x => ?_)⟩
  induction x using QuotientGroup.induction_on with
  | H g =>
    rw [alpha_mk]
    change _ = σ (g : G ⧸ H)
    rw [formula]
    simp

/-- Atom: `grp.actions.automorphisms-of-a-coset-space.proof-right-multiplication-by-the-normaliser`. -/
theorem automorphisms :
    ∃ α : normalizer (H : Set G) →* Aut H,
      (∀ n (g : G), (α n : Equiv.Perm (G ⧸ H)) (g : G ⧸ H) = ((g * (n : G)⁻¹ : G) : G ⧸ H)) ∧
      Function.Surjective α ∧
      α.ker = H.subgroupOf (normalizer (H : Set G)) ∧
      Nonempty (normalizer (H : Set G) ⧸ H.subgroupOf (normalizer (H : Set G)) ≃* Aut H) ∧
      (H.relIndex (normalizer (H : Set G)) ≠ 0 →
        Finite (Aut H) ∧ Nat.card (Aut H) = H.relIndex (normalizer (H : Set G))) ∧
      ∃ β : normalizer (H : Set G) → Aut H,
        (∀ n (g : G), (β n : Equiv.Perm (G ⧸ H)) (g : G ⧸ H) = ((g * (n : G) : G) : G ⧸ H)) ∧
        ∀ n m, β n * β m = β (m * n) := by
  have iso : normalizer (H : Set G) ⧸ H.subgroupOf (normalizer (H : Set G)) ≃* Aut H :=
    (QuotientGroup.quotientMulEquivOfEq (alpha_ker H).symm).trans
      (QuotientGroup.quotientKerEquivOfSurjective (alpha H) (alpha_surjective H))
  have count : Nat.card (Aut H) = H.relIndex (normalizer (H : Set G)) :=
    (Nat.card_congr iso.toEquiv).symm
  refine ⟨alpha H, alpha_mk H, alpha_surjective H, alpha_ker H, ⟨iso⟩,
    fun h => ⟨Nat.finite_of_card_ne_zero (count ▸ h), count⟩,
    fun n => alpha H n⁻¹, fun n g => ?_, fun n m => ?_⟩
  · rw [alpha_mk]
    simp
  · change alpha H n⁻¹ * alpha H m⁻¹ = alpha H (m * n)⁻¹
    rw [← map_mul, mul_inv_rev]

end Arche.Lessons.Catalogue.Actions.CosetSpaceAutomorphisms
