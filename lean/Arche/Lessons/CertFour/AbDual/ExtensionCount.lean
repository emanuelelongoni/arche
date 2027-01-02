import Arche.Lessons.CertFour.AbDual.DualOfCyclic
import Arche.Lessons.CertFour.AbDual.DualOfProduct

namespace Arche.Lessons.CertFour.AbDual.ExtensionCount
open Shared

variable {G : Type*} [CommGroup G] [Finite G]

/-- The dual has as many elements as the group: count factor by factor. -/
theorem card_dual (G : Type*) [CommGroup G] [Finite G] : Nat.card (Dual G) = Nat.card G := by
  obtain ⟨s, Z, hZ, hc⟩ := exists_primary G
  obtain ⟨Φ, -, -⟩ := DualOfProduct.many Z hZ
  rw [Nat.card_congr Φ.toEquiv, Nat.card_pi, hZ.card]
  refine Finset.prod_congr rfl fun i _ => ?_
  have := (hc i).1
  exact DualOfCyclic.card_dual.1

/-- The dual of a finite abelian group is finite. -/
theorem finite_dual (G : Type*) [CommGroup G] [Finite G] : Finite (Dual G) :=
  Nat.finite_of_card_ne_zero (by rw [card_dual]; exact Nat.card_pos.ne')

omit [Finite G] in
/-- The characters that are trivial on `H` are the characters of `G / H`, by composition with the
quotient map. -/
theorem quotient_dual (H : Subgroup G) :
    ∃ e : Dual (G ⧸ H) ≃* perp H, ∀ l (g : G), (e l : Dual G) g = l (g : G ⧸ H) := by
  let f : Dual (G ⧸ H) →* perp H :=
    { toFun := fun l => ⟨l.comp (QuotientGroup.mk' H), fun h hh => by
        rw [MonoidHom.comp_apply, QuotientGroup.mk'_apply, (QuotientGroup.eq_one_iff h).2 hh,
          map_one]⟩
      map_one' := rfl
      map_mul' := fun _ _ => rfl }
  have inj : Function.Injective f := by
    intro l l' h
    refine MonoidHom.ext fun x => ?_
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective x
    exact DFunLike.congr_fun (congrArg Subtype.val h) g
  have surj : Function.Surjective f := fun χ =>
    ⟨QuotientGroup.lift H (χ : Dual G) χ.2, Subtype.ext (MonoidHom.ext fun _ => rfl)⟩
  exact ⟨MulEquiv.ofBijective f ⟨inj, surj⟩, fun _ _ => rfl⟩

theorem card_perp (H : Subgroup G) : Nat.card (perp H) = H.index := by
  obtain ⟨e, -⟩ := quotient_dual H
  rw [← Nat.card_congr e.toEquiv, card_dual, Subgroup.index_eq_card]

/-- The restriction map is onto, because its image has `|H|` elements. -/
theorem res_surjective (H : Subgroup G) : Function.Surjective (res H) := by
  have := finite_dual G
  have := finite_dual H
  rw [← MonoidHom.range_eq_top]
  apply Subgroup.eq_top_of_card_eq
  have h1 : Nat.card (perp H) * Nat.card (res H).range = Nat.card G := by
    rw [← res_ker, ← Subgroup.index_ker, Subgroup.card_mul_index, card_dual]
  rw [card_perp, ← H.index_mul_card] at h1
  rw [card_dual]
  exact Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero H.index_ne_zero_of_finite) h1

/-- A fibre of restriction is a coset of the kernel. -/
theorem card_fibre (H : Subgroup G) (ψ : Dual H) :
    Nat.card {χ : Dual G // res H χ = ψ} = H.index := by
  obtain ⟨χ₀, h₀⟩ := res_surjective H ψ
  rw [← card_perp H, ← res_ker]
  refine Nat.card_congr
    { toFun := fun χ => ⟨χ₀⁻¹ * χ, by
        change (res H χ₀)⁻¹ * res H χ.1 = 1
        rw [h₀, χ.2]
        exact inv_mul_cancel ψ⟩
      invFun := fun κ => ⟨χ₀ * κ, by rw [map_mul, h₀, MonoidHom.mem_ker.1 κ.2, mul_one]⟩
      left_inv := fun χ => Subtype.ext (mul_inv_cancel_left χ₀ χ.1)
      right_inv := fun κ => Subtype.ext (inv_mul_cancel_left χ₀ κ.1) }

theorem separates (g : G) (hg : g ≠ 1) : ∃ χ : Dual G, χ g ≠ 1 := by
  obtain ⟨ψ, hψ⟩ := DualOfCyclic.exists_detecting g hg
  obtain ⟨χ, rfl⟩ := res_surjective _ ψ
  exact ⟨χ, hψ⟩

/-- Source: `grp.abelian.character-extension.proof-count-the-restrictions`. -/
theorem characterExtension (G : Type*) [CommGroup G] [Finite G] : ExtensionStatement G := by
  refine ⟨fun H ψ => ⟨res_surjective H ψ, card_fibre H ψ⟩,
    fun H => ⟨res_surjective H, res_ker H, card_perp H⟩, card_dual G, separates, ?_⟩
  intro g h hgh
  obtain ⟨χ, hχ⟩ := separates (g * h⁻¹) (fun e => hgh (mul_inv_eq_one.1 e))
  refine ⟨χ, fun e => hχ ?_⟩
  rw [map_mul, map_inv, e, mul_inv_cancel]

end Arche.Lessons.CertFour.AbDual.ExtensionCount
