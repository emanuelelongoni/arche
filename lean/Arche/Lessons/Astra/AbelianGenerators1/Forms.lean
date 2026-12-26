import Arche.Lessons.Astra.AbelianGenerators1.Cover

namespace Arche.Lessons.Astra.AbelianGenerators1.Forms

open Subgroup Arche.Lessons.Astra.AbelianGenerators1.Cover
variable {G : Type*} [CommGroup G] {n : ℕ} (g : Fin n → G)

abbrev Box := ∀ i, Fin (orderOf (g i))

def value (r : Box g) : G := ∏ i, g i ^ (r i).val

theorem certificate (gen : closure (Set.range g) = ⊤) (fin : ∀ i, IsOfFinOrder (g i)) :
    (∀ x : G, ∃ r : Box g, ∏ i, g i ^ (r i).val = x) ∧
    Finite G ∧ Nat.card G ∣ ∏ i, orderOf (g i) ∧ Nat.card G ≤ ∏ i, orderOf (g i) ∧
    Nat.card (Box g) = ∏ i, orderOf (g i) ∧
    (∏ i, orderOf (g i)) = Nat.card (μ g).ker * Nat.card G ∧
    ∀ x : G, Nat.card {r : Box g // value g r = x} = Nat.card (μ g).ker := by
  classical
  have sur : Function.Surjective (value g) := by
    intro x
    obtain ⟨k,hk⟩ := (Cover.certificate g).1 x |>.mp (by rw [gen]; trivial)
    let r : Box g := fun i =>
      ⟨(k i % (orderOf (g i) : ℤ)).toNat, by
        have hp := (fin i).orderOf_pos
        have := Int.emod_lt_of_pos (k i) (show (0:ℤ) < orderOf (g i) by omega)
        omega⟩
    refine ⟨r, ?_⟩
    unfold value
    rw [← hk]
    apply Finset.prod_congr rfl
    intro i _
    have hp := (fin i).orderOf_pos
    rw [← zpow_natCast, show ((r i).val : ℤ) = k i % (orderOf (g i) : ℤ) from
      Int.toNat_of_nonneg (Int.emod_nonneg _ (by omega)), zpow_mod_orderOf]
  haveI := Finite.of_surjective _ sur
  have boxCard : Nat.card (Box g) = ∏ i, orderOf (g i) := by
    unfold Box
    simp [Nat.card_pi]
  have ontoμ : Function.Surjective (μ g) :=
    MonoidHom.range_eq_top.mp ((image g).trans gen)
  have size : (∏ i, orderOf (g i)) = Nat.card (μ g).ker * Nat.card G := by
    have hc : Nat.card (Factors g) = ∏ i, orderOf (g i) := by
      unfold Factors
      simp [Nat.card_pi, Nat.card_zpowers]
    rw [← hc, (μ g).ker.card_eq_card_quotient_mul_card_subgroup,
      Nat.card_congr (QuotientGroup.quotientKerEquivOfSurjective (μ g) ontoμ).toEquiv, mul_comm]
  refine ⟨sur, inferInstance, ⟨_,size.trans (Nat.mul_comm _ _)⟩,
    (Nat.card_le_card_of_surjective _ sur).trans_eq boxCard, boxCard, size, ?_⟩
  intro x
  let e : Box g ≃ Factors g := Equiv.piCongrRight fun i => finEquivZPowers (fin i)
  let f : {r : Box g // value g r = x} ≃ (μ g) ⁻¹' ({x} : Set G) :=
    e.subtypeEquiv (fun _ => Iff.rfl)
  exact Nat.card_congr (f.trans (MonoidHom.fiberEquivKerOfSurjective ontoμ x))

end Arche.Lessons.Astra.AbelianGenerators1.Forms
