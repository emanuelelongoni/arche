import Arche.Lessons.Products.Goursat

namespace Arche.Lessons.Astra.ProductsGoursat1.Fibre

open Arche.Lessons.Products.Goursat Function

variable {G H Q : Type*} [Group G] [Group H] [Group Q]

/-- Changing just the first surjection can change the matching pairs. -/
theorem dependence (Q : Type*) [Group Q] [Nontrivial Q] :
    ∃ (a a' : Q × Q →* Q) (b : Q →* Q),
      Surjective a ∧ Surjective a' ∧ Surjective b ∧
        goursatFibreProduct a b ≠ goursatFibreProduct a' b := by
  refine ⟨MonoidHom.fst Q Q, MonoidHom.snd Q Q, MonoidHom.id Q,
    fun x => ⟨(x,1), rfl⟩, fun x => ⟨(1,x), rfl⟩, fun x => ⟨x, rfl⟩, ?_⟩
  obtain ⟨x, hx⟩ := exists_ne (1 : Q)
  intro eq
  have h : ((x, 1), x) ∈ goursatFibreProduct (MonoidHom.fst Q Q) (MonoidHom.id Q) := rfl
  rw [eq] at h
  exact hx (show 1 = x from h).symm

/-- The projections, kernels and quotient map of the matching pairs. -/
theorem fibre (a : G →* Q) (b : H →* Q) (ha : Surjective a) (hb : Surjective b) :
    let L := goursatFibreProduct a b
    let s := fibreProductSubdirect a b ha hb
    let _ := ambientAxisA_normal_of_subdirect L s
    let _ := ambientAxisB_normal_of_subdirect L s
    (∀ g h, (g,h) ∈ L ↔ a g = b h) ∧ GoursatSubdirect L ∧
    ambientAxisA L = a.ker ∧ ambientAxisB L = b.ker ∧ a.ker.prod b.ker ≤ L ∧
    subdirectQuotientIso L s =
      ((QuotientGroup.quotientMulEquivOfEq (fibreProductAxisParts a b).1).trans
        (QuotientGroup.quotientKerEquivOfSurjective a ha)).trans
        (((QuotientGroup.quotientMulEquivOfEq (fibreProductAxisParts a b).2.1).trans
          (QuotientGroup.quotientKerEquivOfSurjective b hb)).symm) ∧
    (Finite G → Finite H → Nat.card L = Nat.card G * Nat.card H / Nat.card Q) ∧
    (Nontrivial Q → ∃ (u v : Q × Q →* Q) (w : Q →* Q),
      Surjective u ∧ Surjective v ∧ Surjective w ∧
        goursatFibreProduct u w ≠ goursatFibreProduct v w) := by
  obtain ⟨ax, bx, le⟩ := fibreProductAxisParts a b
  exact ⟨fun _ _ => Iff.rfl, fibreProductSubdirect a b ha hb, ax, bx, le,
    fibreProductIsoOnQuotients a b ha hb,
    fun _ _ => fibreProductCardByQuotientCount a b ha hb, fun _ => dependence Q⟩

/-- The subdirect case of Goursat gives the two specific surjections. Conversely
every fibre product of surjections has both full projections. -/
theorem subdirect (L : Subgroup (G × H)) :
    (∀ s : GoursatSubdirect L,
      let _ := ambientAxisA_normal_of_subdirect L s
      let _ := ambientAxisB_normal_of_subdirect L s
      let θ := subdirectQuotientIso L s
      let a := θ.toMonoidHom.comp (QuotientGroup.mk' (ambientAxisA L))
      let b := QuotientGroup.mk' (ambientAxisB L)
      Surjective a ∧ Surjective b ∧ L = goursatFibreProduct a b ∧
      Nonempty (G ⧸ ambientAxisA L ≃* H ⧸ ambientAxisB L) ∧
      (L ≠ ⊤ → Nontrivial (G ⧸ ambientAxisA L) ∧ Nontrivial (H ⧸ ambientAxisB L))) ∧
    (∀ (R : Type*) [Group R] (a : G →* R) (b : H →* R), Surjective a → Surjective b →
      GoursatSubdirect (goursatFibreProduct a b)) := by
  refine ⟨fun s => ?_, fun _ _ => fibreProductSubdirect⟩
  let _ := ambientAxisA_normal_of_subdirect L s
  let _ := ambientAxisB_normal_of_subdirect L s
  exact ⟨(subdirectQuotientIso L s).surjective.comp (QuotientGroup.mk'_surjective _),
    QuotientGroup.mk'_surjective _, everySubdirectIsFibreProduct L s,
    ⟨subdirectQuotientIso L s⟩, properSubdirectGivesNontrivialQuotient L s⟩

end Arche.Lessons.Astra.ProductsGoursat1.Fibre
