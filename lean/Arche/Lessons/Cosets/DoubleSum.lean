import Arche.Lessons.Actions.DoubleCosetCount

namespace Arche.Lessons.Cosets.DoubleSum
open MulAction Arche.Lessons.Actions.DoubleCosetCount
open scoped Classical
variable {G : Type*} [Group G] (H K : Subgroup G)
local notation "Ω" => orbitRel.Quotient H (G ⧸ K)
local notation "Δ" => DoubleCoset.Quotient (H : Set G) (K : Set G)

-- grp.cosets.double-coset-counting.proof-sum-over-the-partition
def overlap (g : G) : Subgroup H :=
  K.comap ((MulAut.conj g⁻¹).toMonoidHom.comp H.subtype)

theorem stabilizerOverlap (g : G) :
    stabilizer H (g : G ⧸ K) = overlap H K g := by
  ext h
  rw [mem_stabilizer_iff, fixed_iff]
  simp [overlap]

theorem indexSum [Finite (G ⧸ K)] [Fintype Δ] (r : Δ → G)
    (hr : ∀ d, DoubleCoset.mk H K (r d) = d) :
    K.index = ∑ d, (overlap H K (r d)).index := by
  let : Fintype Ω := Fintype.ofFinite Ω
  let q : (G ⧸ K) → Ω := fun x => ⟦x⟧
  change Nat.card (G ⧸ K) = _
  rw [← Nat.card_congr (Equiv.sigmaFiberEquiv q), Nat.card_sigma]
  symm
  apply Fintype.sum_equiv (doubleCosetEquiv H K)
  intro d
  have lab : doubleCosetEquiv H K d = q (r d : G ⧸ K) := by
    exact (congrArg (doubleCosetEquiv H K) (hr d)).symm
  rw [lab, ← stabilizerOverlap]
  have fibres : {x : G ⧸ K // q x = q (r d : G ⧸ K)} ≃ ↥(orbit H (r d : G ⧸ K)) :=
    Equiv.subtypeEquivRight fun _ => Quotient.eq.trans orbitRel_apply
  exact Nat.card_congr (fibres.trans (orbitEquivQuotientStabilizer H (r d : G ⧸ K))).symm

theorem orderSum [Finite G] [Fintype Δ] (r : Δ → G)
    (hr : ∀ d, DoubleCoset.mk H K (r d) = d) :
    Nat.card G = ∑ d, Nat.card H * Nat.card K / Nat.card (overlap H K (r d)) := by
  rw [← K.index_mul_card, indexSum H K r hr, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro d _
  let L := overlap H K (r d)
  have lh : L.index * Nat.card L = Nat.card H := L.index_mul_card
  rw [← lh, mul_right_comm, Nat.mul_div_cancel _ Nat.card_pos]

end Arche.Lessons.Cosets.DoubleSum
