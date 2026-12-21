import Mathlib

namespace Arche.Lessons.Actions.DoubleCosetCount
open MulAction
open scoped Classical

variable {G : Type*} [Group G] (H K : Subgroup G)

local notation "Ω" => orbitRel.Quotient H (G ⧸ K)
local notation "Δ" => DoubleCoset.Quotient (H : Set G) (K : Set G)

/-- grp.actions.double-cosets-by-orbit-counting: the orbit label of a group element. -/
def orbitLabel (g : G) : Ω := ⟦(g : G ⧸ K)⟧

/-- grp.actions.double-cosets-by-orbit-counting: equality of orbit labels is the double coset relation. -/
theorem orbitLabel_eq (a b : G) :
    orbitLabel H K a = orbitLabel H K b ↔ DoubleCoset.mk H K a = DoubleCoset.mk H K b := by
  rw [eq_comm (a := orbitLabel H K a), orbitLabel, orbitLabel, Quotient.eq,
    orbitRel_apply, mem_orbit_iff, DoubleCoset.eq]
  constructor
  · rintro ⟨h, he⟩
    change ((h.val * a : G) : G ⧸ K) = (b : G ⧸ K) at he
    have hk := QuotientGroup.eq.mp he
    exact ⟨h.val, h.property, _, hk, by group⟩
  · rintro ⟨h, hh, k, hk, rfl⟩
    refine ⟨⟨h, hh⟩, ?_⟩
    change ((h * a : G) : G ⧸ K) = ((h * a * k : G) : G ⧸ K)
    exact QuotientGroup.eq.mpr (by simpa [mul_assoc] using hk)

/-- grp.actions.double-cosets-by-orbit-counting: orbits correspond to Mathlib double cosets.
The quotient-level construction identifies the orbit labels of representatives. -/
noncomputable def doubleCosetEquiv : Δ ≃ Ω := by
  let f : Δ → Ω := Quotient.lift (orbitLabel H K) fun a b hab =>
    (orbitLabel_eq H K a b).mpr (Quotient.sound hab)
  refine Equiv.ofBijective f ⟨?_, ?_⟩
  · intro a b
    refine Quotient.inductionOn₂ a b ?_
    intro g h he
    exact (orbitLabel_eq H K g h).mp he
  · intro o
    refine Quotient.inductionOn o ?_
    intro q
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
    exact ⟨DoubleCoset.mk H K g, rfl⟩

/-- grp.actions.double-cosets-by-orbit-counting: the fixed coset test, independent of the representative. -/
theorem fixed_iff (h : H) (g : G) :
    h • (g : G ⧸ K) = (g : G ⧸ K) ↔ g⁻¹ * h.val * g ∈ K := by
  rw [eq_comm]
  change (g : G ⧸ K) = ((h.val * g : G) : G ⧸ K) ↔ _
  rw [QuotientGroup.eq, mul_assoc]

/-- grp.actions.double-cosets-by-orbit-counting, part 1: the rational average for finite H
and finite G ⧸ K, by Mathlib's Burnside lemma. -/
theorem count_average [Fintype H] [Finite (G ⧸ K)] :
    Nat.card Δ = Nat.card Ω ∧
    (Nat.card Δ : ℚ) = (∑ h : H, (Nat.card (fixedBy (G ⧸ K) h) : ℚ)) / Nat.card H := by
  let : Fintype Ω := Fintype.ofFinite Ω
  let (h : H) : Fintype (fixedBy (G ⧸ K) h) := Fintype.ofFinite _
  have he := Nat.card_congr (doubleCosetEquiv H K)
  refine ⟨he, ?_⟩
  rw [he, eq_div_iff (Nat.cast_ne_zero.mpr Nat.card_pos.ne')]
  exact_mod_cast ((by
    simpa only [Nat.card_eq_fintype_card] using
      sum_card_fixedBy_eq_card_orbits_mul_card_group H (G ⧸ K)) :
      (∑ h : H, Nat.card (fixedBy (G ⧸ K) h)) = Nat.card Ω * Nat.card H).symm

/-- grp.actions.double-cosets-by-orbit-counting: the representatives of a fixed coset are
parametrised by K, using Mathlib's chosen representative in each coset. -/
noncomputable def fixedRepresentativeEquiv (h : H) :
    {g : G // g⁻¹ * h.val * g ∈ K} ≃ fixedBy (G ⧸ K) h × K where
  toFun g :=
    let q : G ⧸ K := g.val
    ⟨⟨q, (fixed_iff H K h g.val).mpr g.property⟩,
      ⟨q.out⁻¹ * g.val, QuotientGroup.eq.mp (QuotientGroup.out_eq' q)⟩⟩
  invFun v := by
    let g := v.1.val.out * v.2.val
    have eq : (g : G ⧸ K) = v.1.val := by
      rw [← QuotientGroup.out_eq' v.1.val]
      exact (QuotientGroup.eq.mpr (by simp [g])).symm
    exact ⟨g, (fixed_iff H K h g).mp (by rw [eq]; exact v.1.property)⟩
  left_inv g := Subtype.ext (mul_inv_cancel_left _ _)
  right_inv v := by
    have eq : ((v.1.val.out * v.2.val : G) : G ⧸ K) = v.1.val := by
      calc
        _ = (v.1.val.out : G ⧸ K) :=
          (QuotientGroup.eq.mpr (by simp)).symm
        _ = _ := QuotientGroup.out_eq' _
    apply Prod.ext
    · exact Subtype.ext eq
    · apply Subtype.ext
      change ((v.1.val.out * v.2.val : G) : G ⧸ K).out⁻¹ * (v.1.val.out * v.2.val) = v.2.val
      rw [eq, inv_mul_cancel_left]

/-- grp.actions.double-cosets-by-orbit-counting, part 2: the fixed-coset count and the pair count. -/
theorem count_pairs [Finite G] :
    (∀ h : H, (Nat.card (fixedBy (G ⧸ K) h) : ℚ) =
      (Nat.card {g : G // g⁻¹ * h.val * g ∈ K} : ℚ) / Nat.card K) ∧
    (Nat.card Δ : ℚ) =
      (Nat.card {p : H × G // p.2⁻¹ * p.1.val * p.2 ∈ K} : ℚ) /
        ((Nat.card H : ℚ) * Nat.card K) := by
  let : Fintype H := Fintype.ofFinite H
  have hk : (Nat.card K : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  have row (h : H) := (Nat.card_congr (fixedRepresentativeEquiv H K h)).trans (Nat.card_prod _ _)
  refine ⟨fun h => (eq_div_iff hk).mpr (by exact_mod_cast (row h).symm), ?_⟩
  have pairs := (Nat.card_congr
    (Equiv.subtypeProdEquivSigmaSubtype (fun (h : H) (g : G) => g⁻¹ * h.val * g ∈ K))).trans
      Nat.card_sigma
  rw [(count_average H K).2, pairs, Nat.cast_sum]
  simp_rw [row, Nat.cast_mul]
  rw [← Finset.sum_mul, mul_comm (Nat.card H : ℚ), ← div_div, mul_div_cancel_right₀ _ hk]

end Arche.Lessons.Actions.DoubleCosetCount
