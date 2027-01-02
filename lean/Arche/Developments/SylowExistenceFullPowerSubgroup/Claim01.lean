import Arche.Developments.SylowExistenceFullPowerSubgroup.Check04
import Mathlib.Algebra.Pointwise.Stabilizer

namespace Arche.Developments.SylowExistenceFullPowerSubgroup.Claim01
open MulAction Set Check04
open scoped Pointwise Classical

/-- The members of the orbits whose size `p` divides are together a multiple of `p`. -/
lemma rest {G X : Type*} [Group G] [MulAction G X] [Finite X] (p : ℕ) :
    p ∣ Nat.card {x : X // p ∣ Nat.card (orbit G x)} := by
  let B := {x : X // p ∣ Nat.card (orbit G x)}
  let f : B → orbitRel.Quotient G X := fun x => Quotient.mk'' x.1
  let := Fintype.ofFinite (orbitRel.Quotient G X)
  rw [← Nat.card_congr (Equiv.sigmaFiberEquiv f), Nat.card_sigma]
  refine Finset.dvd_sum fun w _ => ?_
  rcases isEmpty_or_nonempty {x // f x = w} with h | ⟨⟨x, rfl⟩⟩
  · simp
  · have same (y : X) : (Quotient.mk'' y : orbitRel.Quotient G X) = Quotient.mk'' x.1 ↔
        y ∈ orbit G x.1 := by
      rw [Quotient.eq'']; exact orbitRel_apply
    let e : {y // f y = f x} ≃ orbit G x.1 := {
      toFun := fun y => ⟨y.1.1, (same _).mp y.2⟩
      invFun := fun y => ⟨⟨y.1, by rw [orbit_eq_iff.mpr y.2]; exact x.2⟩, (same _).mpr y.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
    rw [Nat.card_congr e]
    exact x.2

section
variable {G : Type*} [Group G] [Finite G] {p n m : ℕ}

omit [Finite G] in
/-- For finite `G` the orbit of a left coset of a subgroup of order `p^n` has `m` members. The formula holds without finiteness
because it uses `Nat.card`, which is zero on infinite types. -/
lemma coset_orbit (hp : p.Prime) (hg : Nat.card G = p^n*m) {S : powersetCard G (p^n)}
    {H : Subgroup G} {g : G} (hH : Nat.card H = p^n) (hS : (S : Set G) = g • (H : Set G)) :
    Nat.card (orbit G S) = m := by
  have e := product (G := G) S
  rw [stab, hS, stabilizer_smul_eq_stabilizer_map_conj, stabilizer_subgroup,
    Subgroup.card_map_of_injective (MulAut.conj g).injective, hH, hg, mul_comm] at e
  exact Nat.eq_of_mul_eq_mul_left (pow_pos hp.pos n) e

/-- Let `|G| = p^n*m` with `p` prime. A set of `p^n` elements in an orbit whose size `p` does not divide is a single
right coset `Hs` of its stabiliser, and so the left coset `s(s⁻¹Hs)`. -/
lemma small_is_coset (hp : p.Prime) (hg : Nat.card G = p^n*m) (S : powersetCard G (p^n))
    (hS : ¬ p ∣ Nat.card (orbit G S)) :
    ∃ (H : Subgroup G) (g : G), Nat.card H = p^n ∧ (S : Set G) = g • (H : Set G) := by
  have order : Nat.card (stabilizer G S) = p^n := by
    apply Nat.dvd_antisymm
    · rw [stab]
      exact (freeCount (S : Set G) (toFinite _)).trans (dvd_of_eq (powersetCard.ncard_eq S))
    · apply ((hp.coprime_iff_not_dvd.mpr hS).pow_left n).dvd_of_dvd_mul_left
      rw [product, hg]
      exact dvd_mul_right _ _
  have size : (S : Set G).ncard = p^n := powersetCard.ncard_eq S
  obtain ⟨s, hs⟩ : (S : Set G).Nonempty := by
    apply nonempty_of_ncard_ne_zero
    rw [size]; exact (pow_pos hp.pos n).ne'
  let H := stabilizer G S
  have inside : (fun h => h * s) '' (H : Set G) ⊆ (S : Set G) := by
    rintro _ ⟨h, hh, rfl⟩
    have e : h • (S : Set G) = S := by rw [← translate, mem_stabilizer_iff.mp hh]
    exact e.subset (smul_mem_smul_set hs)
  have single : (fun h => h * s) '' (H : Set G) = (S : Set G) := by
    apply eq_of_subset_of_ncard_le inside
    rw [size, ncard_image_of_injective _ (mul_left_injective s)]
    exact order.ge
  refine ⟨H.map (MulAut.conj s⁻¹).toMonoidHom, s, ?_, ?_⟩
  · rw [Subgroup.card_map_of_injective (MulAut.conj s⁻¹).injective]; exact order
  · rw [← single]
    ext x
    simp only [mem_smul_set_iff_inv_smul_mem, Subgroup.coe_map, mem_image, SetLike.mem_coe,
      smul_eq_mul, MulEquiv.coe_toMonoidHom, MulAut.conj_apply, inv_inv]
    refine exists_congr fun h => and_congr_right fun _ => ?_
    rw [mul_assoc, mul_right_inj]

/-- The subset that a subgroup of order `p^n` is. -/
noncomputable def asSubset (H : {H : Subgroup G // Nat.card H = p^n}) : powersetCard G (p^n) :=
  ⟨(toFinite (H.1 : Set G)).toFinset, by
    rw [powersetCard.mem_iff, ← ncard_eq_toFinset_card]; exact H.2⟩

lemma coe_asSubset (H : {H : Subgroup G // Nat.card H = p^n}) :
    (asSubset H : Set G) = H.1 := by
  rw [← powersetCard.coe_coe]; simp [asSubset]

/-- The small orbits hold `m` subsets for each subgroup of order `p^n`. -/
lemma small_count (hp : p.Prime) (hg : Nat.card G = p^n*m) (hm : ¬ p ∣ m) :
    Nat.card {S : powersetCard G (p^n) // ¬ p ∣ Nat.card (orbit G S)} =
      m * Nat.card {H : Subgroup G // Nat.card H = p^n} := by
  have size (H : {H : Subgroup G // Nat.card H = p^n}) :
      Nat.card (orbit G (asSubset H)) = m :=
    coset_orbit hp hg (g := 1) H.2 (by rw [coe_asSubset, one_smul])
  let f : (Σ H : {H : Subgroup G // Nat.card H = p^n}, orbit G (asSubset H)) →
      {S : powersetCard G (p^n) // ¬ p ∣ Nat.card (orbit G S)} :=
    fun x => ⟨x.2.1, by rw [orbit_eq_iff.mpr x.2.2, size]; exact hm⟩
  have bij : Function.Bijective f := by
    constructor
    · -- only one member of an orbit contains the identity and is a subgroup
      rintro ⟨H, S, hS⟩ ⟨K, T, hT⟩ h
      obtain rfl : S = T := congrArg Subtype.val h
      have hHK : asSubset K ∈ orbit G (asSubset H) := by
        rw [← orbit_eq_iff.mpr hS, orbit_eq_iff.mpr hT]; exact mem_orbit_self _
      obtain ⟨g, hg'⟩ := hHK
      have e : g • (H.1 : Set G) = K.1 := by
        rw [← coe_asSubset, ← translate, ← coe_asSubset K]; exact congrArg _ hg'
      have one : (1 : G) ∈ g • (H.1 : Set G) := e ▸ K.1.one_mem
      rw [mem_smul_set_iff_inv_smul_mem, smul_eq_mul, mul_one] at one
      have same : g • (H.1 : Set G) = H.1 := by
        rw [← mem_stabilizer_iff, stabilizer_subgroup]
        exact inv_mem_iff.mp one
      obtain rfl : H = K := Subtype.ext (SetLike.coe_injective (same.symm.trans e))
      rfl
    · rintro ⟨S, hS⟩
      obtain ⟨H, g, hH, e⟩ := small_is_coset hp hg S hS
      refine ⟨⟨⟨H, hH⟩, S, g, ?_⟩, rfl⟩
      apply SetLike.coe_injective
      change ((g • asSubset ⟨H, hH⟩ : powersetCard G (p^n)) : Set G) = S
      rw [translate, coe_asSubset, e]
  have : Finite (Subgroup G) := Finite.of_injective _ (SetLike.coe_injective (A := Subgroup G))
  let := Fintype.ofFinite {H : Subgroup G // Nat.card H = p^n}
  rw [← Nat.card_congr (Equiv.ofBijective f bij), Nat.card_sigma]
  simp only [size]
  rw [Finset.sum_const, Finset.card_univ, ← Nat.card_eq_fintype_card, smul_eq_mul, mul_comm]

end

/-- Let `G` have order `p^n m`, where the prime `p` does not divide `m`, and let `G` translate its
subsets of `p^n` elements from the left. A subset lies in an orbit whose size `p` does not divide
exactly when it is a left coset of a subgroup of order `p^n`. If `N` is the number of these
subgroups, there are `mN` such subsets, `mN` is congruent modulo `p` to the number of all subsets
of `p^n` elements, which is a binomial coefficient, and `N` is congruent to 1. -/
theorem certificate (G : Type*) [Group G] [Finite G] {p n m : ℕ} (hp : p.Prime)
    (hg : Nat.card G = p^n*m) (hm : ¬ p ∣ m) :
    (∀ S : powersetCard G (p^n), ¬ p ∣ Nat.card (orbit G S) ↔
      ∃ (H : Subgroup G) (g : G), Nat.card H = p^n ∧ (S : Set G) = g • (H : Set G)) ∧
    Nat.card {S : powersetCard G (p^n) // ¬ p ∣ Nat.card (orbit G S)} =
      m * Nat.card {H : Subgroup G // Nat.card H = p^n} ∧
    Nat.card (powersetCard G (p^n)) = (p^n*m).choose (p^n) ∧
    m * Nat.card {H : Subgroup G // Nat.card H = p^n} ≡ (p^n*m).choose (p^n) [MOD p] ∧
    Nat.card {H : Subgroup G // Nat.card H = p^n} ≡ 1 [MOD p] := by
  have count : Nat.card (powersetCard G (p^n)) = (p^n*m).choose (p^n) := by
    rw [← hg]; exact powersetCard.card G _
  have small := small_count (G := G) hp hg hm
  -- the other orbits hold a multiple of `p`
  have total : m * Nat.card {H : Subgroup G // Nat.card H = p^n} ≡
      (p^n*m).choose (p^n) [MOD p] := by
    have split := Nat.card_congr (Equiv.sumCompl
      (fun S : powersetCard G (p^n) => p ∣ Nat.card (orbit G S)))
    rw [Nat.card_sum, small, count] at split
    rw [← split]
    simpa using ((Nat.modEq_zero_iff_dvd.mpr
      (rest (G := G) (X := powersetCard G (p^n)) p)).add_right
        (m * Nat.card {H : Subgroup G // Nat.card H = p^n})).symm
  -- striking out `p` for `n` times
  have binomial (j : ℕ) : (p^j*m).choose (p^j) ≡ m [MOD p] := by
    have : Fact p.Prime := ⟨hp⟩
    induction j with
    | zero => simp; rfl
    | succ j ih =>
      rw [pow_succ', mul_assoc]
      exact Choose.choose_mul_mul_modEq_choose_nat.trans ih
  refine ⟨fun S => ⟨small_is_coset hp hg S, ?_⟩, small, count, total, ?_⟩
  · rintro ⟨H, g, hH, e⟩
    rw [coset_orbit hp hg hH e]; exact hm
  · apply Nat.ModEq.cancel_left_of_coprime (c := m) (hp.coprime_iff_not_dvd.mpr hm)
    rw [mul_one]
    exact total.trans (binomial n)

end Arche.Developments.SylowExistenceFullPowerSubgroup.Claim01
