import Arche.Lessons.GroupProofs.ProductsSemidirect2.DihedralCoordinates
import Arche.Lessons.Products.InternalProductRecognition

/-!
For odd `m ≥ 3` the dihedral group of the `2m`-gon is the internal direct product of `⟨r ^ m⟩` and
`⟨r ^ 2, s⟩`.
-/

set_option autoImplicit false

namespace Arche.Lessons.GroupProofs.ProductsSemidirect2.DihedralSplitting

open Arche.Lessons.Products.DihedralRecognition Multiplicative Shared
  ProductsSemidirect2.Polygon DihedralCoordinates
open scoped Pointwise

variable {m : ℕ} [NeZero m]

omit [NeZero m] in
theorem three_le (hm : 3 ≤ m) : 3 ≤ 2 * m := by omega

/-- `⟨r ^ m⟩`. -/
noncomputable abbrev A (m : ℕ) [NeZero m] : Subgroup (D (2 * m)) := Subgroup.zpowers (r ^ m)

/-- `⟨r ^ 2, s⟩`. -/
noncomputable abbrev B (m : ℕ) [NeZero m] : Subgroup (D (2 * m)) := Subgroup.closure {r ^ 2, s}

/-- `r ^ m` is its own inverse. -/
theorem half_sq (hm : 3 ≤ m) : (r ^ m : D (2 * m)) * r ^ m = 1 := by
  rw [← pow_add, ← two_mul]; exact (relations (three_le hm)).1

/-- `s r ^ m s⁻¹ = r ^ (-m) = r ^ m`. -/
theorem conj_half (hm : 3 ≤ m) : (s : D (2 * m)) * r ^ m * s⁻¹ = r ^ m := by
  rw [← conj_pow, (relations (three_le hm)).2.2, inv_pow]
  exact (eq_inv_of_mul_eq_one_left (half_sq hm)).symm

/-- `r ^ m` commutes with `r` and `s`, so it is central. -/
theorem half_central (hm : 3 ≤ m) (g : D (2 * m)) : g * r ^ m = r ^ m * g := by
  have cr : Commute (r : D (2 * m)) (r ^ m) := Commute.self_pow _ _
  have cs : Commute (s : D (2 * m)) (r ^ m) := mul_inv_eq_iff_eq_mul.1 (conj_half hm)
  obtain ⟨⟨i, j⟩, rfl⟩ := (theta_bijective (three_le hm)).2 g
  have e := theta_apply (three_le hm) i.toAdd j.toAdd
  change theta (three_le hm) ⟨i, j⟩ = _ at e
  rw [e]
  exact ((cr.pow_left _).mul_left (cs.pow_left _)).eq

/-- The dihedral relations of `r ^ 2` and `s`, with a rotation of order `m`. -/
noncomputable def sub (hm : 3 ≤ m) : P m →* D (2 * m) :=
  pairHom m (r ^ 2) s (by rw [← pow_mul]; exact (relations (three_le hm)).1)
    (relations (three_le hm)).2.1 (by rw [← conj_pow, (relations (three_le hm)).2.2, inv_pow])

theorem sub_apply (hm : 3 ≤ m) (i : ZMod m) (j : ZMod 2) :
    sub hm ⟨ofAdd i, ofAdd j⟩ = r ^ (2 * i.val) * s ^ j.val := by
  rw [sub, pairHom_apply, powers_val, reflection_val, pow_mul]

theorem sub_injective (hm : 3 ≤ m) : Function.Injective (sub hm) := by
  rw [← MonoidHom.ker_eq_bot_iff]
  refine eq_bot_iff.2 fun u hu => ?_
  obtain ⟨i, j⟩ := u
  have e : (r : D (2 * m)) ^ (2 * i.toAdd.val) * s ^ j.toAdd.val = 1 :=
    (sub_apply hm i.toAdd j.toAdd).symm.trans hu
  have at0 : v ((2 * i.toAdd.val : ℕ) : ZMod (2 * m)) = v (0 : ZMod (2 * m)) := by
    rw [← word_v_zero _ j.toAdd.val, e]; rfl
  have lt : i.toAdd.val < m := ZMod.val_lt i.toAdd
  have dvd := (ZMod.natCast_eq_zero_iff _ _).1 (v_injective at0)
  have i0 : i.toAdd.val = 0 := by
    have := Nat.eq_zero_of_dvd_of_lt dvd (by omega)
    omega
  rw [i0, mul_zero, pow_zero, one_mul] at e
  rcases bits j with rfl | rfl
  · exact Subgroup.mem_bot.2 (SemidirectProduct.ext (toAdd.injective ((ZMod.val_eq_zero _).1 i0)) rfl)
  · exact (s_ne_one (three_le hm)
      (by rwa [toAdd_ofAdd, show (1 : ZMod 2).val = 1 by decide, pow_one] at e)).elim

/-- `⟨r ^ 2, s⟩` consists of the products `r ^ (2i) s ^ j`. -/
theorem sub_range (hm : 3 ≤ m) : (sub hm).range = B m := by
  apply le_antisymm
  · rintro _ ⟨⟨i, j⟩, rfl⟩
    have e := sub_apply hm i.toAdd j.toAdd
    change sub hm ⟨i, j⟩ = _ at e
    rw [e, pow_mul]
    exact mul_mem (pow_mem (Subgroup.subset_closure (Or.inl rfl)) _)
      (pow_mem (Subgroup.subset_closure (Or.inr rfl)) _)
  · rw [Subgroup.closure_le]
    have : Fact (1 < m) := ⟨by omega⟩
    rintro _ (rfl | rfl)
    · refine ⟨⟨ofAdd 1, ofAdd 0⟩, ?_⟩
      rw [sub_apply, ZMod.val_one, ZMod.val_zero, pow_zero, mul_one, mul_one]
    · refine ⟨⟨ofAdd 0, ofAdd 1⟩, ?_⟩
      rw [sub_apply, ZMod.val_zero, show (1 : ZMod 2).val = 1 by decide, mul_zero, pow_zero, one_mul,
        pow_one]

theorem card_B (hm : 3 ≤ m) : Nat.card (B m) = 2 * m := by
  rw [← sub_range hm, ← Nat.card_congr (MonoidHom.ofInjective (sub_injective hm)).toEquiv, card_P]

theorem index_B (hm : 3 ≤ m) : (B m).index = 2 := by
  have h := (B m).card_mul_index
  rw [card_B hm, card_D (three_le hm), mul_comm 2 (2 * m)] at h
  exact Nat.eq_of_mul_eq_mul_left (by omega) h

/-- `r ^ m` is neither an even power of `r` nor an even power of `r` times `s`: the label `0` goes
to `m`, which is odd. -/
theorem half_notMem (hm : 3 ≤ m) (odd : Odd m) : (r ^ m : D (2 * m)) ∉ B m := by
  rw [← sub_range hm]
  rintro ⟨⟨i, j⟩, h⟩
  have e : (r : D (2 * m)) ^ (2 * i.toAdd.val) * s ^ j.toAdd.val = r ^ m :=
    (sub_apply hm i.toAdd j.toAdd).symm.trans h
  have at0 : v ((2 * i.toAdd.val : ℕ) : ZMod (2 * m)) = v ((m : ℕ) : ZMod (2 * m)) := by
    rw [← word_v_zero _ j.toAdd.val, e, pow_v, zero_add]
  have lt : i.toAdd.val < m := ZMod.val_lt i.toAdd
  have mod := (ZMod.natCast_eq_natCast_iff' _ _ _).1 (v_injective at0)
  rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at mod
  obtain ⟨k, hk⟩ := odd
  omega

theorem card_A (hm : 3 ≤ m) (odd : Odd m) : Nat.card (A m) = 2 := by
  rw [Nat.card_zpowers]
  exact orderOf_eq_prime (by rw [pow_two]; exact half_sq hm)
    fun h => half_notMem hm odd (h ▸ one_mem _)

theorem disjoint (hm : 3 ≤ m) (odd : Odd m) : A m ⊓ B m = ⊥ := by
  refine eq_bot_iff.2 ?_
  rintro _ ⟨⟨k, rfl⟩, h⟩
  have sq : (r ^ m : D (2 * m)) ^ (2 : ℤ) = 1 := by
    rw [zpow_two]; exact half_sq hm
  rcases Int.even_or_odd' k with ⟨l, rfl | rfl⟩
  · change (r ^ m : D (2 * m)) ^ (2 * l) ∈ _
    rw [zpow_mul, sq, one_zpow]; exact one_mem _
  · change (r ^ m : D (2 * m)) ^ (2 * l + 1) ∈ B m at h
    rw [zpow_add, zpow_mul, sq, one_zpow, one_mul, zpow_one] at h
    exact (half_notMem hm odd h).elim

/-- Certifies
`grp.products.dihedral-splitting-twice-odd.proof-split-off-the-central-half-turn`. -/
theorem splitOffTheCentralHalfTurn (hm : 3 ≤ m) (odd : Odd m) :
    (∀ g : D (2 * m), g * r ^ m = r ^ m * g) ∧
    Subgroup.closure {(r : D (2 * m)), s} = ⊤ ∧
    -- the internal direct product
    (A m).Normal ∧ (B m).Normal ∧ (A m : Set (D (2 * m))) * (B m : Set (D (2 * m))) = Set.univ ∧
    A m ⊓ B m = ⊥ ∧
    (∃ μ : A m × B m ≃* D (2 * m), ∀ a b, μ (a, b) = (a : D (2 * m)) * (b : D (2 * m))) ∧
    -- the two factors
    Nonempty (A m ≃* Multiplicative (ZMod 2)) ∧ (B m).index = 2 ∧ Nonempty (B m ≃* D m) := by
  have gen : Subgroup.closure {(r : D (2 * m)), s} = ⊤ := by
    refine eq_top_iff.2 fun g _ => ?_
    obtain ⟨⟨i, j⟩, rfl⟩ := (theta_bijective (three_le hm)).2 g
    have e := theta_apply (three_le hm) i.toAdd j.toAdd
    change theta (three_le hm) ⟨i, j⟩ = _ at e
    rw [e]
    exact mul_mem (pow_mem (Subgroup.subset_closure (Or.inl rfl)) _)
      (pow_mem (Subgroup.subset_closure (Or.inr rfl)) _)
  have nA : (A m).Normal := ⟨by
    rintro _ ⟨k, rfl⟩ g
    refine ⟨k, ?_⟩
    change (r ^ m : D (2 * m)) ^ k = g * (r ^ m) ^ k * g⁻¹
    rw [← conj_zpow, half_central hm, mul_inv_cancel_right]⟩
  have nB : (B m).Normal := Subgroup.normal_of_index_eq_two (index_B hm)
  have : Finite (D (2 * m)) := Nat.finite_of_card_ne_zero (by rw [card_D (three_le hm)]; omega)
  have comp : (A m).IsComplement' (B m) := Subgroup.isComplement'_of_card_mul_and_disjoint
    (by rw [card_A hm odd, card_B hm, card_D (three_le hm)]) (disjoint_iff.2 (disjoint hm odd))
  have full := comp.mul_eq
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  exact ⟨half_central hm, gen, nA, nB, full, disjoint hm odd,
    Arche.Lessons.Products.InternalProductRecognition.product_recognition.{0, 0, 0}.1 _ _ nA nB full
      (disjoint hm odd),
    ⟨mulEquivOfPrimeCardEq (p := 2) (card_A hm odd) (card_C 2)⟩, index_B hm,
    ⟨(MulEquiv.subgroupCongr (sub_range hm).symm).trans
      ((MonoidHom.ofInjective (sub_injective hm)).symm.trans (thetaEquiv hm))⟩⟩

end Arche.Lessons.GroupProofs.ProductsSemidirect2.DihedralSplitting
