import Mathlib.Algebra.Order.Group.Pointwise.Interval
import Mathlib.Data.ZMod.QuotientGroup
import Mathlib.GroupTheory.Coset.Card
import Mathlib.Tactic

/-! Certificates for the fixed drills of `dev.grp.cosets.product-formula.size`. -/

set_option autoImplicit false

open Pointwise

namespace Arche.Drills.Items.ProductSize

/-- `dev.grp.cosets.product-formula.size/sums-of-sets`: the three sets of sums, with `3`, `4` and `5`
elements. There are `4`, `4` and `9` pairs. Two different pairs have the same sum in the first and in
the last case, and in the second case no two have. -/
theorem sums_of_sets :
    ((({0, 1} + {0, 1} : Finset ℤ).card = 3) ∧ (({0, 1} + {0, 5} : Finset ℤ).card = 4) ∧
      (({0, 1, 2} + {0, 1, 2} : Finset ℤ).card = 5)) ∧
    (({0, 1} + {0, 1} : Finset ℤ) = {0, 1, 2} ∧ ({0, 1} + {0, 5} : Finset ℤ) = {0, 1, 5, 6} ∧
      ({0, 1, 2} + {0, 1, 2} : Finset ℤ) = {0, 1, 2, 3, 4}) ∧
    (∀ S T : Finset ℤ, (↑(S + T) : Set ℤ) = {n | ∃ s ∈ S, ∃ t ∈ T, s + t = n}) ∧
    ((({0, 1} ×ˢ {0, 1} : Finset (ℤ × ℤ)).card = 4) ∧
      (({0, 1} ×ˢ {0, 5} : Finset (ℤ × ℤ)).card = 4) ∧
      (({0, 1, 2} ×ˢ {0, 1, 2} : Finset (ℤ × ℤ)).card = 9)) ∧
    ((∃ p ∈ ({0, 1} ×ˢ {0, 1} : Finset (ℤ × ℤ)), ∃ q ∈ ({0, 1} ×ˢ {0, 1} : Finset (ℤ × ℤ)),
        p ≠ q ∧ p.1 + p.2 = q.1 + q.2) ∧
      (∀ p ∈ ({0, 1} ×ˢ {0, 5} : Finset (ℤ × ℤ)), ∀ q ∈ ({0, 1} ×ˢ {0, 5} : Finset (ℤ × ℤ)),
        p.1 + p.2 = q.1 + q.2 → p = q) ∧
      (∃ p ∈ ({0, 1, 2} ×ˢ {0, 1, 2} : Finset (ℤ × ℤ)),
        ∃ q ∈ ({0, 1, 2} ×ˢ {0, 1, 2} : Finset (ℤ × ℤ)), p ≠ q ∧ p.1 + p.2 = q.1 + q.2)) := by
  refine ⟨by decide, by decide, fun S T => ?_, by decide, by decide⟩
  ext n
  rw [Finset.mem_coe, Finset.mem_add]
  rfl

/-- The different left cosets `hK` with `h` in `H`. -/
def slabs {G : Type*} [Group G] (H K : Subgroup G) : Set (Set G) :=
  {C | ∃ h ∈ H, C = h • (K : Set G)}

/-- The elements of `H` that name the same left coset of `K` as `h`. -/
def names {G : Type*} [Group G] (H K : Subgroup G) (h : G) : Set G :=
  {h' | h' ∈ H ∧ h' • (K : Set G) = h • (K : Set G)}

/-- The names of one coset form a left coset of `H ∩ K` in `H`. -/
theorem names_eq {G : Type*} [Group G] (H K : Subgroup G) {h : G} (hh : h ∈ H) :
    names H K h = (fun x => h * x) '' ((H ⊓ K : Subgroup G) : Set G) := by
  ext h'
  constructor
  · rintro ⟨a, b⟩
    exact ⟨h⁻¹ * h', ⟨H.mul_mem (H.inv_mem hh) a, (leftCoset_eq_iff K).1 b.symm⟩, by simp⟩
  · rintro ⟨x, ⟨a, b⟩, rfl⟩
    exact ⟨H.mul_mem hh a, ((leftCoset_eq_iff K).2 (by simpa using b)).symm⟩

/-- Each coset has `|H ∩ K|` names. -/
theorem ncard_names {G : Type*} [Group G] (H K : Subgroup G) {h : G} (hh : h ∈ H) :
    (names H K h).ncard = Nat.card (H ⊓ K : Subgroup G) := by
  rw [names_eq H K hh, Set.ncard_image_of_injective _ (mul_right_injective h)]
  rfl

/-- The number of cosets times `|H ∩ K|` is `|H|`, whatever `K` is. -/
theorem ncard_slabs {G : Type*} [Group G] (H K : Subgroup G) :
    (slabs H K).ncard * Nat.card (H ⊓ K : Subgroup G) = Nat.card H := by
  let f : H → slabs H K := fun h => ⟨(h : G) • (K : Set G), h, h.2, rfl⟩
  have e : ∀ y, Nonempty ({h : H // f h = y} ≃ (H ⊓ K : Subgroup G)) := by
    rintro ⟨_, h, hh, rfl⟩
    refine ⟨.trans ?_ ((Equiv.Set.image _ _ (mul_right_injective h)).symm.trans (Equiv.refl _))⟩
    rw [← names_eq H K hh]
    exact ⟨fun a => ⟨a.1, a.1.2, congrArg Subtype.val a.2⟩,
      fun a => ⟨⟨a.1, a.2.1⟩, Subtype.ext a.2.2⟩, fun _ => rfl, fun _ => rfl⟩
  rw [← Nat.card_coe_set_eq, ← Nat.card_prod]
  exact (Nat.card_congr ((Equiv.sigmaFiberEquiv f).symm.trans
    ((Equiv.sigmaCongrRight fun y => (e y).some).trans (Equiv.sigmaEquivProd _ _)))).symm

/-- `HK` has as many elements as the cosets have together: each has `|K|`. -/
theorem ncard_product {G : Type*} [Group G] (H K : Subgroup G) :
    ((H : Set G) * (K : Set G)).ncard = (slabs H K).ncard * Nat.card K := by
  have mem : ∀ g : ((H : Set G) * (K : Set G) : Set G), (g : G) • (K : Set G) ∈ slabs H K := by
    rintro ⟨_, h, hh, k, hk, rfl⟩
    exact ⟨h, hh, (leftCoset_eq_iff K).2 (by simpa using K.inv_mem hk)⟩
  let f : ((H : Set G) * (K : Set G) : Set G) → slabs H K := fun g => ⟨_, mem g⟩
  have e : ∀ y, Nonempty ({g // f g = y} ≃ K) := by
    rintro ⟨_, h, hh, rfl⟩
    refine ⟨(Equiv.ofBijective (fun k : K => ⟨⟨h * k, h, hh, k, k.2, rfl⟩,
      Subtype.ext ((leftCoset_eq_iff K).2 (by simp))⟩) ⟨fun k l a => ?_, ?_⟩).symm⟩
    · have : h * (k : G) = h * l := congrArg (fun a => (a.1.1 : G)) a
      exact Subtype.ext (mul_left_cancel this)
    · rintro ⟨g, hg⟩
      refine ⟨⟨h⁻¹ * g, (leftCoset_eq_iff K).1 (congrArg Subtype.val hg).symm⟩, ?_⟩
      exact Subtype.ext (Subtype.ext (by simp))
  rw [← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq, ← Nat.card_prod]
  exact Nat.card_congr ((Equiv.sigmaFiberEquiv f).symm.trans
    ((Equiv.sigmaCongrRight fun y => (e y).some).trans (Equiv.sigmaEquivProd _ _)))

/-- The group in which the numbers of `count_the_slabs` occur, with `4 · 2000 · 3` elements. -/
abbrev Example : Type :=
  Multiplicative (ZMod 4) × Multiplicative (ZMod 2000) × Multiplicative (ZMod 3)

/-- `dev.grp.cosets.product-formula.size/count-the-slabs`. The drill gave `K` the order `5000`, and
this is impossible: `H ∩ K` is a subgroup of `K`, and `3` does not divide `5000` (second part). So the
theorem is for the order `6000`, and `K` of any other order is in the first part.

First part: if `|H| = 12` and `|H ∩ K| = 3`, then for every `K`, finite or not, there are `4` different
cosets `hK` with `h` in `H`, and each has `3` names in `H`, which form a coset of `H ∩ K`. If `K` has `6000`
elements, so has each coset, and `HK` has `24000`; in general `HK` has `4|K|`.
Third part: such subgroups with `|K| = 6000` exist. -/
theorem count_the_slabs :
    (∀ (G : Type*) [Group G] (H K : Subgroup G), Nat.card H = 12 →
      Nat.card (H ⊓ K : Subgroup G) = 3 →
      (slabs H K).ncard = 4 ∧ (∀ h ∈ H, (names H K h).ncard = 3) ∧
      (Nat.card K = 6000 → ((H : Set G) * (K : Set G)).ncard = 24000) ∧
      ((H : Set G) * (K : Set G)).ncard = 4 * Nat.card K ∧
      (∀ C ∈ slabs H K, C.ncard = Nat.card K) ∧
      (∀ h ∈ H, names H K h = (fun x => h * x) '' ((H ⊓ K : Subgroup G) : Set G))) ∧
    (∀ (G : Type*) [Group G] (H K : Subgroup G),
      ¬ (Nat.card K = 5000 ∧ Nat.card (H ⊓ K : Subgroup G) = 3)) ∧
    (∃ H K : Subgroup Example, Nat.card H = 12 ∧ Nat.card K = 6000 ∧
      Nat.card (H ⊓ K : Subgroup Example) = 3) := by
  refine ⟨fun G _ H K hH h => ?_, fun G _ H K ⟨hK, h⟩ => ?_, ?_⟩
  · have n := ncard_slabs H K
    have four : (slabs H K).ncard = 4 := by rw [hH, h] at n; omega
    have p := ncard_product H K
    rw [four] at p
    refine ⟨four, fun x hx => (ncard_names H K hx).trans h, fun hK => by rw [p, hK], p, ?_,
      fun x hx => names_eq H K hx⟩
    rintro _ ⟨x, _, rfl⟩
    exact Set.ncard_image_of_injective _ (mul_right_injective x)
  · have d := Subgroup.card_dvd_of_le (inf_le_right : H ⊓ K ≤ K)
    rw [h, hK] at d
    omega
  · refine ⟨(⊤ : Subgroup _).prod ((⊥ : Subgroup _).prod ⊤), (⊥ : Subgroup _).prod ⊤, ?_, ?_, ?_⟩
    · simp [Nat.card_congr (Subgroup.prodEquiv _ _).toEquiv]
    · simp [Nat.card_congr (Subgroup.prodEquiv _ _).toEquiv]
    · have : (⊤ : Subgroup (Multiplicative (ZMod 4))).prod
            ((⊥ : Subgroup (Multiplicative (ZMod 2000))).prod
              (⊤ : Subgroup (Multiplicative (ZMod 3)))) ⊓ (⊥ : Subgroup _).prod ⊤ =
          (⊥ : Subgroup _).prod ((⊥ : Subgroup _).prod ⊤) := by
        ext ⟨a, b, c⟩
        simp [Subgroup.mem_prod, and_comm]
      rw [this]
      simp [Nat.card_congr (Subgroup.prodEquiv _ _).toEquiv]

end Arche.Drills.Items.ProductSize
