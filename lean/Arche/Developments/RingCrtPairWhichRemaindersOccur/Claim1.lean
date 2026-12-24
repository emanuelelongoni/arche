import Mathlib.Algebra.Order.Group.Finset
import Mathlib.Data.Int.Interval
import Mathlib.Data.Set.Card
import Mathlib.Tactic.NormNum

set_option autoImplicit false

namespace Arche.Developments.RingCrtPairWhichRemaindersOccur.Claim1

/-!
Certificate for the claim `m1` of `dev.ring.crt.pair.which-remainders-occur`, stated in the section
"What two remainders have in common": which pairs `(r, s)` with `0 ≤ r < 8` and `0 ≤ s < 12` are the
remainders of an integer on division by `8` and by `12`.

As in the text, a pair that occurs passes the test `4 ∣ r - s`, and the converse is a count: the
numbers `0, 1, …, 23` have `24` different pairs, these pass the test, and only `24` pairs pass it.
No integer with a given pair is constructed.
-/

/-- The pair of remainders of `x` on division by `8` and by `12`. -/
def rem (x : ℤ) : ℤ × ℤ := (x % 8, x % 12)

/-- All pairs `(r, s)` with `0 ≤ r < 8` and `0 ≤ s < 12`. -/
def pairs : Finset (ℤ × ℤ) := Finset.Ico 0 8 ×ˢ Finset.Ico 0 12

/-- The pairs that pass the test. -/
def passing : Finset (ℤ × ℤ) := pairs.filter fun p => 4 ∣ p.1 - p.2

theorem mem_pairs (p : ℤ × ℤ) : p ∈ pairs ↔ (0 ≤ p.1 ∧ p.1 < 8) ∧ 0 ≤ p.2 ∧ p.2 < 12 := by
  simp only [pairs, Finset.mem_product, Finset.mem_Ico]

/-- `8` divides `x - r` and `12` divides `x - s`, so `4` divides both and their difference. -/
theorem test (x r s : ℤ) (hr : 8 ∣ x - r) (hs : 12 ∣ x - s) : 4 ∣ r - s := by
  have h1 : (4 : ℤ) ∣ x - r := dvd_trans (by norm_num) hr
  have h2 : (4 : ℤ) ∣ x - s := dvd_trans (by norm_num) hs
  have h := Int.dvd_sub h2 h1
  rwa [sub_sub_sub_cancel_left] at h

/-- The pair of every integer passes the test. -/
theorem rem_passes (x : ℤ) : rem x ∈ passing := by
  refine Finset.mem_filter.mpr ⟨(mem_pairs _).mpr ?_, ?_⟩
  · simp only [rem]
    omega
  · exact test x _ _ (Int.dvd_self_sub_emod) (Int.dvd_self_sub_emod)

/-- Two integers have the same pair exactly when `24` divides their difference. -/
theorem same_pair (x y : ℤ) : rem x = rem y ↔ 24 ∣ x - y := by
  simp only [rem, Prod.mk.injEq]
  omega

/-- For each `r` there are three numbers `s` that pass the test. -/
theorem three_each : ∀ r ∈ Finset.Ico (0 : ℤ) 8,
    ((Finset.Ico (0 : ℤ) 12).filter fun s => 4 ∣ r - s).card = 3 := by
  decide

/-- So `8 * 3 = 24` pairs pass it. -/
theorem card_passing : passing.card = 24 := by
  rw [passing, pairs, Finset.card_filter, Finset.sum_product,
    Finset.sum_congr rfl fun r hr => (Finset.card_filter _ _).symm.trans (three_each r hr)]
  rfl

/-- The numbers `0, 1, …, 23` have `24` different pairs. -/
theorem card_image : ((Finset.Ico (0 : ℤ) 24).image rem).card = 24 := by
  rw [Finset.card_image_of_injOn, Int.card_Ico]
  · rfl
  · intro x hx y hy h
    have := (same_pair x y).mp h
    simp only [Finset.coe_Ico, Set.mem_Ico] at hx hy
    omega

/-- So these numbers have all the pairs that pass the test. -/
theorem image_eq : (Finset.Ico (0 : ℤ) 24).image rem = passing := by
  refine Finset.eq_of_subset_of_card_le ?_ (by rw [card_passing, card_image])
  intro p hp
  obtain ⟨x, -, rfl⟩ := Finset.mem_image.mp hp
  exact rem_passes x

/-- A pair occurs exactly when it passes the test. -/
theorem occurs_iff (p : ℤ × ℤ) : (∃ x, rem x = p) ↔ p ∈ passing := by
  constructor
  · rintro ⟨x, rfl⟩
    exact rem_passes x
  · intro hp
    rw [← image_eq] at hp
    obtain ⟨x, -, h⟩ := Finset.mem_image.mp hp
    exact ⟨x, h⟩

/-- The claim `m1`. -/
theorem certificate :
    -- which pairs occur
    (∀ r s : ℤ, 0 ≤ r → r < 8 → 0 ≤ s → s < 12 →
      ((∃ x : ℤ, x % 8 = r ∧ x % 12 = s) ↔ 4 ∣ r - s)) ∧
    -- there are `96` pairs, and `24` of them occur
    {p : ℤ × ℤ | (0 ≤ p.1 ∧ p.1 < 8) ∧ 0 ≤ p.2 ∧ p.2 < 12}.ncard = 96 ∧
    {p : ℤ × ℤ | ((0 ≤ p.1 ∧ p.1 < 8) ∧ 0 ≤ p.2 ∧ p.2 < 12) ∧
      ∃ x : ℤ, x % 8 = p.1 ∧ x % 12 = p.2}.ncard = 24 ∧
    -- the pairs `(3, 7)`, `(3, 6)` and `(3, 5)`
    ((19 : ℤ) % 8 = 3 ∧ (19 : ℤ) % 12 = 7) ∧
    (¬ ∃ x : ℤ, x % 8 = 3 ∧ x % 12 = 6) ∧
    (¬ ∃ x : ℤ, x % 8 = 3 ∧ x % 12 = 5) ∧
    -- which integers have the same pair
    (∀ x y : ℤ, (x % 8 = y % 8 ∧ x % 12 = y % 12) ↔ 24 ∣ x - y) := by
  have iff (r s : ℤ) (h0 : 0 ≤ r) (h1 : r < 8) (h2 : 0 ≤ s) (h3 : s < 12) :
      (∃ x : ℤ, x % 8 = r ∧ x % 12 = s) ↔ 4 ∣ r - s := by
    have h := occurs_iff (r, s)
    simp only [rem, Prod.mk.injEq, passing, Finset.mem_filter, mem_pairs] at h
    exact h.trans (and_iff_right ⟨⟨h0, h1⟩, h2, h3⟩)
  refine ⟨iff, ?_, ?_, by norm_num, ?_, ?_, fun x y => ?_⟩
  · have h : {p : ℤ × ℤ | (0 ≤ p.1 ∧ p.1 < 8) ∧ 0 ≤ p.2 ∧ p.2 < 12} = ↑pairs :=
      Set.ext fun p => (mem_pairs p).symm
    rw [h, Set.ncard_coe_finset, pairs, Finset.card_product]
    rfl
  · have h : {p : ℤ × ℤ | ((0 ≤ p.1 ∧ p.1 < 8) ∧ 0 ≤ p.2 ∧ p.2 < 12) ∧
        ∃ x : ℤ, x % 8 = p.1 ∧ x % 12 = p.2} = ↑passing := by
      ext p
      rw [Set.mem_ofPred_eq, Finset.mem_coe, passing, Finset.mem_filter, mem_pairs]
      exact and_congr_right fun ⟨⟨h0, h1⟩, h2, h3⟩ => iff p.1 p.2 h0 h1 h2 h3
    rw [h, Set.ncard_coe_finset, card_passing]
  · rw [iff 3 6 (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
    norm_num
  · rw [iff 3 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
    norm_num
  · have h := same_pair x y
    simpa only [rem, Prod.mk.injEq] using h

end Arche.Developments.RingCrtPairWhichRemaindersOccur.Claim1
