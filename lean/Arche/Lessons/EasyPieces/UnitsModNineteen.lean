import Mathlib

/-! Certificate of `grp.foundations.eg-units-mod-19-by-order`. Written in Cursor, read against the text by two Opus 5.6 readers. -/

set_option maxHeartbeats 800000
set_option maxRecDepth 2048

namespace Arche.Lessons.EasyPieces.UnitsModNineteen

open scoped Nat
open Finset Subgroup

lemma prime_19 : Nat.Prime 19 := by decide

lemma coprime_two_19 : Nat.Coprime 2 19 := by decide

/-- The residue `2` as a unit of `ZMod 19`. -/
def twoU : (ZMod 19)ˣ := ZMod.unitOfCoprime 2 coprime_two_19

/-- The residue `4` as a unit of `ZMod 19`. -/
def fourU : (ZMod 19)ˣ := ZMod.unitOfCoprime 4 (by decide)

lemma coe_twoU : (twoU : ZMod 19) = 2 := ZMod.coe_unitOfCoprime 2 coprime_two_19

lemma coe_twoU_pow (k : ℕ) : ((twoU ^ k : (ZMod 19)ˣ) : ZMod 19) = (2 : ZMod 19) ^ k := by
  rw [Units.val_pow_eq_pow_val, coe_twoU]

lemma coe_fourU : (fourU : ZMod 19) = 4 := ZMod.coe_unitOfCoprime 4 (by decide)

lemma fourU_eq_twoU_pow_two : fourU = twoU ^ 2 := by
  apply Units.ext
  rw [coe_fourU, coe_twoU_pow, pow_two]
  decide

/-- The listed powers of `2` mod `19`, for `k = 1, …, 18`. -/
lemma two_pow_list :
    (List.range' 1 18).map (fun k => (2 : ZMod 19) ^ k) =
      [2, 4, 8, 16, 13, 7, 14, 9, 18, 17, 15, 11, 3, 6, 12, 5, 10, 1] := by
  decide

lemma two_pow_list_nodup :
    ((List.range' 1 18).map (fun k => (2 : ZMod 19) ^ k)).Nodup := by
  rw [two_pow_list]
  decide

/-- These eighteen residues are the non-zero classes, each once. -/
lemma two_pow_list_toFinset :
    ((List.range' 1 18).map (fun k => (2 : ZMod 19) ^ k)).toFinset =
      (univ : Finset (ZMod 19)).erase 0 := by
  rw [two_pow_list]
  decide

lemma totient_19 : Nat.totient 19 = 18 := by
  rw [Nat.totient_prime prime_19]

lemma totient_18 : Nat.totient 18 = 6 := by decide

lemma card_units_19 : Fintype.card (ZMod 19)ˣ = 18 := by
  rw [ZMod.card_units_eq_totient]
  exact totient_19

lemma two_pow_eighteen : (2 : ZMod 19) ^ 18 = 1 := by decide

lemma two_pow_ne_one {k : ℕ} (hk1 : 0 < k) (hk2 : k < 18) : (2 : ZMod 19) ^ k ≠ 1 := by
  have hk : k ∈ Icc 1 17 := by simp [mem_Icc]; omega
  fin_cases hk <;> decide

lemma orderOf_twoU : orderOf twoU = 18 := by
  refine (orderOf_eq_iff (by decide : 0 < 18)).mpr ⟨?_, ?_⟩
  · apply Units.ext
    rw [Units.val_pow_eq_pow_val, coe_twoU]
    exact two_pow_eighteen
  · intro m hm hmpos h
    apply two_pow_ne_one hmpos hm
    simpa [Units.ext_iff, Units.val_pow_eq_pow_val, coe_twoU] using h

lemma twoU_generates : zpowers twoU = ⊤ := by
  rw [← card_eq_iff_eq_top, Nat.card_zpowers, orderOf_twoU, Nat.card_eq_fintype_card, card_units_19]

lemma isCyclic_units19 : IsCyclic (ZMod 19)ˣ :=
  isCyclic_of_orderOf_eq_card twoU (by rw [orderOf_twoU, Nat.card_eq_fintype_card, card_units_19])

lemma generates_iff_order (x : (ZMod 19)ˣ) : zpowers x = ⊤ ↔ orderOf x = 18 := by
  rw [← card_eq_iff_eq_top, Nat.card_zpowers, Nat.card_eq_fintype_card, card_units_19]

lemma orderOf_twoU_pow (k : ℕ) : orderOf (twoU ^ k) = 18 / Nat.gcd 18 k := by
  rw [orderOf_pow twoU, orderOf_twoU]

lemma generates_pow_iff {k : ℕ} : zpowers (twoU ^ k) = ⊤ ↔ Nat.gcd k 18 = 1 := by
  rw [generates_iff_order, orderOf_twoU_pow, Nat.gcd_comm]
  have hdvd : Nat.gcd k 18 ∣ 18 := Nat.gcd_dvd_right _ _
  constructor
  · intro h
    have : 18 = 18 * Nat.gcd k 18 := by
      nth_rw 1 [← Nat.div_mul_cancel hdvd]
      rw [h]
    have h1 : 18 * 1 = 18 * Nat.gcd k 18 := by simpa using this
    exact (Nat.mul_left_cancel (by decide : 0 < 18) h1).symm
  · intro h
    rw [h]

lemma coprime_exponents :
    (range 18).filter (fun k => Nat.gcd k 18 = 1) = {1, 5, 7, 11, 13, 17} := by
  decide

lemma generator_residues :
    ({1, 5, 7, 11, 13, 17} : Finset ℕ).image (fun k => (2 : ZMod 19) ^ k) =
      {2, 13, 14, 15, 3, 10} := by
  decide

lemma totient_values :
    Nat.totient 1 = 1 ∧ Nat.totient 2 = 1 ∧ Nat.totient 3 = 2 ∧
      Nat.totient 6 = 2 ∧ Nat.totient 9 = 6 ∧ Nat.totient 18 = 6 := by
  decide

lemma totient_column_sum :
    Nat.totient 1 + Nat.totient 2 + Nat.totient 3 + Nat.totient 6 + Nat.totient 9 +
      Nat.totient 18 = 18 := by
  decide

lemma totient_identity_18 : ∑ d ∈ Nat.divisors 18, Nat.totient d = 18 :=
  Nat.sum_totient 18

lemma divisors_18 : Nat.divisors 18 = {1, 2, 3, 6, 9, 18} := by decide

lemma exponents_order_1 : (range 18).filter (fun k => orderOf (twoU ^ k) = 1) = {0} := by
  simp [orderOf_twoU_pow]; decide

lemma exponents_order_2 : (range 18).filter (fun k => orderOf (twoU ^ k) = 2) = {9} := by
  simp [orderOf_twoU_pow]; decide

lemma exponents_order_3 : (range 18).filter (fun k => orderOf (twoU ^ k) = 3) = {6, 12} := by
  simp [orderOf_twoU_pow]; decide

lemma exponents_order_6 : (range 18).filter (fun k => orderOf (twoU ^ k) = 6) = {3, 15} := by
  simp [orderOf_twoU_pow]; decide

lemma exponents_order_9 : (range 18).filter (fun k => orderOf (twoU ^ k) = 9) =
    {2, 4, 8, 10, 14, 16} := by
  simp [orderOf_twoU_pow]; decide

lemma exponents_order_18 : (range 18).filter (fun k => orderOf (twoU ^ k) = 18) =
    {1, 5, 7, 11, 13, 17} := by
  simp [orderOf_twoU_pow]; decide

lemma elements_order_1 :
    ({0} : Finset ℕ).image (fun k => (2 : ZMod 19) ^ k) = {1} := by decide

lemma elements_order_2 :
    ({9} : Finset ℕ).image (fun k => (2 : ZMod 19) ^ k) = {18} := by decide

lemma elements_order_3 :
    ({6, 12} : Finset ℕ).image (fun k => (2 : ZMod 19) ^ k) = {7, 11} := by decide

lemma elements_order_6 :
    ({3, 15} : Finset ℕ).image (fun k => (2 : ZMod 19) ^ k) = {8, 12} := by decide

lemma elements_order_9 :
    ({2, 4, 8, 10, 14, 16} : Finset ℕ).image (fun k => (2 : ZMod 19) ^ k) =
      {4, 16, 9, 17, 6, 5} := by decide

lemma elements_order_18 :
    ({1, 5, 7, 11, 13, 17} : Finset ℕ).image (fun k => (2 : ZMod 19) ^ k) =
      {2, 13, 14, 15, 3, 10} := by decide

/-- The characterisation of exponents of elements of order `d`. -/
lemma order_d_exponents (d : ℕ) (hd : d ∈ Nat.divisors 18) :
    (range 18).filter (fun k => orderOf (twoU ^ k) = d) =
      ((range d).filter (fun r => Nat.gcd r d = 1)).image (fun r => r * (18 / d)) := by
  have : d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 6 ∨ d = 9 ∨ d = 18 := by
    simpa [divisors_18] using hd
  rcases this with rfl | rfl | rfl | rfl | rfl | rfl
  · simp [orderOf_twoU_pow]; decide
  · simp [orderOf_twoU_pow]; decide
  · simp [orderOf_twoU_pow]; decide
  · simp [orderOf_twoU_pow]; decide
  · simp [orderOf_twoU_pow]; decide
  · simp [orderOf_twoU_pow]; decide

lemma order2_val : ((twoU ^ 9 : (ZMod 19)ˣ) : ZMod 19) = 18 := by
  rw [Units.val_pow_eq_pow_val, coe_twoU]
  decide

lemma eighteen_eq_neg_one : (18 : ZMod 19) = -1 := by decide

lemma orderOf_twoU_pow_nine : orderOf (twoU ^ 9) = 2 := by
  rw [orderOf_twoU_pow]; decide

lemma fourU_order : orderOf fourU = 9 := by
  rw [fourU_eq_twoU_pow_two, orderOf_twoU_pow]; decide

lemma fourU_pow (r : ℕ) : fourU ^ r = twoU ^ (2 * r) := by
  rw [fourU_eq_twoU_pow_two, ← pow_mul, mul_comm]

lemma coprime_to_nine :
    (range 9).filter (fun r => Nat.gcd r 9 = 1) = {1, 2, 4, 5, 7, 8} := by
  decide

lemma order9_rs_eq_two_times :
    ({1, 2, 4, 5, 7, 8} : Finset ℕ).image (fun r => 2 * r) =
      {2, 4, 8, 10, 14, 16} := by
  decide

lemma four_pow_residues :
    ({1, 2, 4, 5, 7, 8} : Finset ℕ).image (fun r => (4 : ZMod 19) ^ r) =
      {4, 16, 9, 17, 6, 5} := by
  decide

lemma four_pow_eq_two_pow (r : ℕ) : (4 : ZMod 19) ^ r = (2 : ZMod 19) ^ (2 * r) := by
  rw [pow_mul, show (2 : ZMod 19) ^ 2 = 4 from by decide]

lemma zpowers_fourU_card : Nat.card (zpowers fourU : Subgroup (ZMod 19)ˣ) = 9 := by
  rw [Nat.card_zpowers, fourU_order]

lemma unique_subgroup_order_9 (H : Subgroup (ZMod 19)ˣ) (hH : Nat.card H = 9) :
    H = zpowers fourU := by
  have : IsCyclic (ZMod 19)ˣ := isCyclic_units19
  rw [IsCyclic.subgroup_eq_iff_card_eq, hH, zpowers_fourU_card]

lemma four_pow_generates {r : ℕ} (hr : Nat.gcd r 9 = 1) :
    zpowers (fourU ^ r) = zpowers fourU := by
  have : IsCyclic (ZMod 19)ˣ := isCyclic_units19
  rw [IsCyclic.subgroup_eq_iff_card_eq, Nat.card_zpowers, Nat.card_zpowers, orderOf_pow, fourU_order]
  rw [Nat.gcd_comm, hr]

lemma card_order_eq_totient {d : ℕ} (hd : d ∣ 18) :
    #{x : (ZMod 19)ˣ | orderOf x = d} = Nat.totient d := by
  have : IsCyclic (ZMod 19)ˣ := isCyclic_units19
  have hdc : d ∣ Fintype.card (ZMod 19)ˣ := by
    rwa [card_units_19]
  exact IsCyclic.card_orderOf_eq_totient hdc

lemma card_generators : #{x : (ZMod 19)ˣ | orderOf x = 18} = 6 := by
  rw [card_order_eq_totient (by decide), totient_18]

lemma twoU_pow_image : (range 18).image (fun k => twoU ^ k) = univ := by
  have ha : ∀ x : (ZMod 19)ˣ, x ∈ zpowers twoU := by
    intro x
    rw [twoU_generates]
    exact mem_top x
  simpa [orderOf_twoU] using IsCyclic.image_range_orderOf ha

lemma elements_of_order_d (d : ℕ) (hd : d ∈ Nat.divisors 18) :
    (univ : Finset (ZMod 19)ˣ).filter (fun x => orderOf x = d) =
      ((range d).filter (fun r => Nat.gcd r d = 1)).image (fun r => twoU ^ (r * (18 / d))) := by
  ext x
  constructor
  · intro hx
    have hord : orderOf x = d := (mem_filter.mp hx).2
    have : x ∈ (range 18).image (fun k => twoU ^ k) := by simp [twoU_pow_image]
    obtain ⟨k, hk, rfl⟩ := mem_image.mp this
    have hk' : k ∈ (range 18).filter (fun k => orderOf (twoU ^ k) = d) :=
      mem_filter.mpr ⟨hk, hord⟩
    rw [order_d_exponents d hd] at hk'
    obtain ⟨r, hr, rfl⟩ := mem_image.mp hk'
    exact mem_image.mpr ⟨r, hr, rfl⟩
  · intro hx
    obtain ⟨r, hr, rfl⟩ := mem_image.mp hx
    have : r * (18 / d) ∈ (range 18).filter (fun k => orderOf (twoU ^ k) = d) := by
      rw [order_d_exponents d hd]
      exact mem_image.mpr ⟨r, hr, rfl⟩
    exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp this).2⟩

lemma generators_as_units :
    (univ : Finset (ZMod 19)ˣ).filter (fun x => orderOf x = 18) =
      ({1, 5, 7, 11, 13, 17} : Finset ℕ).image (fun k => twoU ^ k) := by
  rw [elements_of_order_d 18 (by simp [divisors_18]), coprime_exponents]
  refine image_congr ?_
  intro k hk
  simp

lemma elements_order_9_as_four_pows :
    (univ : Finset (ZMod 19)ˣ).filter (fun x => orderOf x = 9) =
      ({1, 2, 4, 5, 7, 8} : Finset ℕ).image (fun r => fourU ^ r) := by
  ext x
  simp only [mem_filter, mem_univ, true_and, mem_image]
  constructor
  · intro hx
    have hx' : x ∈ (range 18).image (fun k => twoU ^ k) := by
      simp [twoU_pow_image]
    obtain ⟨k, hk, rfl⟩ := mem_image.mp hx'
    have hk18 : k ∈ (range 18).filter (fun k => orderOf (twoU ^ k) = 9) := by
      simp [mem_filter, hk, hx]
    rw [exponents_order_9] at hk18
    have : k ∈ ({1, 2, 4, 5, 7, 8} : Finset ℕ).image (fun r => 2 * r) := by
      simpa [order9_rs_eq_two_times] using hk18
    obtain ⟨r, hr, hk'⟩ := mem_image.mp this
    refine ⟨r, hr, ?_⟩
    rw [fourU_pow, hk']
  · rintro ⟨r, hr, rfl⟩
    rw [fourU_pow, orderOf_twoU_pow]
    have : r ∈ ({1, 2, 4, 5, 7, 8} : Finset ℕ) := hr
    fin_cases this <;> decide

theorem main :
    -- powers of 2 mod 19
    (List.range' 1 18).map (fun k => (2 : ZMod 19) ^ k) =
        [2, 4, 8, 16, 13, 7, 14, 9, 18, 17, 15, 11, 3, 6, 12, 5, 10, 1] ∧
    ((List.range' 1 18).map (fun k => (2 : ZMod 19) ^ k)).Nodup ∧
    ((List.range' 1 18).map (fun k => (2 : ZMod 19) ^ k)).toFinset =
      (univ : Finset (ZMod 19)).erase 0 ∧
    -- unit group order and cyclicity
    Nat.totient 19 = 18 ∧
    Fintype.card (ZMod 19)ˣ = 18 ∧
    IsCyclic (ZMod 19)ˣ ∧
    orderOf twoU = 18 ∧
    zpowers twoU = ⊤ ∧
    (twoU : ZMod 19) = 2 ∧
    -- generators: 2^k with 0 ≤ k ≤ 17 and gcd(k,18)=1
    (range 18).filter (fun k => Nat.gcd k 18 = 1) = {1, 5, 7, 11, 13, 17} ∧
    (∀ k : ℕ, k < 18 → (zpowers (twoU ^ k) = ⊤ ↔ Nat.gcd k 18 = 1)) ∧
    ({1, 5, 7, 11, 13, 17} : Finset ℕ).image (fun k => (2 : ZMod 19) ^ k) =
      {2, 13, 14, 15, 3, 10} ∧
    Nat.totient 18 = 6 ∧
    (∀ x : (ZMod 19)ˣ, zpowers x = ⊤ ↔ orderOf x = 18) ∧
    #{x : (ZMod 19)ˣ | orderOf x = 18} = 6 ∧
    (univ : Finset (ZMod 19)ˣ).filter (fun x => orderOf x = 18) =
      ({1, 5, 7, 11, 13, 17} : Finset ℕ).image (fun k => twoU ^ k) ∧
    -- divisors and totient table
    Nat.divisors 18 = {1, 2, 3, 6, 9, 18} ∧
    (∀ d ∈ Nat.divisors 18,
      (range 18).filter (fun k => orderOf (twoU ^ k) = d) =
        ((range d).filter (fun r => Nat.gcd r d = 1)).image (fun r => r * (18 / d))) ∧
    (∀ d ∈ Nat.divisors 18,
      (univ : Finset (ZMod 19)ˣ).filter (fun x => orderOf x = d) =
        ((range d).filter (fun r => Nat.gcd r d = 1)).image
          (fun r => twoU ^ (r * (18 / d)))) ∧
    -- table rows
    (range 18).filter (fun k => orderOf (twoU ^ k) = 1) = {0} ∧
    ({0} : Finset ℕ).image (fun k => (2 : ZMod 19) ^ k) = {1} ∧
    Nat.totient 1 = 1 ∧
    (range 18).filter (fun k => orderOf (twoU ^ k) = 2) = {9} ∧
    ({9} : Finset ℕ).image (fun k => (2 : ZMod 19) ^ k) = {18} ∧
    Nat.totient 2 = 1 ∧
    (range 18).filter (fun k => orderOf (twoU ^ k) = 3) = {6, 12} ∧
    ({6, 12} : Finset ℕ).image (fun k => (2 : ZMod 19) ^ k) = {7, 11} ∧
    Nat.totient 3 = 2 ∧
    (range 18).filter (fun k => orderOf (twoU ^ k) = 6) = {3, 15} ∧
    ({3, 15} : Finset ℕ).image (fun k => (2 : ZMod 19) ^ k) = {8, 12} ∧
    Nat.totient 6 = 2 ∧
    (range 18).filter (fun k => orderOf (twoU ^ k) = 9) = {2, 4, 8, 10, 14, 16} ∧
    ({2, 4, 8, 10, 14, 16} : Finset ℕ).image (fun k => (2 : ZMod 19) ^ k) =
      {4, 16, 9, 17, 6, 5} ∧
    Nat.totient 9 = 6 ∧
    (range 18).filter (fun k => orderOf (twoU ^ k) = 18) = {1, 5, 7, 11, 13, 17} ∧
    ({1, 5, 7, 11, 13, 17} : Finset ℕ).image (fun k => (2 : ZMod 19) ^ k) =
      {2, 13, 14, 15, 3, 10} ∧
    Nat.totient 18 = 6 ∧
    -- last column sums to 18, totient identity
    Nat.totient 1 + Nat.totient 2 + Nat.totient 3 + Nat.totient 6 + Nat.totient 9 +
      Nat.totient 18 = 18 ∧
    ∑ d ∈ Nat.divisors 18, Nat.totient d = 18 ∧
    (∀ d ∈ Nat.divisors 18, #{x : (ZMod 19)ˣ | orderOf x = d} = Nat.totient d) ∧
    -- the element of order 2 is 18 ≡ -1
    ((twoU ^ 9 : (ZMod 19)ˣ) : ZMod 19) = 18 ∧
    (18 : ZMod 19) = -1 ∧
    orderOf (twoU ^ 9) = 2 ∧
    -- elements of order 9 are 4^r = 2^{2r} for r = 1,2,4,5,7,8, generators of ⟨4⟩
    fourU = twoU ^ 2 ∧
    (fourU : ZMod 19) = 4 ∧
    orderOf fourU = 9 ∧
    Nat.card (zpowers fourU : Subgroup (ZMod 19)ˣ) = 9 ∧
    (∀ H : Subgroup (ZMod 19)ˣ, Nat.card H = 9 → H = zpowers fourU) ∧
    (range 9).filter (fun r => Nat.gcd r 9 = 1) = {1, 2, 4, 5, 7, 8} ∧
    (∀ r : ℕ, fourU ^ r = twoU ^ (2 * r)) ∧
    (∀ r : ℕ, (4 : ZMod 19) ^ r = (2 : ZMod 19) ^ (2 * r)) ∧
    ({1, 2, 4, 5, 7, 8} : Finset ℕ).image (fun r => (4 : ZMod 19) ^ r) =
      {4, 16, 9, 17, 6, 5} ∧
    (univ : Finset (ZMod 19)ˣ).filter (fun x => orderOf x = 9) =
      ({1, 2, 4, 5, 7, 8} : Finset ℕ).image (fun r => fourU ^ r) ∧
    (∀ r ∈ ({1, 2, 4, 5, 7, 8} : Finset ℕ), zpowers (fourU ^ r) = zpowers fourU) := by
  refine ⟨two_pow_list, two_pow_list_nodup, two_pow_list_toFinset, totient_19, card_units_19,
    isCyclic_units19, orderOf_twoU, twoU_generates, coe_twoU, coprime_exponents, ?_,
    generator_residues, totient_18, generates_iff_order, card_generators, generators_as_units,
    divisors_18, order_d_exponents, elements_of_order_d,
    exponents_order_1, elements_order_1, totient_values.1, exponents_order_2, elements_order_2,
    totient_values.2.1, exponents_order_3, elements_order_3, totient_values.2.2.1,
    exponents_order_6, elements_order_6, totient_values.2.2.2.1, exponents_order_9,
    elements_order_9, totient_values.2.2.2.2.1, exponents_order_18, elements_order_18,
    totient_values.2.2.2.2.2, totient_column_sum, totient_identity_18, ?_, order2_val,
    eighteen_eq_neg_one, orderOf_twoU_pow_nine, fourU_eq_twoU_pow_two, coe_fourU, fourU_order,
    zpowers_fourU_card, unique_subgroup_order_9, coprime_to_nine, fourU_pow, ?_,
    four_pow_residues, elements_order_9_as_four_pows, ?_⟩
  · intro k hk; exact generates_pow_iff
  · intro d hd
    exact card_order_eq_totient (Nat.dvd_of_mem_divisors hd)
  · exact four_pow_eq_two_pow
  · intro r hr
    have hr' : r ∈ (range 9).filter (fun r => Nat.gcd r 9 = 1) := by
      simpa [coprime_to_nine] using hr
    exact four_pow_generates (by simp [mem_filter] at hr'; exact hr'.2)

end Arche.Lessons.EasyPieces.UnitsModNineteen
