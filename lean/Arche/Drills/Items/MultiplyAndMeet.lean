import Mathlib.GroupTheory.Index
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.GroupTheory.Perm.Cycle.Concrete
import Mathlib.GroupTheory.SpecificGroups.Alternating
import Mathlib.Data.ZMod.QuotientGroup
import Mathlib.Tactic

/-!
Certificates for the drills of
`library/drills/dev.grp.cosets.index.multiply-and-meet.yaml`.

`H.index` is the number of left cosets of `H`. It is `0` in Lean when there are infinitely many, so
"finite index" is written `≠ 0`. The points `1, 2, 3, 4` of a permutation are `0, 1, 2, 3`, and the
products `f * g` of permutations are read from right to left. The multiples of `n` in `ℤ` are
`AddSubgroup.zmultiples n`. Where a sentence about every group is refuted in `ℤ`, the group is
`Multiplicative ℤ`, which is `ℤ` with its addition written as a product.
-/

set_option autoImplicit false

open Pointwise

namespace Arche.Drills.Items.MultiplyAndMeet

/-! ### Shared -/

section Shared

variable {G : Type*} [Group G]

/-- The pairs (left coset of `H`, left coset of `K`) that occur, that is, that have an element in
common, are as many as the left cosets of `H ∩ K`. This holds for infinite indices too. -/
theorem pairs_occurring (H K : Subgroup G) :
    (Set.range fun g : G => ((g : G ⧸ H), (g : G ⧸ K))).ncard = (H ⊓ K).index := by
  have e : QuotientGroup.leftRel (H ⊓ K) =
      Setoid.ker (fun g : G => ((g : G ⧸ H), (g : G ⧸ K))) := by
    ext x y
    rw [QuotientGroup.leftRel_apply, Setoid.ker_def, Prod.mk.injEq, QuotientGroup.eq,
      QuotientGroup.eq, Subgroup.mem_inf]
  change Nat.card _ = Nat.card (Quotient (QuotientGroup.leftRel (H ⊓ K)))
  rw [e]
  exact (Nat.card_congr (Setoid.quotientKerEquivRange _)).symm

/-- All pairs occur exactly when every left coset of `H` meets every left coset of `K`. -/
theorem all_occur_iff_meet (H K : Subgroup G) :
    (Set.range fun g : G => ((g : G ⧸ H), (g : G ⧸ K))) = Set.univ ↔
      ∀ a b : G, (a • (H : Set G) ∩ b • (K : Set G)).Nonempty := by
  have mem : ∀ (L : Subgroup G) (a g : G), g ∈ a • (L : Set G) ↔ (g : G ⧸ L) = a := by
    intro L a g
    rw [Set.mem_smul_set_iff_inv_smul_mem, smul_eq_mul, SetLike.mem_coe, eq_comm, QuotientGroup.eq]
  rw [Set.eq_univ_iff_forall]
  constructor
  · intro h a b
    obtain ⟨g, hg⟩ := h (a, b)
    rw [Prod.mk.injEq] at hg
    exact ⟨g, (mem H a g).2 hg.1, (mem K b g).2 hg.2⟩
  · rintro h ⟨p, q⟩
    induction p using QuotientGroup.induction_on with
    | H a =>
      induction q using QuotientGroup.induction_on with
      | H b =>
        obtain ⟨g, h1, h2⟩ := h a b
        exact ⟨g, Prod.ext ((mem H a g).1 h1) ((mem K b g).1 h2)⟩

/-- Every left coset of `H` meets every left coset of `K` exactly when `G = HK`. -/
theorem meet_iff_product (H K : Subgroup G) :
    (∀ a b : G, (a • (H : Set G) ∩ b • (K : Set G)).Nonempty) ↔
      (H : Set G) * (K : Set G) = Set.univ := by
  rw [Set.eq_univ_iff_forall]
  constructor
  · intro h x
    obtain ⟨g, ⟨u, hu, e1⟩, ⟨v, hv, e2⟩⟩ := h 1 x
    simp only [smul_eq_mul, one_mul] at e1 e2
    exact ⟨u, hu, v⁻¹, K.inv_mem hv, by simp only; rw [e1, ← e2]; group⟩
  · intro h a b
    obtain ⟨u, hu, v, hv, e⟩ := h (a⁻¹ * b)
    simp only at e
    refine ⟨a * u, ⟨u, hu, rfl⟩, ⟨v⁻¹, K.inv_mem hv, ?_⟩⟩
    have : b = a * (u * v) := by rw [e]; group
    simp only [smul_eq_mul]
    rw [this]; group

/-- For finite indices `[G : H ∩ K] = [G : H] [G : K]` exactly when `G = HK`. -/
theorem index_eq_iff (H K : Subgroup G) (hH : H.index ≠ 0) (hK : K.index ≠ 0) :
    (H ⊓ K).index = H.index * K.index ↔ (H : Set G) * (K : Set G) = Set.univ := by
  have : Finite (G ⧸ H) := Nat.finite_of_card_ne_zero hH
  have : Finite (G ⧸ K) := Nat.finite_of_card_ne_zero hK
  have n : (Set.univ : Set ((G ⧸ H) × (G ⧸ K))).ncard = H.index * K.index := by
    rw [Set.ncard_univ, Nat.card_prod]; rfl
  rw [← meet_iff_product, ← all_occur_iff_meet, ← pairs_occurring, ← n]
  exact ⟨fun h => Set.eq_of_subset_of_ncard_le (Set.subset_univ _) h.ge, fun h => by rw [h]⟩

/-- For coprime finite indices `[G : H ∩ K] = [G : H] [G : K]`. -/
theorem index_of_coprime (H K : Subgroup G) (hH : H.index ≠ 0) (hK : K.index ≠ 0)
    (co : Nat.Coprime H.index K.index) : (H ⊓ K).index = H.index * K.index :=
  le_antisymm Subgroup.index_inf_le
    (Nat.le_of_dvd (Nat.pos_of_ne_zero (Subgroup.index_inf_ne_zero hH hK))
      (co.mul_dvd_of_dvd_of_dvd (Subgroup.index_dvd_of_le inf_le_left)
        (Subgroup.index_dvd_of_le inf_le_right)))

/-- Two different subgroups of index `2` meet in a subgroup of index `4`. -/
theorem two_halves (H K : Subgroup G) (hH : H.index = 2) (hK : K.index = 2) (ne : H ≠ K) :
    (H ⊓ K).index = 4 := by
  have t := Subgroup.relIndex_mul_index (inf_le_right : H ⊓ K ≤ K)
  have b : (H ⊓ K).index ≤ H.index * K.index := Subgroup.index_inf_le
  have n0 : (H ⊓ K).index ≠ 0 := Subgroup.index_inf_ne_zero (by omega) (by omega)
  rw [hK] at t
  have n1 : (H ⊓ K).relIndex K ≠ 1 := by
    intro h
    have le : K ≤ H := (Subgroup.relIndex_eq_one.1 h).trans inf_le_left
    have t' := Subgroup.relIndex_mul_index le
    rw [hH, hK] at t'
    exact ne (le_antisymm (Subgroup.relIndex_eq_one.1 (by omega)) le)
  rw [hH, hK] at b
  omega

/-- `[D : D ∩ H] ≤ [G : H]` for finite `[G : H]`. -/
theorem inner (D H : Subgroup G) (hH : H.index ≠ 0) :
    (D ⊓ H).relIndex D ≠ 0 ∧ (D ⊓ H).relIndex D ≤ H.index := by
  rw [Subgroup.inf_relIndex_left, ← H.relIndex_top_right]
  rw [← H.relIndex_top_right] at hH
  exact ⟨fun h => hH (Subgroup.relIndex_eq_zero_of_le_right le_top h),
    Subgroup.relIndex_le_of_le_right le_top hH⟩

/-- Intersecting with a subgroup of index `2` keeps the index or doubles it. -/
theorem double (D H : Subgroup G) (hH : H.index = 2) :
    (D ⊓ H).index = D.index ∨ (D ⊓ H).index = 2 * D.index := by
  obtain ⟨n0, le⟩ := inner D H (by omega)
  have t := Subgroup.relIndex_mul_index (inf_le_left : D ⊓ H ≤ D)
  rw [hH] at le
  have : (D ⊓ H).relIndex D = 1 ∨ (D ⊓ H).relIndex D = 2 := by omega
  rcases this with h | h <;> rw [h] at t
  · left; omega
  · right; omega

end Shared

/-- The multiples of `n` in `ℤ`, with the addition written as a product. -/
def mult (n : ℤ) : Subgroup (Multiplicative ℤ) := (AddSubgroup.zmultiples n).toSubgroup

theorem mem_mult (n : ℤ) (x : Multiplicative ℤ) : x ∈ mult n ↔ n ∣ x.toAdd :=
  Int.mem_zmultiples_iff

theorem index_mult (n : ℤ) : (mult n).index = n.natAbs := by
  rw [mult, AddSubgroup.index_toSubgroup, Int.index_zmultiples]

/-! ### Which pairs occur? -/

/-- The pairs of remainders of all integers, divided by `a` and by `b`. -/
def remainderPairs (a b : ℕ) : Set (ℤ × ℤ) := Set.range fun x : ℤ => (x % a, x % b)

/-- Two integers give the same pair exactly when their difference is a multiple of the least common
multiple. -/
theorem same_pair (a b : ℕ) (x y : ℤ) :
    (x % a, x % b) = (y % a, y % b) ↔ ((Nat.lcm a b : ℕ) : ℤ) ∣ x - y := by
  have h : ∀ c : ℕ, x % c = y % c ↔ (c : ℤ) ∣ x - y := fun c =>
    ⟨fun e => (Int.ModEq.symm e).dvd, fun d => (Int.modEq_iff_dvd.2 d).symm⟩
  rw [Prod.mk.injEq, h, h]
  exact Int.coe_lcm_dvd_iff.symm

/-- There are as many pairs as the least common multiple says. -/
theorem card_remainderPairs (a b : ℕ) (ha : 0 < a) (hb : 0 < b) :
    (remainderPairs a b).ncard = Nat.lcm a b := by
  have l0 : 0 < Nat.lcm a b := Nat.lcm_pos ha hb
  have e : remainderPairs a b =
      (fun r : ℕ => ((r : ℤ) % a, (r : ℤ) % b)) '' (Finset.range (Nat.lcm a b) : Set ℕ) := by
    ext p
    constructor
    · rintro ⟨x, rfl⟩
      have h0 := Int.emod_nonneg x (b := (Nat.lcm a b : ℤ)) (by positivity)
      have h1 := Int.emod_lt_of_pos x (b := (Nat.lcm a b : ℤ)) (by positivity)
      refine ⟨(x % (Nat.lcm a b : ℤ)).toNat, ?_, ?_⟩
      · simp only [Finset.coe_range, Set.mem_Iio]; omega
      · simp only [Int.toNat_of_nonneg h0]
        rw [same_pair]
        exact ⟨-(x / (Nat.lcm a b : ℤ)), by have := Int.emod_add_mul_ediv x (Nat.lcm a b); linarith⟩
    · rintro ⟨r, -, rfl⟩
      exact ⟨r, rfl⟩
  rw [e, Set.InjOn.ncard_image, Set.ncard_coe_finset, Finset.card_range]
  intro r hr s hs h
  simp only [Finset.coe_range, Set.mem_Iio] at hr hs
  obtain ⟨k, hk⟩ := (same_pair a b r s).1 h
  have : k = 0 := by
    by_contra hk0
    have := Int.eq_zero_of_abs_lt_dvd (Dvd.intro k hk.symm) (by rw [abs_lt]; constructor <;> omega)
    have : (Nat.lcm a b : ℤ) * k ≠ 0 := mul_ne_zero (by positivity) hk0
    omega
  rw [this] at hk
  omega

/-- Drill `dev.grp.cosets.index.multiply-and-meet/pairs-that-occur`. The four numbers of pairs are
`18`, `40`, `20`, `24`. Two integers give the same pair exactly when their difference is a multiple
of `a` and of `b`, that is, of the least common multiple, and for all positive `a` and `b` there
are as many pairs as it says. For `5` and `8` it is the product. For `6` and `9` each of the two
remainders tells the remainder modulo `3`, and a third of the `54` pairs is left; for `4` and `10`
half of `40`, for `8` and `12` a quarter of `96`. -/
theorem pairs_that_occur :
    ((remainderPairs 6 9).ncard = 18 ∧ (remainderPairs 5 8).ncard = 40 ∧
      (remainderPairs 4 10).ncard = 20 ∧ (remainderPairs 8 12).ncard = 24) ∧
    (∀ (a b : ℕ) (x y : ℤ), ((x % a, x % b) = (y % a, y % b) ↔ (a : ℤ) ∣ x - y ∧ (b : ℤ) ∣ x - y) ∧
      ((x % a, x % b) = (y % a, y % b) ↔ ((Nat.lcm a b : ℕ) : ℤ) ∣ x - y)) ∧
    (∀ a b : ℕ, 0 < a → 0 < b → (remainderPairs a b).ncard = Nat.lcm a b) ∧
    (∀ x : ℤ, x % 6 % 3 = x % 3 ∧ x % 9 % 3 = x % 3) ∧
    (5 * 8 = 40 ∧ 6 * 9 = 54 ∧ 3 * 18 = 54 ∧ 2 * 20 = 4 * 10 ∧ 4 * 24 = 8 * 12) := by
  refine ⟨⟨?_, ?_, ?_, ?_⟩, fun a b x y => ⟨by
    rw [same_pair, ← Int.coe_lcm_dvd_iff]; rfl, same_pair a b x y⟩, card_remainderPairs,
    fun x => by omega, by norm_num⟩
  · rw [card_remainderPairs _ _ (by norm_num) (by norm_num)]; rfl
  · rw [card_remainderPairs _ _ (by norm_num) (by norm_num)]; rfl
  · rw [card_remainderPairs _ _ (by norm_num) (by norm_num)]; rfl
  · rw [card_remainderPairs _ _ (by norm_num) (by norm_num)]; rfl

/-! ### Two numbers that share no factor -/

/-- The two indices and the intersection in a group with `60` elements, from the two orders. -/
theorem row {G : Type*} [Group G] (H K : Subgroup G) (h k m n : ℕ) (hG : Nat.card G = 60)
    (hH : Nat.card H = h) (hK : Nat.card K = k) (hm : h * m = 60) (hn : k * n = 60)
    (co : Nat.Coprime m n) :
    H.index = m ∧ K.index = n ∧ (H ⊓ K).index = m * n ∧
      Nat.card (H ⊓ K : Subgroup G) * (m * n) = 60 := by
  have h0 : 0 < h := Nat.pos_of_ne_zero (by rintro rfl; omega)
  have k0 : 0 < k := Nat.pos_of_ne_zero (by rintro rfl; omega)
  have m0 : m ≠ 0 := by rintro rfl; omega
  have n0 : n ≠ 0 := by rintro rfl; omega
  have iH : H.index = m :=
    Nat.eq_of_mul_eq_mul_left h0 (by rw [← hH, H.card_mul_index, hG, hH, hm])
  have iK : K.index = n :=
    Nat.eq_of_mul_eq_mul_left k0 (by rw [← hK, K.card_mul_index, hG, hK, hn])
  have i := index_of_coprime H K (by omega) (by omega) (by rw [iH, iK]; exact co)
  rw [iH, iK] at i
  exact ⟨iH, iK, i, by rw [← i, Subgroup.card_mul_index, hG]⟩

/-- Drill `dev.grp.cosets.index.multiply-and-meet/intersection-from-indices`. In every group with
`60` elements and subgroups of the given orders `H ∩ K` has `3`, `5`, `10` elements. The indices
are `5` and `4`, `3` and `4`, `2` and `3`, and the intersection has index `20`, `12`, `6`. There
are such groups and subgroups in all three rows. In every finite group the order of `H ∩ K` divides
the greatest common divisor of the orders, and equals it when the indices are coprime. Two
different subgroups of order `2` have only one element in common, although the greatest common
divisor is `2`; there are such subgroups. -/
theorem intersection_from_indices :
    (∀ (G : Type*) [Group G] (H K : Subgroup G), Nat.card G = 60 →
      (Nat.card H = 12 → Nat.card K = 15 → Nat.card (H ⊓ K : Subgroup G) = 3 ∧
        H.index = 5 ∧ K.index = 4 ∧ (H ⊓ K).index = 20) ∧
      (Nat.card H = 20 → Nat.card K = 15 → Nat.card (H ⊓ K : Subgroup G) = 5 ∧
        H.index = 3 ∧ K.index = 4 ∧ (H ⊓ K).index = 12) ∧
      (Nat.card H = 30 → Nat.card K = 20 → Nat.card (H ⊓ K : Subgroup G) = 10 ∧
        H.index = 2 ∧ K.index = 3 ∧ (H ⊓ K).index = 6)) ∧
    (∃ (G : Type) (_ : Group G), Nat.card G = 60 ∧
      ∀ d, d ∣ 60 → ∃ H : Subgroup G, Nat.card H = d) ∧
    (∀ (G : Type*) [Group G] [Finite G] (H K : Subgroup G),
      Nat.card (H ⊓ K : Subgroup G) ∣ Nat.gcd (Nat.card H) (Nat.card K) ∧
      (Nat.Coprime H.index K.index →
        Nat.card (H ⊓ K : Subgroup G) = Nat.gcd (Nat.card H) (Nat.card K))) ∧
    (∀ (G : Type*) [Group G] (H K : Subgroup G), Nat.card H = 2 → Nat.card K = 2 → H ≠ K →
      Nat.card (H ⊓ K : Subgroup G) = 1 ∧ Nat.gcd (Nat.card H) (Nat.card K) = 2) ∧
    (∃ H K : Subgroup (Equiv.Perm (Fin 3)), Nat.card H = 2 ∧ Nat.card K = 2 ∧ H ≠ K) := by
  refine ⟨fun G _ H K hG => ⟨fun h k => ?_, fun h k => ?_, fun h k => ?_⟩, ?_,
    fun G _ _ H K => ⟨?_, fun co => ?_⟩, fun G _ H K h k ne => ⟨?_, by rw [h, k]; rfl⟩, ?_⟩
  · obtain ⟨a, b, c, d⟩ := row H K 12 15 5 4 hG h k rfl rfl (by norm_num)
    exact ⟨by omega, a, b, c⟩
  · obtain ⟨a, b, c, d⟩ := row H K 20 15 3 4 hG h k rfl rfl (by norm_num)
    exact ⟨by omega, a, b, c⟩
  · obtain ⟨a, b, c, d⟩ := row H K 30 20 2 3 hG h k rfl rfl (by norm_num)
    exact ⟨by omega, a, b, c⟩
  · refine ⟨Multiplicative (ZMod 60), inferInstance, ?_, fun d hd => ?_⟩
    · rw [Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]
    · obtain ⟨c, hc⟩ := hd
      have c0 : c ≠ 0 := by rintro rfl; omega
      refine ⟨Subgroup.zpowers (Multiplicative.ofAdd ((c : ℕ) : ZMod 60)), ?_⟩
      rw [Nat.card_zpowers, orderOf_ofAdd_eq_addOrderOf, ZMod.addOrderOf_coe _ (by norm_num), hc,
        Nat.gcd_eq_right (Dvd.intro_left d rfl), Nat.mul_div_cancel _ (Nat.pos_of_ne_zero c0)]
  · exact Nat.dvd_gcd (Subgroup.card_dvd_of_le inf_le_left) (Subgroup.card_dvd_of_le inf_le_right)
  · have i := index_of_coprime H K Subgroup.index_ne_zero_of_finite
      Subgroup.index_ne_zero_of_finite co
    have e1 := H.card_mul_index
    have e2 := K.card_mul_index
    have e3 := (H ⊓ K).card_mul_index
    have pH := Nat.pos_of_ne_zero (Subgroup.index_ne_zero_of_finite (H := H))
    have pK := Nat.pos_of_ne_zero (Subgroup.index_ne_zero_of_finite (H := K))
    rw [i] at e3
    have f1 : Nat.card H = Nat.card (H ⊓ K : Subgroup G) * K.index :=
      Nat.eq_of_mul_eq_mul_right pH (by rw [e1, ← e3]; ring)
    have f2 : Nat.card K = Nat.card (H ⊓ K : Subgroup G) * H.index :=
      Nat.eq_of_mul_eq_mul_right pK (by rw [e2, ← e3]; ring)
    rw [f1, f2, Nat.gcd_mul_left, Nat.Coprime.gcd_eq_one co.symm, mul_one]
  · have d : Nat.card (H ⊓ K : Subgroup G) ∣ 2 := h ▸ Subgroup.card_dvd_of_le inf_le_left
    refine ((Nat.dvd_prime Nat.prime_two).1 d).resolve_right fun two => ne ?_
    have : Finite H := Nat.finite_of_card_ne_zero (by omega)
    have : Finite K := Nat.finite_of_card_ne_zero (by omega)
    rw [← Subgroup.eq_of_le_of_card_ge (inf_le_left : H ⊓ K ≤ H) (by omega)]
    exact Subgroup.eq_of_le_of_card_ge (inf_le_right : H ⊓ K ≤ K) (by omega)
  · refine ⟨Subgroup.zpowers (Equiv.swap 0 1), Subgroup.zpowers (Equiv.swap 0 2), ?_, ?_, ?_⟩
    · rw [Nat.card_zpowers, orderOf_eq_prime (p := 2) (by decide) (by decide)]
    · rw [Nat.card_zpowers, orderOf_eq_prime (p := 2) (by decide) (by decide)]
    · intro e
      have m : Equiv.swap (0 : Fin 3) 1 ∈ Subgroup.zpowers (Equiv.swap (0 : Fin 3) 2) :=
        e ▸ Subgroup.mem_zpowers _
      obtain ⟨n, hn⟩ := Subgroup.mem_zpowers_iff.1 m
      have f : (Equiv.swap (0 : Fin 3) 2 ^ n) 1 = 1 := by
        apply Equiv.Perm.zpow_apply_eq_self_of_apply_eq_self; decide
      rw [hn] at f
      revert f; decide

/-- The subgroup `{e, (1 2)(3 4), (1 3)(2 4), (1 4)(2 3)}` of the permutations of `1, 2, 3, 4`. -/
def four : Subgroup (Equiv.Perm (Fin 4)) where
  carrier := {1, c[0, 1] * c[2, 3], c[0, 2] * c[1, 3], c[0, 3] * c[1, 2]}
  one_mem' := Or.inl rfl
  mul_mem' := by
    rintro x y (rfl | rfl | rfl | rfl) (rfl | rfl | rfl | rfl) <;>
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] <;> decide +kernel
  inv_mem' := by
    rintro x (rfl | rfl | rfl | rfl) <;>
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] <;> decide +kernel

/-- `four`, as a subgroup of the group of even permutations of `1, 2, 3, 4`. -/
def fourInA4 : Subgroup (alternatingGroup (Fin 4)) := four.subgroupOf (alternatingGroup (Fin 4))

/-- The powers of `(1 2 3)`, as a subgroup of the group of even permutations of `1, 2, 3, 4`. -/
def threeInA4 : Subgroup (alternatingGroup (Fin 4)) :=
  (Subgroup.zpowers (c[0, 1, 2] : Equiv.Perm (Fin 4))).subgroupOf (alternatingGroup (Fin 4))

theorem card_a4 : Nat.card (alternatingGroup (Fin 4)) = 12 := by
  rw [Nat.card_eq_fintype_card]
  have := two_mul_card_alternatingGroup (α := Fin 4)
  rw [Fintype.card_perm, Fintype.card_fin] at this
  have f : Nat.factorial 4 = 24 := rfl
  omega

/-- The index inside the even permutations, from the order. -/
theorem index_in_a4 (H : Subgroup (Equiv.Perm (Fin 4))) (le : H ≤ alternatingGroup (Fin 4)) :
    (H.subgroupOf (alternatingGroup (Fin 4))).index * Nat.card H = 12 := by
  have := Subgroup.relIndex_mul_card H (alternatingGroup (Fin 4))
  rwa [inf_eq_left.2 le, card_a4] at this

theorem index_fourInA4 : fourInA4.index = 3 := by
  have c : Nat.card four = 4 := by
    change (four : Set (Equiv.Perm (Fin 4))).ncard = 4
    have e : (four : Set (Equiv.Perm (Fin 4))) = (({1, c[0, 1] * c[2, 3], c[0, 2] * c[1, 3],
      c[0, 3] * c[1, 2]} : Finset (Equiv.Perm (Fin 4))) : Set (Equiv.Perm (Fin 4))) := by
      push_cast; rfl
    rw [e, Set.ncard_coe_finset]
    decide +kernel
  have := index_in_a4 four (by
    rintro x (rfl | rfl | rfl | rfl) <;> rw [Equiv.Perm.mem_alternatingGroup] <;> decide +kernel)
  rw [c] at this
  change (four.subgroupOf _).index = 3
  omega

theorem index_threeInA4 : threeInA4.index = 4 := by
  have c : Nat.card (Subgroup.zpowers (c[0, 1, 2] : Equiv.Perm (Fin 4))) = 3 := by
    rw [Nat.card_zpowers]; exact orderOf_eq_prime (by decide +kernel) (by decide +kernel)
  have := index_in_a4 (Subgroup.zpowers (c[0, 1, 2] : Equiv.Perm (Fin 4))) (by
    rw [Subgroup.zpowers_le, Equiv.Perm.mem_alternatingGroup]; decide +kernel)
  rw [c] at this
  change (Subgroup.subgroupOf _ _).index = 4
  omega

/-- Indices `3` and `4` give the index `12`. -/
theorem twelve {G : Type*} [Group G] (H K : Subgroup G) (hH : H.index = 3) (hK : K.index = 4) :
    (H ⊓ K).index = 12 := by
  rw [index_of_coprime H K (by omega) (by omega) (by rw [hH, hK]; norm_num), hH, hK]

/-- Indices `3` and `4` give `G = HK`. -/
theorem prod {G : Type*} [Group G] (H K : Subgroup G) (hH : H.index = 3) (hK : K.index = 4) :
    (H : Set G) * (K : Set G) = Set.univ := by
  rw [← index_eq_iff H K (by omega) (by omega), twelve H K hH hK, hH, hK]

/-- Drill `dev.grp.cosets.index.multiply-and-meet/what-three-and-four-force`. Let `H` have index
`3` and `K` index `4` in any group. Options 0, 2 and 4 hold: `G = HK`, every left coset of `H`
meets every left coset of `K`, and `G = KH`. Also `H ∩ K` has index `12`, and all `12` pairs of
left cosets occur. Option 1 fails: in `ℤ` the multiples of `3` and of `4` have these indices and
have the multiples of `12` in common. Option 3 fails: among the even permutations of `1, 2, 3, 4`
the subgroup of the four elements `e, (1 2)(3 4), (1 3)(2 4), (1 4)(2 3)` has index `3`, the powers
of `(1 2 3)` have index `4`, and `(1 2)(3 4)` and `(1 2 3)` do not commute. -/
theorem what_three_and_four_force :
    ((∀ (G : Type*) [Group G] (H K : Subgroup G), H.index = 3 → K.index = 4 →
        (H : Set G) * (K : Set G) = Set.univ) ∧
      (¬ ∀ (G : Type) [Group G] (H K : Subgroup G), H.index = 3 → K.index = 4 → H ⊓ K = ⊥) ∧
      (∀ (G : Type*) [Group G] (H K : Subgroup G), H.index = 3 → K.index = 4 →
        ∀ a b : G, (a • (H : Set G) ∩ b • (K : Set G)).Nonempty) ∧
      (¬ ∀ (G : Type) [Group G] (H K : Subgroup G), H.index = 3 → K.index = 4 →
        ∀ h ∈ H, ∀ k ∈ K, h * k = k * h) ∧
      (∀ (G : Type*) [Group G] (H K : Subgroup G), H.index = 3 → K.index = 4 →
        (K : Set G) * (H : Set G) = Set.univ)) ∧
    (∀ (G : Type*) [Group G] (H K : Subgroup G), H.index = 3 → K.index = 4 →
      (H ⊓ K).index = 12 ∧ (Set.range fun g : G => ((g : G ⧸ H), (g : G ⧸ K))).ncard = 12) ∧
    ((mult 3).index = 3 ∧ (mult 4).index = 4 ∧ mult 3 ⊓ mult 4 = mult 12 ∧ mult 12 ≠ ⊥) ∧
    (fourInA4.index = 3 ∧ threeInA4.index = 4 ∧
      ∃ h ∈ fourInA4, ∃ k ∈ threeInA4, (h : Equiv.Perm (Fin 4)) = c[0, 1] * c[2, 3] ∧
        (k : Equiv.Perm (Fin 4)) = c[0, 1, 2] ∧ h * k ≠ k * h) := by
  have z : (mult 3).index = 3 ∧ (mult 4).index = 4 ∧ mult 3 ⊓ mult 4 = mult 12 ∧
      mult 12 ≠ ⊥ := by
    refine ⟨index_mult 3, index_mult 4, ?_, fun h => ?_⟩
    · ext x; simp only [Subgroup.mem_inf, mem_mult]; omega
    · have m : Multiplicative.ofAdd (12 : ℤ) ∈ mult 12 := (mem_mult _ _).2 (dvd_refl _)
      rw [h, Subgroup.mem_bot] at m
      have := congrArg Multiplicative.toAdd m
      simp at this
  have a : fourInA4.index = 3 ∧ threeInA4.index = 4 ∧
      ∃ h ∈ fourInA4, ∃ k ∈ threeInA4, (h : Equiv.Perm (Fin 4)) = c[0, 1] * c[2, 3] ∧
        (k : Equiv.Perm (Fin 4)) = c[0, 1, 2] ∧ h * k ≠ k * h := by
    refine ⟨index_fourInA4, index_threeInA4,
      ⟨c[0, 1] * c[2, 3], by rw [Equiv.Perm.mem_alternatingGroup]; decide +kernel⟩,
      Subgroup.mem_subgroupOf.2 (Or.inr (Or.inl rfl)),
      ⟨c[0, 1, 2], by rw [Equiv.Perm.mem_alternatingGroup]; decide +kernel⟩,
      Subgroup.mem_subgroupOf.2 (Subgroup.mem_zpowers _), rfl, rfl, fun h => ?_⟩
    have := congrArg Subtype.val h
    revert this
    change (c[0, 1] * c[2, 3] * c[0, 1, 2] : Equiv.Perm (Fin 4)) = c[0, 1, 2] * (c[0, 1] * c[2, 3])
      → False
    decide +kernel
  refine ⟨⟨fun G _ H K => prod H K, fun h => ?_,
    fun G _ H K hH hK => (meet_iff_product H K).2 (prod H K hH hK),
    fun h => ?_, fun G _ H K hH hK => ?_⟩, fun G _ H K hH hK => ⟨twelve H K hH hK, ?_⟩, z, a⟩
  · exact z.2.2.2 (z.2.2.1 ▸ h _ _ _ z.1 z.2.1)
  · obtain ⟨h1, h2, x, hx, y, hy, -, -, ne⟩ := a
    exact ne (h _ _ _ h1 h2 x hx y hy)
  · rw [← index_eq_iff K H (by omega) (by omega), inf_comm, twelve H K hH hK, hH, hK]
  · rw [pairs_occurring, twelve H K hH hK]

/-! ### When do the products fill the group? -/

/-- The product of two residues modulo `2`, a group of order `4` with `a² = b² = e` and `ab = ba`.
-/
abbrev V : Type := Multiplicative (ZMod 2 × ZMod 2)

/-- The element `a` of `V`. -/
def a : V := Multiplicative.ofAdd (1, 0)

/-- The element `b` of `V`. -/
def b : V := Multiplicative.ofAdd (0, 1)

theorem index_zpowers_V (x : V) (h1 : x ^ 2 = 1) (h2 : x ≠ 1) : (Subgroup.zpowers x).index = 2 := by
  have c := (Subgroup.zpowers x).card_mul_index
  have v : Nat.card V = 4 := by
    rw [Nat.card_eq_fintype_card]; rfl
  rw [Nat.card_zpowers, orderOf_eq_prime h1 h2, v] at c
  omega

/-- Drill `dev.grp.cosets.index.multiply-and-meet/test-for-all-of-g`. For all subgroups `H` and `K`
of finite index in any group, option 2, `[G : H ∩ K] = mn`, holds exactly when `G = HK`. Each other
option is not necessary and sufficient. Option 0, coprime indices, is sufficient but not necessary.
Option 1, `H ∩ K = {e}`, is neither, and option 3, neither contains the other, is neither. The
pairs of left cosets that occur are `[G : H ∩ K]` many out of `mn`, and they all occur exactly when
`G = HK`. The examples: `{e, a}` and `{e, b}` in the group `{e, a, b, ab}`; the multiples of `2`
and of `3` in `ℤ`, whose products (here sums) are all integers; and the multiples of `4` and of
`6`, whose sums are the even integers. -/
theorem test_for_all_of_g :
    (∀ (G : Type*) [Group G] (H K : Subgroup G), H.index ≠ 0 → K.index ≠ 0 →
      ((H ⊓ K).index = H.index * K.index ↔ (H : Set G) * (K : Set G) = Set.univ) ∧
      (Nat.Coprime H.index K.index → (H : Set G) * (K : Set G) = Set.univ) ∧
      (Set.range fun g : G => ((g : G ⧸ H), (g : G ⧸ K))).ncard = (H ⊓ K).index ∧
      Nat.card ((G ⧸ H) × (G ⧸ K)) = H.index * K.index ∧
      ((Set.range fun g : G => ((g : G ⧸ H), (g : G ⧸ K))) = Set.univ ↔
        (H : Set G) * (K : Set G) = Set.univ)) ∧
    ((¬ ∀ (G : Type) [Group G] (H K : Subgroup G), H.index ≠ 0 → K.index ≠ 0 →
        (H : Set G) * (K : Set G) = Set.univ → Nat.Coprime H.index K.index) ∧
      (¬ ∀ (G : Type) [Group G] (H K : Subgroup G), H.index ≠ 0 → K.index ≠ 0 →
        (H : Set G) * (K : Set G) = Set.univ → H ⊓ K = ⊥) ∧
      (¬ ∀ (G : Type) [Group G] (H K : Subgroup G), H.index ≠ 0 → K.index ≠ 0 →
        H ⊓ K = ⊥ → (H : Set G) * (K : Set G) = Set.univ) ∧
      (¬ ∀ (G : Type) [Group G] (H K : Subgroup G), H.index ≠ 0 → K.index ≠ 0 →
        (H : Set G) * (K : Set G) = Set.univ → ¬ H ≤ K ∧ ¬ K ≤ H) ∧
      (¬ ∀ (G : Type) [Group G] (H K : Subgroup G), H.index ≠ 0 → K.index ≠ 0 →
        ¬ H ≤ K ∧ ¬ K ≤ H → (H : Set G) * (K : Set G) = Set.univ)) ∧
    (Nat.card V = 4 ∧ a ^ 2 = 1 ∧ b ^ 2 = 1 ∧ (Subgroup.zpowers a).index = 2 ∧
      (Subgroup.zpowers b).index = 2 ∧
      (Subgroup.zpowers a : Set V) * (Subgroup.zpowers b : Set V) = Set.univ) ∧
    ((mult 2 : Set (Multiplicative ℤ)) * (mult 3 : Set (Multiplicative ℤ)) = Set.univ ∧
      mult 2 ⊓ mult 3 = mult 6 ∧ mult 6 ≠ ⊥) ∧
    (¬ mult 4 ≤ mult 6 ∧ ¬ mult 6 ≤ mult 4 ∧
      (mult 4 : Set (Multiplicative ℤ)) * (mult 6 : Set (Multiplicative ℤ)) =
        {x | Even x.toAdd}) := by
  have v : Nat.card V = 4 ∧ a ^ 2 = 1 ∧ b ^ 2 = 1 ∧ (Subgroup.zpowers a).index = 2 ∧
      (Subgroup.zpowers b).index = 2 ∧
      (Subgroup.zpowers a : Set V) * (Subgroup.zpowers b : Set V) = Set.univ := by
    refine ⟨by rw [Nat.card_eq_fintype_card]; rfl, by decide, by decide,
      index_zpowers_V a (by decide) (by decide), index_zpowers_V b (by decide) (by decide), ?_⟩
    refine Set.eq_univ_of_forall fun x => ?_
    have : ∀ x : V, ∃ i j : Fin 2, a ^ (i : ℕ) * b ^ (j : ℕ) = x := by decide
    obtain ⟨i, j, e⟩ := this x
    exact ⟨_, Subgroup.npow_mem_zpowers _ _, _, Subgroup.npow_mem_zpowers _ _, e⟩
  have w : (mult 2 : Set (Multiplicative ℤ)) * (mult 3 : Set (Multiplicative ℤ)) = Set.univ ∧
      mult 2 ⊓ mult 3 = mult 6 ∧ mult 6 ≠ ⊥ := by
    refine ⟨?_, ?_, fun h => ?_⟩
    · rw [← index_eq_iff _ _ (by rw [index_mult]; decide) (by rw [index_mult]; decide),
        index_of_coprime _ _ (by rw [index_mult]; decide) (by rw [index_mult]; decide)
          (by rw [index_mult, index_mult]; decide)]
    · ext x; simp only [Subgroup.mem_inf, mem_mult]; omega
    · have m : Multiplicative.ofAdd (6 : ℤ) ∈ mult 6 := (mem_mult _ _).2 (dvd_refl _)
      rw [h, Subgroup.mem_bot] at m
      have := congrArg Multiplicative.toAdd m
      simp at this
  have u : ¬ mult 4 ≤ mult 6 ∧ ¬ mult 6 ≤ mult 4 ∧
      (mult 4 : Set (Multiplicative ℤ)) * (mult 6 : Set (Multiplicative ℤ)) =
        {x | Even x.toAdd} := by
    refine ⟨fun h => ?_, fun h => ?_, ?_⟩
    · have := (mem_mult _ _).1 (h ((mem_mult 4 (Multiplicative.ofAdd 4)).2 (dvd_refl _)))
      rw [toAdd_ofAdd] at this
      omega
    · have := (mem_mult _ _).1 (h ((mem_mult 6 (Multiplicative.ofAdd 6)).2 (dvd_refl _)))
      rw [toAdd_ofAdd] at this
      omega
    · ext x
      constructor
      · rintro ⟨y, hy, z, hz, rfl⟩
        have h1 := (mem_mult _ _).1 hy
        have h2 := (mem_mult _ _).1 hz
        simp only [Set.mem_ofPred_eq, toAdd_mul, Int.even_iff]
        omega
      · intro hx
        obtain ⟨c, hc⟩ := (hx : Even x.toAdd)
        refine ⟨Multiplicative.ofAdd (-(4 * c)), (mem_mult _ _).2 (by rw [toAdd_ofAdd]; omega),
          Multiplicative.ofAdd (6 * c), (mem_mult _ _).2 (by rw [toAdd_ofAdd]; omega), ?_⟩
        apply Multiplicative.toAdd.injective
        simp only [toAdd_mul, toAdd_ofAdd]
        omega
  have ix : ∀ n : ℤ, n ≠ 0 → (mult n).index ≠ 0 := fun n hn => by
    rw [index_mult]; exact Int.natAbs_ne_zero.2 hn
  refine ⟨fun G _ H K hH hK => ⟨index_eq_iff H K hH hK, fun co => ?_, pairs_occurring H K,
    Nat.card_prod _ _, (all_occur_iff_meet H K).trans (meet_iff_product H K)⟩,
    ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩, v, w, u⟩
  · exact (index_eq_iff H K hH hK).1 (index_of_coprime H K hH hK co)
  · obtain ⟨-, -, -, h1, h2, h3⟩ := v
    have := h _ _ _ (by omega) (by omega) h3
    rw [h1, h2] at this
    revert this; decide
  · exact w.2.2 (w.2.1 ▸ h _ _ _ (ix 2 (by decide)) (ix 3 (by decide)) w.1)
  · have c : (⊥ : Subgroup V).index = 4 := by rw [Subgroup.index_bot]; exact v.1
    have := h V ⊥ ⊥ (by omega) (by omega) (inf_idem _)
    rw [← index_eq_iff _ _ (by omega) (by omega), inf_idem, c] at this
    omega
  · have := h V ⊤ ⊤ (by simp) (by simp) (by
      rw [← index_eq_iff _ _ (by simp) (by simp)]; simp)
    exact this.1 le_rfl
  · have := h _ _ _ (ix 4 (by decide)) (ix 6 (by decide)) ⟨u.1, u.2.1⟩
    rw [u.2.2] at this
    have : Multiplicative.ofAdd (1 : ℤ) ∈ {x : Multiplicative ℤ | Even x.toAdd} :=
      this ▸ Set.mem_univ _
    revert this
    simp

/-! ### From two to infinitely many -/

/-- The triples of residues modulo `2` whose entry number `i` is `0`. -/
def entry (i : Fin 3) : Subgroup (Multiplicative (Fin 3 → ZMod 2)) where
  carrier := {v | v.toAdd i = 0}
  one_mem' := rfl
  mul_mem' := by
    intro v w hv hw
    change v.toAdd i + w.toAdd i = 0
    rw [show v.toAdd i = 0 from hv, show w.toAdd i = 0 from hw, add_zero]
  inv_mem' := by
    intro v hv
    change -(v.toAdd i) = 0
    rw [show v.toAdd i = 0 from hv, neg_zero]

instance (i : Fin 3) : DecidablePred (· ∈ entry i) := fun v =>
  inferInstanceAs (Decidable (v.toAdd i = 0))

theorem card_triples : Nat.card (Multiplicative (Fin 3 → ZMod 2)) = 8 := by
  rw [Nat.card_eq_fintype_card]; rfl

theorem index_entry (i : Fin 3) : (entry i).index = 2 := by
  have e : Nat.card (entry i) = 4 := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    revert i; decide +kernel
  have c := (entry i).card_mul_index
  rw [e, card_triples] at c
  omega

/-- Drill `dev.grp.cosets.index.multiply-and-meet/three-of-index-two`. If `H₁`, `H₂`, `H₃` have
index `2` in any group, then the index of `H₁ ∩ H₂ ∩ H₃` is `2`, `4` or `8`, and so never `3` or
`6`; it is a multiple of `2`. The numbers `2`, `4`, `8` all occur, for triples of residues modulo
`2`. If `D` has finite index and `H` has finite index, then `[D : D ∩ H] ≤ [G : H]`; if `H` has
index `2`, the index of `D ∩ H` is that of `D` or its double. In every group the index is `2` for
three equal subgroups, and `4` if two are equal and the third is another one. It may also be `4`
for three different subgroups. -/
theorem three_of_index_two :
    (∀ (G : Type*) [Group G] (H₁ H₂ H₃ : Subgroup G), H₁.index = 2 → H₂.index = 2 → H₃.index = 2 →
      ((H₁ ⊓ H₂ ⊓ H₃).index = 2 ∨ (H₁ ⊓ H₂ ⊓ H₃).index = 4 ∨ (H₁ ⊓ H₂ ⊓ H₃).index = 8) ∧
      (H₁ ⊓ H₂ ⊓ H₃).index ≠ 3 ∧ (H₁ ⊓ H₂ ⊓ H₃).index ≠ 6 ∧ 2 ∣ (H₁ ⊓ H₂ ⊓ H₃).index) ∧
    ((∀ i, (entry i).index = 2) ∧ (entry 0 ⊓ entry 0 ⊓ entry 0).index = 2 ∧
      (entry 0 ⊓ entry 0 ⊓ entry 1).index = 4 ∧ (entry 0 ⊓ entry 1 ⊓ entry 2).index = 8) ∧
    (∀ (G : Type*) [Group G] (D H : Subgroup G), D.index ≠ 0 → H.index ≠ 0 →
      (D ⊓ H).relIndex D ≠ 0 ∧ (D ⊓ H).relIndex D ≤ H.index) ∧
    (∀ (G : Type*) [Group G] (D H : Subgroup G), D.index ≠ 0 → H.index = 2 →
      (D ⊓ H).index = D.index ∨ (D ⊓ H).index = 2 * D.index) ∧
    (∀ (G : Type*) [Group G] (H K : Subgroup G), H.index = 2 → K.index = 2 →
      (H ⊓ H ⊓ H).index = 2 ∧ (H ≠ K → (H ⊓ H ⊓ K).index = 4)) ∧
    (∃ H₁ H₂ H₃ : Subgroup V, H₁.index = 2 ∧ H₂.index = 2 ∧ H₃.index = 2 ∧
      H₁ ≠ H₂ ∧ H₁ ≠ H₃ ∧ H₂ ≠ H₃ ∧ (H₁ ⊓ H₂ ⊓ H₃).index = 4) := by
  refine ⟨fun G _ H₁ H₂ H₃ h1 h2 h3 => ?_, ⟨index_entry, ?_, ?_, ?_⟩,
    fun G _ D H _ hH => inner D H hH, fun G _ D H _ hH => double D H hH,
    fun G _ H K hH hK => ⟨by rw [inf_idem, inf_idem, hH], fun ne => by
      rw [inf_idem]; exact two_halves H K hH hK ne⟩, ?_⟩
  · have s1 := double H₁ H₂ h2
    have s2 := double (H₁ ⊓ H₂) H₃ h3
    omega
  · rw [inf_idem, inf_idem, index_entry]
  · rw [inf_idem]
    refine two_halves _ _ (index_entry 0) (index_entry 1) fun h => ?_
    have : ∀ v : Multiplicative (Fin 3 → ZMod 2), v ∈ entry 0 ↔ v ∈ entry 1 := fun v => by rw [h]
    revert this; decide +kernel
  · have b : entry 0 ⊓ entry 1 ⊓ entry 2 = ⊥ := by
      rw [eq_bot_iff]
      rintro v ⟨⟨h0, h1⟩, h2⟩
      have : ∀ v : Multiplicative (Fin 3 → ZMod 2), v ∈ entry 0 → v ∈ entry 1 → v ∈ entry 2 →
          v = 1 := by decide +kernel
      exact Subgroup.mem_bot.2 (this v h0 h1 h2)
    rw [b, Subgroup.index_bot, card_triples]
  · have ia := index_zpowers_V a (by decide) (by decide)
    have ib := index_zpowers_V b (by decide) (by decide)
    have ic := index_zpowers_V (a * b) (by decide) (by decide)
    have mem : ∀ x y : V, x ^ 2 = 1 → y ∈ Subgroup.zpowers x → y = 1 ∨ y = x := by
      intro x y hx hy
      obtain ⟨n, rfl⟩ := Subgroup.mem_zpowers_iff.1 hy
      have hx' : x ^ (2 : ℤ) = 1 := by exact_mod_cast hx
      rcases Int.even_or_odd' n with ⟨m, rfl | rfl⟩
      · left; rw [zpow_mul, hx', one_zpow]
      · right; rw [zpow_add, zpow_mul, hx', one_zpow, one_mul, zpow_one]
    have ne : ∀ x y : V, y ^ 2 = 1 → x ≠ 1 → x ≠ y → Subgroup.zpowers x ≠ Subgroup.zpowers y := by
      intro x y hy h1 h2 e
      exact (mem y x hy (e ▸ Subgroup.mem_zpowers x)).elim h1 h2
    have nab := ne a b (by decide) (by decide) (by decide)
    refine ⟨_, _, _, ia, ib, ic, nab, ne _ _ (by decide) (by decide) (by decide),
      ne _ _ (by decide) (by decide) (by decide), ?_⟩
    have bot : Subgroup.zpowers a ⊓ Subgroup.zpowers b = ⊥ := by
      rw [eq_bot_iff]
      rintro x ⟨h1, h2⟩
      rcases mem a x (by decide) h1 with rfl | rfl
      · exact Subgroup.one_mem _
      · exact absurd (mem b _ (by decide) h2) (by decide)
    have := two_halves _ _ ia ib nab
    rw [bot] at this ⊢
    rwa [bot_inf_eq]

/-- `D_r`, the intersection of the first subgroups up to number `r`. The numbers start at `0` here,
so that `H 0, H 1, …` are `H₁, H₂, …`. -/
def upTo {G : Type*} [Group G] (H : ℕ → Subgroup G) (r : ℕ) : Subgroup G := ⨅ i ≤ r, H i

theorem mem_upTo {G : Type*} [Group G] (H : ℕ → Subgroup G) (r : ℕ) (x : G) :
    x ∈ upTo H r ↔ ∀ i ≤ r, x ∈ H i := by
  simp only [upTo, Subgroup.mem_iInf]

theorem upTo_succ {G : Type*} [Group G] (H : ℕ → Subgroup G) (r : ℕ) :
    upTo H (r + 1) = upTo H r ⊓ H (r + 1) := by
  ext x
  rw [Subgroup.mem_inf, mem_upTo, mem_upTo]
  constructor
  · exact fun h => ⟨fun i hi => h i (by omega), h _ le_rfl⟩
  · rintro ⟨h1, h2⟩ i hi
    rcases Nat.lt_or_ge r i with h | h
    · rw [show i = r + 1 by omega]; exact h2
    · exact h1 i h

theorem upTo_zero {G : Type*} [Group G] (H : ℕ → Subgroup G) : upTo H 0 = H 0 := by
  ext x
  rw [mem_upTo]
  exact ⟨fun h => h 0 le_rfl, fun h i hi => by rw [show i = 0 by omega]; exact h⟩

theorem index_upTo {G : Type*} [Group G] (H : ℕ → Subgroup G) (hH : ∀ i, (H i).index ≠ 0) (r : ℕ) :
    (upTo H r).index ≠ 0 := by
  induction r with
  | zero => rw [upTo_zero]; exact hH 0
  | succ r ih => rw [upTo_succ]; exact Subgroup.index_inf_ne_zero ih (hH _)

/-- The multiples of `1`, of `2`, of `3`, … in `ℤ`. -/
def allMultiples (i : ℕ) : Subgroup (Multiplicative ℤ) := mult (i + 1)

theorem index_allMultiples (i : ℕ) : (allMultiples i).index = i + 1 := by
  rw [allMultiples, index_mult]; omega

theorem iInf_allMultiples : ⨅ i, allMultiples i = ⊥ := by
  rw [eq_bot_iff]
  intro x hx
  rw [Subgroup.mem_iInf] at hx
  have h := (mem_mult _ _).1 (hx x.toAdd.natAbs)
  rw [Subgroup.mem_bot]
  apply Multiplicative.toAdd.injective
  exact Int.eq_zero_of_abs_lt_dvd h (by rw [Int.abs_eq_natAbs]; omega)

theorem index_bot_int : (⊥ : Subgroup (Multiplicative ℤ)).index = 0 := by
  rw [Subgroup.index_bot]; exact Nat.card_eq_zero_of_infinite

/-- Drill `dev.grp.cosets.index.multiply-and-meet/the-step-to-infinity`. For infinitely many
subgroups of finite index in any group, lines 0 to 3 are right: `D₁ = H₁` has finite index; if
`D_r` has finite index, then so has `D_{r+1} = D_r ∩ H_{r+1}`; every `D_r` has finite index; and
`D` is the intersection of all `D_r`. Line 4 does not follow. In `ℤ`, with the multiples of `i` as
`H_i`, every `D_r` has finite index, these indices grow beyond every bound, and `D = {0}` has
infinite index. -/
theorem the_step_to_infinity :
    (∀ (G : Type*) [Group G] (H : ℕ → Subgroup G), (∀ i, (H i).index ≠ 0) →
      (upTo H 0 = H 0 ∧ (upTo H 0).index ≠ 0) ∧
      (∀ r, upTo H (r + 1) = upTo H r ⊓ H (r + 1) ∧
        ((upTo H r).index ≠ 0 → (upTo H (r + 1)).index ≠ 0)) ∧
      (∀ r, (upTo H r).index ≠ 0) ∧
      ⨅ i, H i = ⨅ r, upTo H r) ∧
    (¬ ∀ (G : Type) [Group G] (H : ℕ → Subgroup G), (∀ i, (H i).index ≠ 0) →
      (⨅ i, H i).index ≠ 0) ∧
    ((∀ i, (allMultiples i).index = i + 1) ∧ (∀ r, (upTo allMultiples r).index ≠ 0) ∧
      (∀ N, ∃ r, N < (upTo allMultiples r).index) ∧
      ⨅ i, allMultiples i = ⊥ ∧ (⊥ : Subgroup (Multiplicative ℤ)).index = 0) := by
  have fin : ∀ i, (allMultiples i).index ≠ 0 := fun i => by rw [index_allMultiples]; omega
  refine ⟨fun G _ H hH => ⟨⟨upTo_zero H, index_upTo H hH 0⟩,
    fun r => ⟨upTo_succ H r, fun h => ?_⟩, index_upTo H hH, ?_⟩, fun h => ?_,
    index_allMultiples, index_upTo _ fin, fun N => ⟨N, ?_⟩, iInf_allMultiples, index_bot_int⟩
  · rw [upTo_succ]; exact Subgroup.index_inf_ne_zero h (hH _)
  · ext x
    simp only [Subgroup.mem_iInf, mem_upTo]
    exact ⟨fun h _ i _ => h i, fun h i => h i i le_rfl⟩
  · exact h _ allMultiples fin (by rw [iInf_allMultiples, index_bot_int])
  · have le : upTo allMultiples N ≤ allMultiples N := fun x hx => (mem_upTo _ _ x).1 hx N le_rfl
    have := Nat.le_of_dvd (Nat.pos_of_ne_zero (index_upTo _ fin N)) (Subgroup.index_dvd_of_le le)
    rw [index_allMultiples] at this
    omega

/-- A subgroup that contains `D` is the union of the left cosets of `D` of its elements. -/
theorem union_of_cosets {G : Type*} [Group G] (D L : Subgroup G) (h : D ≤ L) :
    (L : Set G) = ⋃ g ∈ L, g • (D : Set G) := by
  ext x
  simp only [Set.mem_iUnion]
  constructor
  · exact fun hx => ⟨x, hx, 1, D.one_mem, mul_one x⟩
  · rintro ⟨g, hg, d, hd, rfl⟩
    exact L.mul_mem hg (h hd)

/-- If `D` has finite index `n`, then at most `2^n` subgroups contain `D`. -/
theorem few_above {G : Type*} [Group G] (D : Subgroup G) (hD : D.index ≠ 0) :
    {L : Subgroup G | D ≤ L}.Finite ∧ {L : Subgroup G | D ≤ L}.ncard ≤ 2 ^ D.index := by
  have : Finite (G ⧸ D) := Nat.finite_of_card_ne_zero hD
  let f : Subgroup G → Set (G ⧸ D) := fun L => {q | ∃ g ∈ L, (g : G ⧸ D) = q}
  have inj : Set.InjOn f {L : Subgroup G | D ≤ L} := by
    have half : ∀ L M : Subgroup G, D ≤ M → f L = f M → L ≤ M := by
      intro L M hM e x hx
      obtain ⟨g, hg, h⟩ : ((x : G ⧸ D)) ∈ f M := e ▸ ⟨x, hx, rfl⟩
      have := M.mul_mem hg (hM (QuotientGroup.eq.1 h))
      rwa [mul_inv_cancel_left] at this
    exact fun L hL M hM e => le_antisymm (half L M hM e) (half M L hL e.symm)
  refine ⟨Set.Finite.of_finite_image (Set.toFinite _) inj, ?_⟩
  rw [← inj.ncard_image]
  refine (Set.ncard_le_ncard (Set.subset_univ _)).trans ?_
  rw [Set.ncard_univ]
  have : Fintype (G ⧸ D) := Fintype.ofFinite _
  rw [Nat.card_eq_fintype_card, Fintype.card_set, Subgroup.index, Nat.card_eq_fintype_card]

/-- Drill `dev.grp.cosets.index.multiply-and-meet/infinitely-many-different`. If a group has
infinitely many different subgroups `H₁, H₂, …` of finite index, then their intersection has
infinite index. If a subgroup `D` has finite index `n`, then each subgroup that contains `D` is a
union of left cosets of `D`, and there are at most `2^n` of them. There is such a group: in `ℤ` the
multiples of `1`, of `2`, of `3`, … are different subgroups of finite index. -/
theorem infinitely_many_different :
    (∀ (G : Type*) [Group G] (H : ℕ → Subgroup G), Function.Injective H →
      (∀ i, (H i).index ≠ 0) → (⨅ i, H i).index = 0) ∧
    (∀ (G : Type*) [Group G] (D : Subgroup G), D.index ≠ 0 →
      (∀ L : Subgroup G, D ≤ L → (L : Set G) = ⋃ g ∈ L, g • (D : Set G)) ∧
      {L : Subgroup G | D ≤ L}.Finite ∧ {L : Subgroup G | D ≤ L}.ncard ≤ 2 ^ D.index) ∧
    (Function.Injective allMultiples ∧ ∀ i, (allMultiples i).index ≠ 0) := by
  refine ⟨fun G _ H inj _ => ?_, fun G _ D hD => ⟨union_of_cosets D, few_above D hD⟩,
    fun i j h => ?_, fun i => by rw [index_allMultiples]; omega⟩
  · by_contra h
    exact Set.infinite_range_of_injective inj
      ((few_above _ h).1.subset (by rintro _ ⟨i, rfl⟩; exact iInf_le H i))
  · have := congrArg Subgroup.index h
    rw [index_allMultiples, index_allMultiples] at this
    omega

end Arche.Drills.Items.MultiplyAndMeet
