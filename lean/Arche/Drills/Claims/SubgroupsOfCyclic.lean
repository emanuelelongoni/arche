import Mathlib
import Arche.Lessons.Foundations.CyclicByCounting

/-! Certificates for the claims on the page of `grp.foundations.subgroups-of-cyclic`. -/

set_option autoImplicit false

open Subgroup

namespace Arche.Drills.Claims.SubgroupsOfCyclic

/-- With `n` points `0, …, n - 1` on a circle, begun at `0`, steps of `k` are back at `0` for the
first time after `s` strokes. -/
def ReturnsAfter (n k s : ℕ) : Prop := IsLeast {j : ℕ | 1 ≤ j ∧ (j * k) % n = 0} s

/-- With `n` points on a circle, steps of `k` reach every point. -/
def ReachesAll (n k : ℕ) : Prop := ∀ r < n, ∃ j : ℕ, (j * k) % n = r

/-- `grp.foundations.subgroups-of-cyclic#stars`: with 6 points, steps of 2 return after 3 strokes and
steps of 3 after 2, and they miss points. Steps of 2 with 5 points, 3 with 7 and 3 with 8 reach all
points and return only after 5, 7 and 8 strokes. -/
theorem stars :
    (ReturnsAfter 6 2 3 ∧ ¬ ReachesAll 6 2) ∧ (ReturnsAfter 6 3 2 ∧ ¬ ReachesAll 6 3) ∧
    (ReachesAll 5 2 ∧ ReturnsAfter 5 2 5) ∧ (ReachesAll 7 3 ∧ ReturnsAfter 7 3 7) ∧
    (ReachesAll 8 3 ∧ ReturnsAfter 8 3 8) := by
  refine ⟨⟨⟨by norm_num, ?_⟩, fun h => ?_⟩, ⟨⟨by norm_num, ?_⟩, fun h => ?_⟩,
    ⟨fun r hr => ⟨3 * r, by omega⟩, by norm_num, ?_⟩,
    ⟨fun r hr => ⟨5 * r, by omega⟩, by norm_num, ?_⟩,
    ⟨fun r hr => ⟨3 * r, by omega⟩, by norm_num, ?_⟩⟩
  · rintro j ⟨h1, h2⟩; omega
  · obtain ⟨j, hj⟩ := h 1 (by norm_num); omega
  · rintro j ⟨h1, h2⟩; omega
  · obtain ⟨j, hj⟩ := h 1 (by norm_num); omega
  all_goals rintro j ⟨h1, h2⟩; omega

/-- The points of `ℤ/12` that are whole multiples of `k`. -/
def multiples (k : ZMod 12) : Set (ZMod 12) := Set.range fun j : ℤ => (j : ZMod 12) * k

theorem multiples_eq (k : ZMod 12) :
    multiples k = ↑(Finset.univ.image fun x : ZMod 12 => x * k) := by
  ext y
  simp only [multiples, Set.mem_range, Finset.coe_image, Finset.coe_univ, Set.image_univ]
  exact ⟨fun ⟨j, h⟩ => ⟨j, h⟩, fun ⟨x, h⟩ => ⟨x.cast, by simpa using h⟩⟩

/-- `grp.foundations.subgroups-of-cyclic#table`: the multiples of `k` in `ℤ/12` for `k = 1, …, 12`,
with their number. The points reached after `0, 1, 2, …` strokes are the same as the whole
multiples. -/
theorem table :
    (∀ k ∈ ({1, 5, 7, 11} : Finset (ZMod 12)), multiples k = Set.univ ∧ (multiples k).ncard = 12) ∧
    (∀ k ∈ ({2, 10} : Finset (ZMod 12)),
      multiples k = {0, 2, 4, 6, 8, 10} ∧ (multiples k).ncard = 6) ∧
    (∀ k ∈ ({3, 9} : Finset (ZMod 12)), multiples k = {0, 3, 6, 9} ∧ (multiples k).ncard = 4) ∧
    (∀ k ∈ ({4, 8} : Finset (ZMod 12)), multiples k = {0, 4, 8} ∧ (multiples k).ncard = 3) ∧
    (multiples 6 = {0, 6} ∧ (multiples 6).ncard = 2) ∧
    (multiples 12 = {0} ∧ (multiples 12).ncard = 1) ∧
    (∀ k, (Set.range fun j : ℕ => (j : ZMod 12) * k) = multiples k) := by
  have key : ∀ (k : ZMod 12) (s : Finset (ZMod 12)) (c : ℕ), s.card = c →
      (Finset.univ.image fun x => x * k) = s → multiples k = ↑s ∧ (multiples k).ncard = c := by
    rintro k _ _ rfl rfl
    rw [multiples_eq, Set.ncard_coe_finset]
    exact ⟨rfl, rfl⟩
  refine ⟨fun k hk => ?_, fun k hk => ?_, fun k hk => ?_, fun k hk => ?_, ?_, ?_, fun k => ?_⟩
  · simpa using key k Finset.univ 12 rfl (by revert k; decide)
  · simpa using key k {0, 2, 4, 6, 8, 10} 6 rfl (by revert k; decide)
  · simpa using key k {0, 3, 6, 9} 4 rfl (by revert k; decide)
  · simpa using key k {0, 4, 8} 3 rfl (by revert k; decide)
  · simpa using key 6 {0, 6} 2 rfl (by decide)
  · simpa using key 12 {0} 1 rfl (by decide)
  · ext y
    constructor
    · rintro ⟨j, rfl⟩
      exact ⟨j, by simp⟩
    · rintro ⟨j, rfl⟩
      exact ⟨(j : ZMod 12).val, by simp⟩

/-- `grp.foundations.subgroups-of-cyclic#replace`: if `g` has order `n ≥ 1` and `d = gcd(n, k)`, then
the powers of `g ^ k` are those of `g ^ d`, and there are `n / d` of them. So `g ^ k` generates the
same subgroup as `g` exactly when `gcd(n, k) = 1`. If `d` divides `n`, then `g ^ d` has `n / d`
powers. -/
theorem replace {G : Type*} [Group G] (g : G) (n : ℕ) (hn : 1 ≤ n) (hg : orderOf g = n) :
    (∀ (k : ℤ) (d : ℕ), d = Int.gcd n k →
      zpowers (g ^ k) = zpowers (g ^ d) ∧ Nat.card (zpowers (g ^ k)) = n / d) ∧
    (∀ k : ℤ, zpowers (g ^ k) = zpowers g ↔ Int.gcd n k = 1) ∧
    (∀ d : ℕ, d ∣ n → Nat.card (zpowers (g ^ d)) = n / d) := by
  have div : ∀ d : ℕ, d ∣ n → Nat.card (zpowers (g ^ d)) = n / d := fun d hd => by
    rw [Nat.card_zpowers, orderOf_pow_of_dvd (Nat.pos_of_dvd_of_pos hd hn).ne' (hg ▸ hd), hg]
  have eq : ∀ k : ℤ, zpowers (g ^ k) = zpowers (g ^ Int.gcd n k) := fun k => by
    rw [← zpow_natCast g, zpowers_eq_zpowers_iff', hg, Int.gcd_natCast_natCast, Int.gcd_comm k]
    exact (Nat.gcd_eq_left (by exact_mod_cast Int.gcd_dvd_left (n : ℤ) k)).symm
  refine ⟨?_, fun k => ?_, div⟩
  · rintro k _ rfl
    exact ⟨eq k, by rw [eq k, div _ (by exact_mod_cast Int.gcd_dvd_left (n : ℤ) k)]⟩
  · have := zpowers_eq_zpowers_iff' g k 1
    rw [zpow_one, hg, Int.one_gcd] at this
    rw [this, Int.gcd_comm]

/-- `grp.foundations.subgroups-of-cyclic#smallest-step`: let `G` consist of the powers of `g`, and let
`m` be the least positive integer with `g ^ m ∈ H`. Then `H` consists of the powers of `g ^ m`, and
if `g` has order `n ≥ 1`, then `m` divides `n` and `H` has `n / m` elements. There is such an `m` if
`H ≠ {e}`, for finite and infinite `G`, and always if `g` has finite order. -/
theorem smallest_step {G : Type*} [Group G] (g : G) (hg : ∀ x : G, x ∈ zpowers g)
    (H : Subgroup G) :
    (∀ m : ℕ, IsLeast {m : ℕ | 1 ≤ m ∧ g ^ m ∈ H} m →
      H = zpowers (g ^ m) ∧
      ∀ n : ℕ, 1 ≤ n → orderOf g = n → m ∣ n ∧ Nat.card H = n / m) ∧
    (H ≠ ⊥ → ∃ m : ℕ, IsLeast {m : ℕ | 1 ≤ m ∧ g ^ m ∈ H} m) ∧
    (IsOfFinOrder g → ∃ m : ℕ, IsLeast {m : ℕ | 1 ≤ m ∧ g ^ m ∈ H} m) := by
  have least : (∃ m : ℕ, 1 ≤ m ∧ g ^ m ∈ H) →
      ∃ m : ℕ, IsLeast {m : ℕ | 1 ≤ m ∧ g ^ m ∈ H} m := fun h =>
    ⟨_, Nat.sInf_mem (s := {m : ℕ | 1 ≤ m ∧ g ^ m ∈ H}) h, fun _ hk => Nat.sInf_le hk⟩
  refine ⟨?_, fun hH => least ?_, fun h => least
    ⟨orderOf g, h.orderOf_pos, by rw [pow_orderOf_eq_one]; exact H.one_mem⟩⟩
  · rintro m ⟨⟨hm, hmH⟩, hmin⟩
    have dvd : ∀ k : ℤ, g ^ k ∈ H → (m : ℤ) ∣ k := fun k hk => by
      have hr : g ^ (k % m) ∈ H := by
        rw [Int.emod_def, zpow_sub, zpow_mul, zpow_natCast]
        exact H.mul_mem hk (H.inv_mem (H.zpow_mem hmH _))
      have h0 := Int.emod_nonneg k (b := m) (by omega)
      have h1 := Int.emod_lt_of_pos k (b := m) (by omega)
      by_contra hne
      have h2 : k % m ≠ 0 := fun h => hne (Int.dvd_of_emod_eq_zero h)
      have := hmin (a := (k % m).toNat)
        ⟨by omega, by rwa [← zpow_natCast, Int.toNat_of_nonneg h0]⟩
      omega
    have eq : H = zpowers (g ^ m) := by
      refine le_antisymm (fun x hx => ?_) (zpowers_le.mpr hmH)
      obtain ⟨k, rfl⟩ := mem_zpowers_iff.mp (hg x)
      obtain ⟨q, rfl⟩ := dvd k hx
      exact mem_zpowers_iff.mpr ⟨q, by rw [zpow_mul, zpow_natCast]⟩
    refine ⟨eq, fun n hn ho => ?_⟩
    have hd : m ∣ n := by
      exact_mod_cast dvd n (by rw [zpow_natCast, ← ho, pow_orderOf_eq_one]; exact H.one_mem)
    exact ⟨hd, by rw [eq]; exact (replace g n hn ho).2.2 m hd⟩
  · obtain ⟨⟨x, hx⟩, hne⟩ := H.ne_bot_iff_exists_ne_one.mp hH
    obtain ⟨k, hk⟩ := mem_zpowers_iff.mp (hg x)
    have hk0 : k ≠ 0 := by
      rintro rfl
      exact hne (Subtype.ext (by simpa using hk.symm))
    refine ⟨k.natAbs, by omega, ?_⟩
    rcases Int.natAbs_eq k with h | h
    · rw [← zpow_natCast, ← h, hk]; exact hx
    · rw [← zpow_natCast, show (k.natAbs : ℤ) = -k by omega, zpow_neg, hk]
      exact H.inv_mem hx

/-- The set `E` of all integers `k` with `g ^ k ∈ H`; it is a subgroup of `ℤ`. -/
def exponentsOf {G : Type*} [Group G] (g : G) (H : Subgroup G) : AddSubgroup ℤ where
  carrier := {k : ℤ | g ^ k ∈ H}
  zero_mem' := by simp [H.one_mem]
  add_mem' {i j} hi hj := by
    change g ^ (i + j) ∈ H
    rw [zpow_add]
    exact H.mul_mem hi hj
  neg_mem' {i} hi := by
    change g ^ (-i) ∈ H
    rw [zpow_neg]
    exact H.inv_mem hi

/-- `grp.foundations.subgroups-of-cyclic#exponents`: for every group `G`, every `g` and every subgroup
`H` the integers `k` with `g ^ k ∈ H` are a subgroup `E` of `ℤ`. If `g` has order `n ≥ 1` and `G`
consists of its powers, `H ↦ E` is a bijection from the subgroups of `G` to the subgroups of `ℤ` that
contain `n`, and `m ↦ mℤ` is a bijection from the positive divisors of `n` to these. -/
theorem exponents {G : Type*} [Group G] (g : G) :
    (∀ H : Subgroup G, ((exponentsOf g H : AddSubgroup ℤ) : Set ℤ) = {k : ℤ | g ^ k ∈ H}) ∧
    ∀ n : ℕ, 1 ≤ n → orderOf g = n → (∀ x : G, x ∈ zpowers g) →
      Set.BijOn (exponentsOf g) Set.univ {A : AddSubgroup ℤ | (n : ℤ) ∈ A} ∧
      Set.BijOn (fun m : ℕ => AddSubgroup.zmultiples (m : ℤ)) {m : ℕ | 1 ≤ m ∧ m ∣ n}
        {A : AddSubgroup ℤ | (n : ℤ) ∈ A} := by
  refine ⟨fun H => rfl, fun n hn ho hg => ⟨⟨fun H _ => ?_, fun H _ K _ h => ?_, fun A hA => ?_⟩,
    ⟨fun m hm => ?_, fun a _ b _ h => ?_, fun A hA => ?_⟩⟩⟩
  · change g ^ (n : ℤ) ∈ H
    rw [zpow_natCast, ← ho, pow_orderOf_eq_one]
    exact H.one_mem
  · ext x
    obtain ⟨k, rfl⟩ := mem_zpowers_iff.mp (hg x)
    exact (SetLike.ext_iff.mp h k : _)
  · refine ⟨(A.toSubgroup).map (zpowersHom G g), trivial, ?_⟩
    ext k
    change g ^ k ∈ (A.toSubgroup).map (zpowersHom G g) ↔ k ∈ A
    constructor
    · rintro ⟨a, ha, h⟩
      have h' : g ^ (Multiplicative.toAdd a) = g ^ k := h
      rw [zpow_eq_zpow_iff_modEq, ho] at h'
      obtain ⟨q, hq⟩ := h'.dvd
      have : k = Multiplicative.toAdd a + q • (n : ℤ) := by rw [smul_eq_mul]; linarith
      rw [this]
      exact A.add_mem ha (A.zsmul_mem hA q)
    · exact fun h => ⟨Multiplicative.ofAdd k, h, rfl⟩
  · exact Int.mem_zmultiples_iff.mpr (by exact_mod_cast hm.2)
  · have h : AddSubgroup.zmultiples (a : ℤ) = AddSubgroup.zmultiples (b : ℤ) := h
    have h1 : (b : ℤ) ∣ a := Int.mem_zmultiples_iff.mp (h ▸ AddSubgroup.mem_zmultiples (a : ℤ))
    have h2 : (a : ℤ) ∣ b := Int.mem_zmultiples_iff.mp (h.symm ▸ AddSubgroup.mem_zmultiples (b : ℤ))
    exact Nat.dvd_antisymm (by exact_mod_cast h2) (by exact_mod_cast h1)
  · obtain ⟨a, rfl⟩ :=
      (AddSubgroup.isAddCyclic_iff_exists_zmultiples_eq A).mp (AddSubgroup.isAddCyclic A)
    have hd : a.natAbs ∣ n := by
      have := Int.natAbs_dvd_natAbs.mpr (Int.mem_zmultiples_iff.mp hA)
      simpa using this
    exact ⟨a.natAbs, ⟨Nat.pos_of_dvd_of_pos hd hn, hd⟩, by simp⟩

/-- `grp.foundations.subgroups-of-cyclic#solutions`: in a cyclic group with `n ≥ 1` elements, for each
divisor `d` of `n` exactly `d` elements satisfy `x ^ d = e`, there is exactly one subgroup with `d`
elements, and a subgroup has `d` elements exactly when it is the set of these solutions. -/
theorem solutions {G : Type*} [Group G] [IsCyclic G] (n : ℕ) (hn : 1 ≤ n) (hG : Nat.card G = n)
    (d : ℕ) (hd : d ∣ n) :
    {x : G | x ^ d = 1}.ncard = d ∧ (∃! H : Subgroup G, Nat.card H = d) ∧
    ∀ H : Subgroup G, Nat.card H = d ↔ (H : Set G) = {x : G | x ^ d = 1} := by
  have : Finite G := Nat.finite_of_card_ne_zero (by omega)
  have := Fintype.ofFinite G
  have hd' : d ∣ Fintype.card G := by rwa [← Nat.card_eq_fintype_card, hG]
  have count : {x : G | x ^ d = 1}.ncard = d :=
    (Lessons.Foundations.CyclicByCounting.cyclicRootCount ‹_› d).trans (Nat.gcd_eq_left hd')
  refine ⟨count, (Lessons.Foundations.CyclicByCounting.uniqueSubgroupsInCyclicByDivisors ‹_› d).mp
    hd', fun H => ⟨fun hH => ?_, fun hH => ?_⟩⟩
  · refine Set.eq_of_subset_of_ncard_le (fun x hx => ?_) (count.trans hH.symm).le
    have := pow_card_eq_one' (x := (⟨x, hx⟩ : H))
    rw [hH] at this
    exact congrArg Subtype.val this
  · exact (congrArg Set.ncard hH).trans count

/-- `grp.foundations.subgroups-of-cyclic#six-alone`: for `n ≥ 5` there is a `k` with `2 ≤ k ≤ n - 2`
prime to `n` exactly when `n ≠ 6`. For odd `n` one may take `2`, and for `n = 4m` or `n = 4m + 2` with
`m ≥ 2` one may take `2m - 1`. -/
theorem six_alone :
    (∀ n : ℕ, 5 ≤ n → ((∃ k : ℕ, 2 ≤ k ∧ k ≤ n - 2 ∧ Nat.gcd k n = 1) ↔ n ≠ 6)) ∧
    (∀ n : ℕ, 5 ≤ n → Odd n → 2 ≤ n - 2 ∧ Nat.gcd 2 n = 1) ∧
    (∀ m n : ℕ, 2 ≤ m → n = 4 * m ∨ n = 4 * m + 2 →
      2 ≤ 2 * m - 1 ∧ 2 * m - 1 ≤ n - 2 ∧ Nat.gcd (2 * m - 1) n = 1) := by
  have odd : ∀ n : ℕ, 5 ≤ n → Odd n → 2 ≤ n - 2 ∧ Nat.gcd 2 n = 1 := fun n h5 ho =>
    ⟨by omega, Nat.coprime_two_left.mpr ho⟩
  have even : ∀ m n : ℕ, 2 ≤ m → n = 4 * m ∨ n = 4 * m + 2 →
      2 ≤ 2 * m - 1 ∧ 2 * m - 1 ≤ n - 2 ∧ Nat.gcd (2 * m - 1) n = 1 := fun m n hm hn => by
    refine ⟨by omega, by omega, ?_⟩
    have hodd : Nat.Coprime (2 * m - 1) 2 := Nat.coprime_two_right.mpr ⟨m - 1, by omega⟩
    have h1 := Nat.gcd_dvd_left (2 * m - 1) n
    have h2 := Nat.gcd_dvd_right (2 * m - 1) n
    have h4 : Nat.gcd (2 * m - 1) n ∣ 2 ^ 2 := by
      rcases hn with rfl | rfl
      · have : 2 ^ 2 = 2 * (4 * m - 2 * (2 * m - 1)) := by omega
        rw [this]
        exact ((Nat.dvd_sub h2 (h1.mul_left 2))).mul_left 2
      · have : 2 ^ 2 = 4 * m + 2 - 2 * (2 * m - 1) := by omega
        rw [this]
        exact Nat.dvd_sub h2 (h1.mul_left 2)
    exact Nat.eq_one_of_dvd_coprimes (hodd.pow_right 2) h1 h4
  refine ⟨fun n h5 => ⟨?_, fun h6 => ?_⟩, odd, even⟩
  · rintro ⟨k, h1, h2, h3⟩ rfl
    have : k ≤ 4 := h2
    interval_cases k <;> simp at h3
  · rcases Nat.even_or_odd n with he | ho
    · obtain ⟨r, hr⟩ := he
      obtain ⟨a, b, c⟩ := even (n / 4) n (by omega) (by omega)
      exact ⟨_, a, b, c⟩
    · exact ⟨2, le_rfl, odd n h5 ho⟩

/-- `grp.foundations.subgroups-of-cyclic#sort-the-elements`: in a cyclic group with `n ≥ 1` elements,
for each divisor `d` of `n` there is exactly one subgroup with `d` elements, and exactly `φ(d)`
elements generate it. And `n` is the sum of `φ(d)` over the divisors. Here `φ(d)` is the number of `k`
with `1 ≤ k ≤ d` that are prime to `d`. -/
theorem sort_the_elements :
    (∀ (G : Type*) [Group G] [IsCyclic G] (n : ℕ), 1 ≤ n → Nat.card G = n → ∀ d : ℕ, d ∣ n →
      (∃! H : Subgroup G, Nat.card H = d) ∧
      ∀ H : Subgroup G, Nat.card H = d → {x : G | zpowers x = H}.ncard = Nat.totient d) ∧
    (∀ n : ℕ, 1 ≤ n → n = ∑ d ∈ n.divisors, Nat.totient d) ∧
    (∀ d : ℕ, Nat.totient d = {k : ℕ | 1 ≤ k ∧ k ≤ d ∧ Nat.gcd d k = 1}.ncard) := by
  refine ⟨fun G _ _ n hn hG d hd => ⟨(solutions n hn hG d hd).2.1, fun H hH => ?_⟩,
    fun n _ => (Nat.sum_totient n).symm, fun d => ?_⟩
  · have : Finite G := Nat.finite_of_card_ne_zero (by omega)
    have := Fintype.ofFinite G
    classical
    rw [← IsCyclic.card_orderOf_eq_totient (α := G) (d := d)
      (by rwa [← Nat.card_eq_fintype_card, hG]), ← Set.ncard_coe_finset]
    congr 1
    ext x
    simp only [Set.mem_ofPred_eq, Finset.coe_filter, Finset.mem_univ, true_and]
    rw [IsCyclic.subgroup_eq_iff_card_eq, Nat.card_zpowers, hH]
  · rw [← Nat.filter_coprime_Ico_eq_totient d 1, ← Set.ncard_coe_finset]
    congr 1
    ext k
    simp only [Finset.coe_filter, Finset.mem_Ico, Set.mem_ofPred_eq, Nat.Coprime]
    omega

/-- `grp.foundations.subgroups-of-cyclic#neighbours`: the two criteria for a finite group to be
cyclic; `ℤ/2 × ℤ/2` has exactly three subgroups with two elements; the even numbers and the multiples
of 3 are different infinite subgroups of `ℤ`; every subgroup of `S₃` except `S₃` is cyclic, and `S₃`
is not; and in a finite cyclic group the subgroup with `c` elements lies in the one with `d` elements
exactly when `c` divides `d`. -/
theorem neighbours :
    (∀ (G : Type*) [Group G] [Finite G],
      (IsCyclic G ↔ ∀ d : ℕ, 1 ≤ d → {x : G | x ^ d = 1}.ncard ≤ d) ∧
      (IsCyclic G ↔ ∀ H K : Subgroup G, H ≠ K → Nat.card H ≠ Nat.card K)) ∧
    {H : AddSubgroup (ZMod 2 × ZMod 2) | Nat.card H = 2}.ncard = 3 ∧
    (AddSubgroup.zmultiples (2 : ℤ) ≠ AddSubgroup.zmultiples 3 ∧
      Infinite (AddSubgroup.zmultiples (2 : ℤ)) ∧ Infinite (AddSubgroup.zmultiples (3 : ℤ))) ∧
    ((∀ H : Subgroup (Equiv.Perm (Fin 3)), H ≠ ⊤ → IsCyclic H) ∧
      ¬ IsCyclic (Equiv.Perm (Fin 3))) ∧
    (∀ (G : Type*) [Group G] [Finite G] [IsCyclic G] (c d : ℕ) (H K : Subgroup G),
      Nat.card H = c → Nat.card K = d → (H ≤ K ↔ c ∣ d)) := by
  refine ⟨fun G _ _ => ?_, ?_, ⟨fun h => ?_, ?_, ?_⟩, ⟨fun H hH => ?_, fun h => ?_⟩, ?_⟩
  · have := Fintype.ofFinite G
    have few : IsCyclic G ↔ ∀ d > 0, (Lessons.Foundations.CyclicByCounting.roots G d).ncard ≤ d :=
      Lessons.Foundations.CyclicByCounting.cyclicCriteriaBySqueeze.out 1 3
    have one : IsCyclic G ↔ ∀ d, ∀ H K : Subgroup G, Nat.card H = d → Nat.card K = d → H = K :=
      Lessons.Foundations.CyclicByCounting.cyclicCriteriaBySubgroupCounting.out 1 2
    refine ⟨few, one.trans ⟨fun h H K hne he => hne (h _ H K he rfl), fun h d H K hH hK => ?_⟩⟩
    by_contra hne
    exact h H K hne (hH.trans hK.symm)
  · have ord : ∀ x : ZMod 2 × ZMod 2, x ≠ 0 → addOrderOf x = 2 := fun x hx =>
      addOrderOf_eq_prime (by revert x; decide) hx
    have mem : ∀ x y : ZMod 2 × ZMod 2, y ∈ AddSubgroup.zmultiples x → y = 0 ∨ y = x := by
      rintro x _ ⟨k, rfl⟩
      rcases Int.even_or_odd' k with ⟨j, rfl | rfl⟩
      · left
        have : (2 : ℤ) • x = 0 := by revert x; decide
        simp [mul_comm 2 j, mul_smul, this]
      · right
        have : (2 : ℤ) • x = 0 := by revert x; decide
        simp [add_smul, mul_comm 2 j, mul_smul, this]
    have eq : {H : AddSubgroup (ZMod 2 × ZMod 2) | Nat.card H = 2} =
        AddSubgroup.zmultiples '' ↑({(1, 0), (0, 1), (1, 1)} : Finset (ZMod 2 × ZMod 2)) := by
      ext H
      constructor
      · intro hH
        have hH : Nat.card H = 2 := hH
        have : Nontrivial H := Finite.one_lt_card_iff_nontrivial.mp (by omega)
        obtain ⟨⟨x, hx⟩, hne⟩ := exists_ne (0 : H)
        have hx0 : x ≠ 0 := fun h => hne (Subtype.ext h)
        have all : ∀ x : ZMod 2 × ZMod 2, x ≠ 0 →
            x ∈ ({(1, 0), (0, 1), (1, 1)} : Finset (ZMod 2 × ZMod 2)) := by decide
        refine ⟨x, all x hx0, AddSubgroup.eq_of_le_of_card_ge
          (AddSubgroup.zmultiples_le_of_mem hx) ?_⟩
        rw [hH, Nat.card_zmultiples, ord x hx0]
      · rintro ⟨x, hx, rfl⟩
        change Nat.card _ = 2
        rw [Nat.card_zmultiples, ord x (by rintro rfl; revert hx; decide)]
    rw [eq, Set.InjOn.ncard_image, Set.ncard_coe_finset]
    · decide
    · intro x hx y _ h
      have hx0 : x ≠ 0 := by rintro rfl; revert hx; decide
      exact (mem y x (h ▸ AddSubgroup.mem_zmultiples x)).resolve_left hx0
  · have := Int.mem_zmultiples_iff.mp (h ▸ AddSubgroup.mem_zmultiples (2 : ℤ))
    omega
  · exact Infinite.of_injective
      (fun k : ℤ => (⟨k • 2, k, rfl⟩ : AddSubgroup.zmultiples (2 : ℤ)))
      fun a b h => by simpa using congrArg Subtype.val h
  · exact Infinite.of_injective
      (fun k : ℤ => (⟨k • 3, k, rfl⟩ : AddSubgroup.zmultiples (3 : ℤ)))
      fun a b h => by simpa using congrArg Subtype.val h
  · have h6 : Nat.card (Equiv.Perm (Fin 3)) = 6 := by
      rw [Nat.card_eq_fintype_card]; decide
    have hd := H.card_subgroup_dvd_card
    have hne : Nat.card H ≠ 6 := fun h => hH (H.eq_top_of_card_eq (h.trans h6.symm))
    rw [h6] at hd
    have hle := Nat.le_of_dvd (by norm_num) hd
    have h123 : Nat.card H = 1 ∨ Nat.card H = 2 ∨ Nat.card H = 3 := by
      interval_cases Nat.card H <;> omega
    rcases h123 with h | h | h
    · have := (Nat.card_eq_one_iff_unique.mp h).1
      infer_instance
    · have := Fact.mk Nat.prime_two
      exact isCyclic_of_prime_card h
    · have := Fact.mk Nat.prime_three
      exact isCyclic_of_prime_card h
  · have := h.isMulCommutative.is_comm.comm (Equiv.swap (0 : Fin 3) 1) (Equiv.swap 1 2)
    revert this
    decide
  · rintro G _ _ _ _ _ H K rfl rfl
    exact IsCyclic.subgroup_le_iff_card_dvd

end Arche.Drills.Claims.SubgroupsOfCyclic
