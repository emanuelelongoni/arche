import Mathlib
import Arche.Lessons.Reciprocity.GaussLemma

/-!
# Only the remainder modulo `4a` counts

Euler's form of the reciprocity law, `nt.mutual.euler-form`, from Gauss's lemma. The multiples of
`a` in the upper half of a period become integers in `a / 2` intervals with rational ends, and the
ends move by even integers when the prime changes by a multiple of `4a`. Quadratic reciprocity is
not used, neither ours nor Mathlib's.
-/

namespace Arche.Lessons.Next.N5Mutual.EulerForm
open Finset

/-- The left end `(2j - 1)p / 2a` of the interval with the number `j`. -/
def u (a p j : ℕ) : ℚ := (2 * j - 1) * p / (2 * a)

/-- The right end `jp / a` of the interval with the number `j`. -/
def v (a p j : ℕ) : ℚ := j * p / a

/-- The number of integers `k` with `u_j(p) < k < v_j(p)`. -/
noncomputable def N (a p j : ℕ) : ℕ := Set.ncard {k : ℤ | u a p j < k ∧ (k : ℚ) < v a p j}

lemma u_lt {a p j : ℕ} (ha : 1 ≤ a) (k : ℤ) :
    u a p j < k ↔ (2 * j - 1) * (p : ℤ) < 2 * a * k := by
  have : (0 : ℚ) < 2 * a := by positivity
  rw [u, div_lt_iff₀ this, mul_comm (k : ℚ)]
  exact_mod_cast Iff.rfl

lemma lt_v {a p j : ℕ} (ha : 1 ≤ a) (k : ℤ) :
    (k : ℚ) < v a p j ↔ (a : ℤ) * k < j * p := by
  have : (0 : ℚ) < a := by positivity
  rw [v, lt_div_iff₀ this, mul_comm (k : ℚ)]
  exact_mod_cast Iff.rfl

/-! ### Step 1. The count as a count in intervals -/

/-- The integers of the `j`-th interval, as natural numbers up to `(p - 1) / 2`. -/
def K (a p j : ℕ) : Finset ℕ :=
  {k ∈ Icc 1 ((p - 1) / 2) | (2 * j - 1) * (p : ℤ) < 2 * a * k ∧ (a : ℤ) * k < j * p}

/-- An integer of the `j`-th interval is positive and less than `p / 2`. -/
lemma range {a p j : ℕ} (ha : 1 ≤ a) (hp : Odd p) (h1 : 1 ≤ j) (hs : 2 * j ≤ a) {k : ℤ}
    (h : (2 * j - 1) * (p : ℤ) < 2 * a * k) (h' : (a : ℤ) * k < j * p) :
    1 ≤ k ∧ k ≤ ((p - 1) / 2 : ℕ) := by
  have pp : 0 < (p : ℤ) := by exact_mod_cast hp.pos
  have ap : 0 < (a : ℤ) := by exact_mod_cast ha
  have j1 : (1 : ℤ) ≤ j := by exact_mod_cast h1
  have ja : 2 * (j : ℤ) ≤ a := by exact_mod_cast hs
  constructor
  · by_contra c
    have : k ≤ 0 := by omega
    nlinarith
  · have : 2 * k < p := by
      by_contra c
      have c : (p : ℤ) ≤ 2 * k := by omega
      nlinarith
    obtain ⟨m, rfl⟩ := hp
    omega

lemma card_K {a p j : ℕ} (ha : 1 ≤ a) (hp : Odd p) (h1 : 1 ≤ j) (hs : 2 * j ≤ a) :
    (K a p j).card = N a p j := by
  have e : {k : ℤ | u a p j < k ∧ (k : ℚ) < v a p j} = (fun k : ℕ => (k : ℤ)) '' (K a p j) := by
    ext k
    simp only [Set.mem_ofPred_eq, u_lt ha, lt_v ha, Set.mem_image, K, coe_filter, mem_Icc]
    constructor
    · rintro ⟨h, h'⟩
      have r := range ha hp h1 hs h h'
      lift k to ℕ using by omega
      exact ⟨k, ⟨by omega, h, h'⟩, rfl⟩
    · rintro ⟨m, ⟨-, h⟩, rfl⟩
      exact h
  rw [N, e, Set.ncard_image_of_injective _ Nat.cast_injective, Set.ncard_coe_finset]

/-- The remainder of `ka` is large exactly if `k` lies in one of the intervals. -/
lemma large_iff {a p k : ℕ} (hp : Odd p) (hk : k ∈ Icc 1 ((p - 1) / 2)) :
    (p - 1) / 2 < k * a % p ↔
      ∃ j ∈ Icc 1 (a / 2), (2 * j - 1) * (p : ℤ) < 2 * a * k ∧ (a : ℤ) * k < j * p := by
  have pp : 0 < p := hp.pos
  have half : (p - 1) / 2 < k * a % p ↔ p < 2 * (k * a % p) := by
    obtain ⟨m, rfl⟩ := hp
    omega
  have hk2 : 2 * k < p := by rw [mem_Icc] at hk; omega
  have dm := Nat.div_add_mod (k * a) p
  have lt := Nat.mod_lt (k * a) pp
  rw [half]
  generalize k * a % p = r at *
  generalize k * a / p = c at *
  have dm' : (p : ℤ) * c + r = k * a := by exact_mod_cast dm
  have ppz : (0 : ℤ) < p := by exact_mod_cast pp
  have ltz : (r : ℤ) < p := by exact_mod_cast lt
  constructor
  · intro h
    have hz : (p : ℤ) < 2 * r := by exact_mod_cast h
    have left : (2 * ((c + 1 : ℕ) : ℤ) - 1) * (p : ℤ) < 2 * a * k := by push_cast; nlinarith
    refine ⟨c + 1, ?_, left, by push_cast; nlinarith⟩
    -- from `k < p / 2` we get `2j - 1 < a`
    have hkz : 2 * (k : ℤ) < p := by exact_mod_cast hk2
    have : (2 * ((c + 1 : ℕ) : ℤ) - 1) < a := by
      by_contra b
      have b : (a : ℤ) ≤ 2 * ((c + 1 : ℕ) : ℤ) - 1 := by omega
      have a0 : (0 : ℤ) ≤ a := by positivity
      nlinarith
    rw [mem_Icc]
    omega
  · rintro ⟨j, -, h, h'⟩
    have up : (c : ℤ) < j := by
      by_contra b
      have b : (j : ℤ) ≤ c := by omega
      have r0 : (0 : ℤ) ≤ r := by positivity
      nlinarith
    have low : (j : ℤ) < c + 2 := by
      by_contra b
      have b : (c : ℤ) + 2 ≤ j := by omega
      nlinarith
    have e : (j : ℤ) = c + 1 := by omega
    rw [e] at h
    have : (p : ℤ) < 2 * r := by nlinarith
    exact_mod_cast this

/-- For each `k` there is at most one interval. -/
lemma disjoint_K {a p i j : ℕ} (hij : i < j) : Disjoint (K a p i) (K a p j) := by
  rw [Finset.disjoint_left]
  intro k hi hj
  simp only [K, mem_filter] at hi hj
  have h1 := hi.2.2
  have h2 := hj.2.1
  have : (i : ℤ) + 1 ≤ j := by exact_mod_cast hij
  have p0 : (0 : ℤ) ≤ p := by positivity
  nlinarith

/-- Step 1. `(a/p) = (-1)^(N_1(p) + ⋯ + N_s(p))` with `s = ⌊a/2⌋`. -/
theorem symbol {a p : ℕ} [hp : Fact p.Prime] (ha : 1 ≤ a) (ho : Odd p) (hpa : ¬p ∣ a) :
    legendreSym p a = (-1) ^ ∑ j ∈ Icc 1 (a / 2), N a p j := by
  have g := Reciprocity.GaussLemma.gauss ho (a : ℤ)
    (by simpa [ZMod.natCast_eq_zero_iff] using hpa)
  have e : {k ∈ Icc (1 : ℕ) ((p - 1) / 2) |
      (p - 1) / 2 < (((k : ℕ) : ZMod p) * ((a : ℤ) : ZMod p)).val} =
      (Icc 1 (a / 2)).biUnion (K a p) := by
    ext k
    have c : ((k : ZMod p) * ((a : ℤ) : ZMod p)).val = k * a % p := by
      rw [Int.cast_natCast, ← Nat.cast_mul, ZMod.val_natCast]
    simp only [mem_filter, mem_biUnion, K, c]
    constructor
    · rintro ⟨hk, h⟩
      obtain ⟨j, hj, h⟩ := (large_iff ho hk).mp h
      exact ⟨j, hj, hk, h⟩
    · rintro ⟨j, hj, hk, h⟩
      exact ⟨hk, (large_iff ho hk).mpr ⟨j, hj, h⟩⟩
  rw [g, e, card_biUnion]
  · congr 1
    refine sum_congr rfl fun j hj => ?_
    rw [mem_Icc] at hj
    exact card_K ha ho hj.1 (by omega)
  · intro i _ j _ hij
    rcases lt_or_gt_of_ne hij with h | h
    · exact disjoint_K h
    · exact (disjoint_K h).symm

/-! ### Step 2. No end is an integer -/

theorem u_not_int {a p j : ℕ} (ha : 1 ≤ a) (ho : Odd p) (m : ℤ) : u a p j ≠ m := by
  intro h
  have ne : (2 * a : ℚ) ≠ 0 := by positivity
  rw [u, div_eq_iff ne] at h
  have h : (2 * j - 1) * (p : ℤ) = m * (2 * a) := by exact_mod_cast h
  have odd : Odd ((2 * j - 1) * (p : ℤ)) :=
    (show Odd (2 * (j : ℤ) - 1) from ⟨j - 1, by ring⟩).mul (by exact_mod_cast ho)
  rw [h] at odd
  exact Int.not_even_iff_odd.mpr odd ⟨m * a, by ring⟩

theorem v_not_int {a p j : ℕ} (hp : p.Prime) (ha : 1 ≤ a) (hpa : ¬p ∣ a) (h1 : 1 ≤ j)
    (hs : 2 * j ≤ a) (m : ℤ) : v a p j ≠ m := by
  intro h
  have ne : (a : ℚ) ≠ 0 := by positivity
  rw [v, div_eq_iff ne] at h
  have h : (j * p : ℤ) = m * a := by exact_mod_cast h
  have d : a ∣ j * p := by
    have : (a : ℤ) ∣ ((j * p : ℕ) : ℤ) := ⟨m, by push_cast; rw [h]; ring⟩
    exact_mod_cast this
  have cop : Nat.Coprime a p := ((Nat.Prime.coprime_iff_not_dvd hp).mpr hpa).symm
  have := Nat.le_of_dvd (by omega) (cop.dvd_of_dvd_mul_right d)
  omega

/-- Between two ends that are not integers there are `⌊v⌋ - ⌊u⌋` integers. -/
lemma count {x y : ℚ} (hxy : x ≤ y) (hy : ∀ m : ℤ, y ≠ m) :
    (Set.ncard {k : ℤ | x < k ∧ (k : ℚ) < y} : ℤ) = ⌊y⌋ - ⌊x⌋ := by
  have e : {k : ℤ | x < k ∧ (k : ℚ) < y} = (Ioc ⌊x⌋ ⌊y⌋ : Finset ℤ) := by
    ext k
    simp only [Set.mem_ofPred_eq, coe_Ioc, Set.mem_Ioc, Int.floor_lt, Int.le_floor]
    exact and_congr_right fun _ => ⟨le_of_lt, fun h => lt_of_le_of_ne h (hy k).symm⟩
  rw [e, Set.ncard_coe_finset, Int.card_Ioc, Int.toNat_of_nonneg]
  exact sub_nonneg.mpr (Int.floor_le_floor hxy)

lemma u_le_v {a p j : ℕ} (ha : 1 ≤ a) : u a p j ≤ v a p j := by
  have : (0 : ℚ) < a := by positivity
  rw [u, v, div_le_div_iff₀ (by positivity) this]
  have : (0 : ℚ) ≤ p * a := by positivity
  nlinarith

theorem N_eq {a p j : ℕ} (hp : p.Prime) (ha : 1 ≤ a) (hpa : ¬p ∣ a) (h1 : 1 ≤ j)
    (hs : 2 * j ≤ a) : (N a p j : ℤ) = ⌊v a p j⌋ - ⌊u a p j⌋ :=
  count (u_le_v ha) (v_not_int hp ha hpa h1 hs)

/-! ### Step 3. Primes with the same remainder -/

theorem same {a p q j : ℕ} (hp : p.Prime) (hq : q.Prime) (ha : 1 ≤ a) (hpa : ¬p ∣ a)
    (hqa : ¬q ∣ a) (h1 : 1 ≤ j) (hs : 2 * j ≤ a) {t : ℤ} (h : (q : ℤ) = p + 4 * a * t) :
    (N a q j : ℤ) = N a p j + 2 * t := by
  have hQ : (q : ℚ) = p + 4 * a * t := by exact_mod_cast h
  have ne : (a : ℚ) ≠ 0 := by positivity
  have eu : u a q j = u a p j + ((2 * (t * (2 * j - 1)) : ℤ) : ℚ) := by
    rw [u, u, hQ]; push_cast; field_simp; ring
  have ev : v a q j = v a p j + ((2 * (2 * t * j) : ℤ) : ℚ) := by
    rw [v, v, hQ]; push_cast; field_simp; ring
  rw [N_eq hq ha hqa h1 hs, N_eq hp ha hpa h1 hs, eu, ev, Int.floor_add_intCast,
    Int.floor_add_intCast]
  ring

/-! ### Step 4. Primes with opposite remainders -/

lemma floor_sub {x : ℚ} (hx : ∀ m : ℤ, x ≠ m) (M : ℤ) : ⌊(M : ℚ) - x⌋ = M - 1 - ⌊x⌋ := by
  rw [Int.floor_eq_iff]
  have l := lt_of_le_of_ne (Int.floor_le x) (hx _).symm
  have r := Int.lt_floor_add_one x
  push_cast
  constructor <;> linarith

theorem opposite {a p q j : ℕ} (hp : p.Prime) (hq : q.Prime) (hop : Odd p) (ha : 1 ≤ a)
    (hpa : ¬p ∣ a) (hqa : ¬q ∣ a) (h1 : 1 ≤ j) (hs : 2 * j ≤ a) {t : ℤ}
    (h : (q : ℤ) = 4 * a * t - p) : (N a q j : ℤ) = 2 * t - N a p j := by
  have hQ : (q : ℚ) = 4 * a * t - p := by exact_mod_cast h
  have ne : (a : ℚ) ≠ 0 := by positivity
  have eu : u a q j = ((2 * t * (2 * j - 1) : ℤ) : ℚ) - u a p j := by
    rw [u, u, hQ]; push_cast; field_simp; ring
  have ev : v a q j = ((4 * t * j : ℤ) : ℚ) - v a p j := by
    rw [v, v, hQ]; push_cast; field_simp
  rw [N_eq hq ha hqa h1 hs, N_eq hp ha hpa h1 hs, eu, ev, floor_sub (u_not_int ha hop),
    floor_sub (v_not_int hp ha hpa h1 hs)]
  ring

/-- `nt.mutual.euler-form`: for odd primes `p` and `q` that do not divide `a ≥ 1`, with
`q ≡ p` or `q ≡ -p` modulo `4a`, the symbols of `a` are equal. -/
theorem eulerForm {a p q : ℕ} [hp : Fact p.Prime] [hq : Fact q.Prime] (ha : 1 ≤ a) (hop : Odd p)
    (hoq : Odd q) (hpa : ¬p ∣ a) (hqa : ¬q ∣ a)
    (h : (q : ℤ) ≡ p [ZMOD 4 * a] ∨ (q : ℤ) ≡ -p [ZMOD 4 * a]) :
    legendreSym p a = legendreSym q a := by
  rw [symbol ha hop hpa, symbol ha hoq hqa, ← prod_pow_eq_pow_sum, ← prod_pow_eq_pow_sum]
  refine prod_congr rfl fun j hj => ?_
  rw [mem_Icc] at hj
  have hs : 2 * j ≤ a := by omega
  rw [neg_one_pow_eq_pow_mod_two, neg_one_pow_eq_pow_mod_two (N a q j)]
  congr 1
  rcases h with h | h
  · obtain ⟨t, ht⟩ := h.symm.dvd
    have := same hp.out hq.out ha hpa hqa hj.1 hs (t := t) (by linarith)
    omega
  · obtain ⟨t, ht⟩ := h.symm.dvd
    have := opposite hp.out hq.out hop ha hpa hqa hj.1 hs (t := t) (by linarith)
    omega

/-- The intervals of the remark for `a = 5`, and the numbers of integers in them. -/
theorem counts :
    (u 5 7 1 = 0.7 ∧ v 5 7 1 = 1.4 ∧ N 5 7 1 = 1) ∧
    (u 5 7 2 = 2.1 ∧ v 5 7 2 = 2.8 ∧ N 5 7 2 = 0) ∧
    (u 5 47 1 = 4.7 ∧ v 5 47 1 = 9.4 ∧ N 5 47 1 = 5) ∧
    (u 5 47 2 = 14.1 ∧ v 5 47 2 = 18.8 ∧ N 5 47 2 = 4) := by
  have p7 : Nat.Prime 7 := by norm_num
  have p47 : Nat.Prime 47 := by norm_num
  have a := N_eq (a := 5) (j := 1) p7 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have b := N_eq (a := 5) (j := 2) p7 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have c := N_eq (a := 5) (j := 1) p47 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have d := N_eq (a := 5) (j := 2) p47 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  norm_num [u, v] at a b c d
  exact ⟨⟨by norm_num [u], by norm_num [v], by exact_mod_cast a⟩,
    ⟨by norm_num [u], by norm_num [v], by exact_mod_cast b⟩,
    ⟨by norm_num [u], by norm_num [v], by exact_mod_cast c⟩,
    by norm_num [u], by norm_num [v], by exact_mod_cast d⟩

/-- `nt.mutual.euler-form.proof`, with the remarks. For `a = 1` there is no interval and the symbol
is `1`. For `a = 5` there are two intervals, with the ends and the counts of the remark. -/
theorem certificate :
    (∀ (a p q : ℕ) [Fact p.Prime] [Fact q.Prime], 1 ≤ a → Odd p → Odd q → ¬p ∣ a → ¬q ∣ a →
      ((q : ℤ) ≡ p [ZMOD 4 * a] ∨ (q : ℤ) ≡ -p [ZMOD 4 * a]) →
      legendreSym p a = legendreSym q a) ∧
    (Icc 1 (1 / 2) = (∅ : Finset ℕ) ∧ ∀ (p : ℕ) [Fact p.Prime], legendreSym p 1 = 1) ∧
    Icc 1 (5 / 2) = ({1, 2} : Finset ℕ) ∧
    ((u 5 7 1 = 0.7 ∧ v 5 7 1 = 1.4 ∧ N 5 7 1 = 1) ∧
     (u 5 7 2 = 2.1 ∧ v 5 7 2 = 2.8 ∧ N 5 7 2 = 0) ∧
     (u 5 47 1 = 4.7 ∧ v 5 47 1 = 9.4 ∧ N 5 47 1 = 5) ∧
     (u 5 47 2 = 14.1 ∧ v 5 47 2 = 18.8 ∧ N 5 47 2 = 4)) :=
  ⟨fun _ _ _ _ _ ha hp hq hpa hqa h => eulerForm ha hp hq hpa hqa h,
    ⟨by decide, fun p _ => legendreSym.at_one p⟩, by decide, counts⟩

end Arche.Lessons.Next.N5Mutual.EulerForm

