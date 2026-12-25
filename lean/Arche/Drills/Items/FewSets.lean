import Arche.Developments.FewSets.Claim3
import Arche.Developments.FewSets.Claim4
import Arche.Developments.FewSets.Claim5
import Arche.Developments.OpenSetsOnly.Claim1
import Mathlib.Algebra.GCDMonoid.Finset
import Mathlib.Algebra.GCDMonoid.Nat
import Mathlib.Algebra.BigOperators.Associated
import Mathlib.Data.Nat.Nth
import Mathlib.Data.Nat.Prime.Infinite
import Mathlib.Data.Set.Card

set_option autoImplicit false

open Set Topology

namespace Arche.Drills.Items.FewSets

/-!
Certificates for the drills of `library/drills/dev.top.nearness.base-criterion.a-few-sets.yaml`.

A sequence is a function of a natural number `n`. Where the question lets `n` begin with 1 the value at
0 has no meaning; it does not matter, since only the terms from some place on count.
-/

open Arche.Developments.FewSets
open Arche.Lessons.First.W4Topology.Bases
open Arche.Lessons.First.W4Topology.BasesOfTheLine (B₃ usual)
open Arche.Lessons.First.W4Topology.Progressions (P mem_P)

/-! ### Seen through remainders -/

/-- The sequence `s` of integers tends to 0 by remainders: for every `d ≥ 1` all its terms are multiples
of `d` from some place on. -/
def TendsByRemainders (s : ℕ → ℤ) : Prop := ∀ d : ℕ, 1 ≤ d → ∃ N, ∀ n ≥ N, (d : ℤ) ∣ s n

/-- This is convergence to 0 in the topology of the progressions. -/
theorem tends_iff (s : ℕ → ℤ) : TendsByRemainders s ↔ Converges progTop s 0 := by
  constructor
  · intro h U hU h0
    obtain ⟨d, hd, k⟩ := hU 0 h0
    obtain ⟨N, hN⟩ := h d.toNat (by omega)
    refine ⟨N, fun n hn => k (mem_P.2 ?_)⟩
    have := hN n hn
    rwa [Int.toNat_of_nonneg (by omega), ← sub_zero (s n)] at this
  · intro h d hd
    obtain ⟨N, hN⟩ := h _ (open_P 0 (by exact_mod_cast hd : (1 : ℤ) ≤ d)) ⟨0, by ring⟩
    exact ⟨N, fun n hn => by simpa [mem_P] using hN n hn⟩

/-- A product of different primes is not a multiple of 4. -/
theorem four_not_dvd (F : Finset ℕ) (hF : ∀ p ∈ F, p.Prime) : ¬ 4 ∣ ∏ p ∈ F, p := by
  have odd : ¬ 2 ∣ ∏ p ∈ F.erase 2, p := by
    intro k
    obtain ⟨p, hp, h⟩ := (Prime.dvd_finsetProd_iff Nat.prime_two.prime _).1 k
    rw [Finset.mem_erase] at hp
    exact hp.1 ((Nat.prime_dvd_prime_iff_eq Nat.prime_two (hF p hp.2)).1 h).symm
  by_cases h2 : 2 ∈ F
  · rw [← Finset.mul_prod_erase F (fun p => p) h2]
    omega
  · rw [Finset.erase_eq_of_notMem h2] at odd
    omega

/-- The product of the first `n` primes; `Nat.nth Nat.Prime i` is the prime with `i` primes below. -/
noncomputable def primorial (n : ℕ) : ℕ := ∏ i ∈ Finset.range n, Nat.nth Nat.Prime i

theorem primorial_not (n : ℕ) : ¬ 4 ∣ primorial n := by
  have h := four_not_dvd ((Finset.range n).image (Nat.nth Nat.Prime)) (by
    intro p hp
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hp
    exact Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime i)
  rwa [Finset.prod_image fun i _ j _ e => Nat.nth_injective Nat.infinite_setOfPred_prime e] at h

/-- The drill `which-tend-to-zero`: the first and the third sequence tend to 0 by remainders, the other
three do not, for the reasons of the explanation. -/
theorem which_tend_to_zero :
    TendsByRemainders (fun n => (n.factorial : ℤ)) ∧
    ¬ TendsByRemainders (fun n => 2 ^ n) ∧
    TendsByRemainders (fun n => (((Finset.Icc 1 n).lcm id : ℕ) : ℤ)) ∧
    ¬ TendsByRemainders (fun n => (primorial n : ℤ)) ∧
    ¬ TendsByRemainders (fun n => (n.factorial : ℤ) + 1) ∧
    -- the reasons
    (∀ d n : ℕ, 1 ≤ d → d ≤ n → d ∣ n.factorial ∧ d ∣ (Finset.Icc 1 n).lcm id) ∧
    (∀ n : ℕ, ¬ 3 ∣ 2 ^ n) ∧
    (∀ F : Finset ℕ, (∀ p ∈ F, p.Prime) → ¬ 4 ∣ ∏ p ∈ F, p) ∧
    (∀ n : ℕ, 2 ≤ n → (n.factorial + 1) % 2 = 1) ∧
    -- this is convergence to 0 in the topology of the progressions
    ∀ s : ℕ → ℤ, TendsByRemainders s ↔ Converges progTop s 0 := by
  have three (n : ℕ) : ¬ 3 ∣ 2 ^ n := fun h =>
    absurd (Nat.prime_three.dvd_of_dvd_pow h) (by decide)
  have reason (d n : ℕ) (hd : 1 ≤ d) (h : d ≤ n) :
      d ∣ n.factorial ∧ d ∣ (Finset.Icc 1 n).lcm id :=
    ⟨Nat.dvd_factorial hd h, Finset.dvd_lcm (f := id) (Finset.mem_Icc.2 ⟨hd, h⟩)⟩
  have fact (n : ℕ) (hn : 2 ≤ n) : (n.factorial + 1) % 2 = 1 := by
    have := (reason 2 n (by decide) hn).1
    omega
  refine ⟨fun d hd => ⟨d, fun n hn => Int.natCast_dvd_natCast.2 (reason d n hd hn).1⟩, fun h => ?_,
    fun d hd => ⟨d, fun n hn => Int.natCast_dvd_natCast.2 (reason d n hd hn).2⟩, fun h => ?_,
    fun h => ?_, reason, three, four_not_dvd, fact, tends_iff⟩
  · obtain ⟨N, hN⟩ := h 3 (by decide)
    have h1 : ((3 : ℕ) : ℤ) ∣ ((2 ^ N : ℕ) : ℤ) := by simpa using hN N le_rfl
    exact three N (Int.natCast_dvd_natCast.1 h1)
  · obtain ⟨N, hN⟩ := h 4 (by decide)
    exact primorial_not N (Int.natCast_dvd_natCast.1 (hN N le_rfl))
  · obtain ⟨N, hN⟩ := h 2 (by decide)
    have h0 : ((2 : ℕ) : ℤ) ∣ (((N + 2).factorial + 1 : ℕ) : ℤ) := by
      rw [Nat.cast_add_one]
      exact hN (N + 2) (by omega)
    have h1 := Int.natCast_dvd_natCast.1 h0
    have h2 := fact (N + 2) (by omega)
    omega

/-! ### Room in the middle? -/

/-- The plane disc around `c` with radius `r`, without its rim. -/
def disc (c : ℝ × ℝ) (r : ℝ) : Set (ℝ × ℝ) := {x | (x.1 - c.1) ^ 2 + (x.2 - c.2) ^ 2 < r ^ 2}

open Arche.Developments.OpenSetsOnly.Claim1 (d2 metric_d2)

theorem mem_disc {c x : ℝ × ℝ} {r : ℝ} (hr : 0 < r) : x ∈ disc c r ↔ d2 x c < r :=
  (Real.sqrt_lt' hr).symm

/-- Around each common point of two discs there is a disc inside both. -/
theorem disc_room {p q x : ℝ × ℝ} {r s : ℝ} (hr : 0 < r) (hs : 0 < s) (hx : x ∈ disc p r ∩ disc q s) :
    ∃ t > 0, x ∈ disc x t ∧ disc x t ⊆ disc p r ∩ disc q s := by
  have h1 := (mem_disc hr).1 hx.1
  have h2 := (mem_disc hs).1 hx.2
  have ht : 0 < min (r - d2 x p) (s - d2 x q) := lt_min (by linarith) (by linarith)
  refine ⟨_, ht, (mem_disc ht).2 (by rwa [(metric_d2.eq_zero x x).2 rfl]), fun y hy => ?_⟩
  have h3 := (mem_disc ht).1 hy
  exact ⟨(mem_disc hr).2 (by linarith [metric_d2.triangle y p x, min_le_left (r - d2 x p) (s - d2 x q)]),
    (mem_disc hs).2 (by linarith [metric_d2.triangle y q x, min_le_right (r - d2 x p) (s - d2 x q)])⟩

/-- The drill `which-are-bases`. `UnionsOpen 𝓑` says that the unions of members of `𝓑`, the empty one
included, are the open sets of a topology. This holds for the first, the second and the last family. -/
theorem which_are_bases :
    UnionsOpen {S : Set ℝ | ∃ a b : ℝ, a < b ∧ S = {x | a ≤ x ∧ x < b}} ∧
    UnionsOpen {S : Set ℝ | ∃ a : ℝ, S = {x | x > a}} ∧
    ¬ UnionsOpen {S : Set ℝ | ∃ a b : ℝ, a < b ∧ S = {x | a ≤ x ∧ x ≤ b}} ∧
    ¬ UnionsOpen {S : Set ℝ | ∃ a : ℝ, S = {x | a < x ∧ x < a + 1}} ∧
    UnionsOpen {S : Set (ℝ × ℝ) | ∃ c : ℝ × ℝ, ∃ r > 0, S = disc c r} ∧
    -- the reasons of the explanation
    (∀ a b a' b' : ℝ, Ico a b ∩ Ico a' b' = ∅ ∨
      max a a' < min b b' ∧ Ico a b ∩ Ico a' b' = Ico (max a a') (min b b')) ∧
    (∀ a a' : ℝ, Ioi a ∩ Ioi a' = Ioi (max a a')) ∧
    (Icc (0 : ℝ) 1 ∩ Icc 1 2 = {1} ∧ ∀ a b : ℝ, a < b → ¬ Icc a b ⊆ {1}) ∧
    (Ioo (0 : ℝ) (0 + 1) ∩ Ioo (1 / 2) (1 / 2 + 1) = Ioo (1 / 2) 1 ∧
      ∀ a : ℝ, ¬ Ioo a (a + 1) ⊆ Ioo (1 / 2) 1) ∧
    ∀ (p q x : ℝ × ℝ) (r s : ℝ), 0 < r → 0 < s → x ∈ disc p r ∩ disc q s →
      ∃ t > 0, x ∈ disc x t ∧ disc x t ⊆ disc p r ∩ disc q s := by
  have closed : Icc (0 : ℝ) 1 ∩ Icc 1 2 = {1} := by
    ext x
    simp only [mem_inter_iff, mem_Icc, mem_singleton_iff]
    constructor
    · rintro ⟨⟨_, _⟩, _, _⟩
      linarith
    · rintro rfl
      norm_num
  have small (a b : ℝ) (h : a < b) : ¬ Icc a b ⊆ {1} := fun k => by
    have h1 : a = 1 := k ⟨le_rfl, h.le⟩
    have h2 : b = 1 := k ⟨h.le, le_rfl⟩
    linarith
  have unit : Ioo (0 : ℝ) (0 + 1) ∩ Ioo (1 / 2) (1 / 2 + 1) = Ioo (1 / 2) 1 := by
    rw [Ioo_inter_Ioo]
    norm_num
  have long (a : ℝ) : ¬ Ioo a (a + 1) ⊆ Ioo (1 / 2) 1 := fun k => by
    have h1 := (k (show a + 1 / 4 ∈ Ioo a (a + 1) from ⟨by linarith, by linarith⟩)).1
    have h2 := (k (show a + 3 / 4 ∈ Ioo a (a + 1) from ⟨by linarith, by linarith⟩)).2
    linarith
  refine ⟨?_, ?_, fun h => ?_, fun h => ?_, ?_, fun a b a' b' => ?_, fun _ _ => Ioi_inter_Ioi,
    ⟨closed, small⟩, ⟨unit, long⟩, fun _ _ _ _ _ => disc_room⟩
  · exact ⟨rightTop, rightTop_isBase.isOpen_iff⟩
  · refine (unionsOpen_iff _).2 ⟨fun x => ⟨_, ⟨x - 1, rfl⟩, sub_one_lt x⟩, ?_⟩
    rintro _ ⟨a, rfl⟩ _ ⟨a', rfl⟩ x hx
    exact ⟨_, ⟨max a a', rfl⟩, mem_Ioi.2 (max_lt hx.1 hx.2), Ioi_inter_Ioi.superset⟩
  · obtain ⟨_, ⟨a, b, hab, rfl⟩, -, k⟩ := ((unionsOpen_iff _).1 h).2 _ ⟨0, 1, one_pos, rfl⟩ _
      ⟨1, 2, one_lt_two, rfl⟩ 1 (closed.superset rfl)
    exact small a b hab (k.trans closed.subset)
  · obtain ⟨_, ⟨a, rfl⟩, -, k⟩ := ((unionsOpen_iff _).1 h).2 _ ⟨0, rfl⟩ _ ⟨1 / 2, rfl⟩ (3 / 4)
      (unit.superset (by norm_num))
    exact long a (k.trans unit.subset)
  · refine (unionsOpen_iff _).2 ⟨fun x => ⟨_, ⟨x, 1, one_pos, rfl⟩, by simp [disc]⟩, ?_⟩
    rintro _ ⟨p, r, hr, rfl⟩ _ ⟨q, s, hs, rfl⟩ x hx
    obtain ⟨t, ht, h1, h2⟩ := disc_room hr hs hx
    exact ⟨_, ⟨x, t, ht, rfl⟩, h1, h2⟩
  · rw [Ico_inter_Ico]
    rcases lt_or_ge (max a a') (min b b') with h | h
    · exact .inr ⟨h, rfl⟩
    · exact .inl (Ico_eq_empty h.not_gt)

/-- The sequence `0, 1, 0, 1/2, 0, 1/3, 0, …`, its first term being `mixed 1`. -/
noncomputable def mixed (n : ℕ) : ℝ := if Even n then 2 / (n : ℝ) else 0

theorem mixed_odd (k : ℕ) : mixed (2 * k + 1) = 0 := ite_eq_right (by simp)

theorem mixed_even (k : ℕ) : mixed (2 * k + 2) = 1 / ((k : ℝ) + 1) := by
  rw [mixed, ite_eq_left (by simp [parity_simps])]
  push_cast
  rw [show (2 : ℝ) * k + 2 = 2 * (k + 1) by ring, ← div_div, div_self two_ne_zero]

/-- For the topology of the question: a sequence converges to 0 as soon as its terms are not negative
and at most `2 / n`. -/
theorem converges_of_bound {s : ℕ → ℝ} (h0 : ∀ n, 0 ≤ s n) (h1 : ∀ n, s n ≤ 2 / (n : ℝ)) :
    Converges rightTop s 0 := by
  intro U hU h
  obtain ⟨r, hr, k⟩ := hU 0 h
  obtain ⟨N, hN⟩ := exists_nat_gt (2 / r)
  refine ⟨N, fun n hn => k _ (h0 n) ?_⟩
  have h2 : 2 / r < n := hN.trans_le (by exact_mod_cast hn)
  have h3 : (0 : ℝ) < n := (by positivity : (0 : ℝ) < 2 / r).trans h2
  rw [zero_add]
  exact (h1 n).trans_lt ((div_lt_comm₀ hr h3).1 h2)

/-- The drill `limits-from-a-base`. `rightTop` is the topology of the question. The first and the fourth
sequence converge to 0, the other three do not. -/
theorem limits_from_a_base :
    (∀ U : Set ℝ, IsOpen[rightTop] U ↔ ∀ x ∈ U, ∃ r > 0, ∀ y, x ≤ y → y < x + r → y ∈ U) ∧
    (∀ k : ℕ, mixed (2 * k + 1) = 0 ∧ mixed (2 * k + 2) = 1 / ((k : ℝ) + 1)) ∧
    -- the five sequences
    Converges rightTop (fun n => 1 / (n : ℝ)) 0 ∧
    ¬ Converges rightTop (fun n => -(1 / (n : ℝ))) 0 ∧
    ¬ Converges rightTop (fun n => (-1) ^ n / (n : ℝ)) 0 ∧
    Converges rightTop mixed 0 ∧
    ¬ Converges rightTop (fun n => 1 - 1 / (n : ℝ)) 0 ∧
    -- the set of the explanation, and what it contains
    IsOpen[rightTop] (Ico (0 : ℝ) 1) ∧
    (∀ n : ℕ, 1 ≤ n → -(1 / (n : ℝ)) ∉ Ico (0 : ℝ) 1) ∧
    (∀ n : ℕ, 1 ≤ n → ((-1) ^ n / (n : ℝ) ∈ Ico (0 : ℝ) 1 ↔ Even n)) ∧
    -- the last sequence converges to 1 in the usual sense
    Converges usual (fun n => 1 - 1 / (n : ℝ)) 1 := by
  have op : IsOpen[rightTop] (Ico (0 : ℝ) 1) := rightTop_isBase.1 _ ⟨0, 1, one_pos, rfl⟩
  have neg (n : ℕ) (hn : 1 ≤ n) : -(1 / (n : ℝ)) ∉ Ico (0 : ℝ) 1 := fun h => by
    have h1 : (0 : ℝ) < 1 / (n : ℝ) := by positivity
    linarith [h.1]
  have alt (n : ℕ) (hn : 1 ≤ n) : (-1) ^ n / (n : ℝ) ∈ Ico (0 : ℝ) 1 ↔ Even n := by
    constructor
    · intro h
      by_contra k
      rw [(Nat.not_even_iff_odd.1 k).neg_one_pow, neg_div] at h
      exact neg n hn h
    · intro h
      have h2 : (2 : ℝ) ≤ n := by
        obtain ⟨m, rfl⟩ := h
        exact_mod_cast (by omega : 2 ≤ m + m)
      rw [h.neg_one_pow]
      exact ⟨by positivity, (div_lt_one (by linarith)).2 (by linarith)⟩
  have lim : Converges usual (fun n => 1 - 1 / (n : ℝ)) 1 := by
    have h := (tendsto_const_nhds (x := (1 : ℝ))).sub (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ))
    rw [sub_zero] at h
    exact fun U hU h1 => Filter.eventually_atTop.1 (h.eventually (hU.mem_nhds h1))
  refine ⟨fun _ => Iff.rfl, fun k => ⟨mixed_odd k, mixed_even k⟩, ?_, fun h => ?_, fun h => ?_, ?_,
    fun h => zero_ne_one (right_unique h lim), op, neg, alt, lim⟩
  · exact converges_of_bound (fun n => by positivity) fun n => by gcongr; norm_num
  · obtain ⟨N, hN⟩ := h _ op ⟨le_rfl, one_pos⟩
    exact neg (N + 1) (by omega) (hN (N + 1) (by omega))
  · obtain ⟨N, hN⟩ := h _ op ⟨le_rfl, one_pos⟩
    have := (alt (2 * N + 1) (by omega)).1 (hN (2 * N + 1) (by omega))
    simp at this
  · refine converges_of_bound (fun n => ?_) fun n => ?_ <;> unfold mixed <;> split_ifs
    · positivity
    · exact le_rfl
    · exact le_rfl
    · positivity

/-! ### Three primes only -/

/-- The integers that are not multiples of 2, of 3 or of 5. -/
def V : Set ℤ := {x | ¬ 2 ∣ x ∧ ¬ 3 ∣ x ∧ ¬ 5 ∣ x}

theorem steps (d : ℤ) : (∀ k : ℤ, 1 + k * d ∈ V) ↔ 30 ∣ d := by
  simp only [V, mem_ofPred_eq]
  constructor
  · intro h
    have h1 := h 1
    have h2 := h 2
    have h3 := h 3
    have h4 := h 4
    have d2 : 2 ∣ d := by omega
    have d3 : 3 ∣ d := by
      rcases (by omega : d % 3 = 0 ∨ d % 3 = 1 ∨ d % 3 = 2) with k | k | k <;> omega
    have d5 : 5 ∣ d := by
      rcases (by omega : d % 5 = 0 ∨ d % 5 = 1 ∨ d % 5 = 2 ∨ d % 5 = 3 ∨ d % 5 = 4) with
        k | k | k | k | k <;> omega
    omega
  · rintro ⟨e, rfl⟩ k
    rw [show 1 + k * (30 * e) = 1 + 30 * (k * e) by ring]
    omega

/-- The drill `avoid-three-primes`: the numbers are 30, 7 and 8. -/
theorem avoid_three_primes :
    IsLeast {d : ℤ | 1 ≤ d ∧ ∀ k : ℤ, 1 + k * d ∈ V} 30 ∧
    IsLeast {x : ℤ | 1 < x ∧ x ∈ V} 7 ∧
    (V ∩ Icc 1 30).ncard = 8 ∧
    -- the reasons of the explanation
    (∀ d : ℤ, (∀ k : ℤ, 1 + k * d ∈ V) ↔ 30 ∣ d) ∧
    (∀ (p : ℕ) (d r : ℤ), p.Prime → ¬ (p : ℤ) ∣ d → ∃ k : ℤ, 1 + k * d ≡ r [ZMOD p]) ∧
    V ∩ Icc 1 30 = {1, 7, 11, 13, 17, 19, 23, 29} := by
  have list : V ∩ Icc 1 30 = {1, 7, 11, 13, 17, 19, 23, 29} := by
    ext x
    simp only [V, mem_inter_iff, mem_ofPred_eq, mem_Icc, mem_insert_iff, mem_singleton_iff]
    constructor
    · rintro ⟨h, h1, h2⟩
      interval_cases x <;> omega
    · omega
  refine ⟨⟨⟨by norm_num, (steps 30).2 dvd_rfl⟩, fun d hd => ?_⟩, ⟨?_, fun x hx => ?_⟩, ?_, steps, ?_,
    list⟩
  · exact Int.le_of_dvd (by linarith [hd.1]) ((steps d).1 hd.2)
  · simp only [V, mem_ofPred_eq]
    omega
  · obtain ⟨h1, h2, h3, h4⟩ := hx
    by_contra k
    have k' : x < 7 := not_le.1 k
    interval_cases x <;> omega
  · rw [list, show ({1, 7, 11, 13, 17, 19, 23, 29} : Set ℤ) =
      (({1, 7, 11, 13, 17, 19, 23, 29} : Finset ℤ) : Set ℤ) by push_cast; rfl, ncard_coe_finset]
    rfl
  · intro p d r hp hd
    obtain ⟨a, b, h⟩ := ((Nat.prime_iff_prime_int.1 hp).coprime_iff_not_dvd).2 hd
    refine ⟨b * (r - 1), Int.modEq_iff_dvd.2 ⟨(r - 1) * a, ?_⟩⟩
    linear_combination (1 - r) * h

/-! ### Generated -/

open Three

theorem all_open {T : TopologicalSpace Three} (h1 : IsOpen[T] {one}) (h2 : IsOpen[T] {two})
    (h3 : IsOpen[T] {three}) (U : Set Three) : IsOpen[T] U := by
  rw [← biUnion_of_singleton U]
  refine isOpen_biUnion fun x _ => ?_
  cases x
  exacts [h1, h2, h3]

/-- The drill `count-generated`. `Generates 𝓢 T` says that the members of `𝓢` are open for `T`, and that
every topology in which they are open has all the open sets of `T`. The numbers are 5, 8 and 2. -/
theorem count_generated :
    (∀ T : TopologicalSpace Three, Generates {{one, two}, {two, three}} T →
      {U | IsOpen[T] U}.ncard = 5 ∧
      {U | IsOpen[T] U} = {∅, {two}, {one, two}, {two, three}, univ}) ∧
    (∀ T : TopologicalSpace Three, Generates {{one, two}, {two, three}, {one, three}} T →
      {U | IsOpen[T] U}.ncard = 8 ∧ ∀ U, IsOpen[T] U) ∧
    (∀ T : TopologicalSpace Three, Generates ∅ T →
      {U | IsOpen[T] U}.ncard = 2 ∧ {U | IsOpen[T] U} = {∅, univ}) ∧
    -- there is exactly one such topology for each family, and it has the smallest number of open sets
    (∀ 𝓢 : Set (Set Three), ∃! T : TopologicalSpace Three, Generates 𝓢 T) ∧
    (∀ (𝓢 : Set (Set Three)) (T T' : TopologicalSpace Three), Generates 𝓢 T →
      (∀ S ∈ 𝓢, IsOpen[T'] S) → {U | IsOpen[T] U}.ncard ≤ {U | IsOpen[T'] U}.ncard) ∧
    -- the intersections
    ({one, two} ∩ {two, three} : Set Three) = {two} ∧
    ({one, two} ∩ {one, three} : Set Three) = {one} ∧
    ({two, three} ∩ {one, three} : Set Three) = {three} := by
  have fin : Finite (Set Three) := by
    have : Finite Three := Finite.of_surjective (fun i : Fin 3 => ![one, two, three] i) (by
      intro x
      cases x
      exacts [⟨0, rfl⟩, ⟨1, rfl⟩, ⟨2, rfl⟩])
    infer_instance
  have c3 : Nat.card Three = 3 := by
    rw [Nat.card_congr (β := Fin 3) ⟨fun x => match x with | one => 0 | two => 1 | three => 2,
      ![one, two, three], fun x => by cases x <;> rfl, fun i => by fin_cases i <;> rfl⟩, Nat.card_fin]
  have i2 : ({one, two} ∩ {two, three} : Set Three) = {two} := inter_pair
  have i1 : ({one, two} ∩ {one, three} : Set Three) = {one} := by ext x; cases x <;> simp
  have i3 : ({two, three} ∩ {one, three} : Set Three) = {three} := by ext x; cases x <;> simp
  have : Nonempty Three := ⟨one⟩
  refine ⟨fun T h => ?_, fun T h => ?_, fun T h => ?_, fun 𝓢 => ?_, fun 𝓢 T T' h h' => ?_, i2, i1, i3⟩
  · have e : {U | IsOpen[T] U} = {∅, {two}, {one, two}, {two, three}, univ} :=
      ext fun U => generated_pair ((generates_iff _ T).1 h) U
    refine ⟨?_, e⟩
    have n1 : one ∉ ({two} : Set Three) := by simp
    have n3 : three ∉ ({two} : Set Three) := by simp
    have m1 : one ∉ ({two, three} : Set Three) := by simp
    have m3 : three ∉ ({one, two} : Set Three) := by simp
    have p1 : one ∈ ({one, two} : Set Three) := by simp
    have p2 : two ∈ ({one, two} : Set Three) := by simp
    have p2' : two ∈ ({two, three} : Set Three) := by simp
    have p3 : three ∈ ({two, three} : Set Three) := by simp
    rw [e, ncard_insert_of_notMem, ncard_insert_of_notMem, ncard_insert_of_notMem, ncard_pair]
    · exact fun k => m1 (k ▸ trivial)
    · rintro (k | k)
      · exact m1 (k ▸ p1)
      · exact m3 (k ▸ trivial)
    · rintro (k | k | k)
      · exact n1 (k ▸ p1)
      · exact n3 (k ▸ p3)
      · exact n1 (k ▸ trivial)
    · rintro (k | k | k | k)
      · exact (k ▸ rfl : two ∈ (∅ : Set Three))
      · exact (k ▸ p2 : two ∈ (∅ : Set Three))
      · exact (k ▸ p2' : two ∈ (∅ : Set Three))
      · exact (k ▸ trivial : two ∈ (∅ : Set Three))
  · have o12 := h.1 {one, two} (by simp)
    have o23 := h.1 {two, three} (by simp)
    have o13 := h.1 {one, three} (by simp)
    have all := all_open (i1 ▸ o12.inter o13) (i2 ▸ o12.inter o23) (i3 ▸ o23.inter o13)
    refine ⟨?_, all⟩
    rw [show {U | IsOpen[T] U} = 𝒫 (univ : Set Three) from
      ext fun U => ⟨fun _ => subset_univ U, fun _ => all U⟩, ncard_powerset _ (by
        have := Nat.finite_of_card_ne_zero (c3.trans_ne (by decide))
        exact toFinite _), ncard_univ, c3]
    rfl
  · have e : {U | IsOpen[T] U} = {∅, univ} := by
      ext U
      constructor
      · intro hU
        exact (@TopologicalSpace.isOpen_top_iff Three U).1 (h.2 ⊤ (fun _ k => k.elim) U hU)
      · rintro (rfl | rfl)
        exacts [@isOpen_empty _ T, @isOpen_univ _ T]
    exact ⟨by rw [e, ncard_pair (Set.empty_ne_univ (α := Three))], e⟩
  · obtain ⟨T, h, -⟩ := generated.{0, 0} 𝓢
    have g := (generates_iff 𝓢 T).2 h
    exact ⟨T, g, fun T' h' => TopologicalSpace.ext_iff.2 fun U => ⟨h'.2 T g.1 U, g.2 T' h'.1 U⟩⟩
  · exact ncard_le_ncard (fun U hU => h.2 T' h' U hU) (toFinite _)

/-- The function of the explanation: 1 for `x > 0` and 0 for `x ≤ 0`. -/
noncomputable def step (x : ℝ) : ℝ := if 0 < x then 1 else 0

/-- The drill `half-a-test`: the answer is no, and `step` shows it. -/
theorem half_a_test :
    (¬ ∀ f : ℝ → ℝ, (∀ a, IsOpen {x | f x > a}) → Continuous f) ∧
    -- the example
    (∀ a, IsOpen {x | step x > a}) ∧ ¬ Continuous step ∧ ¬ ContinuousAt step 0 ∧
    (∀ a < 0, {x | step x > a} = univ) ∧
    (∀ a, 0 ≤ a → a < 1 → {x | step x > a} = {x | x > 0}) ∧
    (∀ a, 1 ≤ a → {x | step x > a} = ∅) ∧
    ¬ IsOpen {x | step x < 1} ∧
    -- the rays to the right do not generate the usual topology
    ¬ Generates {S : Set ℝ | ∃ a, S = {x | x > a}} usual := by
  have s1 (a : ℝ) (h : a < 0) : {x | step x > a} = univ := eq_univ_of_forall fun x => by
    change a < step x
    unfold step
    split_ifs <;> linarith
  have s2 (a : ℝ) (h : 0 ≤ a) (h' : a < 1) : {x | step x > a} = {x | x > 0} := by
    ext x
    change a < step x ↔ 0 < x
    unfold step
    split_ifs with k
    · exact iff_of_true h' k
    · exact iff_of_false h.not_gt k
  have s3 (a : ℝ) (h : 1 ≤ a) : {x | step x > a} = ∅ := eq_empty_of_forall_notMem fun x => by
    change ¬ a < step x
    unfold step
    split_ifs <;> linarith
  have op (a : ℝ) : IsOpen {x | step x > a} := by
    rcases lt_or_ge a 0 with h | h
    · rw [s1 a h]; exact isOpen_univ
    rcases lt_or_ge a 1 with h' | h'
    · rw [s2 a h h']; exact isOpen_Ioi
    · rw [s3 a h']; exact isOpen_empty
  have no : {x | step x < 1} ∉ 𝓝 (0 : ℝ) := by
    intro h
    obtain ⟨r, hr, k⟩ := Metric.mem_nhds_iff.1 h
    have h1 : r / 2 ∈ Metric.ball (0 : ℝ) r := by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos (by linarith)]
      linarith
    have h2 : step (r / 2) < 1 := k h1
    rw [step, ite_eq_left (by linarith)] at h2
    exact lt_irrefl _ h2
  have z : step 0 < 1 := by simp [step]
  have at0 : ¬ ContinuousAt step 0 := fun h => no (h.eventually_lt_const z)
  have nc : ¬ Continuous step := fun h => at0 h.continuousAt
  refine ⟨fun h => nc (h step op), op, nc, at0, s1, s2, s3, fun h => no (h.mem_nhds z), fun h => ?_⟩
  refine nc ((continuous_iff h step).2 ?_)
  rintro _ ⟨a, rfl⟩
  exact op a

end Arche.Drills.Items.FewSets
