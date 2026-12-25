import Arche.Lessons.Nilpotent.SharpClassBound
import Arche.Lessons.Nilpotent.UpperAndLowerSeries
import Mathlib.Tactic

/-!
# The two central series of a `p`-group of maximal class

`Z_i` is `upperCentralSeries G i`, with `Z_0 = 1`, and `gamma G i` is the lower central series
numbered from `γ_1 = G`.
-/

namespace Arche.Lessons.Nilpotent.MaximalClassSeries

open Subgroup CommutatorsOfSeriesTerms UpperAndLowerSeries SharpClassBound

universe u

variable {G : Type u} [Group G] {p n : ℕ} [hp : Fact p.Prime]

theorem pow_split (p : ℕ) {a b n : ℕ} (h : a + b = n) : p ^ n = p ^ a * p ^ b := by
  rw [← h, pow_add]

/-- A strict chain of `m` steps from `1`, in a finite `p`-group, whose top has order at most `p ^ m`:
every step has index exactly `p`. -/
theorem card_of_chain [Finite G] (hG : IsPGroup p G) {m : ℕ} {S : ℕ → Subgroup G}
    (strict : ∀ i < m, S i < S (i + 1)) (top : Nat.card (S m) ≤ p ^ m) :
    ∀ i ≤ m, Nat.card (S i) = p ^ i := by
  have step (i : ℕ) (hi : i < m) : Nat.card (S i) * p ≤ Nat.card (S (i + 1)) := by
    have := relIndex_mul_relIndex ⊥ (S i) (S (i + 1)) bot_le (strict i hi).le
    rw [relIndex_bot_left, relIndex_bot_left] at this
    rw [← this]
    exact Nat.mul_le_mul_left _ (le_relIndex hG (strict i hi))
  have lower (i : ℕ) (hi : i ≤ m) : p ^ i ≤ Nat.card (S i) := by
    induction i with
    | zero => exact Nat.card_pos
    | succ i ih =>
      rw [pow_succ]
      exact (Nat.mul_le_mul_right p (ih (by omega))).trans (step i hi)
  have upper (j : ℕ) : ∀ i, i + j = m → Nat.card (S i) ≤ p ^ i := by
    induction j with
    | zero => rintro i rfl; exact top
    | succ j ih =>
      intro i hi
      have := (step i (by omega)).trans (ih (i + 1) (by omega))
      rw [pow_succ] at this
      exact Nat.le_of_mul_le_mul_right this hp.out.pos
  exact fun i hi => le_antisymm (upper (m - i) i (by omega)) (lower i hi)

/-- Statement 1. -/
theorem card_upper (hG : Nat.card G = p ^ n) (hn : 2 ≤ n)
    (hc : Group.nilpotencyClass G = n - 1) :
    ∀ i ≤ n - 2, Nat.card (upperCentralSeries G i) = p ^ i := by
  have := finite_of_card hG
  have hP : IsPGroup p G := IsPGroup.of_card hG
  obtain ⟨hnil, bound, -⟩ := top_factor_is_not_cyclic hG
  refine card_of_chain hP (fun i hi => upper_strict hP i fun h => ?_) ?_
  · have := upperCentralSeries_eq_top_iff_nilpotencyClass_le.1 h
    omega
  · -- the last step takes `p ^ 2`
    have last := (bound hn).1
    rw [hc, show n - 1 - 1 = n - 2 by omega] at last
    have := Nat.mul_le_mul_left (Nat.card (upperCentralSeries G (n - 2))) last
    rw [card_mul_index, hG, show n = n - 2 + 2 by omega, pow_add, Nat.add_sub_cancel] at this
    exact Nat.le_of_mul_le_mul_right this (pow_pos hp.out.pos 2)

/-- `γ_{i} ≤ Z_{n-i}`. -/
theorem gamma_le_upper [Group.IsNilpotent G] (hc : Group.nilpotencyClass G = n - 1) {i : ℕ}
    (hi : 1 ≤ i) (hin : i ≤ n) : gamma G i ≤ upperCentralSeries G (n - i) := by
  have := lower_le (upper_centralSeries (upperCentralSeries_eq_top_iff_nilpotencyClass_le.2 hc.le))
    (i - 1) (by omega)
  rwa [show i - 1 + 1 = i by omega, show n - 1 - (i - 1) = n - i by omega] at this

/-- Statement 2. -/
theorem card_gamma (hG : Nat.card G = p ^ n) (hn : 2 ≤ n)
    (hc : Group.nilpotencyClass G = n - 1) {i : ℕ} (hi : 2 ≤ i) (hin : i ≤ n) :
    Nat.card (gamma G i) = p ^ (n - i) := by
  have := finite_of_card hG
  have hP : IsPGroup p G := IsPGroup.of_card hG
  have hnil : Group.IsNilpotent G := hP.isNilpotent
  have chain := card_of_chain hP (m := n - 2) (S := fun j => gamma G (n - j)) (fun j hj => ?_) ?_
    (n - i) (by omega)
  · rwa [show n - (n - i) = i by omega] at chain
  · -- the lower series decreases strictly down to `γ_n = 1`
    have := lower_strict (G := G) (n - (j + 1) - 1) (by omega)
    rw [show n - (j + 1) - 1 + 1 = n - j - 1 by omega] at this
    exact this
  · rw [show n - (n - 2) = 2 by omega, ← card_upper hG hn hc (n - 2) le_rfl]
    exact card_le_of_le (gamma_le_upper hc (by omega) hn)

/-- Statement 3. -/
theorem gamma_eq_upper (hG : Nat.card G = p ^ n) (hn : 2 ≤ n)
    (hc : Group.nilpotencyClass G = n - 1) {i : ℕ} (hi : 2 ≤ i) (hin : i ≤ n) :
    gamma G i = upperCentralSeries G (n - i) := by
  have := finite_of_card hG
  have hnil : Group.IsNilpotent G := (IsPGroup.of_card hG).isNilpotent
  refine eq_of_le_of_card_ge (gamma_le_upper hc (by omega) hin) ?_
  rw [card_gamma hG hn hc hi hin, card_upper hG hn hc _ (by omega)]

/-- Statement 4, first sentence, by induction on `n` through the quotient by the centre. -/
theorem normal_eq_gamma (hn : 2 ≤ n) : ∀ (G : Type u) [Group G], Nat.card G = p ^ n →
    Group.nilpotencyClass G = n - 1 → ∀ N : Subgroup G, N.Normal → p ^ 2 ≤ N.index →
    ∃ i, 2 ≤ i ∧ i ≤ n ∧ N = gamma G i := by
  induction n, hn using Nat.le_induction with
  | base =>
    intro G _ hG hc N _ hN
    have := finite_of_card hG
    refine ⟨2, le_rfl, le_rfl, ?_⟩
    have hN1 : Nat.card N = 1 := by
      have := N.card_mul_index
      rw [hG] at this
      have h := Nat.mul_le_mul_left (Nat.card N) hN
      rw [this] at h
      have := Nat.le_of_mul_le_mul_right (h.trans (one_mul _).ge) (pow_pos hp.out.pos 2)
      exact le_antisymm this Nat.card_pos
    have h2 := card_gamma hG le_rfl hc le_rfl le_rfl
    rw [card_eq_one.1 hN1, card_eq_one.1 (h2.trans (pow_zero p))]
  | succ n hn ih =>
    intro G _ hG hc N _ hN
    have := finite_of_card hG
    have hnil : Group.IsNilpotent G := (IsPGroup.of_card hG).isNilpotent
    rcases eq_or_ne N ⊥ with rfl | ne
    · have := card_gamma hG (by omega) hc (i := n + 1) (by omega) le_rfl
      rw [Nat.sub_self, pow_zero] at this
      exact ⟨n + 1, by omega, le_rfl, (card_eq_one.1 this).symm⟩
    -- `Z(G)` has order `p` and meets `N`, so it lies in `N`
    have hZ : Nat.card (center G) = p := by
      have := card_upper hG (by omega) hc 1 (by omega)
      rwa [upperCentralSeries_one, pow_one] at this
    have meets := Group.IsNilpotent.inf_center_ne_bot_of_normal ne
    have hZN : center G ≤ N := by
      have hd : Nat.card (N ⊓ center G : Subgroup G) ∣ p := hZ ▸ card_dvd_of_le inf_le_right
      have hcard := ((Nat.dvd_prime hp.out).1 hd).resolve_left (mt card_eq_one.1 meets)
      have := eq_of_le_of_card_ge (inf_le_right : N ⊓ center G ≤ center G) (by rw [hcard, hZ])
      exact inf_eq_right.1 this
    -- the quotient has order `p ^ n` and class one less
    have hQ : Nat.card (G ⧸ center G) = p ^ n := by
      have := card_eq_card_quotient_mul_card_subgroup (center G)
      rw [hG, hZ, pow_succ] at this
      exact (Nat.eq_of_mul_eq_mul_right hp.out.pos this).symm
    have hcQ : Group.nilpotencyClass (G ⧸ center G) = n - 1 := by
      rw [Group.nilpotencyClass_quotient_center, hc]; rfl
    have onto := QuotientGroup.mk'_surjective (center G)
    have ker : (QuotientGroup.mk' (center G)).ker ≤ N := (QuotientGroup.ker_mk' _).trans_le hZN
    obtain ⟨j, hj, hjn, e⟩ := ih (G ⧸ center G) hQ hcQ (N.map (QuotientGroup.mk' (center G)))
      (Normal.map ‹_› _ onto) (by rwa [index_map_eq N onto ker])
    refine ⟨j, hj, by omega, ?_⟩
    -- `Z(G) = γ_n ≤ γ_j`
    have hZj : center G ≤ gamma G j := by
      have := gamma_eq_upper hG (by omega) hc (i := n) hn (by omega)
      rw [show n + 1 - n = 1 by omega, upperCentralSeries_one] at this
      rw [← this]
      exact lowerCentralSeries_antitone _ (by omega)
    rw [← map_gamma] at e
    have := congrArg (comap (QuotientGroup.mk' (center G))) e
    rwa [comap_map_eq, comap_map_eq, QuotientGroup.ker_mk', sup_of_le_left hZN,
      sup_of_le_left hZj] at this

/-- Certifies `grp.nilpotent.maximal-class-series.proof-count-both-series-then-induct`: the four
statements for a group of order `p ^ n`, `n ≥ 2`, of class `n - 1`. -/
theorem count_both_series_then_induct (G : Type u) [Group G] (p n : ℕ) (hp : p.Prime)
    (hG : Nat.card G = p ^ n) (hn : 2 ≤ n) (hc : Group.nilpotencyClass G = n - 1) :
    -- 1
    ((∀ i ≤ n - 2, Nat.card (upperCentralSeries G i) = p ^ i) ∧
      upperCentralSeries G (n - 1) = ⊤ ∧ (3 ≤ n → Nat.card (center G) = p)) ∧
    -- 2
    ((∀ i, 2 ≤ i → i ≤ n → Nat.card (gamma G i) = p ^ (n - i)) ∧ (commutator G).index = p ^ 2) ∧
    -- 3
    (∀ i, 2 ≤ i → i ≤ n → gamma G i = upperCentralSeries G (n - i)) ∧
    -- 4
    ((∀ N : Subgroup G, N.Normal → p ^ 2 ≤ N.index → ∃ i, 2 ≤ i ∧ i ≤ n ∧ N = gamma G i) ∧
      ∀ k ≤ n - 2, ∃! N : Subgroup G, N.Normal ∧ Nat.card N = p ^ k) := by
  have : Fact p.Prime := ⟨hp⟩
  have := finite_of_card hG
  have hnil : Group.IsNilpotent G := (IsPGroup.of_card hG).isNilpotent
  refine ⟨⟨card_upper hG hn hc, upperCentralSeries_eq_top_iff_nilpotencyClass_le.2 hc.le,
    fun h3 => ?_⟩, ⟨fun i => card_gamma hG hn hc, ?_⟩, fun i => gamma_eq_upper hG hn hc,
    normal_eq_gamma hn G hG hc, fun k hk => ?_⟩
  · have := card_upper hG hn hc 1 (by omega)
    rwa [upperCentralSeries_one, pow_one] at this
  · have h2 := card_gamma hG hn hc (i := 2) le_rfl hn
    rw [show gamma G 2 = commutator G from rfl] at h2
    have := (commutator G).card_mul_index
    rw [h2, hG, pow_split p (show n - 2 + 2 = n by omega)] at this
    exact Nat.eq_of_mul_eq_mul_left (pow_pos hp.pos _) this
  · have hk' : Nat.card (gamma G (n - k)) = p ^ k := by
      rw [card_gamma hG hn hc (by omega) (by omega), show n - (n - k) = k by omega]
    refine ⟨gamma G (n - k), ⟨inferInstance, hk'⟩, fun N ⟨hN, hNk⟩ => ?_⟩
    have index : N.index = p ^ (n - k) := by
      have := N.card_mul_index
      rw [hNk, hG, pow_split p (show k + (n - k) = n by omega)] at this
      exact Nat.eq_of_mul_eq_mul_left (pow_pos hp.pos _) this
    obtain ⟨i, hi, hin, rfl⟩ := normal_eq_gamma hn G hG hc N hN
      (index ▸ Nat.pow_le_pow_right hp.pos (by omega))
    rw [card_gamma hG hn hc hi hin] at hNk
    have := Nat.pow_right_injective hp.two_le hNk
    congr 1; omega

end Arche.Lessons.Nilpotent.MaximalClassSeries
