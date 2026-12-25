import Arche.Developments.NoFirstTerm.Claim2
import Arche.Lessons.First.W4Topology.RiemannSums

/-! Certificates for the fixed drills of `dev.top.filters.unordered-sums.no-first-term`. The unordered
sum `IsUnorderedSum` is defined in `Arche.Developments.NoFirstTerm.Claim1`, tagged partitions and their
order in `Arche.Lessons.First.W4Topology.RiemannSums`. -/

set_option autoImplicit false

namespace Arche.Drills.Items.NoFirstTerm

open Set Filter Topology
open Arche.Developments.NoFirstTerm Claim1 Claim2
open Arche.Lessons.First.W4Topology.RiemannSums

/-! ### The sums -/

/-- The powers `1, 1/2, 1/4, …` have the sum `2`. -/
theorem halves : HasSum (fun n : ℕ => (2 : ℝ) ^ (-(n : ℤ))) 2 := by
  refine hasSum_geometric_two.congr_fun fun n => ?_
  simp

/-- The powers `1/2, 1/4, …` have the sum `1`. -/
theorem halves_from_one : HasSum (fun n : ℕ => (2 : ℝ) ^ (-((n : ℤ) + 1))) 1 := by
  have h := halves.mul_left (1 / 2 : ℝ)
  norm_num at h
  refine h.congr_fun fun n => ?_
  rw [neg_add, zpow_add₀ two_ne_zero]
  norm_num
  ring

/-- The powers `1, 1/3, 1/9, …` have the sum `3/2`. -/
theorem thirds : HasSum (fun n : ℕ => 1 / (3 : ℝ) ^ n) (3 / 2) := by
  have h := hasSum_geometric_of_lt_one (r := (1 / 3 : ℝ)) (by norm_num) (by norm_num)
  norm_num at h
  simpa using h

/-- Products of the terms of two families of numbers `≥ 0` have the product of the sums as sum. -/
theorem product {f g : ℕ → ℝ} {s t : ℝ} (hf : ∀ n, 0 ≤ f n) (hg : ∀ n, 0 ≤ g n) (h : HasSum f s)
    (h' : HasSum g t) : HasSum (fun p : ℕ × ℕ => f p.1 * g p.2) (s * t) :=
  h.mul h' (h.summable.mul_of_nonneg h'.summable hf hg)

/-- The last family of the first drill: `2, -2, 1` at `t = 0, 1, 2`, and `0` elsewhere. -/
noncomputable def x (t : ℝ) : ℝ := if t = 0 then 2 else if t = 1 then -2 else if t = 2 then 1 else 0

/-- `…/find-the-sum`: the unordered sums are `3`, `4`, `3` and `1`, and no other number is one. Also
the steps of the explanation: the parts of the first family have the sums `1`, `1` and `1`, for fixed
`n` the second gives `2 · 2⁻ⁿ`, for fixed `b` the third gives `2 · 3⁻ᵇ`, and every finite set that
contains `0, 1, 2` has the sum `1` in the last. -/
theorem find_the_sum :
    (∀ s, IsUnorderedSum (fun n : ℤ => (2 : ℝ) ^ (-|n|)) s ↔ s = 3) ∧
    (∀ s, IsUnorderedSum (fun p : ℕ × ℕ => (2 : ℝ) ^ (-(p.1 : ℤ) - p.2)) s ↔ s = 4) ∧
    (∀ s, IsUnorderedSum (fun p : ℕ × ℕ => 1 / ((2 : ℝ) ^ p.1 * 3 ^ p.2)) s ↔ s = 3) ∧
    (∀ s, IsUnorderedSum x s ↔ s = 1) ∧
    ((2 : ℝ) ^ (-|(0 : ℤ)|) = 1 ∧
      IsUnorderedSum (fun n : ℕ => (2 : ℝ) ^ (-|(n : ℤ) + 1|)) 1 ∧
      IsUnorderedSum (fun n : ℕ => (2 : ℝ) ^ (-|-((n : ℤ) + 1)|)) 1) ∧
    (∀ n : ℕ, IsUnorderedSum (fun m : ℕ => (2 : ℝ) ^ (-(m : ℤ) - n)) (2 * 2 ^ (-(n : ℤ)))) ∧
    (∀ b : ℕ, IsUnorderedSum (fun a : ℕ => 1 / ((2 : ℝ) ^ a * 3 ^ b)) (2 * (1 / 3 ^ b))) ∧
    ∀ F : Finset ℝ, {0, 1, 2} ⊆ F → ∑ t ∈ F, x t = 1 := by
  have only : ∀ {ι : Type} {a : ι → ℝ} {c : ℝ}, HasSum a c → ∀ s, IsUnorderedSum a s ↔ s = c :=
    fun h s => ⟨fun hs => ((iff_hasSum _ _).1 hs).unique h, fun e => (iff_hasSum _ _).2 (e ▸ h)⟩
  have pos : ∀ n : ℕ, |(n : ℤ) + 1| = n + 1 := fun n => abs_of_nonneg (by positivity)
  have hx : ∀ F : Finset ℝ, {0, 1, 2} ⊆ F → ∑ t ∈ F, x t = 1 := by
    intro F hF
    rw [← Finset.sum_subset hF fun t _ ht => ?_]
    · rw [Finset.sum_insert (by norm_num), Finset.sum_insert (by norm_num), Finset.sum_singleton]
      norm_num [x]
    · simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at ht
      simp [x, ht.1, ht.2.1, ht.2.2]
  refine ⟨only ?_, only ?_, only ?_, only ?_, ⟨by simp, ?_, ?_⟩, fun n => ?_, fun b => ?_, hx⟩
  · have h := HasSum.of_nat_of_neg_add_one (f := fun n : ℤ => (2 : ℝ) ^ (-|n|)) (m := 2) (m' := 1)
      (by simpa only [Nat.abs_cast] using halves)
      (by simpa only [abs_neg, pos] using halves_from_one)
    norm_num at h
    simpa using h
  · have h := product (fun n => by positivity) (fun n => by positivity) halves halves
    norm_num at h
    refine h.congr_fun fun p => ?_
    rw [sub_eq_add_neg, zpow_add₀ two_ne_zero]
    simp
  · have h2 : HasSum (fun n : ℕ => 1 / (2 : ℝ) ^ n) 2 := by simpa using hasSum_geometric_two
    have h := product (fun n => by positivity) (fun n => by positivity) h2 thirds
    norm_num at h
    refine h.congr_fun fun p => ?_
    simp [mul_comm]
  · exact (iff_hasSum _ _).1 fun ε hε => ⟨{0, 1, 2}, fun F hF => by simpa [hx F hF] using hε⟩
  · simpa only [iff_hasSum, pos] using halves_from_one
  · simpa only [iff_hasSum, abs_neg, pos] using halves_from_one
  · rw [iff_hasSum]
    refine (halves.mul_right _).congr_fun fun m => ?_
    rw [sub_eq_add_neg, zpow_add₀ two_ne_zero]
  · rw [iff_hasSum]
    have h2 : HasSum (fun n : ℕ => 1 / (2 : ℝ) ^ n) 2 := by simpa using hasSum_geometric_two
    refine (h2.mul_right _).congr_fun fun a => ?_
    rw [one_div_mul_one_div]

/-! ### Which families have a sum -/

/-- The sums of the numbers `1/n` are not bounded. -/
theorem harmonic : ¬ Summable fun n : ℕ => 1 / ((n : ℝ) + 2) := by
  intro h
  exact Real.not_summable_one_div_natCast
    ((summable_nat_add_iff 2).1 (by simpa using h))

/-- `1/(m+k)²` for all pairs of positive whole numbers: no sum. The pairs with `m + k = n` are taken
together. -/
theorem no_sum_of_pairs : ¬ Summable fun p : ℕ+ × ℕ+ => 1 / ((p.1 : ℝ) + p.2) ^ 2 := by
  intro h
  have h1 : Summable fun p : ℕ × ℕ => 1 / ((p.1 : ℝ) + p.2 + 2) ^ 2 := by
    refine ((Equiv.pnatEquivNat.symm.prodCongr Equiv.pnatEquivNat.symm).summable_iff.2 h).congr
      fun p => ?_
    simp only [Function.comp_apply, Equiv.prodCongr_apply, Prod.map_fst, Prod.map_snd,
      Equiv.pnatEquivNat_symm_apply, Nat.succPNat_coe, Nat.succ_eq_add_one]
    push_cast
    ring
  have h2 := (Finset.HasAntidiagonal.sigmaAntidiagonalEquivProd.summable_iff.2 h1).sigma
  refine harmonic ((h2.mul_left 2).of_nonneg_of_le (fun n => by positivity) fun n => ?_)
  have e : ∑' q : Finset.HasAntidiagonal.antidiagonal n, (fun p : ℕ × ℕ => 1 / ((p.1 : ℝ) + p.2 + 2) ^ 2) q =
      (n + 1) * (1 / ((n : ℝ) + 2) ^ 2) := by
    rw [Finset.tsum_subtype (Finset.HasAntidiagonal.antidiagonal n) fun p : ℕ × ℕ => 1 / ((p.1 : ℝ) + p.2 + 2) ^ 2,
      Finset.sum_congr rfl fun p hp => by
        rw [show (p.1 : ℝ) + p.2 = n by exact_mod_cast Finset.HasAntidiagonal.mem_antidiagonal.1 hp]]
    simp
  change 1 / ((n : ℝ) + 2) ≤ 2 * ∑' q : Finset.HasAntidiagonal.antidiagonal n,
    (fun p : ℕ × ℕ => 1 / ((p.1 : ℝ) + p.2 + 2) ^ 2) q
  rw [e, div_le_iff₀ (by positivity)]
  have hn : (0 : ℝ) < n + 2 := by positivity
  have h3 : 2 * ((n + 1) * (1 / ((n : ℝ) + 2) ^ 2)) * (n + 2) = 2 * (n + 1) / (n + 2) := by
    field_simp
  rw [h3, le_div_iff₀ hn]
  linarith [n.cast_nonneg (α := ℝ)]

/-- `…/which-have-a-sum`: the second and the fourth family have an unordered sum, the first, the third
and the fifth have none. Also the reasons: the test with the absolute values, the first series converges
in its usual order, its terms with even `n` alone have unbounded sums, infinitely many numbers of the
third family are at least `1/2`, the absolute values of the fourth have the sum `4`, there are `n - 1`
pairs with `m + k = n`, and `(n - 1)/n²` is at least `1/(2n)`. -/
theorem which_have_a_sum :
    ((¬ ∃ s, IsUnorderedSum (fun n : ℕ+ => (-1 : ℝ) ^ (n : ℕ) / (n : ℕ)) s) ∧
      (∃ s, IsUnorderedSum (fun n : ℕ+ => (-1 : ℝ) ^ (n : ℕ) / (n : ℕ) ^ 2) s) ∧
      (¬ ∃ s, IsUnorderedSum (fun t : {t : ℝ // 0 ≤ t} => (2 : ℝ) ^ (-(t : ℝ))) s) ∧
      (∃ s, IsUnorderedSum (fun p : ℕ × ℕ => (-1 : ℝ) ^ (p.1 + p.2) * 2 ^ (-(p.1 : ℤ) - p.2)) s) ∧
      ¬ ∃ s, IsUnorderedSum (fun p : ℕ+ × ℕ+ => 1 / ((p.1 : ℝ) + p.2) ^ 2) s) ∧
    (∀ (ι : Type*) (a : ι → ℝ), (∃ s, IsUnorderedSum a s) ↔ BoundedSums fun i => |a i|) ∧
    (∃ s, IsSeriesSum (fun n : ℕ+ => (-1 : ℝ) ^ (n : ℕ) / (n : ℕ)) s) ∧
    (¬ BoundedSums fun k : ℕ+ => (-1 : ℝ) ^ (2 * (k : ℕ)) / (2 * (k : ℕ))) ∧
    {t : {t : ℝ // 0 ≤ t} | (1 / 2 : ℝ) ≤ 2 ^ (-(t : ℝ))}.Infinite ∧
    IsUnorderedSum (fun p : ℕ × ℕ => |(-1 : ℝ) ^ (p.1 + p.2) * 2 ^ (-(p.1 : ℤ) - p.2)|) 4 ∧
    (∀ n : ℕ, 2 ≤ n → {p : ℕ+ × ℕ+ | (p.1 : ℕ) + p.2 = n}.ncard = n - 1 ∧
      1 / (2 * (n : ℝ)) ≤ ((n : ℝ) - 1) / n ^ 2) := by
  have sgn : ∀ n : ℕ+, (-1 : ℝ) ^ (n : ℕ) / (n : ℕ) = -((-1 : ℝ) ^ ((n : ℕ) + 1) / (n : ℕ)) := by
    intro n
    rw [pow_succ]
    ring
  have abs4 : ∀ p : ℕ × ℕ, |(-1 : ℝ) ^ (p.1 + p.2) * 2 ^ (-(p.1 : ℤ) - p.2)| =
      2 ^ (-(p.1 : ℤ) - p.2) := by
    intro p
    rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, abs_of_pos (by positivity)]
  have h4 : IsUnorderedSum (fun p : ℕ × ℕ => |(-1 : ℝ) ^ (p.1 + p.2) * 2 ^ (-(p.1 : ℤ) - p.2)|)
      4 := by
    simp only [abs4]
    exact (find_the_sum.2.1 4).2 rfl
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, fun ι a => sum_iff a, ?_, ?_, ?_, h4, fun n hn => ⟨?_, ?_⟩⟩
  · rintro ⟨s, hs⟩
    refine alternating_no_sum ⟨-s, ?_⟩
    rw [iff_hasSum] at hs ⊢
    simpa only [sgn, neg_neg] using hs.neg
  · have h : Summable fun n : ℕ+ => (-1 : ℝ) ^ (n : ℕ) / (n : ℕ) ^ 2 := by
      refine Summable.of_norm ?_
      simp only [norm_div, norm_pow, norm_neg, norm_one, one_pow, RCLike.norm_natCast]
      exact (Real.summable_one_div_nat_pow.2 one_lt_two).comp_injective PNat.coe_injective
    exact ⟨_, (iff_hasSum _ _).2 h.hasSum⟩
  · intro h
    have h1 := countable_support h
    have h2 : {t : {t : ℝ // 0 ≤ t} | (2 : ℝ) ^ (-(t : ℝ)) ≠ 0} = univ :=
      eq_univ_of_forall fun t => (Real.rpow_pos_of_pos two_pos _).ne'
    rw [h2, countable_univ_iff] at h1
    refine absurd (Cardinal.mk_le_aleph0_iff.2 h1) (not_le.2 ?_)
    exact Cardinal.aleph0_lt_continuum.trans_eq (Cardinal.mk_Ici_real 0).symm
  · exact (sum_iff _).2 (by simpa only [abs_abs] using (sum_iff _).1 ⟨4, h4⟩)
  · rintro ⟨s, hs⟩
    exact no_sum_of_pairs ((iff_hasSum _ _).1 hs).summable
  · obtain ⟨s, -, -, hs⟩ := alternating
    refine ⟨-s, (hs.neg).congr fun n => ?_⟩
    simp only [partialSum, sgn, Finset.sum_neg_distrib]
    rfl
  · rintro ⟨M, hM⟩
    refine alternating_no_sum ((sum_iff _).2 ⟨2 * M, fun E => ?_⟩)
    have h := mul_le_mul_of_nonneg_left (hM E) zero_le_two
    rw [Finset.mul_sum] at h
    refine le_of_eq_of_le (Finset.sum_congr rfl fun k _ => ?_) h
    change |(-1 : ℝ) ^ ((k : ℕ) + 1) / (k : ℕ)| = _
    rw [abs_div, abs_pow, abs_neg, abs_one, one_pow, pow_mul, neg_one_sq, one_pow, Nat.abs_cast]
    field_simp
  · refine infinite_of_injective_forall_mem (f := fun n : ℕ =>
      (⟨1 / ((n : ℝ) + 1), by positivity⟩ : {t : ℝ // 0 ≤ t})) (fun m n h => ?_) fun n => ?_
    · have h := congrArg Subtype.val h
      simp only [one_div, inv_inj, add_left_inj, Nat.cast_inj] at h
      exact h
    · change (1 / 2 : ℝ) ≤ 2 ^ (-(1 / ((n : ℝ) + 1)))
      rw [show (1 / 2 : ℝ) = 2 ^ (-1 : ℝ) by rw [Real.rpow_neg_one]; norm_num]
      refine Real.rpow_le_rpow_of_exponent_le one_le_two (neg_le_neg ?_)
      rw [div_le_one (by positivity)]
      linarith [n.cast_nonneg (α := ℝ)]
  · have e : {p : ℕ+ × ℕ+ | (p.1 : ℕ) + p.2 = n} =
        ((Finset.range (n - 1)).attach.image fun i => ((⟨i.1 + 1, by omega⟩ : ℕ+),
          (⟨n - 1 - i.1, by have := Finset.mem_range.1 i.2; omega⟩ : ℕ+)) : Finset (ℕ+ × ℕ+)) := by
      ext ⟨p, q⟩
      have hp := p.pos
      have hq := q.pos
      rw [Finset.mem_coe, Finset.mem_image]
      constructor
      · intro h
        have h : (p : ℕ) + q = n := h
        exact ⟨⟨p - 1, Finset.mem_range.2 (by omega)⟩, Finset.mem_attach _ _,
          Prod.ext (PNat.eq (show (p : ℕ) - 1 + 1 = p by omega))
            (PNat.eq (show n - 1 - ((p : ℕ) - 1) = q by omega))⟩
      · rintro ⟨⟨i, hi⟩, -, h⟩
        have h1 : i + 1 = (p : ℕ) := congrArg PNat.val (congrArg Prod.fst h)
        have h2 : n - 1 - i = (q : ℕ) := congrArg PNat.val (congrArg Prod.snd h)
        have := Finset.mem_range.1 hi
        change (p : ℕ) + q = n
        omega
    rw [e, ncard_coe_finset, Finset.card_image_of_injective, Finset.card_attach, Finset.card_range]
    intro i j h
    have := congrArg PNat.val (congrArg Prod.fst h)
    simp only [PNat.mk_coe, Nat.add_right_cancel_iff] at this
    exact Subtype.ext this
  · have h2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith

/-! ### Later partitions -/

/-- The cutting points `0, 1/2, 1` with the tags `1/4, 3/4`. -/
noncomputable def given : Tagged 0 1 where
  n := 2
  x k := match k with | 0 => 0 | 1 => 1 / 2 | _ => 1
  first := rfl
  last := rfl
  step k hk := by interval_cases k <;> norm_num
  t k := match k with | 0 => 1 / 4 | _ => 3 / 4
  tag k hk := by interval_cases k <;> norm_num

/-- The cutting points `0, 1/2, 1` with the tags `1/2, 1/2`. -/
noncomputable def first : Tagged 0 1 where
  n := 2
  x k := match k with | 0 => 0 | 1 => 1 / 2 | _ => 1
  first := rfl
  last := rfl
  step k hk := by interval_cases k <;> norm_num
  t _ := 1 / 2
  tag k hk := by interval_cases k <;> norm_num

/-- The cutting points `0, 1` with the tag `1/2`. -/
noncomputable def second : Tagged 0 1 where
  n := 1
  x k := match k with | 0 => 0 | _ => 1
  first := rfl
  last := rfl
  step k hk := by interval_cases k; norm_num
  t _ := 1 / 2
  tag k hk := by interval_cases k; norm_num

/-- The cutting points `0, 1/4, 1/2, 1` with the tags `0, 1/2, 3/4`. -/
noncomputable def third : Tagged 0 1 where
  n := 3
  x k := match k with | 0 => 0 | 1 => 1 / 4 | 2 => 1 / 2 | _ => 1
  first := rfl
  last := rfl
  step k hk := by interval_cases k <;> norm_num
  t k := match k with | 0 => 0 | 1 => 1 / 2 | _ => 3 / 4
  tag k hk := by interval_cases k <;> norm_num

/-- The cutting points `0, 1/2, 3/4, 1` with the tags `1/4, 3/4, 3/4`. -/
noncomputable def fourth : Tagged 0 1 where
  n := 3
  x k := match k with | 0 => 0 | 1 => 1 / 2 | 2 => 3 / 4 | _ => 1
  first := rfl
  last := rfl
  step k hk := by interval_cases k <;> norm_num
  t k := match k with | 0 => 1 / 4 | _ => 3 / 4
  tag k hk := by interval_cases k <;> norm_num

/-- The cutting points `0, 1/3, 2/3, 1` with the tags `1/4, 1/3, 3/4`. -/
noncomputable def fifth : Tagged 0 1 where
  n := 3
  x k := match k with | 0 => 0 | 1 => 1 / 3 | 2 => 2 / 3 | _ => 1
  first := rfl
  last := rfl
  step k hk := by interval_cases k <;> norm_num
  t k := match k with | 0 => 1 / 4 | 1 => 1 / 3 | _ => 3 / 4
  tag k hk := by interval_cases k <;> norm_num

/-- The points of a partition, listed. -/
theorem points_eq (T : Tagged 0 1) : T.points = T.x '' {k | k ≤ T.n} := by
  ext y
  simp [Partition.points]

theorem points_two (T : Tagged 0 1) (h : T.n = 2) : T.points = {T.x 0, T.x 1, T.x 2} := by
  rw [points_eq, h, show {k | k ≤ 2} = ({0, 1, 2} : Set ℕ) by ext k; simp; omega]
  simp [image_insert_eq]

theorem points_three (T : Tagged 0 1) (h : T.n = 3) :
    T.points = {T.x 0, T.x 1, T.x 2, T.x 3} := by
  rw [points_eq, h, show {k | k ≤ 3} = ({0, 1, 2, 3} : Set ℕ) by ext k; simp; omega]
  simp [image_insert_eq]

/-- `…/which-cuts-are-later`: the first, the third and the fourth are later than the given tagged
partition, the second and the fifth are not. The cutting points are those of the question. In the
second, `1/2` is a tag and not a cutting point, in the fifth it is neither. Later depends on the
cutting points alone. -/
theorem which_cuts_are_later :
    (given ≤ first ∧ ¬ given ≤ second ∧ given ≤ third ∧ given ≤ fourth ∧ ¬ given ≤ fifth) ∧
    (given.points = {0, 1 / 2, 1} ∧ first.points = {0, 1 / 2, 1} ∧ second.points = {0, 1} ∧
      third.points = {0, 1 / 4, 1 / 2, 1} ∧ fourth.points = {0, 1 / 2, 3 / 4, 1} ∧
      fifth.points = {0, 1 / 3, 2 / 3, 1}) ∧
    (second.t 0 = 1 / 2 ∧ (1 / 2 : ℝ) ∉ second.points) ∧
    ((∀ k < fifth.n, fifth.t k ≠ 1 / 2) ∧ (1 / 2 : ℝ) ∉ fifth.points) ∧
    ∀ T T' : Tagged 0 1, T ≤ T' ↔ T.points ⊆ T'.points := by
  have e0 : given.points = {0, 1 / 2, 1} := points_two given rfl
  have e1 : first.points = {0, 1 / 2, 1} := points_two first rfl
  have e2 : second.points = {0, 1} := by
    rw [points_eq, show {k | k ≤ second.n} = ({0, 1} : Set ℕ) by
      ext k; change k ≤ 1 ↔ _; simp; omega]
    simp [image_insert_eq, second]
  have e3 : third.points = {0, 1 / 4, 1 / 2, 1} := points_three third rfl
  have e4 : fourth.points = {0, 1 / 2, 3 / 4, 1} := points_three fourth rfl
  have e5 : fifth.points = {0, 1 / 3, 2 / 3, 1} := points_three fifth rfl
  have n2 : (1 / 2 : ℝ) ∉ second.points := by rw [e2]; norm_num
  have n5 : (1 / 2 : ℝ) ∉ fifth.points := by rw [e5]; norm_num
  have h0 : (1 / 2 : ℝ) ∈ given.points := by rw [e0]; simp
  refine ⟨⟨?_, fun h => n2 (h h0), ?_, ?_, fun h => n5 (h h0)⟩, ⟨e0, e1, e2, e3, e4, e5⟩,
    ⟨rfl, n2⟩, ⟨fun k hk => ?_, n5⟩, le_iff⟩
  · rw [le_iff, e0, e1]
  · rw [le_iff, e0, e3]
    intro y
    simp only [mem_insert_iff, mem_singleton_iff]
    tauto
  · rw [le_iff, e0, e4]
    intro y
    simp only [mem_insert_iff, mem_singleton_iff]
    tauto
  · change k < 3 at hk
    interval_cases k <;> norm_num [fifth]

end Arche.Drills.Items.NoFirstTerm
