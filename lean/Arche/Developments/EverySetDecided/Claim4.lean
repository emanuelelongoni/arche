import Arche.Developments.EverySetDecided.Claim3
import Arche.Developments.ManyEarlyStages.Claim4
import Mathlib.Analysis.Real.OfDigits

set_option autoImplicit false

namespace Arche.Developments.EverySetDecided.Claim4

/-!
Certificate for the claim `m4` of `dev.top.filters.compact-tests.every-set-decided`, stated in "And
without ultrafilters?" with its pause.

The notions for filters are explained in `Claim1`. For nets: `Stages I` says that `I` is not empty and
that any two stages have a common later one; `Converges η x` says that for each open set around `x`
the net is in it from some stage on; `Subnet η ν` says that `ν` is `η` after a nondecreasing map of
the stages that passes every stage; `Cluster η x` says that for each open set `U` around `x` and each
stage `i` there is a stage `j ≥ i` with `η j ∈ U`.

A picture is a function `ℝ → Bool` (`true` is on), and the pictures have the product topology.
-/

open Set Arche.FilterNet
open Arche.Lessons.First.W4Topology.FilterBases
open Arche.Lessons.First.W4Topology.Nets (Converges)
open Arche.Lessons.First.W4Topology.FiltersSuffice (hausdorff_unique initial_iff)
open Arche.Lessons.First.W4Topology.InitialFinal (product_initial)
open Arche.Lessons.First.W4Topology.Ultrafilters (IsUltra)
open Arche.Lessons.First.W4Topology.CompactByNets
open Arche.Developments.CloseEnough.Claim1 (HasLimit)
open Arche.Developments.ManyEarlyStages.Claim3 (Cluster cluster_iff)
open Arche.Developments.ManyEarlyStages.Claim1 (stages_pnat)
open Arche.Developments.ManyEarlyStages.Claim4 (lamp)

universe u v w

/-- `x` is a cluster point of a filter: each open set around `x` meets each set of the filter. -/
def FilterClusterPoint {X : Type u} [TopologicalSpace X] (𝓕 : Set (Set X)) (x : X) : Prop :=
  ∀ U, IsOpen U → x ∈ U → ∀ A ∈ 𝓕, (U ∩ A).Nonempty

theorem filterClusterPoint_iff {X : Type u} [TopologicalSpace X] (𝓕 : Set (Set X)) (x : X) :
    FilterCluster 𝓕 x ↔ FilterClusterPoint 𝓕 x := by
  constructor
  · exact fun h U hU hx => h U ⟨U, hU, hx, Subset.rfl⟩
  · rintro h N ⟨U, hU, hx, hUN⟩ A hA
    exact (h U hU hx A hA).mono (inter_subset_inter_left A hUN)

/-! ### Binary digits -/

open Classical in
/-- The `n`-th binary digit of `t` for `0 ≤ t < 1`, and `0` for all other `t`: the parity of the
largest whole number that is not greater than `2^n t`. -/
noncomputable def digit (n : ℕ+) (t : ℝ) : Bool :=
  decide ((0 ≤ t ∧ t < 1) ∧ ⌊(2 : ℝ) ^ (n : ℕ) * t⌋₊ % 2 = 1)

/-- `t` is the sum of the `2⁻ⁿ` for the places `n` at which `d` is `1`. -/
def Expands (d : ℕ+ → Bool) (t : ℝ) : Prop :=
  HasSum (fun n : ℕ+ => if d n then (1 / 2 : ℝ) ^ (n : ℕ) else 0) t

theorem expands_iff (d : ℕ+ → Bool) (t : ℝ) : Expands d t ↔
    HasSum (fun i : ℕ => if d i.succPNat then (1 / 2 : ℝ) ^ (i + 1) else 0) t :=
  (Equiv.pnatEquivNat.symm.hasSum_iff (f := fun n : ℕ+ => if d n then (1 / 2 : ℝ) ^ (n : ℕ) else 0)
    ).symm

/-- If `d` is not finally `1`, and `t` is the number with the digits `d`, then `0 ≤ t < 1` and `d`
gives the digits of `t`. -/
theorem digit_of_expands {d : ℕ+ → Bool} (hd : ∀ N, ∃ n ≥ N, d n = false) {t : ℝ}
    (h : Expands d t) : (0 ≤ t ∧ t < 1) ∧ ∀ n, digit n t = d n := by
  rw [expands_iff] at h
  set b : ℕ → ℝ := fun i => if d i.succPNat then (1 / 2 : ℝ) ^ (i + 1) else 0 with hb
  let s : ℕ → ℝ := fun n => ∑ i ∈ Finset.range n, b i
  have hs (n : ℕ) : s (n + 1) = s n + b n := Finset.sum_range_succ b n
  have pos (n : ℕ) : (0 : ℝ) < (1 / 2) ^ n := by positivity
  have half (n : ℕ) : (1 / 2 : ℝ) ^ (n + 1) = (1 / 2) ^ n / 2 := by ring
  have b0 (n : ℕ) : 0 ≤ b n := by
    simp only [hb]
    split_ifs
    · exact (pos _).le
    · exact le_rfl
  have b1 (n : ℕ) : b n ≤ (1 / 2) ^ (n + 1) := by
    simp only [hb]
    split_ifs
    · exact le_rfl
    · exact (pos _).le
  -- `s n ≤ t < s n + 2⁻ⁿ`
  have low (n : ℕ) : s n ≤ t := sum_le_hasSum _ (fun i _ => b0 i) h
  have anti : Antitone fun n => s n + (1 / 2 : ℝ) ^ n := antitone_nat_of_succ_le fun n => by
    rw [hs]
    linarith [b1 n, half n]
  have lim : Filter.Tendsto (fun n => s n + (1 / 2 : ℝ) ^ n) Filter.atTop (nhds t) := by
    simpa using h.tendsto_sum_nat.add
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num))
  have high (n : ℕ) : t < s n + (1 / 2) ^ n := by
    obtain ⟨m, hm, h0⟩ := hd n.succPNat
    obtain ⟨k, rfl⟩ : ∃ k : ℕ, m = k.succPNat := ⟨m.natPred, (PNat.succPNat_natPred m).symm⟩
    have hk : n ≤ k := Nat.succPNat_le_succPNat.1 hm
    have e : b k = 0 := by simp [hb, h0]
    have h1 := anti.le_of_tendsto lim (k + 1)
    have h2 := anti hk
    simp only at h1 h2
    rw [hs, e, half] at h1
    linarith [pos k]
  have h01 : 0 ≤ t ∧ t < 1 := by
    have h1 := low 0
    have h2 := high 0
    simp only [s, Finset.range_zero, Finset.sum_empty, pow_zero, zero_add] at h1 h2
    exact ⟨h1, h2⟩
  -- `2ⁿ s n` is a whole number
  have whole (n : ℕ) : ∃ m : ℕ, (2 : ℝ) ^ n * s n = m := by
    induction n with
    | zero => exact ⟨0, by simp [s]⟩
    | succ n ih =>
      obtain ⟨m, hm⟩ := ih
      refine ⟨2 * m + if d n.succPNat then 1 else 0, ?_⟩
      have e : (2 : ℝ) ^ (n + 1) * (1 / 2) ^ (n + 1) = 1 := by rw [← mul_pow]; norm_num
      rw [hs, mul_add, pow_succ', mul_assoc, hm, ← pow_succ']
      by_cases hn : d n.succPNat = true
      · simp only [hb, hn, ite_true, e]
        push_cast
        ring
      · simp [hb, hn]
  refine ⟨h01, fun n => ?_⟩
  obtain ⟨n, rfl⟩ : ∃ k : ℕ, n = k.succPNat := ⟨n.natPred, (PNat.succPNat_natPred n).symm⟩
  obtain ⟨m, hm⟩ := whole n
  have p2 : (0 : ℝ) < 2 ^ (n + 1) := by positivity
  have e : (2 : ℝ) ^ (n + 1) * (1 / 2) ^ (n + 1) = 1 := by rw [← mul_pow]; norm_num
  have fl : ⌊(2 : ℝ) ^ (n + 1) * t⌋₊ = 2 * m + if d n.succPNat then 1 else 0 := by
    have key : (2 : ℝ) ^ (n + 1) * s (n + 1) = 2 * m + if d n.succPNat then 1 else 0 := by
      rw [hs, mul_add, pow_succ', mul_assoc, hm, ← pow_succ']
      by_cases hn : d n.succPNat = true
      · simp only [hb, hn, ite_true, e]
      · simp [hb, hn]
    have h1 := mul_le_mul_of_nonneg_left (low (n + 1)) p2.le
    have h2 := mul_lt_mul_of_pos_left (high (n + 1)) p2
    rw [mul_add, e] at h2
    rw [key] at h1 h2
    rw [Nat.floor_eq_iff (mul_nonneg p2.le h01.1)]
    push_cast
    exact ⟨h1, h2⟩
  rw [digit, Nat.succPNat_coe, Nat.succ_eq_add_one, fl]
  cases hn : d n.succPNat <;> simp [h01, Nat.add_mod]

/-- Every `t` with `0 ≤ t < 1` is the number with its digits. -/
theorem expands_digit {t : ℝ} (ht : 0 ≤ t ∧ t < 1) : Expands (fun n => digit n t) t := by
  rw [expands_iff]
  have h := Real.hasSum_ofDigitsTerm_digits t (b := 2) (by norm_num) ⟨ht.1, ht.2⟩
  refine (congrArg (HasSum · t) (funext fun i => ?_)).mp h
  have hn : (0 : ℕ) < 2 := by norm_num
  rw [Real.ofDigitsTerm, Real.digits, Fin.val_ofNat, digit, Nat.succPNat_coe, Nat.succ_eq_add_one,
    mul_comm t]
  push_cast
  rcases Nat.mod_two_eq_zero_or_one ⌊(2 : ℝ) ^ (i + 1) * t⌋₊ with h2 | h2 <;> simp [h2, ht]

/-- The digits of `t` are not finally `1`. -/
theorem digit_not_ones {t : ℝ} (ht : 0 ≤ t ∧ t < 1) (N : ℕ+) : ∃ n ≥ N, digit n t = false := by
  by_contra! hno
  -- the fractional part `r n` of `2ⁿ t`
  let r : ℕ → ℝ := fun n => 2 ^ n * t - ⌊(2 : ℝ) ^ n * t⌋₊
  have r1 (n : ℕ) : 0 < 1 - r n := by
    have := Nat.lt_floor_add_one ((2 : ℝ) ^ n * t)
    simp only [r]
    linarith
  have r0 (n : ℕ) : 1 - r n ≤ 1 := by
    have := Nat.floor_le (mul_nonneg (by positivity : (0 : ℝ) ≤ 2 ^ n) ht.1)
    simp only [r]
    linarith
  have step (n : ℕ) (hn : (N : ℕ) ≤ n) : 1 - r (n + 1) = 2 * (1 - r n) := by
    have h1 : ⌊(2 : ℝ) ^ (n + 1) * t⌋₊ % 2 = 1 := by
      have h2 := hno n.succPNat (PNat.coe_le_coe _ _ |>.1 (hn.trans (Nat.le_succ n)))
      simpa [digit, ht] using h2
    have h3 : ⌊(2 : ℝ) ^ (n + 1) * t⌋₊ / 2 = ⌊(2 : ℝ) ^ n * t⌋₊ := by
      rw [← Nat.floor_div_natCast]
      congr 1
      push_cast
      ring
    have h4 : ⌊(2 : ℝ) ^ (n + 1) * t⌋₊ = 2 * ⌊(2 : ℝ) ^ n * t⌋₊ + 1 := by omega
    simp only [r]
    rw [h4]
    push_cast
    ring
  have grow (k : ℕ) : 1 - r (N + k) = 2 ^ k * (1 - r N) := by
    induction k with
    | zero => simp
    | succ k ih => rw [← add_assoc, step _ (Nat.le_add_right _ _), ih, pow_succ']; ring
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt (1 / (1 - r N)) (by norm_num : (1 : ℝ) < 2)
  have h1 := (div_lt_iff₀ (r1 N)).1 hk
  linarith [r0 (N + k), grow k]

/-- Against each choice of places there is a lamp: it is on, off, on, off, … in the chosen pictures,
and off in all others. -/
theorem lamp_against {φ : ℕ+ → ℕ+} (hφ : StrictMono φ) : ∃ t : ℝ, (0 ≤ t ∧ t < 1) ∧
    ∀ n, digit n t = true ↔ ∃ k : ℕ+, Odd (k : ℕ) ∧ φ k = n := by
  classical
  let d : ℕ+ → Bool := fun n => decide (∃ k : ℕ+, Odd (k : ℕ) ∧ φ k = n)
  have hsum : Summable fun n : ℕ+ => if d n then (1 / 2 : ℝ) ^ (n : ℕ) else 0 := by
    refine Summable.of_nonneg_of_le (fun n => ?_) (fun n => ?_)
      ((summable_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)).comp_injective
        PNat.coe_injective)
    · split_ifs <;> positivity
    · simp only [Function.comp_apply]
      split_ifs
      · exact le_rfl
      · positivity
  obtain ⟨t, ht⟩ := hsum
  have hd : ∀ N, ∃ n ≥ N, d n = false := fun N => by
    refine ⟨φ (2 * N), le_trans ?_ hφ.le_apply, decide_eq_false ?_⟩
    · rw [← PNat.coe_le_coe, PNat.mul_coe, PNat.val_ofNat]
      omega
    · rintro ⟨k, hk, e⟩
      rw [hφ.injective e, PNat.mul_coe, PNat.val_ofNat] at hk
      exact Nat.not_even_iff_odd.2 hk (even_two_mul _)
  obtain ⟨h01, h⟩ := digit_of_expands hd ht
  exact ⟨t, h01, fun n => by rw [h n]; exact decide_eq_true_iff⟩

/-- So no choice of places gives a convergent sequence of pictures. -/
theorem no_subsequence {φ : ℕ+ → ℕ+} (hφ : StrictMono φ) :
    ¬ ∃ x, Converges ((fun n => digit n) ∘ φ) x := by
  rintro ⟨x, h⟩
  obtain ⟨t, _, ht⟩ := lamp_against hφ
  obtain ⟨i, hi⟩ := lamp h t
  have h0 := hi (2 * i) (PNat.coe_le_coe _ _ |>.1 (by
    simp only [PNat.mul_coe, PNat.val_ofNat]; omega))
  have h1 := hi (2 * i + 1) (PNat.coe_le_coe _ _ |>.1 (by
    simp only [PNat.add_coe, PNat.mul_coe, PNat.val_ofNat]; omega))
  simp only [Function.comp_apply] at h0 h1
  have on : digit (φ (2 * i + 1)) t = true := (ht _).2 ⟨_, ⟨i, by simp⟩, rfl⟩
  rw [h1, ← h0] at on
  obtain ⟨k, hk, e⟩ := (ht _).1 on
  rw [hφ.injective e, PNat.mul_coe, PNat.val_ofNat] at hk
  exact Nat.not_even_iff_odd.2 hk (even_two_mul _)

open Classical in
/-- The limit along an ultrafilter, lamp by lamp. -/
theorem limit_along {𝓤 : Set (Set ℕ+)} (hU : IsUltra 𝓤) (x : ℝ → Bool) :
    HasLimit (fun n => digit n) 𝓤 x ↔ x = fun t => decide ({n | digit n t = true} ∈ 𝓤) := by
  have hL := hU.image fun n => digit n
  have h : HasLimit (fun n => digit n) 𝓤 fun t => decide ({n | digit n t = true} ∈ 𝓤) := by
    refine (initial_iff (product_initial fun _ : ℝ => Bool) hL.proper.1 _).2 fun t V _ hV => ?_
    change {n | digit n t ∈ V} ∈ 𝓤
    by_cases ht : {n | digit n t = true} ∈ 𝓤
    · rw [decide_eq_true ht] at hV
      exact hU.larger _ ht _ fun n (hn : digit n t = true) => by
        change digit n t ∈ V
        rwa [hn]
    · rw [decide_eq_false ht] at hV
      refine hU.larger _ ((hU.compl_mem_iff _).2 ht) _ fun n hn => ?_
      change digit n t ∈ V
      rwa [Bool.eq_false_iff.2 hn]
  exact ⟨fun hx => hausdorff_unique hL.proper hx h, fun e => e ▸ h⟩

/-- In a space with a distance: at a cluster point `x` of a sequence choose the `k`-th place such that
the term is nearer than `1/k` to `x`. -/
theorem metric_subsequence {X : Type*} [MetricSpace X] {a : ℕ+ → X} {x : X} (h : Cluster a x) :
    ∃ φ : ℕ+ → ℕ+, StrictMono φ ∧ (∀ k, dist (a (φ k)) x < 1 / (k : ℝ)) ∧
      Converges (a ∘ φ) x := by
  choose g hg hd using fun k n : ℕ+ => h (Metric.ball x (1 / (k : ℝ))) Metric.isOpen_ball
    (Metric.mem_ball_self (Claim3.frac_pos k)) (n + 1)
  let φ : ℕ+ → ℕ+ := fun k => PNat.recOn k (g 1 1) fun k m => g (k + 1) m
  have hs (k : ℕ+) : φ (k + 1) = g (k + 1) (φ k) := PNat.recOn_succ k _ _
  have near (k : ℕ+) : dist (a (φ k)) x < 1 / (k : ℝ) := by
    induction k using PNat.recOn with
    | one => exact hd 1 1
    | succ k _ =>
      rw [hs]
      exact hd (k + 1) (φ k)
  refine ⟨φ, strictMono_of_lt_add_one fun k _ => ?_, near, fun U hU hx => ?_⟩
  · rw [hs]
    exact (PNat.lt_add_right (φ k) 1).trans_le (hg (k + 1) (φ k))
  · obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hU x hx
    obtain ⟨n, hn⟩ := Claim3.exists_frac hε
    refine ⟨n, fun k hk => hball ?_⟩
    have h2 : ((n : ℕ) : ℝ) ≤ (k : ℕ) := Nat.cast_le.2 hk
    exact ((near k).trans_le (one_div_le_one_div_of_le (Nat.cast_pos.2 n.pos) h2)).trans hn

open Classical in
/-- The claim `m4`. -/
theorem certificate :
    -- five ways to say compact, for nets with stages in the universe of `X`
    (∀ (X : Type u) [TopologicalSpace X],
      [CompactSpace X,
        ∀ 𝓤 : Set (Set X), IsUltra 𝓤 → ∃ x, reaches 𝓤 x,
        ∀ 𝓕 : Set (Set X), Proper 𝓕 → ∃ x, FilterClusterPoint 𝓕 x,
        ∀ (I : Type u) [Preorder I] (η : I → X), Stages I → ∃ x, Cluster η x,
        ∀ (I : Type u) [Preorder I] (η : I → X), Stages I →
          ∃ (J : Type u) (_ : Preorder J) (ν : J → X) (x : X), Subnet η ν ∧ Converges ν x].TFAE) ∧
    -- in a compact space the last two hold for nets with stages in any universe
    (∀ (X : Type u) [TopologicalSpace X] [CompactSpace X] (I : Type w) [Preorder I] (η : I → X),
      Stages I → (∃ x, Cluster η x) ∧
        ∃ (J : Type (max w u)) (_ : Preorder J) (ν : J → X) (x : X), Subnet η ν ∧ Converges ν x) ∧
    -- the digits: for `0 ≤ t < 1` they are the only expansion of `t` that is not finally `1`
    ((∀ t : ℝ, 0 ≤ t ∧ t < 1 → ∀ d : ℕ+ → Bool,
        (HasSum (fun n : ℕ+ => if d n then (1 / 2 : ℝ) ^ (n : ℕ) else 0) t ∧
          ∀ N, ∃ n ≥ N, d n = false) ↔ d = fun n => digit n t) ∧
      ∀ t : ℝ, ¬ (0 ≤ t ∧ t < 1) → ∀ n, digit n t = false) ∧
    -- the pictures: a compact space; the sequence has a cluster point and a convergent subnet
    (CompactSpace (ℝ → Bool) ∧ (∃ x, Cluster (fun n => digit n) x) ∧
      (∃ (J : Type) (_ : Preorder J) (ν : J → ℝ → Bool) (x : ℝ → Bool),
        Subnet (fun n => digit n) ν ∧ Converges ν x)) ∧
    -- against each choice of places there is a lamp, and no subsequence converges
    (∀ φ : ℕ+ → ℕ+, StrictMono φ →
      (∃ t : ℝ, (0 ≤ t ∧ t < 1) ∧
        ∀ n, digit n t = true ↔ ∃ k : ℕ+, Odd (k : ℕ) ∧ φ k = n) ∧
      ¬ ∃ x, Converges ((fun n => digit n) ∘ φ) x) ∧
    -- the limit along an ultrafilter
    (∀ 𝓤 : Set (Set ℕ+), IsUltra 𝓤 → ∀ x : ℝ → Bool,
      HasLimit (fun n => digit n) 𝓤 x ↔ x = fun t => decide ({n | digit n t = true} ∈ 𝓤)) ∧
    -- compact spaces with a distance are sequentially compact
    ∀ (X : Type v) [MetricSpace X] [CompactSpace X] (a : ℕ+ → X), ∃ (x : X) (φ : ℕ+ → ℕ+),
      StrictMono φ ∧ (∀ k, dist (a (φ k)) x < 1 / (k : ℝ)) ∧ Converges (a ∘ φ) x := by
  have hc : CompactSpace (ℝ → Bool) := inferInstance
  have pic := (compact_tests.{0, 0, 0} (ℝ → Bool)).2.1 hc
  refine ⟨fun X _ => ?_, fun X _ hX I _ η hI => ?_, ⟨fun t ht d => ⟨fun h => ?_, ?_⟩,
      fun t ht n => decide_eq_false fun h => ht h.1⟩,
    ⟨hc, ?_, pic.2 ℕ+ _ stages_pnat⟩, fun φ hφ => ⟨lamp_against hφ, no_subsequence hφ⟩,
    fun 𝓤 hU => limit_along hU, fun X _ hX a => ?_⟩
  · have h := (compact_tests.{u, u, u} X).1
    have h1 : UltrafiltersConverge X ↔ ∀ 𝓤 : Set (Set X), IsUltra 𝓤 → ∃ x, reaches 𝓤 x :=
      forall_congr' fun 𝓤 => imp_congr
        (Arche.Lessons.First.W4Topology.Ultrafilters.isUltra_iff 𝓤).symm Iff.rfl
    have h2 : FiltersCluster X ↔ ∀ 𝓕 : Set (Set X), Proper 𝓕 → ∃ x, FilterClusterPoint 𝓕 x :=
      forall_congr' fun 𝓕 => imp_congr_right fun _ =>
        exists_congr fun x => filterClusterPoint_iff 𝓕 x
    have h3 : NetsCluster.{u, u} X ↔ ∀ (I : Type u) [Preorder I] (η : I → X), Stages I →
        ∃ x, Cluster η x :=
      forall₃_congr fun I _ η => imp_congr_right fun _ =>
        exists_congr fun x => (cluster_iff η x).symm
    rw [propext h1, propext h2, propext h3] at h
    exact h
  · have h := (compact_tests.{u, w, u} X).2.1 hX
    obtain ⟨x, hx⟩ := h.1 I η hI
    exact ⟨⟨x, (cluster_iff η x).2 hx⟩, h.2 I η hI⟩
  · exact funext fun n => ((digit_of_expands h.2 h.1).2 n).symm
  · rintro rfl
    exact ⟨expands_digit ht, digit_not_ones ht⟩
  · obtain ⟨x, hx⟩ := pic.1 ℕ+ (fun n => digit n) stages_pnat
    exact ⟨x, (cluster_iff _ x).2 hx⟩
  · obtain ⟨x, hx⟩ := ((compact_tests.{v, 0, v} X).2.1 hX).1 ℕ+ a stages_pnat
    exact ⟨x, metric_subsequence ((cluster_iff a x).2 hx)⟩

end Arche.Developments.EverySetDecided.Claim4
