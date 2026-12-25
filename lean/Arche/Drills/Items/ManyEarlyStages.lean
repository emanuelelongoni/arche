import Arche.Developments.ManyEarlyStages.Claim1
import Mathlib.Tactic

set_option autoImplicit false

open Set

namespace Arche.Drills.Items.ManyEarlyStages

/-!
Certificates for the drills of
`library/drills/dev.top.filters.nets-suffice.many-early-stages.yaml`.

`Stages I` says that `I` is not empty and that any two stages have a common later one. The relation
"later than" is reflexive and transitive (`Preorder`), and `i ≤ j` means that `j` is later than `i`.
-/

open Arche.FilterNet (Stages Subnet)
open Arche.Lessons.First.W4Topology.Nets (Converges)
open Arche.Lessons.First.W4Topology.NetsOfNumbers

universe u v w

/-! ### Which facts survive? -/

/-- For every `ε > 0` there is a stage from which on `|x i - c| < ε`. -/
def Tends {I : Type w} [Preorder I] (x : I → ℝ) (c : ℝ) : Prop :=
  ∀ ε > 0, ∃ i, ∀ j ≥ i, |x j - c| < ε

/-- The drill `which-facts-survive`. The first, the third and the fourth statement hold for every
set of stages. The numbers `2⁻ⁱ` at all integers `i` refute the second and the fifth. -/
theorem which_facts_survive :
    -- if all numbers are `≥ 0`, so is the limit
    (∀ (I : Type w) [Preorder I] (x : I → ℝ) (c : ℝ), Stages I → Tends x c →
      (∀ i, 0 ≤ x i) → 0 ≤ c) ∧
    -- a bound for all stages: not always
    (¬ ∀ (I : Type) [Preorder I] (x : I → ℝ) (c : ℝ), Stages I → Tends x c →
      ∃ M : ℝ, ∀ i, |x i| ≤ M) ∧
    -- a bound from some stage on
    (∀ (I : Type w) [Preorder I] (x : I → ℝ) (c : ℝ), Stages I → Tends x c →
      ∃ (M : ℝ) (i : I), ∀ j ≥ i, |x j| ≤ M) ∧
    -- squares
    (∀ (I : Type w) [Preorder I] (x : I → ℝ) (c : ℝ), Stages I → Tends x c →
      Tends (fun i => x i ^ 2) (c ^ 2)) ∧
    -- only finitely many stages with distance at least `1`: not always
    (¬ ∀ (I : Type) [Preorder I] (x : I → ℝ) (c : ℝ), Stages I → Tends x c →
      {i | 1 ≤ |x i - c|}.Finite) ∧
    -- the example of the explanation: at the places `0, -1, -2, …` stand `1, 2, 4, …`
    (Stages ℤ ∧ Tends (fun i : ℤ => (2 : ℝ) ^ (-i)) 0 ∧
      (¬ ∃ M : ℝ, ∀ i : ℤ, |(2 : ℝ) ^ (-i)| ≤ M) ∧
      ∀ k : ℕ, (2 : ℝ) ^ (-(-k : ℤ)) = 2 ^ k ∧ 1 ≤ |(2 : ℝ) ^ (-(-k : ℤ)) - 0|) := by
  have ex : Tends (fun i : ℤ => (2 : ℝ) ^ (-i)) 0 := (converges_iff_eps _ _).1 halves_converges
  have val (k : ℕ) : (2 : ℝ) ^ (-(-k : ℤ)) = 2 ^ k := halves_neg k
  have far (k : ℕ) : 1 ≤ |(2 : ℝ) ^ (-(-k : ℤ)) - 0| := by
    rw [val, sub_zero, abs_of_pos (by positivity)]
    exact one_le_pow₀ (by norm_num)
  refine ⟨fun I _ x c _ h h0 => ?_, fun h => halves_unbounded (h ℤ _ 0 stages_int ex),
    fun I _ x c _ h => ?_, fun I _ x c _ h => ?_, fun h => ?_,
    stages_int, ex, halves_unbounded, fun k => ⟨val k, far k⟩⟩
  · by_contra hc
    obtain ⟨i, hi⟩ := h (-c) (by linarith)
    linarith [(abs_lt.1 (hi i le_rfl)).2, h0 i]
  · obtain ⟨i, hi⟩ := bounded_from_some_stage ((converges_iff_eps x c).2 h)
    exact ⟨_, i, fun j hj => (hi j hj).2⟩
  · refine (converges_iff_eps _ _).1 fun U hU hc => ?_
    exact (converges_iff_eps x c).2 h _ (hU.preimage (continuous_pow 2)) hc
  · refine infinite_of_injective_forall_mem (f := fun k : ℕ => (-k : ℤ))
      (fun m n h => by simpa using h) far (h ℤ _ 0 stages_int ex)

/-! ### Later means multiple -/

/-- `c` is the limit of the values `x n`: for every `ε > 0` there is a stage `k` with
`|x n - c| < ε` for all multiples `n` of `k`. -/
def Limit (x : ℕ+ → ℝ) (c : ℝ) : Prop :=
  ∀ ε > 0, ∃ k : ℕ+, ∀ n : ℕ+, (k : ℕ) ∣ n → |x n - c| < ε

/-- There is at most one limit: look at a common multiple. -/
theorem Limit.unique {x : ℕ+ → ℝ} {c d : ℝ} (hc : Limit x c) (hd : Limit x d) : c = d := by
  by_contra hne
  have hpos : 0 < |c - d| := abs_pos.2 (sub_ne_zero.2 hne)
  obtain ⟨k, hk⟩ := hc _ (half_pos hpos)
  obtain ⟨l, hl⟩ := hd _ (half_pos hpos)
  have h1 := hk (k * l) (Dvd.intro _ rfl)
  have h2 := hl (k * l) (Dvd.intro_left _ rfl)
  have h3 := abs_sub_le c (x (k * l)) d
  rw [abs_sub_comm c (x (k * l))] at h3
  linarith

/-- If all multiples of `k` have the value `c`, then `c` is the limit. -/
theorem limit_of_eq {x : ℕ+ → ℝ} {c : ℝ} (k : ℕ+) (h : ∀ n : ℕ+, (k : ℕ) ∣ n → x n = c) :
    Limit x c := fun ε hε => ⟨k, fun n hn => by rwa [h n hn, sub_self, abs_zero]⟩

/-- The drill `along-divisibility`: the limits are `0`, `100`, `12` and `0`, and no other number is a
limit. The last three families have the limit as their value from some stage on. -/
theorem along_divisibility :
    (∀ c, Limit (fun n => 1 / (n : ℝ)) c ↔ c = 0) ∧
    (∀ c, Limit (fun n => ((100 % (n : ℕ) : ℕ) : ℝ)) c ↔ c = 100) ∧
    (∀ c, Limit (fun n => ((Nat.gcd n 12 : ℕ) : ℝ)) c ↔ c = 12) ∧
    (∀ c, Limit (fun n => (((n : ℕ) % 7 : ℕ) : ℝ)) c ↔ c = 0) ∧
    -- the reasons
    (∀ k n : ℕ+, (k : ℕ) ∣ n → (k : ℕ) ≤ n) ∧
    (∀ n : ℕ+, 100 < (n : ℕ) → 100 % (n : ℕ) = 100) ∧
    (∀ n : ℕ+, 101 ∣ (n : ℕ) → 100 < (n : ℕ)) ∧
    (∀ n : ℕ+, 12 ∣ (n : ℕ) → Nat.gcd n 12 = 12) ∧
    ∀ n : ℕ+, 7 ∣ (n : ℕ) → (n : ℕ) % 7 = 0 := by
  have only {x : ℕ+ → ℝ} {d : ℝ} (h : Limit x d) (c : ℝ) : Limit x c ↔ c = d :=
    ⟨fun hc => hc.unique h, fun e => e ▸ h⟩
  have le (k n : ℕ+) (h : (k : ℕ) ∣ n) : (k : ℕ) ≤ n := Nat.le_of_dvd n.pos h
  have big (n : ℕ+) (h : 101 ∣ (n : ℕ)) : 100 < (n : ℕ) := Nat.le_of_dvd n.pos h
  refine ⟨only fun ε hε => ?_, only (limit_of_eq 101 fun n hn => ?_),
    only (limit_of_eq 12 fun n hn => ?_), only (limit_of_eq 7 fun n hn => ?_), le,
    fun _ => Nat.mod_eq_of_lt, big, fun _ => Nat.gcd_eq_right, fun _ => Nat.mod_eq_zero_of_dvd⟩
  · obtain ⟨m, hm⟩ := exists_nat_one_div_lt hε
    refine ⟨m.succPNat, fun n hn => ?_⟩
    have h1 : (m : ℝ) + 1 ≤ n := by exact_mod_cast le _ _ hn
    have h2 : (0 : ℝ) < m + 1 := by positivity
    rw [sub_zero, abs_of_pos (one_div_pos.2 (h2.trans_le h1))]
    exact (one_div_le_one_div_of_le h2 h1).trans_lt hm
  · rw [Nat.mod_eq_of_lt (big n hn)]
    norm_num
  · have h : Nat.gcd n 12 = 12 := Nat.gcd_eq_right hn
    rw [h]
    norm_num
  · have h : (n : ℕ) % 7 = 0 := Nat.mod_eq_zero_of_dvd hn
    rw [h]
    norm_num

/-! ### How many cluster points? -/

/-- `c` is a cluster point of the sequence: for every `ε > 0` and every `N` there is some `n ≥ N`
with `|x n - c| < ε`. -/
def Cluster (x : ℕ+ → ℝ) (c : ℝ) : Prop := ∀ ε > 0, ∀ N : ℕ+, ∃ n ≥ N, |x n - c| < ε

/-- The sequence `1, 0, -1, 0, 1, 0, -1, 0, …`. -/
def wave (n : ℕ+) : ℝ :=
  if (n : ℕ) % 4 = 1 then 1 else if (n : ℕ) % 4 = 3 then -1 else 0

/-- A value that returns after every place is a cluster point. -/
theorem cluster_of_returns {x : ℕ+ → ℝ} {c : ℝ} (h : ∀ N : ℕ+, ∃ n ≥ N, x n = c) :
    Cluster x c := fun ε hε N => by
  obtain ⟨n, hn, e⟩ := h N
  exact ⟨n, hn, by rwa [e, sub_self, abs_zero]⟩

/-- The drill `how-many-cluster-points`: the sets of the cluster points are `{1, 0, -1}`, `{0}`, the
empty set and `{0}`, with `3`, `1`, `0` and `1` elements. -/
theorem how_many_cluster_points :
    -- the sequences
    ((∀ k : ℕ, wave ⟨4 * k + 1, by omega⟩ = 1 ∧ wave ⟨4 * k + 2, by omega⟩ = 0 ∧
        wave ⟨4 * k + 3, by omega⟩ = -1 ∧ wave ⟨4 * k + 4, by omega⟩ = 0) ∧
      ∀ n : ℕ+, ((n : ℕ) % 2 = 1 → (n : ℝ) + (-1) ^ (n : ℕ) * n = 0) ∧
        ((n : ℕ) % 2 = 0 → (n : ℝ) + (-1) ^ (n : ℕ) * n = 2 * n)) ∧
    -- their cluster points
    ({c | Cluster wave c} = {1, 0, -1} ∧ {c | Cluster wave c}.ncard = 3) ∧
    ({c | Cluster (fun n => (n : ℝ) + (-1) ^ (n : ℕ) * n) c} = {0} ∧
      {c | Cluster (fun n => (n : ℝ) + (-1) ^ (n : ℕ) * n) c}.ncard = 1) ∧
    ({c | Cluster (fun n => (n : ℝ)) c} = ∅ ∧ {c | Cluster (fun n => (n : ℝ)) c}.ncard = 0) ∧
    ({c | Cluster (fun n => 1 / (n : ℝ)) c} = {0} ∧
      {c | Cluster (fun n => 1 / (n : ℝ)) c}.ncard = 1) ∧
    -- the second sequence does not converge, the last one converges to `0`
    (¬ ∃ c, Tends (fun n : ℕ+ => (n : ℝ) + (-1) ^ (n : ℕ) * n) c) ∧
    Tends (fun n : ℕ+ => 1 / (n : ℝ)) 0 := by
  have odd (n : ℕ+) (h : (n : ℕ) % 2 = 1) : (n : ℝ) + (-1) ^ (n : ℕ) * n = 0 := by
    rw [(Nat.odd_iff.2 h).neg_one_pow]
    ring
  have even (n : ℕ+) (h : (n : ℕ) % 2 = 0) : (n : ℝ) + (-1) ^ (n : ℕ) * n = 2 * n := by
    rw [(Nat.even_iff.2 h).neg_one_pow]
    ring
  have large (c : ℝ) : ∃ N : ℕ+, ∀ n ≥ N, c < n := by
    obtain ⟨m, hm⟩ := exists_nat_gt c
    refine ⟨m.succPNat, fun n hn => hm.trans ?_⟩
    exact_mod_cast (PNat.coe_le_coe _ _).2 hn
  have small (ε : ℝ) (hε : 0 < ε) : ∃ N : ℕ+, ∀ n ≥ N, 0 < 1 / (n : ℝ) ∧ 1 / (n : ℝ) < ε := by
    obtain ⟨N, hN⟩ := large (1 / ε)
    refine ⟨N, fun n hn => ?_⟩
    have h0 : (0 : ℝ) < n := by exact_mod_cast n.pos
    exact ⟨one_div_pos.2 h0, (one_div_lt hε h0).1 (hN n hn)⟩
  have later (N : ℕ+) (r : ℕ) : ∃ n ≥ N, (n : ℕ) = 4 * N + r :=
    ⟨⟨4 * N + r, by have := N.pos; omega⟩, (PNat.coe_le_coe _ _).1 (by
      change (N : ℕ) ≤ 4 * N + r; omega), rfl⟩
  have s1 : {c | Cluster wave c} = {1, 0, -1} := by
    ext c
    simp only [mem_ofPred_eq, mem_insert_iff, mem_singleton_iff]
    constructor
    · intro h
      by_contra! hc
      obtain ⟨h1, h0, h2⟩ := hc
      have p1 := abs_pos.2 (sub_ne_zero.2 h1.symm)
      have p0 := abs_pos.2 (sub_ne_zero.2 h0.symm)
      have p2 := abs_pos.2 (sub_ne_zero.2 h2.symm)
      obtain ⟨n, _, hn⟩ := h _ (lt_min p1 (lt_min p0 p2)) 1
      obtain ⟨q1, q⟩ := lt_min_iff.1 hn
      obtain ⟨q0, q2⟩ := lt_min_iff.1 q
      unfold wave at q0 q1 q2
      split_ifs at q0 q1 q2
      · exact lt_irrefl _ q1
      · exact lt_irrefl _ q2
      · exact lt_irrefl _ q0
    · rintro (rfl | rfl | rfl)
      · refine cluster_of_returns fun N => ?_
        obtain ⟨n, hn, e⟩ := later N 1
        exact ⟨n, hn, by simp [wave, e, Nat.add_mod]⟩
      · refine cluster_of_returns fun N => ?_
        obtain ⟨n, hn, e⟩ := later N 0
        exact ⟨n, hn, by simp [wave, e]⟩
      · refine cluster_of_returns fun N => ?_
        obtain ⟨n, hn, e⟩ := later N 3
        exact ⟨n, hn, by simp [wave, e, Nat.add_mod]⟩
  have s2 : {c | Cluster (fun n => (n : ℝ) + (-1) ^ (n : ℕ) * n) c} = {0} := by
    ext c
    simp only [mem_ofPred_eq, mem_singleton_iff]
    constructor
    · intro h
      by_contra hc
      obtain ⟨N, hN⟩ := large (|c| + 1)
      obtain ⟨n, hn, h'⟩ := h _ (lt_min one_pos (abs_pos.2 hc)) N
      obtain ⟨q1, q0⟩ := lt_min_iff.1 h'
      rcases Nat.mod_two_eq_zero_or_one n with e | e
      · beta_reduce at q1
        rw [even n e] at q1
        linarith [(abs_lt.1 q1).2, hN n hn, le_abs_self c, abs_nonneg c]
      · beta_reduce at q0
        rw [odd n e, zero_sub, abs_neg] at q0
        exact lt_irrefl _ q0
    · rintro rfl
      refine cluster_of_returns fun N => ?_
      obtain ⟨n, hn, e⟩ := later N 1
      exact ⟨n, hn, odd n (by omega)⟩
  have s3 : {c | Cluster (fun n => (n : ℝ)) c} = ∅ := by
    refine eq_empty_of_forall_notMem fun c h => ?_
    obtain ⟨N, hN⟩ := large (c + 1)
    obtain ⟨n, hn, h'⟩ := h 1 one_pos N
    linarith [(abs_lt.1 h').2, hN n hn]
  have t4 : Tends (fun n : ℕ+ => 1 / (n : ℝ)) 0 := fun ε hε => by
    obtain ⟨N, hN⟩ := small ε hε
    exact ⟨N, fun n hn => by rw [sub_zero, abs_of_pos (hN n hn).1]; exact (hN n hn).2⟩
  have s4 : {c | Cluster (fun n => 1 / (n : ℝ)) c} = {0} := by
    ext c
    simp only [mem_ofPred_eq, mem_singleton_iff]
    constructor
    · intro h
      by_contra hc
      have hp := half_pos (abs_pos.2 hc)
      obtain ⟨N, hN⟩ := small _ hp
      obtain ⟨n, hn, h'⟩ := h _ hp N
      have h1 := abs_sub_abs_le_abs_sub c (1 / (n : ℝ))
      rw [abs_sub_comm, abs_of_pos (hN n hn).1] at h1
      linarith [(hN n hn).2]
    · rintro rfl ε hε N
      obtain ⟨M, hM⟩ := t4 ε hε
      exact ⟨max N M, le_max_left _ _, hM _ (le_max_right _ _)⟩
  refine ⟨⟨fun k => ?_, fun n => ⟨odd n, even n⟩⟩, ⟨s1, ?_⟩, ⟨s2, ?_⟩, ⟨s3, ?_⟩, ⟨s4, ?_⟩,
    fun ⟨c, h⟩ => ?_, t4⟩
  · simp [wave, Nat.add_mod]
  · rw [s1, ncard_eq_toFinset_card']
    norm_num
  · rw [s2, ncard_singleton]
  · rw [s3, ncard_empty]
  · rw [s4, ncard_singleton]
  · -- even places have values as large as one likes
    obtain ⟨N, hN⟩ := h 1 one_pos
    obtain ⟨M, hM⟩ := large (c + 1)
    obtain ⟨n, hn, e⟩ := later (max N M) 0
    have h1 := (abs_lt.1 (hN n ((le_max_left _ _).trans hn))).2
    beta_reduce at h1
    rw [even n (by omega)] at h1
    have h2 := hM n ((le_max_right _ _).trans hn)
    have h3 : (0 : ℝ) < n := by exact_mod_cast n.pos
    linarith

/-! ### Which are subnets? -/

/-- The conditions of the drill: any two stages of `J` have a common later one, `φ j ≤ φ k` whenever
`k` is later than `j`, and for each `n` some `φ j ≥ n`. -/
def GivesSubnet {J : Type v} [Preorder J] (φ : J → ℕ+) : Prop :=
  (∀ i j : J, ∃ k, i ≤ k ∧ j ≤ k) ∧ (∀ j k, j ≤ k → φ j ≤ φ k) ∧ ∀ n, ∃ j, n ≤ φ j

/-- The function with the values `1, 1, 2, 2, 3, 3, …`. -/
def doubled (n : ℕ+) : ℕ+ := ⟨((n : ℕ) + 1) / 2, by have := n.pos; omega⟩

/-- The function with the values `2, 1, 4, 3, 6, 5, …`. -/
def swapped (n : ℕ+) : ℕ+ :=
  ⟨if (n : ℕ) % 2 = 1 then n + 1 else n - 1, by have := n.pos; split_ifs <;> omega⟩

/-- The drill `which-are-subnets`: the first, the second and the fifth function give a subnet, the
third and the fourth do not. -/
theorem which_are_subnets :
    GivesSubnet doubled ∧ GivesSubnet (fun j : ℕ+ => 2 * j) ∧ ¬ GivesSubnet swapped ∧
    ¬ GivesSubnet (fun _ : ℕ+ => (5 : ℕ+)) ∧ GivesSubnet (fun p : ℕ+ × ℕ+ => p.1) ∧
    -- the values of the first and the third function
    (∀ k : ℕ+, doubled (2 * k) = k ∧ (doubled ⟨2 * k - 1, by have := k.pos; omega⟩) = k) ∧
    (∀ k : ℕ+, swapped ⟨2 * k - 1, by have := k.pos; omega⟩ = 2 * k ∧
      (swapped (2 * k) : ℕ) = 2 * k - 1) ∧
    -- the reasons: the third goes back from `2` to `1`, the fourth never reaches `6`
    (swapped 1 = 2 ∧ swapped 2 = 1) ∧ (¬ ∃ j : ℕ+, (6 : ℕ+) ≤ (fun _ => 5) j) ∧
    -- "later" for pairs
    (∀ p q : ℕ+ × ℕ+, p ≤ q ↔ ¬ q.1 < p.1 ∧ ¬ q.2 < p.2) ∧
    -- under these conditions one has a subnet in the usual sense, for a sequence in any set
    ∀ (X : Type u) (x : ℕ+ → X) (J : Type v) [Preorder J] (φ : J → ℕ+), GivesSubnet φ →
      Subnet x (x ∘ φ) := by
  have dir := Arche.Developments.ManyEarlyStages.Claim1.stages_pnat
  have le {m n : ℕ+} (h : (m : ℕ) ≤ n) : m ≤ n := (PNat.coe_le_coe _ _).1 h
  have six : ¬ ∃ j : ℕ+, (6 : ℕ+) ≤ (fun _ => 5) j := by
    rintro ⟨_, h⟩
    exact absurd (show (6 : ℕ+) ≤ 5 from h) (by decide)
  have back : swapped 1 = 2 ∧ swapped 2 = 1 := by decide
  refine ⟨⟨dir.2, fun j k h => le ?_, fun n => ⟨2 * n, le ?_⟩⟩,
    ⟨dir.2, fun j k h => le ?_, fun n => ⟨n, le ?_⟩⟩, fun h => ?_, fun h => six (h.2.2 6),
    ⟨fun p q => ⟨(max p.1 q.1, max p.2 q.2), ⟨le_max_left _ _, le_max_left _ _⟩,
      ⟨le_max_right _ _, le_max_right _ _⟩⟩, fun _ _ h => h.1, fun n => ⟨(n, 1), le_rfl⟩⟩,
    fun k => ⟨PNat.eq ?_, PNat.eq ?_⟩, fun k => ⟨PNat.eq ?_, ?_⟩, back, six,
    fun p q => by rw [not_lt, not_lt]; exact Iff.rfl, fun X x J _ φ h => ?_⟩
  · have h' : (j : ℕ) ≤ k := h
    change ((j : ℕ) + 1) / 2 ≤ ((k : ℕ) + 1) / 2
    omega
  · change (n : ℕ) ≤ (2 * n + 1) / 2
    omega
  · have h' : (j : ℕ) ≤ k := h
    change 2 * (j : ℕ) ≤ 2 * k
    omega
  · change (n : ℕ) ≤ 2 * n
    omega
  · have := h.2.1 1 2 (by decide)
    rw [back.1, back.2] at this
    exact absurd this (by decide)
  · change (2 * (k : ℕ) + 1) / 2 = k
    omega
  · have := k.pos
    change (2 * (k : ℕ) - 1 + 1) / 2 = k
    omega
  · have := k.pos
    change (if (2 * (k : ℕ) - 1) % 2 = 1 then 2 * (k : ℕ) - 1 + 1 else 2 * (k : ℕ) - 1 - 1) = 2 * k
    split_ifs <;> omega
  · change (if (2 * (k : ℕ)) % 2 = 1 then 2 * (k : ℕ) + 1 else 2 * (k : ℕ) - 1) = 2 * k - 1
    split_ifs <;> omega
  · obtain ⟨j, _⟩ := h.2.2 1
    exact ⟨dir, ⟨⟨j⟩, h.1⟩, φ, fun a b hab => h.2.1 a b hab, h.2.2, rfl⟩

end Arche.Drills.Items.ManyEarlyStages
