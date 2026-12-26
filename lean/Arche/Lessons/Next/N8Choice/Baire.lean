import Arche.Lessons.Next.N8Choice.Principles
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.MetricSpace.PiNat
import Mathlib.Tactic

/-! `set.choice.baire`: Baire's theorem for complete metric spaces is equivalent to dependent
choice. A metric space is called complete here if every Cauchy sequence has a limit. -/

namespace Arche.Lessons.Next.N8Choice.Baire

open Principles Set Filter Topology Metric

universe u

/-- Every Cauchy sequence has a limit. (Mathlib's `CompleteSpace` speaks of filters. That it
follows from this property is itself proved with choices.) -/
def Complete (M : Type u) [MetricSpace M] : Prop :=
  ∀ s : ℕ → M, CauchySeq s → ∃ x, Tendsto s atTop (𝓝 x)

/-- Statement (b): in every complete metric space the intersection of countably many dense open
sets is dense. -/
def BaireStatement : Prop :=
  ∀ (M : Type u) [MetricSpace M], Complete M → ∀ U : ℕ → Set M,
    (∀ n, IsOpen (U n)) → (∀ n, Dense (U n)) → Dense (⋂ n, U n)

/-! ### Step 1 -/

section Balls

variable {M : Type u} [MetricSpace M]

/-- Step 1. The triples `(n, x, ϱ)` with `0 < ϱ ≤ 2⁻ⁿ` and
`K(x, ϱ) ⊆ V ∩ U₀ ∩ ⋯ ∩ U_{n-1}`. -/
def Triple (U : ℕ → Set M) (V : Set M) : Type u :=
  {p : ℕ × M × ℝ // 0 < p.2.2 ∧ p.2.2 ≤ (1 / 2 : ℝ) ^ p.1 ∧
    closedBall p.2.1 p.2.2 ⊆ V ∩ ⋂ i < p.1, U i}

/-- Step 1. `(n, x, ϱ)` is related to `(n + 1, y, σ)` if `K(y, σ) ⊆ K(x, ϱ)`. -/
def Smaller {U : ℕ → Set M} {V : Set M} (p q : Triple U V) : Prop :=
  q.1.1 = p.1.1 + 1 ∧ closedBall q.1.2.1 q.1.2.2 ⊆ closedBall p.1.2.1 p.1.2.2

/-- An open set contains a closed ball around each of its points, with a radius at most `r`. -/
lemma small_ball {W : Set M} (hW : IsOpen W) {x : M} (hx : x ∈ W) {r : ℝ} (hr : 0 < r) :
    ∃ σ, 0 < σ ∧ σ ≤ r ∧ closedBall x σ ⊆ W := by
  obtain ⟨ε, hε, h⟩ := nhds_basis_closedBall.mem_iff.1 (hW.mem_nhds hx)
  exact ⟨min ε r, lt_min hε hr, min_le_right _ _,
    (closedBall_subset_closedBall (min_le_left _ _)).trans h⟩

/-- Step 1. There is a triple with `n = 0`. -/
lemma first_triple (U : ℕ → Set M) {V : Set M} (hV : IsOpen V) (hne : V.Nonempty) :
    Nonempty (Triple U V) := by
  obtain ⟨x, hx⟩ := hne
  obtain ⟨σ, h0, h1, h⟩ := small_ball hV hx one_pos
  exact ⟨⟨(0, x, σ), h0, by simpa using h1, by simpa using h⟩⟩

/-- Step 1. For each triple there is a related one, because `U n` is open and dense. -/
lemma next_triple {U : ℕ → Set M} (hU : ∀ n, IsOpen (U n)) (hd : ∀ n, Dense (U n)) {V : Set M}
    (p : Triple U V) : ∃ q, Smaller p q := by
  obtain ⟨⟨n, x, r⟩, h0, h1, h⟩ := p
  dsimp only at h0 h1 h
  obtain ⟨y, hy, hyU⟩ := (hd n).inter_open_nonempty (ball x r) isOpen_ball ⟨x, mem_ball_self h0⟩
  obtain ⟨σ, s0, s1, hs⟩ := small_ball (isOpen_ball.inter (hU n)) ⟨hy, hyU⟩
    (show (0 : ℝ) < (1 / 2) ^ (n + 1) by positivity)
  have hsub : closedBall y σ ⊆ closedBall x r :=
    fun z hz => ball_subset_closedBall (hs hz).1
  refine ⟨⟨(n + 1, y, σ), s0, s1, fun z hz => ⟨(h (hsub hz)).1, ?_⟩⟩, rfl, hsub⟩
  simp only [mem_iInter]
  intro i hi
  rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi | rfl
  · have := (h (hsub hz)).2
    simp only [mem_iInter] at this
    exact this i hi
  · exact (hs hz).2

/-- Step 1. The centres of an endless sequence of related triples converge to a point of `V` and
of every `U n`. -/
lemma limit_point (hM : Complete M) {U : ℕ → Set M} {V : Set M} {t : ℕ → Triple U V}
    (ht : ∀ j, Smaller (t j) (t (j + 1))) : ∃ x, x ∈ V ∩ ⋂ n, U n := by
  let K : ℕ → Set M := fun j => closedBall (t j).1.2.1 (t j).1.2.2
  have number : ∀ j, j ≤ (t j).1.1 := by
    intro j
    induction j with
    | zero => exact Nat.zero_le _
    | succ j ih => rw [(ht j).1]; omega
  have nested : ∀ {i j}, i ≤ j → K j ⊆ K i := by
    intro i j h
    induction j, h using Nat.le_induction with
    | base => exact Subset.rfl
    | succ j _ ih => exact (ht j).2.trans ih
  have radius : ∀ j, (t j).1.2.2 ≤ (1 / 2 : ℝ) ^ j := fun j =>
    (t j).2.2.1.trans (pow_le_pow_of_le_one (by norm_num) (by norm_num) (number j))
  have centre : ∀ {i j}, i ≤ j → (t j).1.2.1 ∈ K i := fun {i j} h =>
    nested h (mem_closedBall_self (t j).2.1.le)
  have cauchy : CauchySeq fun j => (t j).1.2.1 := by
    refine cauchySeq_of_le_tendsto_0 (fun N => 2 * (1 / 2 : ℝ) ^ N) (fun n m N hn hm => ?_) ?_
    · have h1 := mem_closedBall.1 (centre hn)
      have h2 := mem_closedBall'.1 (centre hm)
      have := dist_triangle (t n).1.2.1 (t N).1.2.1 (t m).1.2.1
      have := radius N
      linarith
    · simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num)
        (by norm_num)).const_mul 2
  obtain ⟨x, hx⟩ := hM _ cauchy
  have inside : ∀ i, x ∈ K i := fun i =>
    isClosed_closedBall.mem_of_tendsto hx (eventually_atTop.2 ⟨i, fun _ h => centre h⟩)
  refine ⟨x, ((t 0).2.2.2 (inside 0)).1, mem_iInter.2 fun n => ?_⟩
  have := ((t (n + 1)).2.2.2 (inside (n + 1))).2
  simp only [mem_iInter] at this
  exact this n (number (n + 1))

end Balls

/-- Step 1. Statement (a) implies (b). -/
lemma baire_of_dependent (dc : DependentChoice.{u}) : BaireStatement.{u} := by
  intro M _ hM U hU hd
  refine dense_iff_inter_open.2 fun V hV hne => ?_
  obtain ⟨t, ht⟩ := dc (Triple U V) Smaller (first_triple U hV hne) (next_triple hU hd)
  exact limit_point hM ht

/-! ### Step 2: the space of all sequences -/

/-- Step 2. The set `M` of all sequences in `X`. -/
def Seqs (X : Type u) : Type u := ℕ → X

section Sequences

variable {X : Type u}

/-- Step 2. The first place at which two different sequences differ. -/
noncomputable def place (s t : Seqs X) : ℕ := PiNat.firstDiff (E := fun _ => X) s t

lemma place_ne {s t : Seqs X} (h : s ≠ t) : s (place s t) ≠ t (place s t) :=
  PiNat.apply_firstDiff_ne h

lemma place_comm (s t : Seqs X) : place s t = place t s :=
  PiNat.firstDiff_comm (E := fun _ => X) s t

lemma agree_before {s t : Seqs X} {i : ℕ} (h : i < place s t) : s i = t i :=
  PiNat.apply_eq_of_lt_firstDiff h

open Classical in
/-- Step 2. The distance `2⁻ᵏ` of two different sequences, for the first place `k` at which they
differ. -/
noncomputable def d (s t : Seqs X) : ℝ := if s = t then 0 else (1 / 2) ^ place s t

lemma d_self (s : Seqs X) : d s s = 0 := ite_eq_left rfl

lemma d_ne {s t : Seqs X} (h : s ≠ t) : d s t = (1 / 2) ^ place s t := ite_eq_right h

lemma d_nonneg (s t : Seqs X) : 0 ≤ d s t := by
  unfold d
  split_ifs <;> positivity

/-- `d(s, t) ≤ 2⁻ᵏ` exactly if `s` and `t` agree before the place `k`. -/
lemma d_le_iff {s t : Seqs X} {k : ℕ} : d s t ≤ (1 / 2) ^ k ↔ ∀ i < k, s i = t i := by
  rcases eq_or_ne s t with rfl | h
  · simp [d_self]
  · rw [d_ne h, pow_le_pow_iff_right_of_lt_one₀ (by norm_num) (by norm_num)]
    exact ⟨fun hk i hi => agree_before (hi.trans_le hk),
      fun hk => not_lt.1 fun hlt => place_ne h (hk _ hlt)⟩

/-- Step 2. If `s`, `t` agree before the place `k`, and so do `t`, `u`, then so do `s`, `u`. This
gives the triangle inequality. -/
lemma d_triangle (s t u : Seqs X) : d s u ≤ d s t + d t u := by
  rcases eq_or_ne s t with rfl | h1
  · simp [d_self]
  rcases eq_or_ne t u with rfl | h2
  · simp [d_self]
  have key : d s u ≤ (1 / 2) ^ min (place s t) (place t u) := d_le_iff.2 fun i hi =>
    (agree_before (lt_min_iff.1 hi).1).trans (agree_before (lt_min_iff.1 hi).2)
  rcases min_choice (place s t) (place t u) with h | h <;> rw [h] at key
  · rw [← d_ne h1] at key
    linarith [d_nonneg t u]
  · rw [← d_ne h2] at key
    linarith [d_nonneg s t]

noncomputable instance : MetricSpace (Seqs X) where
  dist := d
  dist_self := d_self
  dist_comm s t := by
    rcases eq_or_ne s t with rfl | h
    · rfl
    · rw [d_ne h, d_ne h.symm, place_comm]
  dist_triangle := d_triangle
  eq_of_dist_eq_zero {s t} h := by
    by_contra hne
    have h' : d s t = 0 := h
    rw [d_ne hne] at h'
    exact absurd h' (by positivity)

lemma dist_le_iff {s t : Seqs X} {k : ℕ} : dist s t ≤ (1 / 2) ^ k ↔ ∀ i < k, s i = t i := d_le_iff

/-- Step 2. The space of sequences is complete: in a Cauchy sequence the entries at each place are
constant from some term on, and these constant values form the limit. -/
lemma complete_seqs : Complete (Seqs X) := by
  intro S hS
  have const : ∀ k, ∃ N, ∀ n ≥ N, ∀ i < k, S n i = S N i := fun k => by
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff'.1 hS ((1 / 2) ^ k) (by positivity)
    exact ⟨N, fun n hn => dist_le_iff.1 (hN n hn).le⟩
  -- the least term from which on the entry at the place `i` is constant
  let N : ℕ → ℕ := fun i => sInf {N | ∀ n ≥ N, S n i = S N i}
  have hN : ∀ i, ∀ n ≥ N i, S n i = S (N i) i := fun i =>
    Nat.sInf_mem (s := {N | ∀ n ≥ N, S n i = S N i})
      ((const (i + 1)).elim fun N h => ⟨N, fun n hn => h n hn i i.lt_succ_self⟩)
  refine ⟨fun i => S (N i) i, Metric.tendsto_atTop.2 fun ε hε => ?_⟩
  obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one hε (show (1 / 2 : ℝ) < 1 by norm_num)
  obtain ⟨m, hm⟩ := const k
  refine ⟨m, fun n hn => (dist_le_iff.2 fun i hi => ?_).trans_lt hk⟩
  calc S n i = S m i := hm n hn i hi
    _ = S (max m (N i)) i := (hm _ (le_max_left _ _) i hi).symm
    _ = S (N i) i := hN i _ (le_max_right _ _)

/-! ### Step 3 -/

/-- Step 3. The set `U n` of all `s` for which there is some `m` with `s_n R s_m`. -/
def Meets (R : X → X → Prop) (n : ℕ) : Set (Seqs X) := {s | ∃ m, R (s n) (s m)}

/-- Step 3. `U n` is open: `s ∈ U n` is seen from the entries at `n` and `m`. -/
lemma isOpen_meets (R : X → X → Prop) (n : ℕ) : IsOpen (Meets R n) := by
  refine Metric.isOpen_iff.2 ?_
  rintro s ⟨m, hm⟩
  refine ⟨(1 / 2) ^ (max n m + 1), by positivity, fun t ht => ⟨m, ?_⟩⟩
  have h := dist_le_iff.1 (mem_ball.1 ht).le
  rw [h n (by omega), h m (by omega)]
  exact hm

/-- Step 3. `U n` is dense: replace the entry of `s` at a late place `m` by some `b` with
`s_n R b`. -/
lemma dense_meets {R : X → X → Prop} (hR : ∀ x, ∃ y, R x y) (n : ℕ) : Dense (Meets R n) := by
  refine Metric.dense_iff.2 fun s ε hε => ?_
  obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one hε (show (1 / 2 : ℝ) < 1 by norm_num)
  obtain ⟨b, hb⟩ := hR (s n)
  let m := max k (n + 1)
  let t : Seqs X := fun i => if i = m then b else s i
  have hn : t n = s n := ite_eq_right (by omega)
  have hm : t m = b := ite_eq_left rfl
  refine ⟨t, mem_ball.2 ((dist_le_iff.2 fun i hi => ?_).trans_lt hk), m, ?_⟩
  · exact ite_eq_right (by omega)
  · rw [hn, hm]
    exact hb

/-! ### Step 4 -/

/-- Step 4. `n₀ = 0`, and `n_{j+1}` is the least `m` with `s_{n_j} R s_m`. -/
noncomputable def index (R : X → X → Prop) (s : Seqs X) : ℕ → ℕ
  | 0 => 0
  | j + 1 => sInf {m | R (s (index R s j)) (s m)}

end Sequences

/-- Step 4. Statement (b) implies (a). -/
lemma dependent_of_baire (hb : BaireStatement.{u}) : DependentChoice.{u} := by
  rintro X R ⟨a⟩ hR
  have : Nonempty (Seqs X) := ⟨fun _ => a⟩
  obtain ⟨s, hs⟩ := (hb (Seqs X) complete_seqs (Meets R) (isOpen_meets R) (dense_meets hR)).nonempty
  exact ⟨fun j => s (index R s j), fun j =>
    Nat.sInf_mem (s := {m | R (s (index R s j)) (s m)}) (mem_iInter.1 hs (index R s j))⟩

/-- `set.choice.baire.proof`. The axiom of dependent choice is equivalent to Baire's theorem for
all complete metric spaces. -/
theorem baire : DependentChoice.{u} ↔ BaireStatement.{u} :=
  ⟨baire_of_dependent, dependent_of_baire⟩

end Arche.Lessons.Next.N8Choice.Baire
