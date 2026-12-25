import Arche.Lessons.First.W4Topology.NumberNets
import Arche.Lessons.Series.Dirichlet
import Arche.Lessons.Series.Harmonic

/-! Unordered sums of real numbers, as limits of the net of all finite sums, and the alternating
harmonic series, which has a sum but no unordered sum. -/

namespace Arche.Lessons.First.W4Topology.UnorderedSums

open Set Filter Topology Arche.FilterNet NumberNets

variable {ι : Type*}

/-- The finite sum `s_E`. The finite sets `E` are ordered by inclusion. -/
def fin (a : ι → ℝ) (E : Finset ι) : ℝ := ∑ i ∈ E, a i

/-- The finite sums have an upper bound. -/
def Bdd (a : ι → ℝ) : Prop := ∃ M, ∀ E, fin a E ≤ M

/-- The finite subsets of `ι`, ordered by inclusion, form a directed set. -/
theorem directed (ι : Type*) : Stages (Finset ι) := by
  classical
  exact ⟨⟨∅⟩, fun E F => ⟨E ∪ F, Finset.subset_union_left, Finset.subset_union_right⟩⟩

theorem fin_mono {a : ι → ℝ} (h : ∀ i, 0 ≤ a i) {E F : Finset ι} (hs : E ⊆ F) :
    fin a E ≤ fin a F := Finset.sum_le_sum_of_subset_of_nonneg hs fun i _ _ => h i

/-- Step 1: if the sums of terms `≥ 0` are bounded, the net converges to their least upper bound. -/
theorem converges_of_isLUB {a : ι → ℝ} (h : ∀ i, 0 ≤ a i) {s : ℝ}
    (hs : IsLUB (range (fin a)) s) : Converges (fin a) s := by
  rw [converges_iff]
  intro ε hε
  obtain ⟨_, ⟨E₀, rfl⟩, h0, _⟩ := hs.exists_between (sub_lt_self s hε)
  refine ⟨E₀, fun E hE => abs_lt.2 ⟨?_, ?_⟩⟩
  · linarith [fin_mono h hE]
  · linarith [hs.1 (mem_range_self E)]

theorem exists_isLUB {a : ι → ℝ} (h : Bdd a) : ∃ s, IsLUB (range (fin a)) s := by
  obtain ⟨M, hM⟩ := h
  exact Real.exists_isLUB (range_nonempty _) ⟨M, by rintro _ ⟨E, rfl⟩; exact hM E⟩

/-- Step 1: if the net of the sums of terms `≥ 0` converges, the sums are bounded. -/
theorem bdd_of_converges {a : ι → ℝ} (h : ∀ i, 0 ≤ a i) {s : ℝ} (hs : Converges (fin a) s) :
    Bdd a := by
  classical
  obtain ⟨E₀, h0⟩ := (converges_iff _ _).1 hs 1 one_pos
  refine ⟨s + 1, fun E => (fin_mono h (Finset.subset_union_left (s₂ := E₀))).trans ?_⟩
  linarith [(abs_lt.1 (h0 (E ∪ E₀) Finset.subset_union_right)).2]

/-- Step 1: part (a). -/
theorem part_a {a : ι → ℝ} (h : ∀ i, 0 ≤ a i) : ((∃ s, Converges (fin a) s) ↔ Bdd a) ∧
    ∀ s, Converges (fin a) s → IsLUB (range (fin a)) s := by
  refine ⟨⟨fun ⟨s, hs⟩ => bdd_of_converges h hs, fun hb => ?_⟩, fun s hs => ?_⟩
  · obtain ⟨s, hs⟩ := exists_isLUB hb
    exact ⟨s, converges_of_isLUB h hs⟩
  · obtain ⟨t, ht⟩ := exists_isLUB (bdd_of_converges h hs)
    rwa [hs.unique (directed ι) (converges_of_isLUB h ht)]

/-- Step 2: bounded sums of absolute values give convergence, by the positive and negative parts. -/
theorem converges_of_abs {a : ι → ℝ} (h : Bdd fun i => |a i|) : ∃ s, Converges (fin a) s := by
  obtain ⟨M, hM⟩ := h
  have hp : Bdd fun i => max (a i) 0 := ⟨M, fun E => (Finset.sum_le_sum fun i _ =>
    max_le (le_abs_self _) (abs_nonneg _)).trans (hM E)⟩
  have hn : Bdd fun i => max (-a i) 0 := ⟨M, fun E => (Finset.sum_le_sum fun i _ =>
    max_le (neg_le_abs _) (abs_nonneg _)).trans (hM E)⟩
  obtain ⟨s, hs⟩ := (part_a fun i => le_max_right (a i) 0).1.2 hp
  obtain ⟨t, ht⟩ := (part_a fun i => le_max_right (-a i) 0).1.2 hn
  refine ⟨s - t, ?_⟩
  have key : fin a = fun E => fin (fun i => max (a i) 0) E - fin (fun i => max (-a i) 0) E := by
    funext E
    unfold fin
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rcases le_total 0 (a i) with h | h
    · rw [max_eq_left h, max_eq_right (by linarith)]; ring
    · rw [max_eq_right h, max_eq_left (by linarith)]; ring
  rw [key]
  exact hs.sub (directed ι) ht

/-- Step 3: after a suitable finite part nothing large is still to come. -/
theorem abs_of_converges {a : ι → ℝ} {s : ℝ} (hs : Converges (fin a) s) :
    Bdd fun i => |a i| := by
  classical
  obtain ⟨E₀, h0⟩ := (converges_iff _ _).1 hs 1 one_pos
  have small : ∀ F : Finset ι, Disjoint E₀ F → |fin a F| < 2 := by
    intro F hF
    have h1 := abs_lt.1 (h0 (E₀ ∪ F) Finset.subset_union_left)
    have h2 := abs_lt.1 (h0 E₀ le_rfl)
    have h3 : fin a (E₀ ∪ F) = fin a E₀ + fin a F := Finset.sum_union hF
    exact abs_lt.2 ⟨by linarith, by linarith⟩
  have four : ∀ F : Finset ι, Disjoint E₀ F → fin (fun i => |a i|) F < 4 := by
    intro F hF
    have h1 := small (F.filter fun i => 0 ≤ a i) (hF.mono_right (Finset.filter_subset _ _))
    have h2 := small (F.filter fun i => ¬ 0 ≤ a i) (hF.mono_right (Finset.filter_subset _ _))
    have h3 : fin (fun i => |a i|) F =
        fin a (F.filter fun i => 0 ≤ a i) - fin a (F.filter fun i => ¬ 0 ≤ a i) := by
      unfold fin
      rw [← Finset.sum_filter_add_sum_filter_not F (fun i => 0 ≤ a i), sub_eq_add_neg,
        ← Finset.sum_neg_distrib]
      congr 1
      · exact Finset.sum_congr rfl fun i hi => abs_of_nonneg (Finset.mem_filter.1 hi).2
      · exact Finset.sum_congr rfl fun i hi =>
          abs_of_neg (not_le.1 (Finset.mem_filter.1 hi).2)
    linarith [(abs_lt.1 h1).2, (abs_lt.1 h2).1]
  refine ⟨fin (fun i => |a i|) E₀ + 4, fun E => ?_⟩
  have h1 : fin (fun i => |a i|) E ≤ fin (fun i => |a i|) (E₀ ∪ (E \ E₀)) :=
    fin_mono (fun i => abs_nonneg _) (by rw [Finset.union_sdiff_self_eq_union]
                                         exact Finset.subset_union_right)
  have h2 : fin (fun i => |a i|) (E₀ ∪ (E \ E₀)) = _ := Finset.sum_union Finset.disjoint_sdiff
  have h3 := four (E \ E₀) Finset.disjoint_sdiff
  unfold fin at *
  linarith

/-- Step 4: only finitely many terms have an absolute value of at least `1/n`. -/
theorem large_finite {a : ι → ℝ} {M : ℝ} (hM : ∀ E, fin (fun i => |a i|) E ≤ M) (n : ℕ) :
    {i | 1 / ((n : ℝ) + 1) ≤ |a i|}.Finite ∧
      ({i | 1 / ((n : ℝ) + 1) ≤ |a i|}.ncard : ℝ) ≤ (n + 1) * M := by
  have hn : (0 : ℝ) < n + 1 := by positivity
  have count : ∀ E : Finset ι, (∀ i ∈ E, 1 / ((n : ℝ) + 1) ≤ |a i|) →
      (E.card : ℝ) ≤ (n + 1) * M := by
    intro E hE
    have h1 : E.card • (1 / ((n : ℝ) + 1)) ≤ fin (fun i => |a i|) E :=
      Finset.card_nsmul_le_sum E _ _ hE
    have h2 := h1.trans (hM E)
    rw [nsmul_eq_mul, mul_one_div, div_le_iff₀ hn] at h2
    linarith
  have hf : {i | 1 / ((n : ℝ) + 1) ≤ |a i|}.Finite := by
    by_contra hinf
    obtain ⟨N, hN⟩ := exists_nat_gt ((n + 1) * M)
    obtain ⟨E, hE, hc⟩ := Set.Infinite.exists_subset_card_eq hinf N
    have := count E fun i hi => hE hi
    rw [hc] at this
    linarith
  refine ⟨hf, ?_⟩
  rw [Set.ncard_eq_toFinset_card _ hf]
  exact count _ fun i hi => by simpa using hi

/-- Step 4: part (c). -/
theorem part_c {a : ι → ℝ} {s : ℝ} (hs : Converges (fin a) s) : {i | a i ≠ 0}.Countable := by
  obtain ⟨M, hM⟩ := abs_of_converges hs
  have key : {i | a i ≠ 0} = ⋃ n : ℕ, {i | 1 / ((n : ℝ) + 1) ≤ |a i|} := by
    ext i
    simp only [mem_ofPred_eq, mem_iUnion]
    constructor
    · intro h
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt (abs_pos.2 h)
      exact ⟨n, hn.le⟩
    · rintro ⟨n, hn⟩ h0
      rw [h0, abs_zero] at hn
      exact absurd hn (not_le.2 (by positivity))
  rw [key]
  exact countable_iUnion fun n => (large_finite hM n).1.countable

/-- The set `{1, …, n}` of positive integers. -/
def upTo (n : ℕ) : Finset ℕ+ := (Finset.range n).map ⟨Nat.succPNat, Nat.succPNat_injective⟩

theorem mem_upTo (n : ℕ) (k : ℕ+) : k ∈ upTo n ↔ (k : ℕ) ≤ n := by
  simp only [upTo, Finset.mem_map, Finset.mem_range, Function.Embedding.coeFn_mk]
  constructor
  · rintro ⟨m, hm, rfl⟩
    exact hm
  · intro h
    refine ⟨k.natPred, ?_, PNat.succPNat_natPred k⟩
    have := PNat.natPred_add_one k
    omega

/-- The series `a₁ + a₂ + ⋯` converges to `s`: its partial sums `a₁ + ⋯ + aₙ` tend to `s`. -/
def SeriesSum (a : ℕ+ → ℝ) (s : ℝ) : Prop := Tendsto (fun n => fin a (upTo n)) atTop (𝓝 s)

/-- The series of the absolute values converges. -/
def AbsSeries (a : ℕ+ → ℝ) : Prop := ∃ t, SeriesSum (fun k => |a k|) t

/-- Every finite set of positive integers lies in `{1, …, n}` for all large `n`. -/
theorem subset_upTo (E : Finset ℕ+) : ∃ N, ∀ n ≥ N, E ⊆ upTo n :=
  ⟨E.sup fun k => (k : ℕ), fun n hn k hk =>
    (mem_upTo n k).2 ((Finset.le_sup (f := fun k : ℕ+ => (k : ℕ)) hk).trans hn)⟩

/-- Step 5: the sum of the net is the sum of the series. -/
theorem series_of_converges {a : ℕ+ → ℝ} {s : ℝ} (hs : Converges (fin a) s) : SeriesSum a s := by
  rw [SeriesSum, Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨E₀, h0⟩ := (converges_iff _ _).1 hs ε hε
  obtain ⟨N, hN⟩ := subset_upTo E₀
  exact ⟨N, fun n hn => by simpa [Real.dist_eq] using h0 _ (hN n hn)⟩

theorem upTo_mono : Monotone upTo := fun m n h k hk =>
  (mem_upTo n k).2 (((mem_upTo m k).1 hk).trans h)

/-- The series converges absolutely exactly if the finite sums of absolute values are bounded. -/
theorem absSeries_iff (a : ℕ+ → ℝ) : AbsSeries a ↔ Bdd fun k => |a k| := by
  have mono : Monotone fun n => fin (fun k => |a k|) (upTo n) := fun m n h =>
    fin_mono (fun k => abs_nonneg _) (upTo_mono h)
  constructor
  · rintro ⟨t, ht⟩
    refine ⟨t, fun E => ?_⟩
    obtain ⟨N, hN⟩ := subset_upTo E
    exact (fin_mono (fun k => abs_nonneg _) (hN N le_rfl)).trans (mono.ge_of_tendsto ht N)
  · rintro ⟨M, hM⟩
    exact ⟨_, tendsto_atTop_ciSup mono ⟨M, by rintro _ ⟨n, rfl⟩; exact hM _⟩⟩

/-- Step 5: part (d). -/
theorem part_d (a : ℕ+ → ℝ) (s : ℝ) :
    Converges (fin a) s ↔ AbsSeries a ∧ SeriesSum a s := by
  constructor
  · exact fun hs => ⟨(absSeries_iff a).2 (abs_of_converges hs), series_of_converges hs⟩
  · rintro ⟨ha, hs⟩
    obtain ⟨s', hs'⟩ := converges_of_abs ((absSeries_iff a).1 ha)
    rwa [tendsto_nhds_unique hs (series_of_converges hs')]

/-- top.filters.unordered-sums.proof. The finite subsets are a directed set, an unordered sum is
unique, and parts (a) to (d) hold. -/
theorem unordered_sums :
    (Stages (Finset ι) ∧ ∀ (a : ι → ℝ) (s t : ℝ), Converges (fin a) s → Converges (fin a) t →
      s = t) ∧
    (∀ a : ι → ℝ, (∀ i, 0 ≤ a i) → ((∃ s, Converges (fin a) s) ↔ ∃ M, ∀ E, fin a E ≤ M) ∧
      ∀ s, Converges (fin a) s → IsLUB (range (fin a)) s) ∧
    (∀ a : ι → ℝ, (∃ s, Converges (fin a) s) ↔ ∃ M, ∀ E, fin (fun i => |a i|) E ≤ M) ∧
    (∀ a : ι → ℝ, (∃ s, Converges (fin a) s) → {i | a i ≠ 0}.Countable) ∧
    ∀ (a : ℕ+ → ℝ) (s : ℝ), Converges (fin a) s ↔ AbsSeries a ∧ SeriesSum a s :=
  ⟨⟨directed ι, fun _ _ _ hs ht => hs.unique (directed ι) ht⟩, fun _ h => part_a h,
    fun _ => ⟨fun ⟨_, hs⟩ => abs_of_converges hs, converges_of_abs⟩,
    fun _ ⟨_, hs⟩ => part_c hs, part_d⟩

/-! ### The alternating harmonic series -/

/-- The terms `1, -1/2, 1/3, -1/4, …`. -/
noncomputable def altTerm (k : ℕ+) : ℝ := (-1) ^ ((k : ℕ) + 1) / (k : ℕ)

theorem fin_upTo (a : ℕ+ → ℝ) (n : ℕ) :
    fin a (upTo n) = ∑ i ∈ Finset.range n, a i.succPNat := by
  simp [fin, upTo]

/-- The alternating harmonic series converges, by the test for alternating series. -/
theorem alternating_converges : ∃ s, SeriesSum altTerm s := by
  have hd : Antitone fun n : ℕ => 1 / ((n : ℝ) + 1) := fun m n h =>
    one_div_le_one_div_of_le (by positivity) (by have : (m : ℝ) ≤ n := by exact_mod_cast h
                                                 linarith)
  obtain ⟨S, hS, -⟩ := (Series.Dirichlet.dirichlet (E := ℝ) _ hd
    tendsto_one_div_add_atTop_nhds_zero_nat).2
  refine ⟨S, hS.congr fun n => ?_⟩
  rw [fin_upTo]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Series.Dirichlet.alt, altTerm, Nat.succPNat_coe, Nat.succ_eq_add_one, pow_succ]
  push_cast
  ring

/-- The finite sums of `1, 1/2, 1/3, …` have no upper bound. -/
theorem harmonic_unbounded : ¬ Bdd fun k => |altTerm k| := by
  rintro ⟨M, hM⟩
  obtain ⟨n, hn⟩ := (Series.Harmonic.blocks.2.2.eventually_gt_atTop M).exists
  refine absurd (hM (upTo n)) (not_le.2 (hn.trans_eq ?_))
  rw [fin_upTo]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Series.Harmonic.term, altTerm, Nat.succPNat_coe, Nat.succ_eq_add_one, abs_div, abs_pow,
    abs_neg, abs_one, one_pow, Nat.abs_cast]
  push_cast
  rfl

/-- The odd number `2 i + 1`. -/
def odd (i : ℕ) : ℕ+ := ⟨2 * i + 1, by omega⟩

/-- To any finite set one can add odd numbers only, and make the sum as large as one likes. -/
theorem late_and_large (E₀ : Finset ℕ+) (C : ℝ) : ∃ E, E₀ ⊆ E ∧
    (∀ k ∈ E, k ∉ E₀ → Odd (k : ℕ)) ∧ C < fin altTerm E := by
  classical
  have hodd : ∀ i, altTerm (odd i) = 1 / (2 * (i : ℝ) + 1) := by
    intro i
    have h : (-1 : ℝ) ^ (2 * i + 1 + 1) = 1 := Even.neg_one_pow ⟨i + 1, by ring⟩
    simp only [altTerm, odd, PNat.mk_coe, h]
    push_cast
    rfl
  have hinj : Function.Injective odd := fun i j h => by
    have := congrArg PNat.val h
    simp only [odd, PNat.mk_coe] at this
    omega
  -- the sum over the first `n` odd numbers is at least half a harmonic sum
  have half : ∀ n, Series.Harmonic.H n / 2 ≤ fin altTerm ((Finset.range n).image odd) := by
    intro n
    rw [fin, Finset.sum_image fun i _ j _ h => hinj h, Series.Harmonic.H, Finset.sum_div]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [hodd, Series.Harmonic.term, div_div]
    exact one_div_le_one_div_of_le (by positivity) (by linarith)
  obtain ⟨n, hn⟩ := (Series.Harmonic.blocks.2.2.eventually_gt_atTop
    (2 * (C - fin altTerm E₀ + fin (fun k => |altTerm k|) E₀))).exists
  let F := (Finset.range n).image odd
  have hF : ∀ k ∈ F, Odd (k : ℕ) := by
    intro k hk
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.1 hk
    exact ⟨i, rfl⟩
  refine ⟨E₀ ∪ (F \ E₀), Finset.subset_union_left, fun k hk h0 => ?_, ?_⟩
  · rcases Finset.mem_union.1 hk with h | h
    · exact absurd h h0
    · exact hF k (Finset.mem_sdiff.1 h).1
  have h1 : fin altTerm (E₀ ∪ (F \ E₀)) = fin altTerm E₀ + fin altTerm (F \ E₀) :=
    Finset.sum_union Finset.disjoint_sdiff
  have h2 : fin altTerm (F ∩ E₀) + fin altTerm (F \ E₀) = fin altTerm F :=
    Finset.sum_inter_add_sum_sdiff F E₀ _
  have h3 : fin altTerm (F ∩ E₀) ≤ fin (fun k => |altTerm k|) E₀ :=
    (Finset.sum_le_sum fun k _ => le_abs_self _).trans
      (fin_mono (fun k => abs_nonneg _) Finset.inter_subset_right)
  have h4 : _ ≤ fin altTerm F := half n
  linarith

/-- top.filters.false-unordered-series.witness. The alternating harmonic series converges, its net of
finite sums has no limit, arbitrarily late there are arbitrarily large sums, and the claim is false.
Under "What is true": a series has an unordered sum if and only if it converges absolutely. -/
theorem false_unordered_series :
    (∃ s, SeriesSum altTerm s) ∧ (¬ ∃ s, Converges (fin altTerm) s) ∧
    (∀ (E₀ : Finset ℕ+) (C : ℝ), ∃ E, E₀ ⊆ E ∧ (∀ k ∈ E, k ∉ E₀ → Odd (k : ℕ)) ∧
      C < fin altTerm E) ∧
    (¬ ∀ (a : ℕ+ → ℝ) (s : ℝ), SeriesSum a s → Converges (fin a) s) ∧
    ∀ a : ℕ+ → ℝ, (∃ s, Converges (fin a) s) ↔ AbsSeries a := by
  have hno : ¬ ∃ s, Converges (fin altTerm) s := fun h =>
    harmonic_unbounded ((unordered_sums (ι := ℕ+)).2.2.1 altTerm |>.1 h)
  refine ⟨alternating_converges, hno, late_and_large, fun h => ?_, fun a => ?_⟩
  · obtain ⟨s, hs⟩ := alternating_converges
    exact hno ⟨s, h _ s hs⟩
  · rw [absSeries_iff]
    exact (unordered_sums (ι := ℕ+)).2.2.1 a

end Arche.Lessons.First.W4Topology.UnorderedSums
