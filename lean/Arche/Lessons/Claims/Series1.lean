import Mathlib

/-!
Certificates for claims of the inquiry "What can be paid" (library/inquiries/series), batch Series1.
The numbering of the coins starts at `0`: the coin `a n` here is the coin `a_{n+1}` of the text.
-/

namespace Arche.Lessons.Claims.Series1

open Filter Set
open scoped Topology

/-- The sum of the subfamily of `a` chosen by `A`. -/
noncomputable def pay (a : ℕ → ℝ) (A : Set ℕ) : ℝ := ∑' n, A.indicator a n

section Sums

variable {a : ℕ → ℝ}

lemma pay_hasSum (hs : Summable a) (A : Set ℕ) : HasSum (A.indicator a) (pay a A) :=
  (hs.indicator A).hasSum

lemma pay_eq_of_hasSum {A : Set ℕ} {x : ℝ} (h : HasSum (A.indicator a) x) : pay a A = x :=
  h.tsum_eq

lemma pay_mono (h0 : ∀ n, 0 ≤ a n) (hs : Summable a) {S T : Set ℕ} (h : S ⊆ T) :
    pay a S ≤ pay a T :=
  Summable.tsum_le_tsum (fun n => indicator_le_indicator_of_subset h h0 n)
    (hs.indicator S) (hs.indicator T)

lemma pay_strict (h0 : ∀ n, 0 < a n) (hs : Summable a) {S T : Set ℕ} (h : S ⊆ T) {m : ℕ}
    (hT : m ∈ T) (hS : m ∉ S) : pay a S < pay a T := by
  refine Summable.tsum_lt_tsum (i := m)
    (fun n => indicator_le_indicator_of_subset h (fun k => (h0 k).le) n) ?_
    (hs.indicator S) (hs.indicator T)
  rw [indicator_of_notMem hS, indicator_of_mem hT]
  exact h0 m

lemma pay_union (hs : Summable a) {S T : Set ℕ} (h : Disjoint S T) :
    pay a (S ∪ T) = pay a S + pay a T := by
  unfold pay
  rw [← (hs.indicator S).tsum_add (hs.indicator T)]
  congr 1
  funext n
  exact congrFun (indicator_union_of_disjoint h a) n

lemma pay_finset (a : ℕ → ℝ) (F : Finset ℕ) : pay a ↑F = ∑ n ∈ F, a n := by
  unfold pay
  rw [tsum_eq_sum (s := F)]
  · exact Finset.sum_congr rfl fun n hn => indicator_of_mem (Finset.mem_coe.2 hn) a
  · intro n hn
    exact indicator_of_notMem (by simpa using hn) a

lemma pay_singleton (a : ℕ → ℝ) (n : ℕ) : pay a {n} = a n := by
  have := pay_finset a {n}
  simpa using this

lemma pay_Ioi (hs : Summable a) (n : ℕ) : pay a (Ioi n) = ∑' k, a (k + (n + 1)) := by
  unfold pay
  rw [← (hs.indicator (Ioi n)).sum_add_tsum_nat_add (n + 1)]
  have h1 : ∑ i ∈ Finset.range (n + 1), (Ioi n).indicator a i = 0 := by
    refine Finset.sum_eq_zero fun i hi => indicator_of_notMem ?_ a
    have := Finset.mem_range.1 hi
    simp only [mem_Ioi]
    omega
  rw [h1, zero_add]
  congr 1
  funext k
  refine indicator_of_mem ?_ a
  simp only [mem_Ioi]
  omega

/-- A set which contains `n` pays at least what it takes before `n`, and `a n`. -/
lemma le_pay_of_mem (h0 : ∀ n, 0 ≤ a n) (hs : Summable a) {A : Set ℕ} {n : ℕ} (hn : n ∈ A) :
    pay a (A ∩ Iio n) + a n ≤ pay a A := by
  have hd : Disjoint (A ∩ Iio n) {n} := by
    rw [disjoint_singleton_right]
    exact fun h => lt_irrefl n h.2
  rw [← pay_singleton a n, ← pay_union hs hd]
  exact pay_mono h0 hs (union_subset inter_subset_left (singleton_subset_iff.2 hn))

lemma subset_of_notMem {A : Set ℕ} {n : ℕ} (hn : n ∉ A) : A ⊆ (A ∩ Iio n) ∪ Ioi n := by
  intro m hm
  rcases lt_trichotomy m n with h | h | h
  · exact Or.inl ⟨hm, h⟩
  · exact absurd (h ▸ hm) hn
  · exact Or.inr h

lemma disjoint_below (A : Set ℕ) (n : ℕ) : Disjoint (A ∩ Iio n) (Ioi n) := by
  rw [Set.disjoint_left]
  intro m hm hm'
  exact lt_irrefl n (lt_trans hm' hm.2)

/-- A set without `n` pays at most what it takes before `n`, and all coins after `n`. -/
lemma pay_le_of_notMem (h0 : ∀ n, 0 ≤ a n) (hs : Summable a) {A : Set ℕ} {n : ℕ} (hn : n ∉ A) :
    pay a A ≤ pay a (A ∩ Iio n) + pay a (Ioi n) := by
  rw [← pay_union hs (disjoint_below A n)]
  exact pay_mono h0 hs (subset_of_notMem hn)

lemma first_difference {A B : Set ℕ} (h : A ≠ B) :
    ∃ n, A ∩ Iio n = B ∩ Iio n ∧ (n ∈ A ∧ n ∉ B ∨ n ∈ B ∧ n ∉ A) := by
  classical
  have hex : ∃ n, ¬(n ∈ A ↔ n ∈ B) := by
    by_contra hc
    exact h (Set.ext fun n => not_not.1 fun hn => hc ⟨n, hn⟩)
  refine ⟨Nat.find hex, ?_, ?_⟩
  · ext m
    constructor
    · rintro ⟨hm, hlt⟩
      exact ⟨(not_not.1 (Nat.find_min hex hlt)).1 hm, hlt⟩
    · rintro ⟨hm, hlt⟩
      exact ⟨(not_not.1 (Nat.find_min hex hlt)).2 hm, hlt⟩
  · have := Nat.find_spec hex
    tauto

end Sums

/-! ### The order of positive terms -/

/-- least-bound-order -/
theorem least_bound_order (a : ℕ → ℝ) (B : ℝ) (h0 : ∀ i, 0 < a i)
    (hB : ∀ F : Finset ℕ, ∑ i ∈ F, a i ≤ B) :
    ∃ S : ℝ, IsLUB (range fun F : Finset ℕ => ∑ i ∈ F, a i) S ∧
      IsLUB (range fun n : ℕ => ∑ i ∈ Finset.range n, a i) S ∧
      ∀ σ : ℕ ≃ ℕ, Tendsto (fun n => ∑ i ∈ Finset.range n, a (σ i)) atTop (𝓝 S) := by
  have hs : Summable a := summable_of_sum_le (fun i => (h0 i).le) hB
  refine ⟨∑' i, a i, ?_, ?_, fun σ => ?_⟩
  · exact isLUB_of_tendsto_atTop (fun F G h => Finset.sum_le_sum_of_subset_of_nonneg h
      fun i _ _ => (h0 i).le) hs.hasSum
  · exact isLUB_of_tendsto_atTop (fun m n h => Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.range_mono h) fun i _ _ => (h0 i).le) hs.hasSum.tendsto_sum_nat
  · exact ((σ.hasSum_iff).2 hs.hasSum).tendsto_sum_nat

/-! ### No hole -/

/-- What is left of `x` after deciding about the first `n` coins, taking each that still fits. -/
noncomputable def rest (a : ℕ → ℝ) (x : ℝ) : ℕ → ℝ
  | 0 => x
  | n + 1 => if a n ≤ rest a x n then rest a x n - a n else rest a x n

lemma greedy (a : ℕ → ℝ) (x : ℝ) (h0 : ∀ n, 0 < a n) (hl : Tendsto a atTop (𝓝 0)) (hx : 0 ≤ x)
    (htot : ENNReal.ofReal x ≤ ∑' n, ENNReal.ofReal (a n))
    (htail : ∀ n, ENNReal.ofReal (a n) ≤ ∑' k, ENNReal.ofReal (a (n + 1 + k))) :
    ∃ A : Set ℕ, HasSum (A.indicator a) x := by
  classical
  set q := rest a x with hq
  set A : Set ℕ := {n | a n ≤ q n} with hA
  have hsucc : ∀ n, q (n + 1) = q n - A.indicator a n := by
    intro n
    have hstep : q (n + 1) = if a n ≤ q n then q n - a n else q n := by
      rw [hq]; rfl
    rw [hstep]
    by_cases h : a n ≤ q n
    · rw [ite_eq_left h, indicator_of_mem (show n ∈ A from h)]
    · rw [ite_eq_right h, indicator_of_notMem (show n ∉ A from h), sub_zero]
  have hnonneg : ∀ n, 0 ≤ q n := by
    intro n
    induction n with
    | zero => simpa [hq, rest] using hx
    | succ n ih =>
      rw [hsucc]
      by_cases h : n ∈ A
      · rw [indicator_of_mem h]
        exact sub_nonneg.2 h
      · rw [indicator_of_notMem h, sub_zero]
        exact ih
  have hind : ∀ n, 0 ≤ A.indicator a n := fun n => indicator_nonneg (fun k _ => (h0 k).le) n
  have hanti : Antitone q := antitone_nat_of_succ_le fun n => by
    rw [hsucc]; linarith [hind n]
  have hsum : ∀ n, ∑ i ∈ Finset.range n, A.indicator a i = x - q n := by
    intro n
    induction n with
    | zero => simp [hq, rest]
    | succ n ih => rw [Finset.sum_range_succ, ih, hsucc]; ring
  have hbdd : BddBelow (range q) := ⟨0, by rintro _ ⟨n, rfl⟩; exact hnonneg n⟩
  have hlim : Tendsto q atTop (𝓝 (⨅ n, q n)) := tendsto_atTop_ciInf hanti hbdd
  set r := ⨅ n, q n with hr
  have hr0 : 0 ≤ r := le_ciInf hnonneg
  have hrle : ∀ n, r ≤ q n := fun n => ciInf_le hbdd n
  have hrz : r = 0 := by
    by_cases hinf : ∀ N, ∃ n, N ≤ n ∧ n ∉ A
    · refine le_antisymm ?_ hr0
      by_contra hpos
      push Not at hpos
      obtain ⟨N, hN⟩ := eventually_atTop.1 (hl.eventually (gt_mem_nhds hpos))
      obtain ⟨n, hn, hnA⟩ := hinf N
      have h1 : q n < a n := not_le.1 hnA
      exact absurd (hN n hn) (not_lt.2 ((hrle n).trans h1.le))
    · push Not at hinf
      obtain ⟨N, hN⟩ := hinf
      have hex : ∃ M, ∀ n, M ≤ n → n ∈ A := ⟨N, hN⟩
      have hM : ∀ n, Nat.find hex ≤ n → n ∈ A := Nat.find_spec hex
      rcases Nat.eq_zero_or_pos (Nat.find hex) with h | h
      · have hall : ∀ n, n ∈ A := fun n => hM n (by omega)
        have hpart : ∀ n, ∑ i ∈ Finset.range n, a i = x - q n := by
          intro n
          rw [← hsum n]
          exact Finset.sum_congr rfl fun i _ => (indicator_of_mem (hall i) a).symm
        have hs : Summable a := by
          refine summable_of_sum_range_le (c := x) (fun n => (h0 n).le) fun n => ?_
          rw [hpart]; linarith [hnonneg n]
        have h1 : ∑' n, a n = x - r :=
          tendsto_nhds_unique hs.hasSum.tendsto_sum_nat
            ((tendsto_const_nhds.sub hlim).congr fun n => (hpart n).symm)
        have h2 : x ≤ ∑' n, a n := by
          rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => (h0 n).le) hs] at htot
          exact (ENNReal.ofReal_le_ofReal_iff (tsum_nonneg fun n => (h0 n).le)).1 htot
        linarith
      · exfalso
        obtain ⟨L, hL⟩ : ∃ L, Nat.find hex = L + 1 := ⟨Nat.find hex - 1, by omega⟩
        have hLA : L ∉ A := by
          intro hLA
          refine Nat.find_min hex (show L < Nat.find hex by omega) fun n hn => ?_
          rcases eq_or_lt_of_le hn with rfl | hlt
          · exact hLA
          · exact hM n (by omega)
        have hlt : q L < a L := not_le.1 hLA
        have hq1 : q (L + 1) = q L := by rw [hsucc, indicator_of_notMem hLA, sub_zero]
        have hpart : ∀ m, ∑ i ∈ Finset.range m, a (L + 1 + i) = q L - q (L + 1 + m) := by
          intro m
          induction m with
          | zero => simp [hq1]
          | succ m ih =>
            rw [Finset.sum_range_succ, ih, show L + 1 + (m + 1) = L + 1 + m + 1 by ring,
              hsucc (L + 1 + m), indicator_of_mem (hM _ (by omega))]
            ring
        have hbound : ∀ m, ∑ i ∈ Finset.range m, a (L + 1 + i) ≤ q L := fun m => by
          rw [hpart]; linarith [hnonneg (L + 1 + m)]
        have hs : Summable fun k => a (L + 1 + k) :=
          summable_of_sum_range_le (fun n => (h0 _).le) hbound
        have h1 : ∑' k, a (L + 1 + k) ≤ q L :=
          Real.tsum_le_of_sum_range_le (fun n => (h0 _).le) hbound
        have h2 : a L ≤ ∑' k, a (L + 1 + k) := by
          have := htail L
          rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => (h0 _).le) hs] at this
          exact (ENNReal.ofReal_le_ofReal_iff (tsum_nonneg fun n => (h0 _).le)).1 this
        linarith
  refine ⟨A, (hasSum_iff_tendsto_nat_of_nonneg hind x).2 ?_⟩
  have := (tendsto_const_nhds (x := x)).sub hlim
  rw [hrz, sub_zero] at this
  exact this.congr fun n => (hsum n).symm

/-- no-hole -/
theorem no_hole (a : ℕ → ℝ) (h0 : ∀ n, 0 < a n) (hmono : Antitone a)
    (hl : Tendsto a atTop (𝓝 0)) :
    (∀ x : ℝ, 0 ≤ x → ENNReal.ofReal x ≤ ∑' n, ENNReal.ofReal (a n) →
        ∃ A : Set ℕ, HasSum (A.indicator a) x) ↔
      ∀ n, ENNReal.ofReal (a n) ≤ ∑' k, ENNReal.ofReal (a (n + 1 + k)) := by
  constructor
  · intro H n
    by_contra hcon
    push Not at hcon
    have hne : ∑' k, ENNReal.ofReal (a (n + 1 + k)) ≠ ⊤ := ne_top_of_lt hcon
    have hst : Summable fun k => a (n + 1 + k) := by
      have := ENNReal.summable_toReal hne
      simpa only [ENNReal.toReal_ofReal (h0 _).le] using this
    have hs : Summable a := by
      rw [← summable_nat_add_iff (n + 1)]
      exact hst.congr fun k => by rw [add_comm]
    set r := ∑' k, a (n + 1 + k) with hr
    have hr0 : 0 ≤ r := tsum_nonneg fun k => (h0 _).le
    have hra : r < a n := by
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun k => (h0 _).le) hst] at hcon
      exact (ENNReal.ofReal_lt_ofReal_iff (h0 n)).1 hcon
    set x := (r + a n) / 2 with hx
    have hx1 : r < x := by rw [hx]; linarith
    have hx2 : x < a n := by rw [hx]; linarith
    have htot : ENNReal.ofReal x ≤ ∑' n, ENNReal.ofReal (a n) := by
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun k => (h0 _).le) hs]
      exact ENNReal.ofReal_le_ofReal (hx2.le.trans (hs.le_tsum n fun k _ => (h0 k).le))
    obtain ⟨A, hA⟩ := H x (hr0.trans hx1.le) htot
    have hpay : pay a A = x := pay_eq_of_hasSum hA
    by_cases hc : ∃ i ∈ A, i ≤ n
    · obtain ⟨i, hiA, hin⟩ := hc
      have h1 : a i ≤ pay a A := by
        rw [← pay_singleton a i]
        exact pay_mono (fun k => (h0 k).le) hs (singleton_subset_iff.2 hiA)
      linarith [hmono hin]
    · have hsub : A ⊆ Ioi n := by
        intro i hi
        exact mem_Ioi.2 (not_le.1 fun h => hc ⟨i, hi, h⟩)
      have h1 := pay_mono (fun k => (h0 k).le) hs hsub
      rw [pay_Ioi hs] at h1
      have h2 : ∑' k, a (k + (n + 1)) = r := by
        rw [hr]
        exact tsum_congr fun k => by rw [add_comm]
      linarith
  · intro htail x hx htot
    exact greedy a x h0 hl hx htot htail

/-! ### The purse of halves -/

/-- The coin `1 / 2 ^ (n + 1)`. -/
noncomputable def half (n : ℕ) : ℝ := (1 / 2) ^ (n + 1)

lemma half_pos (n : ℕ) : 0 < half n := by unfold half; positivity

lemma half_hasSum_tail (n : ℕ) : HasSum (fun k => half (n + 1 + k)) (half n) := by
  have h := (hasSum_geometric_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num) (by norm_num)).mul_left
    ((1 / 2 : ℝ) ^ (n + 2))
  convert h using 1
  · funext k; unfold half; rw [← pow_add]; congr 1; omega
  · unfold half; rw [pow_succ _ (n + 1)]; ring

lemma half_hasSum : HasSum half 1 := by
  have h := (hasSum_geometric_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num) (by norm_num)).mul_left
    ((1 / 2 : ℝ))
  convert h using 1
  · funext k; unfold half; rw [pow_succ']
  · norm_num

lemma half_summable : Summable half := half_hasSum.summable

lemma half_Ioi (n : ℕ) : pay half (Ioi n) = half n := by
  rw [pay_Ioi half_summable, ← (half_hasSum_tail n).tsum_eq]
  exact tsum_congr fun k => by rw [add_comm]

/-- Two different sets with the same sum: one is finite and not empty, the other one replaces its
last coin by all later ones. -/
lemma half_two {A B : Set ℕ} {n : ℕ} (hag : A ∩ Iio n = B ∩ Iio n) (hA : n ∈ A) (hB : n ∉ B)
    (heq : pay half A = pay half B) :
    A = (A ∩ Iio n) ∪ {n} ∧ B = (A ∩ Iio n) ∪ Ioi n := by
  have h0 : ∀ n, 0 ≤ half n := fun n => (half_pos n).le
  have h1 := le_pay_of_mem h0 half_summable hA
  have h2 := pay_le_of_notMem h0 half_summable hB
  rw [← hag, half_Ioi] at h2
  have hd : Disjoint (A ∩ Iio n) {n} := by
    rw [disjoint_singleton_right]
    exact fun h => lt_irrefl n h.2
  have hsubA : (A ∩ Iio n) ∪ {n} ⊆ A :=
    union_subset inter_subset_left (singleton_subset_iff.2 hA)
  have hsubB : B ⊆ (A ∩ Iio n) ∪ Ioi n := by
    rw [hag]; exact subset_of_notMem hB
  have e1 : pay half ((A ∩ Iio n) ∪ {n}) = pay half (A ∩ Iio n) + half n := by
    rw [pay_union half_summable hd, pay_singleton]
  have e2 : pay half ((A ∩ Iio n) ∪ Ioi n) = pay half (A ∩ Iio n) + half n := by
    rw [pay_union half_summable (disjoint_below A n), half_Ioi]
  constructor
  · refine Subset.antisymm (fun m hm => ?_) hsubA
    by_contra hm'
    have := pay_strict half_pos half_summable hsubA hm hm'
    linarith
  · refine Subset.antisymm hsubB (fun m hm => ?_)
    by_contra hm'
    have := pay_strict half_pos half_summable hsubB hm hm'
    linarith

lemma half_finite_other (F : Finset ℕ) (hF : F.Nonempty) :
    ∃ G : Set ℕ, G.Infinite ∧ pay half G = pay half ↑F ∧
      ∀ B : Set ℕ, pay half B = pay half ↑F → B = ↑F ∨ B = G := by
  set n := F.max' hF with hn
  have hnF : n ∈ F := F.max'_mem hF
  set G : Set ℕ := ((F : Set ℕ) ∩ Iio n) ∪ Ioi n with hG
  have hFsplit : (F : Set ℕ) = ((F : Set ℕ) ∩ Iio n) ∪ {n} := by
    refine Subset.antisymm (fun m hm => ?_)
      (union_subset inter_subset_left (singleton_subset_iff.2 (by exact_mod_cast hnF)))
    rcases lt_or_eq_of_le (F.le_max' m (by exact_mod_cast hm)) with h | h
    · exact Or.inl ⟨hm, h⟩
    · exact Or.inr h
  have hGinf : G.Infinite := (Ioi_infinite n).mono subset_union_right
  refine ⟨G, hGinf, ?_, fun B hB => ?_⟩
  · have hd : Disjoint ((F : Set ℕ) ∩ Iio n) {n} := by
      rw [disjoint_singleton_right]
      exact fun h => lt_irrefl n h.2
    conv_rhs => rw [hFsplit]
    rw [hG, pay_union half_summable (disjoint_below _ n), pay_union half_summable hd, half_Ioi,
      pay_singleton]
  · by_cases h : B = ↑F
    · exact Or.inl h
    right
    obtain ⟨m, hag, ⟨hm, hm'⟩ | ⟨hm, hm'⟩⟩ := first_difference (Ne.symm h)
    · obtain ⟨hA, hB'⟩ := half_two hag hm hm' hB.symm
      have hmn : m = n := by
        have hmF : m ∈ F := by exact_mod_cast hm
        refine le_antisymm (F.le_max' m hmF) (le_of_not_gt fun hlt => ?_)
        have hnm : n ∈ (F : Set ℕ) := by exact_mod_cast hnF
        rw [hA] at hnm
        rcases hnm with h1 | h1
        · exact absurd h1.2 (not_lt.2 hlt.le)
        · exact absurd h1 (ne_of_gt hlt)
      rw [hmn] at hB'
      exact hB'
    · obtain ⟨_, hF'⟩ := half_two hag.symm hm hm' hB
      have : (F : Set ℕ).Infinite := by
        rw [hF']
        exact (Ioi_infinite m).mono subset_union_right
      exact absurd F.finite_toSet this

/-- halves -/
theorem halves (x : ℝ) (hx : x ∈ Icc (0 : ℝ) 1) :
    (∃ A : Set ℕ, HasSum (A.indicator half) x) ∧
      ((∃ F : Finset ℕ, F.Nonempty ∧ ∑ n ∈ F, half n = x) →
        {A : Set ℕ | HasSum (A.indicator half) x}.encard = 2) ∧
      ((¬∃ F : Finset ℕ, F.Nonempty ∧ ∑ n ∈ F, half n = x) →
        {A : Set ℕ | HasSum (A.indicator half) x}.encard = 1) := by
  have hiff : ∀ A : Set ℕ, HasSum (A.indicator half) x ↔ pay half A = x := fun A =>
    ⟨pay_eq_of_hasSum, fun h => h ▸ pay_hasSum half_summable A⟩
  have hex : ∃ A : Set ℕ, HasSum (A.indicator half) x := by
    refine greedy half x half_pos ?_ hx.1 ?_ fun n => ?_
    · exact half_summable.tendsto_atTop_zero
    · rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => (half_pos n).le) half_summable,
        half_hasSum.tsum_eq]
      exact ENNReal.ofReal_le_ofReal hx.2
    · rw [← ENNReal.ofReal_tsum_of_nonneg (fun k => (half_pos _).le)
        (half_hasSum_tail n).summable, (half_hasSum_tail n).tsum_eq]
  refine ⟨hex, ?_, ?_⟩
  · rintro ⟨F, hF, hFx⟩
    rw [← pay_finset half F] at hFx
    obtain ⟨G, hG, hGsum, honly⟩ := half_finite_other F hF
    have hne : (F : Set ℕ) ≠ G := fun h => hG (h ▸ F.finite_toSet)
    have hset : {A : Set ℕ | HasSum (A.indicator half) x} = {(F : Set ℕ), G} := by
      ext B
      rw [mem_ofPred_eq, hiff, mem_insert_iff, mem_singleton_iff]
      constructor
      · intro h
        exact honly B (h.trans hFx.symm)
      · rintro (rfl | rfl)
        · exact hFx
        · rw [hGsum, hFx]
    rw [hset, encard_pair hne]
  · intro hno
    obtain ⟨A, hA⟩ := hex
    rw [encard_eq_one]
    refine ⟨A, Subset.antisymm (fun B hB => ?_) (singleton_subset_iff.2 hA)⟩
    rw [mem_singleton_iff]
    by_contra hne
    have hAp := (hiff A).1 hA
    have hBp := (hiff B).1 hB
    have key : ∀ C D : Set ℕ, pay half C = x → pay half D = x → ∀ n, C ∩ Iio n = D ∩ Iio n →
        n ∈ C → n ∉ D → False := by
      intro C D hC hD n hag hn hn'
      obtain ⟨hC', _⟩ := half_two hag hn hn' (hC.trans hD.symm)
      have hfin : C.Finite := by
        rw [hC']
        exact ((finite_Iio n).subset inter_subset_right).union (finite_singleton n)
      apply hno
      refine ⟨hfin.toFinset, ⟨n, by simpa using hn⟩, ?_⟩
      rw [← pay_finset, hfin.coe_toFinset, hC]
    obtain ⟨n, hag, ⟨hn, hn'⟩ | ⟨hn, hn'⟩⟩ := first_difference hne
    · exact key B A hBp hAp n hag hn hn'
    · exact key A B hAp hBp n hag.symm hn hn'

/-! ### The harmonic purse is slow -/

lemma sum_le_first (F : Finset ℕ) (h1 : ∀ n ∈ F, 1 ≤ n) :
    ∑ n ∈ F, (1 : ℝ) / n ≤ ∑ i ∈ Finset.range F.card, (1 : ℝ) / (i + 1 : ℕ) := by
  induction F using Finset.induction_on_max with
  | empty => simp
  | insert m s hlt ih =>
    have hm : m ∉ s := fun h => lt_irrefl m (hlt m h)
    have hcard : s.card + 1 ≤ m := by
      have hsub : s ⊆ Finset.Ico 1 m := fun k hk =>
        Finset.mem_Ico.2 ⟨h1 k (Finset.mem_insert_of_mem hk), hlt k hk⟩
      have := Finset.card_le_card hsub
      have := h1 m (Finset.mem_insert_self _ _)
      rw [Nat.card_Ico] at *
      omega
    rw [Finset.sum_insert hm, Finset.card_insert_of_notMem hm, Finset.sum_range_succ, add_comm]
    refine add_le_add (ih fun n hn => h1 n (Finset.mem_insert_of_mem hn)) ?_
    exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast hcard)

lemma harmonic_blocks (k : ℕ) :
    ∑ i ∈ Finset.range (2 ^ k - 1), (1 : ℝ) / (i + 1 : ℕ) ≤ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hp : 1 ≤ 2 ^ k := Nat.one_le_two_pow
    have hsplit : 2 ^ (k + 1) - 1 = (2 ^ k - 1) + 2 ^ k := by
      rw [pow_succ]; omega
    have hblock : ∑ i ∈ Finset.range (2 ^ k), (1 : ℝ) / (2 ^ k - 1 + i + 1 : ℕ) ≤ 1 := by
      have h : ∀ i ∈ Finset.range (2 ^ k),
          (1 : ℝ) / (2 ^ k - 1 + i + 1 : ℕ) ≤ 1 / ((2 ^ k : ℕ) : ℝ) := by
        intro i _
        refine one_div_le_one_div_of_le (by positivity) ?_
        exact Nat.cast_le.2 (by omega)
      refine (Finset.sum_le_sum h).trans ?_
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one_div,
        div_self (by positivity)]
    rw [hsplit, Finset.sum_range_add, Nat.cast_add, Nat.cast_one]
    exact add_le_add ih hblock

lemma harmonic_power (F : Finset ℕ) (h1 : ∀ n ∈ F, 1 ≤ n) (k : ℕ) (hk : F.card = 2 ^ k)
    (hk0 : k ≠ 0) : ∑ n ∈ F, (1 : ℝ) / n < k + 1 := by
  have h := sum_le_first F h1
  have hp : 1 ≤ 2 ^ k := Nat.one_le_two_pow
  rw [hk, show 2 ^ k = (2 ^ k - 1) + 1 by omega, Finset.sum_range_succ,
    show 2 ^ k - 1 + 1 = 2 ^ k by omega] at h
  have h2 : (1 : ℝ) / (2 ^ k : ℕ) < 1 := by
    rw [Nat.cast_pow, Nat.cast_ofNat, div_lt_one (by positivity)]
    exact one_lt_pow₀ one_lt_two hk0
  exact h.trans_lt (add_lt_add_of_le_of_lt (harmonic_blocks k) h2)

/-- harmonic-slow -/
theorem harmonic_slow (F : Finset ℕ) (h1 : ∀ n ∈ F, 1 ≤ n) (hc : F.card = 2 ^ 99) :
    ∑ n ∈ F, (1 : ℝ) / n < 100 := by
  refine (harmonic_power F h1 99 hc (Nat.succ_ne_zero 98)).trans_le (le_of_eq ?_)
  rw [Nat.cast_ofNat]
  norm_num

/-! ### The greedy rule for a fraction ends -/

/-- The denominator of the largest unit fraction not exceeding `r`. -/
def coin (r : ℚ) : ℕ := ⌈r⁻¹⌉₊

/-- One step of the rule. -/
def step (r : ℚ) : ℚ := if r = 0 then 0 else r - 1 / (coin r : ℚ)

lemma coin_least {r : ℚ} (hr : 0 < r) : IsLeast {n : ℕ | 0 < n ∧ (1 : ℚ) / n ≤ r} (coin r) := by
  have hpos : 0 < coin r := Nat.ceil_pos.2 (inv_pos.2 hr)
  constructor
  · refine ⟨hpos, ?_⟩
    have h : r⁻¹ ≤ (coin r : ℚ) := Nat.le_ceil _
    rw [one_div]
    exact inv_le_of_inv_le₀ hr h
  · rintro n ⟨hn, h⟩
    refine Nat.ceil_le.2 ?_
    have hn' : (0 : ℚ) < n := by exact_mod_cast hn
    rw [one_div] at h
    exact inv_le_of_inv_le₀ hn' h

lemma greedy_fraction (p q : ℕ) (hq : 0 < q) (hpq : p < q) :
    ∃ m ≤ p, step^[m] ((p : ℚ) / q) = 0 ∧
      (∀ k < m, 0 < step^[k] ((p : ℚ) / q)) ∧
      (∀ k < m, (p : ℚ) / q < 1) ∧
      ∀ j k, j < k → k < m → coin (step^[j] ((p : ℚ) / q)) < coin (step^[k] ((p : ℚ) / q)) := by
  induction p using Nat.strong_induction_on generalizing q with
  | _ p ih =>
    have hqQ : (0 : ℚ) < q := by exact_mod_cast hq
    rcases Nat.eq_zero_or_pos p with rfl | hp
    · exact ⟨0, le_rfl, by simp, by simp, by simp, fun j k _ h => absurd h (Nat.not_lt_zero _)⟩
    have hpQ : (0 : ℚ) < p := by exact_mod_cast hp
    set r : ℚ := (p : ℚ) / q with hr
    have hr0 : 0 < r := by positivity
    have hr1 : r < 1 := by
      rw [hr, div_lt_one hqQ]; exact_mod_cast hpq
    set n := coin r with hn
    have hn0 : 0 < n := (coin_least hr0).1.1
    have hnle : (1 : ℚ) / n ≤ r := (coin_least hr0).1.2
    have hn2 : 2 ≤ n := by
      by_contra h
      have h1 : n = 1 := by omega
      rw [h1] at hnle
      simp at hnle
      linarith
    have hnQ : (2 : ℚ) ≤ n := by exact_mod_cast hn2
    have hprev : r < 1 / ((n : ℚ) - 1) := by
      by_contra h
      push Not at h
      have hm : n - 1 ∈ {k : ℕ | 0 < k ∧ (1 : ℚ) / k ≤ r} := by
        refine ⟨by omega, ?_⟩
        rw [Nat.cast_sub (by omega), Nat.cast_one]
        exact h
      have h2 : n ≤ n - 1 := (coin_least hr0).2 hm
      omega
    have hle : q ≤ p * n := by
      have h : (q : ℚ) ≤ p * n := by
        rw [hr, div_le_div_iff₀ (by linarith) hqQ] at hnle
        linarith
      exact_mod_cast h
    have hlt : p * n - q < p := by
      have h : (p : ℚ) * n < q + p := by
        rw [hr, div_lt_div_iff₀ hqQ (by linarith)] at hprev
        linarith
      have h' : p * n < q + p := by exact_mod_cast h
      omega
    have hstep : step r = ((p * n - q : ℕ) : ℚ) / ((q * n : ℕ) : ℚ) := by
      unfold step
      rw [ite_eq_right hr0.ne', ← hn, hr, Nat.cast_sub hle]
      have : (n : ℚ) ≠ 0 := by positivity
      push_cast
      field_simp
    have hq' : 0 < q * n := Nat.mul_pos hq hn0
    have hp'q' : p * n - q < q * n := by
      refine lt_of_lt_of_le (hlt.trans hpq) ?_
      exact Nat.le_mul_of_pos_right q hn0
    obtain ⟨m, hm, hzero, hpos, _, hinc⟩ := ih (p * n - q) hlt (q * n) hq' hp'q'
    rw [← hstep] at hzero hpos hinc
    have hsmall : step r < 1 / (n : ℚ) := by
      have h1 : step r = r - 1 / (n : ℚ) := by
        unfold step
        rw [ite_eq_right hr0.ne', ← hn]
      have h2 : 1 / ((n : ℚ) - 1) - 1 / n ≤ 1 / n := by
        have hn1 : (0 : ℚ) < n - 1 := by linarith
        rw [div_sub_div _ _ hn1.ne' (by positivity), div_le_div_iff₀ (by positivity)
          (by positivity)]
        nlinarith
      rw [h1]; linarith
    refine ⟨m + 1, by omega, ?_, ?_, fun _ _ => hr1, ?_⟩
    · rw [Function.iterate_succ_apply]; exact hzero
    · intro k hk
      cases k with
      | zero => exact hr0
      | succ k => rw [Function.iterate_succ_apply]; exact hpos k (by omega)
    · intro j k hjk hk
      cases k with
      | zero => omega
      | succ k =>
        cases j with
        | succ j =>
          rw [Function.iterate_succ_apply, Function.iterate_succ_apply]
          exact hinc j k (by omega) (by omega)
        | zero =>
          have h0 : n < coin (step r) := by
            have hs0 : 0 < step r := hpos 0 (by omega)
            refine Nat.lt_ceil.2 ?_
            rw [one_div] at hsmall
            exact (lt_inv_comm₀ hs0 (by positivity)).1 hsmall
          rw [Function.iterate_zero_apply, ← hn, Function.iterate_succ_apply]
          cases k with
          | zero => exact h0
          | succ k => exact h0.trans (hinc 0 (k + 1) (by omega) (by omega))

/-- greedy-ends -/
theorem greedy_ends (p q : ℕ) (_hp : 0 < p) (hq : 0 < q) (h1 : (p : ℚ) / q < 1) :
    (∀ r : ℚ, 0 < r → IsLeast {n : ℕ | 0 < n ∧ (1 : ℚ) / n ≤ r} (coin r)) ∧
    ∃ m ≤ p, step^[m] ((p : ℚ) / q) = 0 ∧
      (∀ k < m, 0 < step^[k] ((p : ℚ) / q)) ∧
      ∀ j k, j < k → k < m → coin (step^[j] ((p : ℚ) / q)) ≠ coin (step^[k] ((p : ℚ) / q)) := by
  have hpq : p < q := by
    have hqQ : (0 : ℚ) < q := by exact_mod_cast hq
    rw [div_lt_one hqQ] at h1
    exact_mod_cast h1
  obtain ⟨m, hm, hz, hpos, _, hinc⟩ := greedy_fraction p q hq hpq
  exact ⟨fun r hr => coin_least hr, m, hm, hz, hpos, fun j k hjk hk => (hinc j k hjk hk).ne⟩

/-! ### Reciprocals of squares -/

lemma telescope (n : ℕ) :
    HasSum (fun k : ℕ => 1 / (((n + 3 + k : ℕ) : ℝ) * ((n + 4 + k : ℕ) : ℝ)))
      (1 / ((n + 3 : ℕ) : ℝ)) := by
  set f : ℕ → ℝ := fun k => 1 / ((n + 3 + k : ℕ) : ℝ) with hf
  have hterm : ∀ k : ℕ, 1 / (((n + 3 + k : ℕ) : ℝ) * ((n + 4 + k : ℕ) : ℝ)) = f k - f (k + 1) := by
    intro k
    have h1 : ((n + 3 + k : ℕ) : ℝ) ≠ 0 := by positivity
    have h2 : ((n + 4 + k : ℕ) : ℝ) ≠ 0 := by positivity
    simp only [hf]
    rw [show n + 3 + (k + 1) = n + 4 + k by ring, div_sub_div _ _ h1 h2]
    congr 1
    push_cast; ring
  refine (hasSum_iff_tendsto_nat_of_nonneg (fun k => by positivity) _).2 ?_
  have hsum : ∀ N, ∑ k ∈ Finset.range N, 1 / (((n + 3 + k : ℕ) : ℝ) * ((n + 4 + k : ℕ) : ℝ))
      = f 0 - f N := by
    intro N
    rw [Finset.sum_congr rfl fun k _ => hterm k, Finset.sum_range_sub']
  simp only [hsum]
  have hlim : Tendsto f atTop (𝓝 0) := by
    have h := (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (tendsto_add_atTop_nat (n + 3))
    refine h.congr fun k => ?_
    simp only [hf, Function.comp, add_comm]
  have := (tendsto_const_nhds (x := f 0)).sub hlim
  rw [sub_zero] at this
  simpa only [hf, add_zero] using this

/-- squares -/
theorem squares :
    {x : ℝ | ∃ A : Set ℕ, HasSum (A.indicator fun n : ℕ => 1 / ((n + 1 : ℕ) : ℝ) ^ 2) x} =
      Icc 0 (Real.pi ^ 2 / 6 - 1) ∪ Icc 1 (Real.pi ^ 2 / 6) := by
  set c : ℕ → ℝ := fun n => 1 / ((n + 1 : ℕ) : ℝ) ^ 2 with hc
  set b : ℕ → ℝ := fun n => 1 / ((n + 2 : ℕ) : ℝ) ^ 2 with hb
  have hb0 : ∀ n, 0 < b n := fun n => by simp only [hb]; positivity
  have hbsum : HasSum b (Real.pi ^ 2 / 6 - 1) := by
    have h := (hasSum_nat_add_iff' 2).2 hasSum_zeta_two
    have h2 : ∑ i ∈ Finset.range 2, (1 : ℝ) / (i : ℝ) ^ 2 = 1 := by
      simp [Finset.sum_range_succ]
    rw [h2] at h
    exact h
  have hbs := hbsum.summable
  have htail : ∀ n, b n ≤ ∑' k, b (n + 1 + k) := by
    intro n
    have h1 : b n ≤ 1 / ((n + 3 : ℕ) : ℝ) := by
      simp only [hb]
      refine one_div_le_one_div_of_le (by positivity) ?_
      have : n + 3 ≤ (n + 2) ^ 2 := by nlinarith
      exact_mod_cast this
    refine h1.trans ?_
    have hs' : Summable fun k => b (n + 1 + k) := by
      have := (summable_nat_add_iff (n + 1)).2 hbs
      exact this.congr fun k => by rw [add_comm]
    rw [← (telescope n).tsum_eq]
    refine Summable.tsum_le_tsum (fun k => ?_) (telescope n).summable hs'
    simp only [hb]
    rw [show n + 1 + k + 2 = n + 3 + k by ring, sq]
    refine one_div_le_one_div_of_le (by positivity) ?_
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    exact_mod_cast (show n + 3 + k ≤ n + 4 + k by omega)
  have hbrange : ∀ y : ℝ, (∃ B : Set ℕ, HasSum (B.indicator b) y) ↔
      y ∈ Icc 0 (Real.pi ^ 2 / 6 - 1) := by
    intro y
    constructor
    · rintro ⟨B, hB⟩
      refine ⟨hB.nonneg fun n => indicator_nonneg (fun k _ => (hb0 k).le) n, ?_⟩
      exact hasSum_le (fun n => indicator_le_self' (fun k _ => (hb0 k).le) n) hB hbsum
    · rintro ⟨hy0, hy1⟩
      refine greedy b y hb0 hbs.tendsto_atTop_zero hy0 ?_ fun n => ?_
      · rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => (hb0 n).le) hbs, hbsum.tsum_eq]
        exact ENNReal.ofReal_le_ofReal hy1
      · have hs' : Summable fun k => b (n + 1 + k) := by
          have := (summable_nat_add_iff (n + 1)).2 hbs
          exact this.congr fun k => by rw [add_comm]
        rw [← ENNReal.ofReal_tsum_of_nonneg (fun k => (hb0 _).le) hs']
        exact ENNReal.ofReal_le_ofReal (htail n)
  have hc0 : c 0 = 1 := by simp [hc]
  have hshift : ∀ (A : Set ℕ), ((fun n => A.indicator c (n + 1)) : ℕ → ℝ) =
      {n | n + 1 ∈ A}.indicator b := by
    intro A
    funext n
    by_cases h : n + 1 ∈ A
    · rw [indicator_of_mem h, indicator_of_mem (show n ∈ {n | n + 1 ∈ A} from h)]
    · rw [indicator_of_notMem h, indicator_of_notMem (show n ∉ {n | n + 1 ∈ A} from h)]
  have hsplit : ∀ (A : Set ℕ) (x : ℝ), HasSum (A.indicator c) x ↔
      HasSum ({n | n + 1 ∈ A}.indicator b) (x - A.indicator c 0) := by
    intro A x
    have h := (hasSum_nat_add_iff' (f := A.indicator c) 1 (g := x)).symm
    simp only [Finset.sum_range_one] at h
    rw [h, hshift A]
  ext x
  rw [mem_ofPred_eq, mem_union]
  constructor
  · rintro ⟨A, hA⟩
    have h := (hbrange _).1 ⟨_, (hsplit A x).1 hA⟩
    by_cases h0 : 0 ∈ A
    · rw [indicator_of_mem h0, hc0] at h
      exact Or.inr ⟨by linarith [h.1], by linarith [h.2]⟩
    · rw [indicator_of_notMem h0, sub_zero] at h
      exact Or.inl h
  · rintro (hx | hx)
    · obtain ⟨B, hB⟩ := (hbrange x).2 hx
      refine ⟨Nat.succ '' B, (hsplit _ _).2 ?_⟩
      have h1 : {n | n + 1 ∈ Nat.succ '' B} = B := by
        ext n; simp
      have h2 : (0 : ℕ) ∉ Nat.succ '' B := by simp
      rw [h1, indicator_of_notMem h2, sub_zero]
      exact hB
    · obtain ⟨B, hB⟩ := (hbrange (x - 1)).2 ⟨by linarith [hx.1], by linarith [hx.2]⟩
      refine ⟨insert 0 (Nat.succ '' B), (hsplit _ _).2 ?_⟩
      have h1 : {n | n + 1 ∈ insert 0 (Nat.succ '' B)} = B := by
        ext n; simp
      rw [h1, indicator_of_mem (mem_insert _ _), hc0]
      exact hB

/-! ### Dust -/

section Dust

variable {a : ℕ → ℝ}

lemma dust_lt (h0 : ∀ n, 0 < a n) (hs : Summable a) (hgap : ∀ n, ∑' k, a (n + 1 + k) < a n)
    {A C : Set ℕ} {n : ℕ} (hag : A ∩ Iio n = C ∩ Iio n) (hA : n ∈ A) (hC : n ∉ C) :
    pay a C < pay a A := by
  have h1 := le_pay_of_mem (fun k => (h0 k).le) hs hA
  have h2 := pay_le_of_notMem (fun k => (h0 k).le) hs hC
  rw [← hag, pay_Ioi hs] at h2
  have h3 : ∑' k, a (k + (n + 1)) = ∑' k, a (n + 1 + k) := tsum_congr fun k => by rw [add_comm]
  linarith [hgap n]

lemma dust_injective (h0 : ∀ n, 0 < a n) (hs : Summable a)
    (hgap : ∀ n, ∑' k, a (n + 1 + k) < a n) : Function.Injective (pay a) := by
  intro A B h
  by_contra hne
  obtain ⟨n, hag, ⟨hn, hn'⟩ | ⟨hn, hn'⟩⟩ := first_difference hne
  · exact (dust_lt h0 hs hgap hag hn hn').ne' h
  · exact (dust_lt h0 hs hgap hag.symm hn hn').ne h

lemma dust_between (h0 : ∀ n, 0 < a n) (hs : Summable a)
    (hgap : ∀ n, ∑' k, a (n + 1 + k) < a n) {A B : Set ℕ} (h : pay a A < pay a B) :
    ∃ z, pay a A < z ∧ z < pay a B ∧ ∀ C : Set ℕ, pay a C ≠ z := by
  have hne : A ≠ B := fun e => by rw [e] at h; exact lt_irrefl _ h
  obtain ⟨n, hag, ⟨hn, hn'⟩ | ⟨hn, hn'⟩⟩ := first_difference hne
  · exact absurd (dust_lt h0 hs hgap hag hn hn') (not_lt.2 h.le)
  set s := pay a (A ∩ Iio n) with hsdef
  set t := pay a (Ioi n) with ht
  have htn : t < a n := by
    have h3 : ∑' k, a (k + (n + 1)) = ∑' k, a (n + 1 + k) := tsum_congr fun k => by rw [add_comm]
    rw [ht, pay_Ioi hs, h3]
    exact hgap n
  have hx : pay a A ≤ s + t := pay_le_of_notMem (fun k => (h0 k).le) hs hn'
  have hy : s + a n ≤ pay a B := by
    have := le_pay_of_mem (fun k => (h0 k).le) hs hn
    rwa [← hag] at this
  refine ⟨s + (t + a n) / 2, by linarith, by linarith, fun C hC => ?_⟩
  by_cases hCA : C ∩ Iio n = A ∩ Iio n
  · by_cases hnC : n ∈ C
    · have := le_pay_of_mem (fun k => (h0 k).le) hs hnC
      rw [hCA, ← hsdef] at this
      linarith
    · have := pay_le_of_notMem (fun k => (h0 k).le) hs hnC
      rw [hCA, ← hsdef, ← ht] at this
      linarith
  · have hex : ∃ m, m < n ∧ C ∩ Iio m = A ∩ Iio m ∧ (m ∈ C ∧ m ∉ A ∨ m ∈ A ∧ m ∉ C) := by
      have hne' : C ∩ Iio n ≠ A ∩ Iio n := hCA
      obtain ⟨m, hag', hd⟩ := first_difference hne'
      have hmn : m < n := by
        rcases hd with ⟨h1, _⟩ | ⟨h1, _⟩ <;> exact h1.2
      have hcut : ∀ S : Set ℕ, (S ∩ Iio n) ∩ Iio m = S ∩ Iio m := fun S => by
        rw [inter_assoc, inter_eq_self_of_subset_right (Iio_subset_Iio hmn.le)]
      rw [hcut, hcut] at hag'
      refine ⟨m, hmn, hag', ?_⟩
      rcases hd with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Or.inl ⟨h1.1, fun h => h2 ⟨h, hmn⟩⟩
      · exact Or.inr ⟨h1.1, fun h => h2 ⟨h, hmn⟩⟩
    obtain ⟨m, hmn, hagm, hd⟩ := hex
    have hAB : A ∩ Iio m = B ∩ Iio m := by
      have hcut : ∀ S : Set ℕ, (S ∩ Iio n) ∩ Iio m = S ∩ Iio m := fun S => by
        rw [inter_assoc, inter_eq_self_of_subset_right (Iio_subset_Iio hmn.le)]
      rw [← hcut A, ← hcut B, hag]
    have hmem : m ∈ A ↔ m ∈ B := by
      constructor
      · intro hm
        have : m ∈ B ∩ Iio n := hag ▸ ⟨hm, hmn⟩
        exact this.1
      · intro hm
        have : m ∈ A ∩ Iio n := hag.symm ▸ ⟨hm, hmn⟩
        exact this.1
    rcases hd with ⟨hmC, hmA⟩ | ⟨hmA, hmC⟩
    · have := dust_lt h0 hs hgap (hagm.trans hAB) hmC (fun hm => hmA (hmem.2 hm))
      linarith
    · have := dust_lt h0 hs hgap hagm.symm hmA hmC
      linarith

end Dust

/-- The coin `3 ^ -(n + 1)`. -/
noncomputable def third (n : ℕ) : ℝ := (1 / 3) ^ (n + 1)

lemma third_pos (n : ℕ) : 0 < third n := by unfold third; positivity

lemma third_hasSum_tail (n : ℕ) : HasSum (fun k => third (n + k)) (third n * (3 / 2)) := by
  have h := (hasSum_geometric_of_lt_one (r := (1 / 3 : ℝ)) (by norm_num) (by norm_num)).mul_left
    (third n)
  convert h using 1
  · funext k; unfold third; rw [← pow_add]; congr 1; omega
  · norm_num

lemma third_summable : Summable third := by
  have h := (third_hasSum_tail 0).summable
  simpa only [zero_add] using h

lemma third_tail (n : ℕ) : ∑' k, third (n + 1 + k) = third n / 2 := by
  rw [(third_hasSum_tail (n + 1)).tsum_eq]
  unfold third
  rw [pow_succ _ (n + 1)]; ring

lemma third_gap (n : ℕ) : ∑' k, third (n + 1 + k) < third n := by
  rw [third_tail]; linarith [third_pos n]

lemma third_measure : MeasureTheory.volume (range (pay third)) = 0 := by
  classical
  have h0 : ∀ n, 0 ≤ third n := fun n => (third_pos n).le
  have htail : ∀ N, ∑' k, third (k + N) = third N * (3 / 2) := by
    intro N
    rw [← (third_hasSum_tail N).tsum_eq]
    exact tsum_congr fun k => by rw [add_comm]
  have hcover : ∀ N : ℕ, range (pay third) ⊆
      ⋃ s ∈ (Finset.range N).powerset,
        Icc (∑ i ∈ s, third i) (∑ i ∈ s, third i + third N * (3 / 2)) := by
    rintro N _ ⟨A, rfl⟩
    set s := (Finset.range N).filter (· ∈ A) with hsdef
    refine mem_biUnion (x := s) (Finset.mem_powerset.2 (Finset.filter_subset _ _)) ?_
    have hsum := (third_summable.indicator A).sum_add_tsum_nat_add N
    have h1 : ∑ i ∈ Finset.range N, A.indicator third i = ∑ i ∈ s, third i := by
      rw [hsdef, Finset.sum_filter]
      exact Finset.sum_congr rfl fun i _ => by
        by_cases h : i ∈ A
        · rw [indicator_of_mem h, ite_eq_left h]
        · rw [indicator_of_notMem h, ite_eq_right h]
    have h2 : 0 ≤ ∑' k, A.indicator third (k + N) :=
      tsum_nonneg fun k => indicator_nonneg (fun k _ => h0 k) _
    have h3 : ∑' k, A.indicator third (k + N) ≤ third N * (3 / 2) := by
      rw [← htail N]
      refine Summable.tsum_le_tsum (fun k => indicator_le_self' (fun k _ => h0 k) _) ?_ ?_
      · exact (summable_nat_add_iff N).2 (third_summable.indicator A)
      · exact (summable_nat_add_iff N).2 third_summable
    rw [h1] at hsum
    unfold pay
    constructor <;> linarith
  have hbound : ∀ N : ℕ, MeasureTheory.volume (range (pay third)) ≤
      ENNReal.ofReal ((2 / 3 : ℝ) ^ N * (1 / 2)) := by
    intro N
    refine (MeasureTheory.measure_mono (hcover N)).trans
      ((MeasureTheory.measure_biUnion_finset_le _ _).trans ?_)
    have : ∀ s ∈ (Finset.range N).powerset,
        MeasureTheory.volume (Icc (∑ i ∈ s, third i) (∑ i ∈ s, third i + third N * (3 / 2)))
          = ENNReal.ofReal (third N * (3 / 2)) := by
      intro s _
      rw [Real.volume_Icc]; congr 1; ring
    rw [Finset.sum_congr rfl this, Finset.sum_const, Finset.card_powerset, Finset.card_range,
      nsmul_eq_mul, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
    unfold third
    rw [Nat.cast_pow, Nat.cast_ofNat, pow_succ, div_pow (2 : ℝ), div_pow (1 : ℝ), one_pow]
    ring
  have hlim : Tendsto (fun N : ℕ => ENNReal.ofReal ((2 / 3 : ℝ) ^ N * (1 / 2))) atTop (𝓝 0) := by
    have h := (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (2 / 3 : ℝ)) (by norm_num)
      (by norm_num)).mul_const (1 / 2 : ℝ)
    rw [zero_mul] at h
    simpa using ENNReal.tendsto_ofReal h
  exact le_antisymm (ge_of_tendsto' hlim hbound) zero_le

/-- dust -/
theorem dust :
    (∀ a : ℕ → ℝ, (∀ n, 0 < a n) → Summable a → (∀ n, ∑' k, a (n + 1 + k) < a n) →
      Function.Injective (pay a) ∧
      (∀ A : Set ℕ, HasSum (A.indicator a) (pay a A)) ∧
      ∀ A B : Set ℕ, pay a A ≠ pay a B →
        ∃ z, min (pay a A) (pay a B) < z ∧ z < max (pay a A) (pay a B) ∧
          ∀ C : Set ℕ, pay a C ≠ z) ∧
    ((∀ n, 0 < third n) ∧ Summable third ∧ (∀ n, ∑' k, third (n + 1 + k) < third n) ∧
      MeasureTheory.volume (range (pay third)) = 0) := by
  refine ⟨fun a h0 hs hgap => ⟨dust_injective h0 hs hgap, fun A => pay_hasSum hs A,
    fun A B hne => ?_⟩, third_pos, third_summable, third_gap, third_measure⟩
  rcases lt_or_gt_of_ne hne with h | h
  · rw [min_eq_left h.le, max_eq_right h.le]
    exact dust_between h0 hs hgap h
  · rw [min_eq_right h.le, max_eq_left h.le]
    exact dust_between h0 hs hgap h

/-! ### Two dusts -/

/-- two-dusts -/
theorem two_dusts (x : ℝ) (hx : x ∈ Icc (0 : ℝ) 1) :
    ∃ y z : ℝ, (∃ A : Set ℕ, HasSum (A.indicator third) y) ∧
      (∃ B : Set ℕ, HasSum (B.indicator third) z) ∧ x = y + z := by
  set c : ℕ → ℝ := fun k => third (k / 2) with hc
  have hc0 : ∀ k, 0 < c k := fun k => third_pos _
  have htot : HasSum third (1 / 2) := by
    have h := third_hasSum_tail 0
    simp only [zero_add] at h
    have e : third 0 * (3 / 2) = 1 / 2 := by unfold third; norm_num
    rwa [e] at h
  have hcsum : HasSum c 1 := by
    have he : HasSum (fun k => c (2 * k)) (1 / 2) :=
      htot.congr_fun fun k => by simp only [hc]; congr 1; omega
    have ho : HasSum (fun k => c (2 * k + 1)) (1 / 2) :=
      htot.congr_fun fun k => by simp only [hc]; congr 1; omega
    have := he.even_add_odd ho
    norm_num at this
    exact this
  have hcs := hcsum.summable
  have htail : ∀ n, c n ≤ ∑' k, c (n + 1 + k) := by
    intro n
    have hs' : Summable fun k => c (n + 1 + k) := by
      have := (summable_nat_add_iff (n + 1)).2 hcs
      exact this.congr fun k => by rw [add_comm]
    have key : ∀ m, ∑' k, c (2 * m + 2 + k) = third m := by
      intro m
      have ht := third_hasSum_tail (m + 1)
      have e : third (m + 1) * (3 / 2) = third m / 2 := by
        unfold third; rw [pow_succ _ (m + 1)]; ring
      rw [e] at ht
      have he : HasSum (fun k => c (2 * m + 2 + 2 * k)) (third m / 2) :=
        ht.congr_fun fun k => by simp only [hc]; congr 1; omega
      have ho : HasSum (fun k => c (2 * m + 2 + (2 * k + 1))) (third m / 2) :=
        ht.congr_fun fun k => by simp only [hc]; congr 1; omega
      have := HasSum.even_add_odd (f := fun k => c (2 * m + 2 + k)) he ho
      rw [this.tsum_eq]; ring
    rcases Nat.even_or_odd' n with ⟨m, rfl | rfl⟩
    · have h1 := hs'.tsum_eq_zero_add
      rw [h1]
      have h2 : ∑' b, c (2 * m + 1 + (b + 1)) = third m :=
        (tsum_congr fun k => by congr 1; omega).trans (key m)
      rw [h2]
      have h3 : c (2 * m) = third m := by simp only [hc]; congr 1; omega
      rw [h3]
      linarith [hc0 (2 * m + 1 + 0)]
    · have h2 : ∑' k, c (2 * m + 1 + 1 + k) = third m :=
        (tsum_congr fun k => by congr 1).trans (key m)
      rw [h2]
      have h3 : c (2 * m + 1) = third m := by simp only [hc]; congr 1; omega
      exact h3.le
  obtain ⟨A, hA⟩ : ∃ A : Set ℕ, HasSum (A.indicator c) x := by
    refine greedy c x hc0 hcs.tendsto_atTop_zero hx.1 ?_ fun n => ?_
    · rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => (hc0 n).le) hcs, hcsum.tsum_eq]
      exact ENNReal.ofReal_le_ofReal hx.2
    · have hs' : Summable fun k => c (n + 1 + k) := by
        have := (summable_nat_add_iff (n + 1)).2 hcs
        exact this.congr fun k => by rw [add_comm]
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun k => (hc0 _).le) hs']
      exact ENNReal.ofReal_le_ofReal (htail n)
  set Y : Set ℕ := {k | 2 * k ∈ A} with hY
  set Z : Set ℕ := {k | 2 * k + 1 ∈ A} with hZ
  have hYs := pay_hasSum third_summable Y
  have hZs := pay_hasSum third_summable Z
  refine ⟨pay third Y, pay third Z, ⟨Y, hYs⟩, ⟨Z, hZs⟩, ?_⟩
  have he : HasSum (fun k => A.indicator c (2 * k)) (pay third Y) := by
    refine hYs.congr_fun fun k => ?_
    have e : c (2 * k) = third k := by simp only [hc]; congr 1; omega
    by_cases h : 2 * k ∈ A
    · rw [indicator_of_mem h, indicator_of_mem (show k ∈ Y from h), e]
    · rw [indicator_of_notMem h, indicator_of_notMem (show k ∉ Y from h)]
  have ho : HasSum (fun k => A.indicator c (2 * k + 1)) (pay third Z) := by
    refine hZs.congr_fun fun k => ?_
    have e : c (2 * k + 1) = third k := by simp only [hc]; congr 1; omega
    by_cases h : 2 * k + 1 ∈ A
    · rw [indicator_of_mem h, indicator_of_mem (show k ∈ Z from h), e]
    · rw [indicator_of_notMem h, indicator_of_notMem (show k ∉ Z from h)]
  exact hA.unique (he.even_add_odd ho)

end Arche.Lessons.Claims.Series1
