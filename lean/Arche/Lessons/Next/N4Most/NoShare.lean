import Arche.Lessons.Next.N4Most.Baire
import Mathlib.Tactic
import Mathlib.Topology.MetricSpace.PiNat

/-!
For most sequences of zeros and ones the share of ones comes near `0` and near `1` again and again.
Places are counted from `0`: the entry `x_i` of the prose is `x (i - 1)`.
-/

open Set Filter Topology Finset

namespace Arche.Lessons.Next.N4Most.NoShare

open Baire

/-- The set `X` of all sequences of zeros (`false`) and ones (`true`). -/
def Tosses : Type := ℕ → Bool

instance : Nonempty Tosses := ⟨fun _ => false⟩

/-- `2⁻ⁿ`, if place number `n` (counted from `1`) is the first with different entries, and `0` for equal
sequences. -/
noncomputable instance : Dist Tosses :=
  ⟨fun x y => by classical exact if x = y then 0 else (1 / 2) ^ (PiNat.firstDiff x y + 1)⟩

lemma dist_def' {x y : Tosses} (h : x ≠ y) :
    dist x y = (1 / 2 : ℝ) ^ (PiNat.firstDiff (E := fun _ => Bool) x y + 1) := ite_eq_right h

lemma dist_same (x : Tosses) : dist x x = 0 := ite_eq_left rfl

/-- The distance is less than `2⁻ⁿ` exactly if the first `n` places agree. -/
lemma dist_lt_iff {x y : Tosses} {n : ℕ} :
    dist x y < (1 / 2 : ℝ) ^ n ↔ ∀ i < n, x i = y i := by
  by_cases h : x = y
  · subst h; rw [dist_same]; simp
  · rw [dist_def' h, pow_lt_pow_iff_right_of_lt_one₀ (by norm_num) (by norm_num)]
    constructor
    · intro hn i hi
      exact PiNat.apply_eq_of_lt_firstDiff (E := fun _ => Bool) (by omega)
    · intro hi
      by_contra hn
      exact PiNat.apply_firstDiff_ne (E := fun _ => Bool) h (hi _ (by omega))

/-- The distance of the prose: `n` is the first place at which `x` and `y` differ. -/
lemma dist_of_first {x y : Tosses} {n : ℕ} (hi : ∀ i < n, x i = y i) (hn : x n ≠ y n) :
    dist x y = (1 / 2 : ℝ) ^ (n + 1) := by
  have h : x ≠ y := fun h => hn (by rw [h])
  rw [dist_def' h]
  have h1 : ¬ n < PiNat.firstDiff (E := fun _ => Bool) x y :=
    fun hlt => hn (PiNat.apply_eq_of_lt_firstDiff (E := fun _ => Bool) hlt)
  have h2 : ¬ PiNat.firstDiff (E := fun _ => Bool) x y < n :=
    fun hlt => PiNat.apply_firstDiff_ne (E := fun _ => Bool) h (hi _ hlt)
  congr 2; omega

noncomputable instance : MetricSpace Tosses where
  dist_self := dist_same
  dist_comm x y := by
    by_cases h : x = y
    · rw [h]
    · rw [dist_def' h, dist_def' (Ne.symm h)]
      congr 2; exact PiNat.firstDiff_comm (E := fun _ => Bool) x y
  dist_triangle x y z := by
    have nonneg (a b : Tosses) : 0 ≤ dist a b := by
      by_cases h : a = b
      · rw [h, dist_same]
      · rw [dist_def' h]; positivity
    by_cases h : x = z
    · rw [h, dist_same]; exact add_nonneg (nonneg _ _) (nonneg _ _)
    · by_contra hlt
      rw [not_le, dist_def' h] at hlt
      have h1 := dist_lt_iff.1 (lt_of_le_of_lt (le_add_of_nonneg_right (nonneg y z)) hlt)
      have h2 := dist_lt_iff.1 (lt_of_le_of_lt (le_add_of_nonneg_left (nonneg x y)) hlt)
      exact PiNat.apply_firstDiff_ne (E := fun _ => Bool) h
        ((h1 _ (Nat.lt_succ_self _)).trans (h2 _ (Nat.lt_succ_self _)))
  eq_of_dist_eq_zero {x y} h := by
    by_contra hne
    rw [dist_def' hne] at h
    exact absurd h (by positivity)

/-- Step 3, the end: in a Cauchy sequence the entries at each place finally stand still, and the final entries
form the limit. -/
instance complete : CompleteSpace Tosses := by
  refine Metric.complete_of_cauchySeq_tendsto fun u hu => ?_
  have still : ∀ i, ∃ N, ∀ m ≥ N, u m i = u N i := fun i => by
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff'.1 hu ((1 / 2) ^ (i + 1)) (by positivity)
    exact ⟨N, fun m hm => dist_lt_iff.1 (hN m hm) i (Nat.lt_succ_self i)⟩
  choose N hN using still
  refine ⟨fun i => u (N i) i, Metric.tendsto_atTop.2 fun ε hε => ?_⟩
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hε (by norm_num : (1 / 2 : ℝ) < 1)
  refine ⟨(range n).sup N, fun m hm => lt_trans (dist_lt_iff.2 fun i hi => ?_) hn⟩
  exact hN i m (le_trans (Finset.le_sup (Finset.mem_range.2 hi)) hm)

/-- The share of the entry `c` among the first `n` places. -/
noncomputable def shareOf (c : Bool) (n : ℕ) (x : Tosses) : ℝ :=
  (∑ i ∈ range n, if x i = c then (1 : ℝ) else 0) / n

/-- The share `s_n(x)` of ones. -/
noncomputable def share (n : ℕ) (x : Tosses) : ℝ := (∑ i ∈ range n, if x i then (1 : ℝ) else 0) / n

lemma shareOf_true (n : ℕ) (x : Tosses) : shareOf true n x = share n x := rfl

lemma shareOf_false {n : ℕ} (hn : 1 ≤ n) (x : Tosses) : shareOf false n x = 1 - share n x := by
  have h0 : (n : ℝ) ≠ 0 := by positivity
  have h : (∑ i ∈ range n, if x i = false then (1 : ℝ) else 0) +
      (∑ i ∈ range n, if x i then (1 : ℝ) else 0) = n := by
    rw [← Finset.sum_add_distrib, Finset.sum_congr rfl (g := fun _ => (1 : ℝ))]
    · simp
    · intro i _; cases x i <;> simp
  rw [shareOf, share, eq_sub_iff_add_eq, ← add_div, h, div_self h0]

/-- The set `G_{k,N}` for the entry `c = 1`, and `G'_{k,N}` for the entry `c = 0`: some `n ≥ N` has a share of
`c` greater than `1 - 1/k`. -/
def often (c : Bool) (k N : ℕ) : Set Tosses := {x | ∃ n ≥ N, 1 - 1 / (k : ℝ) < shareOf c n x}

/-- `G'_{k,N}` is the set of all `x` with `s_n(x) < 1/k` for some `n ≥ N`. -/
lemma mem_often_false {k N : ℕ} (hN : 1 ≤ N) (x : Tosses) :
    x ∈ often false k N ↔ ∃ n ≥ N, share n x < 1 / (k : ℝ) := by
  refine exists_congr fun n => and_congr_right fun hn => ?_
  rw [shareOf_false (hN.trans hn)]
  constructor <;> intro h <;> linarith

/-- Step 1: the set is open, because `n` serves for all `y` with `d(x, y) < 2⁻ⁿ`. -/
lemma isOpen_often (c : Bool) (k N : ℕ) : IsOpen (often c k N) := by
  refine Metric.isOpen_iff.2 fun x ⟨n, hn, hx⟩ => ⟨(1 / 2) ^ n, by positivity, fun y hy => ⟨n, hn, ?_⟩⟩
  have : shareOf c n y = shareOf c n x := by
    unfold shareOf
    rw [Finset.sum_congr rfl fun i hi => by rw [dist_lt_iff.1 hy i (Finset.mem_range.1 hi)]]
  rwa [this]

/-- The sequence that agrees with `x` at the first `l` places and has the entry `c` at all others. -/
def continued (c : Bool) (l : ℕ) (x : Tosses) : Tosses := fun i => if i < l then x i else c

/-- Its share of `c` is at least `(n - l) / n`. -/
lemma share_continued (c : Bool) (l : ℕ) (x : Tosses) {n : ℕ} (hn : l ≤ n) :
    ((n : ℝ) - l) / n ≤ shareOf c n (continued c l x) := by
  unfold shareOf
  refine div_le_div_of_nonneg_right ?_ n.cast_nonneg
  have h1 : (n : ℝ) - l = ∑ i ∈ Finset.Ico l n, if continued c l x i = c then (1 : ℝ) else 0 := by
    rw [Finset.sum_congr rfl (g := fun _ => (1 : ℝ))]
    · simp [Nat.cast_sub hn]
    · intro i hi
      have : ¬ i < l := not_lt.2 (Finset.mem_Ico.1 hi).1
      simp [continued, this]
  rw [h1]
  refine Finset.sum_le_sum_of_subset_of_nonneg (fun i hi => ?_) fun i _ _ => by split_ifs <;> norm_num
  exact Finset.mem_range.2 (Finset.mem_Ico.1 hi).2

/-- Step 2: the set is dense. -/
lemma dense_often (c : Bool) {k : ℕ} (hk : 1 ≤ k) (N : ℕ) : Dense (often c k N) := by
  refine Metric.dense_iff.2 fun x ε hε => ?_
  obtain ⟨l, hl⟩ := exists_pow_lt_of_lt_one hε (by norm_num : (1 / 2 : ℝ) < 1)
  refine ⟨continued c l x, lt_trans (dist_lt_iff.2 fun i hi => by simp [continued, hi]) hl, ?_⟩
  let n := N + l * k + l + 1
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have hn0 : (0 : ℝ) < n := by positivity
  refine ⟨n, by omega, lt_of_lt_of_le ?_ (share_continued c l x (by omega))⟩
  have h : (l : ℝ) * k < n := by exact_mod_cast (by omega : l * k < n)
  have h2 : (l : ℝ) / n < 1 / k := by rw [div_lt_div_iff₀ hn0 hk0]; linarith
  rw [sub_div, div_self hn0.ne']
  linarith

/-- The property of the theorem. -/
def Unsettled (x : Tosses) : Prop :=
  ∀ ε > 0, ∀ N ≥ 1, ∃ m ≥ N, ∃ n ≥ N, share m x < ε ∧ 1 - ε < share n x

/-- A point that lies in all the sets has the property. -/
lemma unsettled_of_mem {x : Tosses} (h : ∀ c, ∀ k ≥ 1, ∀ N ≥ 1, x ∈ often c k N) : Unsettled x := by
  intro ε hε N hN
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε
  rw [← Nat.cast_add_one] at hk
  obtain ⟨m, hm, h0⟩ := (mem_often_false hN x).1 (h false (k + 1) (by omega) N hN)
  obtain ⟨n, hn, h1⟩ := h true (k + 1) (by omega) N hN
  exact ⟨m, hm, n, hn, h0.trans hk, by rw [shareOf_true] at h1; linarith⟩

lemma not_tendsto {x : Tosses} (h : Unsettled x) : ¬ ∃ l, Tendsto (fun n => share n x) atTop (𝓝 l) := by
  rintro ⟨l, hl⟩
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 hl (1 / 6) (by norm_num)
  obtain ⟨m, hm, n, hn, h0, h1⟩ := h (1 / 3) (by norm_num) (N + 1) (by omega)
  have a := abs_lt.1 (hN m (by omega))
  have b := abs_lt.1 (hN n (by omega))
  linarith [a.1, b.2]

/-- Certifies `top.most.no-share.proof`: the space is complete and not empty, and for most sequences of zeros
and ones the share of ones is less than `ε` and greater than `1 - ε` at arbitrarily late places, so it does not
converge. The first part states the distance. -/
theorem no_share :
    (∀ (x y : Tosses) (n : ℕ), (∀ i < n, x i = y i) → x n ≠ y n → dist x y = (1 / 2) ^ (n + 1)) ∧
      CompleteSpace Tosses ∧ Nonempty Tosses ∧
      MostPoints fun x : Tosses =>
        (∀ ε > 0, ∀ N ≥ 1, ∃ m ≥ N, ∃ n ≥ N, share m x < ε ∧ 1 - ε < share n x) ∧
          ¬ ∃ l, Tendsto (fun n => share n x) atTop (𝓝 l) := by
  refine ⟨fun x y n => dist_of_first, inferInstance, inferInstance, ?_⟩
  -- the closed complements of the open dense sets are nowhere dense
  have thin (c : Bool) (k N : ℕ) : NowhereDense (often c (k + 1) (N + 1))ᶜ :=
    (nowhereDense_closed_iff (isOpen_often _ _ _).isClosed_compl).2
      (by rw [compl_compl]; exact dense_often c (by omega) _)
  -- there are countably many of them
  obtain ⟨e, he⟩ := exists_surjective_nat (Bool × ℕ × ℕ)
  let A : ℕ → Set Tosses := fun i => (often (e i).1 ((e i).2.1 + 1) ((e i).2.2 + 1))ᶜ
  refine Meagre.mono (B := ⋃ i, A i) ⟨A, fun i => thin _ _ _, rfl⟩ ?_
  intro x hx
  by_contra hno
  simp only [mem_iUnion, not_exists] at hno
  have h : Unsettled x := unsettled_of_mem fun c k hk N hN => by
    obtain ⟨i, hi⟩ := he (c, k - 1, N - 1)
    have := hno i
    simp only [A, hi, mem_compl_iff, not_not] at this
    simpa only [Nat.sub_add_cancel hk, Nat.sub_add_cancel hN] using this
  exact hx ⟨h, not_tendsto h⟩

end Arche.Lessons.Next.N4Most.NoShare
