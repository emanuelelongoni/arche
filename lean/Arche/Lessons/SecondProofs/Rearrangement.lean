import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Data.Nat.Nth
import Mathlib.Tactic

noncomputable section

namespace Arche.Lessons.SecondProofs.Rearrangement

open Filter Finset Nat
open scoped Topology Classical

variable {a : ℕ → ℝ}

/-- The indices called positive. The others are called negative. -/
def Pos (a : ℕ → ℝ) (n : ℕ) : Prop := 0 ≤ a n
def Neg (a : ℕ → ℝ) (n : ℕ) : Prop := ¬ Pos a n

/-- The sum of the first `i` terms with positive indices, in their order. -/
def A (a : ℕ → ℝ) (i : ℕ) : ℝ := ∑ k ∈ range i, a (nth (Pos a) k)
/-- The sum of the first `j` terms with negative indices, in their order. -/
def B (a : ℕ → ℝ) (j : ℕ) : ℝ := ∑ k ∈ range j, a (nth (Neg a) k)

/-! ### Step 1 -/

lemma parts (hc : ∃ s, Tendsto (fun n => ∑ i ∈ range n, a i) atTop (𝓝 s))
    (hd : ¬ Summable (fun n => |a n|)) :
    ¬ Summable (fun n => max (a n) 0) ∧ ¬ Summable (fun n => max (-a n) 0) := by
  obtain ⟨s, hs⟩ := hc
  have e1 (n : ℕ) : max (a n) 0 - max (-a n) 0 = a n := by
    rcases le_total 0 (a n) with h | h
    · rw [max_eq_left h, max_eq_right (by linarith)]; ring
    · rw [max_eq_right h, max_eq_left (by linarith)]; ring
  have e2 (n : ℕ) : max (a n) 0 + max (-a n) 0 = |a n| := by
    rcases le_total 0 (a n) with h | h
    · rw [max_eq_left h, max_eq_right (by linarith), abs_of_nonneg h]; ring
    · rw [max_eq_right h, max_eq_left (by linarith), abs_of_nonpos h]; ring
  -- if one of the two sums is finite, so is the other
  have other : Summable (fun n => max (a n) 0) ↔ Summable (fun n => max (-a n) 0) := by
    constructor
    · intro h
      by_contra k
      have k := (not_summable_iff_tendsto_nat_atTop_of_nonneg (fun n => le_max_right _ _)).mp k
      refine not_tendsto_nhds_of_tendsto_atTop k _ ((h.hasSum.tendsto_sum_nat.sub hs).congr ?_)
      intro n
      rw [← sum_sub_distrib]
      exact sum_congr rfl (fun i _ => by linarith [e1 i])
    · intro h
      by_contra k
      have k := (not_summable_iff_tendsto_nat_atTop_of_nonneg (fun n => le_max_right _ _)).mp k
      refine not_tendsto_nhds_of_tendsto_atTop k _ ((h.hasSum.tendsto_sum_nat.add hs).congr ?_)
      intro n
      rw [← sum_add_distrib]
      exact sum_congr rfl (fun i _ => by linarith [e1 i])
  constructor
  · exact fun h => hd ((h.add (other.mp h)).congr (fun n => (e2 n)))
  · exact fun h => hd (((other.mpr h).add h).congr (fun n => (e2 n)))

/-- A set of indices that carries an infinite sum is infinite and its terms, taken in their
order, have an infinite sum. -/
lemma supply {f : ℕ → ℝ} (hf : ∀ n, 0 ≤ f n) (p : ℕ → Prop) (h0 : ∀ n, ¬ p n → f n = 0)
    (h : ¬ Summable f) :
    (Set.ofPred p).Infinite ∧ Tendsto (fun i => ∑ k ∈ range i, f (nth p k)) atTop atTop := by
  have inf : (Set.ofPred p).Infinite := by
    intro fin
    exact h (summable_of_ne_finset_zero (s := fin.toFinset) (fun n hn => h0 n (fun hp => hn (fin.mem_toFinset.mpr hp))))
  refine ⟨inf, ?_⟩
  rw [← not_summable_iff_tendsto_nat_atTop_of_nonneg (fun n => hf _)]
  have r := (nth_injective inf).summable_iff (f := f) (fun n hn => h0 n (fun hp => hn (by
    rw [range_nth_of_infinite inf]; exact hp)))
  exact fun k => h (r.mp k)

/-- Step 1. Both kinds of indices are infinite in number and in sum. -/
lemma step1 (hc : ∃ s, Tendsto (fun n => ∑ i ∈ range n, a i) atTop (𝓝 s))
    (hd : ¬ Summable (fun n => |a n|)) :
    (Set.ofPred (Pos a)).Infinite ∧ (Set.ofPred (Neg a)).Infinite ∧
      Tendsto (A a) atTop atTop ∧ Tendsto (B a) atTop atBot := by
  obtain ⟨h1, h2⟩ := parts hc hd
  obtain ⟨p1, p2⟩ := supply (fun n => le_max_right _ _) (Pos a)
    (fun n hn => max_eq_right (not_le.mp hn).le) h1
  obtain ⟨n1, n2⟩ := supply (fun n => le_max_right _ _) (Neg a)
    (fun n hn => max_eq_right (by have : 0 ≤ a n := not_not.mp hn; linarith)) h2
  refine ⟨p1, n1, p2.congr (fun i => sum_congr rfl (fun k _ => ?_)),
    (tendsto_neg_atTop_atBot.comp n2).congr (fun i => ?_)⟩
  · exact max_eq_left (nth_mem_of_infinite p1 k)
  · simp only [Function.comp, B, ← sum_neg_distrib]
    refine sum_congr rfl (fun k _ => ?_)
    have : a (nth (Neg a) k) < 0 := not_le.mp (nth_mem_of_infinite n1 k)
    rw [max_eq_left (by linarith), neg_neg]

/-! ### Step 2: a rule that chooses the kind of the next index -/

/-- A rule `D` sees the number `j` of negative indices used so far, the partial sum, and whether a
round has just begun (no index yet, or the last index was negative). It decides whether the next
index is the smallest unused positive one. The state holds the numbers of positive and of negative
indices used, and the flag. -/
def state (a : ℕ → ℝ) (D : ℕ → ℝ → Prop → Prop) : ℕ → ℕ × ℕ × Prop
  | 0 => (0, 0, True)
  | n+1 =>
    let t := state a D n
    if D t.2.1 (A a t.1 + B a t.2.1) t.2.2 then (t.1 + 1, t.2.1, False)
    else (t.1, t.2.1 + 1, True)

variable (a) (D : ℕ → ℝ → Prop → Prop)

/-- The numbers of positive and of negative indices used before time `n`, and the partial sum. -/
def I (n : ℕ) : ℕ := (state a D n).1
def J (n : ℕ) : ℕ := (state a D n).2.1
def s (n : ℕ) : ℝ := A a (I a D n) + B a (J a D n)

/-- The decision at time `n`. -/
def d (n : ℕ) : Prop := D (J a D n) (s a D n) (state a D n).2.2
def e (n : ℕ) : Prop := ¬ d a D n

/-- The index used at time `n`: the smallest unused index of the chosen kind. -/
def pick (n : ℕ) : ℕ := if d a D n then nth (Pos a) (I a D n) else nth (Neg a) (J a D n)

variable {a D}

lemma next_pos {n : ℕ} (h : d a D n) : state a D (n+1) = (I a D n + 1, J a D n, False) := by
  unfold d s I J at h; rw [state]; exact ite_eq_left h

lemma next_neg {n : ℕ} (h : ¬ d a D n) : state a D (n+1) = (I a D n, J a D n + 1, True) := by
  unfold d s I J at h; rw [state]; exact ite_eq_right h

lemma I_count (n : ℕ) : I a D n = count (d a D) n := by
  induction n with
  | zero => simp [I, state]
  | succ n ih =>
    rw [count_succ, ← ih]
    by_cases h : d a D n
    · rw [I, next_pos h, ite_eq_left h]
    · rw [I, next_neg h, ite_eq_right h]; rfl

lemma J_count (n : ℕ) : J a D n = count (e a D) n := by
  induction n with
  | zero => simp [J, state]
  | succ n ih =>
    rw [count_succ, ← ih]
    by_cases h : d a D n
    · rw [J, next_pos h, ite_eq_right (show ¬ e a D n from not_not.mpr h)]; rfl
    · rw [J, next_neg h, ite_eq_left (show e a D n from h)]

lemma s_succ (n : ℕ) : s a D (n+1) = s a D n + a (pick a D n) := by
  by_cases h : d a D n
  · rw [pick, ite_eq_left h, s, I, J, next_pos h]
    simp only [A, sum_range_succ, s]; ring
  · rw [pick, ite_eq_right h, s, I, J, next_neg h]
    simp only [B, sum_range_succ, s]; ring

/-- The partial sums of the rearranged series. -/
lemma s_sum (n : ℕ) : ∑ i ∈ range n, a (pick a D i) = s a D n := by
  induction n with
  | zero => simp [s, I, J, state, A, B]
  | succ n ih => rw [sum_range_succ, ih, s_succ]

/-- If both kinds are used infinitely often, the rule defines a bijection. -/
def perm (hp : (Set.ofPred (Pos a)).Infinite) (hn : (Set.ofPred (Neg a)).Infinite)
    (h1 : (Set.ofPred (d a D)).Infinite) (h2 : (Set.ofPred (e a D)).Infinite) : Equiv.Perm ℕ where
  toFun := pick a D
  invFun m := if Pos a m then nth (d a D) (count (Pos a) m) else nth (e a D) (count (Neg a) m)
  left_inv n := by
    by_cases h : d a D n
    · simp only [pick, ite_eq_left h, ite_eq_left (nth_mem_of_infinite hp _), count_nth_of_infinite hp,
        I_count]
      exact nth_count h
    · simp only [pick, ite_eq_right h]
      rw [ite_eq_right (nth_mem_of_infinite hn _), count_nth_of_infinite hn, J_count]
      exact nth_count (p := e a D) h
  right_inv m := by
    by_cases h : Pos a m
    · simp only [pick, ite_eq_left h, ite_eq_left (nth_mem_of_infinite h1 _), I_count,
        count_nth_of_infinite h1]
      exact nth_count h
    · simp only [ite_eq_right h, pick]
      rw [ite_eq_right (nth_mem_of_infinite h2 _), J_count, count_nth_of_infinite h2]
      exact nth_count (p := Neg a) h

/-- If only positive indices are used from some time on, the partial sums grow without bound. -/
lemma onlyPos (hA : Tendsto (A a) atTop atTop) {m : ℕ} (h : ∀ n ≥ m, d a D n) :
    (∀ k, J a D (m+k) = J a D m) ∧ Tendsto (fun k => s a D (m+k)) atTop atTop := by
  have c (k : ℕ) : I a D (m+k) = k + I a D m ∧ J a D (m+k) = J a D m := by
    induction k with
    | zero => simp
    | succ k ih =>
      have := next_pos (h (m+k) (by omega))
      rw [← add_assoc, I, J, this]
      exact ⟨by simp only; rw [ih.1]; ring, ih.2⟩
  refine ⟨fun k => (c k).2, ?_⟩
  have t : Tendsto (fun k => A a (k + I a D m) + B a (J a D m)) atTop atTop :=
    tendsto_atTop_add_const_right _ _ (hA.comp (tendsto_add_atTop_nat _))
  exact t.congr (fun k => by rw [s, (c k).1, (c k).2])

lemma onlyNeg (hB : Tendsto (B a) atTop atBot) {m : ℕ} (h : ∀ n ≥ m, ¬ d a D n) :
    Tendsto (fun k => s a D (m+k)) atTop atBot := by
  have c (k : ℕ) : I a D (m+k) = I a D m ∧ J a D (m+k) = k + J a D m := by
    induction k with
    | zero => simp
    | succ k ih =>
      have := next_neg (h (m+k) (by omega))
      rw [← add_assoc, I, J, this]
      exact ⟨ih.1, by simp only; rw [ih.2]; ring⟩
  have t : Tendsto (fun k => A a (I a D m) + B a (k + J a D m)) atTop atBot :=
    tendsto_atBot_add_const_left _ _ (hB.comp (tendsto_add_atTop_nat _))
  exact t.congr (fun k => by rw [s, (c k).1, (c k).2])

lemma often {p : ℕ → Prop} (h : ∀ m, ∃ n ≥ m, p n) : (Set.ofPred p).Infinite :=
  Set.infinite_of_not_bddAbove (fun ⟨m, hm⟩ => by
    obtain ⟨n, hn, hp⟩ := h (m+1)
    have := hm hp
    omega)

/-! ### Part (a) -/

/-- The rule of Step 2: take a positive index when the partial sum is at most `S`. -/
def Below (S : ℝ) : ℕ → ℝ → Prop → Prop := fun _ x _ => x ≤ S

lemma below_iff {S : ℝ} (n : ℕ) : d a (Below S) n ↔ s a (Below S) n ≤ S := Iff.rfl

/-- Step 2. Both kinds are used infinitely often. -/
lemma step2 (hA : Tendsto (A a) atTop atTop) (hB : Tendsto (B a) atTop atBot) (S : ℝ) :
    (∀ m, ∃ n ≥ m, d a (Below S) n) ∧ (∀ m, ∃ n ≥ m, ¬ d a (Below S) n) := by
  constructor
  · intro m
    by_contra! h
    obtain ⟨k, hk⟩ := ((onlyNeg hB h).eventually_le_atBot S).exists
    exact h (m+k) (by omega) hk
  · intro m
    by_contra! h
    obtain ⟨k, hk⟩ := ((onlyPos hA h).2.eventually_gt_atTop S).exists
    exact absurd (h (m+k) (by omega)) (not_le.mpr hk)

/-- Step 3. The partial sums tend to `S`. -/
lemma step3 {S : ℝ} (small : Tendsto (fun n => a (pick a (Below S) n)) atTop (𝓝 0))
    (inf : (∀ m, ∃ n ≥ m, d a (Below S) n) ∧ (∀ m, ∃ n ≥ m, ¬ d a (Below S) n))
    (hp : (Set.ofPred (Pos a)).Infinite) (hn : (Set.ofPred (Neg a)).Infinite) :
    Tendsto (s a (Below S)) atTop (𝓝 S) := by
  rw [Metric.tendsto_atTop]
  intro ε' hε'
  set ε := ε' / 2
  have hε : 0 < ε := half_pos hε'
  obtain ⟨m, hm⟩ := Metric.tendsto_atTop.mp small ε hε
  have hm (n : ℕ) (h : m ≤ n) : |a (pick a (Below S) n)| ≤ ε := by
    simpa [Real.dist_eq] using (hm n h).le
  -- the sum passes from at most `S` to more than `S`
  obtain ⟨n₀, h0, below, above⟩ :
      ∃ n₀ ≥ m, s a (Below S) n₀ ≤ S ∧ S < s a (Below S) (n₀+1) := by
    by_contra! no
    obtain ⟨n, hn, h⟩ := inf.1 m
    have always : ∀ k ≥ n, d a (Below S) k := by
      intro k hk
      induction k, hk using Nat.le_induction with
      | base => exact h
      | succ k hk ih => exact no k (by omega) ih
    obtain ⟨k, hk, h'⟩ := inf.2 n
    exact h' (always k hk)
  have stay : ∀ n ≥ n₀ + 1, |s a (Below S) n - S| ≤ ε := by
    intro n hn'
    induction n, hn' using Nat.le_induction with
    | base =>
      have t := abs_le.mp (hm n₀ h0)
      rw [s_succ] at above ⊢
      rw [abs_le]
      constructor <;> linarith [t.2]
    | succ n hn' ih =>
      have t := abs_le.mp (hm n (by omega))
      have ih := abs_le.mp ih
      rw [s_succ, abs_le]
      by_cases h : d a (Below S) n
      · have hs : s a (Below S) n ≤ S := h
        have : 0 ≤ a (pick a (Below S) n) := by
          rw [pick, ite_eq_left h]; exact nth_mem_of_infinite hp _
        constructor <;> linarith [t.2, ih.1]
      · have hs : S < s a (Below S) n := not_le.mp h
        have : a (pick a (Below S) n) < 0 := by
          rw [pick, ite_eq_right h]; exact not_le.mp (nth_mem_of_infinite hn _)
        constructor <;> linarith [t.1, ih.2]
  refine ⟨n₀ + 1, fun n hn' => ?_⟩
  rw [Real.dist_eq]
  exact (stay n hn').trans_lt (half_lt_self hε')

/-! ### Part (b) -/

/-- The rule of Step 4. In round `j+1` take positive indices, at least one, until the partial sum
is greater than `j+1`; then take one negative index. -/
def Rounds : ℕ → ℝ → Prop → Prop := fun j x fresh => fresh ∨ x ≤ j + 1

lemma rounds_often (hA : Tendsto (A a) atTop atTop) :
    (∀ m, ∃ n ≥ m, d a Rounds n) ∧ (∀ m, ∃ n ≥ m, ¬ d a Rounds n) := by
  constructor
  · intro m
    by_contra! h
    refine h (m+1) (by omega) (Or.inl ?_)
    rw [next_neg (h m le_rfl)]
    trivial
  · intro m
    by_contra! h
    have h' : ∀ n ≥ m+1, d a Rounds n := fun n hn => h n (by omega)
    obtain ⟨jc, lim⟩ := onlyPos hA h'
    obtain ⟨k, hk⟩ := (lim.eventually_gt_atTop ((J a Rounds (m+1) : ℝ) + 1)).exists
    rcases h' (m+1+k) (by omega) with fresh | le
    · have : m + 1 + k = (m + k) + 1 := by ring
      rw [this, next_pos (h (m+k) (by omega))] at fresh
      exact fresh
    · rw [jc k] at le
      linarith

/-- Step 4. From the end of round `j` on the partial sums are at least `j - M`. -/
lemma lower {M : ℝ} (hM : ∀ n, |a n| ≤ M) (hp : (Set.ofPred (Pos a)).Infinite) (n : ℕ) :
    (J a Rounds n : ℝ) - M ≤ s a Rounds n := by
  induction n with
  | zero =>
    have : 0 ≤ M := (abs_nonneg _).trans (hM 0)
    simpa [s, I, J, state, A, B] using this
  | succ n ih =>
    rw [s_succ]
    by_cases h : d a Rounds n
    · have : 0 ≤ a (pick a Rounds n) := by
        rw [pick, ite_eq_left h]; exact nth_mem_of_infinite hp _
      rw [J, next_pos h]
      simp only
      linarith
    · have big : (J a Rounds n : ℝ) + 1 < s a Rounds n := not_le.mp (not_or.mp h).2
      have := (abs_le.mp (hM (pick a Rounds n))).1
      rw [J, next_neg h]
      push_cast
      linarith

/-- Parts (a) and (b) together. -/
lemma both (a : ℕ → ℝ)
    (hc : ∃ s, Tendsto (fun n => ∑ i ∈ range n, a i) atTop (𝓝 s))
    (hd : ¬ Summable (fun n => |a n|)) :
    (∀ S : ℝ, ∃ σ : Equiv.Perm ℕ, Tendsto (fun n => ∑ i ∈ range n, a (σ i)) atTop (𝓝 S)) ∧
    ∃ σ : Equiv.Perm ℕ, Tendsto (fun n => ∑ i ∈ range n, a (σ i)) atTop atTop := by
  obtain ⟨hp, hn, hA, hB⟩ := step1 hc hd
  have zero : Tendsto a atTop (𝓝 0) := by
    obtain ⟨x, hx⟩ := hc
    have h := (hx.comp (tendsto_add_atTop_nat 1)).sub hx
    rw [sub_self] at h
    exact h.congr (fun n => by simp [sum_range_succ])
  constructor
  · intro S
    have inf := step2 hA hB S
    let σ := perm hp hn (often inf.1) (often inf.2)
    refine ⟨σ, ?_⟩
    have small : Tendsto (fun n => a (σ n)) atTop (𝓝 0) := by
      have := σ.injective.tendsto_cofinite
      rw [Nat.cofinite_eq_atTop] at this
      exact zero.comp this
    exact (step3 small inf hp hn).congr (fun n => (s_sum n).symm)
  · have inf := rounds_often hA
    refine ⟨perm hp hn (often inf.1) (often inf.2), ?_⟩
    obtain ⟨M, hM⟩ : ∃ M, ∀ n, |a n| ≤ M := by
      obtain ⟨M, hM⟩ := zero.abs.bddAbove_range
      exact ⟨M, fun n => hM ⟨n, rfl⟩⟩
    have jt : Tendsto (J a Rounds) atTop atTop := by
      rw [tendsto_atTop_atTop]
      refine fun K => ⟨nth (e a Rounds) K, fun n h => ?_⟩
      rw [J_count, ← count_nth_of_infinite (often (p := e a Rounds) inf.2) K]
      exact count_monotone (e a Rounds) h
    have low : Tendsto (fun n => (J a Rounds n : ℝ) - M) atTop atTop :=
      tendsto_atTop_add_const_right _ _ (tendsto_natCast_atTop_atTop.comp jt)
    exact (tendsto_atTop_mono (lower hM hp) low).congr (fun n => (s_sum n).symm)

/-- ana.second-proofs.rearrangement.proof. Both parts, and the case of the limit `-∞`: part (b) for
the numbers `-a n` gives an order in which their partial sums tend to `∞`, and in this order those of
the `a n` tend to `-∞`. Index zero is the first term. -/
theorem rearrangement (a : ℕ → ℝ)
    (hc : ∃ s, Tendsto (fun n => ∑ i ∈ range n, a i) atTop (𝓝 s))
    (hd : ¬ Summable (fun n => |a n|)) :
    (∀ S : ℝ, ∃ σ : Equiv.Perm ℕ, Tendsto (fun n => ∑ i ∈ range n, a (σ i)) atTop (𝓝 S)) ∧
    (∃ σ : Equiv.Perm ℕ, Tendsto (fun n => ∑ i ∈ range n, a (σ i)) atTop atTop) ∧
    ∃ σ : Equiv.Perm ℕ, Tendsto (fun n => ∑ i ∈ range n, a (σ i)) atTop atBot := by
  refine ⟨(both a hc hd).1, (both a hc hd).2, ?_⟩
  obtain ⟨s, hs⟩ := hc
  obtain ⟨σ, hσ⟩ := (both (fun n => -a n) ⟨-s, hs.neg.congr (fun n => by simp)⟩
    (by simpa only [abs_neg] using hd)).2
  exact ⟨σ, (tendsto_neg_atTop_atBot.comp hσ).congr (fun n => by simp)⟩

end Arche.Lessons.SecondProofs.Rearrangement
