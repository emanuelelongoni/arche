import Mathlib
import Arche.Lessons.SecondProofs.SignedHarmonic

/-! Certificates for smaller claims of the inquiry on series. -/

namespace Arche.Lessons.Claims.Series2

open Filter Finset MeasureTheory ProbabilityTheory
open scoped Topology Real

/-! ### A purse that is both -/

/-- The coins `3/4, 2/4, 3/16, 2/16, …`: the pair number `k` (from zero) has the coin `true`,
worth `3/4^(k+1)`, and the coin `false`, worth `2/4^(k+1)`. -/
noncomputable def coin (i : ℕ × Bool) : ℝ := (if i.2 then 3 else 2) / 4 ^ (i.1 + 1)

/-- The sums of all subfamilies. -/
def E : Set ℝ := {x | ∃ s : Set (ℕ × Bool), HasSum (s.indicator coin) x}

def digit : Fin 4 → ℕ := ![0, 2, 3, 5]

noncomputable def val (d : ℕ → Fin 4) : ℝ := ∑' k, (digit (d k) : ℝ) / 4 ^ (k + 1)

lemma digit_le (i : Fin 4) : (digit i : ℝ) ≤ 5 := by
  fin_cases i <;> norm_num [digit]

lemma geo4 : HasSum (fun k : ℕ => (1:ℝ) / 4 ^ (k + 1)) (1/3) := by
  have h := (hasSum_geometric_of_lt_one (r := (1/4 : ℝ)) (by norm_num) (by norm_num)).mul_left (1/4)
  have e : (fun k : ℕ => (1:ℝ) / 4 ^ (k + 1)) = fun k => 1/4 * (1/4) ^ k := by
    funext k; rw [div_pow, pow_succ]; ring
  rw [e]; convert h using 1; norm_num

lemma val_bound (d : ℕ → Fin 4) (k : ℕ) :
    ‖(digit (d k) : ℝ) / 4 ^ (k + 1)‖ ≤ 5 * (1 / 4 ^ (k + 1)) := by
  rw [Real.norm_of_nonneg (by positivity), mul_one_div]
  exact div_le_div_of_nonneg_right (digit_le _) (by positivity)

lemma val_summable (d : ℕ → Fin 4) : Summable (fun k => (digit (d k) : ℝ) / 4 ^ (k + 1)) :=
  Summable.of_norm_bounded (geo4.summable.mul_left 5) (val_bound d)

lemma val_continuous : Continuous val := by
  refine continuous_tsum (fun k => ?_) (geo4.summable.mul_left 5) (fun k d => val_bound d k)
  exact (continuous_of_discreteTopology (f := fun i : Fin 4 => (digit i : ℝ) / 4 ^ (k + 1))).comp
    (continuous_apply k)

lemma pair_sum (s : Set (ℕ × Bool)) [DecidablePred (· ∈ s)] (d : ℕ → Fin 4)
    (hd : ∀ k, (digit (d k) : ℝ) = (if (k, true) ∈ s then 3 else 0) +
      (if (k, false) ∈ s then 2 else 0)) : HasSum (s.indicator coin) (val d) := by
  have hs : Summable coin := by
    have : Summable (fun i : ℕ × Bool => (1:ℝ) / 4 ^ (i.1 + 1)) := by
      rw [summable_prod_of_nonneg (fun i => by positivity)]
      refine ⟨fun _ => Summable.of_finite, ?_⟩
      simpa [tsum_fintype, two_mul] using (geo4.summable.mul_left 2)
    refine Summable.of_nonneg_of_le (fun i => ?_) (fun i => ?_) (this.mul_left 3)
    · unfold coin; split_ifs <;> positivity
    · unfold coin
      rw [mul_one_div]
      exact div_le_div_of_nonneg_right (by split_ifs <;> norm_num) (by positivity)
  have hi := hs.indicator s
  have : ∑' i, s.indicator coin i = val d := by
    rw [hi.tsum_prod' (fun _ => Summable.of_finite)]
    refine tsum_congr (fun k => ?_)
    rw [tsum_fintype, Fintype.sum_bool, hd]
    simp only [Set.indicator_apply, coin]
    split_ifs <;> simp_all [add_div]
  rw [← this]; exact hi.hasSum

lemma E_eq : E = Set.range val := by
  classical
  apply Set.Subset.antisymm
  · rintro x ⟨s, hs⟩
    let d : ℕ → Fin 4 := fun k =>
      if (k, true) ∈ s then (if (k, false) ∈ s then 3 else 2)
      else (if (k, false) ∈ s then 1 else 0)
    refine ⟨d, (pair_sum s d (fun k => ?_)).unique hs⟩
    simp only [d]
    split_ifs <;> norm_num [digit]
  · rintro x ⟨d, rfl⟩
    refine ⟨{i | if i.2 then d i.1 = 2 ∨ d i.1 = 3 else d i.1 = 1 ∨ d i.1 = 3},
      pair_sum _ d (fun k => ?_)⟩
    have : ∀ j : Fin 4, (digit j : ℝ) = (if j = 2 ∨ j = 3 then 3 else 0) +
        (if j = 1 ∨ j = 3 then 2 else 0) := by
      intro j; fin_cases j <;> norm_num [digit]
    simpa using this (d k)

def u : ℕ → ℕ
  | 0 => 0
  | k + 1 => 4 * u k + 2

lemma u_eq (k : ℕ) : 3 * u k + 2 = 2 * 4 ^ k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [u, pow_succ]; omega

lemma reach (k : ℕ) : ∀ m, u k ≤ m → m < 4 ^ k →
    ∃ d : ℕ → Fin 4, (∀ i, k ≤ i → d i = 0) ∧ val d = (m:ℝ) / 4 ^ k := by
  induction k with
  | zero =>
    intro m _ hm
    refine ⟨fun _ => 0, fun _ _ => rfl, ?_⟩
    have : m = 0 := by simpa using hm
    simp [val, digit, this]
  | succ k ih =>
    intro m h1 h2
    rw [u] at h1
    rw [pow_succ] at h2
    have key : ∃ a : ℕ, ∃ e : Fin 4, u k ≤ a ∧ a < 4 ^ k ∧ m = 4 * a + digit e := by
      have h4 : m % 4 = 0 ∨ m % 4 = 1 ∨ m % 4 = 2 ∨ m % 4 = 3 := by omega
      rcases h4 with h | h | h | h
      · exact ⟨m / 4, 0, by omega, by omega, by simp [digit]; omega⟩
      · exact ⟨(m - 5) / 4, 3, by omega, by omega, by simp [digit]; omega⟩
      · exact ⟨(m - 2) / 4, 1, by omega, by omega, by simp [digit]; omega⟩
      · exact ⟨(m - 3) / 4, 2, by omega, by omega, by simp [digit]; omega⟩
    obtain ⟨a, e, ha1, ha2, rfl⟩ := key
    obtain ⟨d, hd0, hd⟩ := ih a ha1 ha2
    -- the digit `e` goes to the last place
    let d' : ℕ → Fin 4 := Function.update d k e
    refine ⟨d', fun i hi => ?_, ?_⟩
    · simp only [d', Function.update_of_ne (show i ≠ k by omega)]
      exact hd0 i (by omega)
    · have h' : HasSum (fun i => (digit (d' i) : ℝ) / 4 ^ (i + 1))
          (val d + (digit e : ℝ) / 4 ^ (k + 1)) := by
        have h1 := (val_summable d).hasSum
        have h2 := hasSum_ite_eq k ((digit e : ℝ) / 4 ^ (k + 1))
        refine (h1.add h2).congr_fun (fun i => ?_)
        by_cases hik : i = k
        · subst hik
          simp [d', hd0 i le_rfl, digit]
        · simp [d', hik]
      rw [val, h'.tsum_eq, hd]
      push_cast
      rw [pow_succ]
      field_simp

/-- both. `E` is the set of the sums of all subfamilies of the coins. It contains `[2/3, 1]`, and
for each `k ≥ 0` no number strictly between `5/(12·4^k)` and `1/(2·4^k)` is in `E`. -/
theorem both : Set.Icc (2/3 : ℝ) 1 ⊆ E ∧
    ∀ k : ℕ, ∀ t ∈ Set.Ioo (5 / (12 * 4 ^ k) : ℝ) (1 / (2 * 4 ^ k)), t ∉ E := by
  constructor
  · rintro x ⟨hx1, hx2⟩
    have hc : IsClosed E := by
      rw [E_eq]; exact (isCompact_range val_continuous).isClosed
    rw [← hc.closure_eq, Metric.mem_closure_iff]
    intro ε hε
    obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one hε (show (1/4 : ℝ) < 1 by norm_num)
    have h4 : (0:ℝ) < 4 ^ k := by positivity
    have hu : (3:ℝ) * u k + 2 = 2 * 4 ^ k := by exact_mod_cast u_eq k
    have hux : u k ≤ ⌊x * 4 ^ k⌋₊ := by
      apply Nat.le_floor
      nlinarith
    have hfl : (⌊x * 4 ^ k⌋₊ : ℝ) ≤ x * 4 ^ k := Nat.floor_le (by nlinarith)
    have hfl2 := Nat.lt_floor_add_one (x * 4 ^ k)
    set m := min ⌊x * 4 ^ k⌋₊ (4 ^ k - 1) with hm
    have hpos : 1 ≤ 4 ^ k := Nat.one_le_pow _ _ (by norm_num)
    have huk : u k < 4 ^ k := by have := u_eq k; omega
    have hm1 : u k ≤ m := le_min hux (by omega)
    have hm2 : m < 4 ^ k := lt_of_le_of_lt (min_le_right _ _) (by omega)
    obtain ⟨d, -, hd⟩ := reach k m hm1 hm2
    refine ⟨val d, by rw [E_eq]; exact ⟨d, rfl⟩, ?_⟩
    have hlow : (m:ℝ) ≤ x * 4 ^ k := le_trans (Nat.cast_le.2 (min_le_left _ _)) hfl
    have hhigh : x * 4 ^ k ≤ m + 1 := by
      rcases le_total ⌊x * 4 ^ k⌋₊ (4 ^ k - 1) with h | h
      · rw [hm, min_eq_left h]; exact hfl2.le
      · rw [hm, min_eq_right h, Nat.cast_sub hpos]; push_cast
        nlinarith
    rw [hd, Real.dist_eq]
    refine lt_of_le_of_lt ?_ hk
    rw [div_pow, one_pow, abs_le]
    have e1 : (m:ℝ) / 4 ^ k * 4 ^ k = m := div_mul_cancel₀ _ h4.ne'
    have e2 : (1:ℝ) / 4 ^ k * 4 ^ k = 1 := div_mul_cancel₀ _ h4.ne'
    constructor
    · have : (m:ℝ) / 4 ^ k ≤ x + 1 / 4 ^ k := by
        refine le_of_mul_le_mul_right ?_ h4
        rw [add_mul, e1, e2]; linarith
      linarith
    · have : x - 1 / 4 ^ k ≤ (m:ℝ) / 4 ^ k := by
        refine le_of_mul_le_mul_right ?_ h4
        rw [sub_mul, e1, e2]; linarith
      linarith
  · intro k t ⟨ht1, ht2⟩ htE
    rw [E_eq] at htE
    obtain ⟨d, rfl⟩ := htE
    have h4 : (0:ℝ) < 4 ^ k := by positivity
    have hnn : ∀ j, (0:ℝ) ≤ (digit (d j) : ℝ) / 4 ^ (j + 1) := fun j => by positivity
    have two : ∀ j, d j ≠ 0 → (2:ℝ) ≤ digit (d j) := by
      intro j hj
      have : ∀ i : Fin 4, i ≠ 0 → 2 ≤ digit i := by decide
      exact_mod_cast this _ hj
    have term : ∀ j, d j ≠ 0 → (2:ℝ) / 4 ^ (j + 1) ≤ val d := by
      intro j hj
      refine le_trans (div_le_div_of_nonneg_right (two j hj) (by positivity)) ?_
      exact (val_summable d).le_tsum j (fun i _ => hnn i)
    have zero : ∀ j < k, d j = 0 := by
      intro j hj
      by_contra h
      have h1 := term j h
      have h2 : (4:ℝ) ^ (j + 1) ≤ 4 ^ k := pow_le_pow_right₀ (by norm_num) (by omega)
      have h3 : (2:ℝ) / 4 ^ k ≤ 2 / 4 ^ (j + 1) :=
        div_le_div_of_nonneg_left (by norm_num) (by positivity) h2
      have h4' : (1:ℝ) / (2 * 4 ^ k) ≤ 2 / 4 ^ k := by
        rw [div_le_div_iff₀ (by positivity) h4]; linarith
      linarith
    have shift : val d = val (fun i => d (i + k)) / 4 ^ k := by
      unfold val
      rw [← (val_summable d).sum_add_tsum_nat_add k,
        Finset.sum_eq_zero (fun j hj => by rw [zero j (mem_range.mp hj)]; simp [digit]), zero_add,
        ← tsum_div_const]
      refine tsum_congr (fun i => ?_)
      rw [show i + k + 1 = (i + 1) + k by ring, pow_add, div_mul_eq_div_div]
    set e : ℕ → Fin 4 := fun i => d (i + k)
    rw [shift] at ht1 ht2
    have s1 : 5 / 12 < val e := by
      rw [lt_div_iff₀ h4] at ht1
      have : (5 / (12 * 4 ^ k) : ℝ) * 4 ^ k = 5 / 12 := by field_simp
      linarith
    have s2 : val e < 1 / 2 := by
      rw [div_lt_iff₀ h4] at ht2
      have : (1 / (2 * 4 ^ k) : ℝ) * 4 ^ k = 1 / 2 := by field_simp
      linarith
    by_cases he : e 0 = 0
    · have hle : val e ≤ 5 / 12 := by
        have h1 := (val_summable e).sum_add_tsum_nat_add 1
        have h0 : (digit (e 0) : ℝ) = 0 := by rw [he]; simp [digit]
        rw [Finset.sum_range_one, h0, zero_div, zero_add] at h1
        have h2 : HasSum (fun i : ℕ => 5 / 4 * (1 / (4:ℝ) ^ (i + 1))) (5 / 12) := by
          have := geo4.mul_left (5/4 : ℝ)
          norm_num at this ⊢
          exact this
        unfold val
        rw [← h1, ← h2.tsum_eq]
        refine Summable.tsum_le_tsum (fun i => ?_) ((summable_nat_add_iff 1).2 (val_summable e))
          h2.summable
        rw [show 5 / 4 * (1 / (4:ℝ) ^ (i + 1)) = 5 / 4 ^ (i + 1 + 1) by rw [pow_succ _ (i+1)]; ring]
        exact div_le_div_of_nonneg_right (digit_le _) (by positivity)
      linarith
    · have : (2:ℝ) / 4 ^ (0 + 1) ≤ val e :=
        le_trans (div_le_div_of_nonneg_right
          (by
            have : ∀ i : Fin 4, i ≠ 0 → 2 ≤ digit i := by decide
            exact_mod_cast this _ he) (by positivity))
          ((val_summable e).le_tsum 0 (fun i _ => by positivity))
      norm_num at this
      linarith

/-! ### Signs -/

/-- The sign of the next term: towards `x`. -/
noncomputable def sign (x t : ℝ) : ℝ := if t ≤ x then 1 else -1

noncomputable def walk (a : ℕ → ℝ) (x : ℝ) : ℕ → ℝ
  | 0 => 0
  | n + 1 => walk a x n + sign x (walk a x n) * a n

/-- any-sign. -/
theorem any_sign (a : ℕ → ℝ) (ha : ∀ n, 0 < a n) (h0 : Tendsto a atTop (𝓝 0))
    (hdiv : Tendsto (fun N => ∑ n ∈ range N, a n) atTop atTop) (x : ℝ) :
    ∃ ε : ℕ → ℝ, (∀ n, ε n = 1 ∨ ε n = -1) ∧
      Tendsto (fun N => ∑ n ∈ range N, ε n * a n) atTop (𝓝 x) := by
  obtain ⟨s, hsdef⟩ : ∃ s : ℕ → ℝ, s = walk a x := ⟨_, rfl⟩
  let ε : ℕ → ℝ := fun n => sign x (s n)
  have hrec : ∀ n, s (n + 1) = s n + sign x (s n) * a n := fun n => by rw [hsdef]; rfl
  have hs : ∀ N, ∑ n ∈ range N, ε n * a n = s N := by
    intro N
    induction N with
    | zero => simp [hsdef, walk]
    | succ N ih => rw [sum_range_succ, ih, hrec]
  refine ⟨ε, fun n => by simp only [ε, sign]; split_ifs <;> simp, ?_⟩
  simp only [hs]
  have step : ∀ n, |s (n + 1) - x| = |(|s n - x|) - a n| := by
    intro n
    rw [hrec, sign]
    split_ifs with h
    · rw [abs_of_nonpos (sub_nonpos.2 h), ← abs_neg]; congr 1; ring
    · rw [abs_of_pos (sub_pos.2 (not_le.1 h))]; congr 1; ring
  rw [Metric.tendsto_atTop]
  intro δ hδ
  obtain ⟨N, hN⟩ := eventually_atTop.1 (h0.eventually (gt_mem_nhds hδ))
  have near : ∃ m ≥ N, |s m - x| < δ := by
    by_contra h
    push Not at h
    have dec : ∀ k, |s (N + k) - x| = |s N - x| - ∑ i ∈ range k, a (N + i) := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
        have h1 := h (N + k) (by omega)
        have h2 := hN (N + k) (by omega)
        rw [← add_assoc, step, abs_of_pos (by linarith), sum_range_succ, ih]; ring
    have : Tendsto (fun k => ∑ i ∈ range k, a (N + i)) atTop atTop := by
      have h1 := (hdiv.comp (tendsto_add_atTop_nat N)).atTop_add
        (tendsto_const_nhds (x := -∑ i ∈ range N, a i))
      refine h1.congr (fun k => ?_)
      simp only [Function.comp]
      rw [add_comm k N, sum_range_add]; ring
    obtain ⟨k, hk⟩ := (this.eventually_gt_atTop |s N - x|).exists
    have := dec k
    have := abs_nonneg (s (N + k) - x)
    linarith
  obtain ⟨m, hm, hmx⟩ := near
  refine ⟨m, fun n hn => ?_⟩
  rw [Real.dist_eq]
  induction n, hn using Nat.le_induction with
  | base => exact hmx
  | succ n hn ih =>
    rw [step, abs_lt]
    have h1 := hN n (le_trans hm hn)
    have h2 := ha n
    have h3 := abs_nonneg (s n - x)
    constructor <;> linarith

def sg (b : Bool) : ℝ := if b then 1 else -1

lemma sum_sq (n : ℕ) (a : Fin n → ℝ) :
    ∑ ε : Fin n → Bool, (∑ i, sg (ε i) * a i) ^ 2 = 2 ^ n * ∑ i, a i ^ 2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [← (Fin.consEquiv (fun _ : Fin (n + 1) => Bool)).sum_comp, Fintype.sum_prod_type,
      Fintype.sum_bool, ← sum_add_distrib]
    have : ∀ ε : Fin n → Bool,
        (∑ i, sg ((Fin.consEquiv (fun _ : Fin (n + 1) => Bool)) (true, ε) i) * a i) ^ 2 +
          (∑ i, sg ((Fin.consEquiv (fun _ : Fin (n + 1) => Bool)) (false, ε) i) * a i) ^ 2 =
        2 * a 0 ^ 2 + 2 * (∑ i, sg (ε i) * a i.succ) ^ 2 := by
      intro ε
      simp only [Fin.consEquiv_apply, Fin.sum_univ_succ (fun i : Fin (n+1) => _ * a i),
        Fin.cons_zero, Fin.cons_succ]
      simp only [sg, ite_true, Bool.false_eq_true, ite_false]
      ring
    simp only [this]
    rw [sum_add_distrib, sum_const, ← mul_sum, ih (fun i => a i.succ),
      Fin.sum_univ_succ (fun i => a i ^ 2)]
    simp [pow_succ]
    ring

/-- mean-square. The signs are written as `sg (ε i)` with `ε i : Bool`. -/
theorem mean_square (n : ℕ) (a : Fin n → ℝ) :
    (∑ ε : Fin n → Bool, (∑ i, sg (ε i) * a i) ^ 2) / (Fintype.card (Fin n → Bool) : ℝ) =
      ∑ i, a i ^ 2 := by
  rw [sum_sq]
  simp

/-! ### On a line -/

lemma line_aux : ∀ (l : List ℝ) (s : ℝ), (∀ a ∈ l, |a| ≤ 1) → |s| ≤ 1 → s + l.sum = 0 →
    ∃ l' : List ℝ, l'.Perm l ∧ ∀ k, |s + (l'.take k).sum| ≤ 1 := by
  intro l
  induction hn : l.length generalizing l with
  | zero =>
    intro s _ hs _
    rw [List.length_eq_zero_iff] at hn
    subst hn
    exact ⟨[], List.Perm.refl _, fun k => by simpa using hs⟩
  | succ n ih =>
    intro s hl hs hsum
    have pick : ∃ a ∈ l, |s + a| ≤ 1 := by
      have ne : l ≠ [] := by rintro rfl; simp at hn
      rw [abs_le] at hs
      by_cases h : s ≤ 0
      · have : ∃ a ∈ l, 0 ≤ a := by
          by_contra hc
          push Not at hc
          have : l.sum < 0 := by
            have := List.sum_lt_sum_of_ne_nil ne (fun a => a) (fun _ => (0:ℝ)) hc
            simpa using this
          linarith
        obtain ⟨a, ha, h0⟩ := this
        have := abs_le.1 (hl a ha)
        exact ⟨a, ha, abs_le.2 ⟨by linarith, by linarith⟩⟩
      · have : ∃ a ∈ l, a < 0 := by
          by_contra hc
          push Not at hc
          have := List.sum_nonneg hc
          linarith
        obtain ⟨a, ha, h0⟩ := this
        have := abs_le.1 (hl a ha)
        exact ⟨a, ha, abs_le.2 ⟨by linarith, by linarith⟩⟩
    obtain ⟨a, ha, hsa⟩ := pick
    have hp := List.perm_cons_erase ha
    obtain ⟨l', h1, h2⟩ := ih (l.erase a) (by rw [List.length_erase_of_mem ha]; omega) (s + a)
      (fun b hb => hl b (List.mem_of_mem_erase hb)) hsa
      (by rw [add_assoc, ← List.sum_cons, ← hp.sum_eq]; exact hsum)
    refine ⟨a :: l', (h1.cons a).trans hp.symm, fun k => ?_⟩
    cases k with
    | zero => simpa using hs
    | succ k =>
      rw [List.take_succ_cons, List.sum_cons, ← add_assoc]
      exact h2 k

/-- on-a-line. -/
theorem on_a_line (l : List ℝ) (hl : ∀ a ∈ l, a ∈ Set.Icc (-1 : ℝ) 1) (h0 : l.sum = 0) :
    ∃ l' : List ℝ, l'.Perm l ∧ ∀ k, (l'.take k).sum ∈ Set.Icc (-1 : ℝ) 1 := by
  obtain ⟨l', h1, h2⟩ := line_aux l 0 (fun a ha => abs_le.2 (hl a ha)) (by simp) (by simpa using h0)
  exact ⟨l', h1, fun k => abs_le.1 (by simpa using h2 k)⟩

/-! ### Turning -/

/-- turning. The index `n` here is the step number `n + 1`. -/
theorem turning (θ : ℝ) (hθ : ∀ m : ℤ, θ ≠ m * (2 * π)) :
    ∃ P : ℝ × ℝ, Tendsto (fun N => ∑ n ∈ range N,
      (1 / ((n:ℝ) + 1)) • (Real.cos (((n:ℝ) + 1) * θ), Real.sin (((n:ℝ) + 1) * θ)))
      atTop (𝓝 P) := by
  set z : ℂ := Complex.exp (θ * Complex.I) with hz
  have hz1 : z ≠ 1 := by
    intro h
    rw [hz, Complex.exp_eq_one_iff] at h
    obtain ⟨m, hm⟩ := h
    apply hθ m
    have := congrArg Complex.im hm
    simpa using this
  have hnz : ‖z‖ = 1 := Complex.norm_exp_ofReal_mul_I θ
  have bound : ∀ N, ‖∑ n ∈ range N, z ^ (n + 1)‖ ≤ 2 / ‖z - 1‖ := by
    intro N
    simp only [pow_succ]
    rw [← sum_mul, geom_sum_eq hz1, norm_mul, hnz, mul_one, norm_div]
    refine div_le_div_of_nonneg_right ?_ (norm_nonneg _)
    refine (norm_sub_le _ _).trans ?_
    rw [norm_pow, hnz, one_pow, norm_one]; norm_num
  have anti : Antitone (fun n : ℕ => 1 / ((n:ℝ) + 1)) := fun a b h =>
    one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right h 1)
  have cauchy := anti.cauchySeq_series_mul_of_tendsto_zero_of_bounded
    tendsto_one_div_add_atTop_nhds_zero_nat bound
  obtain ⟨w, hw⟩ := cauchySeq_tendsto_of_complete cauchy
  refine ⟨(w.re, w.im), ?_⟩
  have key : ∀ n : ℕ, (1 / ((n:ℝ) + 1)) • (Real.cos (((n:ℝ) + 1) * θ),
      Real.sin (((n:ℝ) + 1) * θ)) =
      (((1 / ((n:ℝ) + 1)) • z ^ (n + 1)).re, ((1 / ((n:ℝ) + 1)) • z ^ (n + 1)).im) := by
    intro n
    have e : z ^ (n + 1) = Complex.exp (((((n:ℝ) + 1) * θ : ℝ) : ℂ) * Complex.I) := by
      rw [hz, ← Complex.exp_natCast_mul]; congr 1; push_cast; ring
    rw [e, Complex.smul_re, Complex.smul_im, Complex.exp_ofReal_mul_I_re,
      Complex.exp_ofReal_mul_I_im]
    rfl
  have := ((Complex.continuous_re.tendsto w).comp hw).prodMk_nhds
    ((Complex.continuous_im.tendsto w).comp hw)
  refine this.congr (fun N => ?_)
  simp only [Function.comp, key]
  ext <;> simp [Prod.fst_sum, Prod.snd_sum]

/-! ### The rhythm -/

open Arche.Lessons.SecondProofs.SignedHarmonic in
/-- rhythm. The rule `place p q` lists, in turn, the next `p` positive and the next `q` negative
terms of `1 - 1/2 + 1/3 - ⋯`. -/
theorem rhythm {p q : ℕ} (hp : 1 ≤ p) (hq : 1 ≤ q) :
    Function.Bijective (place p q) ∧
    Tendsto (fun n => ∑ i ∈ range n, (-1:ℝ) ^ place p q i / ((place p q i : ℝ) + 1)) atTop
      (𝓝 (Real.log 2 + 1/2 * Real.log (p/q))) :=
  ⟨(signedHarmonic hp hq).1, (signedHarmonic hp hq).2.1⟩

/-! ### The golden purse -/

lemma geo_tail {q : ℝ} (h0 : 0 ≤ q) (h1 : q < 1) (m : ℕ) :
    HasSum (fun n => q ^ (n + m)) (q ^ m / (1 - q)) := by
  have := (hasSum_geometric_of_lt_one h0 h1).mul_left (q ^ m)
  rw [div_eq_mul_inv]
  exact this.congr_fun (fun n => by rw [pow_add]; ring)

lemma all_paid (q : ℝ) (h0 : 0 < q) (h1 : q < 1) (hq : 1/2 ≤ q) (x : ℝ)
    (hx : x ∈ Set.Icc 0 (q / (1 - q))) :
    ∃ s : Set ℕ, HasSum (s.indicator (fun n => q ^ (n + 1))) x := by
  have hq1 : 0 < 1 - q := by linarith
  let r : ℕ → ℝ := fun N => Nat.rec (motive := fun _ => ℝ) x
    (fun n t => if q ^ (n + 1) ≤ t then t - q ^ (n + 1) else t) N
  let s : Set ℕ := {n | q ^ (n + 1) ≤ r n}
  have hrec : ∀ n, r (n + 1) = if q ^ (n + 1) ≤ r n then r n - q ^ (n + 1) else r n := fun _ => rfl
  have inv : ∀ n, 0 ≤ r n ∧ r n ≤ q ^ (n + 1) / (1 - q) := by
    intro n
    induction n with
    | zero => exact ⟨hx.1, by simpa [r] using hx.2⟩
    | succ n ih =>
      rw [hrec]
      split_ifs with h
      · refine ⟨by linarith, ?_⟩
        have : q ^ (n + 1 + 1) / (1 - q) = q ^ (n + 1) / (1 - q) - q ^ (n + 1) := by
          field_simp; ring
        linarith [ih.2]
      · refine ⟨ih.1, (not_le.1 h).le.trans ?_⟩
        rw [le_div_iff₀ hq1, pow_succ q (n + 1)]
        have := pow_pos h0 (n + 1)
        nlinarith
  have part : ∀ N, ∑ n ∈ range N, s.indicator (fun n => q ^ (n + 1)) n = x - r N := by
    intro N
    induction N with
    | zero => simp [r]
    | succ N ih =>
      rw [sum_range_succ, ih, hrec]
      by_cases h : q ^ (N + 1) ≤ r N
      · rw [Set.indicator_of_mem (show N ∈ s from h), ite_eq_left h]; ring
      · rw [Set.indicator_of_notMem (show N ∉ s from h), ite_eq_right h]; ring
  have rlim : Tendsto r atTop (𝓝 0) := by
    refine squeeze_zero (fun n => (inv n).1) (fun n => (inv n).2) ?_
    have := ((tendsto_pow_atTop_nhds_zero_of_lt_one h0.le h1).comp
      (tendsto_add_atTop_nat 1)).div_const (1 - q)
    rwa [zero_div] at this
  refine ⟨s, ?_⟩
  rw [hasSum_iff_tendsto_nat_of_nonneg
    (fun n => Set.indicator_nonneg (fun _ _ => by positivity) n)]
  simp only [part]
  simpa using rlim.const_sub x

lemma not_all_paid (q : ℝ) (h0 : 0 < q) (h1 : q < 1) (hq : q < 1/2) :
    ∃ x ∈ Set.Icc 0 (q / (1 - q)), ∀ s : Set ℕ, ¬ HasSum (s.indicator (fun n => q ^ (n + 1))) x := by
  have hq1 : 0 < 1 - q := by linarith
  have gap : q ^ 2 / (1 - q) < q := by
    rw [div_lt_iff₀ hq1]; nlinarith
  set x := (q ^ 2 / (1 - q) + q) / 2 with hx
  have hxq : x < q := by rw [hx]; linarith
  have hxg : q ^ 2 / (1 - q) < x := by rw [hx]; linarith
  have hx0 : 0 ≤ x := le_trans (by positivity) hxg.le
  refine ⟨x, ⟨hx0, hxq.le.trans ?_⟩, fun s hs => ?_⟩
  · rw [le_div_iff₀ hq1]; nlinarith
  have nn : ∀ n, 0 ≤ s.indicator (fun n => q ^ (n + 1)) n :=
    fun n => Set.indicator_nonneg (fun _ _ => by positivity) n
  by_cases h : 0 ∈ s
  · have := le_hasSum hs 0 (fun i _ => nn i)
    rw [Set.indicator_of_mem h] at this
    simp at this
    linarith
  · have h2 := (hasSum_nat_add_iff' 1).2 hs
    rw [sum_range_one, Set.indicator_of_notMem h, sub_zero] at h2
    have := hasSum_le (fun n => ?_) h2 (geo_tail h0.le h1 2)
    · linarith
    · exact Set.indicator_le_self' (fun _ _ => by positivity) (n + 1)

open Real in
lemma golden_count (n : ℕ) (hn : 1 ≤ n) :
    ∃ T : Finset ℝ,
      (∀ S ⊆ range n, ∑ k ∈ S, goldenRatio ^ k ∈ T) ∧ (T.card : ℝ) ≤ 7 * goldenRatio ^ n := by
  classical
  have hφ := goldenRatio_pos
  have hφ1 := one_lt_goldenRatio
  have hψ0 := goldenConj_neg
  have hψ1 := neg_one_lt_goldenConj
  have h5 : (0:ℝ) < √5 := by positivity
  have h5l : (2.236:ℝ) < √5 := by
    rw [Real.lt_sqrt (by norm_num)]; norm_num
  have hφv : goldenRatio = (1 + √5) / 2 := rfl
  have h5u : √5 < 2.237 := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have sub5 : goldenRatio - goldenConj = √5 := goldenRatio_sub_goldenConj
  set B : Finset ℤ := Finset.Ioo ⌊-goldenRatio / √5⌋ ⌈(goldenRatio ^ (n+1) + 1) / √5⌉ with hB
  let A : ℤ → Finset ℤ := fun b =>
    Finset.Ioo ⌊-1 - (b:ℝ) * goldenConj⌋ ⌈goldenRatio - (b:ℝ) * goldenConj⌉
  let T : Finset ℝ := B.biUnion (fun b => (A b).image (fun a : ℤ => (a:ℝ) + b * goldenRatio))
  have icc : ∀ lo hi : ℝ, lo < hi → ((Finset.Ioo ⌊lo⌋ ⌈hi⌉).card : ℝ) < hi - lo + 1 := by
    intro lo hi h
    have h' : ⌊lo⌋ < ⌈hi⌉ := by
      have := (Int.floor_le lo).trans_lt (h.trans_le (Int.le_ceil hi))
      exact_mod_cast this
    have e : ((Finset.Ioo ⌊lo⌋ ⌈hi⌉).card : ℝ) = (⌈hi⌉ : ℝ) - ⌊lo⌋ - 1 := by
      rw [Int.card_Ioo]
      have : ((⌈hi⌉ - ⌊lo⌋ - 1).toNat : ℤ) = ⌈hi⌉ - ⌊lo⌋ - 1 := Int.toNat_of_nonneg (by omega)
      exact_mod_cast this
    rw [e]
    have := Int.ceil_lt_add_one hi
    have := Int.sub_one_lt_floor lo
    linarith
  refine ⟨T, fun S hS => ?_, ?_⟩
  · have rep : ∀ S : Finset ℕ, ∃ a b : ℤ, ∑ k ∈ S, goldenRatio ^ k = a + b * goldenRatio ∧
        ∑ k ∈ S, goldenConj ^ k = a + b * goldenConj := by
      intro S
      induction S using Finset.induction with
      | empty => exact ⟨0, 0, by simp, by simp⟩
      | insert k S hk ih =>
        obtain ⟨a, b, h1, h2⟩ := ih
        have pw : ∀ k : ℕ, ∃ c d : ℤ, goldenRatio ^ k = c + d * goldenRatio ∧
            goldenConj ^ k = c + d * goldenConj := by
          intro k
          induction k with
          | zero => exact ⟨1, 0, by simp, by simp⟩
          | succ k ih =>
            obtain ⟨c, d, h1, h2⟩ := ih
            refine ⟨d, c + d, ?_, ?_⟩
            · rw [pow_succ, h1]; push_cast; linear_combination (d:ℝ) * goldenRatio_sq
            · rw [pow_succ, h2]; push_cast; linear_combination (d:ℝ) * goldenConj_sq
        obtain ⟨c, d, h3, h4⟩ := pw k
        refine ⟨c + a, d + b, ?_, ?_⟩
        · rw [sum_insert hk, h1, h3]; push_cast; ring
        · rw [sum_insert hk, h2, h4]; push_cast; ring
    obtain ⟨a, b, h1, h2⟩ := rep S
    -- bounds for the sum and for its conjugate
    have up : ∑ k ∈ S, goldenRatio ^ k < goldenRatio ^ (n+1) := by
      refine lt_of_le_of_lt (sum_le_sum_of_subset_of_nonneg hS (fun _ _ _ => by positivity)) ?_
      have : ∀ m : ℕ, ∑ k ∈ range m, goldenRatio ^ k = goldenRatio ^ (m+1) - goldenRatio := by
        intro m
        induction m with
        | zero => simp
        | succ m ih =>
          rw [sum_range_succ, ih]
          linear_combination (-(goldenRatio ^ m)) * goldenRatio_sq
      rw [this]; linarith
    have low : 0 ≤ ∑ k ∈ S, goldenRatio ^ k := sum_nonneg (fun _ _ => by positivity)
    -- the conjugate
    set t := -goldenConj with ht
    have ht0 : 0 < t := by linarith
    have ht1 : t < 1 := by linarith
    have ht2 : t ^ 2 = 1 - t := by
      rw [ht, neg_sq, goldenConj_sq]; ring
    have even_odd : ∀ m : ℕ, -1 < ∑ k ∈ S.filter (· < m), goldenConj ^ k ∧
        ∑ k ∈ S.filter (· < m), goldenConj ^ k < goldenRatio := by
      intro m
      set F := S.filter (· < m)
      have FR : F ⊆ range m := fun k hk => mem_range.2 (mem_filter.1 hk).2
      have pos : ∀ k : ℕ, Even k → 0 ≤ goldenConj ^ k := fun k hk => hk.pow_nonneg _
      have neg : ∀ k : ℕ, ¬ Even k → goldenConj ^ k ≤ 0 := fun k hk =>
        (Odd.pow_neg (Nat.not_even_iff_odd.1 hk) hψ0).le
      have split := sum_filter_add_sum_filter_not F Even (fun k => goldenConj ^ k)
      have hi : ∑ k ∈ F.filter Even, goldenConj ^ k ≤ ∑ k ∈ (range m).filter Even, goldenConj ^ k :=
        sum_le_sum_of_subset_of_nonneg (filter_subset_filter _ FR)
          (fun k hk _ => pos k (mem_filter.1 hk).2)
      have lo : ∑ k ∈ (range m).filter (¬ Even ·), goldenConj ^ k ≤
          ∑ k ∈ F.filter (¬ Even ·), goldenConj ^ k := by
        have := sum_le_sum_of_subset_of_nonneg (f := fun k => -goldenConj ^ k)
          (filter_subset_filter (fun k => ¬ Even k) FR)
          (fun k hk _ => neg_nonneg.2 (neg k (mem_filter.1 hk).2))
        simpa using this
      have hi0 : ∑ k ∈ F.filter (¬ Even ·), goldenConj ^ k ≤ 0 :=
        sum_nonpos (fun k hk => neg k (mem_filter.1 hk).2)
      have lo0 : 0 ≤ ∑ k ∈ F.filter Even, goldenConj ^ k :=
        sum_nonneg (fun k hk => pos k (mem_filter.1 hk).2)
      have bounds : ∀ m : ℕ, ∑ k ∈ (range m).filter Even, goldenConj ^ k < goldenRatio ∧
          -1 < ∑ k ∈ (range m).filter (¬ Even ·), goldenConj ^ k := by
        have exact2 : ∀ j : ℕ,
            ∑ k ∈ (range (2*j)).filter Even, goldenConj ^ k = goldenRatio * (1 - t ^ (2*j)) ∧
            ∑ k ∈ (range (2*j)).filter (¬ Even ·), goldenConj ^ k = -(1 - t ^ (2*j)) := by
          have hφt : goldenRatio * t = 1 := by
            rw [ht, mul_neg, goldenRatio_mul_goldenConj, neg_neg]
          have hψ : goldenConj = -t := by rw [ht, neg_neg]
          intro j
          induction j with
          | zero => simp
          | succ j ih =>
            have e2 : Even (2*j) := even_two_mul j
            have o : ¬ Even (2*j+1) := Nat.not_even_iff_odd.2 (odd_two_mul_add_one j)
            rw [show 2*(j+1) = 2*j+1+1 by ring, range_add_one, range_add_one]
            simp only [filter_insert, not_true_eq_false, ite_false, o, e2, not_false_eq_true, ite_true]
            rw [sum_insert (by simp), sum_insert (by simp), ih.1, ih.2, hψ, e2.neg_pow,
              (odd_two_mul_add_one j).neg_pow]
            constructor
            · have : goldenRatio * t ^ 2 = t := by rw [sq, ← mul_assoc, hφt, one_mul]
              have key : goldenRatio * (1 - t ^ 2) = 1 := by
                rw [mul_sub, this, mul_one]
                have := goldenRatio_add_goldenConj
                linarith
              rw [show 2*j+1+1 = 2*j+2 by ring, pow_add t (2*j) 2]
              linear_combination (-(t ^ (2*j))) * key
            · rw [show 2*j+1+1 = 2*j+2 by ring, pow_add t (2*j) 2, pow_add t (2*j) 1]
              linear_combination (-(t ^ (2*j))) * ht2
        intro m
        have hm : range m ⊆ range (2*m) := range_subset_range.2 (by omega)
        have h1 : ∑ k ∈ (range m).filter Even, goldenConj ^ k ≤
            ∑ k ∈ (range (2*m)).filter Even, goldenConj ^ k :=
          sum_le_sum_of_subset_of_nonneg (filter_subset_filter _ hm)
            (fun k hk _ => pos k (mem_filter.1 hk).2)
        have h2 : ∑ k ∈ (range (2*m)).filter (¬ Even ·), goldenConj ^ k ≤
            ∑ k ∈ (range m).filter (¬ Even ·), goldenConj ^ k := by
          have := sum_le_sum_of_subset_of_nonneg (f := fun k => -goldenConj ^ k)
            (filter_subset_filter (fun k => ¬ Even k) hm)
            (fun k hk _ => neg_nonneg.2 (neg k (mem_filter.1 hk).2))
          simpa using this
        have tp := pow_pos ht0 (2*m)
        rw [(exact2 m).1] at h1
        rw [(exact2 m).2] at h2
        constructor
        · nlinarith
        · linarith
      have := bounds m
      constructor <;> linarith
    have conj : -1 < ∑ k ∈ S, goldenConj ^ k ∧ ∑ k ∈ S, goldenConj ^ k < goldenRatio := by
      have e : S.filter (· < n) = S := filter_true_of_mem (fun k hk => mem_range.1 (hS hk))
      have := even_odd n
      rwa [e] at this
    rw [h1] at up low
    rw [h2] at conj
    have diff : (b:ℝ) * √5 = (a + b * goldenRatio) - (a + b * goldenConj) := by
      rw [← sub5]; ring
    refine mem_biUnion.2 ⟨b, ?_, mem_image.2 ⟨a, ?_, h1.symm⟩⟩
    · rw [hB, mem_Ioo, Int.floor_lt, Int.lt_ceil, div_lt_iff₀ h5, lt_div_iff₀ h5]
      constructor <;> linarith [conj.1, conj.2]
    · simp only [A, mem_Ioo, Int.floor_lt, Int.lt_ceil]
      constructor <;> linarith [conj.1, conj.2]
  · have hA : ∀ b, (A b).card ≤ 3 := by
      intro b
      have := icc (-1 - (b:ℝ) * goldenConj) (goldenRatio - (b:ℝ) * goldenConj) (by linarith)
      have h4 : ((A b).card : ℝ) < 4 := by
        refine this.trans ?_
        rw [hφv]; linarith
      have : (A b).card < 4 := by exact_mod_cast h4
      omega
    have hTB : T.card ≤ B.card * 3 := by
      refine card_biUnion_le_card_mul _ _ _ (fun b _ => ?_)
      exact card_image_le.trans (hA b)
    have hP : goldenRatio ≤ goldenRatio ^ n := by
      simpa using pow_le_pow_right₀ hφ1.le hn
    have hBc : (B.card : ℝ) < (goldenRatio ^ (n+1) + 1) / √5 - -goldenRatio / √5 + 1 := by
      apply icc
      apply div_lt_div_of_pos_right _ h5
      have := pow_pos hφ (n+1)
      linarith
    have e : (goldenRatio ^ (n+1) + 1) / √5 - -goldenRatio / √5 =
        (goldenRatio ^ n * goldenRatio + 1 + goldenRatio) / √5 := by
      rw [pow_succ]; ring
    have h7 : (goldenRatio ^ n * goldenRatio + 1 + goldenRatio) / √5 + 1 ≤
        7/3 * goldenRatio ^ n := by
      rw [← le_sub_iff_add_le, div_le_iff₀ h5]
      set P := goldenRatio ^ n
      have g1 : (1.618:ℝ) < goldenRatio := by rw [hφv]; linarith
      have g2 : goldenRatio < 1.619 := by rw [hφv]; linarith
      have c : 3.5 ≤ (7/3) * √5 - goldenRatio := by linarith
      have d : √5 + 1 + goldenRatio ≤ 4.86 := by linarith
      nlinarith [mul_le_mul_of_nonneg_left c (show 0 ≤ P by positivity)]
    have : (T.card : ℝ) ≤ (B.card : ℝ) * 3 := by exact_mod_cast hTB
    rw [e] at hBc
    linarith

/-- golden. First part: for `0 < q < 1` every number of `[0, q/(1-q)]` is the sum of a subfamily of
`q, q², …` (index `n` is the power `n + 1`) if and only if `q ≥ 1/2`. Second part: for
`q = (√5-1)/2` and `n ≥ 1` the set of the sums over the subsets of `{q, …, q^n}` is finite with at
most `7 q^(-n)` members. -/
theorem golden :
    (∀ q : ℝ, 0 < q → q < 1 →
      ((∀ x ∈ Set.Icc 0 (q / (1 - q)),
          ∃ s : Set ℕ, HasSum (s.indicator (fun n => q ^ (n + 1))) x) ↔ 1/2 ≤ q)) ∧
    (∀ n : ℕ, 1 ≤ n → ∀ q : ℝ, q = (√5 - 1) / 2 →
      (((Finset.Icc 1 n).powerset.image (fun S => ∑ k ∈ S, q ^ k)).card : ℝ) ≤ 7 / q ^ n) := by
  constructor
  · intro q h0 h1
    constructor
    · intro h
      by_contra hc
      obtain ⟨x, hx, hn⟩ := not_all_paid q h0 h1 (not_le.1 hc)
      obtain ⟨s, hs⟩ := h x hx
      exact hn s hs
    · intro hq x hx
      exact all_paid q h0 h1 hq x hx
  · intro n hn q hq
    obtain ⟨T, hT, hc⟩ := golden_count n hn
    have hφ := Real.goldenRatio_pos
    have hqφ : q * Real.goldenRatio = 1 := by
      have h5 : √5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
      rw [hq, show Real.goldenRatio = (1 + √5) / 2 from rfl]
      linear_combination h5 / 4
    have hq0 : q ≠ 0 := by
      rintro rfl
      simp at hqφ
    have hsub : (Finset.Icc 1 n).powerset.image (fun S => ∑ k ∈ S, q ^ k) ⊆
        T.image (fun t => t * q ^ n) := by
      intro y hy
      obtain ⟨S, hS, rfl⟩ := mem_image.1 hy
      rw [mem_powerset] at hS
      have mem : ∀ k ∈ S, 1 ≤ k ∧ k ≤ n := fun k hk => Finset.mem_Icc.1 (hS hk)
      refine mem_image.2 ⟨_, hT (S.image (fun k => n - k)) (fun j hj => ?_), ?_⟩
      · obtain ⟨k, hk, rfl⟩ := mem_image.1 hj
        have := mem k hk
        exact mem_range.2 (by omega)
      · rw [sum_image (fun a ha b hb h => by
          have h1 := mem a ha
          have h2 := mem b hb
          have h' : n - a = n - b := h
          omega), sum_mul]
        refine sum_congr rfl (fun k hk => ?_)
        have hk' := (mem k hk).2
        have e : q ^ n = q ^ (n - k) * q ^ k := by rw [← pow_add, Nat.sub_add_cancel hk']
        rw [e, ← mul_assoc, ← mul_pow, mul_comm Real.goldenRatio, hqφ, one_pow, one_mul]
    have h1 := (card_le_card hsub).trans card_image_le
    have h2 : (7:ℝ) / q ^ n = 7 * Real.goldenRatio ^ n := by
      rw [div_eq_iff (pow_ne_zero _ hq0), mul_assoc, ← mul_pow, mul_comm Real.goldenRatio, hqφ,
        one_pow, mul_one]
    rw [h2]
    exact le_trans (by exact_mod_cast h1) hc

/-! ### The uniform distribution -/

section Uniform

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

/-- The points `-1 + (2k+1)/2^n`. -/
noncomputable def pt (n k : ℕ) : ℝ := -1 + (2 * k + 1) / 2 ^ n

noncomputable def bsum (n : ℕ) (s : Fin n → Bool) : ℝ := ∑ i : Fin n, sg (s i) / 2 ^ ((i:ℕ) + 1)

lemma bsum_cons (n : ℕ) (b : Bool) (s : Fin n → Bool) :
    bsum (n + 1) (Fin.cons b s) = sg b / 2 + bsum n s / 2 := by
  unfold bsum
  rw [Fin.sum_univ_succ, Finset.sum_div]
  simp only [Fin.cons_zero, Fin.cons_succ, Fin.val_zero, Fin.val_succ, zero_add, pow_one]
  congr 1
  refine sum_congr rfl (fun i _ => ?_)
  rw [pow_succ _ ((i:ℕ)+1)]; ring

lemma sum_bsum (n : ℕ) (f : ℝ → ℝ) :
    ∑ s : Fin n → Bool, f (bsum n s) = ∑ k ∈ range (2 ^ n), f (pt n k) := by
  induction n generalizing f with
  | zero => simp [bsum, pt]
  | succ n ih =>
    rw [← (Fin.consEquiv (fun _ : Fin (n + 1) => Bool)).sum_comp, Fintype.sum_prod_type,
      Fintype.sum_bool]
    simp only [Fin.consEquiv_apply, bsum_cons]
    rw [ih (fun y => f (sg true / 2 + y / 2)), ih (fun y => f (sg false / 2 + y / 2)),
      pow_succ, mul_two, sum_range_add, add_comm]
    have h2 : (2:ℝ) ^ n ≠ 0 := by positivity
    congr 1
    · refine sum_congr rfl (fun k _ => ?_)
      congr 1
      simp only [sg, pt, Bool.false_eq_true, ite_false, pow_succ]
      field_simp
      ring
    · refine sum_congr rfl (fun k _ => ?_)
      congr 1
      simp only [sg, pt, ite_true, pow_succ]
      push_cast
      field_simp
      ring

/-- Counting the points in an interval. -/
lemma count_le (n : ℕ) (u v : ℝ) (h : u ≤ v) :
    (((range (2 ^ n)).filter (fun k => pt n k ∈ Set.Icc u v)).card : ℝ) ≤
      (v - u) * 2 ^ n / 2 + 1 := by
  set F := (range (2 ^ n)).filter (fun k => pt n k ∈ Set.Icc u v)
  have h2 : (0:ℝ) < 2 ^ n := by positivity
  rcases F.eq_empty_or_nonempty with he | hne
  · rw [he]; simp
    have := mul_nonneg (sub_nonneg.2 h) h2.le
    linarith
  set a := F.min' hne
  set b := F.max' hne
  have ha := (mem_filter.1 (F.min'_mem hne)).2.1
  have hb := (mem_filter.1 (F.max'_mem hne)).2.2
  have hab : a ≤ b := F.min'_le _ (F.max'_mem hne)
  have sub : F ⊆ Finset.Icc a b := fun k hk =>
    Finset.mem_Icc.2 ⟨F.min'_le _ hk, F.le_max' _ hk⟩
  have c := card_le_card sub
  rw [Nat.card_Icc] at c
  have c' : (F.card : ℝ) ≤ (b:ℝ) + 1 - a := by
    have : (F.card : ℝ) ≤ ((b + 1 - a : ℕ) : ℝ) := by exact_mod_cast c
    rwa [Nat.cast_sub (by omega), Nat.cast_add, Nat.cast_one] at this
  have d : (2 * (b:ℝ) + 1) / 2 ^ n - (2 * (a:ℝ) + 1) / 2 ^ n ≤ v - u := by
    unfold pt at ha hb
    linarith
  rw [div_sub_div_same, div_le_iff₀ h2] at d
  linarith

lemma count_ge (n : ℕ) (u v : ℝ) (hu : -1 ≤ u) (hv : v ≤ 1) :
    (v - u) * 2 ^ n / 2 - 3 ≤
      (((range (2 ^ n)).filter (fun k => pt n k ∈ Set.Ioo u v)).card : ℝ) := by
  have h2 : (0:ℝ) < 2 ^ n := by positivity
  set lo := (u + 1) * 2 ^ n / 2 with hlo
  set hi := (v + 1) * 2 ^ n / 2 with hhi
  have hlo0 : 0 ≤ lo := by
    have := mul_nonneg (show 0 ≤ u + 1 by linarith) h2.le
    positivity
  have e : (v - u) * 2 ^ n / 2 = hi - lo := by rw [hlo, hhi]; ring
  set a := ⌊lo⌋₊ + 1 with ha
  set b := ⌊hi - 1/2⌋₊ with hb
  by_cases hsmall : hi - lo ≤ 2
  · refine le_trans ?_ (Nat.cast_nonneg _)
    linarith
  have hhi2 : 0 ≤ hi - 1/2 := by linarith
  have sub : Finset.Ico a b ⊆ (range (2 ^ n)).filter (fun k => pt n k ∈ Set.Ioo u v) := by
    intro k hk
    rw [Finset.mem_Ico] at hk
    have k1 : lo < k := by
      have := Nat.lt_floor_add_one lo
      have h : ((⌊lo⌋₊ + 1 : ℕ) : ℝ) ≤ k := by exact_mod_cast hk.1
      push_cast at h; linarith
    have k2 : (k:ℝ) + 1 ≤ hi - 1/2 := by
      have h : ((k + 1 : ℕ) : ℝ) ≤ b := by exact_mod_cast hk.2
      push_cast at h
      exact h.trans (Nat.floor_le hhi2)
    have hi_le : hi ≤ 2 ^ n := by
      rw [hhi]
      have := mul_le_mul_of_nonneg_right (show v + 1 ≤ 2 by linarith) h2.le
      linarith
    refine mem_filter.2 ⟨mem_range.2 ?_, ?_⟩
    · have : (k:ℝ) < 2 ^ n := by linarith
      exact_mod_cast this
    · unfold pt
      constructor
      · have : u + 1 < (2 * (k:ℝ) + 1) / 2 ^ n := by
          rw [lt_div_iff₀ h2]; rw [hlo] at k1; linarith
        linarith
      · have : (2 * (k:ℝ) + 1) / 2 ^ n < v + 1 := by
          rw [div_lt_iff₀ h2]; rw [hhi] at k2; linarith
        linarith
  have c := card_le_card sub
  rw [Nat.card_Ico] at c
  have c' : (b:ℝ) - a ≤ (((range (2 ^ n)).filter (fun k => pt n k ∈ Set.Ioo u v)).card : ℝ) := by
    have h1 : b ≤ ((range (2 ^ n)).filter (fun k => pt n k ∈ Set.Ioo u v)).card + a := by omega
    have : (b:ℝ) ≤ (((range (2 ^ n)).filter (fun k => pt n k ∈ Set.Ioo u v)).card : ℝ) + a := by
      exact_mod_cast h1
    linarith
  have f1 : (a:ℝ) ≤ lo + 1 := by
    rw [ha]; push_cast
    linarith [Nat.floor_le hlo0]
  have f2 : hi - 3/2 ≤ b := by
    have := Nat.lt_floor_add_one (hi - 1/2)
    rw [← hb] at this; linarith
  linarith

/-- uniform. The `ε n` are independent, each `1` or `-1` with probability `1/2`; the term number
`n` (from zero) is `ε n / 2^(n+1)`. -/
theorem uniform (ε : ℕ → Ω → ℝ) (hm : ∀ n, Measurable (ε n)) (hi : iIndepFun ε P)
    (h1 : ∀ n, P.real {ω | ε n ω = 1} = 1/2) (h2 : ∀ n, P.real {ω | ε n ω = -1} = 1/2)
    (u v : ℝ) (hu : -1 ≤ u) (huv : u < v) (hv : v ≤ 1) :
    (∀ᵐ ω ∂P, Summable (fun n => ε n ω / 2 ^ (n + 1))) ∧
    P.real {ω | ∑' n, ε n ω / 2 ^ (n + 1) ∈ Set.Icc u v} = (v - u) / 2 ∧
    P.real {ω | ∑' n, ε n ω / 2 ^ (n + 1) ∈ Set.Ioo u v} = (v - u) / 2 := by
  classical
  have mset : ∀ n (c : ℝ), MeasurableSet {ω | ε n ω = c} := fun n c =>
    hm n (measurableSet_singleton c)
  have vals : ∀ᵐ ω ∂P, ∀ n, ε n ω = 1 ∨ ε n ω = -1 := by
    rw [ae_all_iff]
    intro n
    have d : Disjoint {ω | ε n ω = 1} {ω | ε n ω = -1} := by
      rw [Set.disjoint_left]
      intro ω a b
      simp only [Set.mem_ofPred_eq] at a b
      rw [a] at b; norm_num at b
    have tot : P.real ({ω | ε n ω = 1} ∪ {ω | ε n ω = -1}) = 1 := by
      rw [measureReal_union d (mset n _), h1, h2]; norm_num
    have ms := (mset n 1).union (mset n (-1))
    have : P ({ω | ε n ω = 1} ∪ {ω | ε n ω = -1})ᶜ = 0 := by
      rw [prob_compl_eq_zero_iff ms, ← ENNReal.toReal_eq_one_iff]
      exact tot
    exact this
  set X : Ω → ℝ := fun ω => ∑' n, ε n ω / 2 ^ (n + 1) with hX
  have geo : HasSum (fun n : ℕ => (1:ℝ) / 2 ^ (n + 1)) 1 := by
    have h := hasSum_geometric_two' (1:ℝ)
    exact h.congr_fun (fun n => by rw [pow_succ]; ring)
  have good : ∀ᵐ ω ∂P, Summable (fun n => ε n ω / 2 ^ (n + 1)) ∧
      ∀ n, |X ω - ∑ i ∈ range n, ε i ω / 2 ^ (i + 1)| ≤ 1 / 2 ^ n := by
    filter_upwards [vals] with ω hω
    have nb : ∀ n, ‖ε n ω / 2 ^ (n + 1)‖ ≤ 1 / 2 ^ (n + 1) := by
      intro n
      rw [norm_div, norm_pow, Real.norm_two]
      apply div_le_div_of_nonneg_right _ (by positivity)
      rcases hω n with h | h <;> simp [h]
    have s : Summable (fun n => ε n ω / 2 ^ (n + 1)) := Summable.of_norm_bounded geo.summable nb
    refine ⟨s, fun n => ?_⟩
    have split := s.sum_add_tsum_nat_add n
    have tail : HasSum (fun i : ℕ => (1:ℝ) / 2 ^ (i + n + 1)) (1 / 2 ^ n) := by
      have := geo.mul_left (1 / (2:ℝ) ^ n)
      rw [mul_one] at this
      refine this.congr_fun (fun i => ?_)
      rw [show i + n + 1 = n + (i + 1) by ring, pow_add]; ring
    have := tsum_of_norm_bounded tail (fun i => nb (i + n))
    rw [Real.norm_eq_abs] at this
    have e : X ω - ∑ i ∈ range n, ε i ω / 2 ^ (i + 1) = ∑' i, ε (i + n) ω / 2 ^ (i + n + 1) := by
      simp only [hX]; rw [← split]; ring
    rw [e]; exact this
  -- the law of the first n signs
  let C : (n : ℕ) → (Fin n → Bool) → Set Ω := fun n s => {ω | ∀ i : Fin n, ε i ω = sg (s i)}
  have mC : ∀ n s, MeasurableSet (C n s) := by
    intro n s
    have : C n s = ⋂ i : Fin n, {ω | ε i ω = sg (s i)} := by ext; simp [C]
    rw [this]
    exact MeasurableSet.iInter (fun i => mset _ _)
  have pC : ∀ n s, P.real (C n s) = 1 / 2 ^ n := by
    intro n s
    have hind : iIndepFun (fun i : Fin n => ε i) P := hi.precomp Fin.val_injective
    have := hind.measure_inter_preimage_eq_mul (Finset.univ) (sets := fun i => {sg (s i)})
      (fun i _ => measurableSet_singleton _)
    have e : C n s = ⋂ i ∈ (Finset.univ : Finset (Fin n)), ε i ⁻¹' {sg (s i)} := by
      ext; simp [C]
    have each : ∀ i : Fin n, P.real (ε i ⁻¹' {sg (s i)}) = 1/2 := by
      intro i
      unfold sg
      split_ifs
      · exact h1 i
      · exact h2 i
    unfold Measure.real
    rw [e, this, ENNReal.toReal_prod]
    have : ∀ i : Fin n, (P (ε i ⁻¹' {sg (s i)})).toReal = 1/2 := each
    simp only [this, prod_const, card_univ, Fintype.card_fin, div_pow, one_pow]
  have dC : ∀ n, Pairwise (Function.onFun Disjoint (C n)) := by
    intro n s t hst
    rw [Function.onFun, Set.disjoint_left]
    intro ω a b
    apply hst
    funext i
    have := (a i).symm.trans (b i)
    unfold sg at this
    revert this
    cases s i <;> cases t i <;> norm_num
  have pU : ∀ n (p : ℝ → Prop) [DecidablePred p],
      P.real (⋃ s ∈ univ.filter (fun s => p (bsum n s)), C n s) =
        (((range (2 ^ n)).filter (fun k => p (pt n k))).card : ℝ) / 2 ^ n := by
    intro n p _
    rw [measureReal_biUnion_finset (fun s _ t _ h => dC n h) (fun s _ => mC n s)]
    simp only [pC]
    rw [sum_const, nsmul_eq_mul, mul_one_div]
    congr 1
    have := sum_bsum n (fun y => if p y then 1 else 0)
    rw [← sum_filter, ← sum_filter, sum_const, sum_const] at this
    simpa using this
  have inC : ∀ᵐ ω ∂P, ∀ n, ∃ s : Fin n → Bool, ω ∈ C n s ∧
      bsum n s = ∑ i ∈ range n, ε i ω / 2 ^ (i + 1) := by
    filter_upwards [vals] with ω hω n
    refine ⟨fun i => decide (ε i ω = 1), ?_⟩
    have c : ω ∈ C n (fun i => decide (ε i ω = 1)) := by
      intro i
      rcases hω i with h | h <;> simp [sg, h]
    refine ⟨c, ?_⟩
    unfold bsum
    rw [← Fin.sum_univ_eq_sum_range (fun i => ε i ω / 2 ^ (i + 1))]
    exact sum_congr rfl (fun i _ => by rw [c i])
  have mem_bsum : ∀ n s ω, ω ∈ C n s → bsum n s = ∑ i ∈ range n, ε i ω / 2 ^ (i + 1) := by
    intro n s ω h
    unfold bsum
    rw [← Fin.sum_univ_eq_sum_range (fun i => ε i ω / 2 ^ (i + 1))]
    exact sum_congr rfl (fun i _ => by rw [h i])
  have half : Tendsto (fun n : ℕ => (1:ℝ) / 2 ^ n) atTop (𝓝 0) := by
    have := tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1/2:ℝ)) (by norm_num) (by norm_num)
    simpa [div_pow] using this
  have upper : P.real {ω | X ω ∈ Set.Icc u v} ≤ (v - u) / 2 := by
    have bd : ∀ n : ℕ, P.real {ω | X ω ∈ Set.Icc u v} ≤ (v - u) / 2 + 2 * (1 / 2 ^ n) := by
      intro n
      have h2n : (0:ℝ) < 2 ^ n := by positivity
      set δ : ℝ := 1 / 2 ^ n with hδ
      have δ0 : 0 < δ := by positivity
      have le : {ω | X ω ∈ Set.Icc u v} ≤ᵐ[P]
          (⋃ s ∈ univ.filter (fun s => bsum n s ∈ Set.Icc (u - δ) (v + δ)), C n s : Set Ω) := by
        filter_upwards [good, inC] with ω g c hω
        obtain ⟨s, hs, he⟩ := c n
        have d := abs_le.1 (g.2 n)
        refine Set.mem_iUnion₂.2 ⟨s, mem_filter.2 ⟨mem_univ _, ?_⟩, hs⟩
        rw [he]
        change X ω ∈ Set.Icc u v at hω
        constructor <;> linarith [hω.1, hω.2, d.1, d.2]
      have m := ENNReal.toReal_mono (measure_ne_top P _) (measure_mono_ae le)
      change P.real _ ≤ P.real _ at m
      rw [pU n (fun y => y ∈ Set.Icc (u - δ) (v + δ))] at m
      refine m.trans ?_
      have c := count_le n (u - δ) (v + δ) (by linarith)
      rw [div_le_iff₀ h2n]
      refine c.trans (le_of_eq ?_)
      rw [hδ]; field_simp; ring
    refine ge_of_tendsto' (x := atTop) ?_ bd
    simpa using (half.const_mul 2).const_add ((v - u) / 2)
  have lower : (v - u) / 2 ≤ P.real {ω | X ω ∈ Set.Ioo u v} := by
    have bd : ∀ n : ℕ, (v - u) / 2 - 4 * (1 / 2 ^ n) ≤ P.real {ω | X ω ∈ Set.Ioo u v} := by
      intro n
      have h2n : (0:ℝ) < 2 ^ n := by positivity
      set δ : ℝ := 1 / 2 ^ n with hδ
      have δ0 : 0 < δ := by positivity
      by_cases hsmall : v - u ≤ 2 * δ
      · refine le_trans ?_ measureReal_nonneg
        linarith
      have le : (⋃ s ∈ univ.filter (fun s => bsum n s ∈ Set.Ioo (u + δ) (v - δ)), C n s : Set Ω)
          ≤ᵐ[P] {ω | X ω ∈ Set.Ioo u v} := by
        filter_upwards [good] with ω g hω
        obtain ⟨s, hs, hC⟩ := Set.mem_iUnion₂.1 hω
        have hs := (mem_filter.1 hs).2
        rw [mem_bsum n s ω hC] at hs
        have d := abs_le.1 (g.2 n)
        change X ω ∈ Set.Ioo u v
        constructor <;> linarith [hs.1, hs.2, d.1, d.2]
      have m := ENNReal.toReal_mono (measure_ne_top P _) (measure_mono_ae le)
      change P.real _ ≤ P.real _ at m
      rw [pU n (fun y => y ∈ Set.Ioo (u + δ) (v - δ))] at m
      refine le_trans ?_ m
      have c := count_ge n (u + δ) (v - δ) (by linarith) (by linarith)
      rw [le_div_iff₀ h2n]
      refine le_trans (le_of_eq ?_) c
      rw [hδ]; field_simp; ring
    refine le_of_tendsto' (x := atTop) ?_ bd
    simpa using (half.const_mul 4).const_sub ((v - u) / 2)
  have mono : P.real {ω | X ω ∈ Set.Ioo u v} ≤ P.real {ω | X ω ∈ Set.Icc u v} :=
    measureReal_mono (fun ω h => Set.Ioo_subset_Icc_self h)
  exact ⟨good.mono (fun ω h => h.1), le_antisymm upper (lower.trans mono),
    le_antisymm (mono.trans upper) lower⟩

end Uniform

end Arche.Lessons.Claims.Series2
