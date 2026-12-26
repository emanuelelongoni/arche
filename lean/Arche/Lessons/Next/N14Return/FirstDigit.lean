import Arche.Lessons.IntervalAndLattices.Correspondence

/-! The numbers whose first decimal digit is one, and the measures that they give on the shift. -/

open MeasureTheory Filter Topology Finset
noncomputable section
namespace Arche.Lessons.Next.N14Return.FirstDigit
open IntervalAndLattices.Correspondence

/-! ### The set -/

/-- The positive integers whose first decimal digit is `1` (`Nat.digits` begins with the units). -/
def S : Set ℕ := {n | (Nat.digits 10 n).getLast? = some 1}

/-- They form the blocks `10^k, …, 2·10^k - 1`. -/
lemma mem_S (n : ℕ) : n ∈ S ↔ ∃ k, 10^k ≤ n ∧ n < 2*10^k := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases Nat.eq_zero_or_pos n with rfl | pos
    · simp [S]
    by_cases small : n < 10
    · have : n ∈ S ↔ n = 1 := by
        change (Nat.digits 10 n).getLast? = some 1 ↔ _
        rw [Nat.digits_of_lt 10 n pos.ne' small]; simp
      rw [this]
      constructor
      · rintro rfl; exact ⟨0, by norm_num, by norm_num⟩
      · rintro ⟨k, h1, h2⟩
        cases k with
        | zero => omega
        | succ k => have := Nat.one_le_pow k 10 (by norm_num); rw [pow_succ] at h1; omega
    · have step : n ∈ S ↔ n/10 ∈ S := by
        change (Nat.digits 10 n).getLast? = some 1 ↔ (Nat.digits 10 (n/10)).getLast? = some 1
        rw [Nat.digits_def' (by norm_num) pos]
        have ne : Nat.digits 10 (n/10) ≠ [] := Nat.digits_ne_nil_iff_ne_zero.mpr (by omega)
        obtain ⟨a, l, e⟩ := List.exists_cons_of_ne_nil ne
        rw [e, List.getLast?_cons_cons]
      rw [step, ih _ (by omega)]
      constructor
      · rintro ⟨k, h1, h2⟩
        exact ⟨k+1, by rw [pow_succ]; omega, by rw [pow_succ]; omega⟩
      · rintro ⟨k, h1, h2⟩
        cases k with
        | zero => omega
        | succ k => rw [pow_succ] at h1 h2; exact ⟨k, by omega, by omega⟩

lemma pow_pos10 (k : ℕ) : 1 ≤ 10^k := Nat.one_le_pow k 10 (by norm_num)

/-- Between `2·10^j` and `10^(j+1)` there are no members. -/
lemma gap {j n : ℕ} (h1 : 2*10^j ≤ n) (h2 : n < 10^(j+1)) : n ∉ S := by
  rw [mem_S]
  rintro ⟨k, h3, h4⟩
  have : k < j+1 := (Nat.pow_lt_pow_iff_right (by norm_num : 1 < 10)).mp (h3.trans_lt h2)
  have := Nat.pow_le_pow_right (by norm_num : 0 < 10) (show k ≤ j by omega)
  omega

open Classical in
/-- The number of the members below `N`. -/
def count (N : ℕ) : ℕ := #{i ∈ range N | i ∈ S}

open Classical in
lemma count_succ (N : ℕ) : count (N+1) = count N + if N ∈ S then 1 else 0 := by
  unfold count
  rw [range_add_one, filter_insert]
  split_ifs with h
  · rw [card_insert_of_notMem (by simp)]
  · rfl

lemma count_block (j t : ℕ) (ht : t ≤ 10^j) : count (10^j+t) = count (10^j)+t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [← add_assoc, count_succ, ih (by omega), ite_eq_left ((mem_S _).mpr ⟨j, by omega, by omega⟩)]
    ring

lemma count_gap (j t : ℕ) (ht : 2*10^j+t ≤ 10^(j+1)) : count (2*10^j+t) = count (2*10^j) := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [← add_assoc, count_succ, ih (by omega), ite_eq_right (gap (j := j) (by omega) (by omega)), add_zero]

/-- The numbers of the members below `10^j`: nine times this number is `10^j - 1`. -/
lemma count_pow (j : ℕ) : 9*count (10^j)+1 = 10^j := by
  induction j with
  | zero =>
    have : count 1 = 0 := by
      rw [show 1 = 0+1 from rfl, count_succ, ite_eq_right (by simp [S])]
      simp [count]
    simp [this]
  | succ j ih =>
    have h1 := count_block j (10^j) le_rfl
    have h2 := count_gap j (8*10^j) (by rw [pow_succ]; omega)
    rw [show 2*10^j+8*10^j = 10^(j+1) by rw [pow_succ]; ring] at h2
    rw [← two_mul] at h1
    rw [h2, h1, pow_succ]
    omega

lemma count_two (j : ℕ) : 9*count (2*10^j)+1 = 10^(j+1) := by
  have h1 := count_block j (10^j) le_rfl
  have := count_pow j
  rw [← two_mul] at h1
  rw [h1, pow_succ]
  omega

/-- Nowhere is the share larger than `5/9`. -/
lemma count_le (N : ℕ) : 9*count N ≤ 5*N := by
  rcases Nat.eq_zero_or_pos N with rfl | pos
  · simp [count]
  have l := Nat.pow_log_le_self 10 pos.ne'
  have u := Nat.lt_pow_succ_log_self (by norm_num : 1 < 10) N
  set j := Nat.log 10 N
  rcases le_total N (2*10^j) with h | h
  · have := count_block j (N-10^j) (by omega)
    rw [Nat.add_sub_cancel' l] at this
    have := count_pow j
    omega
  · have := count_gap j (N-2*10^j) (by omega)
    rw [Nat.add_sub_cancel' h] at this
    have := count_two j
    rw [pow_succ] at this
    omega

lemma freq_eq (N : ℕ) : freq S N = (count N:ℝ)/N := rfl

lemma small_pow : Tendsto (fun j : ℕ => 1/(10:ℝ)^j) atTop (𝓝 0) := by
  simpa using tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1/10:ℝ)) (by norm_num) (by norm_num)

lemma freq_two : Tendsto (fun j => freq S (2*10^j)) atTop (𝓝 (5/9)) := by
  have e (j : ℕ) : freq S (2*10^j) = 5/9-1/18*(1/(10:ℝ)^j) := by
    have h : (9*count (2*10^j)+1:ℝ) = 10^(j+1) := by exact_mod_cast count_two j
    have p : (10:ℝ)^j ≠ 0 := by positivity
    rw [freq_eq, show (count (2*10^j):ℝ) = (10^(j+1)-1)/9 by linarith, pow_succ]
    push_cast
    field_simp
    ring
  simp only [e]
  simpa only [mul_zero, sub_zero] using (small_pow.const_mul (1/18)).const_sub (5/9)

lemma freq_ten : Tendsto (fun j => freq S (10^(j+1))) atTop (𝓝 (1/9)) := by
  have e (j : ℕ) : freq S (10^(j+1)) = 1/9-1/90*(1/(10:ℝ)^j) := by
    have h : (9*count (10^(j+1))+1:ℝ) = 10^(j+1) := by exact_mod_cast count_pow (j+1)
    have p : (10:ℝ)^j ≠ 0 := by positivity
    rw [freq_eq, show (count (10^(j+1)):ℝ) = (10^(j+1)-1)/9 by linarith, pow_succ]
    push_cast
    field_simp
    ring
  simp only [e]
  simpa only [mul_zero, sub_zero] using (small_pow.const_mul (1/90)).const_sub (1/9)

lemma two_mono : StrictMono fun j : ℕ => 2*10^j := fun i j h => by
  have := Nat.pow_lt_pow_right (by norm_num : 1 < 10) h
  change 2*10^i < 2*10^j; omega
lemma ten_mono : StrictMono fun j : ℕ => 10^(j+1) := fun i j h =>
  Nat.pow_lt_pow_right (by norm_num : 1 < 10) (by omega)

lemma freq_bound {R : Set ℕ} (h : R ⊆ S) (N : ℕ) : freq R N ≤ 5/9 := by
  classical
  rcases Nat.eq_zero_or_pos N with rfl | pos
  · norm_num [freq]
  have p : (0:ℝ) < N := by exact_mod_cast pos
  rw [freq, div_le_iff₀ p]
  have h1 : #{i ∈ range N | i ∈ R} ≤ count N :=
    card_le_card fun i hi => by
      rw [mem_filter] at hi ⊢; exact ⟨hi.1, h hi.2⟩
  have h2 := count_le N
  have : 9*#{i ∈ range N | i ∈ R} ≤ 5*N := by omega
  have : (9*#{i ∈ range N | i ∈ R}:ℝ) ≤ 5*N := by exact_mod_cast this
  linarith

lemma ud_bound {R : Set ℕ} (h : R ⊆ S) : ud R ≤ 5/9 :=
  limsup_le_of_le (cobdd R) (Eventually.of_forall (freq_bound h))

/-! ### The motion -/

/-- A change between membership and non-membership lies at `10^a` or at `2·10^a`. -/
lemma change_at {c : ℕ} (h : (c ∈ S) ≠ (c+1 ∈ S)) : ∃ a, c+1 = 10^a ∨ c+1 = 2*10^a := by
  by_cases h1 : c+1 ∈ S
  · have h0 : c ∉ S := fun h0 => h (by simp [h0, h1])
    obtain ⟨a, l, u⟩ := (mem_S _).mp h1
    refine ⟨a, Or.inl ?_⟩
    by_contra ne
    exact h0 ((mem_S _).mpr ⟨a, by omega, by omega⟩)
  · have h0 : c ∈ S := by by_contra h0; exact h (by simp [h0, h1])
    obtain ⟨a, l, u⟩ := (mem_S _).mp h0
    refine ⟨a, Or.inr ?_⟩
    by_contra ne
    exact h1 ((mem_S _).mpr ⟨a, by omega, by omega⟩)

/-- The word of the length `m` that one sees from `i` is not constant. -/
def Mixed (m i : ℕ) : Prop := (∃ l < m, i+l ∈ S) ∧ ∃ l < m, i+l ∉ S

/-- The places of the changes up to `10^(j+1)`. There are at most `2j + 3`. -/
def changes (j : ℕ) : Finset ℕ :=
  (range (j+2)).image (fun a => 10^a) ∪ (range (j+1)).image fun a => 2*10^a

lemma card_changes (j : ℕ) : #(changes j) ≤ 2*j+3 := by
  refine (card_union_le _ _).trans ?_
  have h1 := card_image_le (s := range (j+2)) (f := fun a => 10^a)
  have h2 := card_image_le (s := range (j+1)) (f := fun a => 2*10^a)
  rw [card_range] at h1 h2
  omega

/-- If the word is not constant, a change lies among the next `m` places. -/
lemma mixed_change {j m i : ℕ} (hi : i < 10^(j+1)) (h : Mixed m i) :
    ∃ c ∈ changes j, i < c ∧ c < i+m := by
  obtain ⟨⟨p, hp, h1⟩, q, hq, h2⟩ := h
  -- two neighbouring places of the word that differ
  have : ∃ l, l+1 < m ∧ (i+l ∈ S) ≠ (i+l+1 ∈ S) := by
    by_contra! same
    have const (l) (hl : l < m) : (i+l ∈ S) = (i ∈ S) := by
      induction l with
      | zero => rfl
      | succ l ih => rw [← ih (by omega), same l hl]; rfl
    rw [const p hp] at h1
    rw [const q hq] at h2
    exact h2 h1
  obtain ⟨l, hl, ne⟩ := this
  obtain ⟨a, ha⟩ := change_at ne
  by_cases far : 10^(j+1) < i+l+1
  · exact ⟨10^(j+1), mem_union_left _ (mem_image_of_mem _ (mem_range.mpr (by omega))), hi, by omega⟩
  refine ⟨i+l+1, ?_, by omega, by omega⟩
  rcases ha with ha | ha
  · have : a ≤ j+1 := (Nat.pow_le_pow_iff_right (by norm_num : 1 < 10)).mp (by omega)
    exact mem_union_left _ (mem_image.mpr ⟨a, mem_range.mpr (by omega), ha.symm⟩)
  · have : a < j+1 := by
      by_contra h
      have := Nat.pow_le_pow_right (by norm_num : 0 < 10) (not_lt.mp h)
      have := pow_pos10 (j+1)
      omega
    exact mem_union_right _ (mem_image.mpr ⟨a, mem_range.mpr this, ha.symm⟩)

open Classical in
/-- The word is not constant for at most `(2j + 3) m` of the numbers `i < N`. -/
lemma mixed_count {j N : ℕ} (hN : N ≤ 10^(j+1)) (m : ℕ) :
    #{i ∈ range N | Mixed m i} ≤ (2*j+3)*m := by
  have sub : ({i ∈ range N | Mixed m i} : Finset ℕ) ⊆ (changes j).biUnion fun c => Ico (c-m) c := by
    intro i hi
    rw [mem_filter, mem_range] at hi
    obtain ⟨c, hc, h1, h2⟩ := mixed_change (hi.1.trans_le hN) hi.2
    exact mem_biUnion.mpr ⟨c, hc, mem_Ico.mpr ⟨by omega, h1⟩⟩
  calc _ ≤ _ := card_le_card sub
    _ ≤ ∑ c ∈ changes j, #(Ico (c-m) c) := card_biUnion_le
    _ ≤ ∑ _c ∈ changes j, m := sum_le_sum fun c _ => by rw [Nat.card_Ico]; omega
    _ = #(changes j)*m := by rw [sum_const, smul_eq_mul]
    _ ≤ _ := Nat.mul_le_mul_right m (card_changes j)

open Classical in
/-- The share of these `i` tends to `0` along lengths `N_j` between `10^j` and `10^(j+1)`. -/
lemma mixed_small {N : ℕ → ℕ} (l : ∀ j, 10^j ≤ N j) (u : ∀ j, N j ≤ 10^(j+1)) (m : ℕ) :
    Tendsto (fun j => freq {i | Mixed m i} (N j)) atTop (𝓝 0) := by
  have lim : Tendsto (fun j : ℕ => (m:ℝ)*(2*(j*(1/10:ℝ)^j)+3*(1/10:ℝ)^j)) atTop (𝓝 0) := by
    have h1 := tendsto_self_mul_const_pow_of_lt_one (r := (1/10:ℝ)) (by norm_num) (by norm_num)
    have h2 := tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1/10:ℝ)) (by norm_num) (by norm_num)
    simpa using ((h1.const_mul 2).add (h2.const_mul 3)).const_mul (m:ℝ)
  refine squeeze_zero (fun j => freq_nonneg _ _) (fun j => ?_) lim
  have p : (0:ℝ) < 10^j := by positivity
  have le : ((10:ℝ)^j) ≤ N j := by exact_mod_cast l j
  have c : (#{i ∈ range (N j) | Mixed m i}:ℝ) ≤ (2*j+3)*m := by exact_mod_cast mixed_count (u j) m
  have : freq {i | Mixed m i} (N j) ≤ ((2*j+3)*m)/10^j := by
    unfold freq
    exact div_le_div₀ (by positivity) c p le
  refine this.trans_eq ?_
  rw [one_div_pow]
  field_simp

/-- The measure `w δ_{(1,1,…)} + (1 - w) δ_{(0,0,…)}`. -/
def mix (w : ℝ) : Measure X :=
  ENNReal.ofReal w • Measure.dirac (fun _ => true) + ENNReal.ofReal (1-w) • Measure.dirac fun _ => false

lemma mix_prob {w : ℝ} (h0 : 0 ≤ w) (h1 : w ≤ 1) : IsProbabilityMeasure (mix w) := by
  refine ⟨?_⟩
  simp only [mix, FunLike.coe_add, Pi.add_apply, FunLike.coe_smul, Pi.smul_apply, measure_univ,
    smul_eq_mul, mul_one]
  rw [← ENNReal.ofReal_add h0 (by linarith)]
  simp

lemma mix_preserved (w : ℝ) : MeasurePreserving shift (mix w) (mix w) := by
  have m : Measurable shift := shift.continuous.measurable
  refine ⟨m, ?_⟩
  have fixed (b : Bool) : (Measure.dirac (fun _ => b : X)).map shift = Measure.dirac fun _ => b := by
    ext s hs
    rw [Measure.map_apply m hs, Measure.dirac_apply' _ (m hs), Measure.dirac_apply' _ hs]
    rfl
  rw [mix, Measure.map_add _ _ m, Measure.map_smul _ m.aemeasurable,
    Measure.map_smul _ m.aemeasurable, fixed, fixed]

open Classical in
lemma mix_real {w : ℝ} (h0 : 0 ≤ w) (h1 : w ≤ 1) {B : Set X} (hB : MeasurableSet B) :
    (mix w).real B = w*(if (fun _ => true) ∈ B then 1 else 0)+(1-w)*if (fun _ => false) ∈ B then 1 else 0 := by
  have h2 : 0 ≤ 1-w := by linarith
  simp only [mix, measureReal_def, FunLike.coe_add, Pi.add_apply, FunLike.coe_smul, Pi.smul_apply,
    smul_eq_mul, Measure.dirac_apply' _ hB, Set.indicator_apply, Pi.one_apply]
  split_ifs <;> simp [ENNReal.toReal_ofReal, h0, h2, ← ENNReal.ofReal_add]

/-- A neighbourhood of a sequence contains all sequences that agree with it on some first places. -/
lemma agree {U : Set X} (hU : IsOpen U) {x : X} (hx : x ∈ U) :
    ∃ m, ∀ y : X, (∀ l < m, y l = x l) → y ∈ U := by
  obtain ⟨I, u, h1, h2⟩ := isOpen_pi_iff.mp hU x hx
  refine ⟨I.sup id+1, fun y hy => h2 fun i hi => ?_⟩
  rw [hy i (Nat.lt_succ_of_le (le_sup (f := id) hi))]
  exact (h1 i hi).2

/-- Along lengths `N_j` for which the share of `S` tends to `w`, the share of the visits in an open and
closed set `B` tends to its measure. -/
lemma visits {N : ℕ → ℕ} (l : ∀ j, 10^j ≤ N j) (u : ∀ j, N j ≤ 10^(j+1)) {w : ℝ}
    (h0 : 0 ≤ w) (h1 : w ≤ 1) (hw : Tendsto (fun j => freq S (N j)) atTop (𝓝 w)) {B : Set X}
    (hB : IsClopen B) : Tendsto (fun j => freq (times S B) (N j)) atTop (𝓝 ((mix w).real B)) := by
  classical
  -- a length `m` for which a constant word of this length decides about `B`
  have near (x : X) : ∃ m, ∀ y : X, (∀ l < m, y l = x l) → (y ∈ B ↔ x ∈ B) := by
    by_cases h : x ∈ B
    · obtain ⟨m, hm⟩ := agree hB.isOpen h
      exact ⟨m, fun y hy => iff_of_true (hm y hy) h⟩
    · obtain ⟨m, hm⟩ := agree hB.compl.isOpen h
      exact ⟨m, fun y hy => iff_of_false (hm y hy) h⟩
  obtain ⟨m₁, hm₁⟩ := near fun _ => true
  obtain ⟨m₀, hm₀⟩ := near fun _ => false
  let m := m₁+m₀+1
  rw [mix_real h0 h1 hB.1.measurableSet]
  set b₁ : ℝ := if (fun _ => true : X) ∈ B then 1 else 0
  set b₀ : ℝ := if (fun _ => false : X) ∈ B then 1 else 0
  have b1 : 0 ≤ b₁ ∧ b₁ ≤ 1 := by simp only [b₁]; split_ifs <;> norm_num
  have b0 : 0 ≤ b₀ ∧ b₀ ≤ 1 := by simp only [b₀]; split_ifs <;> norm_num
  have point (i : ℕ) : |(if i ∈ times S B then (1:ℝ) else 0) -
      (b₁*(if i ∈ S then 1 else 0)+b₀*(1-if i ∈ S then 1 else 0))| ≤ if Mixed m i then 1 else 0 := by
    have orbit (l : ℕ) : shift^[i] (pt S) l = decide (i+l ∈ S) := by
      rw [shift_iter, add_comm i l]
      by_cases h : l+i ∈ S <;> simp [pt, h]
    by_cases mx : Mixed m i
    · rw [ite_eq_left mx, abs_le]
      split_ifs <;> constructor <;> linarith
    rw [ite_eq_right mx]
    by_cases hi : i ∈ S
    · have all : ∀ l < m, i+l ∈ S := fun l hl => by
        by_contra h
        exact mx ⟨⟨0, by omega, hi⟩, l, hl, h⟩
      have : i ∈ times S B ↔ (fun _ => true : X) ∈ B := hm₁ _ fun l hl => by
        rw [orbit]; exact decide_eq_true (all l (by omega))
      simp [this, hi, b₁]
    · have all : ∀ l < m, i+l ∉ S := fun l hl h => mx ⟨⟨l, hl, h⟩, 0, by omega, hi⟩
      have : i ∈ times S B ↔ (fun _ => false : X) ∈ B := hm₀ _ fun l hl => by
        rw [orbit]; exact decide_eq_false (all l (by omega))
      simp [this, hi, b₀]
  have close (n : ℕ) (hn : 0 < n) : |freq (times S B) n-(b₁*freq S n+b₀*(1-freq S n))| ≤
      freq {i | Mixed m i} n := by
    have p : (0:ℝ) < n := by exact_mod_cast hn
    have sums (R : Set ℕ) : freq R n = (∑ i ∈ range n, if i ∈ R then (1:ℝ) else 0)/n := by
      rw [freq, card_filter]; push_cast; rfl
    have one : (1:ℝ) = (∑ _i ∈ range n, (1:ℝ))/n := by simp [p.ne']
    have e : freq (times S B) n-(b₁*freq S n+b₀*(1-freq S n)) = (∑ i ∈ range n,
        ((if i ∈ times S B then (1:ℝ) else 0) -
          (b₁*(if i ∈ S then 1 else 0)+b₀*(1-if i ∈ S then 1 else 0))))/n := by
      rw [sum_sub_distrib, sum_add_distrib, ← mul_sum, ← mul_sum, sum_sub_distrib, sums S,
        sums (times S B), sum_const, card_range, nsmul_eq_mul]
      field_simp
    rw [e, abs_div, abs_of_pos p, sums]
    refine div_le_div_of_nonneg_right ((abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => ?_)) p.le
    exact point i
  have main : Tendsto (fun j => b₁*freq S (N j)+b₀*(1-freq S (N j))) atTop (𝓝 (w*b₁+(1-w)*b₀)) := by
    have := (hw.const_mul b₁).add ((hw.const_sub 1).const_mul b₀)
    convert this using 2; ring
  have diff := squeeze_zero_norm (f := fun j => freq (times S B) (N j) -
    (b₁*freq S (N j)+b₀*(1-freq S (N j)))) (fun j => close (N j) ((pow_pos10 j).trans (l j)))
    (mixed_small l u m)
  simpa using diff.add main

/-- A probability measure on the sequences is determined by its values on the open and closed sets. -/
lemma determined {μ ν : Measure X} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (h : ∀ B, IsClopen B → μ.real B = ν.real B) : μ = ν := by
  refine ext_of_generate_finite {B | IsClopen B} ?_ (fun A hA B hB _ => hA.inter hB) (fun B hB => ?_)
    (by simp)
  · rw [← isTopologicalBasis_isClopen.borel_eq_generateFrom]
    exact BorelSpace.measurable_eq
  · exact (measureReal_eq_measureReal_iff).mp (h B hB)

/-- The set of the sequences that begin with `m` times the letter `b`. -/
def word (m : ℕ) (b : Bool) : Set X := {x | ∀ l < m, x l = b}

lemma word_clopen (m : ℕ) (b : Bool) : IsClopen (word m b) := by
  have : word m b = ⋂ l ∈ range m, (fun x : X => x l) ⁻¹' {b} := by ext; simp [word]
  rw [this]
  exact isClopen_biInter_finset fun l _ => (isClopen_discrete {b}).preimage (continuous_apply l)

/-- What a sequence of lengths `N_j` gives, if the share of `S` tends to `w`: the measure is a probability measure that the shift preserves, the
word of any length is constant for a share `w` and `1 - w`, and the measure is the only one that gives
every open and closed set the limit of the share of the visits. -/
def Gives (N : ℕ → ℕ) (w : ℝ) : Prop :=
  IsProbabilityMeasure (mix w) ∧ MeasurePreserving shift (mix w) (mix w) ∧
  (∀ m ≥ 1, Tendsto (fun j => freq {i | ∀ l < m, i+l ∈ S} (N j)) atTop (𝓝 w) ∧
    Tendsto (fun j => freq {i | ∀ l < m, i+l ∉ S} (N j)) atTop (𝓝 (1-w))) ∧
  ∀ ν : Measure X, IsProbabilityMeasure ν → ((∀ B, IsClopen B →
    Tendsto (fun j => freq {i | shift^[i] (pt S) ∈ B} (N j)) atTop (𝓝 (ν.real B))) ↔ ν = mix w)

lemma gives {N : ℕ → ℕ} (l : ∀ j, 10^j ≤ N j) (u : ∀ j, N j ≤ 10^(j+1)) {w : ℝ}
    (h0 : 0 ≤ w) (h1 : w ≤ 1) (hw : Tendsto (fun j => freq S (N j)) atTop (𝓝 w)) : Gives N w := by
  classical
  have pr := mix_prob h0 h1
  have vis {B} (hB : IsClopen B) := visits l u h0 h1 hw hB
  have orbit (i l : ℕ) : shift^[i] (pt S) l = decide (i+l ∈ S) := by
    rw [shift_iter, add_comm i l]
    by_cases h : l+i ∈ S <;> simp [pt, h]
  refine ⟨pr, mix_preserved w, fun m hm => ⟨?_, ?_⟩, fun ν _ => ⟨fun h => ?_, ?_⟩⟩
  · have e : times S (word m true) = {i | ∀ l < m, i+l ∈ S} := by
      ext i; simp [times, word, orbit]
    have := vis (word_clopen m true)
    rwa [e, mix_real h0 h1 (word_clopen m true).1.measurableSet, ite_eq_left (by simp [word]),
      ite_eq_right (by simp only [word]; intro h; exact absurd (h 0 hm) (by simp)), mul_one, mul_zero,
      add_zero] at this
  · have e : times S (word m false) = {i | ∀ l < m, i+l ∉ S} := by
      ext i; simp [times, word, orbit]
    have := vis (word_clopen m false)
    rwa [e, mix_real h0 h1 (word_clopen m false).1.measurableSet,
      ite_eq_right (by simp only [word]; intro h; exact absurd (h 0 hm) (by simp)),
      ite_eq_left (by simp [word]), mul_one, mul_zero, zero_add] at this
  · exact determined fun B hB => tendsto_nhds_unique (h B hB) (vis hB)
  · rintro rfl B hB
    exact vis hB

/-- `ana.recurrence.eg-first-digit`. Let `S` be the set of the positive integers whose first decimal
digit is `1`. Below `2·10^j` and below `10^(j+1)` it has `(10^(j+1) - 1)/9` members. The shares tend to
`5/9` and to `1/9` along these lengths, so there is no limit, and the upper density is `5/9`. For at most
`(2j + 3) m` of the numbers `i < 2·10^j` the word of the length `m` seen from `i` is not constant. Along
the lengths `2·10^j` one gets the invariant measure `5/9 δ_{(1,1,…)} + 4/9 δ_{(0,0,…)}`, and along
`10^(j+1)` the weights are `1/9` and `8/9`. For `A = {x : x_0 = 1}` every intersection
`A ∩ T^{-n_1}(A) ∩ ⋯` has the measure `5/9`, and the set of the `a` for which `a` and all `a + n_i` begin
with `1` is not empty and has the upper density `5/9`. -/
theorem firstDigit :
    (∀ n, n ∈ S ↔ ∃ k, 10^k ≤ n ∧ n < 2*10^k) ∧
    (∀ j, count (2*10^j) = ∑ i ∈ range (j+1), 10^i ∧ 9*count (2*10^j) = 10^(j+1)-1 ∧
      count (10^(j+1)) = count (2*10^j)) ∧
    Tendsto (fun j => freq S (2*10^j)) atTop (𝓝 (5/9)) ∧
    Tendsto (fun j => freq S (10^(j+1))) atTop (𝓝 (1/9)) ∧
    (¬ ∃ l, Tendsto (freq S) atTop (𝓝 l)) ∧ ud S = 5/9 ∧ (∀ N, freq S N ≤ 5/9) ∧
    (∀ j m, Set.ncard {i | i < 2*10^j ∧ Mixed m i} ≤ (2*j+3)*m) ∧
    (mix (5/9) = ENNReal.ofReal (5/9) • Measure.dirac (fun _ => true) +
      ENNReal.ofReal (4/9) • Measure.dirac (fun _ => false)) ∧
    (∀ b : Bool, shift (fun _ => b) = fun _ => b) ∧ Gives (fun j => 2*10^j) (5/9) ∧
    (mix (1/9) = ENNReal.ofReal (1/9) • Measure.dirac (fun _ => true) +
      ENNReal.ofReal (8/9) • Measure.dirac (fun _ => false)) ∧
    Gives (fun j => 10^(j+1)) (1/9) ∧
    (∀ (k : ℕ) (n : Fin k → ℕ), (mix (5/9)).real (A₀ ∩ ⋂ i, shift^[n i] ⁻¹' A₀) = 5/9 ∧
      ud {a | a ∈ S ∧ ∀ i, a+n i ∈ S} = 5/9 ∧ ∃ a, a ∈ S ∧ ∀ i, a+n i ∈ S) := by
  have g2 : Gives (fun j => 2*10^j) (5/9) := gives (fun j => by omega)
    (fun j => by rw [pow_succ]; omega) (by norm_num) (by norm_num) freq_two
  have udS : ud S = 5/9 := le_antisymm (ud_bound subset_rfl) (le_ud two_mono.tendsto_atTop freq_two)
  refine ⟨mem_S, fun j => ⟨?_, ?_, ?_⟩, freq_two, freq_ten, ?_, udS, freq_bound subset_rfl, ?_, ?_,
    fun _ => rfl, g2, ?_,
    gives (fun j => Nat.pow_le_pow_right (by norm_num) (by omega)) (fun j => le_rfl) (by norm_num)
      (by norm_num) freq_ten, fun k n => ?_⟩
  · have := count_two j
    have h : (∑ i ∈ range (j+1), 10^i)*9+1 = 10^(j+1) := by
      have := Nat.geomSum_eq (m := 10) (by norm_num) (j+1)
      clear * -
      induction j with
      | zero => simp
      | succ j ih => rw [sum_range_succ, add_mul, pow_succ 10 (j+1)]; omega
    omega
  · have := count_two j; omega
  · have := count_two j; have := count_pow (j+1); omega
  · rintro ⟨l, hl⟩
    have h1 := tendsto_nhds_unique (hl.comp two_mono.tendsto_atTop) freq_two
    have h2 := tendsto_nhds_unique (hl.comp ten_mono.tendsto_atTop) freq_ten
    rw [h1] at h2; norm_num at h2
  · intro j m
    classical
    have e : {i | i < 2*10^j ∧ Mixed m i} = ({i ∈ range (2*10^j) | Mixed m i} : Finset ℕ) := by
      ext; simp
    rw [e, Set.ncard_coe_finset]
    exact mixed_count (by rw [pow_succ]; omega) m
  · rw [mix]; norm_num
  · rw [mix]; norm_num
  · have clA := A₀_clopen
    have it (i : ℕ) (x : X) : shift^[i] x = fun j => x (j+i) := shift_iter i x
    have full : A₀ ∩ ⋂ i, shift^[n i] ⁻¹' A₀ = meet shift A₀ (Fin.cons 0 n : Fin (k+1) → ℕ) := by
      ext x; simp [meet, Fin.forall_fin_succ]
    have ms : MeasurableSet (A₀ ∩ ⋂ i, shift^[n i] ⁻¹' A₀) :=
      clA.1.measurableSet.inter (MeasurableSet.iInter fun i =>
        (shift.continuous.measurable.iterate _) clA.1.measurableSet)
    have val : (mix (5/9)).real (A₀ ∩ ⋂ i, shift^[n i] ⁻¹' A₀) = 5/9 := by
      rw [mix_real (by norm_num) (by norm_num) ms, ite_eq_left (by simp [A₀, it]),
        ite_eq_right (by simp [A₀])]
      norm_num
    -- the inequality of the correspondence principle
    have := g2.1
    have le := step2 S two_mono ((g2.2.2.2 _ this).mpr rfl) (Fin.cons 0 n : Fin (k+1) → ℕ)
    have e : ⋂ i, sh S ((Fin.cons 0 n : Fin (k+1) → ℕ) i) = {a | a ∈ S ∧ ∀ i, a+n i ∈ S} := by
      ext a; simp [sh, Fin.forall_fin_succ]
    rw [← full, val, e] at le
    refine ⟨val, le_antisymm (ud_bound fun a h => h.1) le, ?_⟩
    by_contra none
    have z : {a | a ∈ S ∧ ∀ i, a+n i ∈ S} = ∅ := Set.eq_empty_iff_forall_notMem.mpr
      fun a ha => none ⟨a, ha⟩
    rw [z, ud_empty] at le
    norm_num at le

end Arche.Lessons.Next.N14Return.FirstDigit
