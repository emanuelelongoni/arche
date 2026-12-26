import Arche.Lessons.Next.N14Return.FirstDigit

/-! The motions of two sets of integers: one is periodic, the other consists of rare blocks. -/

open MeasureTheory Filter Topology Finset
noncomputable section
namespace Arche.Lessons.Next.N14Return.WhichMotion
open IntervalAndLattices.Correspondence

/-! ### The measure of a set of integers -/

/-- The set of the sequences that begin with the word `w`. -/
def cyl {m : ℕ} (w : Fin m → Bool) : Set X := {x | ∀ l : Fin m, x l = w l}

/-- The share `c_N(w)/N` of the `i < N` with `s_i ⋯ s_{i+m-1} = w`. -/
def share (S : Set ℕ) {m : ℕ} (w : Fin m → Bool) (N : ℕ) : ℝ :=
  freq {i | ∀ l : Fin m, pt S (i+l) = w l} N

/-- `μ` is the measure of `S`: a probability measure that the shift preserves, and for every word `w`
the shares `c_N(w)/N` tend to the measure of the sequences that begin with `w`. -/
def IsMotion (S : Set ℕ) (μ : Measure X) : Prop :=
  IsProbabilityMeasure μ ∧ MeasurePreserving shift μ μ ∧
    ∀ (m : ℕ) (w : Fin m → Bool), Tendsto (share S w) atTop (𝓝 (μ.real (cyl w)))

lemma cyl_measurable {m : ℕ} (w : Fin m → Bool) : MeasurableSet (cyl w) := by
  have : cyl w = ⋂ l : Fin m, (fun x : X => x l) ⁻¹' {w l} := by ext; simp [cyl]
  rw [this]
  exact .iInter fun l => measurable_pi_apply _ (measurableSet_singleton _)

/-- A probability measure is determined by its values on the sets `cyl w`. -/
lemma determined {μ ν : Measure X} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (h : ∀ (m : ℕ) (w : Fin m → Bool), μ.real (cyl w) = ν.real (cyl w)) : μ = ν := by
  let C : Set (Set X) := {B | ∃ (m : ℕ) (w : Fin m → Bool), B = cyl w}
  refine ext_of_generate_finite C ?_ ?_ ?_ (by simp)
  · refine le_antisymm ?_ (MeasurableSpace.generateFrom_le ?_)
    · refine iSup_le fun i => ?_
      rw [← measurable_iff_comap_le]
      refine @measurable_to_bool _ (MeasurableSpace.generateFrom C) _ ?_
      have e : (fun x : X => x i) ⁻¹' {true} =
          ⋃ w : {w : Fin (i+1) → Bool // w (Fin.last i) = true}, cyl w.1 := by
        ext x
        simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_iUnion]
        constructor
        · exact fun hx => ⟨⟨fun l => x l, by simpa using hx⟩, fun l => rfl⟩
        · rintro ⟨⟨w, hw⟩, hx⟩
          exact (hx (Fin.last i)).trans hw
      rw [e]
      exact @MeasurableSet.iUnion _ _ (MeasurableSpace.generateFrom C) _ _ fun w =>
        MeasurableSpace.measurableSet_generateFrom ⟨_, w.1, rfl⟩
    · rintro _ ⟨m, w, rfl⟩
      exact cyl_measurable w
  · -- two words that both begin one sequence: the longer one begins with the shorter one
    have long {m k : ℕ} (hmk : m ≤ k) (v : Fin m → Bool) (w : Fin k → Bool)
        (ne : (cyl v ∩ cyl w).Nonempty) : cyl v ∩ cyl w = cyl w := by
      obtain ⟨x, h1, h2⟩ := ne
      refine Set.inter_eq_right.mpr fun y hy l => ?_
      have a := hy ⟨l, l.2.trans_le hmk⟩
      have b := h2 ⟨l, l.2.trans_le hmk⟩
      exact (a.trans b.symm).trans (h1 l)
    rintro _ ⟨m, v, rfl⟩ _ ⟨k, w, rfl⟩ ne
    rcases le_total m k with l | l
    · exact ⟨k, w, long l v w ne⟩
    · rw [Set.inter_comm] at ne ⊢
      exact ⟨m, v, long l w v ne⟩
  · rintro _ ⟨m, w, rfl⟩
    exact (measureReal_eq_measureReal_iff).mp (h m w)

/-- So the limits of the shares belong to one measure only. -/
lemma IsMotion.unique {S : Set ℕ} {μ : Measure X} (h : IsMotion S μ) (ν : Measure X)
    (hν : IsProbabilityMeasure ν)
    (lim : ∀ (m : ℕ) (w : Fin m → Bool), Tendsto (share S w) atTop (𝓝 (ν.real (cyl w)))) : ν = μ :=
  have := h.1
  determined fun m w => tendsto_nhds_unique (lim m w) (h.2.2 m w)

/-- The word seen from `i` is `w` exactly if `T^i(s)` begins with `w`. -/
lemma seen (S : Set ℕ) {m : ℕ} (w : Fin m → Bool) (i : ℕ) :
    (∀ l : Fin m, pt S (i+l) = w l) ↔ shift^[i] (pt S) ∈ cyl w := by
  rw [shift_iter]
  exact forall_congr' fun l => by rw [add_comm]

open Classical in
/-- `1` if `p` holds and `0` otherwise. -/
def bit (p : Prop) : ℝ := if p then 1 else 0

lemma bit_yes {p : Prop} (h : p) : bit p = 1 := ite_eq_left h
lemma bit_no {p : Prop} (h : ¬ p) : bit p = 0 := ite_eq_right h
lemma bit_iff {p q : Prop} (h : p ↔ q) : bit p = bit q := congrArg bit (propext h)

lemma freq_sum (R : Set ℕ) (n : ℕ) : freq R n = (∑ i ∈ range n, bit (i ∈ R))/n := by
  rw [freq, card_filter]; push_cast; rfl

/-! ### Step 1: the periodic set -/

/-- The numbers that leave `0` or `2` on division by `5`. -/
def P : Set ℕ := {n | n%5 = 0 ∨ n%5 = 2}

/-- The weight `1/5` on each of the points `s, T(s), …, T^4(s)`. -/
def five : Measure X := ∑ j ∈ range 5, (5⁻¹:ENNReal) • Measure.dirac (shift^[j] (pt P))

/-- Each remainder has the share `1/5` in the limit. -/
lemma remainder {j : ℕ} (hj : j < 5) : Tendsto (freq {i | i%5 = j}) atTop (𝓝 (1/5)) := by
  classical
  have bound (N : ℕ) (pos : 0 < N) : ‖freq {i | i%5 = j} N-1/5‖ ≤ 1/N := by
    have p : (0:ℝ) < N := by exact_mod_cast pos
    obtain ⟨c, hc, e⟩ : ∃ c : ℕ, c = N/5+(if j%5 < N%5 then 1 else 0) ∧
        freq {i | i%5 = j} N = c/N := by
      refine ⟨_, ?_, rfl⟩
      have := Nat.count_modEq_card N (r := 5) (by norm_num) j
      rw [← this, Nat.count_eq_card_filter_range]
      congr 1
      ext i
      simp only [mem_filter, Set.mem_ofPred_eq, Nat.ModEq, Nat.mod_eq_of_lt hj]
    have h1 : 5*c ≤ N+5 := by rw [hc]; split_ifs <;> omega
    have h2 : N ≤ 5*c+5 := by rw [hc]; split_ifs <;> omega
    have h1 : (5*c:ℝ) ≤ N+5 := by exact_mod_cast h1
    have h2 : (N:ℝ) ≤ 5*c+5 := by exact_mod_cast h2
    have e : freq {i | i%5 = j} N-1/5 = (c-N/5)/N := by rw [e]; field_simp
    rw [e, Real.norm_eq_abs, abs_div, abs_of_pos p]
    refine div_le_div_of_nonneg_right (abs_le.mpr ⟨?_, ?_⟩) p.le <;> linarith
  have := squeeze_zero_norm' (eventually_atTop.mpr ⟨1, fun N hN => bound N hN⟩)
    tendsto_one_div_atTop_nhds_zero_nat
  have := this.add_const (1/5)
  simpa only [sub_add_cancel, zero_add] using this

/-- If membership depends on the remainder only, the share is in the limit a fifth of the number of the
remainders in the set. -/
lemma periodic {R : Set ℕ} (h : ∀ i, i ∈ R ↔ i%5 ∈ R) :
    Tendsto (freq R) atTop (𝓝 (∑ j ∈ range 5, 1/5*bit (j ∈ R))) := by
  have e : freq R = fun N => ∑ j ∈ range 5, freq {i | i%5 = j} N*bit (j ∈ R) := by
    funext N
    simp only [freq_sum, div_mul_eq_mul_div, ← sum_div, sum_mul]
    rw [sum_comm]
    congr 1
    refine sum_congr rfl fun i _ => ?_
    rw [sum_eq_single_of_mem (i%5) (mem_range.mpr (Nat.mod_lt i (by norm_num))) fun j _ hj => by
      rw [bit_no (p := i ∈ {i | i%5 = j}) hj.symm, zero_mul],
      bit_yes (p := i ∈ {k | k%5 = i%5}) rfl, one_mul, bit_iff (h i)]
  rw [e]
  exact tendsto_finsetSum _ fun j hj => (remainder (mem_range.mp hj)).mul_const _

/-- `T^5(s) = s`, so `T` moves the five points round in a cycle. -/
lemma round : shift^[5] (pt P) = pt P := by
  rw [shift_iter]
  funext i
  exact decide_eq_decide.mpr (by simp only [P, Set.mem_ofPred_eq]; omega)

lemma turn (i : ℕ) : shift^[i] (pt P) = shift^[i%5] (pt P) := by
  conv_lhs => rw [← Nat.mod_add_div i 5, Function.iterate_add_apply, Function.iterate_mul,
    Function.iterate_fixed round]

lemma five_different {i j : ℕ} (hi : i < 5) (hj : j < 5)
    (h : shift^[i] (pt P) = shift^[j] (pt P)) : i = j := by
  rw [shift_iter, shift_iter] at h
  have a (l : ℕ) : (l+i ∈ P ↔ l+j ∈ P) := by simpa [pt] using congrFun h l
  have a0 := a 0; have a1 := a 1; have a2 := a 2; have a3 := a 3
  simp only [P, Set.mem_ofPred_eq] at a0 a1 a2 a3
  omega

lemma five_real {B : Set X} (hB : MeasurableSet B) :
    five.real B = ∑ j ∈ range 5, 1/5*bit (shift^[j] (pt P) ∈ B) := by
  classical
  simp only [five, measureReal_def, FunLike.coe_sum, Finset.sum_apply, FunLike.coe_smul,
    Pi.smul_apply, smul_eq_mul]
  rw [ENNReal.toReal_sum]
  · refine sum_congr rfl fun j _ => ?_
    rw [Measure.dirac_apply' _ hB, Set.indicator_apply, bit]
    split_ifs <;> simp
  · exact fun j _ => ENNReal.mul_ne_top (by simp) (measure_ne_top _ _)

lemma five_prob : IsProbabilityMeasure five := by
  refine ⟨?_⟩
  simp only [five, FunLike.coe_sum, Finset.sum_apply, FunLike.coe_smul, Pi.smul_apply, measure_univ, smul_eq_mul, mul_one, sum_const, card_range,
    nsmul_eq_mul]
  exact ENNReal.mul_inv_cancel (by norm_num) (by norm_num)

lemma five_preserved : MeasurePreserving shift five five := by
  have m : Measurable shift := shift.continuous.measurable
  have := five_prob
  have := (Measure.isProbabilityMeasure_map_iff (μ := five) m.aemeasurable).mpr this
  refine ⟨m, determined fun k w => ?_⟩
  have hB := cyl_measurable w
  rw [measureReal_def, Measure.map_apply m hB, ← measureReal_def, five_real (m hB), five_real hB]
  have step (j : ℕ) : shift^[j] (pt P) ∈ shift ⁻¹' cyl w ↔ shift^[j+1] (pt P) ∈ cyl w := by
    rw [Function.iterate_succ_apply']; rfl
  rw [sum_congr rfl fun j _ => congrArg ((1/5:ℝ)*·) (bit_iff (step j))]
  -- the sum over `1, …, 5` is the sum over `0, …, 4`, because `T^5(s) = s`
  rw [sum_range_succ, round]
  exact (sum_range_succ' (fun j => 1/5*bit (shift^[j] (pt P) ∈ cyl w)) 4).symm

lemma five_motion : IsMotion P five := by
  refine ⟨five_prob, five_preserved, fun m w => ?_⟩
  rw [five_real (cyl_measurable w)]
  have h := periodic (R := {i | ∀ l : Fin m, pt P (i+l) = w l}) fun i => by
    rw [Set.mem_ofPred_eq, Set.mem_ofPred_eq, seen, seen, ← turn]
  refine h.trans_eq ?_
  congr 1
  refine sum_congr rfl fun j _ => ?_
  exact congrArg ((1/5:ℝ)*·) (bit_iff (seen P w j))

/-- The overlaps: `2/5`, `1/5` or `0`. -/
lemma overlap (n : ℕ) : five.real (A₀ ∩ shift^[n] ⁻¹' A₀) =
    if n%5 = 0 then 2/5 else if n%5 = 2 ∨ n%5 = 3 then 1/5 else 0 := by
  have ms : MeasurableSet (A₀ ∩ shift^[n] ⁻¹' A₀) := A₀_clopen.1.measurableSet.inter
    ((shift.continuous.measurable.iterate _) A₀_clopen.1.measurableSet)
  have e (j : ℕ) : shift^[j] (pt P) ∈ A₀ ∩ shift^[n] ⁻¹' A₀ ↔ j ∈ P ∧ n+j ∈ P := by
    rw [Set.mem_inter_iff, visit, Set.mem_preimage, ← Function.iterate_add_apply, visit]
  rw [five_real ms, sum_congr rfl fun j _ => congrArg ((1/5:ℝ)*·) (bit_iff (e j))]
  simp only [P, bit, Set.mem_ofPred_eq, sum_range_succ, sum_range_zero, Nat.add_mod n]
  have : n%5 < 5 := Nat.mod_lt _ (by norm_num)
  interval_cases n%5 <;> norm_num

/-! ### Step 2: the rare blocks -/

/-- The numbers `10^j + i` with `j ≥ 1` and `0 ≤ i < j`. -/
def Q : Set ℕ := {n | ∃ j ≥ 1, ∃ i < j, n = 10^j+i}

/-- The word of the length `m` seen from `i` contains a `1`. -/
def Sees (m i : ℕ) : Prop := ∃ l < m, i+l ∈ Q

/-- The members below `10^k`. -/
def members (k : ℕ) : Finset ℕ := (range k).biUnion fun j => Ico (10^j) (10^j+j)

lemma card_members (k : ℕ) : #(members k) ≤ k^2 := by
  calc _ ≤ ∑ j ∈ range k, #(Ico (10^j) (10^j+j)) := card_biUnion_le
    _ ≤ ∑ _j ∈ range k, k := sum_le_sum fun j hj => by
        rw [Nat.card_Ico]; have := mem_range.mp hj; omega
    _ = k^2 := by rw [sum_const, card_range, smul_eq_mul, sq]

lemma mem_members {k n : ℕ} (h : n ∈ Q) (hn : n < 10^k) : n ∈ members k := by
  obtain ⟨j, _, i, hi, rfl⟩ := h
  have : j < k := (Nat.pow_lt_pow_iff_right (by norm_num : 1 < 10)).mp (by omega)
  exact mem_biUnion.mpr ⟨j, mem_range.mpr this, mem_Ico.mpr ⟨by omega, by omega⟩⟩

open Classical in
/-- For `N ≤ 10^k` at most `m (k² + m)` of the `i < N` see a word with a `1`. -/
lemma sees_count {k N : ℕ} (hN : N ≤ 10^k) (m : ℕ) :
    #{i ∈ range N | Sees m i} ≤ m*(k^2+m) := by
  -- a member below `N + m` is below `10^k` or one of the `m` further places
  let F := members k ∪ Ico N (N+m)
  have cF : #F ≤ k^2+m := by
    refine (card_union_le _ _).trans ?_
    rw [Nat.card_Ico]
    have := card_members k
    omega
  -- each member lies in at most `m` of the words
  have sub : ({i ∈ range N | Sees m i} : Finset ℕ) ⊆ F.biUnion fun c => Ico (c+1-m) (c+1) := by
    intro i hi
    rw [mem_filter, mem_range] at hi
    obtain ⟨hi, l, hl, hc⟩ := hi
    refine mem_biUnion.mpr ⟨i+l, ?_, mem_Ico.mpr ⟨by omega, by omega⟩⟩
    by_cases h : i+l < N
    · exact mem_union_left _ (mem_members hc (h.trans_le hN))
    · exact mem_union_right _ (mem_Ico.mpr ⟨by omega, by omega⟩)
  calc _ ≤ _ := card_le_card sub
    _ ≤ ∑ c ∈ F, #(Ico (c+1-m) (c+1)) := card_biUnion_le
    _ ≤ ∑ _c ∈ F, m := sum_le_sum fun c _ => by rw [Nat.card_Ico]; omega
    _ = m*#F := by rw [sum_const, smul_eq_mul, mul_comm]
    _ ≤ _ := Nat.mul_le_mul_left m cF

/-- The least `k` with `N ≤ 10^k` tends to `∞`. -/
lemma clog_top : Tendsto (Nat.clog 10) atTop atTop := by
  refine tendsto_atTop.mpr fun b => eventually_atTop.mpr ⟨10^b+1, fun N hN => ?_⟩
  exact ((Nat.lt_clog_iff_pow_lt (by norm_num)).mpr (by omega)).le

/-- The share of these `i` tends to `0`. -/
lemma sees_small (m : ℕ) : Tendsto (freq {i | Sees m i}) atTop (𝓝 0) := by
  classical
  have lim : Tendsto (fun k : ℕ => 10*(m:ℝ)*((k:ℝ)^2*(1/10:ℝ)^k+m*(1/10:ℝ)^k)) atTop (𝓝 0) := by
    have h1 := tendsto_pow_const_mul_const_pow_of_lt_one 2 (r := (1/10:ℝ)) (by norm_num) (by norm_num)
    have h2 := tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1/10:ℝ)) (by norm_num) (by norm_num)
    simpa using (h1.add (h2.const_mul (m:ℝ))).const_mul (10*(m:ℝ))
  refine squeeze_zero' (.of_forall fun N => freq_nonneg _ _) ?_ (lim.comp clog_top)
  filter_upwards [eventually_ge_atTop 2] with N hN
  -- `10^(k-1) < N ≤ 10^k`
  have pos : 0 < Nat.clog 10 N := Nat.clog_pos (by norm_num) hN
  have low := Nat.pow_pred_clog_lt_self 10 (show 1 < N from hN)
  have up := Nat.le_pow_clog (show 1 < 10 by norm_num) N
  simp only [Function.comp]
  generalize Nat.clog 10 N = k at pos low up
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' pos
  have c : (#{i ∈ range N | Sees m i}:ℝ) ≤ m*((k+1:ℕ)^2+m) := by exact_mod_cast sees_count up m
  have low : (10:ℝ)^k ≤ N := by exact_mod_cast low.le
  have : freq {i | Sees m i} N ≤ (m*((k+1:ℕ)^2+m))/10^k := by
    unfold freq
    exact div_le_div₀ (by positivity) c (by positivity) low
  refine this.trans_eq ?_
  rw [one_div_pow, pow_succ (10:ℝ) k]
  field_simp

/-- The measure with the weight `1` at the sequence `000…`. -/
def rest : Measure X := Measure.dirac fun _ => false

lemma rest_motion : IsMotion Q rest := by
  classical
  have e : rest = FirstDigit.mix 0 := by simp [rest, FirstDigit.mix]
  refine ⟨by unfold rest; infer_instance, e ▸ FirstDigit.mix_preserved 0, fun m w => ?_⟩
  have val : rest.real (cyl w) = if ∀ l, w l = false then 1 else 0 := by
    rw [rest, measureReal_def, Measure.dirac_apply' _ (cyl_measurable w), Set.indicator_apply]
    simp only [cyl, Set.mem_ofPred_eq, eq_comm (a := false)]
    split_ifs <;> simp
  rw [val]
  split_ifs with h
  · -- the word `00…0` is seen from all other `i`
    have e : ∀ᶠ N in atTop, 1-freq {i | Sees m i} N = share Q w N := by
      filter_upwards [eventually_gt_atTop 0] with N hN
      have p : (N:ℝ) ≠ 0 := by positivity
      have one : (1:ℝ) = (∑ _i ∈ range N, (1:ℝ))/N := by simp [p]
      rw [share, freq_sum, freq_sum]
      conv_lhs => rw [one]
      rw [← sub_div, ← sum_sub_distrib]
      congr 1
      refine sum_congr rfl fun i _ => ?_
      have : (i ∈ {i | ∀ l : Fin m, pt Q (i+l) = w l}) ↔ i ∉ {i | Sees m i} := by
        simp [Sees, pt, h, Fin.forall_iff]
      rw [bit_iff this]
      by_cases k : i ∈ {i | Sees m i}
      · rw [bit_yes k, bit_no (not_not.mpr k), sub_self]
      · rw [bit_no k, bit_yes k, sub_zero]
    simpa using ((sees_small m).const_sub 1).congr' e
  · push Not at h
    obtain ⟨l, hl⟩ := h
    refine squeeze_zero (fun N => freq_nonneg _ _) (fun N => ?_) (sees_small m)
    rw [share, freq_sum, freq_sum]
    refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg N)
    refine sum_le_sum fun i _ => ?_
    by_cases k : ∀ l : Fin m, pt Q (i+l) = w l
    · have : Sees m i := ⟨l, l.2, by simpa [pt, hl] using k l⟩
      rw [bit_yes (p := i ∈ {i | Sees m i}) this]
      exact (bit_yes (p := i ∈ {i | ∀ l : Fin m, pt Q (i+l) = w l}) k).le
    · rw [bit_no (p := i ∈ {i | ∀ l : Fin m, pt Q (i+l) = w l}) k, bit]
      split_ifs <;> norm_num

/-- x.ana.recurrence.which-motion.solution. (a) For the numbers that leave `0` or `2` on division by
`5` the shares of all words converge, and the measure gives the weight `1/5` to each of the five
different points `s, T(s), …, T^4(s)`, which `T` moves round in a cycle. The overlap
`μ(A ∩ T^{-n}(A))` is `0` exactly if `n` leaves `1` or `4`. For a square `k²` this happens exactly if
`5` does not divide `k`; the square `25` brings all points back. (b) For the numbers `10^j + i` with
`j ≥ 1` and `0 ≤ i < j` the shares converge too, and the measure has the weight `1` at `000…`. The
set contains runs of every length, but its upper density is `0` and `μ(A) = 0`. In both parts no other
probability measure has the limits of the shares as its values. -/
theorem whichMotion :
    (IsMotion P five ∧
      (∀ ν : Measure X, IsProbabilityMeasure ν →
        (∀ (m : ℕ) (w : Fin m → Bool), Tendsto (share P w) atTop (𝓝 (ν.real (cyl w)))) → ν = five) ∧
      five = ∑ j ∈ range 5, (5⁻¹:ENNReal) • Measure.dirac (shift^[j] (pt P)) ∧
      (∀ i < 5, ∀ j < 5, shift^[i] (pt P) = shift^[j] (pt P) → i = j) ∧
      shift^[5] (pt P) = pt P ∧
      (∀ j < 5, shift^[j] (pt P) ∈ A₀ ↔ j = 0 ∨ j = 2) ∧
      (∀ n, five (A₀ ∩ shift^[n] ⁻¹' A₀) = 0 ↔ n%5 = 1 ∨ n%5 = 4) ∧
      (∀ k, five (A₀ ∩ shift^[k^2] ⁻¹' A₀) = 0 ↔ ¬ 5 ∣ k) ∧
      (∀ j, shift^[5^2] (shift^[j] (pt P)) = shift^[j] (pt P)) ∧
      five.real (A₀ ∩ shift^[5^2] ⁻¹' A₀) = 2/5 ∧ five.real A₀ = 2/5) ∧
    (IsMotion Q rest ∧
      (∀ ν : Measure X, IsProbabilityMeasure ν →
        (∀ (m : ℕ) (w : Fin m → Bool), Tendsto (share Q w) atTop (𝓝 (ν.real (cyl w)))) → ν = rest) ∧
      rest = Measure.dirac (fun _ => false) ∧ rest {fun _ => false} = 1 ∧
      (∀ L, ∃ a, ∀ i < L, a+i ∈ Q) ∧ ud Q = 0 ∧ rest A₀ = 0) := by
  have := five_prob
  have zero (n : ℕ) : five (A₀ ∩ shift^[n] ⁻¹' A₀) = 0 ↔ n%5 = 1 ∨ n%5 = 4 := by
    rw [← measureReal_eq_zero_iff, overlap]
    have : n%5 < 5 := Nat.mod_lt _ (by norm_num)
    interval_cases n%5 <;> norm_num
  refine ⟨⟨five_motion, five_motion.unique, rfl, fun i hi j hj => five_different hi hj, round,
    fun j hj => ?_, zero, fun k => ?_, fun j => ?_, ?_, ?_⟩,
    rest_motion, rest_motion.unique, rfl, ?_, fun L => ?_, ?_, ?_⟩
  · rw [visit]; simp only [P, Set.mem_ofPred_eq]; omega
  · rw [zero, Nat.dvd_iff_mod_eq_zero, Nat.pow_mod]
    have : k%5 < 5 := Nat.mod_lt _ (by norm_num)
    interval_cases k%5 <;> norm_num
  · rw [← Function.iterate_add_apply, turn, turn j,
      show (5^2+j)%5 = j%5 by omega]
  · rw [overlap]; norm_num
  · simpa using overlap 0
  · rw [rest, Measure.dirac_apply' _ (measurableSet_singleton _)]; simp
  · exact ⟨10^(L+1), fun i hi => ⟨L+1, by omega, i, by omega, rfl⟩⟩
  · have e : {i | Sees 1 i} = Q := by ext i; simp [Sees]
    have := sees_small 1
    rw [e] at this
    exact this.limsup_eq
  · rw [rest, Measure.dirac_apply' _ A₀_clopen.1.measurableSet]; simp [A₀]

end Arche.Lessons.Next.N14Return.WhichMotion
