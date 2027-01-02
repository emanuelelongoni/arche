import Arche.Lessons.Next.N5GoodFractions.Recognise
import Arche.Lessons.Next.N5GoodFractions.Shares

/-! Numbers without a digit (`x.nt.good-fractions.missing-digit.solution`). The notation is that of
the imported file: `conv s k = p_k/q_k`, `T s k ω` is the number with the first digits `s 0, …, s k`
and the remainder `ω`, `beta s k = q_{k-1}/q_k`, and `len s k` is the length of the interval of all
numbers with these digits. -/

namespace Arche.Lessons.Next.N5GoodFractions.MissingDigit

open MeasureTheory Set Filter Topology
open Arche.Lessons.Approximation.ContinuedFraction
open Arche.Lessons.ContinuedFractions
open EverySequence (P Q)
open Shares

noncomputable section

/-- The share `s` of the digit `j`. -/
def least (j : ℕ) : ℝ := 1 / ((j + 1) * (j + 2))

lemma least_pos (j : ℕ) : 0 < least j := by unfold least; positivity

lemma least_lt_one {j : ℕ} (hj : 1 ≤ j) : least j < 1 := by
  have J : (1:ℝ) ≤ j := by exact_mod_cast hj
  rw [least, div_lt_one (by positivity)]
  nlinarith

lemma beta_le_one {s : ℕ → ℤ} (hs : ∀ k, 1 ≤ s (k+1)) (k : ℕ) : beta s k ≤ 1 :=
  (div_le_one (EverySequence.Qr hs k)).mpr (by exact_mod_cast (Recognise.Q_mono hs k).2)

lemma len_pos {s : ℕ → ℤ} (hs : ∀ k, 1 ≤ s (k+1)) (k : ℕ) : 0 < len s k := by
  have q := EverySequence.Qr hs k
  have b := beta_nonneg hs k
  rw [len, length hs k le_rfl]; positivity

/-! ### Step 1: the share of one digit -/

/-- The condition `a_{k+1} = j` says `j < ω < j+1` for the remainder `ω`. -/
lemma digit_iff {x : ℝ} (h : Irrational x) (k j : ℕ) :
    a x (k+1) = j ↔ (j:ℝ) < t x (k+1) ∧ t x (k+1) < j + 1 := by
  unfold a
  rw [Int.floor_eq_iff]
  push_cast
  exact ⟨fun g => ⟨lt_of_le_of_ne g.1 ((irr h (k+1)).ne_nat j).symm, g.2⟩, fun g => ⟨g.1.le, g.2⟩⟩

/-- The numbers with these remainders fill the interval between `t(j)` and `t(j+1)`. -/
lemma digit_interval {s : ℕ → ℤ} (h0 : s 0 = 0) (hs : ∀ k, 1 ≤ s (k+1)) (k : ℕ) {j : ℕ}
    (hj : 1 ≤ j) :
    {x | Irrational x ∧ x ∈ Ioo (0:ℝ) 1 ∧ (∀ i, 1 ≤ i → i ≤ k → a x i = s i) ∧ a x (k+1) = j} =
      {x | Irrational x} ∩ uIoo (T s k j) (T s k (j+1)) := by
  have c := (share (s := child s k j) (by simpa [child, Function.update_of_ne] using h0)
    (child_pos hs k (by exact_mod_cast hj)) (k+1) le_rfl).1
  rw [(child_ends s k j).1, (child_ends s k j).2] at c
  push_cast at c
  rw [← c]
  ext x
  refine and_congr_right fun _ => and_congr_right fun _ => ⟨?_, fun d => ⟨fun i h1 h2 => ?_, ?_⟩⟩
  · rintro ⟨d, e⟩ i h1 h2
    unfold child
    rcases Nat.lt_or_ge i (k+1) with l | l
    · rw [Function.update_of_ne (by omega)]; exact d i h1 (by omega)
    · obtain rfl : i = k+1 := by omega
      simpa using e
  · rw [d i h1 (by omega), child, Function.update_of_ne (by omega)]
  · rw [d (k+1) (by omega) le_rfl]; simp [child]

/-- The share of the digit `j`, and its lower bound. -/
lemma digit_share {s : ℕ → ℤ} (hs : ∀ k, 1 ≤ s (k+1)) (k : ℕ) {j : ℕ} (hj : 1 ≤ j) :
    len (child s k j) (k+1) / len s k = (1 + beta s k) * (1/(j + beta s k) - 1/(j + 1 + beta s k)) ∧
    (1 + beta s k) * (1/(j + beta s k) - 1/(j + 1 + beta s k)) =
      (1 + beta s k) / ((j + beta s k) * (j + 1 + beta s k)) ∧
    least j ≤ (1 + beta s k) / ((j + beta s k) * (j + 1 + beta s k)) := by
  have J : (1:ℝ) ≤ j := by exact_mod_cast hj
  have b := beta_nonneg hs k
  have b1 := beta_le_one hs k
  have q := EverySequence.Qr hs k
  refine ⟨?_, ?_, ?_⟩
  · rw [len_child hs k (by exact_mod_cast hj), len]
    push_cast
    rw [length hs k J, length hs k (by linarith), length hs k le_rfl]
    field_simp
  · field_simp
    ring
  · unfold least
    apply div_le_div₀ (by linarith) (by linarith) (by positivity)
    exact mul_le_mul (by linarith) (by linarith) (by positivity) (by positivity)

/-! ### Step 2: digit after digit -/

/-- The intervals for the first `N` values of the next digit together are what remains when the
interval of the larger digits is removed. -/
lemma first_values {s : ℕ → ℤ} (hs : ∀ k, 1 ≤ s (k+1)) (k N : ℕ) :
    ∑ d ∈ Finset.range N, len (child s k (d+1)) (k+1) = len s k - |T s k (N+1) - conv s k| := by
  induction N with
  | zero => simp [len]
  | succ N ih =>
    rw [Finset.sum_range_succ, ih, len_child hs k (by omega)]
    push_cast
    ring

/-- The part of an interval with `a_{k+1} ≠ j` has at most the share `1 - s`. It consists of one
interval for each digit `d + 1 ≠ j`. -/
lemma others {s : ℕ → ℤ} (hs : ∀ k, 1 ≤ s (k+1)) (k : ℕ) {j : ℕ} (hj : 1 ≤ j) :
    ∑' d : {d : ℕ // d + 1 ≠ j}, ENNReal.ofReal (len (child s k ((d:ℕ)+1)) (k+1)) ≤
      ENNReal.ofReal ((1 - least j) * len s k) := by
  have nn (s : ℕ → ℤ) (k : ℕ) : 0 ≤ len s k := abs_nonneg _
  obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le' hj
  -- the share of the digit `j = i + 1`
  have one : least (i+1) * len s k ≤ len (child s k ((i:ℤ)+1)) (k+1) := by
    obtain ⟨e1, e2, e3⟩ := digit_share hs k hj
    rw [← e2, ← e1, le_div_iff₀ (len_pos hs k)] at e3
    exact_mod_cast e3
  rw [tsum_eq_iSup_sum]
  refine iSup_le fun F => ?_
  rw [← ENNReal.ofReal_sum_of_nonneg fun _ _ => nn _ _]
  refine ENNReal.ofReal_le_ofReal ?_
  -- finitely many other digits, together with `j`, are among the first `N` values
  let G : Finset ℕ := F.map (Function.Embedding.subtype _)
  have iG : i ∉ G := by
    intro m
    obtain ⟨d, -, e⟩ := Finset.mem_map.mp m
    exact d.2 (by simpa using e)
  have sub : insert i G ⊆ Finset.range ((insert i G).sup id + 1) := fun d hd =>
    Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_sup (f := id) hd))
  have all := Finset.sum_le_sum_of_subset_of_nonneg (f := fun d : ℕ => len (child s k (d+1)) (k+1))
    sub fun _ _ _ => nn _ _
  rw [first_values hs, Finset.sum_insert iG, Finset.sum_map] at all
  have := abs_nonneg (T s k (((insert i G).sup id + 1 : ℕ) + 1) - conv s k)
  simp only [Function.Embedding.subtype_apply] at all
  linarith

/-- One interval for each choice of `a_1, …, a_k ≠ j`, given by its digits. -/
lemma choices {j : ℕ} (hj : 1 ≤ j) (k : ℕ) : ∃ (ι : Type) (_ : Countable ι) (S : ι → ℕ → ℤ),
    (∀ i, S i 0 = 0 ∧ ∀ m, 1 ≤ S i (m+1)) ∧
    (∀ x, Irrational x → a x 0 = 0 → (∀ m, 1 ≤ m → m ≤ k → a x m ≠ j) →
      ∃ i, ∀ m ≤ k, a x m = S i m) ∧
    ∑' i, ENNReal.ofReal (len (S i) k) ≤ ENNReal.ofReal ((1 - least j)^k) := by
  induction k with
  | zero =>
    refine ⟨Unit, inferInstance, fun _ m => if m = 0 then 0 else 1, by simp, ?_, ?_⟩
    · exact fun x _ h0 _ => ⟨(), fun m hm => by simp [Nat.le_zero.mp hm, h0]⟩
    · simp [len, T, conv, P, Q]
  | succ k ih =>
    obtain ⟨ι, _, S, ok, all, sum⟩ := ih
    refine ⟨ι × {d : ℕ // d + 1 ≠ j}, inferInstance, fun i => child (S i.1) k ((i.2:ℕ)+1),
      fun i => ⟨?_, child_pos (ok i.1).2 k (by omega)⟩, fun x h h0 ne => ?_, ?_⟩
    · simpa [child, Function.update_of_ne] using (ok i.1).1
    · obtain ⟨i, e⟩ := all x h h0 fun m h1 h2 => ne m h1 (by omega)
      have p := Error.digit_pos h k
      have g := ne (k+1) (by omega) le_rfl
      refine ⟨(i, ⟨(a x (k+1) - 1).toNat, by omega⟩), fun m hm => ?_⟩
      change _ = child (S i) k (((a x (k+1) - 1).toNat : ℤ) + 1) m
      unfold child
      rcases Nat.lt_or_ge m (k+1) with c | c
      · rw [Function.update_of_ne (by omega)]; exact e m (by omega)
      · obtain rfl : m = k+1 := by omega
        rw [Function.update_self]
        omega
    · have l := least_lt_one hj
      rw [tsum_prod (f := fun i (d : {d : ℕ // d + 1 ≠ j}) =>
        ENNReal.ofReal (len (child (S i) k ((d:ℕ)+1)) (k+1)))]
      calc _ ≤ ∑' i, ENNReal.ofReal ((1 - least j) * len (S i) k) :=
            tsum_le_tsum fun i => others (ok i).2 k hj
        _ = ENNReal.ofReal (1 - least j) * ∑' i, ENNReal.ofReal (len (S i) k) := by
            rw [← ENNReal.tsum_mul_left]
            exact tsum_congr fun i => ENNReal.ofReal_mul (by linarith)
        _ ≤ ENNReal.ofReal (1 - least j) * ENNReal.ofReal ((1 - least j)^k) := by gcongr
        _ = _ := by rw [← ENNReal.ofReal_mul (by linarith), pow_succ']

/-- The numbers with `a_1, …, a_k ≠ j` lie in countably many intervals of total length at most
`(1 - s)^k`. -/
lemma countably_many {j : ℕ} (hj : 1 ≤ j) (k : ℕ) : ∃ (ι : Type) (_ : Countable ι) (I : ι → ℝ × ℝ),
    {x | Irrational x ∧ x ∈ Ioo (0:ℝ) 1 ∧ ∀ i, 1 ≤ i → i ≤ k → a x i ≠ j} ⊆
      ⋃ i, uIoo (I i).1 (I i).2 ∧
    ∑' i, ENNReal.ofReal |(I i).2 - (I i).1| ≤ ENNReal.ofReal ((1 - least j)^k) := by
  obtain ⟨ι, c, S, ok, all, sum⟩ := choices hj k
  refine ⟨ι, c, fun i => (conv (S i) k, T (S i) k 1), ?_, sum⟩
  rintro x ⟨h, u, d⟩
  obtain ⟨i, e⟩ := all x h ((unit_iff h).mp u) d
  exact mem_iUnion.mpr ⟨i, (cylinder (ok i).2 le_rfl h).mp ⟨e, large h k⟩⟩

/-- The numbers without `j` at any place form a set of measure zero. -/
lemma null {j : ℕ} (hj : 1 ≤ j) :
    volume {x | Irrational x ∧ x ∈ Ioo (0:ℝ) 1 ∧ ∀ i, 1 ≤ i → a x i ≠ j} = 0 := by
  have b (k : ℕ) : volume {x | Irrational x ∧ x ∈ Ioo (0:ℝ) 1 ∧ ∀ i, 1 ≤ i → a x i ≠ j} ≤
      ENNReal.ofReal ((1 - least j)^k) := by
    obtain ⟨ι, _, I, c, l⟩ := countably_many hj k
    refine (measure_mono (Subset.trans ?_ c)).trans ((measure_iUnion_le _).trans (le_trans ?_ l))
    · exact fun x hx => ⟨hx.1, hx.2.1, fun i hi _ => hx.2.2 i hi⟩
    · exact tsum_le_tsum fun i => by rw [uIoo, Real.volume_Ioo, max_sub_min_eq_abs]
  have z : Tendsto (fun k : ℕ => ENNReal.ofReal ((1 - least j)^k)) atTop (𝓝 0) := by
    rw [← ENNReal.ofReal_zero]
    exact ENNReal.tendsto_ofReal (tendsto_pow_atTop_nhds_zero_of_lt_one
      (by linarith [least_lt_one hj]) (by linarith [least_pos j]))
  exact le_antisymm (ge_of_tendsto' z b) bot_le

/-- `x.nt.good-fractions.missing-digit.solution`. For `j ≥ 1`: among the irrational numbers in
`(0,1)` with the digits `a_1 = s 1, …, a_k = s k`, which fill the interval between `p_k/q_k` and
`t(1)`, those with `a_{k+1} = j` have a remainder
between `j` and `j+1` and fill the interval between `t(j)` and `t(j+1)`, and its share of the
length is at least `1/((j+1)(j+2))`; the numbers with `a_1, …, a_k ≠ j` lie in countably many
intervals of total length at most `(1 - 1/((j+1)(j+2)))^k`; the numbers without `j` have measure
zero. -/
theorem missing_digit {j : ℕ} (hj : 1 ≤ j) :
    (∀ s : ℕ → ℤ, s 0 = 0 → (∀ k, 1 ≤ s (k+1)) → ∀ k : ℕ,
      {x | Irrational x ∧ x ∈ Ioo (0:ℝ) 1 ∧ ∀ i, 1 ≤ i → i ≤ k → a x i = s i} =
        {x | Irrational x} ∩ uIoo (conv s k) (T s k 1) ∧
      (∀ x, Irrational x → (a x (k+1) = j ↔ (j:ℝ) < t x (k+1) ∧ t x (k+1) < j + 1)) ∧
      {x | Irrational x ∧ x ∈ Ioo (0:ℝ) 1 ∧ (∀ i, 1 ≤ i → i ≤ k → a x i = s i) ∧ a x (k+1) = j} =
        {x | Irrational x} ∩ uIoo (T s k j) (T s k (j+1)) ∧
      |T s k (j+1) - T s k j| / |T s k 1 - conv s k| =
        (1 + beta s k) / ((j + beta s k) * (j + 1 + beta s k)) ∧
      1 / ((j+1:ℝ) * (j+2)) ≤ |T s k (j+1) - T s k j| / |T s k 1 - conv s k|) ∧
    (∀ k : ℕ, ∃ (ι : Type) (_ : Countable ι) (I : ι → ℝ × ℝ),
      {x | Irrational x ∧ x ∈ Ioo (0:ℝ) 1 ∧ ∀ i, 1 ≤ i → i ≤ k → a x i ≠ j} ⊆
        ⋃ i, uIoo (I i).1 (I i).2 ∧
      ∑' i, ENNReal.ofReal |(I i).2 - (I i).1| ≤
        ENNReal.ofReal ((1 - 1 / ((j+1:ℝ) * (j+2)))^k)) ∧
    volume {x | Irrational x ∧ x ∈ Ioo (0:ℝ) 1 ∧ ∀ i, 1 ≤ i → a x i ≠ j} = 0 := by
  refine ⟨fun s h0 hs k => ?_, countably_many hj, null hj⟩
  obtain ⟨e1, e2, e3⟩ := digit_share hs k hj
  have e : len (child s k j) (k+1) = |T s k (j+1) - T s k j| := by
    rw [len, (child_ends s k j).1, (child_ends s k j).2]; push_cast; rfl
  rw [e, e2] at e1
  exact ⟨(share h0 hs k hj).1, fun _ h => digit_iff h k j, digit_interval h0 hs k hj, e1,
    e3.trans_eq e1.symm⟩

/-- The remark: in almost every real number all positive integers occur among the partial quotients
after the first. -/
theorem remark : ∀ᵐ x : ℝ, ∀ j : ℕ, 1 ≤ j → ∃ i, 1 ≤ i ∧ a x i = j := by
  let N (j : ℕ) := {x : ℝ | Irrational x ∧ x ∈ Ioo (0:ℝ) 1 ∧ ∀ i, 1 ≤ i → a x i ≠ (j+1:ℕ)}
  have rat : ∀ᵐ x : ℝ, Irrational x := (countable_range ((↑) : ℚ → ℝ)).ae_notMem volume
  have out : ∀ᵐ x : ℝ, ∀ (m : ℤ) (j : ℕ), x - (m:ℝ) ∉ N j := by
    rw [ae_all_iff]; intro m
    rw [ae_all_iff]; intro j
    have : volume ((fun x : ℝ => x + -(m:ℝ)) ⁻¹' N j) = 0 := by
      rw [measure_preimage_add_right]; exact null (by omega)
    filter_upwards [measure_eq_zero_iff_ae_notMem.mp this] with x hx
    rw [sub_eq_add_neg]
    exact hx
  filter_upwards [rat, out] with x h g j hj
  by_contra ne
  push Not at ne
  obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le' hj
  have I : Irrational (x - (⌊x⌋:ℤ)) := h.sub_intCast _
  refine g ⌊x⌋ i ⟨I, (unit_iff I).mpr ?_, fun m hm => ?_⟩
  · change ⌊x - (⌊x⌋:ℝ)⌋ = 0
    rw [Int.floor_sub_intCast, sub_self]
  · obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hm
    rw [moved]
    exact ne _ hm

end
end Arche.Lessons.Next.N5GoodFractions.MissingDigit
