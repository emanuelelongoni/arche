import Arche.Lessons.Next.N5GoodFractions.Quotients
import Arche.Lessons.NumberFieldUnits.Periodic

/-! The numbers with given first digits, the share of those with a large next digit, and the
measure of the numbers with bounded digits. As in the imported files `P s (k+1)`, `Q s (k+1)` are
`p_k`, `q_k` for the digits `s 0, s 1, …`, and `P s k`, `Q s k` are `p_{k-1}`, `q_{k-1}`. -/

namespace Arche.Lessons.Next.N5GoodFractions.Shares

open MeasureTheory Set Filter Topology
open Arche.Lessons.Approximation.ContinuedFraction
open Arche.Lessons.ContinuedFractions
open EverySequence (P Q)
open NumberFieldUnits.Periodic (tailDigit)

noncomputable section

/-- The number `t(ω)` with the first digits `s 0, …, s k` and the remainder `ω`. -/
def T (s : ℕ → ℤ) (k : ℕ) (ω : ℝ) : ℝ := (P s (k+1) * ω + P s k) / (Q s (k+1) * ω + Q s k)

/-- The last convergent `p_k/q_k`. -/
def conv (s : ℕ → ℤ) (k : ℕ) : ℝ := P s (k+1) / Q s (k+1)

/-- `β = q_{k-1}/q_k`. -/
def beta (s : ℕ → ℤ) (k : ℕ) : ℝ := Q s k / Q s (k+1)

lemma PQ_congr {s s' : ℕ → ℤ} {n : ℕ} (h : ∀ i, i < n → s i = s' i) :
    ∀ i ≤ n, P s i = P s' i ∧ Q s i = Q s' i := by
  intro i
  induction i using Nat.strong_induction_on with
  | _ i ih =>
    intro hi
    rcases i with _|_|i
    · exact ⟨rfl, rfl⟩
    · exact ⟨h 0 (by omega), rfl⟩
    · have h1 := ih (i+1) (by omega) (by omega)
      have h0 := ih i (by omega) (by omega)
      simp only [P, Q]
      rw [h (i+1) (by omega), h1.1, h1.2, h0.1, h0.2]
      exact ⟨rfl, rfl⟩

section
variable {s : ℕ → ℤ} (hs : ∀ k, 1 ≤ s (k+1))
include hs

lemma beta_nonneg (k : ℕ) : 0 ≤ beta s k :=
  div_nonneg (by exact_mod_cast (EverySequence.Q_pos hs k).1) (EverySequence.Qr hs k).le

/-- The signed distance of `t(ω)` from the last convergent. -/
lemma distance (k : ℕ) {ω : ℝ} (hω : 0 < ω) :
    T s k ω = conv s k + (-1)^k * (1 / ((Q s (k+1):ℝ)^2 * (ω + beta s k))) := by
  have q := EverySequence.Qr hs k
  have q0 : (0:ℝ) ≤ Q s k := by exact_mod_cast (EverySequence.Q_pos hs k).1
  have d := congrArg (Int.cast : ℤ → ℝ) (EverySequence.det s k)
  push_cast at d
  have e : (Q s (k+1):ℝ)^2 * (ω + beta s k) = Q s (k+1) * (Q s (k+1) * ω + Q s k) := by
    unfold beta; field_simp
  have p : 0 < (Q s (k+1):ℝ) * ω + Q s k := by positivity
  rw [e, T, conv]
  field_simp
  linear_combination -d

omit hs in
/-- By (b) of nt.approx.convergents: a number with the first digits `s 0, …, s k` is `t(ω)` for its
remainder `ω > 1`. -/
lemma has_form {x : ℝ} (h : Irrational x) {k : ℕ} (d : ∀ i ≤ k, a x i = s i) :
    1 < t x (k+1) ∧ x = T s k (t x (k+1)) := by
  refine ⟨large h k, ?_⟩
  have v := value h k
  have c := PQ_congr (s := a x) (s' := s) (n := k+1) (fun i hi => d i (by omega))
  rw [EverySequence.p_eq, EverySequence.p_eq, EverySequence.q_eq, EverySequence.q_eq,
    (c (k+1) le_rfl).1, (c (k+1) le_rfl).2, (c k (by omega)).1, (c k (by omega)).2] at v
  unfold T
  rw [mul_comm (P s (k+1) : ℝ), mul_comm (Q s (k+1) : ℝ)]
  exact v

/-- By nt.good-fractions.recognise: every irrational `ω > 1` is the remainder of a number with these
first digits. The number is found from its digits. -/
lemma form_has {ω : ℝ} (hω : Irrational ω) (h1 : 1 < ω) (k : ℕ) :
    Irrational (T s k ω) ∧ (∀ i ≤ k, a (T s k ω) i = s i) ∧ t (T s k ω) (k+1) = ω := by
  let s' : ℕ → ℤ := fun i => if i ≤ k then s i else a ω (i-(k+1))
  have hs' (i : ℕ) : 1 ≤ s' (i+1) := by
    simp only [s']
    split_ifs with c
    · exact hs i
    · rcases Nat.eq_zero_or_pos (i+1-(k+1)) with z | z
      · rw [z]; exact Int.le_floor.mpr (by push_cast; exact h1.le)
      · obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le' z
        rw [hm]; exact Error.digit_pos hω m
  obtain ⟨α, ⟨-, I⟩, d, -⟩ := EverySequence.everySequence hs'
  have ds (i : ℕ) (hi : i ≤ k) : a α i = s i := by rw [d]; simp [s', hi]
  have e : t α (k+1) = ω := EverySequence.unique (irr I _) hω fun n => by
    rw [tailDigit, d]
    simp only [s']
    rw [ite_eq_right (by omega)]
    congr 1
    omega
  have := (has_form I ds).2
  rw [e] at this
  rw [← this]
  exact ⟨I, ds, e⟩

/-- The numbers `t(ω)` with `ω > N` fill the interval between `p_k/q_k` and `t(N)`. -/
lemma region {k : ℕ} {N x : ℝ} (hN : 1 ≤ N) :
    (∃ ω, N < ω ∧ x = T s k ω) ↔ x ∈ uIoo (conv s k) (T s k N) := by
  have q := EverySequence.Qr hs k
  have b := beta_nonneg hs k
  have key : x ∈ uIoo (conv s k) (T s k N) ↔ 0 < (-1)^k * (x - conv s k) ∧
      (-1)^k * (x - conv s k) < 1 / ((Q s (k+1):ℝ)^2 * (N + beta s k)) := by
    rw [distance hs k (by linarith)]
    have p : 0 < 1 / ((Q s (k+1):ℝ)^2 * (N + beta s k)) := by positivity
    rcases neg_one_pow_eq_or ℝ k with e | e
    · rw [e, one_mul, one_mul, uIoo_of_le (by linarith), mem_Ioo]
      constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith
    · rw [e, neg_one_mul, neg_one_mul, uIoo_comm, uIoo_of_le (by linarith), mem_Ioo]
      constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith
  have S : ((-1:ℝ)^k) * (-1)^k = 1 := by rw [← mul_pow]; norm_num
  rw [key]
  constructor
  · rintro ⟨ω, h, rfl⟩
    rw [distance hs k (by linarith), add_sub_cancel_left, ← mul_assoc, S, one_mul]
    exact ⟨by have : 0 < ω + beta s k := by linarith
              positivity, one_div_lt_one_div_of_lt (by positivity) (by gcongr)⟩
  · rintro ⟨h1, h2⟩
    set y := (-1)^k * (x - conv s k) with hy
    have w : N + beta s k < 1 / ((Q s (k+1):ℝ)^2 * y) := by
      rw [lt_div_iff₀ (by positivity)] at h2 ⊢
      linarith
    refine ⟨1 / ((Q s (k+1):ℝ)^2 * y) - beta s k, by linarith, ?_⟩
    rw [distance hs k (by linarith), sub_add_cancel]
    have : (1:ℝ) / ((Q s (k+1):ℝ)^2 * (1 / ((Q s (k+1):ℝ)^2 * y))) = y := by field_simp
    rw [this, hy, ← mul_assoc, S]
    ring

lemma length (k : ℕ) {N : ℝ} (hN : 1 ≤ N) :
    |T s k N - conv s k| = 1 / ((Q s (k+1):ℝ)^2 * (N + beta s k)) := by
  have q := EverySequence.Qr hs k
  have b := beta_nonneg hs k
  rw [distance hs k (by linarith), add_sub_cancel_left, abs_mul, abs_pow, abs_neg, abs_one,
    one_pow, one_mul, abs_of_pos (by positivity)]

/-- An irrational number has the digits `s 0, …, s k` and a remainder above `N` exactly if it lies
in the interval. -/
lemma cylinder {k : ℕ} {N x : ℝ} (hN : 1 ≤ N) (h : Irrational x) :
    ((∀ i ≤ k, a x i = s i) ∧ N < t x (k+1)) ↔ x ∈ uIoo (conv s k) (T s k N) := by
  rw [← region hs hN]
  constructor
  · rintro ⟨d, g⟩
    exact ⟨_, g, (has_form h d).2⟩
  · rintro ⟨ω, g, e⟩
    have I : Irrational ω := by
      rintro ⟨r, rfl⟩
      refine h ⟨(P s (k+1) * r + P s k) / (Q s (k+1) * r + Q s k), ?_⟩
      rw [e, T]; push_cast; rfl
    obtain ⟨-, d, f⟩ := form_has hs I (by linarith) k
    rw [← e] at d f
    exact ⟨d, by rw [f]; exact g⟩

end

lemma unit_iff {x : ℝ} (h : Irrational x) : x ∈ Ioo (0:ℝ) 1 ↔ a x 0 = 0 := by
  change _ ↔ ⌊x⌋ = 0
  rw [Int.floor_eq_zero_iff]
  exact ⟨fun h => ⟨h.1.le, h.2⟩, fun g => ⟨lt_of_le_of_ne g.1 (by simpa using (h.ne_int 0).symm), g.2⟩⟩

/-- Part (a). -/
theorem share {s : ℕ → ℤ} (h0 : s 0 = 0) (hs : ∀ k, 1 ≤ s (k+1)) (k : ℕ) {M : ℕ} (hM : 1 ≤ M) :
    {x | Irrational x ∧ x ∈ Ioo (0:ℝ) 1 ∧ ∀ i, 1 ≤ i → i ≤ k → a x i = s i} =
      {x | Irrational x} ∩ uIoo (conv s k) (T s k 1) ∧
    {x | Irrational x ∧ x ∈ Ioo (0:ℝ) 1 ∧ (∀ i, 1 ≤ i → i ≤ k → a x i = s i) ∧ M < a x (k+1)} =
      {x | Irrational x} ∩ uIoo (conv s k) (T s k (M+1)) ∧
    uIoo (conv s k) (T s k (M+1)) ⊆ uIoo (conv s k) (T s k 1) ∧
    |T s k (M+1) - conv s k| / |T s k 1 - conv s k| = (1 + beta s k) / (M + 1 + beta s k) ∧
    1 / (M+1:ℝ) ≤ (1 + beta s k) / (M + 1 + beta s k) := by
  have b := beta_nonneg hs k
  have q := EverySequence.Qr hs k
  have M1 : (1:ℝ) ≤ M + 1 := by linarith [(Nat.cast_nonneg M : (0:ℝ) ≤ M)]
  have all {x : ℝ} (h : Irrational x) : (x ∈ Ioo (0:ℝ) 1 ∧ ∀ i, 1 ≤ i → i ≤ k → a x i = s i) ↔
      ∀ i ≤ k, a x i = s i := by
    rw [unit_iff h]
    constructor
    · rintro ⟨z, d⟩ i hi
      rcases i with _|i
      · rw [z, h0]
      · exact d _ (by omega) hi
    · exact fun d => ⟨by rw [d 0 (by omega), h0], fun i _ hi => d i hi⟩
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · ext x
    refine and_congr_right fun h => ?_
    rw [all h, ← cylinder hs le_rfl h]
    exact ⟨fun d => ⟨d, large h k⟩, fun d => d.1⟩
  · ext x
    refine and_congr_right fun h => ?_
    rw [← and_assoc, all h, ← cylinder hs M1 h]
    refine and_congr_right fun _ => ?_
    -- the digit is larger than `M` if and only if the remainder is larger than `M+1`
    rw [← Int.add_one_le_iff]
    unfold a
    rw [Int.le_floor]
    push_cast
    exact ⟨fun g => lt_of_le_of_ne g fun e => irr h (k+1) ⟨M+1, by rw [← e]; push_cast; rfl⟩,
      le_of_lt⟩
  · intro x hx
    obtain ⟨ω, g, e⟩ := (region hs M1).mpr hx
    exact (region hs le_rfl).mp ⟨ω, by linarith, e⟩
  · rw [length hs k M1, length hs k le_rfl]
    field_simp
  · rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) M) b]

/-! Part (b): one interval for each choice of the digits. -/

/-- The digits `s`, with the digit `j` at the place `k+1`. -/
def child (s : ℕ → ℤ) (k : ℕ) (j : ℤ) : ℕ → ℤ := Function.update s (k+1) j

lemma child_pos {s : ℕ → ℤ} (hs : ∀ k, 1 ≤ s (k+1)) (k : ℕ) {j : ℤ} (hj : 1 ≤ j) (i : ℕ) :
    1 ≤ child s k j (i+1) := by
  unfold child
  by_cases e : i = k
  · subst e; simpa using hj
  · rw [Function.update_of_ne (by omega)]; exact hs i

/-- The end points of the interval of the digits `…, j` are `t(j)` and `t(j+1)`. -/
lemma child_ends (s : ℕ → ℤ) (k : ℕ) (j : ℤ) :
    conv (child s k j) (k+1) = T s k j ∧ T (child s k j) (k+1) 1 = T s k (j+1) := by
  have c := PQ_congr (s := child s k j) (s' := s) (n := k+1) fun i hi => by
    unfold child; rw [Function.update_of_ne (by omega)]
  have e : child s k j (k+1) = j := by simp [child]
  unfold conv T
  simp only [P, Q]
  rw [e, (c (k+1) le_rfl).1, (c (k+1) le_rfl).2, (c k (by omega)).1, (c k (by omega)).2]
  push_cast
  constructor
  · rw [mul_comm (j:ℝ), mul_comm (j:ℝ)]
  · congr 1 <;> ring

/-- The length of the interval of a choice of digits. -/
def len (s : ℕ → ℤ) (k : ℕ) : ℝ := |T s k 1 - conv s k|

lemma len_child {s : ℕ → ℤ} (hs : ∀ k, 1 ≤ s (k+1)) (k : ℕ) {j : ℤ} (hj : 1 ≤ j) :
    len (child s k j) (k+1) = |T s k j - conv s k| - |T s k (j+1) - conv s k| := by
  have J : (1:ℝ) ≤ j := by exact_mod_cast hj
  have b := beta_nonneg hs k
  have q := EverySequence.Qr hs k
  have m : 1 / ((Q s (k+1):ℝ)^2 * (j + 1 + beta s k)) ≤ 1 / ((Q s (k+1):ℝ)^2 * (j + beta s k)) := by
    apply one_div_le_one_div_of_le (by positivity)
    gcongr
    linarith
  rw [length hs k J, length hs k (by linarith), len, (child_ends s k j).1, (child_ends s k j).2,
    distance hs k (by linarith), distance hs k (by linarith), add_sub_add_left_eq_sub, ← mul_sub,
    abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, abs_sub_comm, abs_of_nonneg (by linarith)]

/-- The intervals for the next digits `1, …, M` have together at most the share `M/(M+1)`: they are
what remains when the interval of (a) is removed. -/
lemma children {s : ℕ → ℤ} (h0 : s 0 = 0) (hs : ∀ k, 1 ≤ s (k+1)) (k : ℕ) {M : ℕ} (hM : 1 ≤ M) :
    ((List.range M).map fun j : ℕ => len (child s k (j+1)) (k+1)).sum ≤ M/(M+1) * len s k := by
  have e : ((List.range M).map fun j : ℕ => len (child s k (j+1)) (k+1)).sum =
      len s k - |T s k (M+1) - conv s k| := by
    have f (j : ℕ) : len (child s k (j+1)) (k+1) =
        |T s k ((j:ℕ)+1) - conv s k| - |T s k ((j+1:ℕ)+1) - conv s k| := by
      rw [len_child hs k (by omega)]; push_cast; rfl
    have tel (N : ℕ) : ((List.range N).map fun j : ℕ => len (child s k (j+1)) (k+1)).sum =
        len s k - |T s k (N+1) - conv s k| := by
      induction N with
      | zero => simp [len]
      | succ N ih =>
        rw [List.range_succ, List.map_append, List.sum_append, ih, List.map_singleton,
          List.sum_singleton, f]
        ring
    exact tel M
  obtain ⟨-, -, -, r, g⟩ := share h0 hs k hM
  have p : 0 < len s k := by
    have q := EverySequence.Qr hs k
    have b := beta_nonneg hs k
    rw [len, length hs k le_rfl]; positivity
  rw [← r, show |T s k 1 - conv s k| = len s k from rfl, le_div_iff₀ p] at g
  rw [e]
  have : (M:ℝ)/(M+1) = 1 - 1/(M+1) := by field_simp; ring
  rw [this]
  linarith

/-- All choices of `k` digits up to `M`. -/
def words (M : ℕ) : ℕ → List (ℕ → ℤ)
  | 0 => [fun i => if i = 0 then 0 else 1]
  | k+1 => (words M k).flatMap fun s => (List.range M).map fun j : ℕ => child s k (j+1)

lemma words_ok (M k : ℕ) : ∀ s ∈ words M k, s 0 = 0 ∧ ∀ i, 1 ≤ s (i+1) := by
  induction k with
  | zero => simp [words]
  | succ k ih =>
    intro s h
    simp only [words, List.mem_flatMap, List.mem_map, List.mem_range] at h
    obtain ⟨u, hu, j, -, rfl⟩ := h
    exact ⟨by simpa [child, Function.update_of_ne] using (ih u hu).1,
      child_pos (ih u hu).2 k (by omega)⟩

lemma words_total {M : ℕ} (hM : 1 ≤ M) (k : ℕ) :
    ((words M k).map fun s => len s k).sum ≤ ((M:ℝ)/(M+1))^k := by
  induction k with
  | zero => simp [words, len, T, conv, P, Q]
  | succ k ih =>
    have F (L : List (ℕ → ℤ)) (h : ∀ s ∈ L, s 0 = 0 ∧ ∀ i, 1 ≤ s (i+1)) :
        ((L.flatMap fun s => (List.range M).map fun j : ℕ => child s k (j+1)).map
          fun s => len s (k+1)).sum ≤ M/(M+1) * (L.map fun s => len s k).sum := by
      induction L with
      | nil => simp
      | cons s L il =>
        have h1 := children (h s (by simp)).1 (h s (by simp)).2 k hM
        have h2 := il fun u hu => h u (by simp [hu])
        simp only [List.flatMap_cons, List.map_append, List.sum_append, List.map_map,
          List.map_cons, List.sum_cons, mul_add]
        exact add_le_add h1 h2
    calc _ ≤ M/(M+1) * ((words M k).map fun s => len s k).sum := F _ (words_ok M k)
      _ ≤ M/(M+1) * ((M:ℝ)/(M+1))^k := by gcongr
      _ = _ := by rw [pow_succ]; ring

/-- The first digits of a number with digits up to `M` are one of the choices. -/
lemma words_all {M : ℕ} {x : ℝ} (h : Irrational x) (h0 : a x 0 = 0) (k : ℕ)
    (d : ∀ i, 1 ≤ i → i ≤ k → a x i ≤ M) : ∃ s ∈ words M k, ∀ i ≤ k, a x i = s i := by
  induction k with
  | zero => exact ⟨_, List.mem_singleton.mpr rfl, fun i hi => by simp [Nat.le_zero.mp hi, h0]⟩
  | succ k ih =>
    obtain ⟨s, hs, e⟩ := ih fun i h1 h2 => d i h1 (by omega)
    have p := Error.digit_pos h k
    have g := d (k+1) (by omega) le_rfl
    refine ⟨child s k (a x (k+1)), ?_, fun i hi => ?_⟩
    · simp only [words, List.mem_flatMap, List.mem_map, List.mem_range]
      exact ⟨s, hs, (a x (k+1) - 1).toNat, by omega, by congr 1; omega⟩
    · unfold child
      rcases Nat.lt_or_ge i (k+1) with c | c
      · rw [Function.update_of_ne (by omega)]; exact e i (by omega)
      · obtain rfl : i = k+1 := by omega
        simp

/-- Part (b). -/
theorem finitely_many {M : ℕ} (hM : 1 ≤ M) (k : ℕ) : ∃ L : List (ℝ × ℝ),
    {x | Irrational x ∧ x ∈ Ioo (0:ℝ) 1 ∧ ∀ i, 1 ≤ i → i ≤ k → a x i ≤ M} ⊆
      ⋃ I ∈ L, uIoo I.1 I.2 ∧
    (L.map fun I => |I.2 - I.1|).sum ≤ ((M:ℝ)/(M+1))^k := by
  refine ⟨(words M k).map fun s => (conv s k, T s k 1), ?_, ?_⟩
  · rintro x ⟨h, u, d⟩
    obtain ⟨s, hs, e⟩ := words_all h ((unit_iff h).mp u) k d
    simp only [List.mem_map, iUnion_exists, biUnion_and', iUnion_iUnion_eq_right, mem_iUnion]
    exact ⟨s, hs, (cylinder (words_ok M k s hs).2 le_rfl h).mp ⟨e, large h k⟩⟩
  · rw [List.map_map]
    exact words_total hM k

/-! Part (c). -/

lemma volume_list (L : List (ℝ × ℝ)) :
    volume (⋃ I ∈ L, uIoo I.1 I.2) ≤ ENNReal.ofReal (L.map fun I => |I.2 - I.1|).sum := by
  induction L with
  | nil => simp
  | cons I L ih =>
    have nn : 0 ≤ (L.map fun I => |I.2 - I.1|).sum :=
      List.sum_nonneg fun y hy => by
        obtain ⟨J, -, rfl⟩ := List.mem_map.mp hy; exact abs_nonneg _
    have e : (⋃ J ∈ I :: L, uIoo J.1 J.2) = uIoo I.1 I.2 ∪ ⋃ J ∈ L, uIoo J.1 J.2 := by
      ext x; simp
    rw [e, List.map_cons, List.sum_cons, ENNReal.ofReal_add (abs_nonneg _) nn]
    refine (measure_union_le _ _).trans (add_le_add (le_of_eq ?_) ih)
    rw [uIoo, Real.volume_Ioo, max_sub_min_eq_abs]

/-- For fixed `M` the numbers in `(0,1)` with all digits at most `M` have measure zero. -/
lemma unit_null {M : ℕ} (hM : 1 ≤ M) :
    volume {x | Irrational x ∧ x ∈ Ioo (0:ℝ) 1 ∧ ∀ i, 1 ≤ i → a x i ≤ M} = 0 := by
  have b (k : ℕ) : volume {x | Irrational x ∧ x ∈ Ioo (0:ℝ) 1 ∧ ∀ i, 1 ≤ i → a x i ≤ M} ≤
      ENNReal.ofReal (((M:ℝ)/(M+1))^k) := by
    obtain ⟨L, c, l⟩ := finitely_many hM k
    refine (measure_mono (Subset.trans ?_ c)).trans
      ((volume_list L).trans (ENNReal.ofReal_le_ofReal l))
    exact fun x hx => ⟨hx.1, hx.2.1, fun i hi _ => hx.2.2 i hi⟩
  have z : Tendsto (fun k : ℕ => ENNReal.ofReal (((M:ℝ)/(M+1))^k)) atTop (𝓝 0) := by
    rw [← ENNReal.ofReal_zero]
    refine ENNReal.tendsto_ofReal (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) ?_)
    rw [div_lt_one (by positivity)]
    linarith
  exact le_antisymm (ge_of_tendsto' z b) bot_le

/-- A different `a_0` only moves the number by an integer. -/
lemma moved (x : ℝ) (m : ℤ) (k : ℕ) : a (x - m) (k+1) = a x (k+1) := by
  have : t (x - m) 1 = t x 1 := by
    simp only [t, Int.floor_sub_intCast]
    push_cast
    ring_nf
  unfold a
  rw [EverySequence.t_shift, EverySequence.t_shift x, this]

/-- Part (c). -/
theorem null : volume {x : ℝ | Irrational x ∧ ∃ B : ℤ, ∀ k, a x k ≤ B} = 0 := by
  let N (M : ℕ) := {x : ℝ | Irrational x ∧ x ∈ Ioo (0:ℝ) 1 ∧ ∀ i, 1 ≤ i → a x i ≤ (M+1:ℕ)}
  have cover : {x : ℝ | Irrational x ∧ ∃ B : ℤ, ∀ k, a x k ≤ B} ⊆
      ⋃ m : ℤ, ⋃ M : ℕ, (fun x => x - (m:ℝ)) ⁻¹' N M := by
    rintro x ⟨h, B, d⟩
    simp only [mem_iUnion, mem_preimage]
    have I : Irrational (x - (⌊x⌋:ℤ)) := h.sub_intCast _
    refine ⟨⌊x⌋, B.toNat, I, (unit_iff I).mpr ?_, fun i hi => ?_⟩
    · change ⌊x - (⌊x⌋:ℝ)⌋ = 0
      rw [Int.floor_sub_intCast, sub_self]
    · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hi
      rw [moved]
      have := d (j+1)
      push_cast
      omega
  refine measure_mono_null cover ?_
  rw [measure_iUnion_null_iff]
  intro m
  rw [measure_iUnion_null_iff]
  intro M
  simp only [sub_eq_add_neg]
  rw [measure_preimage_add_right]
  exact unit_null (by omega)

/-- nt.good-fractions.shares.proof. (a) The irrational numbers in `(0,1)` with the digits
`a_1 = s 1, …, a_k = s k` are those of the open interval between `p_k/q_k` and `t(1)`; those with
`a_{k+1} > M` are those of the smaller interval up to `t(M+1)`; and the quotient of the lengths.
(b) Finitely many intervals. (c) The numbers with bounded partial quotients. -/
theorem shares :
    (∀ (M : ℕ), 1 ≤ M → ∀ (s : ℕ → ℤ), s 0 = 0 → (∀ k, 1 ≤ s (k+1)) → ∀ k : ℕ,
      {x | Irrational x ∧ x ∈ Ioo (0:ℝ) 1 ∧ ∀ i, 1 ≤ i → i ≤ k → a x i = s i} =
        {x | Irrational x} ∩ uIoo (conv s k) (T s k 1) ∧
      {x | Irrational x ∧ x ∈ Ioo (0:ℝ) 1 ∧ (∀ i, 1 ≤ i → i ≤ k → a x i = s i) ∧
          M < a x (k+1)} =
        {x | Irrational x} ∩ uIoo (conv s k) (T s k (M+1)) ∧
      uIoo (conv s k) (T s k (M+1)) ⊆ uIoo (conv s k) (T s k 1) ∧
      |T s k (M+1) - conv s k| / |T s k 1 - conv s k| = (1 + beta s k) / (M + 1 + beta s k) ∧
      1 / (M+1:ℝ) ≤ (1 + beta s k) / (M + 1 + beta s k)) ∧
    (∀ (M : ℕ), 1 ≤ M → ∀ k : ℕ, ∃ L : List (ℝ × ℝ),
      {x | Irrational x ∧ x ∈ Ioo (0:ℝ) 1 ∧ ∀ i, 1 ≤ i → i ≤ k → a x i ≤ M} ⊆
        ⋃ I ∈ L, uIoo I.1 I.2 ∧
      (L.map fun I => |I.2 - I.1|).sum ≤ ((M:ℝ)/(M+1))^k) ∧
    volume {x : ℝ | Irrational x ∧ ∃ B : ℤ, ∀ k, a x k ≤ B} = 0 :=
  ⟨fun _ hM _ h0 hs k => share h0 hs k hM, fun _ hM k => finitely_many hM k, null⟩

end
end Arche.Lessons.Next.N5GoodFractions.Shares
