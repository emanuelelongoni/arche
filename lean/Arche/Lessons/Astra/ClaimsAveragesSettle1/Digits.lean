import Mathlib

namespace Arche.Lessons.Astra.ClaimsAveragesSettle1.Digits

open Real Filter Topology

def bit (i : ℕ) : Fin 2 := if i + 1 < 2*4^(Nat.log 4 (i+1)) then 1 else 0

theorem blocks (k i : ℕ) :
    (4^k ≤ i+1 → i+1 < 2*4^k → bit i = 1) ∧
    (2*4^k ≤ i+1 → i+1 < 4^(k+1) → bit i = 0) := by
  have aux (hl : 4^k ≤ i+1) (hu : i+1 < 4^(k+1)) :
      bit i = if i+1 < 2*4^k then 1 else 0 := by
    rw [bit, Nat.log_eq_of_pow_le_of_lt_pow hl hu]
  rw [pow_succ] at *
  constructor
  · intro hl hu; rw [aux hl (by omega), ite_eq_left hu]
  · intro hl hu; rw [aux (by omega) hu, ite_eq_right (by omega)]

private lemma large (n : ℕ) : ∃ k : ℕ, n+1 < 4^k :=
  ⟨_, Nat.lt_pow_succ_log_self (by decide : 1 < 4) (n+1)⟩

private lemma tail (n : ℕ) : ofDigits (fun i => bit (i+n)) < 1 := by
  obtain ⟨k,hk⟩ := large n
  let j := 2*4^k-1-n
  have hz : bit (j+n) = 0 := by
    apply (blocks k _).2
    · unfold j; omega
    · rw [pow_succ]; unfold j; omega
  rw [← ofDigits_const_last_eq_one 1, ofDigits, ofDigits]
  refine Summable.tsum_lt_tsum (i := j) ?_ ?_ summable_ofDigitsTerm summable_ofDigitsTerm
  · intro i
    simp only [ofDigitsTerm, Fin.val_last]
    gcongr
    exact Nat.le_of_lt_succ (bit (i+n)).isLt
  · simp [ofDigitsTerm, hz]

private def word : ℕ → ℕ
  | 0 => 0
  | n+1 => 2 * word n + (bit n).val

noncomputable def number := ofDigits bit

private lemma scaled (n : ℕ) :
    (2:ℝ)^n * ∑ i ∈ Finset.range n, ofDigitsTerm bit i = word n := by
  induction n with
  | zero => simp [word]
  | succ n ih =>
    rw [Finset.sum_range_succ, mul_add, pow_succ', mul_assoc, ih, word, ofDigitsTerm]
    push_cast
    field_simp
    ring

theorem binary : digits number 2 = bit := by
  have fl (n : ℕ) : ⌊number * (2:ℝ)^n⌋₊ = word n := by
    rw [number, ofDigits_eq_sum_add_ofDigits bit n, mul_comm, mul_add]
    norm_num only [Nat.cast_ofNat]
    rw [scaled, ← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul, Nat.floor_eq_iff]
    exact ⟨le_add_of_nonneg_right (ofDigits_nonneg _), add_lt_add_right (tail n) _⟩
    exact add_nonneg (Nat.cast_nonneg _) (ofDigits_nonneg _)
  funext i
  apply Fin.ext
  simp only [digits, Fin.val_ofNat, Nat.cast_ofNat, fl, word]
  omega

def ones (n : ℕ) := ∑ i ∈ Finset.range n, (bit i).val

private lemma increment {a b d : ℕ} (h : a ≤ b)
    (hd : ∀ i, a ≤ i → i < b → (bit i).val = d) :
    ones b = ones a + (b-a)*d := by
  unfold ones
  rw [← Finset.sum_range_add_sum_Ico _ h]
  have eq := Finset.sum_congr (s₁ := Finset.Ico a b) rfl
    (f := fun i => (bit i).val) (g := fun _ => d)
    (fun i hi => hd i (Finset.mem_Ico.mp hi).1 (Finset.mem_Ico.mp hi).2)
  rw [eq, Finset.sum_const, Nat.card_Ico, smul_eq_mul]

private lemma low (k : ℕ) : 3*ones (4^k-1) = 4^k-1 := by
  induction k with
  | zero => simp [ones]
  | succ k ih =>
    have hp : 0 < 4^k := by positivity
    have h₁ := increment (a := 4^k-1) (b := 2*4^k-1) (d := 1) (by omega)
      (fun i hi hj => by rw [(blocks k i).1 (by omega) (by omega)]; rfl)
    have h₂ := increment (a := 2*4^k-1) (b := 4^(k+1)-1) (d := 0) (by rw [pow_succ]; omega)
      (fun i hi hj => by rw [(blocks k i).2 (by omega) (by omega)]; rfl)
    rw [pow_succ] at h₂ ⊢
    omega

private lemma high (k : ℕ) : 3*ones (2*4^k-1) = 2*(2*4^k-1)+1 := by
  have hp : 0 < 4^k := by positivity
  have h₁ := increment (a := 4^k-1) (b := 2*4^k-1) (d := 1) (by omega)
    (fun i hi hj => by rw [(blocks k i).1 (by omega) (by omega)]; rfl)
  have := low k
  omega

private lemma bounds (n : ℕ) : n ≤ 3*ones n ∧ 3*ones n ≤ 2*n+1 := by
  let k := Nat.log 4 (n+1)
  have hl : 4^k ≤ n+1 := Nat.pow_log_le_self 4 (by omega)
  have hu : n+1 < 4^(k+1) := Nat.lt_pow_succ_log_self (by decide) _
  have hp : 0 < 4^k := by positivity
  by_cases h : n+1 ≤ 2*4^k
  · have := low k
    rw [increment (a := 4^k-1) (b := n) (d := 1) (by omega)
      (fun i hi hj => by rw [(blocks k i).1 (by omega) (by omega)]; rfl)]
    omega
  · have := high k
    rw [increment (a := 2*4^k-1) (b := n) (d := 0) (by omega)
      (fun i hi hj => by rw [(blocks k i).2 (by omega) (by omega)]; rfl)]
    rw [pow_succ] at hu
    omega

noncomputable def share (n : ℕ) : ℝ := (∑ i ∈ Finset.range n, (digits number 2 i).val : ℕ) / (n : ℝ)

private lemma ratio (n : ℕ) : share n = (ones n : ℝ) / (n : ℝ) := by
  rw [share, binary, ones]

private lemma bot : ∃ᶠ n in atTop, share n ≤ 1/3 := by
  apply frequently_atTop.mpr
  intro i
  obtain ⟨k,hk⟩ := large i
  refine ⟨4^k-1, by omega, ?_⟩
  have ha : 0 < ((4^k-1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < 4^k-1)
  rw [ratio, div_le_div_iff₀ ha (by norm_num)]
  have he : 3*(ones (4^k-1) : ℝ) = ((4^k-1 : ℕ) : ℝ) := by exact_mod_cast low k
  linarith

private lemma top : ∃ᶠ n in atTop, 2/3 ≤ share n := by
  apply frequently_atTop.mpr
  intro i
  obtain ⟨k,hk⟩ := large i
  refine ⟨2*4^k-1, by omega, ?_⟩
  have ha : 0 < ((2*4^k-1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < 2*4^k-1)
  rw [ratio, div_le_div_iff₀ (by norm_num) ha]
  have he : 3*(ones (2*4^k-1) : ℝ) = 2*((2*4^k-1 : ℕ) : ℝ)+1 := by exact_mod_cast high k
  linarith

theorem certificate :
    digits number 2 = bit ∧ liminf share atTop = 1/3 ∧ limsup share atTop = 2/3 ∧
      ¬ ∃ a : ℝ, Tendsto share atTop (𝓝 a) := by
  have hl : ∀ᶠ n in atTop, 1/3 ≤ share n := by
    filter_upwards [eventually_gt_atTop 0] with n hn
    rw [ratio, div_le_div_iff₀ (by norm_num) (by positivity)]
    have he : (n : ℝ) ≤ 3 * (ones n : ℝ) := by exact_mod_cast (bounds n).1
    linarith
  let u (n : ℕ) : ℝ := 2/3 + (1/(n : ℝ))/3
  have hu : Tendsto u atTop (𝓝 (2/3)) := by
    simpa [u] using (tendsto_one_div_atTop_nhds_zero_nat.div_const 3).const_add (2/3 : ℝ)
  have hb : ∀ᶠ n in atTop, share n ≤ u n := by
    filter_upwards [eventually_gt_atTop 0] with n hn
    rw [ratio]
    have he : 3*(ones n : ℝ) ≤ 2*(n : ℝ)+1 := by exact_mod_cast (bounds n).2
    unfold u
    field_simp
    linarith
  have lb : IsBoundedUnder (· ≥ ·) atTop share := ⟨1/3, hl⟩
  have ub : IsBoundedUnder (· ≤ ·) atTop share := by
    refine ⟨1, ?_⟩
    change ∀ᶠ n in atTop, share n ≤ 1
    filter_upwards [hb, hu.eventually (gt_mem_nhds (by norm_num : (2:ℝ)/3 < 1))] with n hn he
    exact hn.trans he.le
  have lo : liminf share atTop = 1/3 :=
    le_antisymm (liminf_le_of_frequently_le bot lb) (le_liminf_of_le ub.isCoboundedUnder_ge hl)
  have hi : limsup share atTop = 2/3 :=
    le_antisymm ((limsup_le_limsup hb lb.isCoboundedUnder_le hu.isBoundedUnder_le).trans_eq
      hu.limsup_eq) (le_limsup_of_frequently_le top ub)
  refine ⟨binary, lo, hi, ?_⟩
  rintro ⟨a,ha⟩
  rw [ha.liminf_eq] at lo
  rw [ha.limsup_eq] at hi
  linarith

end Arche.Lessons.Astra.ClaimsAveragesSettle1.Digits
