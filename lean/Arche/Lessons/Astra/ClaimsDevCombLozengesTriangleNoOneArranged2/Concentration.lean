import Mathlib

namespace Arche.Lessons.Astra.ClaimsDevCombLozengesTriangleNoOneArranged2.Concentration

open Filter
open scoped Topology

noncomputable section

def avg {Ω : Type} (f : Ω → ℝ) : ℝ := (∑ᶠ z, f z) / Nat.card Ω

def lines (W : Finset (ℕ × ℤ)) := W.image Prod.fst

def line (W : Finset (ℕ × ℤ)) (t : ℕ) := W.filter fun p => p.1 = t

def count {Ω : Type} (W : Finset (ℕ × ℤ)) (Y : (ℕ × ℤ) → Ω → ℝ) (z : Ω) : ℝ :=
  ∑ p ∈ W, Y p z

def var {Ω : Type} (f : Ω → ℝ) := avg fun z => (f z - avg f) ^ 2

def typical (Ω : ℕ → Type) (W : ℕ → Finset (ℕ × ℤ))
    (Y : (n : ℕ) → (ℕ × ℤ) → Ω n → ℝ) (r : ℝ) :=
  ∀ ε : ℝ, 0 < ε → Tendsto (fun n => avg fun z =>
    if ε ≤ |count (W n) (Y n) z / (W n).card - r| then (1 : ℝ) else 0) atTop (𝓝 0)

section FiniteAverage

variable {Ω : Type} [Finite Ω]

theorem avg_nonneg {f : Ω → ℝ} (hf : ∀ z, 0 ≤ f z) : 0 ≤ avg f := by
  let _ := Fintype.ofFinite Ω
  rw [avg, finsum_eq_sum_of_fintype]
  exact div_nonneg (Finset.sum_nonneg fun z _ => hf z) (by positivity)

theorem avg_mono {f g : Ω → ℝ} (h : ∀ z, f z ≤ g z) : avg f ≤ avg g := by
  let _ := Fintype.ofFinite Ω
  simp only [avg, finsum_eq_sum_of_fintype]
  exact div_le_div_of_nonneg_right (Finset.sum_le_sum fun z _ => h z) (by positivity)

theorem avg_const [Nonempty Ω] (c : ℝ) : avg (fun _ : Ω => c) = c := by
  let _ := Fintype.ofFinite Ω
  have hn : (Fintype.card Ω : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  simp [avg, finsum_eq_sum_of_fintype, Nat.card_eq_fintype_card, mul_div_cancel_left₀ _ hn]

theorem avg_sub (f g : Ω → ℝ) : avg (fun z => f z - g z) = avg f - avg g := by
  let _ := Fintype.ofFinite Ω
  simp only [avg, finsum_eq_sum_of_fintype, Finset.sum_sub_distrib, sub_div]

theorem avg_const_sub [Nonempty Ω] (c : ℝ) (f : Ω → ℝ) :
    avg (fun z => c - f z) = c - avg f := by
  rw [avg_sub (fun _ => c) f, avg_const]

theorem avg_mul (c : ℝ) (f : Ω → ℝ) : avg (fun z => c * f z) = c * avg f := by
  let _ := Fintype.ofFinite Ω
  simp only [avg, finsum_eq_sum_of_fintype, ← Finset.mul_sum, mul_div_assoc]

theorem avg_div (f : Ω → ℝ) (c : ℝ) : avg (fun z => f z / c) = avg f / c := by
  let _ := Fintype.ofFinite Ω
  simp only [avg, finsum_eq_sum_of_fintype, ← Finset.sum_div]
  exact div_right_comm _ _ _

theorem avg_sum {ι : Type} (s : Finset ι) (f : ι → Ω → ℝ) :
    avg (fun z => ∑ i ∈ s, f i z) = ∑ i ∈ s, avg (f i) := by
  let _ := Fintype.ofFinite Ω
  simp only [avg, finsum_eq_sum_of_fintype, ← Finset.sum_div]
  rw [Finset.sum_comm]

theorem var_const_sub [Nonempty Ω] (c : ℝ) (f : Ω → ℝ) :
    var (fun z => c - f z) = var f := by
  rw [var, var, avg_const_sub]
  congr 1
  funext z
  ring

theorem var_div (f : Ω → ℝ) (c : ℝ) :
    var (fun z => f z / c) = var f / c ^ 2 := by
  rw [var, var, avg_div f c, ← avg_div _ (c ^ 2)]
  simp only [← sub_div, div_pow]

/-- No independence between the summands is required. -/
theorem var_sum {ι : Type} (s : Finset ι) (f : ι → Ω → ℝ) :
    var (fun z => ∑ i ∈ s, f i z) ≤ (s.card : ℝ) * ∑ i ∈ s, var (f i) := by
  simp only [var, avg_sum s f, ← Finset.sum_sub_distrib]
  rw [← avg_sum s (fun i z => (f i z - avg (f i)) ^ 2), ← avg_mul]
  exact avg_mono fun _ => sq_sum_le_card_mul_sum_sq

end FiniteAverage

variable {Ω : Type} {W : Finset (ℕ × ℤ)} {Y : (ℕ × ℤ) → Ω → ℝ}

theorem count_lines (W : Finset (ℕ × ℤ)) (Y : (ℕ × ℤ) → Ω → ℝ) (z : Ω) :
    ∑ t ∈ lines W, count (line W t) Y z = count W Y z :=
  Finset.sum_fiberwise_of_maps_to (s := W) (t := lines W)
    (fun _ => Finset.mem_image_of_mem Prod.fst) (fun p => Y p z)

theorem card_lines (W : Finset (ℕ × ℤ)) :
    ∑ t ∈ lines W, (line W t).card = W.card :=
  (Finset.card_eq_sum_card_fiberwise (s := W) (t := lines W)
    (f := Prod.fst) (fun _ => Finset.mem_image_of_mem Prod.fst)).symm

theorem var_count [Finite Ω] (hv : ∀ t ∈ lines W, var (count (line W t) Y) ≤ (line W t).card) :
    var (count W Y) ≤ ((lines W).card : ℝ) * W.card := by
  have he : count W Y = fun z => ∑ t ∈ lines W, count (line W t) Y z :=
    funext fun z => (count_lines W Y z).symm
  rw [he]
  refine (var_sum (lines W) (fun t => count (line W t) Y)).trans ?_
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  refine (Finset.sum_le_sum hv).trans_eq ?_
  exact_mod_cast card_lines W

theorem avg_count [Finite Ω] (W : Finset (ℕ × ℤ)) (Y : (ℕ × ℤ) → Ω → ℝ) :
    avg (count W Y) = ∑ p ∈ W, avg (Y p) := avg_sum W Y

private theorem mean_error [Finite Ω] {r δ : ℝ} (hw : W.Nonempty)
    (hm : ∀ p ∈ W, |avg (Y p) - r| < δ) :
    |avg (fun z => count W Y z / W.card) - r| < δ := by
  have hwn : (0 : ℝ) < W.card := by exact_mod_cast hw.card_pos
  rw [avg_div, avg_count]
  have hs : ∑ p ∈ W, (avg (Y p) - r) = (∑ p ∈ W, avg (Y p)) - W.card * r := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
  rw [div_sub' hwn.ne', ← hs, abs_div, abs_of_pos hwn, div_lt_iff₀ hwn]
  refine (Finset.abs_sum_le_sum_abs _ _).trans_lt ?_
  simpa [mul_comm δ] using (Finset.sum_lt_sum_of_nonempty hw hm)

private theorem portion_bounds (hw : W.Nonempty)
    (hy : ∀ p ∈ W, ∀ z, Y p z ∈ Set.Icc (0 : ℝ) 1) (z : Ω) :
    count W Y z / W.card ∈ Set.Icc (0 : ℝ) 1 := by
  have hwn : (0 : ℝ) < W.card := by exact_mod_cast hw.card_pos
  refine ⟨div_nonneg (Finset.sum_nonneg fun p hp => (hy p hp z).1) hwn.le,
    (div_le_one hwn).mpr ?_⟩
  simpa [count] using Finset.sum_le_sum (s := W) (fun p hp => (hy p hp z).2)

/-- At limit zero or one the absolute error has mean equal to the absolute
error of the mean. Markov's inequality then suffices for arbitrary windows. -/
private theorem endpoint [Finite Ω] [Nonempty Ω] (f : Ω → ℝ) {r ε : ℝ}
    (hr : r = 0 ∨ r = 1) (hf : ∀ z, f z ∈ Set.Icc (0 : ℝ) 1) :
    ε * avg (fun z => if ε ≤ |f z - r| then (1 : ℝ) else 0) ≤ |avg f - r| := by
  have he : avg (fun z => |f z - r|) = |avg f - r| := by
    rcases hr with rfl | rfl
    · simp only [sub_zero, abs_of_nonneg (avg_nonneg fun z => (hf z).1),
        abs_of_nonneg (hf _).1]
    · have h : avg f ≤ 1 := by
        simpa [avg_const] using avg_mono (f := f) (g := fun _ => 1) (fun z => (hf z).2)
      simp only [abs_sub_comm (f _) 1, abs_sub_comm (avg f) 1,
        abs_of_nonneg (sub_nonneg.mpr (hf _).2), abs_of_nonneg (sub_nonneg.mpr h)]
      exact avg_const_sub 1 f
  rw [← he, ← avg_mul]
  apply avg_mono
  intro z
  split
  · simpa only [mul_one]
  · rw [mul_zero]
    exact abs_nonneg _

private theorem chebyshev [Finite Ω] (f : Ω → ℝ) {r ε : ℝ} (he : 0 < ε)
    (hm : |avg f - r| < ε / 2) :
    (ε / 2) ^ 2 * avg (fun z => if ε ≤ |f z - r| then (1 : ℝ) else 0) ≤ var f := by
  rw [← avg_mul, var]
  apply avg_mono
  intro z
  split
  · rename_i h
    rw [mul_one, sq_le_sq, abs_of_pos (half_pos he)]
    linarith [abs_sub_le (f z) (avg f) r]
  · rw [mul_zero]
    exact sq_nonneg _

private theorem portion_variance [Finite Ω] (hw : W.Nonempty)
    (hv : ∀ t ∈ lines W, var (count (line W t) Y) ≤ (line W t).card) :
    var (fun z => count W Y z / W.card) ≤ ((lines W).card : ℝ) / W.card := by
  have hwn : (0 : ℝ) < W.card := by exact_mod_cast hw.card_pos
  rw [var_div]
  refine (div_le_div_of_nonneg_right (var_count hv) (sq_nonneg _)).trans_eq ?_
  field_simp

/-- Uniform convergence of the single-cell means implies concentration in
the frozen cases. In the mixed case we additionally bound the variance on
each line and require the number of lines to be negligible relative to the
window size. All assumptions concern sufficiently large sizes only. -/
theorem concentrate (Ω : ℕ → Type) (W : ℕ → Finset (ℕ × ℤ))
    (Y : (n : ℕ) → (ℕ × ℤ) → Ω n → ℝ) (r : ℝ)
    (hW : ∀ᶠ n in atTop, Finite (Ω n) ∧ Nonempty (Ω n) ∧ (W n).Nonempty)
    (hY : ∀ᶠ n in atTop, ∀ p ∈ W n, ∀ z, Y n p z ∈ Set.Icc (0 : ℝ) 1)
    (hm : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ p ∈ W n, |avg (Y n p) - r| < ε)
    (hr : r = 0 ∨ r = 1 ∨
      (Tendsto (fun n => ((lines (W n)).card : ℝ) / (W n).card) atTop (𝓝 0) ∧
        ∀ᶠ n in atTop, ∀ t ∈ lines (W n),
          var (count (line (W n) t) (Y n)) ≤ (line (W n) t).card)) :
    typical Ω W Y r := by
  intro ε he
  apply tendsto_order.mpr
  constructor
  · intro δ hd
    filter_upwards [hW] with n h
    obtain ⟨hΩ, -, -⟩ := h
    refine hd.trans_le (avg_nonneg fun z => ?_)
    split <;> norm_num
  · intro δ hd
    rcases or_assoc.mpr hr with hf | ⟨hl, hv⟩
    · filter_upwards [hW, hY, hm (ε * δ) (mul_pos he hd)] with n h hy hmean
      obtain ⟨hΩ, hne, hw⟩ := h
      have hb := endpoint (ε := ε) _ hf (portion_bounds hw hy)
      exact lt_of_mul_lt_mul_left (hb.trans_lt (mean_error hw hmean)) he.le
    · have hp : 0 < (ε / 2) ^ 2 := by positivity
      filter_upwards [hW, hm (ε / 2) (half_pos he), hv,
        hl.eventually_lt_const (mul_pos hp hd)] with n h hmean hvar hsize
      obtain ⟨hΩ, -, hw⟩ := h
      have hb := chebyshev _ he (mean_error hw hmean)
      exact lt_of_mul_lt_mul_left
        ((hb.trans (portion_variance hw hvar)).trans_lt hsize) hp.le

end

end Arche.Lessons.Astra.ClaimsDevCombLozengesTriangleNoOneArranged2.Concentration
