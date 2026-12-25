import Arche.Developments.SettlingDown.Claim1
import Arche.Developments.SettlingDown.Claim5
import Mathlib.Algebra.Order.Positive.Field
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.NumberTheory.Real.Irrational

set_option autoImplicit false

namespace Arche.Drills.Items.SettlingDown

/-!
Certificates for the drills of `library/drills/dev.top.filters.extend.settling-down.yaml`.
-/

open Set Arche.Developments.SettlingDown
open Arche.Lessons.First.W4Topology

/-! ### Is this a degree of closeness? -/

/-- `E` contains, for one `r > 0`, all pairs of real numbers with `|x - y| < r`. -/
def HasStrip (E : Set (ℝ × ℝ)) : Prop := ∃ r > 0, ∀ x y : ℝ, |x - y| < r → (x, y) ∈ E

/-- Drill `dev.top.filters.extend.settling-down/which-contain-a-strip`. The first, the fourth and the
fifth set are entourages of the line, the second and the third are not. The reasons of the
explanation are proved as well, and that `HasStrip` describes the entourages of the uniformity of the
line. -/
theorem which_contain_a_strip :
    (HasStrip {p | |p.1 - p.2| < 1 / 1000} ∧
      ¬ HasStrip {p | |p.1 - p.2| < 1 / (1 + p.1 ^ 2)} ∧
      ¬ HasStrip {p | |p.1 ^ 2 - p.2 ^ 2| < 1} ∧
      HasStrip {p | |Real.sin p.1 - Real.sin p.2| < 1 / 2} ∧
      HasStrip ({p | ¬ ∃ n : ℤ, p.1 - p.2 = n} ∪ {p | p.1 = p.2})) ∧
    (∀ x y : ℝ, |Real.sin x - Real.sin y| ≤ |x - y|) ∧
    (∀ x y : ℝ, |x - y| < 1 → (¬ ∃ n : ℤ, x - y = n) ∨ x = y) ∧
    -- far out the pairs of the second set are closer than any given `r`
    (∀ r > 0, ∃ M : ℝ, ∀ x ≥ M, ∀ y, |x - y| < 1 / (1 + x ^ 2) → |x - y| < r) ∧
    (∀ x r : ℝ, (x + r / 2) ^ 2 - x ^ 2 = r * x + r ^ 2 / 4) ∧
    (∀ E, HasStrip E ↔ E ∈ Claim2.lineUniformity.ent) := by
  have hsin : ∀ x y : ℝ, |Real.sin x - Real.sin y| ≤ |x - y| := fun x y =>
    Real.abs_sin_sub_sin_le x y
  have hint : ∀ x y : ℝ, |x - y| < 1 → (¬ ∃ n : ℤ, x - y = n) ∨ x = y := by
    intro x y h
    by_cases hn : ∃ n : ℤ, x - y = n
    · obtain ⟨n, hn⟩ := hn
      rw [hn] at h
      have : |n| < 1 := by exact_mod_cast h
      rw [Int.abs_lt_one_iff.1 this, Int.cast_zero] at hn
      exact .inr (sub_eq_zero.1 hn)
    · exact .inl hn
  have hfar : ∀ r > 0, ∀ x : ℝ, x ≥ max 1 (1 / r) → 1 / (1 + x ^ 2) < r := by
    intro r hr x hx
    have h1 : 1 ≤ x := (le_max_left _ _).trans hx
    have h2 : 1 / r ≤ x := (le_max_right _ _).trans hx
    rw [div_le_iff₀ hr] at h2
    rw [div_lt_iff₀ (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_left h1 (mul_pos hr (one_pos.trans_le h1)).le]
  refine ⟨⟨⟨1 / 1000, by norm_num, fun _ _ h => h⟩, ?_, ?_,
    ⟨1 / 2, by norm_num, fun x y h => (hsin x y).trans_lt h⟩, ⟨1, one_pos, hint⟩⟩, hsin, hint,
    fun r hr => ⟨_, fun x hx y h => h.trans (hfar r hr x hx)⟩, fun x r => by ring, fun E => ?_⟩
  · rintro ⟨r, hr, h⟩
    have h1 : |max 1 (1 / (r / 2)) - (max 1 (1 / (r / 2)) + r / 2)| = r / 2 := by
      rw [sub_add_cancel_left, abs_neg, abs_of_pos (half_pos hr)]
    have h2 := h (max 1 (1 / (r / 2))) (max 1 (1 / (r / 2)) + r / 2) (by rw [h1]; linarith)
    rw [mem_ofPred_eq, h1] at h2
    exact lt_asymm h2 (hfar _ (half_pos hr) _ le_rfl)
  · rintro ⟨r, hr, h⟩
    have h1 := h (1 / r + r / 2) (1 / r) (by
      rw [add_sub_cancel_left, abs_of_pos (half_pos hr)]
      linarith)
    have h2 : (1 / r + r / 2) ^ 2 - (1 / r) ^ 2 = 1 + (r / 2) ^ 2 := by
      field_simp
      ring
    rw [mem_ofPred_eq, h2] at h1
    nlinarith [(abs_lt.1 h1).2, sq_nonneg (r / 2)]
  · rw [Claim2.lineUniformity, Claim2.mem_ofDistance]
    exact exists_congr fun r => and_congr_right fun _ =>
      ⟨fun h p hp => h p.1 p.2 hp, fun h x y hxy => h (show (x, y) ∈ {p : ℝ × ℝ | _} from hxy)⟩

/-! ### Carry the measure along -/

/-- Drill `dev.top.filters.extend.settling-down/same-step`. In the group of the positive real numbers
with multiplication exactly 11 lies to 10, and exactly 330 to 300, as 110 lies to 100. In the real
numbers with addition these are 20 and 310. -/
theorem same_step :
    (∀ y : {x : ℝ // 0 < x},
      (⟨100, by norm_num⟩ : {x : ℝ // 0 < x})⁻¹ * ⟨110, by norm_num⟩ =
        (⟨10, by norm_num⟩ : {x : ℝ // 0 < x})⁻¹ * y ↔ (y : ℝ) = 11) ∧
    (∀ y : {x : ℝ // 0 < x},
      (⟨100, by norm_num⟩ : {x : ℝ // 0 < x})⁻¹ * ⟨110, by norm_num⟩ =
        (⟨300, by norm_num⟩ : {x : ℝ // 0 < x})⁻¹ * y ↔ (y : ℝ) = 330) ∧
    (∀ y : ℝ, -100 + 110 = -10 + y ↔ y = 20) ∧
    (∀ y : ℝ, -100 + 110 = -300 + y ↔ y = 310) ∧
    -- one multiplies by 1.1, or adds 10
    ((100 : ℝ)⁻¹ * 110 = 1.1 ∧ (-100 : ℝ) + 110 = 10) := by
  refine ⟨fun y => ?_, fun y => ?_, fun y => ?_, fun y => ?_, by norm_num, by norm_num⟩
  · rw [Subtype.ext_iff]
    change (100 : ℝ)⁻¹ * 110 = 10⁻¹ * (y : ℝ) ↔ _
    constructor <;> intro h <;> linarith
  · rw [Subtype.ext_iff]
    change (100 : ℝ)⁻¹ * 110 = 300⁻¹ * (y : ℝ) ↔ _
    constructor <;> intro h <;> linarith
  · constructor <;> intro h <;> linarith
  · constructor <;> intro h <;> linarith

/-! ### Does it settle down? -/

/-- Drill `dev.top.filters.extend.settling-down/final-remainders`. For each `k ≥ 1` the remainder of
`1! + … + n!` is the same for all `n ≥ k - 1` (and `n ≥ 1`). For `k = 3, 4, 6, 9` it is 0, 1, 3, 0,
from `s 2 = 3`, `s 3 = 9`, `s 2 = 3` and `s 5 = 153` on. -/
theorem final_remainders :
    let s : ℕ → ℤ := fun n => ∑ i ∈ Finset.Icc 1 n, (i.factorial : ℤ)
    (∀ k : ℕ, 1 ≤ k → ∃ r : ℤ, ∀ n ≥ k - 1, s n % k = r) ∧
    (∀ n ≥ 2, s n % 3 = 0) ∧ (∀ n ≥ 3, s n % 4 = 1) ∧ (∀ n ≥ 5, s n % 6 = 3) ∧
    (∀ n ≥ 8, s n % 9 = 0) ∧
    (s 2 = 3 ∧ s 3 = 9 ∧ s 5 = 153) ∧
    (∀ k n : ℕ, 1 ≤ k → k ≤ n → (k : ℤ) ∣ (n.factorial : ℤ)) ∧
    (∀ n ≥ 3, (6 : ℤ) ∣ (n.factorial : ℤ)) ∧ (∀ n ≥ 6, (9 : ℤ) ∣ (n.factorial : ℤ)) := by
  refine ⟨fun k hk => ⟨_, fun n hn => Claim1.final_remainder hk hn⟩, fun n hn => ?_, fun n hn => ?_,
    fun n hn => ?_, fun n hn => ?_, ⟨by decide +kernel, by decide +kernel,
      by decide +kernel⟩, fun k n => Claim1.dvd_fact, fun n hn => ?_, fun n hn => ?_⟩
  · exact (Claim1.final_remainder (k := 3) (by norm_num) hn).trans (by decide +kernel)
  · exact (Claim1.final_remainder (k := 4) (by norm_num) hn).trans (by decide +kernel)
  · exact (Claim1.final_remainder (k := 6) (by norm_num) hn).trans (by decide +kernel)
  · exact (Claim1.final_remainder (k := 9) (by norm_num) hn).trans (by decide +kernel)
  · exact Int.natCast_dvd_natCast.2 ((by decide : 6 ∣ Nat.factorial 3).trans
      (Nat.factorial_dvd_factorial hn))
  · exact Int.natCast_dvd_natCast.2 ((by decide : 9 ∣ Nat.factorial 6).trans
      (Nat.factorial_dvd_factorial hn))

/-- `f` is uniformly continuous on the line. -/
def UniformlyContinuous (f : ℝ → ℝ) : Prop :=
  ∀ ε > 0, ∃ δ > 0, ∀ x y, |x - y| < δ → |f x - f y| < ε

/-- If for each `δ > 0` the values at `x` and `x + δ/2` differ by more than 1 for some `x`, then `f`
is not uniformly continuous. -/
theorem not_uniform {f : ℝ → ℝ} (h : ∀ δ > 0, ∃ x, 1 < |f (x + δ / 2) - f x|) :
    ¬ UniformlyContinuous f := by
  intro hf
  obtain ⟨δ, hδ, hs⟩ := hf 1 one_pos
  obtain ⟨x, hx⟩ := h δ hδ
  exact lt_asymm hx (hs _ _ (by
    rw [add_sub_cancel_left, abs_of_pos (half_pos hδ)]
    linarith))

/-- For the square and the cube the values at `x` and `x + δ/2` differ by more than 1 for all large
`x`. -/
theorem far_out {δ : ℝ} (hδ : 0 < δ) : ∀ x ≥ max 1 (1 / δ),
    1 < |(x + δ / 2) ^ 2 - x ^ 2| ∧ 1 < |(x + δ / 2) ^ 3 - x ^ 3| := by
  intro x hx
  have h1 : 1 ≤ x := (le_max_left _ _).trans hx
  have h2 : 1 / δ ≤ x := (le_max_right _ _).trans hx
  rw [div_le_iff₀ hδ] at h2
  have h3 : 1 * (x * δ) ≤ x * (x * δ) := mul_le_mul_of_nonneg_right h1 (by linarith)
  have h4 := pow_pos hδ 2
  have h5 := pow_pos hδ 3
  have h6 : 0 < x * δ ^ 2 := by positivity
  constructor <;> refine lt_of_lt_of_le ?_ (le_abs_self _) <;> ring_nf <;> ring_nf at h3 <;> linarith

/-- Drill `dev.top.filters.extend.settling-down/which-are-uniform`. `2x + 1`, `sin x` and `|x|` are
uniformly continuous, with the `δ` of the explanation; `x²` and `x³` are not, though they are
continuous. -/
theorem which_are_uniform :
    (UniformlyContinuous (fun x => 2 * x + 1) ∧ ¬ UniformlyContinuous (fun x => x ^ 2) ∧
      UniformlyContinuous Real.sin ∧ UniformlyContinuous (fun x => |x|) ∧
      ¬ UniformlyContinuous (fun x => x ^ 3)) ∧
    (∀ ε > 0, ∀ x y : ℝ, |x - y| < ε / 2 → |2 * x + 1 - (2 * y + 1)| < ε) ∧
    (∀ ε > 0, ∀ x y : ℝ, |x - y| < ε → |Real.sin x - Real.sin y| < ε ∧ |(|x| - |y|)| < ε) ∧
    (∀ δ > 0, ∃ M : ℝ, ∀ x ≥ M,
      1 < |(x + δ / 2) ^ 2 - x ^ 2| ∧ 1 < |(x + δ / 2) ^ 3 - x ^ 3|) ∧
    (Continuous (fun x : ℝ => x ^ 2) ∧ Continuous (fun x : ℝ => x ^ 3)) := by
  have h1 : ∀ ε > 0, ∀ x y : ℝ, |x - y| < ε / 2 → |2 * x + 1 - (2 * y + 1)| < ε := by
    intro ε _ x y h
    rw [show 2 * x + 1 - (2 * y + 1) = 2 * (x - y) by ring, abs_mul, abs_two]
    linarith
  have h2 : ∀ ε > 0, ∀ x y : ℝ, |x - y| < ε →
      |Real.sin x - Real.sin y| < ε ∧ |(|x| - |y|)| < ε := fun ε _ x y h =>
    ⟨(Real.abs_sin_sub_sin_le x y).trans_lt h, (abs_abs_sub_abs_le_abs_sub x y).trans_lt h⟩
  exact ⟨⟨fun ε hε => ⟨ε / 2, half_pos hε, h1 ε hε⟩,
    not_uniform fun δ hδ => ⟨_, (far_out hδ _ le_rfl).1⟩,
    fun ε hε => ⟨ε, hε, fun x y h => (h2 ε hε x y h).1⟩,
    fun ε hε => ⟨ε, hε, fun x y h => (h2 ε hε x y h).2⟩,
    not_uniform fun δ hδ => ⟨_, (far_out hδ _ le_rfl).2⟩⟩, h1, h2,
    fun δ hδ => ⟨_, far_out hδ⟩, by fun_prop, by fun_prop⟩

/-- `a` is a Cauchy sequence of real numbers. -/
def IsCauchy (a : ℕ → ℝ) : Prop := ∀ ε > 0, ∃ N, ∀ m ≥ N, ∀ n ≥ N, |a m - a n| < ε

/-- `a` has the limit `x`. -/
def HasLimit (a : ℕ → ℝ) (x : ℝ) : Prop := ∀ ε > 0, ∃ N, ∀ n ≥ N, |a n - x| < ε

/-- Every Cauchy sequence in `S` has a limit in `S`. -/
def IsCompleteSet (S : Set ℝ) : Prop :=
  ∀ a : ℕ → ℝ, (∀ n, a n ∈ S) → IsCauchy a → ∃ x ∈ S, HasLimit a x

theorem hasLimit_iff (a : ℕ → ℝ) (x : ℝ) :
    HasLimit a x ↔ Filter.Tendsto a Filter.atTop (nhds x) := by
  simp only [HasLimit, Metric.tendsto_atTop, Real.dist_eq]

theorem isCauchy_iff (a : ℕ → ℝ) : IsCauchy a ↔ CauchySeq a := by
  simp only [IsCauchy, Metric.cauchySeq_iff, Real.dist_eq]

/-- A set of real numbers is complete if and only if it is closed. -/
theorem complete_iff_closed (S : Set ℝ) : IsCompleteSet S ↔ IsClosed S := by
  constructor
  · intro h
    refine isClosed_of_closure_subset fun x hx => ?_
    obtain ⟨a, ha, hax⟩ := mem_closure_iff_seq_limit.1 hx
    obtain ⟨y, hy, hay⟩ := h a ha ((isCauchy_iff a).2 hax.cauchySeq)
    rwa [tendsto_nhds_unique hax ((hasLimit_iff a y).1 hay)]
  · intro h a ha hc
    obtain ⟨x, hx⟩ := cauchySeq_tendsto_of_complete ((isCauchy_iff a).1 hc)
    exact ⟨x, h.mem_of_tendsto hx (Filter.Eventually.of_forall ha), (hasLimit_iff a x).2 hx⟩

/-- Drill `dev.top.filters.extend.settling-down/which-are-complete`. The line, the integers, and the
set of `0` and all `1/n` are complete; the interval and the set of the rational numbers are not. -/
theorem which_are_complete :
    (IsCompleteSet univ ∧ ¬ IsCompleteSet {t | 0 < t ∧ t < 1} ∧
      IsCompleteSet {t | ∃ n : ℤ, t = n} ∧ ¬ IsCompleteSet {t | ∃ q : ℚ, t = q} ∧
      IsCompleteSet ({0} ∪ {t | ∃ n : ℕ, 1 ≤ n ∧ t = 1 / n})) ∧
    (∀ S, IsCompleteSet S ↔ IsClosed S) ∧
    -- `1/2, 1/3, 1/4, …` lies in the interval and settles down at 0
    ((∀ n : ℕ, 0 < 1 / ((n : ℝ) + 2) ∧ 1 / ((n : ℝ) + 2) < 1) ∧
      HasLimit (fun n => 1 / ((n : ℝ) + 2)) 0) ∧
    -- some sequence of rational numbers has the limit `√2`, which is not rational
    ((∃ a : ℕ → ℚ, HasLimit (fun n => a n) √2) ∧ ¬ ∃ q : ℚ, √2 = q) ∧
    -- a Cauchy sequence of integers is constant from some place on
    (∀ a : ℕ → ℤ, IsCauchy (fun n => a n) → ∃ N, ∀ n ≥ N, a n = a N) := by
  have hlim : HasLimit (fun n => 1 / ((n : ℝ) + 2)) 0 := by
    intro ε hε
    obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
    refine ⟨N, fun n hn => ?_⟩
    rw [sub_zero, abs_of_pos (by positivity)]
    have : (N : ℝ) ≤ n := by exact_mod_cast hn
    exact (one_div_le_one_div_of_le (by positivity) (by linarith)).trans_lt hN
  have hin : ∀ n : ℕ, 0 < 1 / ((n : ℝ) + 2) ∧ 1 / ((n : ℝ) + 2) < 1 := fun n =>
    ⟨by positivity, by
      rw [div_lt_one (by positivity)]
      linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]⟩
  have hirr : ¬ ∃ q : ℚ, √2 = q := fun ⟨q, hq⟩ => irrational_sqrt_two ⟨q, hq.symm⟩
  have hrat : ∃ a : ℕ → ℚ, HasLimit (fun n => a n) √2 := by
    obtain ⟨a, ha, hax⟩ := mem_closure_iff_seq_limit.1 (Rat.denseRange_cast (𝕜 := ℝ) √2)
    choose b hb using ha
    exact ⟨b, (hasLimit_iff _ _).2 (by simpa only [hb] using hax)⟩
  have hintc : ∀ a : ℕ → ℤ, IsCauchy (fun n => a n) → ∃ N, ∀ n ≥ N, a n = a N := by
    intro a ha
    obtain ⟨N, hN⟩ := ha 1 one_pos
    refine ⟨N, fun n hn => ?_⟩
    have h : |a n - a N| < 1 := by
      have := hN n hn N le_rfl
      simp only at this
      exact_mod_cast this
    exact sub_eq_zero.1 (Int.abs_lt_one_iff.1 h)
  have uniq : ∀ {a : ℕ → ℝ} {x y : ℝ}, HasLimit a x → HasLimit a y → x = y := fun h h' =>
    tendsto_nhds_unique ((hasLimit_iff _ _).1 h) ((hasLimit_iff _ _).1 h')
  have cauchy : ∀ {a : ℕ → ℝ} {x : ℝ}, HasLimit a x → IsCauchy a := fun h =>
    (isCauchy_iff _).2 ((hasLimit_iff _ _).1 h).cauchySeq
  refine ⟨⟨(complete_iff_closed _).2 isClosed_univ, fun h => ?_, fun a ha hc => ?_, fun h => ?_,
    (complete_iff_closed _).2 ?_⟩, complete_iff_closed, ⟨hin, hlim⟩, ⟨hrat, hirr⟩, hintc⟩
  · obtain ⟨x, hx, hax⟩ := h _ hin (cauchy hlim)
    exact absurd hx.1 (by rw [uniq hax hlim]; exact lt_irrefl _)
  · choose b hb using ha
    obtain rfl : a = fun n => (b n : ℝ) := funext hb
    obtain ⟨N, hN⟩ := hintc b hc
    exact ⟨b N, ⟨_, rfl⟩, fun ε hε => ⟨N, fun n hn => by simpa [hN n hn] using hε⟩⟩
  · obtain ⟨a, ha⟩ := hrat
    obtain ⟨x, hx, hax⟩ := h _ (fun n => ⟨a n, rfl⟩) (cauchy ha)
    exact hirr (uniq hax ha ▸ hx)
  · have h1 : ({0} ∪ {t | ∃ n : ℕ, 1 ≤ n ∧ t = 1 / n} : Set ℝ) =
        insert 0 (range fun n : ℕ => 1 / ((n : ℝ) + 1)) := by
      ext t
      constructor
      · rintro (h | ⟨n, hn, rfl⟩)
        · exact .inl h
        · refine .inr ⟨n - 1, ?_⟩
          simp only
          rw [Nat.cast_sub hn, Nat.cast_one, sub_add_cancel]
      · rintro (h | ⟨n, rfl⟩)
        · exact .inl h
        · exact .inr ⟨n + 1, by omega, by push_cast; rfl⟩
    rw [h1]
    exact (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).isCompact_insert_range.isClosed

end Arche.Drills.Items.SettlingDown
