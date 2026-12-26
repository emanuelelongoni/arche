import Arche.Lessons.MeasureTheory.Generator
import Arche.Lessons.Next.N14Return.Criterion

/-!
Boole's map `x ↦ x - 1/x`: it preserves length, every orbit comes to `[-1,1]`, the mean return
time to `[-1,1]` is infinite, and still almost every point of every Borel set returns.
-/

open MeasureTheory Set
open scoped ENNReal

noncomputable section
namespace Arche.Lessons.Next.N14Return.Boole

open Window (r r_eq r_fin r_top)

/-- Boole's map. -/
def T (x : ℝ) : ℝ := if x = 0 then 0 else x - 1 / x

/-- The window `[-1,1]`. -/
def A : Set ℝ := Icc (-1) 1

lemma T_of {x : ℝ} (h : x ≠ 0) : T x = x - 1 / x := ite_eq_right h

lemma T_eq (x : ℝ) : T x = x - x⁻¹ := by
  by_cases h : x = 0
  · simp [T, h]
  · rw [T_of h, one_div]

lemma T_meas : Measurable T := by
  rw [show T = fun x => x - x⁻¹ from funext T_eq]
  fun_prop

lemma mem_A {x : ℝ} : x ∈ A ↔ |x| ≤ 1 := abs_le.symm

/-! ### Step 1: length is preserved -/

/-- The positive root of `T(y) = c`. -/
def p (c : ℝ) : ℝ := (c + √(c ^ 2 + 4)) / 2

/-- The negative root of `T(y) = c`. -/
def q (c : ℝ) : ℝ := (c - √(c ^ 2 + 4)) / 2

lemma abs_lt_root (c : ℝ) : |c| < √(c ^ 2 + 4) := by
  rw [← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_lt_sqrt (sq_nonneg c) (by linarith)

lemma p_pos (c : ℝ) : 0 < p c := by
  have := abs_lt.1 (abs_lt_root c)
  unfold p; linarith

lemma q_neg (c : ℝ) : q c < 0 := by
  have := abs_lt.1 (abs_lt_root c)
  unfold q; linarith

lemma sum_roots (c : ℝ) : q c + p c = c := by unfold p q; ring

/-- For `y ≠ 0` the equation `T(y) = c` is `y² - cy - 1 = 0`, with the roots `q(c)` and `p(c)`. -/
lemma roots {y c : ℝ} (hy : y ≠ 0) : T y = c ↔ y = q c ∨ y = p c := by
  have one : T y = c ↔ y ^ 2 - c * y - 1 = 0 := by
    rw [T_of hy]; field_simp
    exact ⟨fun h => by linarith, fun h => by linarith⟩
  have two : y ^ 2 - c * y - 1 = (y - q c) * (y - p c) := by
    have s := Real.sq_sqrt (show 0 ≤ c ^ 2 + 4 by positivity)
    unfold p q; linear_combination s / 4
  rw [one, two, mul_eq_zero, sub_eq_zero, sub_eq_zero]

lemma root_deriv (c : ℝ) :
    HasDerivAt (fun c => √(c ^ 2 + 4)) (c / √(c ^ 2 + 4)) c := by
  convert (((hasDerivAt_pow 2 c).add_const 4).sqrt (by positivity)) using 1
  field_simp
  norm_num
  ring

lemma quot_lt (c : ℝ) : |c / √(c ^ 2 + 4)| < 1 := by
  have h := abs_lt_root c
  have pos : 0 < √(c ^ 2 + 4) := (abs_nonneg c).trans_lt h
  rwa [abs_div, abs_of_pos pos, div_lt_one pos]

/-- The derivative `(1 + c/√(c²+4))/2` is positive. -/
lemma p_mono : StrictMono p := by
  refine strictMono_of_deriv_pos fun c => ?_
  have d : HasDerivAt p ((1 + c / √(c ^ 2 + 4)) / 2) c :=
    ((hasDerivAt_id c).add (root_deriv c)).div_const 2
  rw [d.deriv]
  have := abs_lt.1 (quot_lt c)
  linarith

/-- The derivative `(1 - c/√(c²+4))/2` is positive. -/
lemma q_mono : StrictMono q := by
  refine strictMono_of_deriv_pos fun c => ?_
  have d : HasDerivAt q ((1 - c / √(c ^ 2 + 4)) / 2) c :=
    ((hasDerivAt_id c).sub (root_deriv c)).div_const 2
  rw [d.deriv]
  have := abs_lt.1 (quot_lt c)
  linarith

/-- Up to the point `0` the preimage of `[a,b]` is the union of two intervals. -/
lemma pre (a b : ℝ) :
    T ⁻¹' Icc a b \ {0} = Icc (q a) (q b) ∪ Icc (p a) (p b) := by
  ext y
  rcases lt_trichotomy y 0 with h | rfl | h
  · have e : y = q (T y) := ((roots h.ne).1 rfl).resolve_right fun k => by
      have := p_pos (T y); linarith
    have no : ¬y ∈ Icc (p a) (p b) := fun k => by have := p_pos a; linarith [k.1]
    have : y ∈ Icc (q a) (q b) ↔ T y ∈ Icc a b := by
      conv_lhs => rw [e]
      exact and_congr q_mono.le_iff_le q_mono.le_iff_le
    simp only [mem_sdiff, mem_preimage, mem_singleton_iff, h.ne, not_false_eq_true, and_true,
      mem_union, no, or_false, this]
  · have n1 := q_neg b
    have n2 := p_pos a
    simp [n1, n2]
  · have e : y = p (T y) := ((roots h.ne').1 rfl).resolve_left fun k => by
      have := q_neg (T y); linarith
    have no : ¬y ∈ Icc (q a) (q b) := fun k => by have := q_neg b; linarith [k.2]
    have : y ∈ Icc (p a) (p b) ↔ T y ∈ Icc a b := by
      conv_lhs => rw [e]
      exact and_congr p_mono.le_iff_le p_mono.le_iff_le
    simp only [mem_sdiff, mem_preimage, mem_singleton_iff, h.ne', not_false_eq_true, and_true,
      mem_union, no, false_or, this]

/-- The two lengths add up to `b - a`, because the two roots have the sum `c`. -/
lemma interval (a b : ℝ) : volume (T ⁻¹' Icc a b) = volume (Icc a b) := by
  rcases lt_or_ge b a with h | h
  · simp [Icc_eq_empty h.not_ge]
  rw [← measure_sdiff_null (Real.volume_singleton (a := 0)), pre, measure_union ?_ measurableSet_Icc,
    Real.volume_Icc, Real.volume_Icc, Real.volume_Icc,
    ← ENNReal.ofReal_add (sub_nonneg.2 (q_mono.monotone h)) (sub_nonneg.2 (p_mono.monotone h))]
  · congr 1
    linarith [sum_roots a, sum_roots b]
  · refine disjoint_left.2 fun y k l => ?_
    linarith [k.2, l.1, q_neg b, p_pos a]

/-- Cut to `[-M,M]`, the measures are finite and agree on all closed intervals, so they agree. -/
lemma cut (M : ℝ) :
    (volume.map T).restrict (Icc (-M) M) = volume.restrict (Icc (-M) M) := by
  have val (a b : ℝ) : volume.map T (Icc a b) = volume (Icc a b) := by
    rw [Measure.map_apply T_meas measurableSet_Icc, interval]
  have f1 : IsFiniteMeasure ((volume.map T).restrict (Icc (-M) M)) :=
    ⟨by rw [Measure.restrict_apply_univ, val]; exact measure_Icc_lt_top⟩
  let E : Set (Set ℝ) := insert univ {s | ∃ a b, s = Icc a b}
  have gen : (inferInstance : MeasurableSpace ℝ) = MeasurableSpace.generateFrom E := by
    refine le_antisymm ?_ (MeasurableSpace.generateFrom_le ?_)
    · rw [BorelSpace.measurable_eq (α := ℝ), borel_eq_generateFrom_Icc ℝ]
      refine MeasurableSpace.generateFrom_mono ?_
      rintro _ ⟨a, b, _, rfl⟩
      exact Or.inr ⟨a, b, rfl⟩
    · rintro _ (rfl | ⟨a, b, rfl⟩)
      · exact .univ
      · exact measurableSet_Icc
  refine MeasureTheory.Generator.uniqueness gen (Or.inl rfl) ?_ _ _ ?_
  · rintro _ (rfl | ⟨a, b, rfl⟩) _ (rfl | ⟨c, d, rfl⟩)
    · exact Or.inl (univ_inter _)
    · exact Or.inr ⟨c, d, univ_inter _⟩
    · exact Or.inr ⟨a, b, inter_univ _⟩
    · exact Or.inr ⟨_, _, Icc_inter_Icc⟩
  · rintro _ (rfl | ⟨a, b, rfl⟩)
    · rw [Measure.restrict_apply_univ, Measure.restrict_apply_univ, val]
    · rw [Measure.restrict_apply measurableSet_Icc, Measure.restrict_apply measurableSet_Icc,
        Icc_inter_Icc, val]

/-- Part (a). -/
lemma preserves : MeasurePreserving T volume volume := by
  refine ⟨T_meas, (Measure.ext_iff_of_iUnion_eq_univ (s := fun M : ℕ => Icc (-(M : ℝ)) M) ?_).2
    fun M => cut M⟩
  refine eq_univ_of_forall fun x => mem_iUnion.2 ?_
  obtain ⟨M, hM⟩ := exists_nat_ge |x|
  exact ⟨M, abs_le.1 hM⟩

/-! ### Step 2: every orbit comes to `[-1,1]` -/

/-- `|T(y)| = |y| - 1/|y|` for `|y| > 1`. -/
lemma abs_T {y : ℝ} (h : 1 < |y|) : |T y| = |y| - 1 / |y| := by
  have small : 1 / |y| < 1 := (div_lt_one (by linarith)).2 h
  rcases lt_abs.1 h with k | k
  · have p : 0 < y := by linarith
    rw [abs_of_pos p] at small ⊢
    rw [T_of p.ne', abs_of_pos (by linarith)]
  · have p : y < 0 := by linarith
    rw [abs_of_neg p] at small ⊢
    have e : T y = -(-y - 1 / -y) := by rw [T_of p.ne, one_div_neg_eq_neg_one_div]; ring
    rw [e, abs_neg, abs_of_pos (by linarith)]

lemma reach {x : ℝ} (hx : 1 < |x|) : ∃ n, 1 ≤ n ∧ T^[n] x ∈ A := by
  by_contra! no
  have out (n : ℕ) : 1 < |T^[n] x| := by
    rcases Nat.eq_zero_or_pos n with rfl | h
    · exact hx
    · exact not_le.1 fun k => no n h (mem_A.2 k)
  -- In each step the absolute value falls by at least `1/|x|`.
  have fall (n : ℕ) : |T^[n] x| ≤ |x| - n * (1 / |x|) := by
    induction n with
    | zero => simp
    | succ n ih =>
      have le : |T^[n] x| ≤ |x| := ih.trans (sub_le_self _ (by positivity))
      have big : 1 / |x| ≤ 1 / |T^[n] x| := one_div_le_one_div_of_le (by linarith [out n]) le
      rw [Function.iterate_succ_apply', abs_T (out n)]
      push_cast
      linarith
  obtain ⟨n, hn⟩ := exists_nat_ge (|x| * |x|)
  have := fall n
  have pos : 0 < |x| := by linarith
  have : |x| ≤ n * (1 / |x|) := by
    rw [mul_one_div, le_div_iff₀ pos]; exact hn
  linarith [out n]

/-- Part (b). -/
lemma comes (x : ℝ) : ∃ n, 1 ≤ n ∧ T^[n] x ∈ A := by
  by_cases h : T x ∈ A
  · exact ⟨1, le_rfl, h⟩
  · obtain ⟨n, _, m⟩ := reach (not_le.1 fun k => h (mem_A.2 k))
    exact ⟨n + 1, by omega, m⟩

lemma finite (x : ℝ) : r T A x ≠ ⊤ := fun h => by
  obtain ⟨n, hn, m⟩ := comes x
  exact r_top.1 h n hn m

/-! ### Step 3: the mean return time is infinite -/

/-- `T(y)² > y² - 2` for `|y| > 1`. -/
lemma sq_T {y : ℝ} (h : 1 < |y|) : y ^ 2 - 2 < T y ^ 2 := by
  have hy : y ≠ 0 := by rintro rfl; simp at h; linarith
  have e : T y ^ 2 = y ^ 2 - 2 + 1 / y ^ 2 := by rw [T_of hy]; field_simp; ring
  rw [e]
  have : 0 < 1 / y ^ 2 := by positivity
  linarith

/-- Part (c), the inequality, with the extra term `x²/2` of the proof. -/
lemma long {x : ℝ} (hx : x ≠ 0) {n : ℕ} (e : r T A x = n) :
    1 / (2 * x ^ 2) - 1 / 2 + x ^ 2 / 2 ≤ n := by
  obtain ⟨m, hm, e', _⟩ := r_fin (finite x)
  obtain rfl : n = m := Nat.cast_injective (e.symm.trans e')
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hm
  obtain ⟨hit, out⟩ := (r_eq hm).1 e
  have fall (i : ℕ) (hi : i ≤ k) : T x ^ 2 - 2 * i ≤ (T^[i + 1] x) ^ 2 := by
    induction i with
    | zero => simp
    | succ i ih =>
      have o : 1 < |T^[i + 1] x| :=
        not_le.1 fun l => out (i + 1) (by omega) (by omega) (mem_A.2 l)
      have := sq_T o
      rw [Function.iterate_succ_apply']
      push_cast
      linarith [ih (by omega)]
  have last : (T^[k + 1] x) ^ 2 ≤ 1 := (sq_le_one_iff_abs_le_one _).2 (mem_A.1 hit)
  have h2 : T x ^ 2 = 1 / x ^ 2 - 2 + x ^ 2 := by rw [T_of hx]; field_simp; ring
  have h3 : 1 / (2 * x ^ 2) = 1 / x ^ 2 / 2 := by field_simp
  have := fall k le_rfl
  push_cast
  rw [h3]
  linarith

/-- Part (c), the integral: `1/x²` has an infinite integral over `A`. -/
lemma infinite : ∫⁻ x in A, (r T A x : ℝ≥0∞) = ∞ := by
  by_contra fin
  have bound (x : ℝ) (hx : x ∈ Ioo (0 : ℝ) 1) :
      ENNReal.ofReal (x ^ (-2 : ℝ)) ≤ 2 * (r T A x : ℝ≥0∞) + 1 := by
    obtain ⟨n, _, e, _⟩ := r_fin (finite x)
    have l := long hx.1.ne' e
    have h3 : 1 / (2 * x ^ 2) = 1 / x ^ 2 / 2 := by have := hx.1; field_simp
    have h4 : x ^ (-2 : ℝ) = 1 / x ^ 2 := by
      rw [Real.rpow_neg hx.1.le, one_div]; norm_cast
    have : x ^ (-2 : ℝ) ≤ 2 * n + 1 := by rw [h4]; nlinarith [sq_nonneg x]
    refine (ENNReal.ofReal_le_ofReal this).trans (le_of_eq ?_)
    rw [e, ENNReal.ofReal_add (by positivity) zero_le_one, ENNReal.ofReal_mul zero_le_two]
    simp
  have small : ∫⁻ x in Ioo (0 : ℝ) 1, ENNReal.ofReal (x ^ (-2 : ℝ)) ≠ ∞ := by
    refine ne_top_of_le_ne_top ?_ (setLIntegral_mono' measurableSet_Ioo bound)
    rw [lintegral_add_right _ measurable_const, lintegral_const_mul' _ _ (by finiteness)]
    have sub : ∫⁻ x in Ioo (0 : ℝ) 1, (r T A x : ℝ≥0∞) ≠ ∞ :=
      ne_top_of_le_ne_top fin (lintegral_mono_set fun x hx => ⟨by linarith [hx.1], hx.2.le⟩)
    refine ENNReal.add_ne_top.2 ⟨ENNReal.mul_ne_top (by finiteness) sub, by simp⟩
  have int : IntegrableOn (fun x : ℝ => x ^ (-2 : ℝ)) (Ioo 0 1) := by
    refine (lintegral_ofReal_ne_top_iff_integrable (by fun_prop) ?_).1 small
    exact (ae_restrict_iff' measurableSet_Ioo).2
      (.of_forall fun x hx => Real.rpow_nonneg hx.1.le _)
  have := (intervalIntegral.integrableOn_Ioo_rpow_iff zero_lt_one).1 int
  norm_num at this

/-- ana.recurrence.boole.proof. Boole's map preserves length; every orbit comes to `A = [-1,1]`
at some time `n ≥ 1`; `r_A(x) ≥ 1/(2x²) - 1/2` on `A` without `0`, so that `r_A` has an infinite
integral over `A`; and almost every point of a Borel set `B` returns to `B` infinitely often. -/
theorem boole :
    MeasurePreserving T volume volume ∧
    (∀ x : ℝ, ∃ n, 1 ≤ n ∧ T^[n] x ∈ A) ∧
    ((∀ x ∈ A, x ≠ 0 → ENNReal.ofReal (1 / (2 * x ^ 2) - 1 / 2) ≤ (r T A x : ℝ≥0∞)) ∧
      ∫⁻ x in A, (r T A x : ℝ≥0∞) = ∞) ∧
    ∀ B : Set ℝ, MeasurableSet B → ∀ᵐ x, x ∈ B → ∀ n : ℕ, ∃ k > n, T^[k] x ∈ B := by
  refine ⟨preserves, comes, ⟨fun x _ hx => ?_, infinite⟩, ?_⟩
  · obtain ⟨n, _, e, _⟩ := r_fin (finite x)
    rw [e]
    refine ENNReal.ofReal_le_of_le_toReal ?_
    have := long hx e
    simp only [ENat.toENNReal_coe, ENNReal.toReal_natCast]
    nlinarith [sq_nonneg x]
  · refine Criterion.criterion preserves ⟨A, measurableSet_Icc, measure_Icc_lt_top, ?_⟩
    exact .of_forall fun x => (comes x).imp fun n h => h.2

end Arche.Lessons.Next.N14Return.Boole
