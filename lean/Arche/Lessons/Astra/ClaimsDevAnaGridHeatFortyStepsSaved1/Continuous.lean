import Mathlib
open Real Set Filter Topology
noncomputable section
namespace Arche.Lessons.Astra.ClaimsDevAnaGridHeatFortyStepsSaved1.Continuous
set_option autoImplicit false
set_option maxHeartbeats 800000

private abbrev T : ℝ := 1/10

/-- A classical solution on the rod, allowing the left time derivative at T. -/
structure Solution (u : ℝ → ℝ → ℝ) : Prop where
  cont : ContinuousOn (fun p : ℝ × ℝ => u p.1 p.2) (Icc 0 1 ×ˢ Icc 0 (1/10))
  start : ∀ x ∈ Icc (0:ℝ) 1, u x 0 = 1 - |2*x-1|
  ends : ∀ t ∈ Icc (0:ℝ) (1/10), u 0 t = 0 ∧ u 1 t = 0
  heat : ∀ t ∈ Ioc (0:ℝ) (1/10), ∃ g : ℝ → ℝ, ∀ x ∈ Ioo (0:ℝ) 1,
    HasDerivAt (fun y => u y t) (g x) x ∧
    ∃ b, HasDerivAt g b x ∧ HasDerivWithinAt (u x) b (Icc 0 (1/10)) t

private def a (n : ℕ) : ℝ := 4 / π^2 * (1 / (n:ℝ)^2) * (1 - cos (n*π))
private def freq (n : ℕ) : ℝ := n * π
private def wave (n : ℕ) (x t : ℝ) : ℝ :=
  a n * cos (freq n * (x-1/2)) * exp (-(freq n)^2 * t)
private def U (x t : ℝ) := ∑' n, wave n x t

private lemma apos (n : ℕ) : 0 ≤ a n :=
  mul_nonneg (by positivity) (sub_nonneg.mpr (cos_le_one _))

private lemma bern {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) :
    HasSum (fun n : ℕ => 1 / (n:ℝ)^2 * cos (2 * π * n * x))
      (π^2 * (x^2-x+1/6)) := by
  convert hasSum_one_div_nat_pow_mul_cos (k:=1) one_ne_zero hx using 1
  norm_num [Polynomial.bernoulli, Finset.sum_range_succ, Nat.factorial,
    Polynomial.map_monomial, Polynomial.eval_monomial, bernoulli_two, bernoulli_one]
  ring

private lemma phase (n : ℕ) (x : ℝ) :
    a n * cos (freq n * (x-1/2)) =
    4 / π^2 * (1 / (n:ℝ)^2 * cos (2 * π * n * (|x-1/2|/2)) -
    1 / (n:ℝ)^2 * cos (2 * π * n * (1/2-|x-1/2|/2))) := by
  have hh : cos (2 * π * n * (|x-1/2|/2)) = cos (freq n * (x-1/2)) := by
    rw [← cos_abs (freq n * _), abs_mul, abs_of_nonneg (by unfold freq; positivity : 0 ≤ freq n)]
    unfold freq
    congr 1; ring
  rw [show 2 * π * n * (1/2-|x-1/2|/2) = n*π - 2*π*n*(|x-1/2|/2) by ring,
    cos_nat_mul_pi_sub, hh, a, cos_nat_mul_pi]
  ring

private lemma initial (x : ℝ) (hx : x ∈ Icc (0:ℝ) 1) :
    HasSum (fun n => a n * cos (freq n * (x-1/2))) (1 - |2*x-1|) := by
  have h : |x - 1/2| ≤ 1/2 := abs_le.mpr ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have h₀ := abs_nonneg (x-1/2)
  have hy : |x-1/2|/2 ∈ Icc (0:ℝ) 1 := ⟨by linarith, by linarith⟩
  have hz : 1/2-|x-1/2|/2 ∈ Icc (0:ℝ) 1 := ⟨by linarith, by linarith⟩
  simp_rw [phase]
  convert ((bern hy).sub (bern hz)).mul_left (4/π^2) using 1
  rw [show 2*x-1 = 2*(x-1/2) by ring, abs_mul, abs_of_pos (by norm_num : (0:ℝ)<2)]
  field_simp
  ring

private lemma mass : HasSum a 1 := by
  simpa using initial (1/2) (by constructor <;> norm_num)

private lemma wave_end (n : ℕ) (x t : ℝ) (hx : x = 0 ∨ x = 1) : wave n x t = 0 := by
  rw [wave, phase]
  rcases hx with rfl | rfl <;> norm_num

private lemma wave_le (n : ℕ) (x : ℝ) {t : ℝ} (ht : 0 ≤ t) : ‖wave n x t‖ ≤ a n := by
  rw [Real.norm_eq_abs, wave, abs_mul, abs_mul, abs_of_nonneg (apos n), abs_of_pos (exp_pos _)]
  simpa using mul_le_mul (mul_le_mul_of_nonneg_left (abs_cos_le_one _) (apos n))
    (exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg (freq n))) ht))
    (exp_pos _).le (by simpa using apos n)

private lemma wave_sum (x : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    Summable (fun n => wave n x t) :=
  Summable.of_norm_bounded mass.summable (fun n => wave_le n x ht)

private def first (n : ℕ) (x t : ℝ) :=
  a n * (-sin (freq n * (x-1/2)) * freq n) * exp (-(freq n)^2 * t)
private def second (n : ℕ) (x t : ℝ) :=
  a n * (-cos (freq n * (x-1/2)) * freq n ^ 2) * exp (-(freq n)^2 * t)

private lemma dx (n : ℕ) (x t : ℝ) :
    HasDerivAt (fun y => wave n y t) (first n x t) x := by
  unfold first wave
  simpa using (((((hasDerivAt_id' x).sub_const (1/2)).const_mul (freq n)).cos).const_mul
    (a n)).mul_const (exp (-(freq n)^2 * t))

private lemma dxx (n : ℕ) (x t : ℝ) :
    HasDerivAt (fun y => first n y t) (second n x t) x := by
  unfold first second
  convert ((((((hasDerivAt_id' x).sub_const (1/2)).const_mul (freq n)).sin.neg).mul_const
    (freq n)).const_mul (a n)).mul_const (exp (-(freq n)^2 * t)) using 1
  ring

private lemma dt (n : ℕ) (x t : ℝ) :
    HasDerivAt (wave n x) (second n x t) t := by
  unfold wave second
  convert (((hasDerivAt_id' t).const_mul (-(freq n)^2)).exp).const_mul
    (a n * cos (freq n * (x-1/2))) using 1
  ring

private def major (k : ℕ) (s : ℝ) (n : ℕ) :=
  π^k * ((n:ℝ)^k * exp (-(π^2*s)*n))

private lemma ms (k : ℕ) {s : ℝ} (hs : 0 < s) : Summable (major k s) :=
  (summable_pow_mul_exp_neg_nat_mul k (show 0 < π^2*s by positivity)).mul_left _

private lemma dom (k n : ℕ) (c : ℝ) (hc : |c| ≤ 1) {s t : ℝ} (hs : 0 < s) (ht : s ≤ t) :
    ‖a n * (c * freq n ^ k) * exp (-(freq n)^2*t)‖ ≤ major k s n := by
  have ha : a n ≤ 1 := mass.tsum_eq ▸ mass.summable.le_tsum n (fun j _ => apos j)
  have he : -(freq n)^2*t ≤ -(π^2*s)*n := by
    have h : (n:ℝ) ≤ (n:ℝ)^2 := by exact_mod_cast (show n ≤ n^2 by nlinarith)
    unfold freq
    nlinarith [mul_le_mul_of_nonneg_left (mul_le_mul h ht hs.le (sq_nonneg _)) (sq_nonneg π)]
  have hp : 0 ≤ freq n := by unfold freq; positivity
  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_pow, abs_of_nonneg hp,
    abs_of_nonneg (apos n), abs_of_pos (exp_pos _)]
  calc
    _ ≤ 1 * (1 * freq n ^ k) * exp (-(π^2*s)*n) := by gcongr; exact exp_le_exp.mpr he
    _ = _ := by unfold major freq; rw [mul_pow]; ring

private lemma dom1 (n : ℕ) (x : ℝ) {s t : ℝ} (hs : 0 < s) (ht : s ≤ t) :
    ‖first n x t‖ ≤ major 1 s n := by
  simpa only [first, pow_one] using
    dom 1 n (-sin (freq n * (x-1/2))) (by rw [abs_neg]; exact abs_sin_le_one _) hs ht

private lemma dom2 (n : ℕ) (x : ℝ) {s t : ℝ} (hs : 0 < s) (ht : s ≤ t) :
    ‖second n x t‖ ≤ major 2 s n :=
  dom 2 n (-cos (freq n * (x-1/2))) (by rw [abs_neg]; exact abs_cos_le_one _) hs ht

private theorem solved : Solution U := by
  constructor
  · exact continuousOn_tsum (f := fun n p => wave n p.1 p.2)
      (fun n => (show Continuous (fun p : ℝ × ℝ => wave n p.1 p.2) by
        unfold wave; fun_prop).continuousOn)
      mass.summable (fun n p hp => wave_le n _ hp.2.1)
  · intro x hx
    simpa [U,wave] using (initial x hx).tsum_eq
  · intro t _
    constructor
    · simp [U, fun n => wave_end n 0 t (.inl rfl)]
    · simp [U, fun n => wave_end n 1 t (.inr rfl)]
  · intro t ht
    have ht' := ht.1
    have hh := half_pos ht'
    have hlt : t ∈ Ioi (t/2) := half_lt_self ht'
    refine ⟨fun x => ∑' n, first n x t, fun x _ => ⟨?_, ∑' n, second n x t, ?_, ?_⟩⟩
    · exact hasDerivAt_tsum_of_isPreconnected (ms 1 ht') isOpen_univ isPreconnected_univ
        (g := fun n y => wave n y t) (g' := fun n y => first n y t)
        (fun n y _ => dx n y t) (fun n y _ => dom1 n y ht' le_rfl)
        (mem_univ x) (wave_sum x ht'.le) (mem_univ x)
    · exact hasDerivAt_tsum_of_isPreconnected (ms 2 ht') isOpen_univ isPreconnected_univ
        (g := fun n y => first n y t) (g' := fun n y => second n y t)
        (fun n y _ => dxx n y t) (fun n y _ => dom2 n y ht' le_rfl)
        (mem_univ x) (Summable.of_norm_bounded (ms 1 ht') fun n => dom1 n x ht' le_rfl)
        (mem_univ x)
    · exact (hasDerivAt_tsum_of_isPreconnected (ms 2 hh) isOpen_Ioi isPreconnected_Ioi
        (g := fun n => wave n x) (g' := fun n => second n x)
        (fun n y _ => dt n x y) (fun n y hy => dom2 n x hh (le_of_lt hy))
        hlt (wave_sum x ht'.le) hlt).hasDerivWithinAt

theorem exists_solution : ∃ u, Solution u := ⟨U, solved⟩

