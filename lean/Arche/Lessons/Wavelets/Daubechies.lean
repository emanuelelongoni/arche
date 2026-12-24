import Arche.Lessons.Wavelets.Compact
import Arche.Lessons.Wavelets.DaubechiesFunction

/-! A continuous wavelet with bounded support: `ana.wavelets.daubechies`. -/

noncomputable section
open MeasureTheory Topology
open scoped InnerProductSpace ComplexConjugate ENNReal
namespace Arche.Lessons.Wavelets.Daubechies
open Scaling CompactNested Wavelets.Compact DaubechiesFunction

/-- `φ` is the function of `ana.wavelets.daubechies-function`. -/
def IsPhi (φ : ℝ → ℝ) : Prop := ∃ u : C(I, ℝ), Solves u ∧ Glued u φ

/-- The wavelet of the statement. -/
def psi (φ : ℝ → ℝ) (x : ℝ) : ℝ :=
  c1 * φ (2*x) - c0 * φ (2*x-1) - c2 * φ (2*x+1) + c3 * φ (2*x+2)

/-- The four numbers as a sequence. -/
def coeffs (n : ℤ) : ℂ :=
  if n = 0 then c0 else if n = 1 then c1 else if n = 2 then c2 else if n = 3 then c3 else 0

/-- `α_l = ∫ φ(x) φ(x-l) dx`. -/
def alpha (φ : ℝ → ℝ) (l : ℤ) : ℝ := ∫ x, φ x * φ (x - l)

/-! The products of the four numbers. -/
lemma a0 : c0*c0 + c1*c1 + c2*c2 + c3*c3 = 2 := by
  have h : √3^2 = 3 := Real.sq_sqrt (by norm_num)
  unfold c0 c1 c2 c3; linear_combination (1/4) * h
lemma a1 : c0*c1 + c1*c2 + c2*c3 = 9/8 := by
  have h : √3^2 = 3 := Real.sq_sqrt (by norm_num)
  unfold c0 c1 c2 c3; linear_combination (1/16) * h
lemma a2 : c0*c2 + c1*c3 = 0 := by
  have h : √3^2 = 3 := Real.sq_sqrt (by norm_num)
  unfold c0 c1 c2 c3; linear_combination (-1/8) * h

variable {φ : ℝ → ℝ}

lemma four {a b c d : ℝ → ℝ} (ha : Integrable a volume) (hb : Integrable b volume)
    (hc : Integrable c volume) (hd : Integrable d volume) (p q r s : ℝ) :
    ∫ x, (p * a x - q * b x - r * c x + s * d x) =
      p * (∫ x, a x) - q * (∫ x, b x) - r * (∫ x, c x) + s * ∫ x, d x := by
  have h1 : Integrable (fun x => p * a x - q * b x) volume := (ha.const_mul p).sub (hb.const_mul q)
  have h2 : Integrable (fun x => p * a x - q * b x - r * c x) volume := h1.sub (hc.const_mul r)
  rw [integral_add h2 (hd.const_mul s), integral_sub h1 (hc.const_mul r),
    integral_sub (ha.const_mul p) (hb.const_mul q)]
  simp only [integral_const_mul]

section Facts
variable (P : IsPhi φ)
include P

lemma cont : Continuous φ := by
  obtain ⟨u, h, g⟩ := P; exact ((DaubechiesFunction.certificate.2 u h).2.2.2 φ g).1

lemma eqn (x : ℝ) : φ x = c0 * φ (2*x) + c1 * φ (2*x-1) + c2 * φ (2*x-2) + c3 * φ (2*x-3) := by
  obtain ⟨u, h, g⟩ := P; exact ((DaubechiesFunction.certificate.2 u h).2.2.2 φ g).2.1 x

lemma ones (x : ℝ) : HasSum (fun k : ℤ => φ (x-k)) 1 := by
  obtain ⟨u, h, g⟩ := P; exact ((DaubechiesFunction.certificate.2 u h).2.2.2 φ g).2.2.1 x

lemma inside {x : ℝ} (hx : φ x ≠ 0) : 0 < x ∧ x < 3 := by
  obtain ⟨u, h, g⟩ := P
  by_contra q
  exact hx (outside h g (by by_contra t; push Not at t; exact q t))

lemma supp : HasCompactSupport φ :=
  HasCompactSupport.intro isCompact_Icc (K := Set.Icc 0 3) fun x hx => by
    by_contra q
    obtain ⟨a, b⟩ := inside P q
    exact hx ⟨a.le, b.le⟩

lemma integ : Integrable φ volume := (cont P).integrable_of_hasCompactSupport (supp P)

lemma prod_integ (a b : ℝ) : Integrable (fun x => φ (2*x-a) * φ (2*x-b)) volume := by
  have c := cont P
  have t : Integrable (fun x => φ (x-a) * φ (x-b)) volume := by
    refine Continuous.integrable_of_hasCompactSupport (by fun_prop) ?_
    refine HasCompactSupport.mul_right ?_
    exact (supp P).comp_homeomorph (Homeomorph.subRight a)
  exact t.comp_mul_left' two_ne_zero

/-- `∫ φ = 1`, from the sum of the translates. -/
lemma mean : ∫ x, φ x = 1 := by
  have := total (N := 3) (φ := fun x => (φ x : ℂ)) (integ P).ofReal (fun x hx => by
    by_contra q
    obtain ⟨a, b⟩ := inside P (fun z => q (by rw [z]; simp))
    exact hx ⟨a.le, by push_cast; exact b.le⟩)
    (.of_forall fun x => by rw [← Complex.ofReal_tsum, (ones P x).tsum_eq]; simp)
  rw [integral_complex_ofReal] at this
  exact_mod_cast this

omit P in
lemma alpha_neg (l : ℤ) : alpha φ (-l) = alpha φ l := by
  unfold alpha
  rw [← integral_sub_right_eq_self (fun x => φ x * φ (x - ((-l : ℤ):ℝ))) (l:ℝ)]
  congr 1; funext x
  push_cast
  rw [show x - l - -(l:ℝ) = x by ring, mul_comm]

lemma alpha_far {l : ℤ} (h : 3 ≤ |l|) : alpha φ l = 0 := by
  unfold alpha
  have e : (fun x => φ x * φ (x - l)) = fun _ => 0 := by
    funext x
    by_contra q
    obtain ⟨q1, q2⟩ := mul_ne_zero_iff.mp q
    have := inside P q1
    have := inside P q2
    have a : (l:ℝ) < 3 := by linarith
    have b : (-3:ℝ) < l := by linarith
    have a : l < 3 := by exact_mod_cast a
    have b : -3 < l := by exact_mod_cast b
    exact absurd h (not_le.mpr (abs_lt.mpr ⟨b, a⟩))
  rw [e, integral_zero]

omit P in
/-- The substitution `t = 2x - m`. -/
lemma half_alpha (m n : ℤ) : ∫ x, φ (2*x-m) * φ (2*x-n) = 1/2 * alpha φ (n-m) := by
  rw [Measure.integral_comp_mul_left (fun t => φ (t-m) * φ (t-n)) 2,
    ← integral_add_right_eq_self (fun t => φ (t-m) * φ (t-n)) (m:ℝ)]
  rw [show |(2:ℝ)⁻¹| = 1/2 by norm_num, smul_eq_mul, alpha]
  congr 2; funext t
  push_cast
  congr 2 <;> ring

/-- The scaling equation inserted for both factors. -/
lemma alpha_eq (l : ℤ) : alpha φ l = 1/2 *
    ((c0*c0 + c1*c1 + c2*c2 + c3*c3) * alpha φ (2*l)
      + (c0*c1 + c1*c2 + c2*c3) * (alpha φ (2*l+1) + alpha φ (2*l-1))
      + (c0*c2 + c1*c3) * (alpha φ (2*l+2) + alpha φ (2*l-2))
      + c0*c3 * (alpha φ (2*l+3) + alpha φ (2*l-3))) := by
  let c : ℕ → ℝ := fun n => if n = 0 then c0 else if n = 1 then c1 else if n = 2 then c2 else c3
  have e1 (x : ℝ) : φ x = ∑ m ∈ Finset.range 4, c m * φ (2*x-((m:ℤ):ℝ)) := by
    rw [eqn P x]; simp [Finset.sum_range_succ, c]
  have e2 (x : ℝ) : φ (x-l) = ∑ n ∈ Finset.range 4, c n * φ (2*x-((2*l+n:ℤ):ℝ)) := by
    rw [e1 (x-l)]
    refine Finset.sum_congr rfl fun n _ => ?_
    congr 2; push_cast; ring
  have e : alpha φ l = ∑ m ∈ Finset.range 4, ∑ n ∈ Finset.range 4,
      c m * c n * (1/2 * alpha φ (2*l+n-m)) := by
    unfold alpha
    have q : (fun x => φ x * φ (x-l)) = fun x => ∑ m ∈ Finset.range 4, ∑ n ∈ Finset.range 4,
        c m * c n * (φ (2*x-((m:ℤ):ℝ)) * φ (2*x-((2*l+n:ℤ):ℝ))) := by
      funext x
      rw [e2 x]
      conv_lhs => rw [e1 x]
      rw [Finset.sum_mul_sum]
      refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun n _ => by ring
    rw [q, integral_finsetSum _ fun m _ => integrable_finsetSum _ fun n _ =>
      (prod_integ P _ _).const_mul _]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [integral_finsetSum _ fun n _ => (prod_integ P _ _).const_mul _]
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [integral_const_mul, half_alpha]; rfl
  rw [e]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, c]
  norm_num
  rw [show 2*l+1-2 = 2*l-1 by ring, show 2*l+1-3 = 2*l-2 by ring, show 2*l+2-1 = 2*l+1 by ring,
    show 2*l+2-3 = 2*l-1 by ring, show 2*l+3-1 = 2*l+2 by ring, show 2*l+3-2 = 2*l+1 by ring]
  ring

lemma alpha_one : alpha φ 1 = 0 := by
  have h := alpha_eq P 0
  have n1 := alpha_neg (φ := φ) 1
  have n2 := alpha_neg (φ := φ) 2
  have z3 : alpha φ 3 = 0 := alpha_far P (by norm_num)
  have z4 : alpha φ (-3) = 0 := alpha_far P (by norm_num)
  norm_num at h
  rw [a0, a1, a2, n1, z3, z4] at h
  linarith

lemma alpha_two : alpha φ 2 = 0 := by
  have h := alpha_eq P 1
  have n1 := alpha_neg (φ := φ) 1
  have z3 : alpha φ 3 = 0 := alpha_far P (by norm_num)
  have z4 : alpha φ 4 = 0 := alpha_far P (by norm_num)
  have z5 : alpha φ 5 = 0 := alpha_far P (by norm_num)
  norm_num at h
  rw [a0, a1, a2, n1, z3, z5, alpha_one P] at h
  linarith

/-- The sum of all `α_l` is `∫ φ = 1`. -/
lemma alpha_zero : alpha φ 0 = 1 := by
  have s : ∑ l ∈ Finset.Icc (-2:ℤ) 2, alpha φ l = 1 := by
    have i (l : ℤ) : Integrable (fun x => φ x * φ (x-l)) volume := by
      have c := cont P
      exact Continuous.integrable_of_hasCompactSupport (by fun_prop) (supp P).mul_right
    unfold alpha
    rw [← integral_finsetSum _ fun l _ => i l, ← mean P]
    congr 1; funext x
    rw [← Finset.mul_sum]
    by_cases hx : φ x = 0
    · rw [hx, zero_mul]
    have t : ∑ l ∈ Finset.Icc (-2:ℤ) 2, φ (x-l) = 1 := by
      rw [← (ones P x).tsum_eq]
      refine (tsum_eq_sum fun l hl => ?_).symm
      by_contra q
      have := inside P hx
      have := inside P q
      have a : (l:ℝ) < 3 := by linarith
      have b : (-3:ℝ) < l := by linarith
      have a : l < 3 := by exact_mod_cast a
      have b : -3 < l := by exact_mod_cast b
      exact hl (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
    rw [t, mul_one]
  rw [show Finset.Icc (-2:ℤ) 2 = {-2, -1, 0, 1, 2} by decide] at s
  simp only [Finset.mem_insert, Finset.mem_singleton, Finset.sum_insert, Finset.sum_singleton,
    alpha_neg (φ := φ) 1, alpha_neg (φ := φ) 2, alpha_one P, alpha_two P,
    show ¬ ((-2:ℤ) = -1 ∨ (-2:ℤ) = 0 ∨ (-2:ℤ) = 1 ∨ (-2:ℤ) = 2) by decide,
    show ¬ ((-1:ℤ) = 0 ∨ (-1:ℤ) = 1 ∨ (-1:ℤ) = 2) by decide,
    show ¬ ((0:ℤ) = 1 ∨ (0:ℤ) = 2) by decide, show ¬ ((1:ℤ) = 2) by decide, not_false_eq_true] at s
  linarith

lemma alpha_val (l : ℤ) : alpha φ l = if l = 0 then 1 else 0 := by
  by_cases h : 3 ≤ |l|
  · rw [alpha_far P h, ite_eq_right (by rintro rfl; norm_num at h)]
  · have := abs_lt.mp (not_le.mp h)
    obtain ⟨a, b⟩ := this
    interval_cases l
    · simpa [alpha_two P] using alpha_neg (φ := φ) 2
    · simpa [alpha_one P] using alpha_neg (φ := φ) 1
    · simpa using alpha_zero P
    · simpa using alpha_one P
    · simpa using alpha_two P

/-- Step 1 and the three conditions, with `N = 3`. -/
lemma good : Good 3 (fun x => (φ x : ℂ)) coeffs where
  pos := by norm_num
  meas := (Complex.continuous_ofReal.comp (cont P)).measurable
  bounded := by
    obtain ⟨M, hM⟩ := (supp P).exists_bound_of_continuous (cont P)
    exact ⟨M, fun x => by simpa using hM x⟩
  supp x hx := by
    by_contra q
    obtain ⟨a, b⟩ := inside P (fun z => q (by rw [z]; simp))
    exact hx ⟨a.le, by push_cast; exact b.le⟩
  coeff n hn := by
    push_cast at hn
    unfold coeffs
    rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
  refine := .of_forall fun x => by
    rw [show Finset.Icc (0:ℤ) (3:ℕ) = {0, 1, 2, 3} by decide]
    simp [coeffs]
    conv_lhs => rw [eqn P x]
    push_cast; ring
  unity := .of_forall fun x => by rw [← Complex.ofReal_tsum, (ones P x).tsum_eq]; simp
  ortho := by
    have m (k : ℤ) : MemLp (fun x => (φ (x - k) : ℂ)) 2 volume := by
      have c := cont P
      refine Continuous.memLp_of_hasCompactSupport (by fun_prop) ?_
      exact ((supp P).comp_homeomorph (Homeomorph.subRight (k:ℝ))).comp_left (g := fun t : ℝ => (t:ℂ)) (by simp)
    rw [orthonormal_iff_ite]
    intro k l
    rw [cls_inner (m k) (m l)]
    have e : ∫ x, (φ (x-l) : ℂ) * conj (φ (x-k) : ℂ) = ((alpha φ (k-l) : ℝ) : ℂ) := by
      unfold alpha
      rw [← integral_complex_ofReal, 
        ← integral_sub_right_eq_self (fun x => ((φ x * φ (x - ((k-l : ℤ):ℝ)) : ℝ) : ℂ)) (l:ℝ)]
      congr 1; funext x
      push_cast
      rw [Complex.conj_ofReal, show x - (l:ℝ) - (k - l) = x - k by ring]
    rw [e, alpha_val P]
    by_cases h : k = l <;> simp [h, sub_eq_zero]

/-- The wavelet of `ana.wavelets.compact` is the one of the statement. -/
lemma wave_psi : wave (fun x => (φ x : ℂ)) coeffs = fun x => (psi φ x : ℂ) := by
  rw [wave_sum (good P)]
  funext x
  rw [show Finset.Icc (1-((3:ℕ):ℤ)) 1 = {1, 0, -1, -2} by decide]
  simp [coeffs, psi, zpow_neg]
  ring

lemma psi_supp {x : ℝ} (hx : x ∉ Set.Icc (-1:ℝ) 2) : psi φ x = 0 := by
  have z {n : ℝ} (h1 : -2 ≤ n) (h2 : n ≤ 1) : φ (2*x-n) = 0 := by
    by_contra q
    obtain ⟨a, b⟩ := inside P q
    exact hx ⟨by linarith, by linarith⟩
  have z0 := z (n := 0) (by norm_num) (by norm_num)
  have z1 := z (n := 1) (by norm_num) (by norm_num)
  have z2 := z (n := -1) (by norm_num) (by norm_num)
  have z3 := z (n := -2) (by norm_num) (by norm_num)
  rw [sub_zero] at z0
  rw [sub_neg_eq_add] at z2 z3
  unfold psi; rw [z0, z1, z2, z3]; ring

/-- `∫ φ(2x-n) dx = 1/2` and `∫ x φ(2x-n) dx = (μ+n)/4`. -/
lemma moments (n : ℝ) : Integrable (fun x => φ (2*x-n)) volume ∧
    Integrable (fun x => x * φ (2*x-n)) volume ∧ ∫ x, φ (2*x-n) = 1/2 ∧
    ∫ x, x * φ (2*x-n) = 1/4 * ((∫ t, t * φ t) + n) := by
  have c := cont P
  have i := integ P
  have it : Integrable (fun t => t * φ t) volume :=
    Continuous.integrable_of_hasCompactSupport (by fun_prop) (supp P).mul_left
  have ig : Integrable (fun t => (t+n)/2 * φ t) volume :=
    Continuous.integrable_of_hasCompactSupport (by fun_prop) (supp P).mul_left
  have e (x : ℝ) : x * φ (2*x-n) = (fun t => (fun s => (s+n)/2 * φ s) (t-n)) (2*x) := by
    simp only; ring_nf
  refine ⟨(i.comp_sub_right n).comp_mul_left' two_ne_zero, ?_, ?_, ?_⟩
  · simp only [e]
    exact (ig.comp_sub_right n).comp_mul_left' two_ne_zero
  · rw [Measure.integral_comp_mul_left (fun t => φ (t-n)) 2, integral_sub_right_eq_self, mean P]
    norm_num
  · simp only [e]
    rw [Measure.integral_comp_mul_left (fun t => (fun s => (s+n)/2 * φ s) (t-n)) 2,
      integral_sub_right_eq_self (fun s => (s+n)/2 * φ s)]
    have q : (fun s => (s+n)/2 * φ s) = fun s => 1/2 * (s * φ s) + n/2 * φ s := by funext s; ring
    rw [q, integral_add (it.const_mul _) (i.const_mul _), integral_const_mul, integral_const_mul,
      mean P, show |(2:ℝ)⁻¹| = 1/2 by norm_num, smul_eq_mul]
    ring

/-- Step 3: the two integrals. -/
lemma vanish : ∫ x, psi φ x = 0 ∧ ∫ x, x * psi φ x = 0 := by
  obtain ⟨i0, j0, s0, t0⟩ := moments P 0
  obtain ⟨i1, j1, s1, t1⟩ := moments P 1
  obtain ⟨i2, j2, s2, t2⟩ := moments P (-1)
  obtain ⟨i3, j3, s3, t3⟩ := moments P (-2)
  constructor
  · have e : psi φ = fun x => c1 * φ (2*x-0) - c0 * φ (2*x-1) - c2 * φ (2*x-(-1)) + c3 * φ (2*x-(-2)) := by
      funext x; unfold psi; simp only [sub_zero, sub_neg_eq_add]
    rw [e]
    refine (four i0 i1 i2 i3 c1 c0 c2 c3).trans ?_
    rw [s0, s1, s2, s3]
    unfold c0 c1 c2 c3; ring
  · have e : (fun x => x * psi φ x) = fun x => c1 * (x * φ (2*x-0)) - c0 * (x * φ (2*x-1))
        - c2 * (x * φ (2*x-(-1))) + c3 * (x * φ (2*x-(-2))) := by
      funext x; unfold psi; simp only [sub_zero, sub_neg_eq_add]; ring
    rw [e]
    refine (four j0 j1 j2 j3 c1 c0 c2 c3).trans ?_
    rw [t0, t1, t2, t3]
    unfold c0 c1 c2 c3; ring

end Facts

/-- `ana.wavelets.daubechies.proof`, parts (a), (b) and (c). -/
theorem certificate : (∃ φ, IsPhi φ) ∧ ∀ φ, IsPhi φ →
    (∃ V, Multiresolution V (fun x => (φ x : ℂ))) ∧
    (Continuous (psi φ) ∧ (∀ x, x ∉ Set.Icc (-1:ℝ) 2 → psi φ x = 0) ∧
      Wavelet (fun x => (psi φ x : ℂ))) ∧
    ∫ x, psi φ x = 0 ∧ ∫ x, x * psi φ x = 0 := by
  constructor
  · obtain ⟨u, h, _⟩ := DaubechiesFunction.certificate.1
    obtain ⟨φ, g, _⟩ := (DaubechiesFunction.certificate.2 u h).2.2.1
    exact ⟨φ, u, h, g⟩
  · intro φ P
    obtain ⟨M, W, _⟩ := Compact.certificate (good P)
    rw [wave_psi P] at W
    have c := cont P
    refine ⟨⟨_, M⟩, ⟨?_, fun x => psi_supp P, W⟩, vanish P⟩
    unfold psi; fun_prop

end Arche.Lessons.Wavelets.Daubechies
