import Arche.Drills.Items.ThreeWays
import Arche.Lessons.Next.N1Circle.Gcd
import Mathlib.Analysis.Analytic.Order
import Mathlib.RingTheory.RootsOfUnity.Complex

set_option autoImplicit false

namespace Arche.Drills.Items.OddNumber

/-!
Certificates for the drills of `library/drills/dev.ring.circle.gcd.odd-number.yaml`.

The ring `T` of the drills is `Trig`, and `fn f` is the element `f` as a real function of `t`
(`IsRing`, proved in the certificates of `dev.ring.circle.degree.three-ways`). `ord a f` is the order
of the zero `a` of `f` as a sum of powers of `u = e^{it}`, and `IsZeros f Z` says that `Z` is the
list of the zeros `a ≠ 0` of `f` in the complex plane, each as often as it occurs.
-/

open Arche.Lessons.Next.N1Circle Arche.Lessons.Next.N1Circle.Degree
open Arche.Lessons.Next.N1Circle.Gcd Arche.Drills.Items.ThreeWays
open scoped LaurentPolynomial ComplexConjugate
open LaurentPolynomial (C T)

noncomputable section

/-! ### Zeros for real `t` -/

/-- The point `e^{it}` of the unit circle. -/
def pt (t : ℝ) : ℂ := Complex.exp (t * Complex.I)

theorem norm_pt (t : ℝ) : ‖pt t‖ = 1 := Complex.norm_exp_ofReal_mul_I t

theorem pt_ne (t : ℝ) : pt t ≠ 0 := Complex.exp_ne_zero _

theorem pt_inj {s t : ℝ} (hs : s ∈ Set.Ico 0 (2 * Real.pi)) (ht : t ∈ Set.Ico 0 (2 * Real.pi))
    (h : pt s = pt t) : s = t := by
  obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.mp h
  have h1 : (s : ℂ) = t + n * (2 * Real.pi) := by
    apply mul_right_cancel₀ Complex.I_ne_zero
    linear_combination hn
  have h2 : s = t + n * (2 * Real.pi) := by exact_mod_cast h1
  have hp := Real.pi_pos
  have h3 : (n : ℝ) < 1 := by
    by_contra h
    nlinarith [hs.2, ht.1]
  have h4 : (-1 : ℝ) < n := by
    by_contra h
    nlinarith [hs.1, ht.2]
  have h5 : n < 1 := by exact_mod_cast h3
  have h6 : -1 < n := by exact_mod_cast h4
  have h7 : n = 0 := by omega
  rw [h2, h7]
  simp

theorem exists_pt {a : ℂ} (ha : ‖a‖ = 1) : ∃ t ∈ Set.Ico 0 (2 * Real.pi), pt t = a := by
  obtain ⟨t, rfl⟩ := exists_angle ha
  refine ⟨toIcoMod Real.two_pi_pos 0 t, by simpa using toIcoMod_mem_Ico Real.two_pi_pos 0 t, ?_⟩
  refine Complex.exp_eq_exp_iff_exists_int.mpr ⟨-toIcoDiv Real.two_pi_pos 0 t, ?_⟩
  have h := toIcoMod_add_toIcoDiv_zsmul Real.two_pi_pos 0 t
  have h1 : ((toIcoMod Real.two_pi_pos 0 t : ℝ) : ℂ) =
      t - toIcoDiv Real.two_pi_pos 0 t * (2 * Real.pi) := by
    rw [eq_sub_iff_add_eq]
    conv_rhs => rw [← h]
    push_cast [zsmul_eq_mul]
    rfl
  rw [h1]
  push_cast
  ring

theorem analytic_val (f : A) (t : ℝ) : AnalyticAt ℝ (fun s : ℝ => val s f) t := by
  have hu : AnalyticAt ℝ (fun s : ℝ => Complex.exp (s * Complex.I)) t :=
    (analyticAt_cexp.restrictScalars (𝕜 := ℝ)).comp
      ((Complex.ofRealCLM.analyticAt t).mul analyticAt_const)
  induction f using LaurentPolynomial.induction_on' with
  | add p q hp hq =>
    simp only [map_add]
    exact hp.add hq
  | C_mul_T n c =>
    have h : (fun s : ℝ => val s (C c * T n)) = fun s : ℝ => c * Complex.exp (s * Complex.I) ^ n := by
      ext s
      rw [map_mul, val_C, val, ev_T]
    rw [h]
    exact analyticAt_const.mul (hu.zpow (Complex.exp_ne_zero _))

theorem order_val {f : A} (hf : f ≠ 0) (t : ℝ) :
    analyticOrderAt (fun s : ℝ => val s f) t = ord (pt t) f := by
  obtain ⟨h, e⟩ := (pow_dvd_iff (pt_ne t) hf _).mpr le_rfl
  have h0 : val t h ≠ 0 := by
    intro h0
    obtain ⟨k, rfl⟩ := (linear_dvd_iff (pt_ne t) h).mpr h0
    have : ord (pt t) f + 1 ≤ ord (pt t) f := by
      rw [← pow_dvd_iff (pt_ne t) hf]
      exact ⟨k, by rw [pow_succ, mul_assoc]; exact e⟩
    omega
  have a1 := analytic_val (T 1 - C (pt t)) t
  have o1 : analyticOrderAt (fun s : ℝ => val s (T 1 - C (pt t))) t = 1 := by
    have hd : HasDerivAt (fun s : ℝ => Complex.exp (s * Complex.I))
        (Complex.exp (t * Complex.I) * (1 * Complex.I)) t :=
      ((Complex.ofRealCLM.hasDerivAt (x := t)).mul_const Complex.I).cexp
    have h2 := (analytic_val (T 1) t).analyticOrderAt_sub_eq_one_of_deriv_ne_zero (by
      have : (fun s : ℝ => val s (T 1)) = fun s : ℝ => Complex.exp (s * Complex.I) := by
        ext s
        simp [val_T]
      rw [this, hd.deriv]
      simp)
    have h3 : (fun s : ℝ => val s (T 1 - C (pt t))) = fun s : ℝ => val s (T 1) - val t (T 1) := by
      ext s
      simp [val_T, pt]
    rw [h3]
    exact h2
  obtain ⟨g, hg, hg0, hgs⟩ := (a1.analyticOrderAt_eq_natCast (n := 1)).mp (by simpa using o1)
  refine (analytic_val f t).analyticOrderAt_eq_natCast.mpr
    ⟨fun s => g s ^ ord (pt t) f * val s h, (hg.pow _).mul (analytic_val h t),
      mul_ne_zero (pow_ne_zero _ hg0) h0, ?_⟩
  filter_upwards [hgs] with s hs
  conv_lhs => rw [e, map_mul, map_pow, hs]
  rw [pow_one, smul_pow, smul_mul_assoc]

/-- The multiplicity of a zero has its usual meaning: for `f ≠ 0` in `T` the order of the zero `t` of
the real function `f` is the number of the factors `u - e^{it}` of `f`. -/
def IsMult : Prop :=
  ∀ f : Trig, f ≠ 0 → ∀ t : ℝ, analyticOrderAt (fn f) t = ord (pt t) f

theorem isMult : IsMult := by
  intro f hf t
  have a1 : AnalyticAt ℝ (fn f) t :=
    (Complex.reCLM.analyticAt _).comp (analytic_val (f : A) t)
  have e : (fun s : ℝ => val s (f : A)) = fun s => ((fn f s : ℝ) : ℂ) := by
    ext s
    rw [fn_apply]
  have h := order_val (coe_ne hf) t
  rw [← h, e]
  cases hn : analyticOrderAt (fn f) t with
  | top =>
    rw [analyticOrderAt_eq_top] at hn
    symm
    rw [analyticOrderAt_eq_top]
    filter_upwards [hn] with s hs
    simp [hs]
  | coe n =>
    obtain ⟨g, hg, hg0, hgn⟩ := a1.analyticOrderAt_eq_natCast.mp hn
    symm
    have a2 : AnalyticAt ℝ (fun s => ((fn f s : ℝ) : ℂ)) t := e ▸ analytic_val (f : A) t
    refine a2.analyticOrderAt_eq_natCast.mpr
      ⟨fun s => ((g s : ℝ) : ℂ), (Complex.ofRealCLM.analyticAt _).comp hg, by simpa using hg0, ?_⟩
    filter_upwards [hgn] with s hs
    rw [hs]
    simp

/-- `S` is the list of the zeros of `f ≠ 0` for `t` in `[0, 2π)`, each written as often as it occurs:
the order of the zero `t` of the real function `f` is the number of times that `t` occurs in `S`. -/
def RealZeros (f : Trig) (S : Multiset ℝ) : Prop :=
  f ≠ 0 ∧ (∀ t ∈ S, t ∈ Set.Ico 0 (2 * Real.pi)) ∧
    ∀ t ∈ Set.Ico 0 (2 * Real.pi), analyticOrderAt (fn f) t = S.count t

/-- `S` is the list of the common zeros of `f` and `g` for `t` in `[0, 2π)`, each written with the
smaller one of its two orders. -/
def CommonZeros (f g : Trig) (S : Multiset ℝ) : Prop :=
  (∀ t ∈ S, t ∈ Set.Ico 0 (2 * Real.pi)) ∧
    ∀ t ∈ Set.Ico 0 (2 * Real.pi),
      min (analyticOrderAt (fn f) t) (analyticOrderAt (fn g) t) = S.count t

theorem count_pt {S : Multiset ℝ} (hS : ∀ t ∈ S, t ∈ Set.Ico 0 (2 * Real.pi)) {t : ℝ}
    (ht : t ∈ Set.Ico 0 (2 * Real.pi)) : (S.map pt).count (pt t) = S.count t := by
  by_cases h : t ∈ S
  · exact Multiset.count_map_eq_count pt S (fun a ha b hb e => pt_inj (hS a ha) (hS b hb) e) t h
  · rw [Multiset.count_eq_zero_of_notMem h, Multiset.count_eq_zero_of_notMem]
    intro h1
    obtain ⟨s, hs, e⟩ := Multiset.mem_map.mp h1
    exact h (pt_inj (hS s hs) ht e ▸ hs)

/-- A list on the circle is known by its angles. -/
theorem circ_eq_iff {D : Multiset ℂ} {S : Multiset ℝ}
    (hS : ∀ t ∈ S, t ∈ Set.Ico 0 (2 * Real.pi)) :
    circ D = S.map pt ↔ ∀ t ∈ Set.Ico 0 (2 * Real.pi), D.count (pt t) = S.count t := by
  have hc (t : ℝ) : (circ D).count (pt t) = D.count (pt t) :=
    Multiset.count_filter_of_pos (p := (‖·‖ = 1)) (norm_pt t)
  constructor
  · intro h t ht
    rw [← hc, h, count_pt hS ht]
  · intro h
    ext a
    by_cases ha : ‖a‖ = 1
    · obtain ⟨t, ht, rfl⟩ := exists_pt ha
      rw [hc, h t ht, count_pt hS ht]
    · rw [Multiset.count_eq_zero_of_notMem fun h => ha (mem_circ.mp h).2,
        Multiset.count_eq_zero_of_notMem]
      intro h1
      obtain ⟨t, -, rfl⟩ := Multiset.mem_map.mp h1
      exact ha (norm_pt t)

theorem realZeros_iff {f : Trig} (hf : f ≠ 0) {S : Multiset ℝ}
    (hS : ∀ t ∈ S, t ∈ Set.Ico 0 (2 * Real.pi)) :
    RealZeros f S ↔ circ (zeros f) = S.map pt := by
  rw [circ_eq_iff hS, RealZeros, and_iff_right hf, and_iff_right hS]
  refine forall₂_congr fun t _ => ?_
  rw [isMult f hf, count_zeros hf (pt_ne t), Nat.cast_inj]

theorem commonZeros_iff {f g : Trig} (hf : f ≠ 0) (hg : g ≠ 0) {S : Multiset ℝ}
    (hS : ∀ t ∈ S, t ∈ Set.Ico 0 (2 * Real.pi)) :
    CommonZeros f g S ↔ circ (zeros f ∩ zeros g) = S.map pt := by
  rw [circ_eq_iff hS, CommonZeros, and_iff_right hS]
  refine forall₂_congr fun t _ => ?_
  rw [isMult f hf, isMult g hg, Multiset.count_inter, count_zeros hf (pt_ne t),
    count_zeros hg (pt_ne t), ← (Nat.mono_cast (α := ℕ∞)).map_min,
    Nat.cast_inj]

/-- The number of zeros is even. -/
theorem even_card {f : Trig} {S : Multiset ℝ} (h : RealZeros f S) : Even S.card := by
  have h1 := (realZeros_iff h.1 h.2.1).mp h
  rw [← Multiset.card_map pt, ← h1]
  exact (zeros_symm h.1).even_iff.mp (even_zeros h.1)

/-! ### The lists of some functions -/

theorem pt_zero : pt 0 = 1 := by simp [pt]

theorem pt_pi : pt Real.pi = -1 := Complex.exp_pi_mul_I

theorem pt_half : pt (Real.pi / 2) = Complex.I := by
  rw [pt]
  push_cast
  exact Complex.exp_pi_div_two_mul_I

theorem pt_three : pt (3 * Real.pi / 2) = -Complex.I := by
  rw [pt, show ((3 * Real.pi / 2 : ℝ) : ℂ) * Complex.I =
    Real.pi * Complex.I + Real.pi / 2 * Complex.I by push_cast; ring, Complex.exp_add,
    Complex.exp_pi_mul_I, Complex.exp_pi_div_two_mul_I]
  ring

theorem mem_zero : (0 : ℝ) ∈ Set.Ico 0 (2 * Real.pi) := ⟨le_rfl, Real.two_pi_pos⟩

theorem mem_half : Real.pi / 2 ∈ Set.Ico 0 (2 * Real.pi) := by
  constructor <;> linarith [Real.pi_pos]

theorem mem_pi : Real.pi ∈ Set.Ico 0 (2 * Real.pi) := by
  constructor <;> linarith [Real.pi_pos]

theorem mem_three : 3 * Real.pi / 2 ∈ Set.Ico 0 (2 * Real.pi) := by
  constructor <;> linarith [Real.pi_pos]

/-- The function of the chord from `e^{iα}` to `e^{iβ}` has these two zeros. -/
theorem isZeros_chord (α β : ℝ) :
    IsZeros (line (Real.cos ((α - β) / 2)) (-Real.cos ((α + β) / 2)) (-Real.sin ((α + β) / 2)))
      {pt α, pt β} :=
  (Zeros.two_zeros _ (pt_ne α) (pt_ne β)
    (div_ne_zero (by norm_num) (mul_ne_zero two_ne_zero (Complex.exp_ne_zero _)))
    (Zeros.on_circle α β).2).2.2

theorem isZeros_one_sub_cos : IsZeros (1 - cos 1 : Trig) {1, 1} := by
  have h := isZeros_chord 0 0
  rwa [pt_zero, show line (Real.cos ((0 - 0) / 2)) (-Real.cos ((0 + 0) / 2))
    (-Real.sin ((0 + 0) / 2)) = 1 - cos 1 by simp [line, sub_eq_add_neg]] at h

theorem isZeros_one_sub_sin : IsZeros (1 - sin 1 : Trig) {Complex.I, Complex.I} := by
  have h := isZeros_chord (Real.pi / 2) (Real.pi / 2)
  rwa [pt_half, show line (Real.cos ((Real.pi / 2 - Real.pi / 2) / 2))
    (-Real.cos ((Real.pi / 2 + Real.pi / 2) / 2)) (-Real.sin ((Real.pi / 2 + Real.pi / 2) / 2)) =
      1 - sin 1 by simp [line, sub_eq_add_neg]] at h

theorem isZeros_one_add_sin : IsZeros (1 + sin 1 : Trig) {-Complex.I, -Complex.I} := by
  have h := isZeros_chord (3 * Real.pi / 2) (3 * Real.pi / 2)
  have e : (3 * Real.pi / 2 + 3 * Real.pi / 2) / 2 = 3 * (Real.pi / 2) := by ring
  rwa [pt_three, e, cos_three, sin_three, show line (Real.cos ((3 * Real.pi / 2 -
    3 * Real.pi / 2) / 2)) (-0) (- -1) = 1 + sin 1 by simp [line]] at h

theorem ne_of_deg {f : Trig} (h : deg f = 1) : f ≠ 0 := Primes.ne_zero_of_deg (by omega)

theorem deg_one_sub_sin : deg (1 - sin 1 : Trig) = 1 := by
  rw [show 1 - sin 1 = line 1 0 (-1) by simp [line, sub_eq_add_neg]]
  exact deg_line (Or.inr (by norm_num))

theorem deg_one_add_sin : deg (1 + sin 1 : Trig) = 1 := by
  rw [show 1 + sin 1 = line 1 0 1 by simp [line]]
  exact deg_line (Or.inr one_ne_zero)

theorem deg_one_sub_cos : deg (1 - cos 1 : Trig) = 1 := by
  rw [show 1 - cos 1 = line 1 (-1) 0 by simp [line, sub_eq_add_neg]]
  exact deg_line (Or.inl (by norm_num))

theorem deg_third : deg (1 + cos 1 - sin 1 : Trig) = 1 := by
  rw [show 1 + cos 1 - sin 1 = line 1 1 (-1) by simp [line, sub_eq_add_neg]]
  exact deg_line (Or.inl one_ne_zero)

theorem zeros_eq {f : Trig} (hf : f ≠ 0) {Z : Multiset ℂ} (h : IsZeros f Z) : zeros f = Z :=
  (isZeros hf).unique h

theorem zeros_third : zeros (1 + cos 1 - sin 1) = {Complex.I, -1} := by
  have h : Complex.I ≠ -1 := fun h => by
    have := congrArg Complex.re h
    norm_num at this
  refine zeros_of deg_third h Complex.I_ne_zero (by norm_num) ?_ ?_ <;>
    rw [Subalgebra.coe_sub, Subalgebra.coe_add, map_sub, map_add, ev_cos, ev_sin] <;>
    simp only [Subalgebra.coe_one, map_one]
  · have := Complex.I_ne_zero
    rw [Complex.inv_I]
    field_simp
    ring
  · norm_num

/-! ### Common divisors -/

/-- `d` is a greatest common divisor of `a` and `b`: a common divisor that every common divisor
divides. -/
def IsGCD {R : Type*} [CommRing R] (d a b : R) : Prop :=
  d ∣ a ∧ d ∣ b ∧ ∀ e, e ∣ a → e ∣ b → e ∣ d

/-- `smaller-exponents`: the only positive greatest common divisor is `60`, `12`, `1` and `27` in the
four rows. The factorisations of the explanation are proved too. -/
theorem smaller_exponents :
    (∀ d : ℤ, 0 < d → (IsGCD d (2 ^ 3 * 3 * 5 ^ 2) (2 ^ 2 * 3 ^ 2 * 5) ↔ d = 60)) ∧
    (∀ d : ℤ, 0 < d → (IsGCD d 48 180 ↔ d = 12)) ∧
    (∀ d : ℤ, 0 < d → (IsGCD d 35 64 ↔ d = 1)) ∧
    (∀ d : ℤ, 0 < d → (IsGCD d 81 27 ↔ d = 27)) ∧
    ((2 : ℤ) ^ 2 * 3 * 5 = 60 ∧ (48 : ℤ) = 2 ^ 4 * 3 ∧ (180 : ℤ) = 2 ^ 2 * 3 ^ 2 * 5 ∧
      (12 : ℤ) = 2 ^ 2 * 3 ∧ (35 : ℤ) = 5 * 7 ∧ (64 : ℤ) = 2 ^ 6 ∧ (27 : ℤ) ∣ 81) := by
  have key (a b : ℤ) (n : ℕ) (hn : 0 < n) (h : Int.gcd a b = n) (d : ℤ) (hd : 0 < d) :
      IsGCD d a b ↔ d = n := by
    have g : IsGCD (n : ℤ) a b :=
      ⟨h ▸ Int.gcd_dvd_left _ _, h ▸ Int.gcd_dvd_right _ _, fun e h1 h2 => h ▸ Int.dvd_coe_gcd h1 h2⟩
    refine ⟨fun h1 => ?_, fun e => e ▸ g⟩
    exact Int.dvd_antisymm hd.le (by positivity) (g.2.2 d h1.1 h1.2.1) (h1.2.2 _ g.1 g.2.1)
  exact ⟨key _ _ 60 (by norm_num) (by norm_num), key _ _ 12 (by norm_num) (by norm_num),
    key _ _ 1 (by norm_num) (by norm_num), key _ _ 27 (by norm_num) (by norm_num), by norm_num⟩

/-- `divide-both`: `cos t`, `1 - sin t` and `5` divide both `cos² t` and `cos t (1 - sin t)` in `T`.
`1 + sin t`, `cos t (1 - sin t)` and `sin t` do not. The product, the values at `π/2` and `0` and the
zeros of the explanation are proved too: `1 + sin t` has a double zero at `-π/2`, `1 - sin t` has one at
`π/2`, `cos t` has simple zeros at both, and `cos t (1 - sin t)` has a simple one at `-π/2`. -/
theorem divide_both :
    IsRing ∧ IsMult ∧
    ((cos 1 ∣ cos 1 ^ 2 ∧ cos 1 ∣ cos 1 * (1 - sin 1)) ∧
      (1 - sin 1 ∣ cos 1 ^ 2 ∧ 1 - sin 1 ∣ cos 1 * (1 - sin 1)) ∧
      ¬ (1 + sin 1 ∣ cos 1 ^ 2 ∧ 1 + sin 1 ∣ cos 1 * (1 - sin 1)) ∧
      ¬ (cos 1 * (1 - sin 1) ∣ cos 1 ^ 2 ∧ cos 1 * (1 - sin 1) ∣ cos 1 * (1 - sin 1)) ∧
      ((5 : Trig) ∣ cos 1 ^ 2 ∧ (5 : Trig) ∣ cos 1 * (1 - sin 1)) ∧
      ¬ (sin 1 ∣ cos 1 ^ 2 ∧ sin 1 ∣ cos 1 * (1 - sin 1))) ∧
    cos 1 ^ 2 = (1 - sin 1) * (1 + sin 1) ∧
    (fn (cos 1 ^ 2) (Real.pi / 2) = 0 ∧ fn (cos 1 * (1 - sin 1)) (Real.pi / 2) = 0 ∧
      fn (sin 1) (Real.pi / 2) ≠ 0 ∧ fn (1 + sin 1) (Real.pi / 2) ≠ 0 ∧
      fn (sin 1) 0 = 0 ∧ fn (cos 1 ^ 2) 0 = 1) ∧
    (¬ 1 + sin 1 ∣ cos 1 * (1 - sin 1) ∧ ¬ 1 - sin 1 ∣ cos 1) ∧
    (IsZeros (1 + sin 1 : Trig) {-Complex.I, -Complex.I} ∧
      IsZeros (1 - sin 1 : Trig) {Complex.I, Complex.I} ∧
      IsZeros (cos 1) {Complex.I, -Complex.I} ∧
      IsZeros (cos 1 * (1 - sin 1) : Trig) {Complex.I, -Complex.I, Complex.I, Complex.I}) ∧
    (∀ f : Trig, f ≠ 0 → ∀ r : ℝ, r ≠ 0 → algebraMap ℝ Trig r ∣ f) := by
  have e : cos 1 ^ 2 = (1 - sin 1) * (1 + sin 1) := by linear_combination circle
  have c0 := ne_of_deg deg_cos_one
  have m0 := ne_of_deg deg_one_sub_sin
  have p0 := ne_of_deg deg_one_add_sin
  have zm := zeros_eq m0 isZeros_one_sub_sin
  have zp := zeros_eq p0 isZeros_one_add_sin
  have zg : zeros (cos 1 * (1 - sin 1)) = {Complex.I, -Complex.I, Complex.I, Complex.I} := by
    rw [zeros_mul c0 m0, zeros_cos, zm]
    rfl
  have ne := I_ne_neg
  have n1 : ¬ 1 + sin 1 ∣ cos 1 * (1 - sin 1) := by
    rw [dvd_iff p0 (mul_ne_zero c0 m0), zp, zg]
    intro h
    have := Multiset.le_iff_count.mp h (-Complex.I)
    simp [ne.symm] at this
  have n2 : ¬ 1 - sin 1 ∣ cos 1 := by
    rw [dvd_iff m0 c0, zm, zeros_cos]
    intro h
    have := Multiset.le_iff_count.mp h Complex.I
    simp [ne] at this
  have v0 : fn (cos 1 ^ 2) 0 = 1 := by simp [fn_cos_one]
  have s0 : fn (sin 1) 0 = 0 := by simp [fn_sin_one]
  refine ⟨isRing, isMult, ⟨⟨dvd_pow_self _ two_ne_zero, dvd_mul_right _ _⟩,
    ⟨⟨_, e⟩, dvd_mul_left _ _⟩, fun h => n1 h.2, fun h => n2 ?_,
    ⟨(isUnit_ofNat 5).dvd, (isUnit_ofNat 5).dvd⟩, fun h => ?_⟩, e,
    ⟨by simp [fn_cos_one], by simp [fn_cos_one], by simp [fn_sin_one], ?_, s0, v0⟩, ⟨n1, n2⟩,
    ⟨isZeros_one_add_sin, isZeros_one_sub_sin, zeros_cos ▸ isZeros c0,
      zg ▸ isZeros (mul_ne_zero c0 m0)⟩,
    fun f _ r hr => ((unit_iff _).mpr ⟨r, hr, rfl⟩).dvd⟩
  · rw [sq] at h
    exact (mul_dvd_mul_iff_left c0).mp h.1
  · have := fn_dvd h.1 s0
    rw [v0] at this
    exact one_ne_zero this
  · simp [fn_sin_one]

/-- `none-among-numbers`: among the numbers `a + b√-5`, `2` and `1 + √-5` divide both `6` and
`2(1 + √-5)`, no number has the size `12`, and the two numbers have no greatest common divisor. The
size respects products, and it is `36`, `24`, `4` and `6` for the four numbers. The size of a greatest
common divisor would be `12`. Here `⟨a, b⟩` is `a + b√-5`, and `norm` is the size `a² + 5b²`. -/
theorem none_among_numbers :
    ((⟨0, 1⟩ : ℤ√(-5)) ^ 2 = -5 ∧ ∀ a b : ℤ, (⟨a, b⟩ : ℤ√(-5)) = a + b * ⟨0, 1⟩) ∧
    (∀ x : ℤ√(-5), x.norm = x.re ^ 2 + 5 * x.im ^ 2) ∧
    (∀ x y : ℤ√(-5), (x * y).norm = x.norm * y.norm) ∧
    (((2 : ℤ√(-5)) ∣ 6 ∧ (2 : ℤ√(-5)) ∣ 2 * ⟨1, 1⟩) ∧
      ((⟨1, 1⟩ : ℤ√(-5)) ∣ 6 ∧ (⟨1, 1⟩ : ℤ√(-5)) ∣ 2 * ⟨1, 1⟩) ∧
      (¬ ∃ x : ℤ√(-5), x.norm = 12) ∧
      ¬ ∃ d : ℤ√(-5), IsGCD d 6 (2 * ⟨1, 1⟩)) ∧
    (6 : ℤ√(-5)) = ⟨1, 1⟩ * ⟨1, -1⟩ ∧
    ((6 : ℤ√(-5)).norm = 36 ∧ (2 * ⟨1, 1⟩ : ℤ√(-5)).norm = 24 ∧ (2 : ℤ√(-5)).norm = 4 ∧
      (⟨1, 1⟩ : ℤ√(-5)).norm = 6) ∧
    (∀ d : ℤ√(-5), IsGCD d 6 (2 * ⟨1, 1⟩) → d.norm = 12) := by
  have a1 : (2 : ℤ√(-5)) ∣ 6 := ⟨3, by decide⟩
  have a2 : (⟨1, 1⟩ : ℤ√(-5)) ∣ 6 := ⟨⟨1, -1⟩, by decide⟩
  have dv {x y : ℤ√(-5)} (h : x ∣ y) : x.norm ∣ y.norm := by
    obtain ⟨z, rfl⟩ := h
    exact ⟨z.norm, Zsqrtd.norm_mul _ _⟩
  have n : ¬ ∃ x : ℤ√(-5), x.norm = 12 := by
    rintro ⟨x, hx⟩
    rw [norm_eq] at hx
    have h1 : x.im < 2 := by nlinarith [sq_nonneg x.re]
    have h2 : -2 < x.im := by nlinarith [sq_nonneg x.re]
    have h3 : x.re < 4 := by nlinarith [sq_nonneg x.im]
    have h4 : -4 < x.re := by nlinarith [sq_nonneg x.im]
    generalize x.re = a at *
    generalize x.im = b at *
    interval_cases a <;> interval_cases b <;> omega
  have n6 : (6 : ℤ√(-5)).norm = 36 := by decide
  have n24 : (2 * ⟨1, 1⟩ : ℤ√(-5)).norm = 24 := by decide
  have m2 : (2 : ℤ√(-5)).norm = 4 := by decide
  have m6 : (⟨1, 1⟩ : ℤ√(-5)).norm = 6 := by decide
  have k (d : ℤ√(-5)) (h : IsGCD d 6 (2 * ⟨1, 1⟩)) : d.norm = 12 := by
    have h1 := dv h.1
    have h2 := dv h.2.1
    have h3 := dv (h.2.2 2 a1 (dvd_mul_right _ _))
    have h4 := dv (h.2.2 ⟨1, 1⟩ a2 (dvd_mul_left _ _))
    rw [n6] at h1
    rw [n24] at h2
    rw [m2] at h3
    rw [m6] at h4
    have h0 : 0 ≤ d.norm := Zsqrtd.norm_nonneg (by norm_num) d
    have h5 := Int.le_of_dvd (by norm_num) h2
    have h6 : d.norm = 0 ∨ d.norm = 12 ∨ d.norm = 24 := by omega
    rcases h6 with h6 | h6 | h6
    · rw [h6] at h2
      norm_num at h2
    · exact h6
    · rw [h6] at h1
      norm_num at h1
  exact ⟨⟨by decide, fun a b => by ext <;> simp⟩, norm_eq, Zsqrtd.norm_mul,
    ⟨⟨a1, dvd_mul_right _ _⟩, ⟨a2, dvd_mul_left _ _⟩, n, fun ⟨d, hd⟩ => n ⟨d, k d hd⟩⟩, by decide,
    ⟨n6, n24, m2, m6⟩, k⟩

/-! ### Count zeros -/

theorem deg_sin_three : deg (sin 3) = 3 := by
  have h : sin 3 = real 3 0 (fun _ => 0) fun k => if k = 3 then 1 else 0 := by
    simp [real]
  rw [h]
  exact isDegree.2.2.1 3 0 _ _ (by norm_num) (Or.inr (by simp))

/-- `count-the-zeros`: `sin 3t` has `6` zeros on the unit circle, `5 - 4 cos t` has `2` in the whole
plane and none on the circle, and `1 - cos t` has `2` on the circle. `Z` is the list of the zeros
`u ≠ 0`, each as often as it occurs; it is the list of the six numbers with `u⁶ = 1`, the list `2, 1/2`
and the list `1, 1`. The formulas of the explanation are proved, and `5 - 4 cos t ≥ 1` for real `t`. -/
theorem count_the_zeros :
    IsRing ∧
    (∀ (t : ℝ), fn (cos 1) t = Real.cos t) ∧
    ((cos 1 : A) = C (1 / 2) * (T 1 + T (-1)) ∧
      (sin 1 : A) = C (1 / (2 * Complex.I)) * (T 1 - T (-1))) ∧
    (∃ Z, IsZeros (sin 3) Z ∧ (Z.filter (‖·‖ = 1)).card = 6 ∧ Z.Nodup ∧ ∀ a, a ∈ Z ↔ a ^ 6 = 1) ∧
    (∃ Z, IsZeros (5 - 4 * cos 1 : Trig) Z ∧ Z.card = 2 ∧ (Z.filter (‖·‖ = 1)).card = 0 ∧
      Z = {2, 1 / 2}) ∧
    (∃ Z, IsZeros (1 - cos 1 : Trig) Z ∧ (Z.filter (‖·‖ = 1)).card = 2 ∧ Z = {1, 1}) ∧
    ((5 - 4 * cos 1 : Trig) : A) = C (-2) * T (-1) * (T 2 - C (5 / 2) * T 1 + 1) ∧
    ((1 - cos 1 : Trig) : A) = C (-1 / 2) * T (-1) * (T 1 - 1) ^ 2 ∧
    ∀ t, 1 ≤ fn (5 - 4 * cos 1) t := by
  have tt : (T 1 * T (-1) : A) = 1 := by rw [← LaurentPolynomial.T_add]; simp
  have t2 : (T 2 : A) = T 1 * T 1 := by rw [← LaurentPolynomial.T_add]; norm_num
  have c4 : (4 * C (1 / 2) : A) = 2 := by
    rw [← map_ofNat C 4, ← map_ofNat C 2, ← map_mul]
    norm_num
  have h5 : ((5 - 4 * cos 1 : Trig) : A) = C (-2) * T (-1) * (T 2 - C (5 / 2) * T 1 + 1) := by
    change (5 : A) - 4 * (C (1 / 2) * (T 1 + T (-1))) = _
    have c5 : (C (-2) * C (5 / 2) : A) = -5 := by
      rw [← map_mul, ← map_ofNat C 5, ← map_neg]
      norm_num
    have cm : (C (-2) : A) = -2 := by rw [map_neg, map_ofNat]
    rw [t2]
    linear_combination (-(T 1) - T (-1)) * c4 + T (-1) * T 1 * c5 - (T 1 + T (-1)) * cm -
      (C (-2) * T 1 + 5) * tt
  have h6 : ((5 - 4 * cos 1 : Trig) : A) =
      C (-2) * T (-1) * (T 1 - C 2) * (T 1 - C (1 / 2)) := by
    rw [h5, t2]
    have e1 : (C 2 * C (1 / 2) : A) = 1 := by rw [← map_mul]; norm_num
    have e2 : (C (5 / 2) : A) = C 2 + C (1 / 2) := by rw [← map_add]; norm_num
    rw [e2]
    linear_combination (-(C (-2) * T (-1))) * e1
  have h1 : ((1 - cos 1 : Trig) : A) = C (-1 / 2) * T (-1) * (T 1 - 1) ^ 2 := by
    change (1 : A) - C (1 / 2) * (T 1 + T (-1)) = _
    have e1 : (C (-1 / 2) : A) = -C (1 / 2) := by rw [← map_neg]; norm_num
    have e2 : (C (1 / 2) * 2 : A) = 1 := by rw [← map_ofNat C 2, ← map_mul]; norm_num
    rw [e1]
    linear_combination (C (1 / 2) * T 1 - 2 * C (1 / 2)) * tt - e2
  have z5 := (Zeros.two_zeros _ two_ne_zero (by norm_num) (by norm_num) h6).2.2
  refine ⟨isRing, fn_cos_one, ⟨rfl, rfl⟩, ⟨zeros (sin 3), ?_⟩, ⟨_, z5, by simp, ?_, rfl⟩,
    ⟨_, isZeros_one_sub_cos, ?_, rfl⟩, h5, h1, fun t => ?_⟩
  · have h0 : sin 3 ≠ 0 := Primes.ne_zero_of_deg (by rw [deg_sin_three]; norm_num)
    have hz (a : ℂ) (ha : a ≠ 0) : a ∈ zeros (sin 3) ↔ a ^ 6 = 1 := by
      rw [mem_zeros h0 ha, sin_coe, map_mul, map_sub, ev_C, ev_T, ev_T]
      have h2 : a ^ (3 : ℤ) - a ^ (-3 : ℤ) = (a ^ 6 - 1) * a ^ (-3 : ℤ) := by
        rw [zpow_neg]
        have : a ^ (3 : ℤ) = a ^ 3 := by norm_cast
        rw [this]
        field_simp
      rw [h2]
      simp [ha, sub_eq_zero]
    have hz' (a : ℂ) : a ∈ zeros (sin 3) ↔ a ^ 6 = 1 := by
      by_cases ha : a = 0
      · subst ha
        exact iff_of_false (zeros_symm h0).zero (by norm_num)
      · exact hz a ha
    have hc : (Polynomial.nthRootsFinset 6 (1 : ℂ)).card = 6 :=
      (Complex.isPrimitiveRoot_exp 6 (by norm_num)).card_nthRootsFinset
    have he : (Polynomial.nthRootsFinset 6 (1 : ℂ)).val = zeros (sin 3) := by
      refine Multiset.eq_of_le_of_card_le ?_ ?_
      · rw [Multiset.le_iff_subset (Finset.nodup _)]
        intro a ha
        exact (hz' a).mpr ((Polynomial.mem_nthRootsFinset (by norm_num) _).mp ha)
      · rw [card_zeros h0, deg_sin_three]
        exact hc.ge
    refine ⟨isZeros h0, ?_, he ▸ Finset.nodup _, hz'⟩
    rw [Multiset.filter_eq_self.mpr, ← he]
    · exact hc
    · intro a ha
      exact Complex.norm_eq_one_of_pow_eq_one ((hz' a).mp ha) (by norm_num)
  · rw [Multiset.card_eq_zero, Multiset.filter_eq_nil]
    intro a ha
    simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at ha
    rcases ha with rfl | rfl <;> norm_num
  · rw [Multiset.filter_eq_self.mpr (by simp)]
    simp
  · have : fn (5 - 4 * cos 1) t = 5 - 4 * Real.cos t := by
      simp [map_ofNat, fn_cos_one]
    rw [this]
    linarith [Real.cos_le_one t]

theorem ne_zero_two : (2 : Trig) ≠ 0 := (isUnit_ofNat 2).ne_zero

/-- `possible-lists`: the lists `0, 0` and `π/2, π`, the empty list and the list `0, π/2, π, 3π/2` are the
lists of the zeros of `1 - cos t`, `1 + cos t - sin t`, every constant other than `0` and also `2 + cos t`,
and `sin 2t`. No function in `T` other than `0` has the list `0, π/2, π` or `0, 0, π`, because the number of
zeros is always even. -/
theorem possible_lists :
    IsRing ∧
    ((¬ ∃ f, RealZeros f {0, Real.pi / 2, Real.pi}) ∧ (¬ ∃ f, RealZeros f {0, 0, Real.pi}) ∧
      (∃ f, RealZeros f {0, 0}) ∧ (∃ f, RealZeros f {Real.pi / 2, Real.pi}) ∧
      (∃ f, RealZeros f 0) ∧ ∃ f, RealZeros f {0, Real.pi / 2, Real.pi, 3 * Real.pi / 2}) ∧
    (∀ f S, RealZeros f S → Even S.card) ∧
    RealZeros (1 - cos 1) {0, 0} ∧ RealZeros (1 + cos 1 - sin 1) {Real.pi / 2, Real.pi} ∧
    (∀ r : ℝ, r ≠ 0 → RealZeros (algebraMap ℝ Trig r) 0) ∧ RealZeros (2 + cos 1) 0 ∧
    RealZeros (sin 2) {0, Real.pi / 2, Real.pi, 3 * Real.pi / 2} := by
  have a1 : RealZeros (1 - cos 1) {0, 0} := by
    have h0 := ne_of_deg deg_one_sub_cos
    rw [realZeros_iff h0 (by simp [Real.pi_pos]), zeros_eq h0 isZeros_one_sub_cos]
    simp [circ, pt_zero]
  have a2 : RealZeros (1 + cos 1 - sin 1) {Real.pi / 2, Real.pi} := by
    rw [realZeros_iff (ne_of_deg deg_third), zeros_third]
    · simp [circ, pt_half, pt_pi]
    · simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton]
      rintro t (rfl | rfl)
      exacts [mem_half, mem_pi]
  have a3 (r : ℝ) (hr : r ≠ 0) : RealZeros (algebraMap ℝ Trig r) 0 := by
    have hu : IsUnit (algebraMap ℝ Trig r) := (unit_iff _).mpr ⟨r, hr, rfl⟩
    rw [realZeros_iff hu.ne_zero (by simp), (isUnit_iff hu.ne_zero).mp hu]
    simp [circ]
  have a4 : RealZeros (2 + cos 1) 0 := by
    have h0 : 2 + cos 1 ≠ 0 := by
      refine ne_of_deg ?_
      rw [show 2 + cos 1 = line 2 1 0 by simp [line, map_ofNat (algebraMap ℝ Trig) 2]]
      exact deg_line (Or.inl one_ne_zero)
    rw [realZeros_iff h0 (by simp), Multiset.map_zero, Multiset.eq_zero_iff_forall_notMem]
    intro a ha
    obtain ⟨t, rfl⟩ := exists_angle (mem_circ.mp ha).2
    have h1 := (mem_circ_zeros h0 t).mp ha
    rw [← fn_apply, Complex.ofReal_eq_zero] at h1
    have h2 : fn (2 + cos 1) t = 2 + Real.cos t := by simp [map_ofNat, fn_cos_one]
    rw [h2] at h1
    linarith [Real.neg_one_le_cos t]
  have a5 : RealZeros (sin 2) {0, Real.pi / 2, Real.pi, 3 * Real.pi / 2} := by
    have h1 := ne_zero_two
    have h2 := mul_ne_zero h1 sin_ne
    have h0 : sin 2 ≠ 0 := by rw [sin_two]; exact mul_ne_zero h2 cos_ne
    rw [realZeros_iff h0]
    · rw [sin_two, zeros_mul h2 cos_ne, zeros_mul h1 sin_ne,
        (isUnit_iff h1).mp (isUnit_ofNat 2), zeros_sin, zeros_cos, zero_add, circ,
        Multiset.filter_eq_self.mpr (by simp)]
      simp only [Multiset.insert_eq_cons, Multiset.map_cons, Multiset.map_singleton, pt_zero,
        pt_half, pt_pi, pt_three, Multiset.cons_add, Multiset.singleton_add]
      rw [Multiset.cons_swap (-1) Complex.I]
    · simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton]
      rintro t (rfl | rfl | rfl | rfl)
      exacts [mem_zero, mem_half, mem_pi, mem_three]
  refine ⟨isRing, ⟨?_, ?_, ⟨_, a1⟩, ⟨_, a2⟩, ⟨_, a4⟩, ⟨_, a5⟩⟩, fun _ _ => even_card, a1, a2, a3,
    a4, a5⟩ <;>
  · rintro ⟨f, hf⟩
    have := even_card hf
    simp at this
    exact absurd this (by decide)

/-- Every list is a list of common zeros. -/
theorem exists_common {S : Multiset ℝ} (hS : ∀ t ∈ S, t ∈ Set.Ico 0 (2 * Real.pi)) :
    ∃ f g : Trig, f ≠ 0 ∧ g ≠ 0 ∧ CommonZeros f g S := by
  have h1 (E : Multiset ℝ) : ∀ a ∈ E.map pt, ‖a‖ = 1 := fun a ha => by
    obtain ⟨t, -, rfl⟩ := Multiset.mem_map.mp ha
    exact norm_pt t
  have key (E : Multiset ℝ) (he : Even E.card) : ∃ f : Trig, f ≠ 0 ∧ zeros f = E.map pt :=
    exists_of_symm (Symm.of_circle (h1 E)) (by rwa [Multiset.card_map])
  have fin (f g : Trig) (hf : f ≠ 0) (hg : g ≠ 0) (h : zeros f ∩ zeros g = S.map pt) :
      CommonZeros f g S := by
    rw [commonZeros_iff hf hg hS, h]
    exact Multiset.filter_eq_self.mpr (h1 S)
  by_cases he : Even S.card
  · obtain ⟨f, hf, hz⟩ := key S he
    exact ⟨f, f, hf, hf, fin f f hf hf (by rw [hz]; exact inf_idem _)⟩
  · have ho := (Nat.not_even_iff_odd.mp he).add_one
    obtain ⟨f, hf, hzf⟩ := key (S + {0}) (by simpa using ho)
    obtain ⟨g, hg, hzg⟩ := key (S + {Real.pi}) (by simpa using ho)
    refine ⟨f, g, hf, hg, fin f g hf hg ?_⟩
    rw [hzf, hzg, Multiset.map_add, Multiset.map_add, ← Multiset.add_inter_distrib,
      Multiset.map_singleton, Multiset.map_singleton, pt_zero, pt_pi,
      Multiset.inter_eq_zero_iff_disjoint.mpr (by simp; norm_num), add_zero]

/-- The three cases for a list `S` of common zeros. -/
theorem cases {f g : Trig} (hf : f ≠ 0) (hg : g ≠ 0) {S : Multiset ℝ} (h : CommonZeros f g S) :
    (Even S.card → ∃ d, IsGCD d f g) ∧ ((∃ p, ∀ t ∈ S, t = p) → ∃ d, IsGCD d f g) ∧
    (Odd S.card → (∃ p ∈ S, ∃ r ∈ S, p ≠ r) → ¬ ∃ d, IsGCD d f g) := by
  have hz := (commonZeros_iff hf hg h.1).mp h
  have hc : (circ (zeros f ∩ zeros g)).card = S.card := by rw [hz, Multiset.card_map]
  have ev (h1 : Even S.card) : ∃ d, IsGCD d f g := by
    obtain ⟨d, hd, -⟩ := even_case hf hg (by rwa [hc])
    exact ⟨d, hd⟩
  refine ⟨ev, fun ⟨p, hp⟩ => ?_, fun h1 ⟨p, hp, r, hr, hpr⟩ => ?_⟩
  · by_cases h1 : Even S.card
    · exact ev h1
    · refine (one_point hf hg (by rwa [hc, ← Nat.not_even_iff_odd]) (p := pt p) fun a ha => ?_).1
      rw [hz] at ha
      obtain ⟨t, ht, rfl⟩ := Multiset.mem_map.mp ha
      rw [hp t ht]
  · refine two_points hf hg (by rwa [hc]) (p := pt p) (r := pt r) ?_ ?_
      fun e => hpr (pt_inj (h.1 p hp) (h.1 r hr) e) <;> rw [hz] <;> exact Multiset.mem_map_of_mem _ ‹_›

/-- The lists of the common divisors are the parts of `S` with an even number of members. -/
theorem parts {f g : Trig} (hf : f ≠ 0) (hg : g ≠ 0) {S : Multiset ℝ} (h : CommonZeros f g S)
    (E : Multiset ℝ) : (∃ d, d ∣ f ∧ d ∣ g ∧ RealZeros d E) ↔ E ≤ S ∧ Even E.card := by
  have hz := (commonZeros_iff hf hg h.1).mp h
  constructor
  · rintro ⟨d, h1, h2, h3⟩
    refine ⟨?_, even_card h3⟩
    have h4 := (common_iff hf hg h3.1).mp ⟨h1, h2⟩
    rw [Multiset.le_iff_count]
    intro t
    by_cases ht : t ∈ E
    · have h5 := Multiset.le_iff_count.mp (Multiset.filter_le_filter (‖·‖ = 1) h4) (pt t)
      change (circ (zeros d)).count _ ≤ (circ (zeros f ∩ zeros g)).count _ at h5
      rwa [(realZeros_iff h3.1 h3.2.1).mp h3, hz, count_pt h3.2.1 (h3.2.1 t ht),
        count_pt h.1 (h3.2.1 t ht)] at h5
    · rw [Multiset.count_eq_zero_of_notMem ht]
      exact Nat.zero_le _
  · rintro ⟨h1, h2⟩
    have hE : ∀ t ∈ E, t ∈ Set.Ico 0 (2 * Real.pi) := fun t ht => h.1 t (Multiset.mem_of_le h1 ht)
    have hn : ∀ a ∈ E.map pt, ‖a‖ = 1 := fun a ha => by
      obtain ⟨t, -, rfl⟩ := Multiset.mem_map.mp ha
      exact norm_pt t
    obtain ⟨d, hd, hzd⟩ := exists_of_symm (Symm.of_circle hn) (by rwa [Multiset.card_map])
    obtain ⟨h3, h4⟩ := (common_iff hf hg hd).mpr (by
      rw [hzd]
      exact (Multiset.map_le_map h1).trans (hz ▸ Multiset.filter_le _ _))
    refine ⟨d, h3, h4, (realZeros_iff hd hE).mpr ?_⟩
    rw [hzd]
    exact Multiset.filter_eq_self.mpr hn

/-- `exists-or-not`: any two functions in `T` other than `0` with the common zeros `0, π`, with
`0, 0, 0`, with `π/2` or with none have a greatest common divisor. Any two with `0, 0, π` or `0, π/2, π`
have none. There are such functions for every list. The common divisors take exactly the parts with an even
number of members. In the third case these are, besides the empty one, `0, 0` and `0, π`, and in the
fifth there are three with two members; none of them contains another. -/
theorem exists_or_not :
    IsRing ∧
    ((∀ f g, f ≠ 0 → g ≠ 0 → CommonZeros f g {0, Real.pi} → ∃ d, IsGCD d f g) ∧
      (∀ f g, f ≠ 0 → g ≠ 0 → CommonZeros f g {0, 0, 0} → ∃ d, IsGCD d f g) ∧
      (∀ f g, f ≠ 0 → g ≠ 0 → CommonZeros f g {0, 0, Real.pi} → ¬ ∃ d, IsGCD d f g) ∧
      (∀ f g, f ≠ 0 → g ≠ 0 → CommonZeros f g {Real.pi / 2} → ∃ d, IsGCD d f g) ∧
      (∀ f g, f ≠ 0 → g ≠ 0 → CommonZeros f g {0, Real.pi / 2, Real.pi} → ¬ ∃ d, IsGCD d f g) ∧
      ∀ f g, f ≠ 0 → g ≠ 0 → CommonZeros f g 0 → ∃ d, IsGCD d f g) ∧
    (∀ S : Multiset ℝ, (∀ t ∈ S, t ∈ Set.Ico 0 (2 * Real.pi)) →
      ∃ f g : Trig, f ≠ 0 ∧ g ≠ 0 ∧ CommonZeros f g S) ∧
    (∀ f g S, f ≠ 0 → g ≠ 0 → CommonZeros f g S → ∀ E : Multiset ℝ,
      (∃ d, d ∣ f ∧ d ∣ g ∧ RealZeros d E) ↔ E ≤ S ∧ Even E.card) ∧
    (∀ E : Multiset ℝ, E ≤ {0, 0, Real.pi} ∧ E.card = 2 ↔ E = {0, 0} ∨ E = {0, Real.pi}) ∧
    (∀ E : Multiset ℝ, E ≤ {0, Real.pi / 2, Real.pi} ∧ E.card = 2 ↔
      E = {0, Real.pi / 2} ∨ E = {0, Real.pi} ∨ E = {Real.pi / 2, Real.pi}) := by
  have hp := Real.pi_pos
  have two (a b c : ℝ) (E : Multiset ℝ) : E ≤ {a, b, c} ∧ E.card = 2 ↔
      E = {a, b} ∨ E = {a, c} ∨ E = {b, c} := by
    rw [← Multiset.mem_powersetCard]
    simp only [Multiset.insert_eq_cons, ← Multiset.cons_zero, Multiset.powersetCard_cons,
      Multiset.powersetCard_zero_left, Multiset.powersetCard_zero_right, Multiset.mem_add,
      Multiset.mem_map]
    simp [or_comm, or_assoc, eq_comm]
  refine ⟨isRing, ⟨fun f g hf hg h => (cases hf hg h).1 (by simp),
    fun f g hf hg h => (cases hf hg h).2.1 ⟨0, by simp⟩,
    fun f g hf hg h => (cases hf hg h).2.2 (by simp; decide)
      ⟨0, by simp, Real.pi, by simp, hp.ne⟩,
    fun f g hf hg h => (cases hf hg h).2.1 ⟨Real.pi / 2, by simp⟩,
    fun f g hf hg h => (cases hf hg h).2.2 (by simp; decide)
      ⟨0, by simp, Real.pi, by simp, hp.ne⟩,
    fun f g hf hg h => (cases hf hg h).1 (by simp)⟩, fun _ => exists_common,
    fun f g S hf hg h => parts hf hg h, fun E => ?_, two _ _ _⟩
  rw [two]
  simp

end

end Arche.Drills.Items.OddNumber
