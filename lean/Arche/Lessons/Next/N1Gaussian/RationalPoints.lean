import Arche.Lessons.Next.N1Gaussian.Directions

/-! # The rational points of the circle -/

namespace Arche.Lessons.Next.N1Gaussian.RationalPoints
open Arche.Gauss Complex ComplexConjugate Directions

/-- `z = u + vi` with rational `u`, `v` and `u² + v² = 1`. -/
def OnC (z : ℂ) : Prop := ∃ u v : ℚ, z = u + v * I ∧ u ^ 2 + v ^ 2 = 1

/-- The complex numbers with rational coordinates. -/
def K : Subfield ℂ where
  carrier := {z | ∃ u v : ℚ, z = u + v * I}
  zero_mem' := ⟨0, 0, by simp⟩
  one_mem' := ⟨1, 0, by simp⟩
  add_mem' := by
    rintro _ _ ⟨a, b, rfl⟩ ⟨c, d, rfl⟩
    exact ⟨a + c, b + d, by push_cast; ring⟩
  neg_mem' := by
    rintro _ ⟨a, b, rfl⟩
    exact ⟨-a, -b, by push_cast; ring⟩
  mul_mem' := by
    rintro _ _ ⟨a, b, rfl⟩ ⟨c, d, rfl⟩
    exact ⟨a * c - b * d, a * d + b * c, by push_cast; linear_combination (b * d : ℂ) * I_sq⟩
  inv_mem' := by
    rintro _ ⟨a, b, rfl⟩
    refine ⟨a / (a ^ 2 + b ^ 2), -b / (a ^ 2 + b ^ 2), ?_⟩
    have n : normSq (a + b * I : ℂ) = (a ^ 2 + b ^ 2 : ℝ) := by
      have := normSq_add_mul_I (a : ℝ) (b : ℝ)
      exact_mod_cast this
    have c : conj (a + b * I : ℂ) = a - b * I := by
      have h : ∀ q : ℚ, conj (q : ℂ) = q := fun q => by exact_mod_cast conj_ofReal (q : ℝ)
      rw [map_add, map_mul, conj_I, h, h]; ring
    rw [inv_def, n, c]
    push_cast; ring

theorem normSq_rat (u v : ℚ) : normSq (u + v * I : ℂ) = ((u ^ 2 + v ^ 2 : ℚ) : ℝ) := by
  have := normSq_add_mul_I (u : ℝ) (v : ℝ)
  exact_mod_cast this

/-- The points of `C` have rational coordinates and absolute value `1`. -/
theorem onC_iff (z : ℂ) : OnC z ↔ z ∈ K ∧ ‖z‖ = 1 := by
  have sq : ∀ z : ℂ, ‖z‖ = 1 ↔ normSq z = 1 := fun z => by
    rw [normSq_eq_norm_sq, pow_eq_one_iff_of_nonneg (norm_nonneg z) two_ne_zero]
  constructor
  · rintro ⟨u, v, rfl, h⟩
    exact ⟨⟨u, v, rfl⟩, by rw [sq, normSq_rat, h]; norm_num⟩
  · rintro ⟨⟨u, v, rfl⟩, h⟩
    rw [sq, normSq_rat] at h
    exact ⟨u, v, rfl, by exact_mod_cast h⟩

theorem gauss_mem (w : G) : (w : ℂ) ∈ K := ⟨w.re, w.im, by simp [GaussianInt.toComplex_def]⟩

/-- Step 1: `C` is a group under multiplication. -/
def C : Subgroup ℂˣ where
  carrier := {z | OnC z}
  one_mem' := (onC_iff _).mpr ⟨one_mem K, by simp⟩
  mul_mem' {a b} ha hb := by
    have ha := (onC_iff _).mp ha
    have hb := (onC_iff _).mp hb
    exact (onC_iff _).mpr ⟨mul_mem ha.1 hb.1, by simp [ha.2, hb.2]⟩
  inv_mem' {a} ha := by
    have ha := (onC_iff _).mp ha
    exact (onC_iff _).mpr ⟨by simpa using inv_mem ha.1, by simp [ha.2]⟩

/-- Step 1: a point of `C` is a Gaussian integer divided by a positive integer. -/
theorem quotient {s : ℂ} (hs : OnC s) : ∃ (w : G) (d : ℕ), 0 < d ∧ w ≠ 0 ∧ s = w / d := by
  have s0 : s ≠ 0 := fun h => by have := ((onC_iff s).mp hs).2; simp [h] at this
  obtain ⟨u, v, rfl, -⟩ := hs
  have a : (u : ℂ) * u.den = u.num := by exact_mod_cast u.mul_den_eq_num
  have b : (v : ℂ) * v.den = v.num := by exact_mod_cast v.mul_den_eq_num
  have hu : (u.den : ℂ) ≠ 0 := by exact_mod_cast u.den_ne_zero
  have hv : (v.den : ℂ) ≠ 0 := by exact_mod_cast v.den_ne_zero
  have e : (u + v * I : ℂ) = ((⟨u.num * v.den, v.num * u.den⟩ : G) : ℂ) / (u.den * v.den : ℕ) := by
    rw [GaussianInt.toComplex_def']
    push_cast
    rw [eq_div_iff (mul_ne_zero hu hv)]
    linear_combination (v.den : ℂ) * a + (u.den : ℂ) * I * b
  exact ⟨_, _, Nat.mul_pos u.pos v.pos, fun h => s0 (by rw [e, h]; simp), e⟩

/-- Step 1: different points of the circle have different directions. -/
theorem circle_inj {s s' : ℂ} (h : ‖s‖ = 1) (h' : ‖s'‖ = 1) (d : SameDir s s') : s = s' := by
  obtain ⟨t, ht, rfl⟩ := d
  rw [norm_mul, h', mul_one, norm_real, Real.norm_of_nonneg ht.le] at h
  simp [h]

/-- Step 2: the direction of `w` comes from `C` exactly if `N(w)` is a square. -/
theorem step2 {w : G} (hw : w ≠ 0) : (∃ s, OnC s ∧ SameDir s w) ↔ IsSquare w.norm := by
  have w0 := coe_ne hw
  have n0 : ‖(w : ℂ)‖ ≠ 0 := norm_ne_zero_iff.mpr w0
  have key : ((w.norm : ℤ) : ℝ) = ‖(w : ℂ)‖ ^ 2 := by
    rw [GaussianInt.intCast_real_norm, normSq_eq_norm_sq]
  constructor
  · rintro ⟨s, hs, d⟩
    have hs' := (onC_iff s).mp hs
    -- the point with this direction is `w / |w|`
    have e : s = w / (‖(w : ℂ)‖ : ℝ) := by
      refine circle_inj hs'.2 (by simp [n0]) (d.trans ⟨‖(w : ℂ)‖, by positivity, ?_⟩)
      have : ((‖(w : ℂ)‖ : ℝ) : ℂ) ≠ 0 := by exact_mod_cast n0
      field_simp
    obtain ⟨u, v, hs, -⟩ := hs
    have c : (w : ℂ) = (‖(w : ℂ)‖ : ℝ) * (u + v * I) := by
      have : ((‖(w : ℂ)‖ : ℝ) : ℂ) ≠ 0 := by exact_mod_cast n0
      rw [← hs, e]; field_simp
    have cr : (w.re : ℝ) = ‖(w : ℂ)‖ * u := by
      have := congrArg re c
      rw [re_ofReal_mul] at this
      simpa [GaussianInt.intCast_re] using this
    have ci : (w.im : ℝ) = ‖(w : ℂ)‖ * v := by
      have := congrArg im c
      rw [im_ofReal_mul] at this
      simpa [GaussianInt.intCast_im] using this
    -- `|w|` is rational, because one coordinate is not `0`
    obtain ⟨r, hr⟩ : ∃ r : ℚ, ‖(w : ℂ)‖ = r := by
      by_cases hu : (u : ℝ) = 0
      · have hv : (v : ℝ) ≠ 0 := fun hv => hw (by
          rw [hu, mul_zero] at cr; rw [hv, mul_zero] at ci
          exact Zsqrtd.ext (by exact_mod_cast cr) (by exact_mod_cast ci))
        exact ⟨w.im / v, by push_cast; rw [ci]; field_simp⟩
      · exact ⟨w.re / u, by push_cast; rw [cr]; field_simp⟩
    rw [hr] at key
    exact Rat.isSquare_intCast_iff.mp ⟨r, by rw [← sq]; exact_mod_cast key⟩
  · rintro ⟨r, hr⟩
    have e : ‖(w : ℂ)‖ = ((|r| : ℤ) : ℝ) := by
      rw [← sq_eq_sq₀ (norm_nonneg _) (by positivity), ← key, hr]
      push_cast; rw [sq_abs, sq]
    refine ⟨w / ((|r| : ℤ) : ℂ), (onC_iff _).mpr
      ⟨div_mem (gauss_mem w) (intCast_mem K _), ?_⟩, ?_⟩
    · rw [norm_div, norm_intCast, e, ← Int.cast_abs, abs_abs, div_self]
      rw [← e]; exact n0
    · have p : (0 : ℝ) < ((|r| : ℤ) : ℝ) := by rw [← e]; positivity
      exact ⟨((|r| : ℤ) : ℝ)⁻¹, inv_pos.mpr p, by rw [ofReal_inv, ofReal_intCast, div_eq_inv_mul]⟩

/-- The rational number `∏ p^{n_p}`. -/
def A (n : P1 →₀ ℤ) : ℚ := n.prod fun p k => ((p : ℕ) : ℚ) ^ k

theorem A_pos (n : P1 →₀ ℤ) : 0 < A n :=
  Finset.prod_pos fun p _ => zpow_pos (by exact_mod_cast p.2.1.pos) _

/-- The exponent of a prime number `l` in `∏ p^{n_p}`. -/
theorem val_A (l : ℕ) [Fact l.Prime] (n : P1 →₀ ℤ) :
    padicValRat l (A n) = ∑ p ∈ n.support, if (p : ℕ) = l then n p else 0 := by
  classical
  unfold A Finsupp.prod
  induction n.support using Finset.induction_on with
  | empty => simp
  | insert p s hp ih =>
    have ne : ∀ p : P1, ((p : ℕ) : ℚ) ^ n p ≠ 0 := fun p =>
      zpow_ne_zero _ (by exact_mod_cast p.2.1.ne_zero)
    rw [Finset.prod_insert hp, Finset.sum_insert hp,
      padicValRat.mul (ne p) (Finset.prod_ne_zero_iff.mpr fun q _ => ne q), ih, padicValRat.zpow]
    congr 1
    split_ifs with h
    · rw [h, padicValRat.self (Fact.out : l.Prime).one_lt, mul_one]
    · have := (Nat.coprime_primes (Fact.out : l.Prime) p.2.1).mpr (Ne.symm h)
      rw [padicValRat.of_nat, multiplicity_eq_zero_of_not_dvd
        (fun d => h ((Nat.prime_dvd_prime_iff_eq Fact.out p.2.1).mp d).symm)]
      simp

/-- Step 3: `t² 2^e ∏ p^{n_p}` is the square of a rational number exactly if `e` and all `n_p` are
even. -/
theorem square_iff {t : ℚ} (ht : t ≠ 0) (e : ℤ) (n : P1 →₀ ℤ) :
    IsSquare (t ^ 2 * 2 ^ e * A n) ↔ Even e ∧ ∀ p, Even (n p) := by
  classical
  have val : ∀ (l : ℕ) [Fact l.Prime], padicValRat l (t ^ 2 * 2 ^ e * A n) =
      2 * padicValRat l t + e * padicValRat l 2 + padicValRat l (A n) := fun l _ => by
    rw [padicValRat.mul (by positivity) (A_pos n).ne', padicValRat.mul (by positivity)
      (by positivity), padicValRat.pow, padicValRat.zpow]
    push_cast; ring
  constructor
  · rintro ⟨r, hr⟩
    have r0 : r ≠ 0 := fun h => by
      have : t ^ 2 * 2 ^ e * A n ≠ 0 := mul_ne_zero (by positivity) (A_pos n).ne'
      exact this (by rw [hr, h, mul_zero])
    have ev : ∀ (l : ℕ) [Fact l.Prime], Even (e * padicValRat l 2 + padicValRat l (A n)) :=
      fun l _ => by
        have := val l
        rw [hr, padicValRat.mul r0 r0] at this
        exact ⟨padicValRat l r - padicValRat l t, by linarith⟩
    constructor
    · have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
      have := ev 2
      rw [val_A, Finset.sum_eq_zero, add_zero] at this
      · have two : padicValRat 2 (2 : ℚ) = 1 := by
          exact_mod_cast padicValRat.self (p := 2) (by norm_num)
        rwa [two, mul_one] at this
      · intro p _
        have := p.2.2
        rw [ite_eq_right (by omega)]
    · intro p
      have : Fact (p : ℕ).Prime := ⟨p.2.1⟩
      have := ev p
      have two : padicValRat p (2 : ℚ) = 0 := by
        have h2 : ¬ (p : ℕ) ∣ 2 := fun d => by
          have := (Nat.prime_dvd_prime_iff_eq p.2.1 Nat.prime_two).mp d
          have := p.2.2
          omega
        have := padicValRat.of_nat (p := p) (n := 2)
        rw [multiplicity_eq_zero_of_not_dvd h2] at this
        exact_mod_cast this
      rw [val_A, two, mul_zero, zero_add] at this
      have s : (∑ q ∈ n.support, if (q : ℕ) = p then n q else 0) = n p := by
        simp_rw [← Subtype.ext_iff]
        rw [Finset.sum_ite_eq']
        split_ifs with h
        · rfl
        · exact (Finsupp.notMem_support_iff.mp h).symm
      rwa [s] at this
  · rintro ⟨⟨a, rfl⟩, h⟩
    choose m hm using h
    refine ⟨t * 2 ^ a * ∏ p ∈ n.support, ((p : ℕ) : ℚ) ^ m p, ?_⟩
    have : A n = (∏ p ∈ n.support, ((p : ℕ) : ℚ) ^ m p) * ∏ p ∈ n.support, ((p : ℕ) : ℚ) ^ m p := by
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun p _ => ?_
      rw [← zpow_add₀ (by exact_mod_cast p.2.1.ne_zero), ← hm]
    rw [this, zpow_add₀ two_ne_zero]
    ring

/-- The product `i^k ∏ (π_p / π̄_p)^{m_p}`. -/
noncomputable def point (π : P1 → G) (k : ℤ) (m : P1 →₀ ℤ) : ℂ :=
  I ^ k * m.prod fun p j => ((π p : ℂ) / conj (π p : ℂ)) ^ j

section
variable {π : P1 → G} (hπ : NormChoice π)
include hπ

theorem conj_ne (p : P1) : conj (π p : ℂ) ≠ 0 := by simpa using pi_ne hπ p

theorem normSq_product (e : ℤ) (n : P1 →₀ ℤ) :
    normSq (product π e n) = ((2 ^ e * A n : ℚ) : ℝ) := by
  have h2 : normSq (1 + I) = 2 := by
    have := normSq_add_mul_I 1 1
    norm_num at this
    exact this
  have hp : ∀ p, normSq (π p : ℂ) = (p : ℕ) := fun p => by
    rw [← GaussianInt.intCast_real_norm, hπ p]; norm_cast
  rw [product, A, map_mul, map_zpow₀, h2, Finsupp.prod, Finsupp.prod, map_prod]
  push_cast
  simp_rw [map_zpow₀, hp]

omit hπ in
theorem product_mem (e : ℤ) (n : P1 →₀ ℤ) : product π e n ∈ K :=
  mul_mem (zpow_mem (add_mem (one_mem K) ⟨0, 1, by simp⟩) e)
    (prod_mem fun p _ => zpow_mem (gauss_mem _) _)

/-- Step 3: the positive number `t` is rational, and this gives the formula for the norm. -/
theorem step3 {w : G} {e : ℤ} {n : P1 →₀ ℤ} (h : SameDir (w : ℂ) (product π e n)) :
    (∃ t : ℚ, 0 < t ∧ (w : ℂ) = t * product π e n ∧ (w.norm : ℚ) = t ^ 2 * 2 ^ e * A n) ∧
      (IsSquare w.norm ↔ Even e ∧ ∀ p, Even (n p)) := by
  have ex : ∃ t : ℚ, 0 < t ∧ (w : ℂ) = t * product π e n ∧
      (w.norm : ℚ) = t ^ 2 * 2 ^ e * A n := by
    obtain ⟨t, ht, h⟩ := h
    have tK : (t : ℂ) ∈ K := by
      rw [eq_div_of_mul_eq (product_ne hπ e n) h.symm]
      exact div_mem (gauss_mem w) (product_mem e n)
    obtain ⟨r, s, hr⟩ := tK
    have tr : t = r := by simpa using congrArg re hr
    subst tr
    refine ⟨r, by exact_mod_cast ht, by exact_mod_cast h, ?_⟩
    have := congrArg normSq h
    rw [← GaussianInt.intCast_real_norm, map_mul, normSq_product hπ, normSq_ofReal] at this
    have : ((w.norm : ℚ) : ℝ) = ((r * r * (2 ^ e * A n) : ℚ) : ℝ) := by
      push_cast at this ⊢; exact this
    rw [Rat.cast_injective this]; ring
  refine ⟨ex, ?_⟩
  obtain ⟨t, ht, -, h⟩ := ex
  rw [← square_iff ht.ne', ← h, Rat.isSquare_intCast_iff]

theorem point_add (k k' : ℤ) (m m' : P1 →₀ ℤ) :
    point π (k + k') (m + m') = point π k m * point π k' m' := by
  classical
  unfold point
  rw [zpow_add₀ I_ne_zero, Finsupp.prod_add_index' (by simp)
    (fun p a b => zpow_add₀ (div_ne_zero (pi_ne hπ p) (conj_ne hπ p)) a b)]
  ring

theorem point_onC (k : ℤ) (m : P1 →₀ ℤ) : OnC (point π k m) := by
  refine (onC_iff _).mpr ⟨mul_mem (zpow_mem (show I ∈ K from ⟨0, 1, by simp⟩) k) (prod_mem fun p _ => zpow_mem
    (div_mem (gauss_mem _) ?_) _), ?_⟩
  · rw [← GaussianInt.toComplex_star]; exact gauss_mem _
  · rw [point, norm_mul, norm_zpow, norm_I, one_zpow, one_mul, Finsupp.prod, norm_prod]
    refine Finset.prod_eq_one fun p _ => ?_
    rw [norm_zpow, norm_div, norm_conj, div_self (norm_ne_zero_iff.mpr (pi_ne hπ p)), one_zpow]

/-- Step 4: `(1+i)²` has the direction of `i`, and `π_p²` that of `π_p²/p = π_p/π̄_p`. -/
theorem point_dir (k : ℤ) (m : P1 →₀ ℤ) :
    SameDir (point π k m) (product π (2 * k) ((2 : ℤ) • m)) := by
  classical
  have gen : ∀ p, SameDir ((π p : ℂ) / conj (π p : ℂ)) ((π p : ℂ) ^ (2 : ℤ)) := fun p => by
    refine ⟨((p : ℕ) : ℝ)⁻¹, by have := p.2.1.pos; positivity, ?_⟩
    have h := pi_mul_conj hπ p
    have p0 : ((p : ℕ) : ℂ) ≠ 0 := by exact_mod_cast p.2.1.ne_zero
    have c0 := conj_ne hπ p
    push_cast
    rw [zpow_two, div_eq_iff c0, inv_mul_eq_div, div_mul_eq_mul_div, eq_div_iff p0, ← h]
    ring
  have hI : SameDir I ((1 + I) ^ (2 : ℤ)) := by
    have : (1 + I : ℂ) ^ (2 : ℤ) = 2 * I := by exact_mod_cast sq_one_add_I
    rw [this]; exact ⟨1 / 2, by norm_num, by push_cast; ring⟩
  induction m using Finsupp.induction with
  | zero =>
    rw [smul_zero, product_left, zpow_mul]
    simpa [point] using hI.zpow k
  | single_add p j m _ _ ih =>
    rw [← zero_add k, point_add hπ, smul_add, mul_add, product_add hπ]
    refine SameDir.mul ?_ ih
    rw [mul_zero, Finsupp.smul_single, product_single, smul_eq_mul, zpow_mul]
    simpa [point] using (gen p).zpow j

/-- Step 4: which products agree. -/
theorem point_eq_iff {k k' : ℤ} {m m' : P1 →₀ ℤ} :
    point π k m = point π k' m' ↔ m = m' ∧ 4 ∣ k - k' := by
  have s : point π k m = point π k' m' ↔ SameDir (product π (2 * k) ((2 : ℤ) • m))
      (product π (2 * k') ((2 : ℤ) • m')) := by
    constructor
    · intro h; exact (point_dir hπ k m).symm.trans (h ▸ point_dir hπ k' m')
    · intro h
      exact circle_inj ((onC_iff _).mp (point_onC hπ k m)).2 ((onC_iff _).mp (point_onC hπ k' m')).2
        (((point_dir hπ k m).trans h).trans (point_dir hπ k' m').symm)
  rw [s, same_iff hπ]
  refine and_congr ⟨fun h => ?_, fun h => h ▸ rfl⟩ (by omega)
  ext p
  have := DFunLike.congr_fun h p
  simp only [smul_apply, smul_eq_mul] at this
  omega

/-- Step 4: the elements of `C` have even exponents, so each is one of the products. -/
theorem point_surj {s : ℂ} (hs : OnC s) : ∃ k m, s = point π k m := by
  obtain ⟨w, d, hd, hw, e⟩ := quotient hs
  have sw : SameDir s w := ⟨(d : ℝ)⁻¹, by positivity, by rw [e]; push_cast; rw [div_eq_inv_mul]⟩
  obtain ⟨f, n, h⟩ := step1 hπ w hw
  obtain ⟨⟨k, rfl⟩, hn⟩ := (step3 hπ h).2.mp ((step2 hw).mp ⟨s, hs, sw⟩)
  have hm : n = (2 : ℤ) • n.mapRange (· / 2) (by simp) := by
    ext p
    obtain ⟨j, hj⟩ := hn p
    simp only [smul_apply, Finsupp.mapRange_apply, smul_eq_mul]
    omega
  refine ⟨k, n.mapRange (· / 2) (by simp), circle_inj ((onC_iff s).mp hs).2
    ((onC_iff _).mp (point_onC hπ _ _)).2 ((sw.trans h).trans ?_)⟩
  have := (point_dir hπ k (n.mapRange (· / 2) (by simp))).symm
  rwa [← hm, two_mul] at this

theorem unique_product {s : ℂ} (hs : OnC s) :
    ∃! x : Fin 4 × (P1 →₀ ℤ), s = point π (x.1 : ℕ) x.2 := by
  obtain ⟨k, m, rfl⟩ := point_surj hπ hs
  refine ⟨(⟨(k % 4).toNat, by omega⟩, m), (point_eq_iff hπ).mpr ⟨rfl, ?_⟩, ?_⟩
  · simp only; omega
  · rintro ⟨f, m'⟩ h
    obtain ⟨rfl, d⟩ := (point_eq_iff hπ).mp h
    ext1
    · apply Fin.ext
      have := f.2
      simp only at d ⊢
      omega
    · rfl

theorem group_iso : ∃ φ : Multiplicative (ZMod 4 × (P1 →₀ ℤ)) ≃* C,
    ∀ (k : ℤ) (m : P1 →₀ ℤ), ((φ (.ofAdd ((k : ZMod 4), m)) : ℂˣ) : ℂ) = point π k m := by
  have ne : ∀ k m, point π k m ≠ 0 := fun k m h => by
    have := ((onC_iff _).mp (point_onC hπ k m)).2
    simp [h] at this
  have rep : ∀ e : ZMod 4, ((e.cast : ℤ) : ZMod 4) = e := fun e => ZMod.intCast_zmod_cast e
  let f : ZMod 4 × (P1 →₀ ℤ) → C := fun x => ⟨Units.mk0 (point π x.1.cast x.2) (ne _ _),
    point_onC hπ _ _⟩
  have hf : ∀ (k : ℤ) m, ((f (k, m) : ℂˣ) : ℂ) = point π k m := fun k m =>
    (point_eq_iff hπ).mpr ⟨rfl, (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ 4).mp (rep k).symm⟩
  let F : Multiplicative (ZMod 4 × (P1 →₀ ℤ)) →* C := MonoidHom.mk' (fun x => f x.toAdd) (by
    intro x y
    obtain ⟨⟨a, n⟩, rfl⟩ := Multiplicative.ofAdd.surjective x
    obtain ⟨⟨b, m⟩, rfl⟩ := Multiplicative.ofAdd.surjective y
    rw [← rep a, ← rep b]
    apply Subtype.ext
    apply Units.ext
    simp only [← ofAdd_add, toAdd_ofAdd, Prod.mk_add_mk, ← Int.cast_add, hf, Subgroup.coe_mul,
      Units.val_mul, point_add hπ])
  refine ⟨MulEquiv.ofBijective F ⟨fun x y h => ?_, fun s => ?_⟩, hf⟩
  · obtain ⟨⟨a, n⟩, rfl⟩ := Multiplicative.ofAdd.surjective x
    obtain ⟨⟨b, m⟩, rfl⟩ := Multiplicative.ofAdd.surjective y
    have h' : point π a.cast n = point π b.cast m :=
      congrArg (fun s : C => ((s : ℂˣ) : ℂ)) h
    obtain ⟨rfl, d⟩ := (point_eq_iff hπ).mp h'
    rw [← rep a, ← rep b, (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ 4).mpr d]
  · obtain ⟨k, m, h⟩ := point_surj hπ s.2
    exact ⟨.ofAdd ((k : ZMod 4), m), Subtype.ext (Units.ext ((hf k m).trans h.symm))⟩
end

/-- There are infinitely many prime numbers `p ≡ 1` modulo `4`. -/
theorem infinite_P1 : Infinite P1 := by
  have : {p : ℕ | p.Prime ∧ p % 4 = 1}.Infinite := Set.infinite_of_not_bddAbove fun ⟨b, hb⟩ => by
    obtain ⟨p, hp, lt, m⟩ := Nat.exists_prime_gt_modEq_one b four_ne_zero
    exact absurd (hb ⟨hp, m⟩) (by omega)
  exact this.to_subtype

/-- `ring.gauss.rational-points.proof`, with the statement `ring.gauss.rational-points`. -/
theorem rational_points :
    (∀ z : ℂˣ, z ∈ C ↔ ∃ u v : ℚ, (z : ℂ) = u + v * I ∧ u ^ 2 + v ^ 2 = 1) ∧
    (∀ π : P1 → G, NormChoice π →
      (∀ k m, OnC (point π k m)) ∧
      (∀ s, OnC s → ∃! x : Fin 4 × (P1 →₀ ℤ), s = point π (x.1 : ℕ) x.2) ∧
      ∃ φ : Multiplicative (ZMod 4 × (P1 →₀ ℤ)) ≃* C,
        ∀ (k : ℤ) (m : P1 →₀ ℤ), ((φ (.ofAdd ((k : ZMod 4), m)) : ℂˣ) : ℂ) = point π k m) ∧
    Module.rank ℤ (P1 →₀ ℤ) = Cardinal.aleph0 ∧
    ((2 + I) / (2 - I) = (3 + 4 * I) / 5 ∧ ((2 + I) / (2 - I)) ^ 2 = (-7 + 24 * I) / 25 ∧
      (3 ^ 2 + 4 ^ 2 = 5 ^ 2 ∧ 7 ^ 2 + 24 ^ 2 = 25 ^ 2)) := by
  refine ⟨fun z => Iff.rfl, fun π hπ => ⟨point_onC hπ, fun s => unique_product hπ, group_iso hπ⟩,
    ?_, ?_⟩
  · have := infinite_P1
    rw [rank_finsupp_self, Cardinal.lift_id, Cardinal.mk_eq_aleph0]
  · have ne : (2 - I : ℂ) ≠ 0 := fun h => by simpa using congrArg re h
    have e : (2 + I) / (2 - I) = (3 + 4 * I) / 5 := by
      rw [div_eq_div_iff ne (by norm_num)]; linear_combination 4 * I_sq
    refine ⟨e, ?_, by norm_num, by norm_num⟩
    rw [e]; linear_combination (16 / 25) * I_sq

end Arche.Lessons.Next.N1Gaussian.RationalPoints
