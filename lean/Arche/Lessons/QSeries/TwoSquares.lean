import Mathlib
import Arche.Lessons.QSeries.Cube
import Arche.Lessons.QSeries.Gauss

namespace Arche.Lessons.QSeries.TwoSquares
open PowerSeries PowerSeries.WithPiTopology Finset Shared Filter
open Arche.Lessons.Partitions.Recursion (E)
open Arche.Lessons.Partitions.TripleProduct (theta lower)
open Arche.Lessons.QSeries.Cube (L one one_T)
open LaurentPolynomial (T T_add)
noncomputable section

/-- For `c = 4` the product `Q(a)`, for `c = -4` the product `Q(a⁻¹)`; here `T 1` is `a`. -/
def Q (c : ℤ) : L⟦X⟧ :=
  (∏' i : ℕ, (1 + PowerSeries.C (T c : L)*X^(4*i+3))) *
    (∏' i : ℕ, (1 + PowerSeries.C (T (-c) : L)*X^(4*i+1))) * ∏' i : ℕ, (1 - (X : L⟦X⟧)^(4*i+4))

/-- The triple product with `q²` for `q` and `a^c q` for `z`. -/
lemma Q_series (c : ℤ) :
    HasSum (fun k : ℤ => PowerSeries.C (T (c*k) : L) * X^(2*k^2+k).toNat) (Q c) := by
  have h := triple (PowerSeries.C (T c : L)) (PowerSeries.C (T (-c))) (by
    rw [← map_mul, ← T_add]; simp) 2 1 (by decide)
  have terms : theta X (PowerSeries.C (T c : L)) (PowerSeries.C (T (-c))) 2 1 =
      fun k : ℤ => PowerSeries.C (T (c*k) : L) * X^(2*k^2+k).toNat := by
    funext k
    have a : (k.toNat : ℤ) * c + ((-k).toNat : ℤ) * (-c) = c * k := by
      have : (k.toNat : ℤ) - (-k).toNat = k := by omega
      linear_combination c * this
    have b : ((2:ℕ) : ℤ)*k^2 + ((1:ℕ) : ℤ)*k = 2*k^2+k := by push_cast; ring
    rw [theta, ← map_pow, ← map_pow, ← map_mul, LaurentPolynomial.T_pow, LaurentPolynomial.T_pow,
      ← T_add, a, b]
  have x (i : ℕ) : 2*(2*i+1)+1 = 4*i+3 := by ring
  have y (i : ℕ) : 2*(2*i+1)-1 = 4*i+1 := by omega
  have z (i : ℕ) : 2*2*(i+1) = 4*i+4 := by ring
  simp only [terms, x, y, z] at h
  exact h

/-- A sum over the integers from its even and its odd terms. -/
lemma even_odd {f : ℤ → L⟦X⟧} {A B : L⟦X⟧} (a : HasSum (fun k => f (2*k)) A)
    (b : HasSum (fun k => f (2*k+1)) B) : HasSum f (A+B) := by
  have ia : Function.Injective fun k : ℤ => 2*k := fun _ _ h => by simp only at h; omega
  have ib : Function.Injective fun k : ℤ => 2*k+1 := fun _ _ h => by simp only at h; omega
  refine HasSum.add_isCompl ?_ (ia.hasSum_range_iff.mpr a) (ib.hasSum_range_iff.mpr b)
  constructor
  · rw [Set.disjoint_left]
    rintro _ ⟨i, rfl⟩ ⟨j, h⟩
    simp only at h
    omega
  · rw [codisjoint_iff_le_sup]
    intro n _
    rcases Int.even_or_odd' n with ⟨k, h | h⟩
    · exact Or.inl ⟨k, h.symm⟩
    · exact Or.inr ⟨k, h.symm⟩

lemma tri_even (k : ℤ) : tri (2*k) = (2*k^2+k).toNat := by
  have := two_tri (2*k)
  have e : (2*k)^2+2*k = 2*(2*k^2+k) := by ring
  omega

lemma tri_odd (k : ℤ) : tri (2*k+1) = (2*(-1-k)^2+(-1-k)).toNat := by
  have := two_tri (2*k+1)
  have e : (2*k+1)^2+(2*k+1) = 2*(2*(-1-k)^2+(-1-k)) := by ring
  omega

/-- Step 1. `P(a) = ∑ (-1)^n a^(2n+1) q^(n(n+1)/2)` is `a Q(a) - a⁻¹ Q(a⁻¹)`: the terms with even
and with odd index. -/
theorem halves :
    HasSum (fun n : ℤ => PowerSeries.C ((-1)^n.natAbs * T (2*n+1) : L) * X^tri n)
      (PowerSeries.C (T 1 : L) * Q 4 - PowerSeries.C (T (-1) : L) * Q (-4)) := by
  rw [sub_eq_add_neg]
  apply even_odd
  · convert (Q_series 4).mul_left (PowerSeries.C (T 1 : L)) using 1
    funext k
    rw [tri_even, Even.neg_one_pow (by rw [Int.natAbs_even]; exact even_two_mul k), one_mul,
      show 2*(2*k)+1 = 1+4*k by ring, T_add, map_mul, mul_assoc]
  · have h := ((Equiv.subLeft (-1 : ℤ)).hasSum_iff.mpr
      ((Q_series (-4)).mul_left (PowerSeries.C (T (-1) : L)))).neg
    convert h using 1
    funext k
    simp only [Function.comp_apply, Equiv.subLeft_apply]
    rw [tri_odd, ← mul_assoc, ← map_mul, ← T_add,
      Odd.neg_one_pow (by rw [Int.natAbs_odd]; exact odd_two_mul_add_one k), neg_one_mul, map_neg,
      neg_mul]
    congr 4; ring

/-- The square-zero element of the dual numbers. -/
abbrev ε : DualNumber ℤ := DualNumber.eps
lemma ε_sq : ε * ε = 0 := DualNumber.eps_mul_eps

/-- The point `1 + ε` of the dual numbers. -/
def near : (DualNumber ℤ)ˣ where
  val := 1 + ε
  inv := 1 - ε
  val_inv := by linear_combination -ε_sq
  inv_val := by linear_combination -ε_sq

/-- Taylor expansion at `a = 1`: `p(1 + ε) = p(1) + p'(1) ε`. -/
def taylor : L →+* DualNumber ℤ := LaurentPolynomial.eval₂ (Int.castRingHom _) near

lemma near_zpow (n : ℤ) : ((near^n : (DualNumber ℤ)ˣ) : DualNumber ℤ) = 1 + (n : DualNumber ℤ) * ε := by
  have nat (n : ℕ) : ((near^n : (DualNumber ℤ)ˣ) : DualNumber ℤ) = 1 + (n : DualNumber ℤ) * ε := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ, Units.val_mul, ih]
      change _ * (1 + ε) = _
      push_cast
      linear_combination (n : DualNumber ℤ) * ε_sq
  obtain ⟨m, rfl | rfl⟩ := n.eq_nat_or_neg
  · simpa using nat m
  · rw [zpow_neg, zpow_natCast]
    symm
    apply Units.eq_inv_of_mul_eq_one_left
    rw [nat]
    push_cast
    linear_combination -(m : DualNumber ℤ)^2 * ε_sq

lemma taylor_T (n : ℤ) : taylor (T n) = 1 + (n : DualNumber ℤ) * ε := by
  rw [taylor, LaurentPolynomial.eval₂_T, near_zpow]

/-- The constant term of the expansion is the value at `1`. -/
lemma taylor_fst (p : L) : (taylor p).fst = one p := by
  induction p using LaurentPolynomial.induction_on' with
  | add p q hp hq => rw [map_add, map_add, TrivSqZeroExt.fst_add, hp, hq]
  | C_mul_T n a =>
    rw [map_mul, map_mul, taylor_T, one_T, TrivSqZeroExt.fst_mul]
    simp [taylor, one]

/-- The derivative at `a = 1` of a Laurent polynomial. -/
def slope : L →+ ℤ := (TrivSqZeroExt.sndHom ℤ ℤ).toAddMonoidHom.comp taylor.toAddMonoidHom

lemma slope_T (n : ℤ) : slope (T n) = n := by
  change (taylor (T n)).snd = n
  simp [taylor_T]

lemma slope_mul (p q : L) : slope (p*q) = slope p * one q + one p * slope q := by
  change (taylor (p*q)).snd = (taylor p).snd * one q + one p * (taylor q).snd
  rw [map_mul, DualNumber.snd_mul, taylor_fst, taylor_fst]
  ring

/-- The derivative at `a = 1`, applied to each coefficient. -/
def d : L⟦X⟧ →+ ℤ⟦X⟧ := each slope
/-- The value at `a = 1`. -/
def e : L⟦X⟧ →+* ℤ⟦X⟧ := PowerSeries.map one

lemma d_coeff (f : L⟦X⟧) (n : ℕ) : coeff n (d f) = slope (coeff n f) := by simp [d, each]

/-- The product rule. -/
lemma d_mul (f g : L⟦X⟧) : d (f*g) = d f * e g + e f * d g := by
  ext n
  simp only [d_coeff, coeff_mul, map_add, map_sum, slope_mul, sum_add_distrib, e, coeff_map]

lemma d_mono (p : L) (k : ℕ) : d (PowerSeries.C p * X^k) = PowerSeries.C (slope p) * X^k := by
  ext n
  rw [d_coeff, coeff_C_mul, coeff_C_mul, coeff_X_pow, coeff_X_pow]
  split_ifs <;> simp

lemma d_one : d 1 = 0 := by
  have s : slope 1 = 0 := by rw [← LaurentPolynomial.T_zero, slope_T]
  simpa [s] using d_mono 1 0

/-- The derivative of a product divided by the product is the sum of the same quotients for the
factors. -/
lemma logarithmic {f : ℕ → L⟦X⟧} (hf : Multipliable f) {g : ℕ → ℤ⟦X⟧} (hg : Summable g)
    (h : ∀ i, d (f i) = e (f i) * g i) : d (∏' i, f i) = e (∏' i, f i) * ∑' i, g i := by
  have fin (n : ℕ) : d (∏ i ∈ range n, f i) = e (∏ i ∈ range n, f i) * ∑ i ∈ range n, g i := by
    induction n with
    | zero => simp [d_one]
    | succ n ih =>
      rw [prod_range_succ, sum_range_succ, d_mul, ih, h, map_mul]
      ring
  have t := hf.hasProd.tendsto_prod_nat
  have A := ((continuous_each slope).tendsto _).comp t
  have B := (((continuous_map one).tendsto _).comp t).mul hg.hasSum.tendsto_sum_nat
  exact tendsto_nhds_unique A (B.congr fun n => (fin n).symm)

/-- The series `q^k/(1+q^k)`. -/
def r (k : ℕ) : ℤ⟦X⟧ := quot (X^k) (1 + X^k)

lemma r_mul {k : ℕ} (h : 0 < k) : r k * (1 + X^k) = X^k :=
  quot_mul _ (by simp [h.ne'])

lemma r_summable (k : ℕ → ℕ) (h : ∀ i, i < k i) : Summable fun i => r (k i) := by
  apply summable_of_low
  intro i j hj
  have := h i
  rw [r, quot, coeff_X_pow_mul', ite_eq_right (by omega)]

lemma derivative_product (c : ℤ) (k : ℕ → ℕ) (h : ∀ i, i < k i) :
    d (∏' i, (1 + PowerSeries.C (T c : L)*X^k i)) =
      e (∏' i, (1 + PowerSeries.C (T c : L)*X^k i)) * (PowerSeries.C c * ∑' i, r (k i)) := by
  rw [← (r_summable k h).tsum_mul_left]
  apply logarithmic (converge _ k fun i => (h i).le) ((r_summable k h).mul_left _)
  intro i
  rw [map_add, d_one, d_mono, slope_T, zero_add]
  have : e (1 + PowerSeries.C (T c : L)*X^k i) = 1 + X^k i := by simp [e, one_T]
  rw [this]
  linear_combination -PowerSeries.C c * r_mul (k := k i) (by have := h i; omega)

lemma derivative_plain (k : ℕ → ℕ) (h : ∀ i, i < k i) :
    d (∏' i, (1 - (X : L⟦X⟧)^k i)) = 0 := by
  have := logarithmic (converge_sub (R := L) k fun i => (h i).le) (g := 0) summable_zero (by
    intro i
    have := d_mono (T 0) (k i)
    rw [slope_T] at this
    simpa [d_one] using this)
  simpa using this

/-- `Q(1)`. -/
def Q1 : ℤ⟦X⟧ :=
  (∏' i : ℕ, (1 + X^(4*i+3))) * (∏' i : ℕ, (1 + X^(4*i+1))) * ∏' i : ℕ, (1 - X^(4*i+4))

lemma Q_at_one (c : ℤ) : e (Q c) = Q1 := by
  have f (c : ℤ) (k : ℕ → ℕ) (h : ∀ i, i < k i) :
      e (∏' i, (1 + PowerSeries.C (T c : L)*X^k i)) = ∏' i, (1 + X^k i) := by
    rw [e, (converge _ k fun i => (h i).le).map_tprod _ (continuous_map one)]
    simp [one_T]
  have g : e (∏' i : ℕ, (1 - (X : L⟦X⟧)^(4*i+4))) = ∏' i : ℕ, (1 - X^(4*i+4)) := by
    rw [e, (converge_sub _ fun i => by omega).map_tprod _ (continuous_map one)]
    simp
  rw [Q, map_mul, map_mul, f _ _ fun i => by omega, f _ _ fun i => by omega, g, Q1]

/-- The sum over `m` in the second step. -/
def bracket : ℤ⟦X⟧ := 1 - 4 * ∑' i : ℕ, (r (4*i+1) - r (4*i+3))

lemma summable1 : Summable fun i : ℕ => r (4*i+1) := r_summable _ fun i => by omega
lemma summable3 : Summable fun i : ℕ => r (4*i+3) := r_summable _ fun i => by omega

lemma Q_derivative (c : ℤ) :
    d (Q c) = Q1 * (-PowerSeries.C c * ∑' i : ℕ, (r (4*i+1) - r (4*i+3))) := by
  have total : d (Q c) = e (Q c) *
      (PowerSeries.C c * ∑' i : ℕ, r (4*i+3) + PowerSeries.C (-c) * ∑' i : ℕ, r (4*i+1)) := by
    unfold Q
    rw [d_mul, d_mul, derivative_product c _ fun i => by omega,
      derivative_product (-c) _ fun i => by omega, derivative_plain _ fun i => by omega]
    simp only [map_mul]
    ring
  rw [total, Q_at_one, summable1.tsum_sub summable3, map_neg]
  ring

/-- `P'(1) = 2 ∏ (1 - q^m)^3`: the terms for `n` and `-n-1` have the same derivative. -/
lemma P_derivative :
    d (PowerSeries.C (T 1 : L) * Q 4 - PowerSeries.C (T (-1) : L) * Q (-4)) = 2 * E^3 := by
  have h := (halves.map d (continuous_each slope)).nat_add_neg_add_one
  refine h.unique ?_
  convert Cube.formula.mul_left 2 using 1
  funext n
  have s (n : ℤ) : slope ((-1)^n.natAbs * T (2*n+1) : L) = (-1)^n.natAbs * (2*n+1) := by
    have : ((-1)^n.natAbs * T (2*n+1) : L) = ((-1 : ℤ)^n.natAbs) • T (2*n+1) := by
      simp [zsmul_eq_mul]
    rw [this, map_zsmul, slope_T, smul_eq_mul]
  simp only [Function.comp_apply, d_mono, s]
  simp only [tri_symm, tri_nat, Int.natAbs_natCast]
  rw [show (-((n:ℤ)+1)).natAbs = n+1 by omega, ← add_mul, ← map_add, ← mul_assoc,
    show (2 : ℤ⟦X⟧) = PowerSeries.C 2 by simp, ← map_mul]
  congr 2
  ring

/-- Step 2. -/
theorem derivative : E^3 = Q1 * bracket := by
  have h := P_derivative
  have m (n : ℤ) (f : L⟦X⟧) : d (PowerSeries.C (T n : L) * f) = PowerSeries.C n * e f + d f := by
    have := d_mono (T n) 0
    simp only [pow_zero, mul_one, slope_T] at this
    rw [d_mul, this]
    simp [e, one_T]
  rw [map_sub, m, m, Q_at_one, Q_at_one, Q_derivative, Q_derivative] at h
  have two : (2 : ℤ⟦X⟧) ≠ 0 := fun h => by simpa [map_ofNat] using congrArg constantCoeff h
  apply mul_left_cancel₀ two
  rw [← h, bracket]
  simp only [map_neg, map_one, map_ofNat]
  ring

/-- `Q(1) = ∏ (1 + q^m)^2 (1 - q^m)`. -/
lemma Q1_eq : Q1 = E * D^2 := by
  have odd : (∏' i : ℕ, (1 + (X : ℤ⟦X⟧)^(4*i+1))) * ∏' i : ℕ, (1 + (X : ℤ⟦X⟧)^(4*i+3)) =
      ∏' i : ℕ, (1 + X^(2*i+1)) := by
    have := tprod_even_mul_odd (f := fun i : ℕ => 1 + (X : ℤ⟦X⟧)^(2*i+1))
      (plus _ fun i => by omega) (plus _ fun i => by omega)
    rw [← this]
    congr 1 <;> exact tprod_congr fun i => by congr 2; omega
  have all : (∏' i : ℕ, (1 + (X : ℤ⟦X⟧)^(2*i+1))) * ∏' i : ℕ, (1 + (X : ℤ⟦X⟧)^(2*i+1+1)) = D :=
    tprod_even_mul_odd (f := fun i : ℕ => 1 + (X : ℤ⟦X⟧)^(i+1))
      (plus _ fun i => by omega) (plus _ fun i => by omega)
  have four : ∏' i : ℕ, (1 - (X : ℤ⟦X⟧)^(4*i+4)) =
      (∏' i : ℕ, (1 + (X : ℤ⟦X⟧)^(2*i+1+1))) * ∏' i : ℕ, (1 - (X : ℤ⟦X⟧)^(2*i+1+1)) := by
    rw [← (plus _ fun i => by omega).tprod_mul (converge_sub _ fun i => by omega)]
    exact tprod_congr fun i => by ring
  rw [Q1, four, double]
  linear_combination (∏' i : ℕ, (1 + (X : ℤ⟦X⟧)^(2*i+1+1))) * E * D * odd + E * D * all

/-- Step 3. The square of Gauss's series is the bracket. -/
theorem square : (E * O)^2 = bracket := by
  have n : E * D^2 ≠ 0 := by
    apply mul_ne_zero E_ne_zero (pow_ne_zero 2 (left_ne_zero_of_mul_eq_one odd_distinct))
  apply mul_left_cancel₀ n
  rw [← Q1_eq, ← derivative, Q1_eq]
  linear_combination E^3 * (D*O+1) * odd_distinct

/-- The series `q^k/(1-q^k) = q^k + q^(2k) + ⋯`. -/
def multiples (k : ℕ) : ℤ⟦X⟧ := mk fun n => if k ∣ n ∧ 0 < n then 1 else 0

lemma multiples_mul {k : ℕ} (h : 0 < k) : multiples k * (1 - X^k) = X^k := by
  ext n
  rw [mul_sub, mul_one, map_sub, coeff_mul_X_pow', coeff_X_pow]
  simp only [multiples, coeff_mk]
  rcases lt_trichotomy n k with g | g | g
  · rw [ite_eq_right (by rintro ⟨a, b⟩; exact absurd (Nat.le_of_dvd b a) (by omega)),
      ite_eq_right (by omega), ite_eq_right (by omega), sub_zero]
  · subst g; simp [h]
  · have : k ∣ n-k ↔ k ∣ n := Nat.dvd_sub_iff_left g.le dvd_rfl
    simp [this, g.le, g, h.trans g, g.ne']

/-- Replacing `q` by `-q` for odd `k`. -/
lemma negate_r {k : ℕ} (h : Odd k) : rescale (-1 : ℤ) (r k) = -multiples k := by
  have c : (1 - (X : ℤ⟦X⟧)^k) ≠ 0 := fun g => by
    simpa [h.pos.ne'] using congrArg constantCoeff g
  apply mul_right_cancel₀ c
  have := congrArg (rescale (-1 : ℤ)) (r_mul h.pos)
  rw [map_mul, map_add, map_one, map_pow, rescale_neg_one_X, h.neg_pow, ← sub_eq_add_neg] at this
  rw [this]
  linear_combination multiples_mul h.pos

lemma continuous_rescale : Continuous (rescale (-1 : ℤ)) := by
  rw [continuous_iff_continuousAt]
  intro f
  refine (tendsto_iff_coeff_tendsto ℤ _ _ _).mpr fun n => ?_
  simp only [coeff_rescale]
  exact ((continuous_coeff ℤ n).const_mul _).continuousAt

/-- The series over the squares. -/
theorem squares : HasSum (fun x : ℤ => (X : ℤ⟦X⟧)^(x.natAbs^2)) (rescale (-1 : ℤ) (E * O)) := by
  convert Gauss.squares.map (rescale (-1 : ℤ)) continuous_rescale using 1
  funext x
  have p : (-1 : ℤ)^x.natAbs * (-1)^(x.natAbs^2) = 1 := by
    rw [← pow_add]
    apply Even.neg_one_pow
    rw [show x.natAbs + x.natAbs^2 = x.natAbs*(x.natAbs+1) by ring]
    exact Nat.even_mul_succ_self _
  simp only [Function.comp_apply]
  ext n
  rw [coeff_rescale, coeff_C_mul, coeff_X_pow]
  split_ifs with g
  · subst g; linear_combination -p
  · simp

/-- Step 4, the identity after replacing `q` by `-q`. -/
theorem identity : (rescale (-1 : ℤ) (E * O))^2 =
    1 + 4 * ∑' i : ℕ, (multiples (4*i+1) - multiples (4*i+3)) := by
  rw [← map_pow, square, bracket, map_sub, map_one, map_mul,
    (summable1.sub summable3).map_tsum _ continuous_rescale]
  simp only [map_sub, map_ofNat]
  have : (fun i : ℕ => rescale (-1 : ℤ) (r (4*i+1)) - rescale (-1 : ℤ) (r (4*i+3))) =
      fun i => -(multiples (4*i+1) - multiples (4*i+3)) := by
    funext i
    rw [negate_r ⟨2*i, by ring⟩, negate_r ⟨2*i+1, by ring⟩]
    ring
  rw [this, tsum_neg]
  ring

/-- The coefficient of `q^n` in `∑ q^d/(1-q^d)`, for `d ≡ s` modulo `4`, counts divisors. -/
lemma divisors_sum (s n : ℕ) (hs : 0 < s) (h4 : s < 4) (hn : 1 ≤ n) :
    HasSum (fun i : ℕ => coeff n (multiples (4*i+s))) (#{c ∈ n.divisors | c % 4 = s} : ℤ) := by
  have count : (#{c ∈ n.divisors | c % 4 = s} : ℤ) =
      ∑ i ∈ range n, coeff n (multiples (4*i+s)) := by
    simp only [multiples, coeff_mk, sum_boole]
    congr 1
    refine card_nbij' (fun c => c/4) (fun i => 4*i+s) ?_ ?_ ?_ ?_
    · intro c hc
      simp only [coe_filter, Nat.mem_divisors, Set.mem_ofPred_eq, mem_range] at hc ⊢
      have := Nat.le_of_dvd (by omega) hc.1.1
      rw [show 4*(c/4)+s = c by omega]
      exact ⟨by omega, hc.1.1, by omega⟩
    · intro i hi
      simp only [coe_filter, Nat.mem_divisors, Set.mem_ofPred_eq, mem_range] at hi ⊢
      exact ⟨⟨hi.2.1, by omega⟩, by omega⟩
    · intro c hc
      simp only [coe_filter, Set.mem_ofPred_eq] at hc
      beta_reduce; omega
    · intro i _; beta_reduce; omega
  rw [count]
  apply hasSum_sum_of_ne_finset_zero
  intro i hi
  rw [mem_range] at hi
  rw [multiples, coeff_mk, ite_eq_right]
  rintro ⟨a, b⟩
  have := Nat.le_of_dvd b a
  omega

/-- The coefficient of `q^n` in the square of the series counts the pairs. -/
lemma pairs (n : ℕ) : coeff n ((rescale (-1 : ℤ) (E * O))^2) =
    (#{p ∈ Icc (-n:ℤ) n ×ˢ Icc (-n:ℤ) n | p.1.natAbs^2 + p.2.natAbs^2 = n} : ℤ) := by
  let S : ℤ⟦X⟧ := ∑ x ∈ Icc (-n:ℤ) n, X^(x.natAbs^2)
  have low (i : ℕ) (hi : i ≤ n) : coeff i (rescale (-1 : ℤ) (E * O)) = coeff i S := by
    refine ((hasSum_iff_hasSum_coeff ℤ).mp squares i).unique ?_
    rw [map_sum]
    apply hasSum_sum_of_ne_finset_zero
    intro x hx
    have : n < x.natAbs := by
      by_contra! h
      exact hx (mem_Icc.mpr (by omega))
    have : x.natAbs ≤ x.natAbs^2 := Nat.le_self_pow (by decide) _
    rw [coeff_X_pow, ite_eq_right (by omega)]
  have trunc : coeff n ((rescale (-1 : ℤ) (E * O))^2) = coeff n (S * S) := by
    rw [sq, coeff_mul, coeff_mul]
    apply sum_congr rfl
    intro p hp
    have := mem_antidiagonal.mp hp
    rw [low _ (by omega), low _ (by omega)]
  rw [trunc, sum_mul_sum, ← sum_product', map_sum]
  simp only [← pow_add, coeff_X_pow, sum_boole]
  congr 2
  exact filter_congr fun p _ => eq_comm

/-- nt.q-series.two-squares.proof. The number of the pairs of integers with `x² + y² = n` is
`4 (d₁(n) - d₃(n))`. -/
theorem two_squares (n : ℕ) (hn : 1 ≤ n) :
    Finite {p : ℤ × ℤ // p.1^2 + p.2^2 = n} ∧
    (Nat.card {p : ℤ × ℤ // p.1^2 + p.2^2 = n} : ℤ) =
      4 * ((#{c ∈ n.divisors | c % 4 = 1} : ℤ) - #{c ∈ n.divisors | c % 4 = 3}) := by
  have mem (p : ℤ × ℤ) : p ∈ ({p ∈ Icc (-n:ℤ) n ×ˢ Icc (-n:ℤ) n |
      p.1.natAbs^2 + p.2.natAbs^2 = n} : Finset (ℤ × ℤ)) ↔ p.1^2 + p.2^2 = n := by
    have e : p.1.natAbs^2 + p.2.natAbs^2 = n ↔ p.1^2 + p.2^2 = n := by
      rw [← Int.natAbs_sq p.1, ← Int.natAbs_sq p.2]
      exact_mod_cast Iff.rfl
    rw [mem_filter, e, and_iff_right_iff_imp, ← e]
    intro h
    have := Nat.le_self_pow two_ne_zero p.1.natAbs
    have := Nat.le_self_pow two_ne_zero p.2.natAbs
    simp only [mem_product, mem_Icc]
    omega
  refine ⟨Finite.of_equiv _ (Equiv.subtypeEquivRight mem), ?_⟩
  rw [Nat.subtype_card _ mem, ← pairs, identity]
  have h := (divisors_sum 1 n (by decide) (by decide) hn).sub
    (divisors_sum 3 n (by decide) (by decide) hn)
  have su (s : ℕ) (hs : 0 < s) : Summable fun i : ℕ => multiples (4*i+s) := by
    apply summable_of_low
    intro i j hj
    rw [multiples, coeff_mk, ite_eq_right]
    rintro ⟨a, b⟩
    have := Nat.le_of_dvd b a
    omega
  have t := (hasSum_iff_hasSum_coeff ℤ).mp ((su 1 one_pos).sub (su 3 (by decide))).hasSum n
  simp only [map_sub] at t
  rw [h.unique t, map_add, coeff_one, ite_eq_right (by omega), zero_add,
    show (4 : ℤ⟦X⟧) = PowerSeries.C 4 by simp, coeff_C_mul]

end
end Arche.Lessons.QSeries.TwoSquares
