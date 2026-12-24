import Mathlib
import Arche.Lessons.Partitions.Basic
import Arche.Lessons.Partitions.Gaussian

namespace Arche.Lessons.Partitions.TripleProduct
open Finset Gaussian
noncomputable section

def pair {R : Type} [CommRing R] (q z y : R) (i : ℕ) :=
  (1 + z*q^(2*i+1)) * (1 + y*q^(2*i+1))

def weight {R : Type} [CommRing R] (q z y : R) (n : ℤ) :=
  z^n.toNat * y^(-n).toNat * q^(n^2).toNat

section
variable {F : Type} [Field F] (q z : F) (hq : q ≠ 0) (hz : z ≠ 0)
include hq hz

lemma negative (M : ℕ) :
    (∏ i ∈ range M, (1 + (q^2)^i * (z*q^((1:ℤ)-2*M)))) =
    z^M * q^(-(M:ℤ)^2) * ∏ i ∈ range M, (1 + z⁻¹*q^(2*i+1)) := by
  rw [← prod_range_reflect (fun i => 1 + (q^2)^i * (z*q^((1:ℤ)-2*M))) M]
  have E (i : ℕ) (hi : i ∈ range M) :
      1 + (q^2)^(M-1-i) * (z*q^((1:ℤ)-2*M)) =
      z*q^(-((2*i+1:ℕ):ℤ))*(1+z⁻¹*q^(2*i+1)) := by
    have := mem_range.mp hi
    rw [← pow_mul, mul_left_comm _ z, ← zpow_natCast, ← zpow_add₀ hq,
      show ((2*(M-1-i):ℕ):ℤ)+(1-2*M) = -((2*i+1:ℕ):ℤ) by omega,
      zpow_neg, zpow_natCast]
    field_simp
    ring
  rw [prod_congr rfl E, prod_mul_distrib, prod_mul_distrib, prod_const, card_range]
  have S : (∏ i ∈ range M, q^(-((2*i+1:ℕ):ℤ))) = q^(-(M:ℤ)^2) := by
    clear E
    induction M with
    | zero => simp
    | succ M ih => rw [prod_range_succ, ih, ← zpow_add₀ hq]; congr 1; push_cast; ring
  rw [S]

lemma shifted (M k : ℕ) :
    term (q^2) (z*q^((1:ℤ)-2*M)) (M+M) k =
    z^M * q^(-(M:ℤ)^2) * (weight q z z⁻¹ (k-M : ℤ) * G (q^2) k (M+M-k)) := by
  have E : 2*(k*(k-1)/2) = k*(k-1) := by
    have : Even (k*(k-1)) := by
      rcases Nat.even_or_odd k with h|h
      · exact h.mul_right _
      · exact (Nat.Odd.sub_odd h (by decide : Odd 1)).mul_left _
    exact Nat.mul_div_cancel' (even_iff_two_dvd.mp this)
  have Z (n : ℤ) : z^n.toNat * (z⁻¹)^(-n).toNat = z^n := by
    rw [inv_pow, ← zpow_natCast, ← zpow_natCast, ← zpow_neg, ← zpow_add₀ hz,
      show (n.toNat:ℤ) + -↑(-n).toNat = n by omega]
  unfold term weight
  rw [Z, ← pow_mul, E, mul_pow, ← zpow_natCast z M, ← zpow_natCast z k,
    ← zpow_natCast q (k*(k-1)), ← zpow_natCast q ((k-M:ℤ)^2).toNat,
    Int.toNat_of_nonneg (sq_nonneg _), ← zpow_natCast (q^((1:ℤ)-2*M)), ← zpow_mul]
  have A : ((k*(k-1):ℕ):ℤ) + (1-2*(M:ℤ))*k = -(M:ℤ)^2 + (k-M:ℤ)^2 := by
    cases k <;> simp; ring
  rw [show z^(k:ℤ) = z^(M:ℤ)*z^(k-M:ℤ) by rw [← zpow_add₀ hz]; ring_nf]
  have B := congrArg (fun i : ℤ => q^i) A
  simp only [zpow_add₀ hq] at B
  linear_combination z^(M:ℤ)*z^(k-M:ℤ)*G (q^2) k (M+M-k) * B

lemma finiteField (M : ℕ) :
    ∏ i ∈ range M, pair q z z⁻¹ i =
      ∑ k ∈ range (M+M+1), weight q z z⁻¹ (k-M : ℤ) * G (q^2) k (M+M-k) := by
  have h := expansion (q^2) (z*q^((1:ℤ)-2*M)) (M+M)
  rw [prod_range_add, negative q z hq hz] at h
  have pos (i : ℕ) :
      1 + (q^2)^(M+i)*(z*q^((1:ℤ)-2*M)) = 1+z*q^(2*i+1) := by
    rw [← pow_mul, mul_left_comm _ z, ← zpow_natCast, ← zpow_add₀ hq,
      show ((2*(M+i):ℕ):ℤ)+(1-2*M) = ((2*i+1:ℕ):ℤ) by omega, zpow_natCast]
  simp only [pos, shifted q z hq hz, ← mul_sum] at h
  apply mul_left_cancel₀ (show z^M * q^(-(M:ℤ)^2) ≠ 0 by positivity)
  rw [← h]
  simp only [pair, prod_mul_distrib]
  ring
end

variable {R : Type} [CommRing R]

def oddPair (x u v : R) (a b i : ℕ) :=
  (1 + u*x^(a*(2*i+1)+b)) * (1 + v*x^(a*(2*i+1)-b))

def theta (x u v : R) (a b : ℕ) (n : ℤ) :=
  u^n.toNat * v^(-n).toNat * x^((a:ℤ)*n^2 + b*n).toNat

lemma lower (a b : ℕ) (hab : b < a) (n : ℤ) :
    (n.natAbs : ℤ) ≤ (a:ℤ)*n^2+b*n := by
  have ha : (b:ℤ)+1 ≤ a := by omega
  have h := mul_le_mul_of_nonneg_right ha (sq_nonneg n)
  by_cases hn : 0 ≤ n
  · rw [Int.natCast_natAbs, abs_of_nonneg hn]
    nlinarith [mul_nonneg (Int.natCast_nonneg b) (sq_nonneg n), mul_nonneg (Int.natCast_nonneg b) hn]
  · rw [Int.natCast_natAbs, abs_of_neg (by omega : n < 0)]
    have : 0 ≤ n^2+n := by nlinarith [show n ≤ -1 by omega]
    nlinarith [mul_nonneg (Int.natCast_nonneg b) this]

/-- comb.partitions.triple-product.proof-by-a-finite-product, step 1.
The extra scaling q=x^a, z=u*x^b permits specialization before the limit. -/
theorem finite [IsDomain R] (x u v : R) (hx : x ≠ 0) (hu : u*v = 1)
    (a b : ℕ) (hab : b < a) (M : ℕ) :
    ∏ i ∈ range M, oddPair x u v a b i =
    ∑ k ∈ range (M+M+1), theta x u v a b (k-M : ℤ) * G (x^(2*a)) k (M+M-k) := by
  let f := algebraMap R (FractionRing R)
  have inj := IsFractionRing.injective R (FractionRing R)
  have X : f x ≠ 0 := (map_ne_zero_iff f inj).mpr hx
  have U : f u * f v = 1 := by rw [← map_mul, hu, map_one]
  have V : (f u)⁻¹ = f v := inv_eq_of_mul_eq_one_right U
  have H := finiteField ((f x)^a) (f u * (f x)^b) (pow_ne_zero _ X)
    (mul_ne_zero (left_ne_zero_of_mul_eq_one U) (pow_ne_zero _ X)) M
  have P (i : ℕ) : f (oddPair x u v a b i) =
      pair (f x^a) (f u * f x^b) (f u * f x^b)⁻¹ i := by
    have le : b ≤ a*(2*i+1) := by nlinarith
    simp only [oddPair, pair, map_mul, map_one, map_add, map_pow, mul_inv_rev, V,
      ← pow_mul, pow_add, pow_sub₀ _ X le]
    ring
  have W (n : ℤ) : f (theta x u v a b n) =
      weight (f x^a) (f u * f x^b) (f u * f x^b)⁻¹ n := by
    have hn := lower a b hab n
    simp only [theta, weight, map_mul, map_pow, mul_inv_rev, V, mul_pow, inv_pow, ← pow_mul]
    rw [← zpow_natCast (f x) ((a:ℤ)*n^2+b*n).toNat, Int.toNat_of_nonneg (by omega),
      ← zpow_natCast (f x) (b*n.toNat), ← zpow_natCast (f x) (b*(-n).toNat),
      ← zpow_natCast (f x) (a*(n^2).toNat), ← zpow_neg]
    have e : (a:ℤ)*n^2+b*n = ↑(b*n.toNat) + -((b*(-n).toNat:ℕ):ℤ) + ↑(a*(n^2).toNat) := by
      push_cast
      rw [Int.toNat_of_nonneg (sq_nonneg n)]
      have he : (n.toNat:ℤ) - ↑(-n).toNat = n := by omega
      linear_combination -(b:ℤ) * he
    rw [e, zpow_add₀ X, zpow_add₀ X]
    ring
  apply inj
  change f _ = f _
  rw [map_prod, map_sum]
  simp only [P, map_mul, W, G, map_sum, map_pow, ← pow_mul, mul_comm 2 a] at *
  exact H

def euler (x : R) (n : ℕ) := ∏ i ∈ range n, (1-x^(i+1))

lemma euler_fac (x : R) (n : ℕ) : euler x n = fac x n * (1-x)^n := by
  induction n with
  | zero => simp [fac,euler]
  | succ n ih =>
    unfold euler fac at *
    rw [prod_range_succ, ih, prod_range_succ, pow_succ]
    have h := geom_sum_mul x (n+1)
    linear_combination (∏ i ∈ range n, ∑ j ∈ range (i+1), x^j) * (1-x)^n * h

lemma stable (x : R) {d : ℕ} (h : x^d = 0) (n : ℕ) (hn : d ≤ n) :
    euler x n = euler x d := by
  induction n, hn using Nat.le_induction with
  | base => rfl
  | succ n hn ih =>
    unfold euler at *
    rw [prod_range_succ, ih, pow_eq_zero_of_le (by omega : d ≤ n+1) h]
    simp

-- Through degree d-1 no partition needs a row longer than d or more
-- than d rows. Enlarging either bound therefore has no effect.
lemma rectangle_limit (x : R) {d : ℕ} (h : x^d = 0) (k w : ℕ) (hk : d ≤ k) (hw : d ≤ w) :
    G x k w = G x d d := by
  have W : G x k d = G x k w := by
    apply sum_subset
    · intro l hl
      obtain ⟨len,ord,bound⟩ := (rectangle ..).mp hl
      exact (rectangle ..).mpr ⟨len,ord,fun i hi => (bound i hi).trans hw⟩
    · intro l hl no
      obtain ⟨len,ord,_⟩ := (rectangle ..).mp hl
      apply pow_eq_zero_of_le _ h
      by_contra! e
      exact no ((rectangle ..).mpr ⟨len,ord,fun i hi =>
        le_trans (List.single_le_sum (fun j _ => Nat.zero_le j) i hi) e.le⟩)
  rw [← W]
  clear W
  induction k, hk using Nat.le_induction with
  | base => rfl
  | succ k hk ih =>
    cases d with
    | zero => rw [(edges x _).2,(edges x _).2]
    | succ d =>
      rw [column, pow_eq_zero_of_le (by omega : d+1 ≤ k+1) h, zero_mul, add_zero, ih]

lemma wide (x : R) {d : ℕ} (h : x^d = 0) (k w : ℕ) (hk : d ≤ k) (hw : d ≤ w) :
    G x k w * euler x d = 1 := by
  rw [rectangle_limit x h k w hk hw]
  suffices G x d d * euler x d * euler x d = euler x d by
    have U : IsUnit (euler x d) := by
      have aux (n : ℕ) : IsUnit (euler x n) := by
        induction n with
        | zero => simp [euler]
        | succ i ih =>
          unfold euler at *
          rw [prod_range_succ]
          apply ih.mul
          apply IsNilpotent.isUnit_one_sub
          refine ⟨d, ?_⟩
          rw [← pow_mul]
          exact pow_eq_zero_of_le (by nlinarith) h
      exact aux d
    exact U.mul_left_inj.mp (this.trans (one_mul _).symm)
  have E : G x d d * euler x d * euler x d = euler x (d+d) := by
    simp only [euler_fac, pow_add, ← factorial x d d]
    ring
  exact E.trans (stable x h (d+d) (by omega))

open PowerSeries

/-- Equality through degree d-1 of the two symmetric truncations. -/
theorem truncationVia [IsDomain R] (u v : PowerSeries R)
    (a b : ℕ) (hab : b < a) (M d : ℕ) (hm : 2*d ≤ M)
    (step : ∏ i ∈ range M, oddPair X u v a b i =
      ∑ k ∈ range (M+M+1), theta X u v a b (k-M : ℤ) * G (X^(2*a)) k (M+M-k)) :
    X^d ∣ (∏ i ∈ range M, oddPair X u v a b i) * euler (X^(2*a)) M -
      ∑ k ∈ range (M+M+1), theta X u v a b (k-M : ℤ) := by
  rw [step, sum_mul]
  let I := Ideal.span ({(X : PowerSeries R)^d} : Set (PowerSeries R))
  let f := Ideal.Quotient.mk I
  have H : f X ^ d = 0 := by
    rw [← map_pow]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (by simp))
  have A : (f X ^ (2*a))^d = 0 := by
    rw [← pow_mul]
    exact pow_eq_zero_of_le (by nlinarith) H
  apply Ideal.mem_span_singleton.mp
  apply (Ideal.Quotient.eq_zero_iff_mem (I := I)).mp
  change f _ = 0
  rw [map_sub, sub_eq_zero, map_sum, map_sum]
  apply sum_congr rfl
  intro k hk
  have hk' := mem_range.mp hk
  rw [map_mul, map_mul, mul_assoc]
  by_cases hn : (k-M:ℤ).natAbs < d
  · have g : f (G (X^(2*a)) k (M+M-k)) = G (f X^(2*a)) k (M+M-k) := by
      simp only [G,map_sum,map_pow]
    have e : f (euler (X^(2*a)) M) = euler (f X^(2*a)) M := by
      simp only [euler,map_prod,map_sub,map_one,map_pow]
    rw [g, e, stable _ A M (by omega), wide _ A k _ (by omega) (by omega), mul_one]
  · have l := lower a b hab (k-M)
    unfold theta
    simp only [map_mul, map_pow]
    rw [pow_eq_zero_of_le (show d ≤ ((a:ℤ)*(k-M:ℤ)^2+b*(k-M:ℤ)).toNat by omega) H]
    simp

-- A formal series specified by partial products or symmetric partial sums.
def diagonal (p : ℕ → PowerSeries R) : PowerSeries R :=
  mk fun j => coeff j (p (2*(j+1)))

def productSide (u v : PowerSeries R) (a b M : ℕ) :=
  (∏ i ∈ range M, oddPair X u v a b i) * euler (X^(2*a)) M

def sumSide (u v : PowerSeries R) (a b M : ℕ) :=
  ∑ k ∈ range (M+M+1), theta X u v a b (k-M : ℤ)

theorem identity [IsDomain R] (u v : PowerSeries R) (hu : u*v = 1)
    (a b : ℕ) (hab : b < a) :
    diagonal (productSide u v a b) = diagonal (sumSide u v a b) := by
  ext j
  simp only [diagonal, coeff_mk]
  exact sub_eq_zero.mp (by
    rw [← map_sub]
    exact (X_pow_dvd_iff.mp (truncationVia u v a b hab _ (j+1) le_rfl
      (finite X u v X_ne_zero hu a b hab _))) j (by omega))


/-- Any larger window gives the same coefficient. This checks that the
diagonal is the formal product, independently of the chosen cutoff. -/
theorem product_stable (u v : PowerSeries R) (a b : ℕ) (hab : b < a)
    (j M : ℕ) (hm : 2*(j+1) ≤ M) :
    coeff j (productSide u v a b M) = coeff j (diagonal (productSide u v a b)) := by
  let I := Ideal.span ({(X : PowerSeries R)^(j+1)} : Set (PowerSeries R))
  let f := Ideal.Quotient.mk I
  have H (r : ℕ) (hr : j+1 ≤ r) : f X ^ r = 0 := by
    apply pow_eq_zero_of_le hr
    rw [← map_pow]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (by simp))
  have A : f (productSide u v a b M) = f (productSide u v a b (2*(j+1))) := by
    induction M, hm using Nat.le_induction with
    | base => rfl
    | succ M hm ih =>
      rw [← ih]
      unfold productSide euler
      rw [prod_range_succ, prod_range_succ]
      have h₁ : j+1 ≤ a*(2*M+1)-b := by
        have : j+1+b ≤ a*(2*M+1) := by nlinarith
        omega
      have h₂ : j+1 ≤ a*(2*M+1)+b := by omega
      have h₃ : j+1 ≤ 2*a*(M+1) := by nlinarith
      simp only [oddPair,← pow_mul,map_mul,map_sub,map_one,map_add,map_pow,H _ h₁,H _ h₂,H _ h₃]
      ring
  rw [diagonal,coeff_mk,← sub_eq_zero,← map_sub]
  apply X_pow_dvd_iff.mp _ j (Nat.lt_succ_self j)
  apply Ideal.mem_span_singleton.mp
  apply (Ideal.Quotient.eq_zero_iff_mem (I := I)).mp
  change f _ = 0
  rw [map_sub,A,sub_self]

theorem sum_stable [IsDomain R] (u v : PowerSeries R) (hu : u*v = 1)
    (a b : ℕ) (hab : b < a) (j M : ℕ) (hm : 2*(j+1) ≤ M) :
    coeff j (sumSide u v a b M) = coeff j (diagonal (sumSide u v a b)) := by
  rw [← identity u v hu a b hab, ← product_stable u v a b hab j M hm]
  symm
  rw [← sub_eq_zero,← map_sub]
  exact X_pow_dvd_iff.mp (truncationVia u v a b hab M (j+1) hm
    (finite X u v X_ne_zero hu a b hab M)) j (by omega)

abbrev L := LaurentPolynomial ℤ
def z (n : ℤ) : PowerSeries L := C (LaurentPolynomial.T n)

lemma unitZ : z 1 * z (-1) = 1 := by
  unfold z
  rw [← map_mul, ← LaurentPolynomial.T_add]
  simp

/-- comb.partitions.triple-product.proof-by-a-finite-product, step 2. -/
theorem jacobi :
    diagonal (productSide (z 1) (z (-1)) 1 0) = diagonal (sumSide (z 1) (z (-1)) 1 0) :=
  identity _ _ unitZ _ _ (by decide)

-- An unoccupied negative level contributes a hole, an occupied positive one an electron.
def level (x u v : R) (M i : ℕ) (b : Bool) :=
  if i < M then (if b then 1 else v*x^(2*(M-1-i)+1))
  else (if b then u*x^(2*(i-M)+1) else 1)

lemma window (x u v : R) (M : ℕ) :
    ∏ i ∈ range M, oddPair x u v 1 0 i =
      ∑ l ∈ states (M+M), state (level x u v M) l := by
  rw [← choices,prod_range_add,← prod_range_reflect
    (fun i => level x u v M i false + level x u v M i true) M, mul_comm, ← prod_mul_distrib]
  apply prod_congr rfl
  intro i hi
  have := mem_range.mp hi
  simp [level,oddPair,show M-1-i < M by omega, show M-1-(M-1-i) = i by omega,add_comm]

lemma vacuum (x u v : R) (M : ℕ) :
    ∏ i ∈ range (M+M), level x u v M i false = v^M * x^(M^2) := by
  rw [prod_range_add,← prod_range_reflect (fun i => level x u v M i false) M]
  have h (i : ℕ) (hi : i ∈ range M) : level x u v M (M-1-i) false = v*x^(2*i+1) := by
    have := mem_range.mp hi
    simp [level,show M-1-i < M by omega,show M-1-(M-1-i) = i by omega]
  rw [prod_congr rfl h,prod_mul_distrib,prod_const,card_range,prod_pow_eq_pow_sum]
  have e : ∑ i ∈ range M, (2*i+1) = M^2 := by
    clear h
    induction M with
    | zero => simp
    | succ M ih => rw [sum_range_succ, ih]; ring
  simp [level,e]

-- Filling level i changes the energy by 2i+1-2M. Clear the common shift.
lemma occupation (x u : R) (M : ℕ) (f : ℕ → Bool → R)
    (h : ∀ i, f i true * x^(2*M) = f i false * u * x^(2*i+1)) (l : List Bool) :
    state f l * x^(2*M*l.count true) =
      (∏ i ∈ range l.length, f i false) * u^l.count true *
        x^(2*positions l + l.count true) := by
  induction l generalizing f u with
  | nil => simp [state,positions]
  | cons b l ih =>
    have H := ih (u*x^2) (fun i => f (i+1)) (by
      intro i
      rw [h,show 2*(i+1)+1 = 2*i+1+2 by omega,pow_add]
      ring)
    rw [mul_pow,← pow_mul] at H
    cases b
    · simp only [state,List.count_cons_of_ne (by decide : false ≠ true),List.length_cons,
        prod_range_succ',positions]
      rw [mul_assoc, H, show 2*(positions l + l.count true)+l.count true =
        2*l.count true+(2*positions l+l.count true) by omega,pow_add]
      ring
    · simp only [state,List.count_cons_self,List.length_cons,prod_range_succ',positions]
      rw [Nat.mul_add, Nat.mul_one, pow_add, mul_comm (x^_) (x^(2*M)), mul_mul_mul_comm, h, H,
        show 2*(positions l + l.count true)+(l.count true+1) =
          2*l.count true+(2*positions l+l.count true)+1 by omega]
      simp only [pow_add]
      ring


lemma energy [IsDomain R] (x u v : R) (hx : x ≠ 0) (hu : u*v = 1)
    (M : ℕ) (l : List Bool) (hl : l.length = M+M) :
    state (level x u v M) l =
      theta x u v 1 0 (l.count true - M:ℤ) * (x^(2*1))^(rows l).sum := by
  have H := occupation x u M (level x u v M) (by
    intro i
    by_cases h : i < M
    · simp only [level, ite_eq_left h, Bool.false_eq_true, ite_false, ite_true, one_mul]
      rw [mul_right_comm v, mul_comm v, hu, one_mul, ← pow_add,
        show 2*(M-1-i)+1+(2*i+1) = 2*M by omega]
    · simp [level,h, mul_assoc, ← pow_add,show 2*(i-M)+1+2*M = 2*i+1 by omega]) l
  rw [hl,vacuum,staircase] at H
  let k := l.count true
  have Z : u^(k-M:ℤ).toNat * v^(-(k-M:ℤ)).toNat = u^k*v^M := by
    rcases le_total M k with h|h
    · rw [show (k-M:ℤ).toNat = k-M by omega,show (-(k-M:ℤ)).toNat = 0 by omega,
        pow_zero,mul_one,show u^k = u^(k-M)*u^M by rw [← pow_add,Nat.sub_add_cancel h],
        mul_assoc,← mul_pow,hu,one_pow,mul_one]
    · rw [show (k-M:ℤ).toNat = 0 by omega,show (-(k-M:ℤ)).toNat = M-k by omega,
        pow_zero,one_mul,show v^M = v^k*v^(M-k) by rw [← pow_add,Nat.add_sub_of_le h],
        ← mul_assoc,← mul_pow,hu,one_pow,one_mul]
  have A : 2*(k*(k-1)/2)+k = k^2 := by
    have e : Even (k*(k-1)) := by
      rcases Nat.even_or_odd k with h|h
      · exact h.mul_right _
      · exact (Nat.Odd.sub_odd h (by decide : Odd 1)).mul_left _
    rw [Nat.mul_div_cancel' (even_iff_two_dvd.mp e)]
    cases k <;> simp; ring
  have E : M^2+(2*((rows l).sum+k*(k-1)/2)+k) =
      ( (k-M:ℤ)^2 ).toNat + 2*(rows l).sum + 2*M*k := by
    have B : ((k-M:ℤ)^2).toNat + 2*M*k = M^2+k^2 := by
      apply Int.ofNat_inj.mp
      push_cast
      rw [Int.toNat_of_nonneg (sq_nonneg _)]
      ring
    omega
  apply mul_right_cancel₀ (pow_ne_zero (2*M*k) hx)
  rw [H]
  unfold k at Z
  simp only [theta,Nat.cast_one,one_mul,Nat.cast_zero,zero_mul,add_zero,Z, mul_one,← pow_mul]
  have H' := congrArg (fun n => x^n) E
  simp only [pow_add] at H'
  simp only [pow_add]
  linear_combination v^M*u^k * H'

lemma electronWindow [IsDomain R] (x u v : R) (hx : x ≠ 0) (hu : u*v = 1) (M : ℕ) :
    ∏ i ∈ range M, oddPair x u v 1 0 i =
    ∑ k ∈ range (M+M+1), theta x u v 1 0 (k-M : ℤ) * G (x^(2*1)) k (M+M-k) := by
  rw [window, ← choices, byCount]
  apply sum_congr rfl
  intro k hk
  rw [word_sum,mul_sum]
  apply sum_congr rfl
  intro l hl
  obtain ⟨he,hf⟩ := (mem_words ..).mp hl
  have hl : l.length = M+M := by
    have := counts l
    rw [mem_range] at hk
    omega
  rw [energy x u v hx hu M l hl,he]

/-- comb.partitions.triple-product.proof-by-electrons-and-holes.
Each finite window uses the occupied levels and their displacements, independently
of the shifted product expansion. -/
theorem electrons :
    diagonal (productSide (z 1) (z (-1)) 1 0) = diagonal (sumSide (z 1) (z (-1)) 1 0) := by
  apply PowerSeries.ext
  intro j
  simp only [diagonal,coeff_mk]
  apply sub_eq_zero.mp
  rw [← map_sub]
  exact X_pow_dvd_iff.mp (truncationVia _ _ 1 0 (by decide) _ (j+1) le_rfl
    (electronWindow X _ _ X_ne_zero unitZ _)) j (by omega)

end
end Arche.Lessons.Partitions.TripleProduct
