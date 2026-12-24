import Arche.Lessons.Partitions.Gaussian
import Arche.Lessons.Hypergeometric.SharedB

namespace Arche.Lessons.Hypergeometric.QAnalogue
open Finset SharedB Filter Topology
open Arche.Lessons.Partitions (Gaussian.G Gaussian.fac Gaussian.factorial Gaussian.edges)

noncomputable section

/-- The Gaussian binomial coefficient as a polynomial: the sum of `X^|λ|` over the partitions
with at most `k` parts, all of size at most `m-k`; it is 0 for `k > m`. -/
def gaussPoly (m k : ℕ) : Polynomial ℤ :=
  if k ≤ m then Gaussian.G (Polynomial.X : Polynomial ℤ) k (m-k) else 0

section Field
variable {K : Type*} [Field K]

/-- The value of the Gaussian binomial coefficient at `q`. -/
def g (q : K) (m k : ℕ) : K := (gaussPoly m k).eval₂ (Int.castRingHom K) q

/-- The product `(x)_{k;q}`. -/
def qrise (x q : K) (k : ℕ) : K := ∏ i ∈ range k, (1 - x * q^i)

/-- The term with the number `k`. -/
def T (q b c : K) (m k : ℕ) : K :=
  (-1)^k * q^((k:ℤ)*(k+1)/2 - m*k) * g q m k * qrise b q k * qrise (c*q^k) q (m-k)

/-! ### Step 1 -/

private lemma fac_succ (n : ℕ) : Gaussian.fac (Polynomial.X : Polynomial ℤ) (n+1) =
    Gaussian.fac Polynomial.X n * ∑ j ∈ range (n+1), Polynomial.X^j := prod_range_succ _ _

private lemma fac_ne (n : ℕ) : Gaussian.fac (Polynomial.X : Polynomial ℤ) n ≠ 0 := by
  intro h
  have := congrArg (Polynomial.eval 0) h
  rw [Gaussian.fac, Polynomial.eval_prod] at this
  simp [Polynomial.eval_finsetSum, sum_range_succ'] at this

private lemma poly_zero (m : ℕ) : gaussPoly m 0 = 1 := by simp [gaussPoly]

private lemma poly_self (m : ℕ) : gaussPoly m m = 1 := by simp [gaussPoly]

private lemma poly_large {m k : ℕ} (h : m < k) : gaussPoly m k = 0 := by
  rw [gaussPoly, ite_eq_right (by omega)]

private lemma poly_fac (k w : ℕ) :
    gaussPoly (k+w) k * Gaussian.fac Polynomial.X k * Gaussian.fac Polynomial.X w =
      Gaussian.fac Polynomial.X (k+w) := by
  rw [gaussPoly, ite_eq_left (Nat.le_add_right k w), Nat.add_sub_cancel_left, Gaussian.factorial]

/-- Step 1. The two rules of Pascal, as equations of polynomials, from the product formula. -/
private lemma pascal {m k : ℕ} (h : k ≤ m) :
    gaussPoly (m+1) (k+1) = gaussPoly m (k+1) + Polynomial.X^(m-k) * gaussPoly m k ∧
    gaussPoly (m+1) (k+1) = Polynomial.X^(k+1) * gaussPoly m (k+1) + gaussPoly m k := by
  rcases h.eq_or_lt with rfl | h
  · simp [poly_self, poly_large (Nat.lt_succ_self k)]
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_lt h
  have h1 := poly_fac (k+1) (j+1)
  have h2 := poly_fac (k+1) j
  have h3 := poly_fac k (j+1)
  rw [show k+1+(j+1) = k+j+1+1 by ring] at h1
  rw [show k+1+j = k+j+1 by ring] at h2
  rw [show k+(j+1) = k+j+1 by ring] at h3
  have s1 : ∑ i ∈ range (k+j+1+1), (Polynomial.X : Polynomial ℤ)^i =
      ∑ i ∈ range (j+1), Polynomial.X^i + Polynomial.X^(j+1) * ∑ i ∈ range (k+1), Polynomial.X^i := by
    rw [show k+j+1+1 = (j+1)+(k+1) by ring, sum_range_add, mul_sum]
    simp only [pow_add]
  have s2 : ∑ i ∈ range (k+j+1+1), (Polynomial.X : Polynomial ℤ)^i =
      Polynomial.X^(k+1) * ∑ i ∈ range (j+1), Polynomial.X^i + ∑ i ∈ range (k+1), Polynomial.X^i := by
    rw [show k+j+1+1 = (k+1)+(j+1) by ring, sum_range_add, mul_sum, add_comm]
    simp only [pow_add]
  have ne := mul_ne_zero (fac_ne (k+1)) (fac_ne (j+1))
  rw [show k+j+1-k = j+1 by omega]
  constructor
  · apply mul_right_cancel₀ ne
    rw [← mul_assoc, h1, fac_succ (k+j+1), s1]
    rw [fac_succ k, fac_succ j] at *
    linear_combination (-∑ i ∈ range (j+1), (Polynomial.X : Polynomial ℤ)^i) * h2 -
      Polynomial.X^(j+1) * (∑ i ∈ range (k+1), (Polynomial.X : Polynomial ℤ)^i) * h3
  · apply mul_right_cancel₀ ne
    rw [← mul_assoc, h1, fac_succ (k+j+1), s2]
    rw [fac_succ k, fac_succ j] at *
    linear_combination (-Polynomial.X^(k+1) * ∑ i ∈ range (j+1), (Polynomial.X : Polynomial ℤ)^i)
      * h2 - (∑ i ∈ range (k+1), (Polynomial.X : Polynomial ℤ)^i) * h3

private lemma g_zero (q : K) (m : ℕ) : g q m 0 = 1 := by simp [g, poly_zero]

private lemma g_large (q : K) {m k : ℕ} (h : m < k) : g q m k = 0 := by simp [g, poly_large h]

private lemma pascal₁ (q : K) {m k : ℕ} (h : k ≤ m) :
    g q (m+1) (k+1) = g q m (k+1) + q^(m-k) * g q m k := by
  simpa [g] using congrArg (Polynomial.eval₂ (Int.castRingHom K) q) (pascal h).1

private lemma pascal₂ (q : K) {m k : ℕ} (h : k ≤ m) :
    g q (m+1) (k+1) = q^(k+1) * g q m (k+1) + g q m k := by
  simpa [g] using congrArg (Polynomial.eval₂ (Int.castRingHom K) q) (pascal h).2

/-! ### Step 2 -/

private lemma qrise_succ (x q : K) (k : ℕ) : qrise x q (k+1) = qrise x q k * (1 - x*q^k) :=
  prod_range_succ _ _

private lemma qrise_succ' (x q : K) (k : ℕ) : qrise x q (k+1) = (1-x) * qrise (x*q) q k := by
  rw [qrise, prod_range_succ', mul_comm, qrise]
  congr 1
  · simp
  · exact prod_congr rfl fun i _ => by ring

private lemma triangle (k : ℕ) : ((k+1:ℕ):ℤ)*((k+1:ℕ)+1)/2 = (k:ℤ)*(k+1)/2 + (k+1) := by
  have : ((k+1:ℕ):ℤ)*((k+1:ℕ)+1) = (k:ℤ)*(k+1) + 2*(k+1) := by push_cast; ring
  rw [this]; omega

private lemma ruleZero (q b c : K) (m : ℕ) :
    T q b c (m+1) 0 = (q^(-((0:ℕ):ℤ)) - c*q^m) * T q b c m 0 := by
  simp only [T, g_zero, Nat.sub_zero, qrise_succ]
  simp; ring

/-- Step 2 for the place `k+1`, `0 ≤ k ≤ m`. -/
private lemma rule {q : K} (hq : q ≠ 0) (b c : K) {m k : ℕ} (h : k ≤ m) :
    T q b c (m+1) (k+1) =
      (q^(-((k+1:ℕ):ℤ)) - c*q^m) * T q b c m (k+1) - (q^(-(k:ℤ)) - b) * T q b c m k := by
  rcases h.eq_or_lt with rfl | h
  · -- the place m+1
    have e : q^(((k+1:ℕ):ℤ)*((k+1:ℕ)+1)/2 - (k+1:ℕ)*(k+1:ℕ)) =
        q^((k:ℤ)*(k+1)/2 - k*k) * q^(-(k:ℤ)) := by
      rw [← zpow_add₀ hq, triangle]; congr 1; push_cast; ring
    have i : q^(-(k:ℤ)) * q^k = 1 := by
      rw [← zpow_natCast, ← zpow_add₀ hq, neg_add_cancel, zpow_zero]
    have self (n : ℕ) : g q n n = 1 := by simp [g, poly_self]
    rw [T, T, T, g_large q (Nat.lt_succ_self k), e, self, self, qrise_succ b]
    simp only [Nat.sub_self]
    rw [pow_succ]
    simp only [qrise, range_zero, prod_empty]
    linear_combination (-1)^k * q^((k:ℤ)*(k+1)/2 - k*k) *
      (∏ i ∈ range k, (1 - b*q^i)) * b * i
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_lt h
  let m := k+j+1
  let Q : K := q^(((k+1:ℕ):ℤ)*((k+1:ℕ)+1)/2 - m*(k+1:ℕ) - (k+1:ℕ))
  let E : K := (-1)^(k+1) * Q * qrise b q (k+1) * qrise (c*q^(k+1)) q j
  have next : T q b c (m+1) (k+1) = g q (m+1) (k+1) * (1 - c*q^m) * E := by
    have e : (((k+1:ℕ):ℤ)*((k+1:ℕ)+1)/2 - (m+1:ℕ)*(k+1:ℕ)) =
        ((k+1:ℕ):ℤ)*((k+1:ℕ)+1)/2 - m*(k+1:ℕ) - (k+1:ℕ) := by push_cast; ring
    rw [T, e, show m+1-(k+1) = j+1 by omega, qrise_succ (c*_),
      show c*q^(k+1)*q^j = c*q^m by simp only [m]; ring]
    simp only [E, Q]; ring
  have same : (q^(-((k+1:ℕ):ℤ)) - c*q^m) * T q b c m (k+1) =
      g q m (k+1) * (1 - c*q^m*q^(k+1)) * E := by
    have e : q^(((k+1:ℕ):ℤ)*((k+1:ℕ)+1)/2 - m*(k+1:ℕ)) = Q * q^(k+1) := by
      simp only [Q]
      rw [← zpow_natCast q (k+1), ← zpow_add₀ hq, sub_add_cancel]
    have i : q^(-((k+1:ℕ):ℤ)) * q^(k+1) = 1 := by
      rw [← zpow_natCast q (k+1), ← zpow_add₀ hq, neg_add_cancel, zpow_zero]
    rw [T, e, show m-(k+1) = j by omega]
    simp only [E]
    linear_combination (g q m (k+1) * (-1)^(k+1) * Q * qrise b q (k+1) *
      qrise (c*q^(k+1)) q j) * i
  have before : -((q^(-(k:ℤ)) - b) * T q b c m k) = q^(m-k) * g q m k * (1 - c*q^k) * E := by
    have e : q^((k:ℤ)*(k+1)/2 - m*k) = Q * q^m := by
      simp only [Q]
      rw [← zpow_natCast q m, ← zpow_add₀ hq, triangle]; congr 1; push_cast; ring
    have p : q^m = q^(m-k) * q^k := by rw [← pow_add]; congr 1; omega
    have i : q^(-(k:ℤ)) * q^k = 1 := by
      rw [← zpow_natCast, ← zpow_add₀ hq, neg_add_cancel, zpow_zero]
    rw [T, e, show m-k = j+1 by omega, qrise_succ' (c*_), ← show m-k = j+1 by omega, p,
      show c*q^k*q = c*q^(k+1) by ring]
    simp only [E]
    rw [qrise_succ b]
    linear_combination (-(-1)^k * Q * q^(m-k) * g q m k * qrise b q k * (1 - c*q^k) *
      qrise (c*q^(k+1)) q j) * i
  have p : q^m = q^(m-k) * q^k := by rw [← pow_add]; congr 1; omega
  rw [sub_eq_add_neg, same, before, next]
  linear_combination E * pascal₁ q h.le - E * c * q^m * pascal₂ q h.le - E * c * g q m k * p

/-! ### Step 3 -/

private lemma outside (q b c : K) {m k : ℕ} (h : m < k) : T q b c m k = 0 := by
  simp [T, g_large q h]

private lemma recurrence {q : K} (hq : q ≠ 0) (b c : K) (m : ℕ) :
    ∑ k ∈ range (m+2), T q b c (m+1) k = (b - c*q^m) * ∑ k ∈ range (m+1), T q b c m k := by
  let u : ℕ → K := fun k => (q^(-(k:ℤ)) - c*q^m) * T q b c m k
  have whole : ∑ k ∈ range (m+1), u (k+1) + u 0 = ∑ k ∈ range (m+1), u k := by
    rw [← sum_range_succ', sum_range_succ]
    simp [u, outside q b c (Nat.lt_succ_self m)]
  rw [sum_range_succ', ruleZero,
    sum_congr rfl fun k hk => rule hq b c (Nat.le_of_lt_succ (mem_range.mp hk)),
    sum_sub_distrib, sub_add_eq_add_sub]
  change ∑ k ∈ range (m+1), u (k+1) + u 0 - _ = _
  rw [whole, ← sum_sub_distrib, mul_sum]
  exact sum_congr rfl fun k _ => by simp only [u]; ring

/-- Step 3. The first identity. -/
private lemma first {q : K} (hq : q ≠ 0) (b c : K) (m : ℕ) :
    ∑ k ∈ range (m+1), T q b c m k = ∏ i ∈ range m, (b - c*q^i) := by
  induction m with
  | zero => simp [T, qrise, g_zero]
  | succ m ih => rw [recurrence hq, ih, prod_range_succ, mul_comm]

/-! ### Step 4 -/

/-- The product formula multiplied by `(1-q)^m`; it holds for every `q`. -/
private lemma g_qrise (q : K) {m k : ℕ} (h : k ≤ m) :
    g q m k * qrise q q k * qrise q q (m-k) = qrise q q m := by
  have f (n : ℕ) : (1-q)^n * (Gaussian.fac Polynomial.X n).eval₂ (Int.castRingHom K) q =
      qrise q q n := by
    induction n with
    | zero => simp [Gaussian.fac, qrise]
    | succ n ih =>
      rw [fac_succ, Polynomial.eval₂_mul, qrise_succ, ← ih, Polynomial.eval₂_finsetSum]
      simp only [Polynomial.eval₂_X_pow]
      have := mul_neg_geom_sum q (n+1)
      linear_combination (1-q)^n * (Gaussian.fac Polynomial.X n).eval₂ (Int.castRingHom K) q * this
  have e := congrArg (Polynomial.eval₂ (Int.castRingHom K) q) (poly_fac k (m-k))
  rw [Nat.add_sub_cancel' h, Polynomial.eval₂_mul, Polynomial.eval₂_mul] at e
  rw [← f, ← f, ← f, ← e, g]
  have : (1-q)^m = (1-q)^k * (1-q)^(m-k) := by rw [← pow_add, Nat.add_sub_cancel' h]
  rw [this]; ring

/-- Step 4. `(q^{-m})_{k;q} = (-1)^k q^{k(k-1)/2-mk} [m,k] (q)_{k;q}`. -/
private lemma negative {q : K} (hq : q ≠ 0) {m k : ℕ} (h : k ≤ m)
    (hr : ∀ i, 1 ≤ i → i ≤ m → q^i ≠ 1) :
    qrise (q^(-(m:ℤ))) q k * q^k =
      (-1)^k * q^((k:ℤ)*(k+1)/2 - m*k) * g q m k * qrise q q k := by
  have flip : ∀ k ≤ m, qrise (q^(-(m:ℤ))) q k * q^k =
      (-1)^k * q^((k:ℤ)*(k+1)/2 - m*k) * ∏ i ∈ range k, (1 - q^(m-i)) := by
    intro k hk
    induction k with
    | zero => simp [qrise]
    | succ k ih =>
      have e : q^(((k+1:ℕ):ℤ)*((k+1:ℕ)+1)/2 - m*(k+1:ℕ)) =
          q^((k:ℤ)*(k+1)/2 - m*k) * (q^(-(m:ℤ)) * q^k * q) := by
        rw [← zpow_natCast q k, ← zpow_add₀ hq, ← zpow_add_one₀ hq, ← zpow_add₀ hq, triangle]
        congr 1; push_cast; ring
      have i : q^(-(m:ℤ)) * q^k * q^(m-k) = 1 := by
        rw [mul_assoc, ← pow_add, Nat.add_sub_cancel' (by omega), ← zpow_natCast,
          ← zpow_add₀ hq, neg_add_cancel, zpow_zero]
      rw [qrise_succ, prod_range_succ, e]
      linear_combination (1 - q^(-(m:ℤ))*q^k) * q * ih (by omega) -
        (-1)^k * q^((k:ℤ)*(k+1)/2 - m*k) * q * (∏ i ∈ range k, (1 - q^(m-i))) * i
  have ne : qrise q q (m-k) ≠ 0 := by
    rw [qrise, prod_ne_zero_iff]
    intro i hi
    have := hr (i+1) (by omega) (by have := mem_range.mp hi; omega)
    rw [pow_succ'] at this
    exact sub_ne_zero.mpr this.symm
  have upper : ∏ i ∈ range k, (1 - q^(m-i)) = g q m k * qrise q q k := by
    apply mul_right_cancel₀ ne
    rw [g_qrise q h, ← prod_range_reflect, mul_comm]
    have : qrise q q m = qrise q q (m-k) * ∏ i ∈ range k, (1 - q*q^(m-k+i)) := by
      rw [qrise, qrise, ← prod_range_add, Nat.sub_add_cancel h]
    rw [this]
    congr 1
    apply prod_congr rfl
    intro i hi
    have := mem_range.mp hi
    rw [← pow_succ']
    congr 2; omega
  rw [flip k h, upper]; ring

private lemma qrise_split (c q : K) {m k : ℕ} (h : k ≤ m) :
    qrise c q m = qrise c q k * qrise (c*q^k) q (m-k) := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [Nat.add_sub_cancel_left, qrise, prod_range_add]
  congr 1
  exact prod_congr rfl fun i _ => by ring

/-- Step 4. The second identity; no denominator is 0. -/
private lemma second {q : K} (hq : q ≠ 0) {b c : K} {m : ℕ} (hb : b ≠ 0)
    (hc : qrise c q m ≠ 0) (hr : ∀ i, 1 ≤ i → i ≤ m → q^i ≠ 1) :
    (∀ k ≤ m, qrise c q k * qrise q q k ≠ 0) ∧
    ∑ k ∈ range (m+1), qrise (q^(-(m:ℤ))) q k * qrise b q k / (qrise c q k * qrise q q k) * q^k =
      qrise (c/b) q m / qrise c q m * b^m := by
  have ne {k : ℕ} (h : k ≤ m) : qrise q q k ≠ 0 := by
    rw [qrise, prod_ne_zero_iff]
    intro i hi
    have := hr (i+1) (by omega) (by have := mem_range.mp hi; omega)
    rw [pow_succ'] at this
    exact sub_ne_zero.mpr this.symm
  refine ⟨fun k hk => mul_ne_zero (left_ne_zero_of_mul (qrise_split c q hk ▸ hc)) (ne hk), ?_⟩
  have right : ∏ i ∈ range m, (b - c*q^i) = b^m * qrise (c/b) q m := by
    rw [qrise, ← card_range m, ← prod_const, card_range, ← prod_mul_distrib]
    exact prod_congr rfl fun i _ => by field_simp
  have : qrise (c/b) q m / qrise c q m * b^m = (∑ k ∈ range (m+1), T q b c m k) / qrise c q m := by
    rw [first hq, right]; ring
  rw [this, sum_div]
  apply sum_congr rfl
  intro k hk
  have hk := Nat.le_of_lt_succ (mem_range.mp hk)
  have n := negative hq hk hr
  have h1 := ne hk
  rw [qrise_split c q hk] at hc ⊢
  have h2 := left_ne_zero_of_mul hc
  have h3 := right_ne_zero_of_mul hc
  rw [T, div_mul_eq_mul_div, div_eq_div_iff (mul_ne_zero h2 h1) hc]
  linear_combination qrise b q k * qrise c q k * qrise (c*q^k) q (m-k) * n

end Field

/-! ### The limit `q → 1` over the real numbers -/

private lemma quotientLimit (x : ℝ) :
    Tendsto (fun q : ℝ => (1 - q^x)/(1-q)) (𝓝[≠] 1) (𝓝 x) := by
  have h := (Real.hasDerivAt_rpow_const (x := 1) (p := x) (Or.inl one_ne_zero)).tendsto_slope
  rw [Real.one_rpow, mul_one] at h
  refine h.congr fun q => ?_
  rw [slope_def_field, Real.one_rpow, ← neg_sub 1 (q^x), ← neg_sub 1 q, neg_div_neg_eq]

private lemma nearPositive : ∀ᶠ q : ℝ in 𝓝[≠] 1, 0 < q ∧ 1 - q ≠ 0 := by
  have a : ∀ᶠ q : ℝ in 𝓝[≠] 1, 0 < q :=
    nhdsWithin_le_nhds (lt_mem_nhds one_pos)
  filter_upwards [a, self_mem_nhdsWithin] with q h1 h2
  exact ⟨h1, sub_ne_zero.mpr (Ne.symm h2)⟩

/-- `(q^x)_{k;q} / (1-q)^k → (x)_k`. -/
private lemma qriseLimit (x : ℝ) (k : ℕ) :
    Tendsto (fun q : ℝ => qrise (q^x) q k / (1-q)^k) (𝓝[≠] 1) (𝓝 (rise x k)) := by
  have h : Tendsto (fun q : ℝ => ∏ i ∈ range k, (1 - q^(x+i))/(1-q)) (𝓝[≠] 1)
      (𝓝 (rise x k)) := tendsto_finsetProd _ fun i _ => quotientLimit (x+i)
  refine h.congr' ?_
  filter_upwards [nearPositive] with q hq
  rw [prod_div_distrib, prod_const, card_range, qrise]
  congr 1
  exact prod_congr rfl fun i _ => by rw [Real.rpow_add hq.1, Real.rpow_natCast]

private lemma g_one {m k : ℕ} (h : k ≤ m) : g (1:ℝ) m k = m.choose k := by
  have f (n : ℕ) : (Gaussian.fac Polynomial.X n).eval₂ (Int.castRingHom ℝ) 1 = n.factorial := by
    induction n with
    | zero => simp [Gaussian.fac]
    | succ n ih =>
      rw [fac_succ, Polynomial.eval₂_mul, ih, Polynomial.eval₂_finsetSum, Nat.factorial_succ]
      simp [mul_comm]
  have e := congrArg (Polynomial.eval₂ (Int.castRingHom ℝ) 1) (poly_fac k (m-k))
  rw [Nat.add_sub_cancel' h, Polynomial.eval₂_mul, Polynomial.eval₂_mul, f, f, f] at e
  have h1 : (k.factorial : ℝ) ≠ 0 := by exact_mod_cast k.factorial_ne_zero
  have h2 : ((m-k).factorial : ℝ) ≠ 0 := by exact_mod_cast (m-k).factorial_ne_zero
  rw [Nat.cast_choose ℝ h, eq_div_iff (mul_ne_zero h1 h2), ← e, g]; ring

private lemma termLimit (β γ : ℝ) {m k : ℕ} (h : k ≤ m) :
    Tendsto (fun q : ℝ => T q (q^β) (q^γ) m k / (1-q)^m) (𝓝[≠] 1)
      (𝓝 ((-1)^k * m.choose k * rise β k * rise (γ+k) (m-k))) := by
  have p : Tendsto (fun q : ℝ => q^((k:ℤ)*(k+1)/2 - m*k)) (𝓝[≠] 1) (𝓝 1) := by
    have := (continuousAt_zpow₀ (1:ℝ) ((k:ℤ)*(k+1)/2 - m*k) (Or.inl one_ne_zero)).tendsto
    rw [one_zpow] at this
    exact this.mono_left nhdsWithin_le_nhds
  have c : Tendsto (fun q : ℝ => g q m k) (𝓝[≠] 1) (𝓝 (m.choose k)) := by
    rw [← g_one h]
    have : Continuous fun q : ℝ => g q m k := Polynomial.continuous_eval₂ _ _
    exact (this.tendsto 1).mono_left nhdsWithin_le_nhds
  have all := (((p.const_mul ((-1)^k)).mul c).mul (qriseLimit β k)).mul (qriseLimit (γ+k) (m-k))
  rw [mul_one] at all
  refine all.congr' ?_
  filter_upwards [nearPositive] with q hq
  have : (1-q)^m = (1-q)^k * (1-q)^(m-k) := by rw [← pow_add, Nat.add_sub_cancel' h]
  rw [T, this, Real.rpow_add hq.1, Real.rpow_natCast]
  have h1 := pow_ne_zero k hq.2
  have h2 := pow_ne_zero (m-k) hq.2
  field_simp

private lemma productLimit (β γ : ℝ) (m : ℕ) :
    Tendsto (fun q : ℝ => (∏ i ∈ range m, (q^β - q^γ*q^i)) / (1-q)^m) (𝓝[≠] 1)
      (𝓝 (rise (γ-β) m)) := by
  have h : Tendsto (fun q : ℝ => ∏ i ∈ range m, ((1 - q^(γ+i))/(1-q) - (1 - q^β)/(1-q)))
      (𝓝[≠] 1) (𝓝 (rise (γ-β) m)) := by
    have := tendsto_finsetProd (range m) fun i _ =>
      (quotientLimit (γ+(i:ℕ))).sub (quotientLimit β)
    rw [rise]
    convert this using 2
    exact prod_congr rfl fun i _ => by ring
  refine h.congr' ?_
  filter_upwards [nearPositive] with q hq
  rw [← card_range m, ← prod_const, card_range, ← prod_div_distrib]
  apply prod_congr rfl
  intro i _
  rw [Real.rpow_add hq.1, Real.rpow_natCast]; ring

/-- comb.hypergeometric.q-analogue.proof. Both identities in every field, and the limit
`q → 1` over the real numbers: each term and the right side, divided by `(1-q)^m`, converge
to those of comb.hypergeometric.vandermonde (a), so the limit of the identity is that one. -/
theorem qAnalogue (m : ℕ) {K : Type*} [Field K] {q : K} (hq : q ≠ 0) (b c : K) (β γ : ℝ) :
    (∑ k ∈ range (m+1), (-1)^k * q^((k:ℤ)*(k+1)/2 - m*k) *
        (gaussPoly m k).eval₂ (Int.castRingHom K) q * qrise b q k * qrise (c*q^k) q (m-k) =
      ∏ i ∈ range m, (b - c*q^i)) ∧
    (b ≠ 0 → qrise c q m ≠ 0 → (∀ i, 1 ≤ i → i ≤ m → q^i ≠ 1) →
      (∀ k ≤ m, qrise c q k * qrise q q k ≠ 0) ∧
      ∑ k ∈ range (m+1),
          qrise (q^(-(m:ℤ))) q k * qrise b q k / (qrise c q k * qrise q q k) * q^k =
        qrise (c/b) q m / qrise c q m * b^m) ∧
    (∀ k ≤ m, Tendsto (fun q : ℝ => T q (q^β) (q^γ) m k / (1-q)^m) (𝓝[≠] 1)
      (𝓝 ((-1)^k * m.choose k * rise β k * rise (γ+k) (m-k)))) ∧
    Tendsto (fun q : ℝ => (∏ i ∈ range m, (q^β - q^γ*q^i)) / (1-q)^m) (𝓝[≠] 1)
      (𝓝 (rise (γ-β) m)) ∧
    ∑ k ∈ range (m+1), (-1)^k * m.choose k * rise β k * rise (γ+k) (m-k) = rise (γ-β) m := by
  refine ⟨first hq b c m, second hq, fun k hk => termLimit β γ hk, productLimit β γ m, ?_⟩
  have left := tendsto_finsetSum (range (m+1)) fun k hk =>
    termLimit β γ (Nat.le_of_lt_succ (mem_range.mp hk))
  refine tendsto_nhds_unique (left.congr' ?_) (productLimit β γ m)
  filter_upwards [nearPositive] with q hq
  rw [← sum_div, first hq.1.ne']

end

end Arche.Lessons.Hypergeometric.QAnalogue
