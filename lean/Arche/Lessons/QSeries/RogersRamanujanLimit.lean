import Mathlib
import Arche.Lessons.QSeries.RogersRamanujanFinite

/-! Step 5 of nt.q-series.rogers-ramanujan.proof: the limit of the coefficients, the triple
product, and the two identities. The number `h` is `0` for the first identity (`j = 1`) and `1`
for the second (`j = 3`), so that `j = 2h+1`. -/

namespace Arche.Lessons.QSeries.RogersRamanujanLimit
open Finset PowerSeries
open Arche.Lessons.Partitions.Gaussian Arche.Lessons.Partitions.TripleProduct
open Arche.Lessons.QSeries.Series Arche.Lessons.QSeries.RogersRamanujanFinite
noncomputable section

variable {K : Type} [Field K]

/-- The exponent `(5m² + (2h+1)m)/2`, which is not negative. -/
def ex (h : ℕ) (m : ℤ) : ℕ := ((5*m^2+(2*h+1)*m)/2).toNat

lemma ex_low (h : ℕ) (hh : h ≤ 1) (m : ℤ) :
    (m.natAbs : ℤ) ≤ 5*m^2+(2*h+1)*m ∧ m.natAbs/2 ≤ ex h m := by
  have l : (m.natAbs : ℤ) ≤ 5*m^2+(2*h+1)*m := by
    simpa using lower 5 (2*h+1) (by omega) m
  refine ⟨l, ?_⟩
  unfold ex
  generalize 5*m^2+(2*h+1)*m = A at *
  omega

lemma ex_twice (h : ℕ) (hh : h ≤ 1) (m : ℤ) : 2*ex h m = (5*m^2+(2*h+1)*m).toNat := by
  have l := (ex_low h hh m).1
  have ev : (2:ℤ) ∣ 5*m^2+(2*h+1)*m := by
    obtain ⟨w, hw⟩ := (Int.even_mul_succ_self m).two_dvd
    exact ⟨2*m^2+h*m+w, by linear_combination hw⟩
  unfold ex
  generalize 5*m^2+(2*h+1)*m = A at *
  omega

/-! ### The finite identity between power series -/

lemma inSeries (h : ℕ) (hh : h ≤ 1) (N : ℕ) :
    ∑ m ∈ Icc (-(N:ℤ)) N, (-1)^m.natAbs * (X : K⟦X⟧)^ex h m *
      (e (N-m).toNat * e (N+m).toNat) =
    ∑ s ∈ range (N+1), X^(s^2+h*s) * (e (N-s) * e s) := by
  apply inj
  have left : algebraMap K⟦X⟧ (F K) (∑ m ∈ Icc (-(N:ℤ)) N, (-1)^m.natAbs * X^ex h m *
      (e (N-m).toNat * e (N+m).toNat)) = S 5 (2*h+1) N := by
    rw [map_sum, S]
    apply sum_congr rfl
    intro m _
    have l := (ex_low h hh m).1
    have nn : 0 ≤ (5*m^2+(2*h+1)*m)/2 := by omega
    simp only [map_mul, map_pow, map_neg, map_one]
    change _ * q K^ex h m * (E _ * E _) = _
    rw [← zpow_natCast (q K) (ex h m), ex, Int.toNat_of_nonneg nn]
  rw [left, map_sum]
  simp only [map_mul, map_pow]
  change _ = ∑ s ∈ range (N+1), q K^(s^2+h*s) * (E (N-s) * E s)
  interval_cases h
  · simpa using finite₁ (K := K) N
  · simpa using finite₃ (K := K) N

/-! ### The triple product with `q^(5/2)` for `q` and `z = -q^(j/2)` -/

def theta5 (h N : ℕ) : K⟦X⟧ := ∑ m ∈ Icc (-(N:ℤ)) N, (-1)^m.natAbs * X^ex h m

/-- Two residue classes modulo five. -/
def classes (a b N : ℕ) : K⟦X⟧ := ∏ i ∈ range N, ((1-X^(5*i+a))*(1-X^(5*i+b)))

/-- The certified triple product in the variable `X²`, read in the variable `X`. -/
lemma triple (h : ℕ) (hh : h ≤ 1) (d N : ℕ) (hN : 4*d ≤ N) :
    cut d (theta5 (K := K) h N) = cut d (classes (3+h) (2-h) N * euler (X^5) N) := by
  symm
  rw [cut_iff]
  have window := finite (X : K⟦X⟧) (-1) (-1) X_ne_zero (by simp) 5 (2*h+1) (by omega) N
  have D := truncationVia (R := K) (-1) (-1) 5 (2*h+1) (by omega) N (2*d) (by omega) window
  have product : (∏ i ∈ range N, oddPair (X : K⟦X⟧) (-1) (-1) 5 (2*h+1) i) *
      euler (X^(2*5)) N = expand 2 (by decide) (classes (3+h) (2-h) N * euler (X^5) N) := by
    have five : expand 2 (by decide) (euler (X^5 : K⟦X⟧) N) = euler (X^(2*5)) N := by
      simp only [euler, map_prod, map_sub, map_one, map_pow, expand_X, ← pow_mul, mul_assoc]
    have pairs (i : ℕ) : oddPair (X : K⟦X⟧) (-1) (-1) 5 (2*h+1) i =
        expand 2 (by decide) ((1-X^(5*i+(3+h)))*(1-X^(5*i+(2-h)))) := by
      simp only [map_mul, map_sub, map_one, map_pow, expand_X, ← pow_mul]
      rw [oddPair, show 5*(2*i+1)+(2*h+1) = 2*(5*i+(3+h)) by omega,
        show 5*(2*i+1)-(2*h+1) = 2*(5*i+(2-h)) by omega]
      ring
    rw [map_mul, five, classes, map_prod]
    simp_rw [pairs]
  have sum : ∑ k ∈ range (N+N+1), theta (X : K⟦X⟧) (-1) (-1) 5 (2*h+1) (k-N : ℤ) =
      expand 2 (by decide) (theta5 h N) := by
    rw [theta5, map_sum]
    apply sum_nbij' (i := fun k : ℕ => (k:ℤ)-N) (j := fun m : ℤ => (m+N).toNat)
    · intro k hk; rw [mem_range] at hk; rw [mem_Icc]; omega
    · intro m hm; rw [mem_Icc] at hm; rw [mem_range]; omega
    · intro k _; omega
    · intro m hm; rw [mem_Icc] at hm; omega
    · intro k _
      generalize (k:ℤ)-N = m
      simp only [theta, ← pow_add, map_mul, map_pow, map_neg, map_one, expand_X, ← pow_mul,
        ex_twice h hh]
      rw [show m.toNat+(-m).toNat = m.natAbs by omega]
      push_cast
      rfl
  rw [product, sum, ← map_sub] at D
  apply X_pow_dvd_iff.mpr
  intro i hi
  rw [← coeff_expand_mul 2 (by decide)]
  exact X_pow_dvd_iff.mp D _ (by omega)

/-- Every factor of `(q)_∞` belongs to one of the five classes. -/
lemma allClasses (h : ℕ) (hh : h ≤ 1) (N : ℕ) :
    euler (X : K⟦X⟧) (5*N) =
      classes (3+h) (2-h) N * euler (X^5) N * classes (1+h) (4-h) N := by
  induction N with
  | zero => simp [classes, euler]
  | succ N ih =>
    unfold classes euler at *
    rw [show 5*(N+1) = 5*N+1+1+1+1+1 by ring]
    simp only [prod_range_succ]
    rw [ih, ← pow_mul]
    interval_cases h <;> ring_nf

/-! ### The limit -/

def side (h N : ℕ) : K⟦X⟧ := ∑ s ∈ range (N+1), X^(s^2+h*s) * e s

/-- Through degree `d-1` the sum is the reciprocal of the product. -/
theorem limit (h : ℕ) (hh : h ≤ 1) (d N : ℕ) (hN : 4*d ≤ N) :
    cut d (side (K := K) h N * classes (1+h) (4-h) N) = 1 := by
  let ε := cut d (e (K := K) d)
  have fixed (n : ℕ) (hn : d ≤ n) : cut d (e (K := K) n) = ε := e_stable d n hn
  have I := congrArg (cut (K := K) d) (inSeries h hh N)
  have left : cut d (∑ m ∈ Icc (-(N:ℤ)) N, (-1)^m.natAbs * (X : K⟦X⟧)^ex h m *
      (e (N-m).toNat * e (N+m).toNat)) = cut d (theta5 h N) * (ε*ε) := by
    rw [theta5, map_sum, map_sum, sum_mul]
    apply sum_congr rfl
    intro m _
    rw [map_mul, map_mul, map_mul (cut d) (e _)]
    by_cases hm : m.natAbs < 2*d
    · rw [fixed _ (by omega), fixed _ (by omega)]
    · have := (ex_low h hh m).2
      rw [map_pow (cut d) X, cut_X d _ (by omega)]
      simp
  have right : cut d (∑ s ∈ range (N+1), (X : K⟦X⟧)^(s^2+h*s) * (e (N-s) * e s)) =
      ε * cut d (side h N) := by
    rw [side, map_sum, map_sum, mul_sum]
    apply sum_congr rfl
    intro s _
    simp only [map_mul]
    by_cases hs : s < d
    · rw [fixed _ (by omega)]; ring
    · have : d ≤ s^2+h*s := by nlinarith
      rw [map_pow, cut_X d _ this]
      simp
  rw [left, right, triple h hh d N hN] at I
  have unit : cut d (euler (X : K⟦X⟧) d) * ε = 1 := by rw [← map_mul, mul_e, map_one]
  have all : cut d (euler (X : K⟦X⟧) (5*N)) * ε = 1 := by
    rw [← fixed (5*N) (by omega), ← map_mul, mul_e, map_one]
  rw [allClasses h hh, map_mul] at all
  rw [map_mul]
  linear_combination (-(cut d (side h N) * cut d (classes (1+h) (4-h) N)) + ε *
      cut d (classes (3+h) (2-h) N * euler (X^5) N) * cut d (classes (1+h) (4-h) N)) * unit
    - cut d (euler X d) * cut d (classes (1+h) (4-h) N) * I + all

/-- The common value of both sides. -/
def value (h : ℕ) : K⟦X⟧ := mk fun j => coeff j (side h j)

lemma side_stable (h d N : ℕ) (hN : d ≤ N+1) :
    cut d (side (K := K) h N) = cut d (value h) := by
  have step (n : ℕ) (hn : d ≤ n+1) : cut d (side (K := K) h (n+1)) = cut d (side h n) := by
    have : d ≤ (n+1)^2+h*(n+1) := by nlinarith
    rw [side, sum_range_succ, map_add, map_mul, map_pow, cut_X d _ this, zero_mul, add_zero, side]
  have up (n m : ℕ) (hn : d ≤ n+1) (hm : n ≤ m) :
      cut d (side (K := K) h m) = cut d (side h n) := by
    induction m, hm using Nat.le_induction with
    | base => rfl
    | succ m hm ih => rw [step m (by omega), ih]
  rw [cut_iff]
  apply X_pow_dvd_iff.mpr
  intro j hj
  rw [map_sub, value, coeff_mk, sub_eq_zero]
  have gen (n m : ℕ) (hn : j+1 ≤ n+1) (hm : n ≤ m) :
      coeff j (side (K := K) h m) = coeff j (side h n) := by
    induction m, hm using Nat.le_induction with
    | base => rfl
    | succ m hm ih =>
      rw [← ih, side, sum_range_succ, map_add, ← side,
        coeff_X_pow_mul', ite_eq_right (by nlinarith), add_zero]
  exact gen j N le_rfl (by omega)

lemma unitFactor (n : ℕ) (hn : 0 < n) : constantCoeff (1-(X : K⟦X⟧)^n) = 1 := by
  simp [hn.ne']

/-- One factor `1/((1-q^(5m+1+h))(1-q^(5m+4-h)))` of the product. -/
def factor (h m : ℕ) : K⟦X⟧ := ((1-X^(5*m+(1+h)))*(1-X^(5*m+(4-h))))⁻¹

lemma factor_mul (h : ℕ) (hh : h ≤ 1) (m : ℕ) :
    factor h m * ((1-(X : K⟦X⟧)^(5*m+(1+h)))*(1-X^(5*m+(4-h)))) = 1 := by
  apply PowerSeries.inv_mul_cancel
  rw [map_mul, unitFactor _ (by omega), unitFactor _ (by omega), one_mul]
  exact one_ne_zero

lemma factor_one (h : ℕ) (hh : h ≤ 1) (d m : ℕ) (hm : d ≤ m) :
    cut d (factor (K := K) h m) = 1 := by
  have g := congrArg (cut (K := K) d) (factor_mul h hh m)
  simp only [map_mul, map_sub, map_one, map_pow] at g
  rwa [cut_X d _ (by omega), cut_X d _ (by omega), sub_zero, one_mul, mul_one] at g

lemma product_value (h : ℕ) (hh : h ≤ 1) (d N : ℕ) (hN : 4*d ≤ N) :
    cut d (∏ m ∈ range N, factor (K := K) h m) = cut d (value h) := by
  have a := limit (K := K) h hh d N hN
  have b : (∏ m ∈ range N, factor (K := K) h m) * classes (1+h) (4-h) N = 1 := by
    rw [classes, ← prod_mul_distrib]
    exact prod_eq_one fun m _ => factor_mul h hh m
  have b' := congrArg (cut (K := K) d) b
  rw [map_mul, map_one] at b'
  rw [map_mul, side_stable h d N (by omega)] at a
  linear_combination (-(cut d (∏ m ∈ range N, factor (K := K) h m))) * a + cut d (value h) * b'

open scoped PowerSeries.WithPiTopology
open Filter

/-- Step 5. Both sides converge coefficient by coefficient, to the same power series. In both
limits every coefficient is constant from some point on, so any topology of `K` is allowed. -/
theorem identity [TopologicalSpace K] (h : ℕ) (hh : h ≤ 1) :
    HasSum (fun n : ℕ => (X : K⟦X⟧)^(n^2+h*n) * (euler X n)⁻¹) (value h) ∧
    HasProd (fun m : ℕ => factor (K := K) h m) (value h) := by
  constructor
  · rw [HasSum]
    apply (WithPiTopology.tendsto_iff_coeff_tendsto ..).mpr
    intro j
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_ge_atTop (range (j+1))] with t ht
    rw [value, coeff_mk, side, map_sum, map_sum]
    apply sum_subset ht
    intro s _ hs
    rw [mem_range] at hs
    rw [coeff_X_pow_mul', ite_eq_right (by nlinarith)]
  · rw [HasProd]
    apply (WithPiTopology.tendsto_iff_coeff_tendsto ..).mpr
    intro j
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_ge_atTop (range (4*(j+1)))] with t ht
    apply cut_coeff (d := j+1) _ (Nat.lt_succ_self j)
    rw [← product_value h hh (j+1) _ le_rfl, map_prod, map_prod]
    apply prod_subset ht
    intro m _ hm
    rw [mem_range] at hm
    exact factor_one h hh _ _ (by omega)

end
end Arche.Lessons.QSeries.RogersRamanujanLimit
