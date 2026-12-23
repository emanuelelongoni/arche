import Mathlib
import Arche.Lessons.Partitions.TripleProduct
import Arche.Lessons.Partitions.Recursion

/-! Auxiliary lemmas for the certificates on q-series: Jacobi's triple product, certified in
`Arche.Lessons.Partitions.TripleProduct`, read as a convergent sum over the integers, its form with
triangular exponents, and Euler's product for odd and distinct parts. Power series carry the
topology in which each coefficient is finally constant. -/

namespace Arche.Lessons.QSeries.Shared
open PowerSeries PowerSeries.WithPiTopology Finset Filter
open Arche.Lessons.Partitions Arche.Lessons.Partitions.TripleProduct
open Arche.Lessons.Partitions.Gaussian (G rectangle)
noncomputable section

section limits
variable {R : Type} [CommRing R] [TopologicalSpace R]

lemma converge_family (w : ℕ → R⟦X⟧) (e : ℕ → ℕ) (h : ∀ i, i ≤ e i) :
    Multipliable fun i => 1 + w i * X ^ e i := by
  apply multipliable_one_add_of_tendsto_order_atTop_nhds_top
  refine ENat.tendsto_nhds_top_iff_natCast_lt.mpr fun n =>
    eventually_atTop.mpr ⟨n+1, fun i hi => ?_⟩
  refine lt_of_lt_of_le (b := ((n+1 : ℕ) : ℕ∞)) (by exact_mod_cast Nat.lt_succ_self n) ?_
  apply le_order
  intro j hj
  have : j < n+1 := by exact_mod_cast hj
  have := h i
  rw [coeff_mul_X_pow', ite_eq_right (by omega)]

lemma converge (w : R⟦X⟧) (e : ℕ → ℕ) (h : ∀ i, i ≤ e i) :
    Multipliable fun i => 1 + w * X ^ e i := converge_family (fun _ => w) e h

lemma converge_sub (e : ℕ → ℕ) (h : ∀ i, i ≤ e i) :
    Multipliable fun i => (1 : R⟦X⟧) - X ^ e i := by
  simpa [sub_eq_add_neg] using converge (-1 : R⟦X⟧) e h

lemma summable_of_low {f : ℕ → R⟦X⟧} (h : ∀ i j, j < i → coeff j (f i) = 0) : Summable f := by
  rw [summable_iff_summable_coeff]
  intro j
  apply summable_of_ne_finset_zero (s := range (j+1))
  intro i hi
  exact h i j (by simpa using hi)

/-- Partial products `p M` that agree with symmetric partial sums in low degrees: the unordered
sum is the limit of the products. -/
lemma windows [DiscreteTopology R] (f : ℤ → R⟦X⟧) (p : ℕ → R⟦X⟧) (S : R⟦X⟧)
    (hp : Tendsto p atTop (nhds S))
    (tail : ∀ (n : ℤ) (j : ℕ), j+1 < n.natAbs → coeff j (f n) = 0)
    (h : ∀ j M : ℕ, 2*(j+1) ≤ M →
      coeff j (p M) = coeff j (∑ k ∈ range (M+M+1), f (k-M : ℤ))) : HasSum f S := by
  rw [hasSum_iff_hasSum_coeff]
  intro j
  have ev := (tendsto_iff_coeff_tendsto R p atTop S).mp hp j
  rw [nhds_discrete, tendsto_pure] at ev
  obtain ⟨M, eq, hM⟩ := (ev.and (eventually_ge_atTop (2*(j+1)))).exists
  rw [← eq, h j M hM, map_sum]
  have e : ∑ k ∈ range (M+M+1), coeff j (f (k-M : ℤ)) =
      ∑ n ∈ (range (M+M+1)).image (fun k : ℕ => (k-M : ℤ)), coeff j (f n) := by
    rw [sum_image]
    intro a _ b _ hab
    simp only at hab
    omega
  rw [e]
  apply hasSum_sum_of_ne_finset_zero
  intro n hn
  apply tail
  by_contra! c
  exact hn (mem_image.mpr ⟨(n+M).toNat, mem_range.mpr (by omega), by omega⟩)

/-- A map applied to every coefficient. -/
def each {S : Type} [CommRing S] (g : R →+ S) : R⟦X⟧ →+ S⟦X⟧ where
  toFun f := mk fun n => g (coeff n f)
  map_zero' := by ext; simp
  map_add' f h := by ext; simp

lemma continuous_each {S : Type} [CommRing S] [TopologicalSpace S] [DiscreteTopology R]
    (g : R →+ S) : Continuous (each g) := by
  rw [continuous_iff_continuousAt]
  intro f
  refine (tendsto_iff_coeff_tendsto S _ _ _).mpr fun n => ?_
  simp only [each, AddMonoidHom.coe_mk, ZeroHom.coe_mk, coeff_mk]
  exact ((continuous_of_discreteTopology (f := g)).comp (continuous_coeff R n)).continuousAt

lemma continuous_map {S : Type} [CommRing S] [TopologicalSpace S] [DiscreteTopology R]
    (g : R →+* S) : Continuous (PowerSeries.map g) := by
  convert continuous_each g.toAddMonoidHom using 1
  funext f
  ext n
  simp [each]
end limits

section triple
variable {R : Type} [CommRing R] [IsDomain R] [TopologicalSpace R] [DiscreteTopology R]

/-- Jacobi's triple product with `q = X^a` and `z = u X^b`, as a convergent sum. -/
theorem triple (u v : R⟦X⟧) (hu : u*v = 1) (a b : ℕ) (hab : b < a) :
    HasSum (theta X u v a b)
      ((∏' i : ℕ, (1 + u*X^(a*(2*i+1)+b))) * (∏' i : ℕ, (1 + v*X^(a*(2*i+1)-b))) *
        ∏' i : ℕ, (1 - X^(2*a*(i+1)))) := by
  have A := (converge u (fun i => a*(2*i+1)+b) (fun i => by nlinarith)).hasProd.tendsto_prod_nat
  have B := (converge v (fun i => a*(2*i+1)-b) (fun i => by
    have : i+b ≤ a*(2*i+1) := by nlinarith
    omega)).hasProd.tendsto_prod_nat
  have C := (converge_sub (R := R) (fun i => 2*a*(i+1)) (fun i => by nlinarith)).hasProd.tendsto_prod_nat
  apply windows _ (productSide u v a b) _ (((A.mul B).mul C).congr (fun M => by
      simp only [productSide, oddPair, euler, prod_mul_distrib, ← pow_mul]))
  · intro n j h
    have := lower a b hab n
    rw [theta, coeff_mul_X_pow', ite_eq_right (by omega)]
  · intro j M h
    exact (product_stable u v a b hab j M h).trans
      ((congrArg _ (identity u v hu a b hab)).trans (sum_stable u v hu a b hab j M h).symm)

def tri (n : ℤ) : ℕ := (n*(n+1)/2).toNat

lemma tri_nonneg (n : ℤ) : 0 ≤ n^2+n := by
  rcases le_or_gt 0 n with h | h
  · positivity
  · nlinarith [show n ≤ -1 by omega]

lemma two_tri (n : ℤ) : ((2 * tri n : ℕ) : ℤ) = n^2+n := by
  have h := Int.two_mul_ediv_two_of_even (Int.even_mul_succ_self n)
  have := tri_nonneg n
  have e : n*(n+1) = n^2+n := by ring
  rw [e] at h
  unfold tri
  rw [e]
  push_cast
  rw [Int.toNat_of_nonneg (by omega), h]

lemma tri_large (n : ℤ) : n.natAbs ≤ tri n + 1 := by
  have h := two_tri n
  rcases le_or_gt 0 n with g | g
  · rcases eq_or_lt_of_le g with g | g
    · subst g; simp
    · have : n ≤ n^2 := by nlinarith
      omega
  · obtain ⟨m, rfl⟩ : ∃ m : ℕ, n = -((m:ℤ)+1) := ⟨(-n-1).toNat, by omega⟩
    have : (m:ℤ) ≤ m^2 := by exact_mod_cast Nat.le_self_pow (by decide) m
    have : (-((m:ℤ)+1))^2 + -((m:ℤ)+1) = m^2+m := by ring
    omega

lemma tri_symm (n : ℤ) : tri (-(n+1)) = tri n := by
  unfold tri; congr 2; ring

lemma tri_nat (n : ℕ) : tri n = n*(n+1)/2 := by
  unfold tri
  rw [show (n:ℤ)*(n+1) = ((n*(n+1) : ℕ) : ℤ) by push_cast; ring]
  omega

/-- The terms of the triple product after `q ↦ q^(1/2)` and `z ↦ u q^(1/2)`. -/
def triTerm (u v : R) (n : ℤ) : R⟦X⟧ := C (u^n.toNat * v^(-n).toNat) * X ^ tri n

omit [TopologicalSpace R] [DiscreteTopology R] in
/-- The finite triple product with `q = X` and `z = u X`. -/
lemma shiftedWindow (u v : R⟦X⟧) (hu : u*v = 1) (M : ℕ) :
    ∏ i ∈ range M, (1 + u*X^(2*(i+1))) * (1 + v*X^(2*i)) =
    ∑ k ∈ range (M+M+1), u^(k-M:ℤ).toNat * v^(-(k-M:ℤ)).toNat * X^(2*tri (k-M : ℤ)) *
      G (X^2) k (M+M-k) := by
  let f := algebraMap R⟦X⟧ (FractionRing R⟦X⟧)
  have inj := IsFractionRing.injective R⟦X⟧ (FractionRing R⟦X⟧)
  have X0 : f X ≠ 0 := (map_ne_zero_iff f inj).mpr X_ne_zero
  have U : f u * f v = 1 := by rw [← map_mul, hu, map_one]
  have V : (f u)⁻¹ = f v := inv_eq_of_mul_eq_one_right U
  have H := finiteField (f X) (f u * f X) X0 (mul_ne_zero (left_ne_zero_of_mul_eq_one U) X0) M
  apply inj
  change f _ = f _
  rw [map_prod, map_sum]
  have P (i : ℕ) : f ((1 + u*X^(2*(i+1))) * (1 + v*X^(2*i))) =
      pair (f X) (f u * f X) (f u * f X)⁻¹ i := by
    simp only [pair, map_mul, map_one, map_add, map_pow, mul_inv_rev, V]
    field_simp
    ring
  have W (n : ℤ) : f (u^n.toNat * v^(-n).toNat * X^(2*tri n)) =
      weight (f X) (f u * f X) (f u * f X)⁻¹ n := by
    simp only [weight, map_mul, map_pow, mul_inv_rev, V, mul_pow, inv_pow]
    have e : (f X)^(2*tri n) = (f X)^n.toNat * ((f X)^(-n).toNat)⁻¹ * (f X)^(n^2).toNat := by
      rw [← zpow_natCast, ← zpow_natCast, ← zpow_natCast, ← zpow_natCast, ← zpow_neg,
        ← zpow_add₀ X0, ← zpow_add₀ X0, two_tri, Int.toNat_of_nonneg (sq_nonneg n)]
      congr 1
      omega
    rw [e]; ring
  rw [prod_congr rfl fun i _ => P i, H]
  apply sum_congr rfl
  intro k _
  rw [map_mul, W]
  simp only [G, map_sum, map_pow]

omit [TopologicalSpace R] [DiscreteTopology R] in
/-- Replacing `X²` by `X`, that is, `q` by `q^(1/2)`. -/
lemma halvedWindow (u v : R) (hu : u*v = 1) (M : ℕ) :
    ∏ i ∈ range M, (1 + C u*X^(i+1)) * (1 + C v*X^i) =
    ∑ k ∈ range (M+M+1), triTerm u v (k-M : ℤ) * G X k (M+M-k) := by
  have H := shiftedWindow (C u) (C v) (by rw [← map_mul, hu, map_one]) M
  have inj : Function.Injective (expand (R := R) 2 (by decide)) := by
    intro f g h
    ext n
    rw [← coeff_expand_mul 2 (by decide) f, h, coeff_expand_mul]
  apply inj
  rw [map_prod, map_sum]
  simpa only [triTerm, G, map_mul, map_add, map_one, map_pow, map_sum, expand_C, expand_X,
    ← pow_mul] using H

omit [IsDomain R] [TopologicalSpace R] [DiscreteTopology R] in
/-- A Gaussian polynomial with two large indices is the inverse of Euler's product in low degrees. -/
lemma wideGaussian (d k w N : ℕ) (hk : d ≤ k) (hw : d ≤ w) (hN : d ≤ N) :
    (X : R⟦X⟧)^d ∣ G X k w * euler X N - 1 := by
  let I := Ideal.span ({(X : R⟦X⟧)^d} : Set R⟦X⟧)
  let f := Ideal.Quotient.mk I
  have H : f X ^ d = 0 := by
    rw [← map_pow]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (by simp))
  apply Ideal.mem_span_singleton.mp
  apply (Ideal.Quotient.eq_zero_iff_mem (I := I)).mp
  change f _ = 0
  have g : f (G X k w) = G (f X) k w := by simp only [G, map_sum, map_pow]
  have e : f (euler X N) = euler (f X) N := by
    simp only [euler, map_prod, map_sub, map_one, map_pow]
  rw [map_sub, map_mul, g, e, stable _ H N hN, wide _ H k w hk hw, map_one, sub_self]

/-- The triple product with `q^(1/2)` for `q` and `u q^(1/2)` for `z`. The factor of the second
product at `i = 0` is `1 + v`. -/
theorem triangular (u v : R) (hu : u*v = 1) :
    HasSum (triTerm u v)
      ((∏' i : ℕ, (1 + C u*X^(i+1))) * (∏' i : ℕ, (1 + C v*X^i)) *
        ∏' i : ℕ, (1 - (X : R⟦X⟧)^(i+1))) := by
  have A := (converge (C u) (fun i => i+1) (fun i => by omega)).hasProd.tendsto_prod_nat
  have B := (converge (C v) (fun i => i) (fun i => le_rfl)).hasProd.tendsto_prod_nat
  have D := (converge_sub (R := R) (fun i => i+1) (fun i => by omega)).hasProd.tendsto_prod_nat
  have low (n : ℤ) (j : ℕ) (h : j+1 < n.natAbs) : (X : R⟦X⟧)^(j+1) ∣ triTerm u v n := by
    have := tri_large n
    exact (pow_dvd_pow X (by omega)).mul_left _
  apply windows _ (fun M => (∏ i ∈ range M, (1 + C u*X^(i+1)) * (1 + C v*X^i)) * euler X M) _
    (((A.mul B).mul D).congr (fun M => by simp only [euler, prod_mul_distrib]))
  · intro n j h
    exact X_pow_dvd_iff.mp (low n j h) j (Nat.lt_succ_self j)
  · intro j M hM
    rw [halvedWindow u v hu, sum_mul, ← sub_eq_zero, ← map_sub, ← sum_sub_distrib]
    apply X_pow_dvd_iff.mp _ j (Nat.lt_succ_self j)
    apply dvd_sum
    intro k hk
    have := mem_range.mp hk
    rw [show ∀ x y z : R⟦X⟧, x*y*z-x = x*(y*z-1) by intros; ring]
    by_cases h : j+1 < (k-M:ℤ).natAbs
    · exact (low _ _ h).mul_right _
    · exact (wideGaussian _ _ _ _ (by omega) (by omega) (by omega)).mul_left _

end triple

section euler
open Arche.Lessons.Partitions.Recursion (E)

/-- Euler's products over distinct and over odd parts. -/
def D : ℤ⟦X⟧ := ∏' i : ℕ, (1 + X^(i+1))
def O : ℤ⟦X⟧ := ∏' i : ℕ, (1 - X^(2*i+1))

lemma E_ne_zero : E ≠ 0 := tprod_one_sub_X_pow_ne_zero ℤ

lemma plus (e : ℕ → ℕ) (h : ∀ i, i ≤ e i) : Multipliable fun i => (1 : ℤ⟦X⟧) + X^e i := by
  simpa using converge (1 : ℤ⟦X⟧) e h

/-- Even and odd factors of Euler's product. -/
lemma split : O * ∏' i : ℕ, (1 - (X : ℤ⟦X⟧)^(2*i+1+1)) = E :=
  tprod_even_mul_odd (f := fun i : ℕ => 1 - (X : ℤ⟦X⟧)^(i+1))
    (converge_sub _ fun i => by omega) (converge_sub _ fun i => by omega)

/-- `1 - q^(2m) = (1 - q^m)(1 + q^m)` in each factor. -/
lemma double : ∏' i : ℕ, (1 - (X : ℤ⟦X⟧)^(2*i+1+1)) = E * D := by
  unfold E D
  rw [← (converge_sub _ fun i => by omega).tprod_mul (plus _ fun i => by omega)]
  apply tprod_congr
  intro i
  ring

/-- Euler's theorem on odd and distinct parts as an identity of products. -/
theorem odd_distinct : D * O = 1 := by
  apply mul_left_cancel₀ E_ne_zero
  linear_combination split - O * double

/-- The quotient `f/g` of power series, for a denominator with constant term `1`. -/
def quot (f g : ℤ⟦X⟧) : ℤ⟦X⟧ := f * invOfUnit g 1

lemma quot_mul (f : ℤ⟦X⟧) {g : ℤ⟦X⟧} (h : constantCoeff g = 1) : quot f g * g = f := by
  rw [quot, mul_assoc, mul_comm _ g, mul_invOfUnit g 1 (by simpa using h), mul_one]

lemma constant_term (w : ℤ⟦X⟧) {e : ℕ} (h : 0 < e) : constantCoeff (1 + w*X^e) = 1 := by
  simp [h.ne']

/-- A product of quotients converges, and is the quotient of the two products. -/
lemma tprod_quot {f : ℕ → ℤ⟦X⟧} (hf : Multipliable f) (w : ℤ⟦X⟧) (e : ℕ → ℕ)
    (h : ∀ i, i < e i) :
    Multipliable (fun i => quot (f i) (1 + w*X^e i)) ∧
      (∏' i, quot (f i) (1 + w*X^e i)) * ∏' i, (1 + w*X^e i) = ∏' i, f i := by
  have c (i : ℕ) : constantCoeff (1 + w*X^e i) = 1 := constant_term w (by have := h i; omega)
  have m : Multipliable fun i => quot 1 (1 + w*X^e i) := by
    convert converge_family (fun i => -(w * quot 1 (1 + w*X^e i))) e (fun i => (h i).le) using 1
    funext i
    linear_combination quot_mul 1 (c i)
  have q : Multipliable fun i => quot (f i) (1 + w*X^e i) := by
    convert hf.mul m using 1
    funext i
    simp [quot]
  refine ⟨q, ?_⟩
  rw [← q.tprod_mul (converge w e fun i => (h i).le)]
  exact tprod_congr fun i => quot_mul _ (c i)
end euler

section modulo
open Arche.Lessons.Partitions.Recursion (E P inverse)
variable (l : ℕ) [Fact l.Prime]

/-- Reduction of the coefficients modulo `l`. -/
def red : ℤ⟦X⟧ →+* (ZMod l)⟦X⟧ := PowerSeries.map (Int.castRingHom (ZMod l))

lemma red_zero (f : ℤ⟦X⟧) (n : ℕ) : coeff n (red l f) = 0 ↔ (l:ℤ) ∣ coeff n f := by
  rw [red, coeff_map, eq_intCast, ZMod.intCast_zmod_eq_zero_iff_dvd]

/-- `E^l` is congruent to `∏ (1 - q^(lm))`, since `(1 - q^m)^l` is congruent to `1 - q^(lm)`; and
this product is a series in `q^l`. -/
lemma E_pow : red l E ^ l = expand l (Fact.out : l.Prime).ne_zero (red l E) := by
  let _ : TopologicalSpace (ZMod l) := ⊥
  have : DiscreteTopology (ZMod l) := ⟨rfl⟩
  have pos := (Fact.out : l.Prime).pos
  have m : Multipliable fun i : ℕ => 1 - (X : (ZMod l)⟦X⟧)^(i+1) :=
    converge_sub _ fun i => by omega
  have r : red l E = ∏' i : ℕ, (1 - (X : (ZMod l)⟦X⟧)^(i+1)) := by
    unfold E red
    rw [(converge_sub _ fun i => by omega).map_tprod _ (continuous_map _)]
    simp
  have c : Continuous (expand (R := ZMod l) l (Fact.out : l.Prime).ne_zero) := by
    rw [continuous_iff_continuousAt]
    intro f
    refine (tendsto_iff_coeff_tendsto _ _ _ _).mpr fun n => ?_
    simp only [coeff_expand]
    split_ifs
    · exact (continuous_coeff _ _).continuousAt
    · exact tendsto_const_nhds
  have : CharP (ZMod l)⟦X⟧ l := charP_of_injective_ringHom C_injective l
  rw [r, m.map_tprod _ c]
  refine (m.hasProd.pow l).tprod_eq.symm.trans (tprod_congr fun i => ?_)
  rw [sub_pow_char, one_pow, map_sub, map_one, map_pow, expand_X, ← pow_mul, ← pow_mul, mul_comm]

/-- `P = 1/E` is `E^(l-1)` times a series in `q^l`. -/
lemma P_eq : red l P = red l E ^ (l-1) * expand l (Fact.out : l.Prime).ne_zero (red l P) := by
  have i : red l P * red l E = 1 := by rw [← map_mul, inverse, map_one]
  have n : red l E ≠ 0 := right_ne_zero_of_mul_eq_one i
  apply mul_right_cancel₀ n
  have h := congrArg (expand l (Fact.out : l.Prime).ne_zero) i
  rw [map_mul, map_one, ← E_pow] at h
  rw [i, ← h, ← pow_sub_one_mul (Fact.out : l.Prime).ne_zero (red l E)]
  ring

variable {l} in
omit [Fact l.Prime] in
/-- A coefficient of `A(q) B(q^l)` is a combination of the coefficients of `A` in the same class. -/
lemma same_class {S : Type} [CommRing S] (hl : l ≠ 0) (A B : S⟦X⟧) (n : ℕ)
    (h : ∀ i, i % l = n % l → coeff i A = 0) : coeff n (A * expand l hl B) = 0 := by
  rw [coeff_mul]
  apply sum_eq_zero
  intro p hp
  have hp := mem_antidiagonal.mp hp
  by_cases d : l ∣ p.2
  · rw [h p.1, zero_mul]
    obtain ⟨c, hc⟩ := d
    rw [← hp, hc, Nat.add_mul_mod_self_left]
  · rw [coeff_expand_of_not_dvd l hl _ d, mul_zero]
end modulo

end
end Arche.Lessons.QSeries.Shared
