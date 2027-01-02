import Arche.Lessons.PolynomialRoots.CyclotomicPrimePower
import Arche.Lessons.Next.N3Reach.GaloisCriterion
import Arche.Lessons.Next.N3Reach.SharedC

/-! The theorem of Gauss and Wantzel, one prime at a time. Of the roots of unity only those of the
order of a prime or of a power of a prime are used, with the certificate of
ring.roots.cyclotomic-prime-power. -/

noncomputable section
namespace Arche.Lessons.Next.N3Reach.ByPrimes

open Polynomial Module IntermediateField Real
open Arche.Straightedge (Xmark drawn required)
open GaloisCriterion SharedC

/-- `ζ = e^(2πi/n)`. -/
def ζ (n : ℕ) : ℂ := Complex.exp (2 * π * Complex.I / n)

lemma ζ_primitive {n : ℕ} (hn : n ≠ 0) : IsPrimitiveRoot (ζ n) n := Complex.isPrimitiveRoot_exp n hn

/-- `c = ζ + ζ⁻¹`. -/
lemma sum_inv (n : ℕ) : ζ n + (ζ n)⁻¹ = ((2 * cos (2 * π / n) : ℝ) : ℂ) := by
  unfold ζ
  rw [← Complex.exp_neg]
  push_cast
  rw [Complex.two_cos]
  congr 2 <;> ring

/-! ### Step 2 -/

/-- The polynomial of ring.roots.cyclotomic-prime-power for `p^(k+1)`. -/
def Φ (p k : ℕ) : ℚ[X] := ∑ i ∈ Finset.range p, (X ^ p^k) ^ i

lemma Φ_mul (p k : ℕ) : Φ p k * (X ^ p^k - 1) = X ^ p^(k+1) - 1 := by
  rw [Φ, geom_sum_mul, ← pow_mul, ← pow_succ]

section
variable {p : ℕ} [hp : Fact p.Prime] (k : ℕ)

lemma Φ_root : aeval (ζ (p^(k+1))) (Φ p k) = 0 := by
  have z := ζ_primitive (pow_ne_zero (k+1) hp.out.ne_zero)
  have h := congrArg (aeval (ζ (p^(k+1)))) (Φ_mul p k)
  simp only [map_mul, map_sub, map_pow, aeval_X, map_one, z.pow_eq_one, sub_self] at h
  refine (mul_eq_zero.mp h).resolve_right (sub_ne_zero.mpr fun e => ?_)
  exact z.pow_ne_one_of_pos_of_lt (pow_ne_zero k hp.out.ne_zero)
    (Nat.pow_lt_pow_right hp.out.one_lt k.lt_succ_self) e

/-- The minimal polynomial of `ζ` has the degree `p^k (p-1)`. -/
lemma ζ_degree : finrank ℚ ℚ⟮ζ (p^(k+1))⟯ = p^k * (p - 1) := by
  have int : IsIntegral ℚ (ζ (p^(k+1))) :=
    ((ζ_primitive (pow_ne_zero (k+1) hp.out.ne_zero)).isIntegral
      (pow_pos hp.out.pos _)).tower_top
  have irr : Irreducible (Φ p k) := PolynomialRoots.CyclotomicPrimePower.noFactors p k
  rw [adjoin.finrank int, ← minpoly.eq_of_irreducible irr (Φ_root k),
    natDegree_mul_C (inv_ne_zero (leadingCoeff_ne_zero.mpr irr.ne_zero))]
  have h := congrArg natDegree (Φ_mul p k)
  have m (j : ℕ) : (X ^ p^j - 1 : ℚ[X]).natDegree = p^j := natDegree_X_pow_sub_C (a := 1)
  have nz : (X ^ p^k - 1 : ℚ[X]) ≠ 0 := X_pow_sub_C_ne_zero (pow_pos hp.out.pos k) 1
  rw [natDegree_mul irr.ne_zero nz, m, m, pow_succ] at h
  rw [Nat.mul_sub, mul_one]
  omega

/-- All roots of the minimal polynomial are powers of `ζ`, so `ℚ(ζ)` is Galois. -/
lemma ζ_galois : IsGalois ℚ ℚ⟮ζ (p^(k+1))⟯ := by
  have z := ζ_primitive (pow_ne_zero (k+1) hp.out.ne_zero)
  have : NeZero (p^(k+1)) := ⟨pow_ne_zero (k+1) hp.out.ne_zero⟩
  have irr : Irreducible (Φ p k) := PolynomialRoots.CyclotomicPrimePower.noFactors p k
  have eq : ℚ⟮ζ (p^(k+1))⟯ = adjoin ℚ ((Φ p k).rootSet ℂ) := by
    apply le_antisymm
    · exact adjoin_simple_le_iff.mpr
        (subset_adjoin ℚ _ (mem_rootSet.mpr ⟨irr.ne_zero, Φ_root k⟩))
    · refine adjoin_le_iff.mpr fun w hw => ?_
      have h := congrArg (aeval w) (Φ_mul p k)
      simp only [map_mul, map_sub, map_pow, aeval_X, map_one, (mem_rootSet.mp hw).2,
        zero_mul] at h
      obtain ⟨i, -, rfl⟩ := z.eq_pow_of_pow_eq_one (sub_eq_zero.mp h.symm)
      exact pow_mem (mem_adjoin_simple_self ℚ _) i
  rw [eq]
  have := adjoin_rootSet_isSplittingField (IsAlgClosed.splits ((Φ p k).map (algebraMap ℚ ℂ)))
  have : Normal ℚ (adjoin ℚ ((Φ p k).rootSet ℂ)) := Normal.of_isSplittingField (Φ p k)
  exact { }

end

/-- `ζ` is not real for `n > 2`. -/
lemma ζ_not_real {n : ℕ} (hn : 2 < n) (x : ℝ) : (x : ℂ) ≠ ζ n := by
  intro h
  have im := congrArg Complex.im h
  rw [Complex.ofReal_im, ζ, show (2 * π * Complex.I / n : ℂ) = ((2 * π / n : ℝ) : ℂ) * Complex.I by
    push_cast; ring, Complex.exp_ofReal_mul_I_im] at im
  have h2 : (2 : ℝ) < n := by exact_mod_cast hn
  have pos := pi_pos
  have := sin_pos_of_pos_of_lt_pi (x := 2 * π / n) (by positivity)
    (by rw [div_lt_iff₀ (by linarith)]; nlinarith)
  linarith

/-- `ζ` is a root of `X² - cX + 1`, and it has degree 2 over the real field `ℚ(c)`. -/
lemma half_degree {n : ℕ} (hn : 2 < n) :
    finrank ℚ ℚ⟮2 * cos (2 * π / n)⟯ * 2 = finrank ℚ ℚ⟮ζ n⟯ := by
  set c : ℝ := 2 * cos (2 * π / n)
  have nz : ζ n ≠ 0 := Complex.exp_ne_zero _
  have hc : ζ n + (ζ n)⁻¹ = (c : ℂ) := sum_inv n
  let F : IntermediateField ℚ ℂ := ℚ⟮(c : ℂ)⟯
  let a : F := AdjoinSimple.gen ℚ (c : ℂ)
  let q : F[X] := X^2 - C a * X + 1
  have qd : q.natDegree = 2 := by unfold q; compute_degree!
  have qm : q.Monic := by unfold q; monicity!
  have root : aeval (ζ n) q = 0 := by
    simp only [q, map_add, map_sub, map_mul, map_pow, aeval_X, aeval_C, map_one]
    change ζ n ^ 2 - (c : ℂ) * ζ n + 1 = 0
    rw [← hc]
    field_simp
    ring
  have int : IsIntegral F (ζ n) := ⟨q, qm, root⟩
  have two : finrank F F⟮ζ n⟯ = 2 := by
    rw [adjoin.finrank int]
    have upper := natDegree_le_of_dvd (minpoly.dvd F _ root) qm.ne_zero
    rw [qd] at upper
    refine upper.antisymm ((minpoly.two_le_natDegree_iff int).mpr ?_)
    rintro ⟨w, hw⟩
    have real : F ≤ toC.fieldRange := adjoin_simple_le_iff.mpr ⟨c, rfl⟩
    obtain ⟨x, hx⟩ := real w.2
    exact ζ_not_real hn x (hx.trans hw)
  have same : F⟮ζ n⟯.restrictScalars ℚ = ℚ⟮ζ n⟯ := by
    rw [show F⟮ζ n⟯.restrictScalars ℚ = ℚ⟮(c : ℂ), ζ n⟯ from adjoin_simple_adjoin_simple ℚ _ _]
    apply le_antisymm
    · refine adjoin_le_iff.mpr ?_
      have m := mem_adjoin_simple_self ℚ (ζ n)
      rintro _ (rfl | rfl)
      · exact hc ▸ add_mem m (inv_mem m)
      · exact m
    · exact adjoin.mono ℚ _ _ (by simp)
  have real : finrank ℚ F = finrank ℚ ℚ⟮c⟯ := by
    have : F = ℚ⟮c⟯.map toC := by rw [adjoin_map, Set.image_singleton]; rfl
    rw [this]
    exact (ℚ⟮c⟯.equivMap toC).toLinearEquiv.finrank_eq.symm
  have tower := finrank_mul_finrank ℚ F F⟮ζ n⟯
  rw [two, real] at tower
  rw [← same]
  exact tower

/-- Step 2, for `n = p^(k+1) > 2`. The text uses `k = 0` and `k = 1`. -/
theorem step_two {p : ℕ} (hp : p.Prime) (k : ℕ) (hn : 2 < p^(k+1)) :
    IsGalois ℚ ℚ⟮ζ (p^(k+1))⟯ ∧ finrank ℚ ℚ⟮ζ (p^(k+1))⟯ = p^k * (p - 1) ∧
      finrank ℚ ℚ⟮2 * cos (2 * π / (p^(k+1) : ℕ))⟯ * 2 = p^k * (p - 1) := by
  have : Fact p.Prime := ⟨hp⟩
  exact ⟨ζ_galois k, ζ_degree k, (half_degree hn).trans (ζ_degree k)⟩

/-! ### Step 3 -/

/-- A prime `p = 2^m + 1`: the conjugates of `c` lie in `ℚ(ζ)`, whose degree is `2^m`. -/
lemma one_prime {p m : ℕ} (hp : p.Prime) (h2 : 2 < p) (hm : p = 2^m + 1) :
    Xmark (cos (2 * π / p)) := by
  obtain ⟨gal, deg, -⟩ := step_two hp 0 (by simpa using h2)
  rw [show p^(0+1) = p by simp] at gal deg
  rw [pow_zero, one_mul] at deg
  have tp : TwoPower ℚ⟮ζ p⟯ := ⟨m, by rw [deg, hm, Nat.add_sub_cancel]⟩
  have mem : ((2 * cos (2 * π / p) : ℝ) : ℂ) ∈ ℚ⟮ζ p⟯ := by
    have := mem_adjoin_simple_self ℚ (ζ p)
    exact sum_inv p ▸ add_mem this (inv_mem this)
  have conj : TwoPower (rootField (2 * cos (2 * π / p))) := tp.of_le (rootField_le _ _ mem)
  have int : IsIntegral ℚ (ζ p) := ((ζ_primitive hp.ne_zero).isIntegral hp.pos).tower_top
  have int' : IsIntegral ℚ (toC (2 * cos (2 * π / p))) := by
    rw [toC_apply, ← sum_inv]; exact int.add int.inv
  have alg : IsAlgebraic ℚ (2 * cos (2 * π / p)) :=
    ((isIntegral_algHom_iff toC toC.injective).mp int').isAlgebraic
  exact (two_mul_iff _).mp (((galois_criterion _ alg).1.out 2 1).mp conj)

/-- Coprime numbers `m` and `n`: `2π/(mn)` is `u · 2π/m + v · 2π/n` with `un + vm = 1`. -/
lemma coprime_mul {m n : ℕ} (hm : m ≠ 0) (hn : n ≠ 0) (cop : m.Coprime n)
    (a : Xmark (cos (2 * π / m))) (b : Xmark (cos (2 * π / n))) :
    Xmark (cos (2 * π / (m * n : ℕ))) := by
  obtain ⟨v, u, h⟩ := (Nat.isCoprime_iff_coprime.mpr cop : IsCoprime (m : ℤ) n)
  have h' : (u * n + v * m : ℝ) = 1 := by
    have : (v * m + u * n : ℝ) = 1 := by exact_mod_cast h
    linarith
  have m0 : (m : ℝ) ≠ 0 := by exact_mod_cast hm
  have n0 : (n : ℝ) ≠ 0 := by exact_mod_cast hn
  have e : 2 * π / (m * n : ℕ) = u * (2 * π / m) + v * (2 * π / n) := by
    push_cast
    field_simp
    linear_combination -h'
  rw [e]
  exact (angles (int_mul_mem a u) (int_mul_mem b v)).1

/-- Step 3. -/
lemma sufficient (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime ∧ ∃ k : ℕ, p = 2^(2^k) + 1) (a : ℕ) :
    Xmark (cos (2 * π / (2^a * ∏ p ∈ S, p : ℕ))) := by
  induction a with
  | zero =>
    rw [pow_zero, one_mul]
    induction S using Finset.induction_on with
    | empty =>
      have : cos (2 * π / (∏ p ∈ (∅ : Finset ℕ), p : ℕ)) = 1 := by simp
      rw [this]; exact .unit
    | insert p S fresh ih =>
      have hS' := fun q hq => hS q (Finset.mem_insert_of_mem hq)
      obtain ⟨hp, k, hk⟩ := hS p (Finset.mem_insert_self p S)
      have h2 : 2 < p := by
        have : 2^1 ≤ 2^(2^k) := Nat.pow_le_pow_right (by decide) Nat.one_le_two_pow
        omega
      have cop : p.Coprime (∏ q ∈ S, q) := Nat.Coprime.prod_right fun q hq =>
        (Nat.coprime_primes hp (hS' q hq).1).mpr fun e => fresh (e ▸ hq)
      rw [Finset.prod_insert fresh]
      exact coprime_mul hp.ne_zero (Finset.prod_ne_zero_iff.mpr fun q hq => (hS' q hq).1.ne_zero)
        cop (one_prime hp h2 hk) (ih hS')
  | succ a ih =>
    have half := (angles ih ih).2.2
    rwa [show 2 * π / (2^a * ∏ p ∈ S, p : ℕ) / 2 = 2 * π / (2^(a+1) * ∏ p ∈ S, p : ℕ) by
      push_cast; rw [div_div]; ring_nf] at half

/-! ### Step 4 -/

/-- If the polygon with `q = p^(k+1)` sides can be drawn, `p^k (p-1)` is a power of 2. -/
lemma degree_power {p : ℕ} (hp : p.Prime) (k : ℕ) (hn : 2 < p^(k+1)) (h : Drawable (p^(k+1))) :
    ∃ j, p^k * (p - 1) = 2^(j+1) := by
  obtain ⟨j, hj⟩ := required _ ((two_mul_iff _).mpr ((drawable_iff hn.le).mp h))
  exact ⟨j, by rw [← (step_two hp k hn).2.2, hj, pow_succ]⟩

/-- If `2^m + 1` is a prime, `m` is a power of 2: otherwise `m = uv` with an odd `u > 1`, and
`2^v + 1` divides `2^(uv) + 1`. -/
lemma exponent {m : ℕ} (hm : 1 ≤ m) (hp : (2^m + 1).Prime) : ∃ k, m = 2^k := by
  by_contra! no
  obtain ⟨k, u, odd, e⟩ := Nat.exists_eq_two_pow_mul_odd (show m ≠ 0 by omega)
  have u1 : 1 < u := by
    have : u ≠ 1 := by rintro rfl; exact no k (by simpa using e)
    have := odd.pos
    omega
  set v := 2^k
  have d : 2^v + 1 ∣ 2^m + 1 := by
    simpa [e, pow_mul] using Odd.nat_add_dvd_pow_add_pow (2^v) 1 odd
  have v0 : 0 < v := by positivity
  have lt : 2^v < 2^m := Nat.pow_lt_pow_right (by decide) (by rw [e]; nlinarith)
  have pos : 0 < 2^v := by positivity
  exact (Nat.prime_def_lt.mp hp).2 _ (by omega) d |> fun h => by omega

/-- An odd prime `p` that divides `n` is of the form `2^(2^k) + 1`. -/
lemma fermat {n p : ℕ} (hn : n ≠ 0) (h : Drawable n) (hp : p.Prime) (odd : p ≠ 2) (d : p ∣ n) :
    ∃ k, p = 2^(2^k) + 1 := by
  obtain ⟨m, rfl⟩ := exists_eq_mul_left_of_dvd d
  have h2 : 2 < p := lt_of_le_of_ne hp.two_le odd.symm
  obtain ⟨j, hj⟩ := degree_power hp 0 (by simpa using h2)
    (by simpa using h.of_mul (left_ne_zero_of_mul hn))
  rw [pow_zero, one_mul] at hj
  have e : p = 2^(j+1) + 1 := by omega
  obtain ⟨k, hk⟩ := exponent (by omega) (e ▸ hp)
  exact ⟨k, hk ▸ e⟩

/-- The square of an odd prime does not divide `n`. -/
lemma no_square {n p : ℕ} (hn : n ≠ 0) (h : Drawable n) (hp : p.Prime) (odd : p ≠ 2) :
    ¬ p^2 ∣ n := by
  intro d
  obtain ⟨m, rfl⟩ := exists_eq_mul_left_of_dvd d
  have h2 : 2 < p := lt_of_le_of_ne hp.two_le odd.symm
  obtain ⟨j, hj⟩ := degree_power hp 1 (by rw [pow_succ, pow_one]; nlinarith) (h.of_mul (left_ne_zero_of_mul hn))
  have : p ∣ 2^(j+1) := by rw [← hj, pow_one]; exact dvd_mul_right _ _
  exact odd ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp (hp.dvd_of_dvd_pow this))

/-- Step 4. -/
lemma necessary {n : ℕ} (hn : n ≠ 0) (h : Drawable n) :
    ∃ (a : ℕ) (S : Finset ℕ), (∀ p ∈ S, p.Prime ∧ ∃ k : ℕ, p = 2^(2^k) + 1) ∧
      n = 2^a * ∏ p ∈ S, p := by
  obtain ⟨a, r, hr, e⟩ := Nat.exists_eq_pow_mul_and_not_dvd hn 2 (by decide)
  have rn : r ∣ n := e ▸ dvd_mul_left _ _
  have ne2 {p : ℕ} (d : p ∣ r) : p ≠ 2 := by rintro rfl; exact hr d
  have r0 : r ≠ 0 := by rintro rfl; exact hr (dvd_zero 2)
  have sf : Squarefree r := Nat.squarefree_iff_prime_squarefree.mpr fun p hp d =>
    no_square hn h hp (ne2 ((dvd_mul_right p p).trans d)) (sq p ▸ d.trans rn)
  refine ⟨a, r.primeFactors, fun p hp => ?_, ?_⟩
  · have pr := Nat.prime_of_mem_primeFactors hp
    have d := Nat.dvd_of_mem_primeFactors hp
    exact ⟨pr, fermat hn h pr (ne2 d) (d.trans rn)⟩
  · rw [Nat.prod_primeFactors_of_squarefree sf, e]

/-- geo.constructions.gauss-wantzel.proof-by-primes. For `n ≥ 3` a regular polygon with `n` sides can
be drawn with ruler and compass if and only if `n = 2^a p₁ ⋯ p_r` with different primes of the form
`2^(2^k) + 1`. Also what the statement says about these numbers for `k ≤ 5`. -/
theorem gauss_wantzel :
    (∀ n : ℕ, 3 ≤ n → (Drawable n ↔
      ∃ (a : ℕ) (S : Finset ℕ), (∀ p ∈ S, p.Prime ∧ ∃ k : ℕ, p = 2^(2^k) + 1) ∧
        n = 2^a * ∏ p ∈ S, p)) ∧
    ((2^(2^0) + 1 = 3 ∧ 2^(2^1) + 1 = 5 ∧ 2^(2^2) + 1 = 17 ∧ 2^(2^3) + 1 = 257 ∧
        2^(2^4) + 1 = 65537) ∧
      Nat.Prime 3 ∧ Nat.Prime 5 ∧ Nat.Prime 17 ∧ Nat.Prime 257 ∧ Nat.Prime 65537) ∧
    641 ∣ 2^(2^5) + 1 := by
  refine ⟨fun n hn => ⟨necessary (by omega), ?_⟩, ⟨by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num, by norm_num⟩, by norm_num⟩
  rintro ⟨a, S, hS, rfl⟩
  exact (drawable_iff (by omega)).mpr (sufficient S hS a)

end Arche.Lessons.Next.N3Reach.ByPrimes
