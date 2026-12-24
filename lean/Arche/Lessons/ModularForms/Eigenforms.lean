import Mathlib
import Arche.Lessons.ModularForms.SelfAdjoint
import Arche.Lessons.ModularForms.Structure
import Arche.Lessons.Spectral.Commuting

open UpperHalfPlane ModularForm Filter Finset
open scoped MatrixGroups ComplexConjugate Topology
noncomputable section
namespace Arche.Lessons.ModularForms.Eigenforms
open Petersson Shared

variable {k : ℕ}

/-! Sequences: Steps 1, 3, 4 and 5 are statements on the coefficients. -/

/-- The recursion of Step 1 with eigenvalues `l p`. -/
def Rec (k : ℕ) (l : ℕ → ℂ) (a : ℕ → ℂ) : Prop :=
  ∀ p : ℕ, p.Prime → ∀ n, 1 ≤ n →
    a (p*n) + (p : ℂ)^(k-1) * (if p ∣ n then a (n/p) else 0) = l p * a n

/-- The two relations of Step 3. -/
def Rel (k : ℕ) (a : ℕ → ℂ) : Prop :=
  (∀ m n : ℕ, m.Coprime n → a (m*n) = a m * a n) ∧
  ∀ p : ℕ, p.Prime → ∀ r : ℕ, 1 ≤ r → a (p^(r+1)) = a p * a (p^r) - (p : ℂ)^(k-1) * a (p^(r-1))

/-- Step 1. All coefficients are determined by the first one and the eigenvalues. -/
lemma determined {l a b : ℕ → ℂ} (ha : Rec k l a) (hb : Rec k l b) (h1 : a 1 = b 1) :
    ∀ n, 1 ≤ n → a n = b n := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro hn
    rcases hn.eq_or_lt with rfl | hn
    · exact h1
    obtain ⟨p, hp, m, rfl⟩ := Nat.exists_prime_and_dvd hn.ne'
    have m0 : 1 ≤ m := Nat.pos_of_ne_zero (by rintro rfl; simp at hn)
    have e1 := ha p hp m m0
    have e2 := hb p hp m m0
    have q : (if p ∣ m then a (m/p) else 0) = if p ∣ m then b (m/p) else 0 := by
      split_ifs with d
      · refine ih _ ?_ (Nat.div_pos (Nat.le_of_dvd m0 d) hp.pos)
        exact (Nat.div_le_self _ _).trans_lt (lt_mul_left m0 hp.one_lt)
      · rfl
    rw [q, ih m (lt_mul_left m0 hp.one_lt) m0] at e1
    linear_combination e1 - e2

/-- Step 3, the coefficients of a normalised eigenform satisfy the two relations. -/
lemma rel_of_rec {a : ℕ → ℂ} (h1 : a 1 = 1) (h : Rec k a a) : Rel k a := by
  have two : ∀ p : ℕ, p.Prime → ∀ r : ℕ, 1 ≤ r →
      a (p^(r+1)) = a p * a (p^r) - (p : ℂ)^(k-1) * a (p^(r-1)) := by
    intro p hp r hr
    have e := h p hp (p^r) (Nat.pow_pos hp.pos)
    obtain ⟨r, rfl⟩ : ∃ s, r = s + 1 := ⟨r - 1, by omega⟩
    rw [ite_eq_left (dvd_pow_self p (by omega)), pow_succ p r, Nat.mul_div_cancel _ hp.pos,
      ← pow_succ, ← pow_succ'] at e
    simp only [Nat.add_sub_cancel]
    linear_combination e
  -- the numbers `a (p^r n')` and `a (p^r) a n'` satisfy the same recursion
  have split (p : ℕ) (hp : p.Prime) (n : ℕ) (hn : ¬ p ∣ n) (r : ℕ) :
      a (p^r*n) = a (p^r) * a n := by
    have n0 : 1 ≤ n := Nat.pos_of_ne_zero (by rintro rfl; simp at hn)
    induction r using Nat.strong_induction_on with
    | _ r ih =>
      match r with
      | 0 => simp [h1]
      | 1 =>
        have e := h p hp n n0
        rw [ite_eq_right hn] at e
        simpa using e
      | r+2 =>
        have e := h p hp (p^(r+1)*n) (Nat.mul_pos (Nat.pow_pos hp.pos) n0)
        have d : p^(r+1)*n/p = p^r*n := by
          rw [pow_succ', mul_assoc, Nat.mul_div_cancel_left _ hp.pos]
        rw [ite_eq_left (dvd_mul_of_dvd_left (dvd_pow_self p (by omega)) n), d, ← mul_assoc,
          ← pow_succ', ih (r+1) (by omega), ih r (by omega)] at e
        have t := two p hp (r+1) (by omega)
        simp only [Nat.add_sub_cancel] at t
        rw [t]
        linear_combination e
  refine ⟨fun m => ?_, two⟩
  -- split off one prime after the other
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro n co
    rcases Nat.eq_zero_or_pos m with rfl | m0
    · rw [Nat.coprime_zero_left] at co; subst co; simp [h1]
    rcases (Nat.succ_le_of_lt m0).eq_or_lt with e | m1
    · have : m = 1 := e.symm
      subst this; simp [h1]
    obtain ⟨p, hp, d⟩ := Nat.exists_prime_and_dvd (n := m) (by omega)
    obtain ⟨r, m', hm', rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd m0.ne' p hp.ne_one
    have r0 : r ≠ 0 := by rintro rfl; exact hm' (by simpa using d)
    have pn : ¬ p ∣ n := fun h => hp.one_lt.ne'
      (Nat.eq_one_of_dvd_coprimes co d h)
    have m'0 : 0 < m' := Nat.pos_of_ne_zero (by rintro rfl; simp at hm')
    have lt : m' < p^r*m' := lt_mul_left m'0 (Nat.one_lt_pow r0 hp.one_lt)
    rw [mul_assoc, split p hp _ (hp.dvd_mul.not.mpr (not_or.mpr ⟨hm', pn⟩)), split p hp _ hm',
      ih m' lt n (co.coprime_dvd_left (dvd_mul_left _ _)), mul_assoc]

/-- Step 3, the converse. -/
lemma rec_of_rel {a : ℕ → ℂ} (h1 : a 1 = 1) (h : Rel k a) : Rec k a a := by
  intro p hp n hn
  obtain ⟨r, m, hm, rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd (by omega : n ≠ 0) p hp.ne_one
  have co (s : ℕ) : (p^s).Coprime m := ((Nat.Prime.coprime_iff_not_dvd hp).mpr hm).pow_left s
  rw [← mul_assoc, ← pow_succ', h.1 _ _ (co _), h.1 _ _ (co _)]
  rcases Nat.eq_zero_or_pos r with rfl | r0
  · simp [hm, h1]
  · have d : p^r*m/p = p^(r-1)*m := by
      obtain ⟨s, rfl⟩ : ∃ s, r = s + 1 := ⟨r - 1, by omega⟩
      rw [pow_succ', mul_assoc, Nat.mul_div_cancel_left _ hp.pos, Nat.add_sub_cancel]
    rw [ite_eq_left (dvd_mul_of_dvd_left (dvd_pow_self p (by omega)) m), d, h.1 _ _ (co _),
      h.2 p hp r r0]
    ring

/-- The member `a_n / n^s`. -/
def term (a : ℕ → ℂ) (s : ℂ) (n : ℕ) : ℂ := a n * (n : ℂ) ^ (-s)

/-- The denominator `1 - a_p p^{-s} + p^{k-1-2s}`. -/
def E (k : ℕ) (a : ℕ → ℂ) (s : ℂ) (p : ℕ) : ℂ :=
  1 - a p * (p : ℂ) ^ (-s) + (p : ℂ) ^ ((k : ℂ) - 1 - 2*s)

lemma E_eq (hk : 1 ≤ k) (a : ℕ → ℂ) (s : ℂ) {p : ℕ} (hp : p.Prime) :
    E k a s p = 1 - a p * (p : ℂ) ^ (-s) + (p : ℂ)^(k-1) * ((p : ℂ) ^ (-s))^2 := by
  have p0 : (p : ℂ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have : (k : ℂ) - 1 - 2*s = ((k-1 : ℕ) : ℂ) + (-s + -s) := by push_cast [hk]; ring
  rw [E, this, Complex.cpow_add _ _ p0, Complex.cpow_add _ _ p0, Complex.cpow_natCast, sq]

lemma term_pow (a : ℕ → ℂ) (s : ℂ) (p r : ℕ) :
    term a s (p^r) = a (p^r) * ((p : ℂ) ^ (-s))^r := by
  unfold term
  congr 1
  push_cast
  induction r with
  | zero => simp
  | succ r ih =>
    rw [pow_succ, pow_succ, ← ih]
    have := Complex.natCast_mul_cpow (p^r) p (-s)
    push_cast at this; exact this

/-- Step 4. If the relations hold and the series converges absolutely, then the factor for `p`
is the sum over the powers of `p`, and the product is the series. -/
lemma euler (hk : 1 ≤ k) {a : ℕ → ℂ} (h0 : a 0 = 0) (h1 : a 1 = 1) (h : Rel k a) {s : ℂ}
    (hs : Summable fun n => ‖term a s n‖) :
    (∀ p : ℕ, p.Prime → E k a s p ≠ 0) ∧
    Summable (fun p : Nat.Primes => ‖(E k a s p)⁻¹ - 1‖) ∧
    ∑' n, term a s n = ∏' p : Nat.Primes, (E k a s p)⁻¹ := by
  have t1 : term a s 1 = 1 := by simp [term, h1]
  have sp {p : ℕ} (hp : p.Prime) : Summable fun r => ‖term a s (p^r)‖ :=
    hs.comp_injective (Nat.pow_right_injective hp.two_le)
  -- the product of the factor with the sum over the powers is 1
  have one {p : ℕ} (hp : p.Prime) : E k a s p * ∑' r, term a s (p^r) = 1 := by
    let x := (p : ℂ) ^ (-s)
    have S := (sp hp).of_norm
    have S1 := (summable_nat_add_iff 1).mpr S
    have e0 := S.tsum_eq_zero_add
    have e1 := S1.tsum_eq_zero_add
    have rr (r : ℕ) : term a s (p^(r+1+1)) =
        a p * x * term a s (p^(r+1)) - (p : ℂ)^(k-1) * x^2 * term a s (p^r) := by
      rw [term_pow, term_pow, term_pow, h.2 p hp (r+1) (by omega), Nat.add_sub_cancel]
      ring
    simp only [rr] at e1
    rw [(S1.mul_left _).tsum_sub (S.mul_left _), tsum_mul_left, tsum_mul_left] at e1
    have f0 : term a s (p^0) = 1 := by simpa using t1
    have f1 : term a s (p^(0+1)) = a p * x := by rw [term_pow]; simp [x]
    rw [f0] at e0
    rw [f1] at e1
    rw [E_eq hk a s hp]
    change (1 - a p * x + (p : ℂ)^(k-1) * x^2) * _ = 1
    linear_combination (1 - a p * x) * e0 + e1
  have ne : ∀ p : ℕ, p.Prime → E k a s p ≠ 0 := fun p hp => left_ne_zero_of_mul_eq_one (one hp)
  have fac {p : ℕ} (hp : p.Prime) : (E k a s p)⁻¹ = ∑' r, term a s (p^r) :=
    inv_eq_of_mul_eq_one_right (one hp)
  -- absolute convergence of the product
  have abs : Summable (fun p : Nat.Primes => ‖(E k a s p)⁻¹ - 1‖) := by
    have inj : Function.Injective fun q : Nat.Primes × ℕ => (q.1 : ℕ)^(q.2+1) := by
      rintro ⟨p, r⟩ ⟨q, t⟩ e
      have e : (p : ℕ)^(r+1) = (q : ℕ)^(t+1) := e
      have pq : (p : ℕ) = q := (Nat.prime_dvd_prime_iff_eq p.2 q.2).mp
        (p.2.dvd_of_dvd_pow (e ▸ dvd_pow_self (p : ℕ) (by omega)))
      have : r + 1 = t + 1 := Nat.pow_right_injective q.2.two_le (by simpa [pq] using e)
      exact Prod.ext (Subtype.ext pq) (by simpa using this)
    have D := hs.comp_injective inj
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun p => ?_) D.prod
    have S := sp p.2
    have t0 : (E k a s p)⁻¹ - 1 = ∑' r, term a s ((p : ℕ)^(r+1)) := by
      rw [fac p.2, S.of_norm.tsum_eq_zero_add, pow_zero, t1]; ring
    rw [t0]
    exact norm_tsum_le_tsum_norm ((summable_nat_add_iff 1).mpr S)
  refine ⟨ne, abs, ?_⟩
  -- the partial products are the sums over the integers with prime factors below `N`
  have mult : ∀ {m n : ℕ}, m.Coprime n → term a s (m*n) = term a s m * term a s n := by
    intro m n co
    unfold term
    rw [h.1 m n co, Nat.cast_mul, Complex.natCast_mul_cpow]; ring
  have fin (N : ℕ) : ∏ p ∈ N.primesBelow, (E k a s p)⁻¹ = ∑' m : N.smoothNumbers, term a s m := by
    rw [(EulerProduct.summable_and_hasSum_smoothNumbers_prod_primesBelow_tsum t1 mult
      (fun hp => sp hp) N).2.tsum_eq]
    exact Finset.prod_congr rfl fun p hp => fac (Nat.prime_of_mem_primesBelow hp)
  -- the difference is at most the tail of the series
  have lim : Tendsto (fun N : ℕ => ∏ p ∈ N.primesBelow, (E k a s p)⁻¹) atTop
      (𝓝 (∑' n, term a s n)) := by
    simp only [fin]
    have tail := (tendsto_sum_nat_add fun n => ‖term a s n‖)
    refine tendsto_iff_norm_sub_tendsto_zero.mpr
      (squeeze_zero (fun _ => norm_nonneg _) (fun N => ?_) tail)
    have T := hs.of_norm
    have split := T.tsum_subtype_add_tsum_subtype_compl (N.smoothNumbers)
    rw [← split, sub_add_cancel_left, norm_neg]
    refine (norm_tsum_le_tsum_norm (hs.subtype _)).trans ?_
    -- a number that is not smooth is `0` or at least `N`
    let g : ((N.smoothNumbers)ᶜ : Set ℕ) → ℝ := fun m => ‖term a s m‖
    have hz : ∀ m ∈ ((N.smoothNumbers)ᶜ : Set ℕ), m < N → term a s m = 0 := by
      intro m hm lt
      rcases Nat.eq_zero_or_pos m with rfl | m0
      · simp [term, h0]
      · exact absurd (Nat.mem_smoothNumbers_of_lt m0 lt) hm
    rw [tsum_subtype ((N.smoothNumbers)ᶜ : Set ℕ) fun m => ‖term a s m‖]
    have hi := hs.indicator ((N.smoothNumbers)ᶜ : Set ℕ)
    rw [← hi.sum_add_tsum_nat_add N, Finset.sum_eq_zero, zero_add]
    · refine ((summable_nat_add_iff N).mpr hi).tsum_le_tsum (fun m => ?_)
        ((summable_nat_add_iff N).mpr hs)
      exact Set.indicator_le_self' (fun _ _ => norm_nonneg _) _
    · intro m hm
      by_cases c : m ∈ ((N.smoothNumbers)ᶜ : Set ℕ)
      · rw [Set.indicator_of_mem c, hz m c (Finset.mem_range.mp hm), norm_zero]
      · exact Set.indicator_of_notMem c _
  have mu : Multipliable fun p : Nat.Primes => (E k a s p)⁻¹ := by
    simpa using Complex.multipliable_one_add_of_summable
      (f := fun p : Nat.Primes => (E k a s p)⁻¹ - 1) abs.of_norm
  have full := mu.hasProd
  rw [show (fun p : Nat.Primes => (E k a s p)⁻¹) =
    (fun p : ℕ => (E k a s p)⁻¹) ∘ Subtype.val from rfl] at full
  have full' := (hasProd_subtype_iff_mulIndicator (s := {p | Nat.Prime p})).mp full
  refine tendsto_nhds_unique lim ?_
  refine full'.tendsto_prod_nat.congr fun N => ?_
  exact Finset.prod_mulIndicator_eq_prod_filter (range N) (fun _ => fun p : ℕ => (E k a s p)⁻¹)
    (fun _ => {p | Nat.Prime p}) id

/-- The numbers `b_{p^r}` of Step 5, defined by the second relation. -/
def loc (k : ℕ) (c : ℂ) (p : ℕ) : ℕ → ℂ
  | 0 => 1
  | 1 => c
  | r+2 => c * loc k c p (r+1) - (p : ℂ)^(k-1) * loc k c p r

/-- The numbers `b_n` of Step 5. -/
def ext (k : ℕ) (a : ℕ → ℂ) (n : ℕ) : ℂ :=
  if n = 0 then 0 else n.factorization.prod fun p r => loc k (a p) p r

lemma ext_one (a : ℕ → ℂ) : ext k a 1 = 1 := by simp [ext]

lemma ext_pow (a : ℕ → ℂ) {p : ℕ} (hp : p.Prime) (r : ℕ) : ext k a (p^r) = loc k (a p) p r := by
  rw [ext, ite_eq_right (pow_ne_zero _ hp.ne_zero), hp.factorization_pow,
    Finsupp.prod_single_index rfl]

lemma ext_prime (a : ℕ → ℂ) {p : ℕ} (hp : p.Prime) : ext k a p = a p := by
  simpa [loc] using ext_pow (k := k) a hp 1

lemma ext_rel (a : ℕ → ℂ) : Rel k (ext k a) := by
  constructor
  · intro m n co
    rcases Nat.eq_zero_or_pos m with rfl | m0
    · simp [ext]
    rcases Nat.eq_zero_or_pos n with rfl | n0
    · simp [ext]
    rw [ext, ext, ext, ite_eq_right (Nat.mul_pos m0 n0).ne', ite_eq_right m0.ne',
      ite_eq_right n0.ne', Nat.factorization_mul m0.ne' n0.ne']
    exact Finsupp.prod_add_index_of_disjoint (Nat.Coprime.disjoint_primeFactors co) _
  · intro p hp r hr
    obtain ⟨r, rfl⟩ : ∃ s, r = s + 1 := ⟨r - 1, by omega⟩
    rw [ext_pow a hp, ext_pow a hp, ext_prime a hp, Nat.add_sub_cancel, ext_pow a hp]
    rfl

/-- The bound `|b_{p^r}| ≤ (C+1)^r p^{rk/2}`, with `P = p^{k/2}`. -/
lemma loc_bound {c : ℂ} {p : ℕ} {C P : ℝ} (hC : 0 ≤ C) (hP : 0 ≤ P) (hc : ‖c‖ ≤ C * P)
    (hp : (p : ℝ)^(k-1) ≤ P^2) (r : ℕ) : ‖loc k c p r‖ ≤ ((C+1) * P)^r := by
  induction r using Nat.strong_induction_on with
  | _ r ih =>
    match r with
    | 0 => simp [loc]
    | 1 => rw [loc, pow_one]; nlinarith
    | r+2 =>
      have y : 0 ≤ ((C+1) * P)^r := by positivity
      have h1 := ih (r+1) (by omega)
      have h2 := ih r (by omega)
      calc ‖loc k c p (r+2)‖ ≤ ‖c‖ * ‖loc k c p (r+1)‖ + (p : ℝ)^(k-1) * ‖loc k c p r‖ := by
            rw [loc]
            refine (norm_sub_le _ _).trans ?_
            rw [norm_mul, norm_mul, norm_pow, Complex.norm_natCast]
        _ ≤ (C * P) * ((C+1) * P)^(r+1) + P^2 * ((C+1) * P)^r :=
            add_le_add (mul_le_mul hc h1 (norm_nonneg _) (by positivity))
              (mul_le_mul hp h2 (norm_nonneg _) (by positivity))
        _ = ((C+1) * P)^r * (P^2 * ((C+1) * C + 1)) := by ring
        _ ≤ ((C+1) * P)^r * (P^2 * (C+1)^2) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (by nlinarith) (sq_nonneg _)) y
        _ = _ := by ring

/-- For a large real `s₀` the series `∑ b_n n^{-s₀}` converges absolutely, because the products
of the sums over the powers of the primes are bounded. -/
lemma ext_summable (hk : 1 ≤ k) {a : ℕ → ℂ} {C : ℝ} (hC : 0 ≤ C)
    (ha : ∀ n : ℕ, 1 ≤ n → ‖a n‖ ≤ C * (n : ℝ)^((k : ℝ)/2)) {t : ℕ} (t2 : 2 ≤ t)
    (ht : 2 * (C+1) ≤ 2^t) :
    Summable fun n => ‖term (ext k a) (((k : ℝ)/2 + t : ℝ) : ℂ) n‖ := by
  let s : ℂ := (((k : ℝ)/2 + t : ℝ) : ℂ)
  let F := fun n => ‖term (ext k a) s n‖
  let y := fun p : ℕ => (C+1) * ((p : ℝ)^t)⁻¹
  have F1 : F 1 = 1 := by simp [F, term, ext_one]
  have Fm : ∀ {m n : ℕ}, m.Coprime n → F (m*n) = F m * F n := by
    intro m n co
    simp only [F, term, (ext_rel a).1 m n co, Nat.cast_mul, Complex.natCast_mul_cpow, norm_mul]
    ring
  have Fp {p : ℕ} (hp : p.Prime) (r : ℕ) : F (p^r) ≤ (y p)^r := by
    have p0 : (0 : ℝ) < p := by exact_mod_cast hp.pos
    have p1 : (1 : ℝ) ≤ p := by exact_mod_cast hp.one_le
    have b := loc_bound (k := k) (c := a p) (p := p) hC (Real.rpow_nonneg p0.le ((k : ℝ)/2))
      (ha p hp.one_le) (by
        rw [← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul p0.le]
        exact Real.rpow_le_rpow_of_exponent_le p1 (by push_cast [hk]; linarith)) r
    simp only [F]
    rw [term_pow, ext_pow a hp, norm_mul, norm_pow, Complex.norm_natCast_cpow_of_pos hp.pos]
    refine (mul_le_mul_of_nonneg_right b (by positivity)).trans (le_of_eq ?_)
    rw [← mul_pow, mul_assoc, ← Real.rpow_add p0]
    congr 2
    have : (k : ℝ)/2 + (-s).re = -(t : ℝ) := by
      simp only [s, Complex.neg_re, Complex.ofReal_re]; ring
    rw [this, Real.rpow_neg p0.le, Real.rpow_natCast]
  have y0 (p : ℕ) : 0 ≤ y p := by positivity
  have yh {p : ℕ} (hp : p.Prime) : y p ≤ 1/2 := by
    have : (2 : ℝ)^t ≤ (p : ℝ)^t := pow_le_pow_left₀ (by norm_num) (by exact_mod_cast hp.two_le) _
    have p0 : (0 : ℝ) < (p : ℝ)^t := by have := hp.pos; positivity
    simp only [y]
    rw [← div_eq_mul_inv, div_le_iff₀ p0]; linarith
  have Fs {p : ℕ} (hp : p.Prime) : Summable fun r => F (p^r) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (Fp hp)
      (summable_geometric_of_lt_one (y0 p) ((yh hp).trans_lt (by norm_num)))
  have Fe {p : ℕ} (hp : p.Prime) : ∑' r, F (p^r) ≤ Real.exp (2 * y p) := by
    have l : y p < 1 := (yh hp).trans_lt (by norm_num)
    refine ((Fs hp).tsum_le_tsum (Fp hp) (summable_geometric_of_lt_one (y0 p) l)).trans ?_
    rw [tsum_geometric_of_lt_one (y0 p) l]
    refine le_trans ?_ (Real.add_one_le_exp _)
    rw [inv_le_iff_one_le_mul₀ (by linarith)]
    nlinarith [y0 p, yh hp]
  have Y : Summable fun p : ℕ => 2 * y p := by
    refine ((Real.summable_nat_pow_inv.mpr (by omega : 1 < t)).mul_left (C+1)).mul_left 2
  refine summable_of_sum_range_le (c := Real.exp (∑' p, 2 * y p)) (fun _ => norm_nonneg _)
    fun N => ?_
  have H := EulerProduct.summable_and_hasSum_smoothNumbers_prod_primesBelow_tsum F1 Fm
    (fun hp => by simpa using (Fs hp).norm) N
  have hF : ∀ n, 0 ≤ F n := fun _ => norm_nonneg _
  have H2 : HasSum ((N.smoothNumbers : Set ℕ).indicator F)
      (∏ p ∈ N.primesBelow, ∑' n : ℕ, F (p ^ n)) := (hasSum_subtype_iff_indicator).mp H.2
  calc ∑ n ∈ range N, F n = ∑ n ∈ range N, (N.smoothNumbers : Set ℕ).indicator F n := by
        refine Finset.sum_congr rfl fun n hn => ?_
        rcases Nat.eq_zero_or_pos n with rfl | n0
        · have : F 0 = 0 := by simp [F, term, ext]
          rw [this]; symm
          exact Set.indicator_apply_eq_zero.mpr fun _ => this
        · exact (Set.indicator_of_mem
            (Nat.mem_smoothNumbers_of_lt n0 (Finset.mem_range.mp hn)) F).symm
    _ ≤ ∏ p ∈ N.primesBelow, ∑' n : ℕ, F (p ^ n) :=
        sum_le_hasSum _ (fun n _ => Set.indicator_nonneg (fun _ _ => hF _) n) H2
    _ ≤ ∏ p ∈ N.primesBelow, Real.exp (2 * y p) :=
        Finset.prod_le_prod₀ (fun p _ => tsum_nonneg fun _ => hF _)
          fun p hp => Fe (Nat.prime_of_mem_primesBelow hp)
    _ = Real.exp (∑ p ∈ N.primesBelow, 2 * y p) := (Real.exp_sum _ _).symm
    _ ≤ _ := Real.exp_le_exp.mpr (Y.sum_le_tsum _ fun p _ => by have := y0 p; positivity)

lemma term_shift {d : ℕ → ℂ} (h0 : d 0 = 0) (s : ℂ) (m n : ℕ) :
    term d (s + m) n = term d s n * ((n : ℂ)⁻¹)^m := by
  rcases Nat.eq_zero_or_pos n with rfl | n0
  · simp [term, h0]
  have : (n : ℂ) ≠ 0 := by exact_mod_cast n0.ne'
  rw [term, term, neg_add, Complex.cpow_add _ _ this, Complex.cpow_neg _ (m : ℂ),
    Complex.cpow_natCast, inv_pow, mul_assoc]

lemma shift_summable {d : ℕ → ℂ} (h0 : d 0 = 0) {s : ℂ} (hs : Summable fun n => ‖term d s n‖)
    (m : ℕ) : Summable fun n => ‖term d (s + m) n‖ := by
  refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => ?_) hs
  rw [term_shift h0, norm_mul, norm_pow, norm_inv, Complex.norm_natCast]
  refine mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (by positivity) ?_)
  rcases Nat.eq_zero_or_pos n with rfl | n0
  · simp
  · exact inv_le_one_of_one_le₀ (by exact_mod_cast n0)

/-- If the series vanishes at `s, s+1, s+2, …`, then all coefficients vanish: take the smallest
index `N` with `d_N ≠ 0`, multiply by `N^s` and let `s → ∞`. -/
lemma vanish {d : ℕ → ℂ} (h0 : d 0 = 0) {s : ℂ} (hs : Summable fun n => ‖term d s n‖)
    (h : ∀ m : ℕ, ∑' n, term d (s + m) n = 0) : ∀ n, d n = 0 := by
  classical
  by_contra! ex
  let N := Nat.find ex
  have hN : d N ≠ 0 := Nat.find_spec ex
  have low : ∀ n < N, d n = 0 := fun n hn => not_not.mp (Nat.find_min ex hn)
  have N0 : 0 < N := Nat.pos_of_ne_zero fun e => hN (by rw [e, h0])
  have Nc : (N : ℂ) ≠ 0 := by exact_mod_cast N0.ne'
  let G := fun (m n : ℕ) => term d s n * ((N : ℂ) * (n : ℂ)⁻¹)^m
  have zero (m : ℕ) : ∑' n, G m n = 0 := by
    have : G m = fun n => (N : ℂ)^m * term d (s + m) n := by
      funext n; simp only [G]; rw [term_shift h0, mul_pow]; ring
    rw [this, tsum_mul_left, h m, mul_zero]
  have lim := tendsto_tsum_of_dominated_convergence (𝓕 := atTop) (f := G)
    (g := fun n => if n = N then term d s N else 0) hs (fun n => ?_)
    (Eventually.of_forall fun m n => ?_)
  · simp only [zero, tsum_ite_eq] at lim
    have := tendsto_nhds_unique lim tendsto_const_nhds
    refine mul_ne_zero hN ?_ this
    exact fun e => Nc ((Complex.cpow_eq_zero_iff _ _).mp e).1
  · rcases lt_trichotomy n N with c | rfl | c
    · simp only [G, term, low n c, zero_mul, c.ne, ite_false]; exact tendsto_const_nhds
    · simp only [G, mul_inv_cancel₀ Nc, one_pow, mul_one, ite_true]; exact tendsto_const_nhds
    · have n0 : (0 : ℝ) < n := by exact_mod_cast N0.trans c
      have : Tendsto (fun m : ℕ => ((N : ℂ) * (n : ℂ)⁻¹)^m) atTop (𝓝 0) := by
        apply tendsto_pow_atTop_nhds_zero_of_norm_lt_one
        rw [norm_mul, norm_inv, Complex.norm_natCast, Complex.norm_natCast, ← div_eq_mul_inv,
          div_lt_one n0]
        exact_mod_cast c
      simpa [G, c.ne'] using this.const_mul (term d s n)
  · simp only [G]
    by_cases c : n < N
    · simp [term, low n c]
    · have n0 : (0 : ℝ) < n := by exact_mod_cast N0.trans_le (not_lt.mp c)
      rw [norm_mul, norm_pow, norm_mul, norm_inv, Complex.norm_natCast, Complex.norm_natCast,
        ← div_eq_mul_inv]
      refine mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (by positivity) ?_)
      rw [div_le_one n0]; exact_mod_cast not_lt.mp c

/-- The series converges absolutely for `Re s > k/2 + 1`. -/
lemma series_summable {a : ℕ → ℂ} {C : ℝ} (h0 : a 0 = 0)
    (ha : ∀ n : ℕ, 1 ≤ n → ‖a n‖ ≤ C * (n : ℝ)^((k : ℝ)/2)) {s : ℂ}
    (hs : (k : ℝ)/2 + 1 < s.re) : Summable fun n => ‖term a s n‖ := by
  refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => ?_)
    ((Real.summable_nat_rpow (p := (k : ℝ)/2 - s.re)).mpr (by linarith) |>.mul_left C)
  rcases Nat.eq_zero_or_pos n with rfl | n0
  · simp only [term, h0, zero_mul, norm_zero, Nat.cast_zero]
    rw [Real.zero_rpow (by linarith), mul_zero]
  · have n1 : (0 : ℝ) < n := by exact_mod_cast n0
    rw [term, norm_mul, Complex.norm_natCast_cpow_of_pos n0, sub_eq_add_neg, Real.rpow_add n1,
      ← mul_assoc, Complex.neg_re]
    exact mul_le_mul_of_nonneg_right (ha n n0) (by positivity)

/-- Step 5. If the equation holds, then the relations hold. -/
lemma rel_of_product (hk : 1 ≤ k) {a : ℕ → ℂ} {C : ℝ} (h0 : a 0 = 0)
    (ha : ∀ n : ℕ, 1 ≤ n → ‖a n‖ ≤ C * (n : ℝ)^((k : ℝ)/2))
    (eq : ∀ s : ℂ, (k : ℝ)/2 + 1 < s.re →
      ∑' n, term a s n = ∏' p : Nat.Primes, (E k a s p)⁻¹) : Rel k a := by
  have C0 : 0 ≤ C := by simpa using (norm_nonneg _).trans (ha 1 le_rfl)
  obtain ⟨t, t2, ht⟩ : ∃ t : ℕ, 2 ≤ t ∧ 2 * (C+1) ≤ 2^t := by
    obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (2 * (C+1)) (one_lt_two : (1 : ℝ) < 2)
    exact ⟨max 2 n, le_max_left _ _,
      hn.le.trans (pow_le_pow_right₀ one_le_two (le_max_right _ _))⟩
  let s : ℂ := (((k : ℝ)/2 + t : ℝ) : ℂ)
  have b0 : ext k a 0 = 0 := by simp [ext]
  have hb := ext_summable hk C0 ha t2 ht
  have re (m : ℕ) : (k : ℝ)/2 + 1 < (s + m).re := by
    have : (2 : ℝ) ≤ t := by exact_mod_cast t2
    simp only [s, Complex.add_re, Complex.ofReal_re, Complex.natCast_re]
    have : (0 : ℝ) ≤ m := by positivity
    linarith
  have sa (m : ℕ) := series_summable h0 ha (re m)
  have same (m : ℕ) : ∑' n, term a (s + m) n = ∑' n, term (ext k a) (s + m) n := by
    rw [eq _ (re m), (euler hk b0 (ext_one a) (ext_rel a) (shift_summable b0 hb m)).2.2]
    refine tprod_congr fun p => ?_
    rw [E, E, ext_prime a p.2]
  let d := fun n => a n - ext k a n
  have sub (s : ℂ) (n : ℕ) : term d s n = term a s n - term (ext k a) s n := by
    simp only [term, d]; ring
  have sa0 : Summable fun n => ‖term a s n‖ := by simpa using sa 0
  have z := vanish (d := d) (s := s) (by simp [d, h0, b0])
    ((sa0.add hb).of_nonneg_of_le (fun _ => norm_nonneg _)
      fun n => by rw [sub]; exact norm_sub_le _ _)
    fun m => by
      simp only [sub]
      rw [(sa m).of_norm.tsum_sub (shift_summable b0 hb m).of_norm, same m, sub_self]
  have : a = ext k a := funext fun n => sub_eq_zero.mp (z n)
  rw [this]; exact ext_rel a

/-! Forms. -/

/-- An eigenform: `f ≠ 0` and `T_p f = λ_p f` for every prime `p`. -/
def Eigen (hk : 1 ≤ k) (f : CuspForm 𝒮ℒ k) : Prop :=
  f ≠ 0 ∧ ∀ (p : ℕ) (hp : p.Prime), ∃ l : ℂ, TS hp hk f = l • f

/-- A normalised eigenform has `a_1 = 1`. -/
def Normal (hk : 1 ≤ k) (f : CuspForm 𝒮ℒ k) : Prop := Eigen hk f ∧ a f 1 = 1

lemma a_zero (f : CuspForm 𝒮ℒ k) : a f 0 = 0 := cusp_zero f

lemma a_smul (c : ℂ) (f : CuspForm 𝒮ℒ k) (n : ℕ) : a (c • f) n = c * a f n := by
  have := ModularForm.qExpansion_smul one_pos one_mem_strictPeriods_SL c (up f)
  have h := congrArg (PowerSeries.coeff n) this
  rw [PowerSeries.coeff_smul] at h
  exact h

lemma a_TS (hk : 1 ≤ k) {p : ℕ} (hp : p.Prime) (f : CuspForm 𝒮ℒ k) (n : ℕ) :
    a (TS hp hk f) n = a f (p*n) + (p : ℂ)^(k-1) * (if p ∣ n then a f (n/p) else 0) :=
  TS_coeff hp hk f n

lemma a_ext {f g : CuspForm 𝒮ℒ k} (h : ∀ n, 1 ≤ n → a f n = a g n) : f = g :=
  cusp_ext fun n => by
    rcases Nat.eq_zero_or_pos n with rfl | n0
    · rw [cusp_zero, cusp_zero]
    · exact h n n0

/-- Step 1, the recursion. -/
lemma recursion (hk : 1 ≤ k) {f : CuspForm 𝒮ℒ k} {l : ℕ → ℂ}
    (h : ∀ (p : ℕ) (hp : p.Prime), TS hp hk f = l p • f) : Rec k l (a f) := by
  intro p hp n _
  rw [← a_TS hk hp, h p hp, a_smul]

/-- Step 1. `a_p = λ_p a_1`. -/
lemma first (hk : 1 ≤ k) {f : CuspForm 𝒮ℒ k} {l : ℕ → ℂ}
    (h : ∀ (p : ℕ) (hp : p.Prime), TS hp hk f = l p • f) {p : ℕ} (hp : p.Prime) :
    a f p = l p * a f 1 := by
  have := recursion hk h p hp 1 le_rfl
  simpa [hp.one_lt.ne'] using this

lemma values (hk : 1 ≤ k) {f : CuspForm 𝒮ℒ k} (h : Eigen hk f) :
    ∃ l : ℕ → ℂ, ∀ (p : ℕ) (hp : p.Prime), TS hp hk f = l p • f := by
  classical
  refine ⟨fun p => if hp : p.Prime then (h.2 p hp).choose else 0, fun p hp => ?_⟩
  simp only [hp, dite_true]
  exact (h.2 p hp).choose_spec

/-- Step 1. The first coefficient of an eigenform is not `0`. -/
lemma first_ne (hk : 1 ≤ k) {f : CuspForm 𝒮ℒ k} (h : Eigen hk f) : a f 1 ≠ 0 := by
  intro h1
  obtain ⟨l, hl⟩ := values hk h
  refine h.1 (a_ext fun n hn => ?_)
  have z (n : ℕ) : a (0 : CuspForm 𝒮ℒ k) n = 0 := by
    have := a_smul 0 (0 : CuspForm 𝒮ℒ k) n
    rwa [zero_smul, zero_mul] at this
  have r0 : Rec k l (a (0 : CuspForm 𝒮ℒ k)) := by intro p _ n _; simp [z]
  exact determined (recursion hk hl) r0 (by rw [h1, z]) n hn

lemma normal_value (hk : 1 ≤ k) {f : CuspForm 𝒮ℒ k} (h : Normal hk f) {p : ℕ} (hp : p.Prime) :
    TS hp hk f = a f p • f := by
  obtain ⟨l, hl⟩ := values hk h.1
  rw [first hk hl hp, h.2, mul_one, hl p hp]

lemma TM_add (hk : 1 ≤ k) {p : ℕ} (hp : p.Prime) (f g : ModularForm 𝒮ℒ k) :
    TM hp (f + g) = TM hp f + TM hp g := by
  ext z
  rw [add_apply, TM_shift hp hk, TM_shift hp hk, TM_shift hp hk]
  simp only [add_apply, Finset.sum_add_distrib]
  ring

/-- The operator as a linear map of `S_k`. -/
def T (hk : 1 ≤ k) (p : Nat.Primes) : Module.End ℂ (CuspForm 𝒮ℒ k) where
  toFun := TS p.2 hk
  map_add' f g := by
    apply DFunLike.coe_injective
    have h : TM p.2 (up f + up g) = _ := TM_add hk p.2 (up f) (up g)
    exact congrArg (fun F : ModularForm 𝒮ℒ k => (F : ℍ → ℂ)) h
  map_smul' c f := a_ext fun n _ => by
    rw [RingHom.id_apply, a_smul, a_TS, a_TS, a_smul]
    split_ifs
    · rw [a_smul]; ring
    · ring

/-- Step 2. `S_k` has finite dimension, by nt.modforms.structure. -/
instance finite : FiniteDimensional ℂ (CuspForm 𝒮ℒ k) := by
  rcases Nat.even_or_odd k with e | o
  · obtain ⟨⟨b, -⟩, -⟩ := Structure.basis k e
    have := b.finiteDimensional_of_finite
    exact FiniteDimensional.of_injective (CuspForm.toModularFormₗ (Γ := 𝒮ℒ) (k := k))
      CuspForm.toModularFormₗ_injective
  · have : Subsingleton (CuspForm 𝒮ℒ k) := by
      have z (f : CuspForm 𝒮ℒ k) : (f : ℍ → ℂ) = 0 :=
        Generators.oddZero k (by exact_mod_cast o) f fun g => f.slash_action_eq' _ ⟨g, rfl⟩
      exact ⟨fun f g => DFunLike.coe_injective ((z f).trans (z g).symm)⟩
    infer_instance

/-- The Petersson inner product as an inner product in the sense of Mathlib, which is linear in
the second place. -/
@[reducible] def core {D : Set ℍ} (hD : Domain ⊤ D) : InnerProductSpace.Core ℂ (CuspForm 𝒮ℒ k) where
  inner f g := pair D g f
  conj_inner_symm f g := pair_conj D f g
  re_inner_nonneg f := by
    have := ((petersson.2.2 k D hD).2.2.2.2 f).1
    exact (Complex.le_def.mp this).1
  add_left f g h := by
    change pair D h (f + g) = pair D h f + pair D h g
    rw [← pair_conj D (f + g) h, ← pair_conj D f h, ← pair_conj D g h, ← map_add]
    rw [pair_add (finite_area hD)]
  smul_left f g c := by
    change pair D g (c • f) = conj c * pair D g f
    rw [← pair_conj D (c • f) g, pair_smul, map_mul, pair_conj]
  definite f h := ((petersson.2.2 k D hD).2.2.2.2 f).2 h

/-- Step 2. The normalised eigenforms are a basis and orthogonal. -/
lemma basis (hk : 1 ≤ k) {D : Set ℍ} (hD : Domain ⊤ D) :
    (∃ b : Module.Basis {f : CuspForm 𝒮ℒ k // Normal hk f} ℂ (CuspForm 𝒮ℒ k), ∀ f, b f = f.1) ∧
    ∀ f g : CuspForm 𝒮ℒ k, Normal hk f → Normal hk g → f ≠ g → pair D f g = 0 := by
  let C := core (k := k) hD
  let : NormedAddCommGroup (CuspForm 𝒮ℒ k) := C.toNormedAddCommGroup
  let : InnerProductSpace ℂ (CuspForm 𝒮ℒ k) := InnerProductSpace.ofCore C.toCore
  have ip (f g : CuspForm 𝒮ℒ k) : inner ℂ f g = pair D g f := rfl
  have fd : FiniteDimensional ℂ (CuspForm 𝒮ℒ k) := finite
  obtain ⟨b, hb⟩ := Spectral.Commuting.commuting (K := ℂ) (T (k := k) hk)
    (fun p f g => ((SelfAdjoint.selfAdjoint k hk).2.2 p p.2 D hD g f).symm)
    (fun p q => LinearMap.ext fun f => DFunLike.coe_injective
      (congrArg (fun F : ModularForm 𝒮ℒ k => (F : ℍ → ℂ))
        ((SelfAdjoint.selfAdjoint k hk).2.1 p q p.2 q.2 (up f))))
  have eig j : Eigen hk (b j) := ⟨b.orthonormal.ne_zero j, fun p hp => hb j ⟨p, hp⟩⟩
  -- divide by the first coefficient
  let c := fun j => Units.mk0 (a (b j) 1)⁻¹ (inv_ne_zero (first_ne hk (eig j)))
  let B := b.toBasis.unitsSMul c
  have Bj j : B j = (a (b j) 1)⁻¹ • b j := by
    simp only [B, Module.Basis.unitsSMul_apply, OrthonormalBasis.coe_toBasis]; rfl
  have nor j : Normal hk (B j) := by
    have h1 : a (B j) 1 = 1 := by
      rw [Bj, a_smul, inv_mul_cancel₀ (first_ne hk (eig j))]
    refine ⟨⟨B.ne_zero j, fun p hp => ?_⟩, h1⟩
    obtain ⟨l, hl⟩ := hb j ⟨p, hp⟩
    refine ⟨l, ?_⟩
    have := (T hk ⟨p, hp⟩).map_smul (a (b j) 1)⁻¹ (b j)
    rw [hl, smul_comm, ← Bj] at this
    exact this
  -- every normalised eigenform is one of them
  have all (f : CuspForm 𝒮ℒ k) (hf : Normal hk f) : ∃ j, B j = f := by
    obtain ⟨j, hj⟩ : ∃ j, B.repr f j ≠ 0 := by
      by_contra! z
      exact hf.1.1 (B.repr.map_eq_zero_iff.mp (Finsupp.ext z))
    have val (p : ℕ) (hp : p.Prime) : a f p = a (B j) p := by
      have h1 : T hk ⟨p, hp⟩ f = ∑ i, (B.repr f i * a (B i) p) • B i := by
        conv_lhs => rw [← B.sum_repr f, map_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [map_smul, mul_smul]
        exact congrArg _ (normal_value hk (nor i) hp)
      have h2 : T hk ⟨p, hp⟩ f = a f p • f := normal_value hk hf hp
      have h3 := congrArg (fun x => B.repr x j) (h1.symm.trans h2)
      simp only [B.repr_sum_self, map_smul, smul_apply, smul_eq_mul] at h3
      exact mul_left_cancel₀ hj (by rw [h3, mul_comm])
    refine ⟨j, a_ext ?_⟩
    refine determined (recursion hk fun p hp => normal_value hk (nor j) hp)
      (recursion hk (l := a (B j)) fun p hp => ?_) ((nor j).2.trans hf.2.symm)
    rw [← val p hp]; exact normal_value hk hf hp
  constructor
  · let e : Fin (Module.finrank ℂ (CuspForm 𝒮ℒ k)) → {f : CuspForm 𝒮ℒ k // Normal hk f} :=
      fun j => ⟨B j, nor j⟩
    have he : Function.Bijective e :=
      ⟨fun i j h => B.injective (congrArg Subtype.val h), fun f => by
        obtain ⟨j, hj⟩ := all f.1 f.2
        exact ⟨j, Subtype.ext hj⟩⟩
    refine ⟨B.reindex (Equiv.ofBijective e he), fun f => ?_⟩
    rw [Module.Basis.reindex_apply]
    exact congrArg Subtype.val ((Equiv.ofBijective e he).apply_symm_apply f)
  · intro f g hf hg ne
    obtain ⟨i, rfl⟩ := all f hf
    obtain ⟨j, rfl⟩ := all g hg
    have ij : j ≠ i := fun h => ne (by rw [h])
    rw [← ip, Bj, Bj, inner_smul_left, inner_smul_right, b.orthonormal.2 ij, mul_zero, mul_zero]

/-- Step 2. The eigenvalues are real. -/
lemma real_value (hk : 1 ≤ k) {f : CuspForm 𝒮ℒ k} (h : Normal hk f) {p : ℕ} (hp : p.Prime) :
    (a f p).im = 0 := by
  have s := (SelfAdjoint.selfAdjoint k hk).2.2 p hp D₀ D₀_domain f f
  have n : pair D₀ f f ≠ 0 := fun e => h.1.1 (((petersson.2.2 k D₀ D₀_domain).2.2.2.2 f).2 e)
  rw [← pair_conj D₀ (TS hp hk f) f, normal_value hk h hp, pair_smul, map_mul, pair_conj] at s
  exact Complex.conj_eq_iff_im.mp (mul_right_cancel₀ n s).symm

/-- nt.modforms.eigenforms.proof. Part (a), part (b) for the inner product over any domain `D`,
and part (c): with `a_1 = 1` the form is an eigenform exactly if its series is the product, and
then the series and the product converge absolutely. The series converges for every cusp form. -/
theorem eigenforms (k : ℕ) (hk : 1 ≤ k) :
    (∀ f : CuspForm 𝒮ℒ k, Eigen hk f → a f 1 ≠ 0) ∧
    (∀ f : CuspForm 𝒮ℒ k, Normal hk f → ∀ (p : ℕ) (hp : p.Prime),
      TS hp hk f = a f p • f ∧ (a f p).im = 0) ∧
    (∃ b : Module.Basis {f : CuspForm 𝒮ℒ k // Normal hk f} ℂ (CuspForm 𝒮ℒ k), ∀ f, b f = f.1) ∧
    (∀ D, Domain ⊤ D → ∀ f g : CuspForm 𝒮ℒ k, Normal hk f → Normal hk g → f ≠ g →
      pair D f g = 0) ∧
    ∀ f : CuspForm 𝒮ℒ k, a f 1 = 1 →
      (∀ s : ℂ, (k : ℝ)/2 + 1 < s.re → Summable fun n : ℕ => ‖a f n * (n : ℂ)^(-s)‖) ∧
      (Eigen hk f ↔ ∀ s : ℂ, (k : ℝ)/2 + 1 < s.re → ∑' n : ℕ, a f n * (n : ℂ)^(-s) =
        ∏' p : Nat.Primes, (1 - a f p * (p : ℂ)^(-s) + (p : ℂ)^((k : ℂ) - 1 - 2*s))⁻¹) ∧
      (Eigen hk f → ∀ s : ℂ, (k : ℝ)/2 + 1 < s.re →
        (∀ p : ℕ, p.Prime → 1 - a f p * (p : ℂ)^(-s) + (p : ℂ)^((k : ℂ) - 1 - 2*s) ≠ 0) ∧
        Summable fun p : Nat.Primes =>
          ‖(1 - a f p * (p : ℂ)^(-s) + (p : ℂ)^((k : ℂ) - 1 - 2*s))⁻¹ - 1‖) := by
  refine ⟨fun f => first_ne hk, fun f h p hp => ⟨normal_value hk h hp, real_value hk h hp⟩,
    (basis hk D₀_domain).1, fun D hD => (basis hk hD).2, fun f h1 => ?_⟩
  obtain ⟨C, hC⟩ := (petersson.1 k f).2.2
  simp only [Int.cast_natCast] at hC
  have conv := fun (s : ℂ) (hs : (k : ℝ)/2 + 1 < s.re) => series_summable (a_zero f) hC hs
  have fwd (h : Eigen hk f) : Rel k (a f) :=
    rel_of_rec h1 (recursion hk fun p hp => normal_value hk ⟨h, h1⟩ hp)
  refine ⟨conv, ⟨fun h s hs => (euler hk (a_zero f) h1 (fwd h) (conv s hs)).2.2, fun h => ?_⟩,
    fun h s hs => ?_⟩
  · have r := rec_of_rel h1 (rel_of_product hk (a_zero f) hC h)
    refine ⟨?_, fun p hp => ⟨a f p, a_ext fun n hn => ?_⟩⟩
    · rintro rfl
      have := a_smul 0 (0 : CuspForm 𝒮ℒ k) 1
      rw [zero_smul, zero_mul, h1] at this
      exact one_ne_zero this
    · rw [a_TS, a_smul, r p hp n hn]
  · have := euler hk (a_zero f) h1 (fwd h) (conv s hs)
    exact ⟨this.1, this.2.1⟩

end Arche.Lessons.ModularForms.Eigenforms
