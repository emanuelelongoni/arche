import Arche.Lessons.PadicAnalysis.BernoulliSums

open Filter Topology Finset
namespace Arche.Lessons.PadicAnalysis.VonStaudt
open Shared BernoulliSums

variable {p : ℕ} [hp : Fact p.Prime]

/-- The numbers `0 < j < m` that are not divisible by `p`. -/
def free (p m : ℕ) : Finset ℕ := (range m).filter fun j => ¬ p ∣ j

/-- `S*`, the sum of the `j^n` over the `j` with `0 < j < m` that are not divisible by `p`. -/
def star (p n m : ℕ) : ℤ := ∑ j ∈ free p m, (j:ℤ)^n

section multiplication

omit hp in
lemma grow (i : ℕ) : i + 2 < 3^(i+1) := by
  induction i with
  | zero => norm_num
  | succ i ih => rw [pow_succ]; omega

/-- `m^(i-2) / i` is a `p`-adic integer for `i ≥ 2`, `p ≥ 3` and a multiple `m` of `p`. -/
lemma quotient_int (odd : p ≠ 2) {k : ℕ} (hk : 1 ≤ k) (i : ℕ) :
    ‖((p:ℚ_[p])^k)^i / ((i+2 : ℕ) : ℚ_[p])‖ ≤ 1 := by
  have three : 3 ≤ p := by have := hp.out.two_le; omega
  have pos : (0:ℝ) < p := by exact_mod_cast hp.out.pos
  have small : p ^ multiplicity p (i+2) ≤ p^i := by
    refine Nat.pow_le_pow_right hp.out.pos ?_
    by_contra! big
    have le := Nat.le_of_dvd (by omega) (pow_multiplicity_dvd p (i+2))
    have := Nat.pow_le_pow_right hp.out.pos (show i+1 ≤ _ from big)
    have := grow i
    have := Nat.pow_le_pow_left three (i+1)
    omega
  rw [norm_div, LogarithmTerms.norm_nat_eq p (by omega), div_inv_eq_mul, ← pow_mul, norm_pow,
    Padic.norm_p, inv_pow, inv_mul_le_iff₀ (by positivity), mul_one]
  have := small.trans (Nat.pow_le_pow_right hp.out.pos (Nat.le_mul_of_pos_left i hk))
  exact_mod_cast this

/-- Step 3. `(x - q m)^n = x^n - n q m x^(n-1) + n m² z` with a `p`-adic integer `z`: for `i ≥ 2` the
number `(n choose i) m^i = n (n-1 choose i-1) m^i / i` is in `n m² ℤ_p`. -/
lemma expand (odd : p ≠ 2) {k : ℕ} (hk : 1 ≤ k) (e : ℕ) (x q : ℤ) : ∃ z : ℚ_[p], ‖z‖ ≤ 1 ∧
    ((x - q * p^k : ℤ) : ℚ_[p])^(e+1) =
      x^(e+1) - (e+1:ℕ) * q * p^k * x^e + (e+1:ℕ) * (p^k)^2 * z := by
  let y : ℚ_[p] := -(q * p^k)
  have full : ((x - q * p^k : ℤ) : ℚ_[p])^(e+1) =
      ∑ i ∈ range (e+2), y^i * x^(e+1-i) * (e+1).choose i := by
    rw [← add_pow]
    push_cast
    congr 1
    simp only [y]
    ring
  let t (i : ℕ) : ℚ_[p] := (((-q)^(i+2) * x^(e-(i+1)) * e.choose (i+1) : ℤ) : ℚ_[p]) *
    (((p:ℚ_[p])^k)^i / ((i+2 : ℕ) : ℚ_[p]))
  refine ⟨∑ i ∈ range e, t i, ?_, ?_⟩
  · refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one fun i _ => ?_
    rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (Padic.norm_int_le_one _)).trans
      (quotient_int odd hk i)
  · rw [full, sum_range_succ', sum_range_succ', mul_sum]
    have term (i : ℕ) : y^(i+1+1) * x^(e+1-(i+1+1)) * (e+1).choose (i+1+1) =
        (e+1:ℕ) * (p^k)^2 * t i := by
      have c : ((e+1 : ℕ) : ℚ_[p]) * e.choose (i+1) = (e+1).choose (i+2) * ((i+2 : ℕ) : ℚ_[p]) := by
        exact_mod_cast Nat.add_one_mul_choose_eq e (i+1)
      have ne : ((i+2 : ℕ) : ℚ_[p]) ≠ 0 := by exact_mod_cast (Nat.succ_ne_zero (i+1))
      simp only [t, y]
      rw [← mul_div_assoc, ← mul_div_assoc, eq_div_iff ne, show e+1-(i+1+1) = e-(i+1) by omega]
      push_cast at c ⊢
      linear_combination (-1 : ℚ_[p]) * (-(q * (p:ℚ_[p])^k))^(i+2) * x^(e-(i+1)) * c
    rw [sum_congr rfl fun i _ => term i]
    simp only [y, zero_add, pow_one, pow_zero, Nat.choose_one_right, Nat.choose_zero_right,
      Nat.sub_zero, Nat.add_sub_cancel]
    push_cast
    ring

omit hp in
/-- Step 3. The remainders `r j` of `j c` run through the same numbers as the `j`. -/
lemma permute {c m : ℕ} (hm : 0 < m) (pm : p ∣ m) (hc : c.Coprime m) (f : ℕ → ℤ) :
    ∑ j ∈ free p m, f (j*c % m) = ∑ j ∈ free p m, f j := by
  have maps (j : ℕ) (hj : j ∈ free p m) : j*c % m ∈ free p m := by
    simp only [free, mem_filter, mem_range] at hj ⊢
    refine ⟨Nat.mod_lt _ hm, fun d => hj.2 ?_⟩
    rw [Nat.dvd_mod_iff pm] at d
    exact (Nat.Coprime.coprime_dvd_left pm hc.symm).dvd_of_dvd_mul_right d
  have inj : Set.InjOn (fun j => j*c % m) (free p m) := by
    intro i hi j hj e
    simp only [free, coe_filter, mem_range, Set.mem_ofPred_eq] at hi hj
    have := Nat.ModEq.cancel_right_of_coprime hc.symm (show i*c ≡ j*c [MOD m] from e)
    rwa [Nat.ModEq, Nat.mod_eq_of_lt hi.1, Nat.mod_eq_of_lt hj.1] at this
  have image : (free p m).image (fun j => j*c % m) = free p m :=
    eq_of_subset_of_card_le (image_subset_iff.mpr maps) (card_image_of_injOn inj).ge
  conv_rhs => rw [← image]
  exact (sum_image inj).symm

/-- Step 3. Let `j c = q j * m + r j` with `m = p^k`. Then
`(c^n - 1) S* / (n m) ≡ ∑ q j * (j c)^(n-1)` modulo `p^k`. -/
theorem multiply (odd : p ≠ 2) {k : ℕ} (hk : 1 ≤ k) {n : ℕ} (hn : 1 ≤ n) {c : ℕ} (hc : ¬ p ∣ c) :
    ‖((c:ℚ_[p])^n - 1) * star p n (p^k) / (n * p^k) -
      ((∑ j ∈ free p (p^k), (j*c / p^k : ℕ) * ((j*c : ℕ):ℤ)^(n-1) : ℤ) : ℚ_[p])‖ ≤
      (p:ℝ)^(-k:ℤ) := by
  obtain ⟨e, rfl⟩ : ∃ e, n = e+1 := ⟨n-1, by omega⟩
  have cop : c.Coprime (p^k) := ((hp.out.coprime_iff_not_dvd.mpr hc).symm).pow_right k
  choose z hz ez using fun j : ℕ => expand odd hk e ((j*c : ℕ):ℤ) ((j*c / p^k : ℕ):ℤ)
  have r (j : ℕ) : ((j*c : ℕ):ℤ) - ((j*c / p^k : ℕ):ℤ) * p^k = (j*c % p^k : ℕ) := by
    have := Nat.mod_add_div (j*c) (p^k)
    have := congrArg (Nat.cast (R := ℤ)) this
    push_cast at this ⊢
    linear_combination -this
  have sum : (star p (e+1) (p^k) : ℚ_[p]) = (c:ℚ_[p])^(e+1) * star p (e+1) (p^k) -
      (e+1:ℕ) * p^k * ((∑ j ∈ free p (p^k), (j*c / p^k : ℕ) * ((j*c : ℕ):ℤ)^e : ℤ) : ℚ_[p]) +
      (e+1:ℕ) * (p^k)^2 * ∑ j ∈ free p (p^k), z j := by
    have := permute (p := p) (pow_pos hp.out.pos k) (dvd_pow_self p (by omega)) cop
      fun j => (j:ℤ)^(e+1)
    conv_lhs => rw [star, ← this]
    simp only [← r]
    rw [Int.cast_sum, sum_congr rfl fun j _ => by rw [Int.cast_pow, ez], sum_add_distrib,
      sum_sub_distrib, star]
    push_cast
    simp only [mul_sum]
    congr 2
    · exact sum_congr rfl fun j _ => by ring
    · exact sum_congr rfl fun j _ => by ring
  have p0 := p_ne (p := p)
  have n0 : ((e+1 : ℕ) : ℚ_[p]) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero e
  have eq : ((c:ℚ_[p])^(e+1) - 1) * star p (e+1) (p^k) / ((e+1:ℕ) * p^k) -
      ((∑ j ∈ free p (p^k), (j*c / p^k : ℕ) * ((j*c : ℕ):ℤ)^(e+1-1) : ℤ) : ℚ_[p]) =
      -(p^k * ∑ j ∈ free p (p^k), z j) := by
    rw [Nat.add_sub_cancel, sub_eq_iff_eq_add, div_eq_iff (mul_ne_zero n0 (pow_ne_zero _ p0))]
    linear_combination -sum
  rw [eq, norm_neg, norm_mul, norm_pow, Padic.norm_p, inv_pow, zpow_neg, zpow_natCast]
  exact mul_le_of_le_one_right (by positivity)
    (IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one fun j _ => hz j)

end multiplication

/-- Step 4. Removing the multiples of `p` gives `S* = S_n(p^(k+1)) - p^n S_n(p^k)`. -/
lemma star_eq (n k : ℕ) : star p n (p^(k+1)) = S n (p^(k+1)) - p^n * S n (p^k) := by
  have mult : ∑ j ∈ range (p^(k+1)) with p ∣ j, (j:ℤ)^n = p^n * S n (p^k) := by
    rw [S, mul_sum]
    symm
    refine sum_bij (fun i _ => p*i) (fun i hi => ?_) (fun i _ j _ e => ?_) (fun j hj => ?_)
      (fun i _ => by push_cast; ring)
    · rw [mem_filter, mem_range, pow_succ']
      exact ⟨Nat.mul_lt_mul_of_pos_left (mem_range.mp hi) hp.out.pos, dvd_mul_right _ _⟩
    · exact Nat.eq_of_mul_eq_mul_left hp.out.pos e
    · rw [mem_filter, mem_range, pow_succ'] at hj
      obtain ⟨lt, i, rfl⟩ := hj
      exact ⟨i, mem_range.mpr (Nat.lt_of_mul_lt_mul_left lt), rfl⟩
  rw [← mult, star, free, S, ← sum_filter_add_sum_filter_not (range (p^(k+1))) (fun j => p ∣ j)]
  ring

/-- Step 4. `S* / p^k` tends to `(1 - p^(n-1)) B_n`. -/
lemma star_limit {n : ℕ} (hn : 1 ≤ n) : Tendsto (fun k => (star p n (p^k) : ℚ_[p]) / p^k) atTop
    (𝓝 ((1 - (p:ℚ_[p])^(n-1)) * (bernoulli n : ℚ))) := by
  rw [← tendsto_add_atTop_iff_nat 1]
  have e (k : ℕ) : (star p n (p^(k+1)) : ℚ_[p]) / p^(k+1) =
      (S n (p^(k+1)) : ℚ_[p]) / p^(k+1) - p^(n-1) * ((S n (p^k) : ℚ_[p]) / p^k) := by
    have p0 := p_ne (p := p)
    obtain ⟨m, rfl⟩ : ∃ m, n = m+1 := ⟨n-1, by omega⟩
    rw [star_eq, Nat.add_sub_cancel]
    push_cast
    field_simp
    ring
  simp only [e, sub_mul, one_mul]
  exact ((tendsto_add_atTop_iff_nat 1).mpr (limit n)).sub ((limit n).const_mul _)

/-- `x^n ≡ x^n'` modulo `p^a` if `p` does not divide `x` and `n ≡ n'` modulo `p^(a-1) (p-1)`. -/
lemma pow_congr {a n n' x : ℕ} (ha : 1 ≤ a) (h : n ≡ n' [MOD p^(a-1)*(p-1)]) (hx : ¬ p ∣ x) :
    ((p:ℤ)^a) ∣ (x:ℤ)^n - (x:ℤ)^n' := by
  have cop : x.Coprime (p^a) := ((hp.out.coprime_iff_not_dvd.mpr hx).symm).pow_right a
  have : NeZero (p^a) := ⟨(pow_pos hp.out.pos a).ne'⟩
  have ord : orderOf (ZMod.unitOfCoprime x cop) ∣ p^(a-1)*(p-1) := by
    rw [← Nat.totient_prime_pow hp.out ha, ← ZMod.card_units_eq_totient]
    exact orderOf_dvd_card
  have := congrArg Units.val (pow_eq_pow_iff_modEq.mpr (h.of_dvd ord))
  rw [Units.val_pow_eq_pow_val, Units.val_pow_eq_pow_val, ZMod.coe_unitOfCoprime] at this
  rw [← Nat.cast_pow p, ← ZMod.intCast_zmod_eq_zero_iff_dvd]
  push_cast
  rw [this, sub_self]

/-- There is an integer whose powers give all nonzero remainders modulo `p`. -/
lemma primitive : ∃ c : ℕ, ¬ p ∣ c ∧ ∀ n, (p:ℤ) ∣ (c:ℤ)^n - 1 → p-1 ∣ n := by
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := (ZMod p)ˣ)
  have val : ((g : ZMod p).val : ZMod p) = g := ZMod.natCast_zmod_val _
  refine ⟨(g : ZMod p).val, fun d => ?_, fun n d => ?_⟩
  · rw [← ZMod.natCast_eq_zero_iff, val] at d
    exact g.ne_zero d
  · rw [← ZMod.intCast_zmod_eq_zero_iff_dvd] at d
    push_cast at d
    rw [val, sub_eq_zero] at d
    have := orderOf_dvd_of_pow_eq_one (Units.ext (by simpa using d) : g^n = 1)
    rwa [orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_eq_fintype_card, ZMod.card_units] at this

/-- Step 4, part (c) (Kummer). -/
theorem kummer (odd : p ≠ 2) {a n n' : ℕ} (ha : 1 ≤ a) (hn : 1 ≤ n) (hn' : 1 ≤ n')
    (h : n ≡ n' [MOD p^(a-1)*(p-1)]) (hd : ¬ p-1 ∣ n) :
    ‖(1 - (p:ℚ_[p])^(n-1)) * ((bernoulli n : ℚ) / n) -
      (1 - (p:ℚ_[p])^(n'-1)) * ((bernoulli n' : ℚ) / n')‖ ≤ (p:ℝ)^(-a:ℤ) := by
  obtain ⟨c, hc, prim⟩ := primitive (p := p)
  have p1 : (1:ℝ) ≤ p := by exact_mod_cast hp.out.one_lt.le
  have hd' : ¬ p-1 ∣ n' := fun d => hd ((h.of_dvd (dvd_mul_left _ _)).dvd_iff dvd_rfl |>.mpr d)
  let X (n : ℕ) : ℚ_[p] := (1 - (p:ℚ_[p])^(n-1)) * ((bernoulli n : ℚ) / n)
  let A (n k : ℕ) : ℚ_[p] := ((c:ℚ_[p])^n - 1) * star p n (p^k) / (n * p^k)
  let R (n k : ℕ) : ℤ := ∑ j ∈ free p (p^k), (j*c / p^k : ℕ) * ((j*c : ℕ):ℤ)^(n-1)
  have lim {n : ℕ} (hn : 1 ≤ n) : Tendsto (A n) atTop (𝓝 (((c:ℚ_[p])^n - 1) * X n)) := by
    have := ((star_limit (p := p) hn).const_mul ((c:ℚ_[p])^n - 1)).div_const (n:ℚ_[p])
    refine (this.congr fun k => ?_).trans (le_of_eq ?_)
    · simp only [A]; rw [← mul_div_assoc, div_div, mul_comm (_^k)]
    · simp only [X]; congr 1; ring
  -- both sides lie in `ℤ_p`
  have int {n : ℕ} (hn : 1 ≤ n) : ‖((c:ℚ_[p])^n - 1) * X n‖ ≤ 1 := by
    refine le_of_tendsto (lim hn).norm ?_
    filter_upwards [eventually_ge_atTop 1] with k hk
    have := (multiply odd hk hn hc).trans (zpow_le_one_of_nonpos₀ p1 (by omega))
    have := Shared.norm_add_le this (Padic.norm_int_le_one (R n k))
    rwa [sub_add_cancel] at this
  -- the right sides agree modulo `p^a`
  have right (k : ℕ) : ‖((R n k - R n' k : ℤ) : ℚ_[p])‖ ≤ (p:ℝ)^(-a:ℤ) := by
    rw [Padic.norm_int_le_pow_iff_dvd, ← sum_sub_distrib]
    refine dvd_sum fun j hj => ?_
    rw [← mul_sub]
    refine Dvd.dvd.mul_left (pow_congr ha ?_ ?_) _
    · refine Nat.ModEq.add_right_cancel' 1 ?_
      rwa [Nat.sub_add_cancel hn, Nat.sub_add_cancel hn']
    · exact fun d => ((hp.out.dvd_mul).mp d).elim (mem_filter.mp hj).2 hc
  have both : ‖((c:ℚ_[p])^n - 1) * X n - ((c:ℚ_[p])^n' - 1) * X n'‖ ≤ (p:ℝ)^(-a:ℤ) := by
    refine le_of_tendsto ((lim hn).sub (lim hn')).norm ?_
    filter_upwards [eventually_ge_atTop a] with k hk
    have small : (p:ℝ)^(-k:ℤ) ≤ (p:ℝ)^(-a:ℤ) := zpow_le_zpow_right₀ p1 (by omega)
    have u := (multiply odd (ha.trans hk) hn hc).trans small
    have v := (multiply odd (ha.trans hk) hn' hc).trans small
    have := Shared.norm_add_le (Shared.norm_sub_le u v) (right k)
    refine le_of_eq_of_le (congrArg norm ?_) this
    simp only [A, R, Int.cast_sub]
    ring
  -- `c^n - 1` is a unit
  have unit {n : ℕ} (hd : ¬ p-1 ∣ n) : ‖(c:ℚ_[p])^n - 1‖ = 1 := by
    have e : (c:ℚ_[p])^n - 1 = (((c:ℤ)^n - 1 : ℤ) : ℚ_[p]) := by push_cast; rfl
    rw [e]
    refine (Padic.norm_int_le_one _).antisymm (not_lt.mp fun lt => hd (prim n ?_))
    exact Padic.norm_intCast_lt_one_iff.mp lt
  have int' := int hn'
  rw [norm_mul, unit hd', one_mul] at int'
  have pow : ‖(c:ℚ_[p])^n' - (c:ℚ_[p])^n‖ ≤ (p:ℝ)^(-a:ℤ) := by
    have := (Padic.norm_int_le_pow_iff_dvd (p := p) _ a).mpr (pow_congr ha h.symm hc)
    push_cast at this
    exact this
  have last : ‖((c:ℚ_[p])^n' - (c:ℚ_[p])^n) * X n'‖ ≤ (p:ℝ)^(-a:ℤ) := by
    rw [norm_mul]
    exact (mul_le_of_le_one_right (norm_nonneg _) int').trans pow
  have := Shared.norm_add_le both last
  rw [show ((c:ℚ_[p])^n - 1) * X n - ((c:ℚ_[p])^n' - 1) * X n' + ((c:ℚ_[p])^n' - (c:ℚ_[p])^n) * X n' =
    ((c:ℚ_[p])^n - 1) * (X n - X n') by ring, norm_mul, unit hd, one_mul] at this
  exact this

/-- nt.padic-analysis.von-staudt.proof. Let `p` be a prime and `n ≥ 2` even. (a) `B_n` is the limit of
`p^(-k) ∑_{j < p^k} j^n` in `ℚ_p`. (b) `B_n + ∑ 1/q` is an integer, where `q` runs through the primes
for which `q-1` divides `n`. (c) Kummer's congruences modulo `p^a ℤ_p`. -/
theorem vonStaudt (p : ℕ) [Fact p.Prime] (n : ℕ) (two : 2 ≤ n) (even : Even n) :
    Tendsto (fun k : ℕ => ((p:ℚ_[p])^k)⁻¹ * ∑ j ∈ range (p^k), (j:ℚ_[p])^n) atTop
      (𝓝 (bernoulli n : ℚ)) ∧
    (∃ T : Finset ℕ, (∀ q, q ∈ T ↔ q.Prime ∧ q-1 ∣ n) ∧
      ∃ z : ℤ, bernoulli n + ∑ q ∈ T, (1:ℚ)/q = z) ∧
    (p ≠ 2 → ∀ a n' : ℕ, 1 ≤ a → 2 ≤ n' → Even n' → n' ≡ n [MOD p^(a-1)*(p-1)] → ¬ p-1 ∣ n →
      ∃ z : ℤ_[p], (1 - (p:ℚ_[p])^(n-1)) * ((bernoulli n : ℚ) / n) -
        (1 - (p:ℚ_[p])^(n'-1)) * ((bernoulli n' : ℚ) / n') = p^a * z) := by
  refine ⟨(limit n).congr fun k => ?_, ⟨(range (n+2)).filter fun q => q.Prime ∧ q-1 ∣ n, fun q => ?_,
    vonStaudtClausen even (by omega)⟩, fun odd a n' ha hn' _ h hd => ?_⟩
  · rw [S, div_eq_inv_mul]
    push_cast
    rfl
  · rw [mem_filter, mem_range, and_iff_right_iff_imp]
    intro hq
    have := Nat.le_of_dvd (by omega) hq.2
    omega
  · have le := kummer odd ha (by omega) (by omega) h.symm hd
    have p0 : (p:ℚ_[p])^a ≠ 0 := pow_ne_zero _ p_ne
    refine ⟨⟨((1 - (p:ℚ_[p])^(n-1)) * ((bernoulli n : ℚ) / n) -
        (1 - (p:ℚ_[p])^(n'-1)) * ((bernoulli n' : ℚ) / n')) / p^a, ?_⟩, ?_⟩
    · change ‖_ / _‖ ≤ 1
      rw [norm_div, div_le_one (norm_pos_iff.mpr p0), norm_pow, Padic.norm_p, inv_pow]
      rwa [zpow_neg, zpow_natCast] at le
    · exact (mul_div_cancel₀ _ p0).symm

end Arche.Lessons.PadicAnalysis.VonStaudt
