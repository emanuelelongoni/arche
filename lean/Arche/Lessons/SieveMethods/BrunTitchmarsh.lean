import Arche.Lessons.SieveMethods.LargeArithmetic
import Arche.Lessons.SieveMethods.Legendre

namespace Arche.Lessons.SieveMethods.BrunTitchmarsh
open Finset
open Arche.Lessons.SieveMethods.LargeArithmetic

/-- `u r = ∏ p ∣ r, 1 / (p - 1)`, which is `1 / φ(r)` for squarefree `r`. -/
noncomputable def u (r : ℕ) : ℝ := ∏ p ∈ r.primeFactors, 1 / ((p:ℝ) - 1)

lemma prime_sub {r p : ℕ} (hp : p ∈ r.primeFactors) : (0:ℝ) < p - 1 :=
  sub_pos.mpr (by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).one_lt)

lemma u_nonneg (r : ℕ) : 0 ≤ u r := prod_nonneg fun _ hp => (div_pos one_pos (prime_sub hp)).le

lemma u_totient {r : ℕ} (hr : Squarefree r) : u r = 1 / r.totient := by
  have h := Nat.totient_mul_prod_primeFactors r
  rw [Nat.prod_primeFactors_of_squarefree hr, mul_comm r] at h
  have h1 := Nat.eq_of_mul_eq_mul_right (Nat.pos_of_ne_zero hr.ne_zero) h
  rw [h1, u, prod_div_distrib, prod_const_one, Nat.cast_prod]
  congr 1
  exact prod_congr rfl fun p hp => by
    rw [Nat.cast_sub (Nat.prime_of_mem_primeFactors hp).one_lt.le, Nat.cast_one]

/-- For squarefree `r` the geometric series give `1 / φ(r)` as the sum of `1/n` over the `n` with
exactly the prime divisors of `r`; here for finitely many `n`. -/
lemma geometric {r : ℕ} (hr : Squarefree r) (B : Finset ℕ)
    (hB : ∀ n ∈ B, n ≠ 0 ∧ n.primeFactors = r.primeFactors) : ∑ n ∈ B, 1 / (n:ℝ) ≤ u r := by
  let f : ℕ →* ℝ :=
    { toFun := fun n => (n:ℝ)⁻¹, map_one' := by simp
      map_mul' := fun a b => by push_cast; rw [mul_inv] }
  have hf : ∀ {p : ℕ}, p.Prime → ‖f p‖ < 1 := by
    intro p hp
    have : (1:ℝ) < p := by exact_mod_cast hp.one_lt
    change ‖(p:ℝ)⁻¹‖ < 1
    rw [norm_inv, Real.norm_natCast]
    exact inv_lt_one_of_one_lt₀ this
  have hr0 : r ≠ 0 := hr.ne_zero
  have hdvd : ∀ n ∈ B, r ∣ n := fun n hn => by
    rw [← Nat.prod_primeFactors_of_squarefree hr, ← (hB n hn).2]; exact Nat.prod_primeFactors_dvd n
  have hmem : ∀ n ∈ B, n / r ∈ Nat.factoredNumbers r.primeFactors := by
    intro n hn
    obtain ⟨m, hm⟩ := hdvd n hn
    obtain ⟨h0, h1⟩ := hB n hn
    subst hm
    rw [Nat.mul_div_cancel_left _ (Nat.pos_of_ne_zero hr0)]
    refine Nat.mem_factoredNumbers_of_primeFactors_subset (right_ne_zero_of_mul h0) ?_
    rw [← h1]; exact Nat.primeFactors_mono (dvd_mul_left _ _) h0
  have H := (EulerProduct.summable_and_hasSum_factoredNumbers_prod_filter_prime_geometric hf
    r.primeFactors).2
  rw [filter_true_of_mem fun p hp => Nat.prime_of_mem_primeFactors hp] at H
  have hle := sum_le_hasSum (B.attach.map
    ⟨fun n => (⟨n.1 / r, hmem n.1 n.2⟩ : Nat.factoredNumbers r.primeFactors), fun a b h => by
      have h' : a.1 / r = b.1 / r := congrArg Subtype.val h
      exact Subtype.ext ((Nat.div_left_inj (hdvd a.1 a.2) (hdvd b.1 b.2)).mp h')⟩)
    (fun i _ => by change 0 ≤ ((i:ℕ):ℝ)⁻¹; positivity) H
  rw [sum_map] at hle
  have hr1 : (0:ℝ) < r := by exact_mod_cast Nat.pos_of_ne_zero hr0
  have e1 : ∑ n ∈ B, 1 / (n:ℝ) = 1 / r * ∑ n ∈ B.attach, f (n.1 / r) := by
    rw [mul_sum, ← sum_attach]
    refine sum_congr rfl fun n _ => ?_
    change _ = 1 / (r:ℝ) * ((n.1 / r : ℕ) : ℝ)⁻¹
    rw [Nat.cast_div (hdvd n.1 n.2) hr1.ne']
    field_simp
  have e2 : u r = 1 / r * ∏ p ∈ r.primeFactors, (1 - f p)⁻¹ := by
    have : (r:ℝ) = ∏ p ∈ r.primeFactors, (p:ℝ) := by
      rw [← Nat.cast_prod, Nat.prod_primeFactors_of_squarefree hr]
    rw [this, one_div, ← prod_inv_distrib, ← prod_mul_distrib]
    refine prod_congr rfl fun p hp => ?_
    change _ = (p:ℝ)⁻¹ * (1 - (p:ℝ)⁻¹)⁻¹
    have h1 := prime_sub hp
    have h2 : (p:ℝ) ≠ 0 := by linarith
    rw [← mul_inv, mul_sub, mul_one, mul_inv_cancel₀ h2, one_div]
  rw [e1, e2]
  exact mul_le_mul_of_nonneg_left hle (by positivity)

/-- The sum of `1/φ(r)` over all squarefree `r ≤ Q` is at least `ln Q`: sort the `n ≤ Q` by the
product of their prime divisors. -/
lemma allModuli {Q : ℝ} (hQ : 1 ≤ Q) : Real.log Q ≤ ∑ r ∈ Icc 1 ⌊Q⌋₊ with Squarefree r, u r := by
  have h1 : Real.log Q ≤ ∑ n ∈ Icc 1 ⌊Q⌋₊, 1 / (n:ℝ) := by
    refine (log_le_harmonic_floor Q (by linarith)).trans (le_of_eq ?_)
    rw [harmonic_eq_sum_Icc]; push_cast
    exact sum_congr rfl fun _ _ => (one_div _).symm
  refine h1.trans ?_
  have hrad : ∀ n ∈ Icc 1 ⌊Q⌋₊, ∏ p ∈ n.primeFactors, p ∈ (Icc 1 ⌊Q⌋₊).filter Squarefree := by
    intro n hn
    obtain ⟨a, b⟩ := mem_Icc.mp hn
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨prod_pos fun p hp => Nat.pos_of_mem_primeFactors hp,
      (Nat.le_of_dvd a (Nat.prod_primeFactors_dvd n)).trans b⟩, Nat.squarefree_prod_primeFactors n⟩
  rw [← sum_fiberwise_of_maps_to hrad]
  refine sum_le_sum fun r hr => geometric (mem_filter.mp hr).2 _ fun n hn => ?_
  obtain ⟨h1, h2⟩ := mem_filter.mp hn
  exact ⟨Nat.pos_iff_ne_zero.mp (mem_Icc.mp h1).1, by
    rw [← h2, Nat.primeFactors_prod fun p => Nat.prime_of_mem_primeFactors]⟩

/-- One class is removed for each prime that does not divide `q`. -/
def ν (q p : ℕ) : ℕ := if p ∣ q then 0 else 1

/-- The product in `L` is `1/φ(r)` for `r` coprime to `q`, and 0 otherwise. -/
lemma w_eq {q r : ℕ} (hr : r ≠ 0) : w (ν q) r = if r.Coprime q then u r else 0 := by
  split_ifs with h
  · refine prod_congr rfl fun p hp => ?_
    have : ¬ p ∣ q := fun h' => (Nat.prime_of_mem_primeFactors hp).one_lt.ne'
      (Nat.eq_one_of_dvd_coprimes h (Nat.dvd_of_mem_primeFactors hp) h')
    simp [ν, this]
  · obtain ⟨p, hp, h1, h2⟩ := Nat.Prime.not_coprime_iff_dvd.mp h
    exact prod_eq_zero (Nat.mem_primeFactors.mpr ⟨hp, h1, hr⟩) (by simp [ν, h2])

/-- nt.sieves.brun-titchmarsh.proof, step 2. -/
theorem L_ge {q : ℕ} (hq : 0 < q) {Q : ℝ} (hQ : 1 ≤ Q) :
    (q.totient : ℝ) / q * Real.log Q ≤ L (ν q) Q := by
  set T := (Icc 1 ⌊Q⌋₊).filter Squarefree with hT
  set P := ∏ p ∈ q.primeFactors, p with hP
  have hPs : Squarefree P := Nat.squarefree_prod_primeFactors q
  have hPp : P.primeFactors = q.primeFactors :=
    Nat.primeFactors_prod fun p => Nat.prime_of_mem_primeFactors
  have hL : L (ν q) Q = ∑ t ∈ T with t.Coprime q, u t := by
    rw [L, sum_filter (s := T)]
    exact sum_congr rfl fun r hr => w_eq (mem_filter.mp hr).2.ne_zero
  -- each squarefree `r` is `s * t` with `s ∣ q` and `t` coprime to `q`
  have hsplit : ∑ r ∈ T, u r ≤ (∑ s ∈ P.divisors, u s) * ∑ t ∈ T with t.Coprime q, u t := by
    rw [sum_mul_sum, ← sum_product']
    let g : ℕ → ℕ × ℕ := fun r => (r.gcd P, r / r.gcd P)
    have hg : ∀ r, (g r).1 * (g r).2 = r := fun r => Nat.mul_div_cancel' (Nat.gcd_dvd_left r P)
    have hcop : ∀ r ∈ T, (g r).1.Coprime (g r).2 := fun r hr =>
      Nat.coprime_of_squarefree_mul (by rw [hg]; exact (mem_filter.mp hr).2)
    have hinj : Set.InjOn g T := fun a _ b _ h => by rw [← hg a, ← hg b, h]
    have hmaps : T.image g ⊆ P.divisors ×ˢ T.filter (·.Coprime q) := by
      intro x hx
      obtain ⟨r, hr, rfl⟩ := mem_image.mp hx
      obtain ⟨h1, h2⟩ := mem_filter.mp hr
      obtain ⟨h3, h4⟩ := mem_Icc.mp h1
      have hd : (g r).2 ∣ r := Dvd.intro_left _ (hg r)
      refine mem_product.mpr ⟨Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_right r P, hPs.ne_zero⟩,
        mem_filter.mpr ⟨mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.pos_of_dvd_of_pos hd h3,
          (Nat.le_of_dvd h3 hd).trans h4⟩, h2.squarefree_of_dvd hd⟩, ?_⟩⟩
      by_contra hc
      obtain ⟨p, hp, a, b⟩ := Nat.Prime.not_coprime_iff_dvd.mp hc
      have hpP : p ∣ P := dvd_prod_of_mem _ (Nat.mem_primeFactors.mpr ⟨hp, b, hq.ne'⟩)
      exact hp.one_lt.ne' (Nat.eq_one_of_dvd_coprimes (hcop r hr)
        (Nat.dvd_gcd (a.trans hd) hpP) a)
    calc ∑ r ∈ T, u r = ∑ x ∈ T.image g, u x.1 * u x.2 := by
          rw [sum_image hinj]
          refine sum_congr rfl fun r hr => ?_
          have h := hcop r hr
          conv_lhs => rw [← hg r]
          rw [u, h.primeFactors_mul, prod_union h.disjoint_primeFactors]; rfl
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg hmaps fun x _ _ =>
          mul_nonneg (u_nonneg _) (u_nonneg _)
  -- the sum over the divisors is `q / φ(q)`
  have hφ : 0 < (q.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hq
  have hq0 : (0:ℝ) < q := by exact_mod_cast hq
  have hdiv : ∑ s ∈ P.divisors, u s = q / q.totient := by
    simp only [u]
    rw [Legendre.sum_divisors hPs (fun t => ∏ p ∈ t, 1 / ((p:ℝ) - 1)), ← prod_one_add, hPp]
    have h := congrArg (Nat.cast (R := ℝ)) (Nat.totient_mul_prod_primeFactors q)
    push_cast at h
    have e : ∏ p ∈ q.primeFactors, ((p - 1 : ℕ) : ℝ) = ∏ p ∈ q.primeFactors, ((p:ℝ) - 1) :=
      prod_congr rfl fun p hp => by
        rw [Nat.cast_sub (Nat.prime_of_mem_primeFactors hp).one_lt.le, Nat.cast_one]
    rw [e] at h
    have h0 : 0 < ∏ p ∈ q.primeFactors, ((p:ℝ) - 1) := prod_pos fun p hp => prime_sub hp
    rw [eq_div_iff hφ.ne']
    apply mul_right_cancel₀ h0.ne'
    rw [mul_right_comm, ← h, ← prod_mul_distrib]
    rw [mul_comm]
    congr 1
    refine prod_congr rfl fun p hp => ?_
    have := prime_sub hp
    field_simp; ring
  have := (allModuli hQ).trans hsplit
  rw [hdiv, ← hL] at this
  calc (q.totient : ℝ) / q * Real.log Q ≤ q.totient / q * (q / q.totient * L (ν q) Q) :=
        mul_le_mul_of_nonneg_left this (by positivity)
    _ = L (ν q) Q := by field_simp

/-- nt.sieves.brun-titchmarsh.proof, step 1. If the numbers `a + q m` for `m ∈ Z` are primes
greater than `√N`, then `Z` avoids a class modulo each prime `l ≤ √N` that does not divide `q`. -/
theorem sieve {a : ℤ} {q : ℕ} (hq : 0 < q) (Z : Finset ℤ) (A : ℤ) {N : ℕ} (hN : 2 ≤ N)
    (hZ : Z ⊆ Ioc A (A + N))
    (hp : ∀ m ∈ Z, ∃ p : ℕ, p.Prime ∧ √N < p ∧ (p:ℤ) = a + q * m) :
    (Z.card : ℝ) ≤ 2 * (Real.pi + 1) * N / Real.log N * (q / q.totient) := by
  have hN' : (2:ℝ) ≤ N := by exact_mod_cast hN
  have hQ : 1 ≤ √(N:ℝ) := Real.one_le_sqrt.mpr (by linarith)
  have hν : ∀ l : ℕ, l.Prime → (l:ℝ) ≤ √N → ν q l < l ∧ Avoids Z l (ν q l) := by
    intro l hl hlQ
    have h2 := hl.two_le
    have : Fact l.Prime := ⟨hl⟩
    by_cases h : l ∣ q
    · simp only [ν, h, ite_true]
      exact ⟨by omega, ∅, rfl, fun _ _ => notMem_empty _⟩
    · simp only [ν, h, ite_false]
      have hq0 : (q : ZMod l) ≠ 0 := fun h' => h ((ZMod.natCast_eq_zero_iff q l).mp h')
      refine ⟨by omega, {-(a : ZMod l) / q}, card_singleton _, fun m hm hc => ?_⟩
      obtain ⟨p, p1, p2, p3⟩ := hp m hm
      have h0 : (p : ZMod l) = 0 := by
        have := congrArg (Int.cast (R := ZMod l)) p3
        push_cast at this
        rw [this, mem_singleton.mp hc, mul_div_cancel₀ _ hq0, add_neg_cancel]
      have := (Nat.prime_dvd_prime_iff_eq hl p1).mp ((ZMod.natCast_eq_zero_iff p l).mp h0)
      subst this
      linarith
  have main := largeArithmetic Z A N hZ hQ (ν q) hν
  change _ ≤ _ / L (ν q) √N at main
  have hlog : 0 < Real.log N := Real.log_pos (by linarith)
  have hL := L_ge hq hQ
  rw [Real.log_sqrt (by linarith)] at hL
  have hφ : 0 < (q.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hq
  have hq0 : (0:ℝ) < q := by exact_mod_cast hq
  rw [Real.sq_sqrt (by linarith)] at main
  refine main.trans ((div_le_div_of_nonneg_left (by positivity) (by positivity) hL).trans
    (le_of_eq ?_))
  field_simp

/-- nt.sieves.brun-titchmarsh.proof, step 3. The theorem of Brun and Titchmarsh with the absolute
constant `C = 6 π + 12`. -/
theorem brunTitchmarsh :
    ∃ C : ℝ, ∀ (a : ℤ) (q : ℕ), 1 ≤ q → IsCoprime a (q:ℤ) → ∀ x y : ℝ, 0 ≤ x → 2 * q ≤ y →
      (({p : ℕ | p.Prime ∧ x < p ∧ (p:ℝ) ≤ x + y ∧ (p:ℤ) ≡ a [ZMOD q]}.ncard : ℕ) : ℝ) ≤
        C * y / (q.totient * Real.log (y / q)) := by
  classical
  refine ⟨6 * Real.pi + 12, fun a q hq _ x y _ hy => ?_⟩
  have hq0 : (0:ℝ) < q := by exact_mod_cast hq
  have hφ : 0 < (q.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hq
  set t := y / q with ht
  have hyt : y = t * q := by rw [ht]; field_simp
  have ht2 : 2 ≤ t := (le_div_iff₀ hq0).mpr hy
  have hπ := Real.two_le_pi
  -- the interval for `m`
  set A := ⌊(x - a) / q⌋ with hA
  set N := (⌊(x + y - a) / q⌋ - A).toNat with hN
  have hAB : (x + y - a) / q = (x - a) / q + t := by rw [ht]; ring
  have f1 := Int.floor_le ((x - a) / q)
  have f2 := Int.lt_floor_add_one ((x - a) / q)
  have f3 := Int.floor_le ((x + y - a) / q)
  have f4 := Int.lt_floor_add_one ((x + y - a) / q)
  have hle : A ≤ ⌊(x + y - a) / q⌋ := Int.floor_le_floor (by rw [hAB]; linarith)
  have hNz : (N:ℤ) = ⌊(x + y - a) / q⌋ - A := Int.toNat_of_nonneg (by linarith)
  have hNr : (N:ℝ) = ⌊(x + y - a) / q⌋ - A := by exact_mod_cast hNz
  have hN1 : t - 1 ≤ N := by linarith
  have hN2 : (N:ℝ) ≤ t + 1 := by linarith
  -- the primes correspond to numbers `m`
  let W := (Ioc A (A + N)).filter fun m => ∃ p : ℕ, p.Prime ∧ (p:ℤ) = a + q * m
  have hcount : {p : ℕ | p.Prime ∧ x < p ∧ (p:ℝ) ≤ x + y ∧ (p:ℤ) ≡ a [ZMOD q]}.ncard ≤ W.card := by
    rw [← Set.ncard_coe_finset W]
    have hz : (q:ℤ) ≠ 0 := by omega
    have hm : ∀ p : ℕ, (p:ℤ) ≡ a [ZMOD q] → (p:ℤ) = a + q * (((p:ℤ) - a) / q) := fun p h => by
      rw [Int.mul_ediv_cancel' h.symm.dvd]; ring
    refine Set.ncard_le_ncard_of_injOn (fun p : ℕ => ((p:ℤ) - a) / q) ?_ ?_ W.finite_toSet
    · rintro p ⟨p1, p2, p3, p4⟩
      have e := hm p p4
      set m := ((p:ℤ) - a) / q
      have er : (p:ℝ) = a + q * m := by exact_mod_cast e
      refine mem_coe.mpr (mem_filter.mpr ⟨mem_Ioc.mpr ⟨?_, ?_⟩, p, p1, e⟩)
      · refine Int.floor_lt.mpr ((div_lt_iff₀ hq0).mpr ?_); linarith
      · rw [hNz, add_sub_cancel]
        refine Int.le_floor.mpr ((le_div_iff₀ hq0).mpr ?_); linarith
    · rintro p ⟨_, _, _, p4⟩ p' ⟨_, _, _, p4'⟩ h
      have := (hm p p4).trans ((congrArg (fun m => a + q * m) h).trans (hm p' p4').symm)
      exact_mod_cast this
  refine (Nat.cast_le.mpr hcount).trans ?_
  have hratio : 1 ≤ (q:ℝ) / q.totient :=
    (one_le_div hφ).mpr (by exact_mod_cast Nat.totient_le q)
  have hlt : 0 < Real.log t := Real.log_pos (by linarith)
  have hgoal : (6 * Real.pi + 12) * y / (q.totient * Real.log t) =
      (6 * Real.pi + 12) * (t / Real.log t) * (q / q.totient) := by rw [hyt]; field_simp
  rw [hgoal]
  rcases lt_or_ge t 4 with h4 | h4
  · -- at most 5 numbers
    have h1 : (W.card : ℝ) ≤ N := by
      have := card_filter_le (Ioc A (A + N)) fun m => ∃ p : ℕ, p.Prime ∧ (p:ℤ) = a + q * m
      rw [Int.card_Ioc, add_sub_cancel_left, Int.toNat_natCast] at this
      exact_mod_cast this
    have h2 : 1 ≤ t / Real.log t :=
      (one_le_div hlt).mpr ((Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith))
    have h3 : 1 ≤ t / Real.log t * (q / q.totient) := one_le_mul_of_one_le_of_one_le h2 hratio
    rw [mul_assoc]
    nlinarith
  · have hN3 : 2 ≤ N := by
      have : (2:ℝ) < N := by linarith
      exact_mod_cast this.le
    have hN3' : (2:ℝ) ≤ N := by exact_mod_cast hN3
    have hlogN : 0 < Real.log N := Real.log_pos (by linarith)
    -- the primes greater than `√N`, and the others
    let Z := W.filter fun m => ∃ p : ℕ, p.Prime ∧ √N < p ∧ (p:ℤ) = a + q * m
    have hZ := sieve hq Z A hN3 ((filter_subset _ _).trans (filter_subset _ _))
      fun m hm => (mem_filter.mp hm).2
    have hsmall : ((W.filter fun m => ¬ ∃ p : ℕ, p.Prime ∧ √N < p ∧ (p:ℤ) = a + q * m).card : ℝ) ≤
        √N := by
      have : (W.filter fun m => ¬ ∃ p : ℕ, p.Prime ∧ √N < p ∧ (p:ℤ) = a + q * m).card ≤
          (Icc 1 ⌊√(N:ℝ)⌋₊).card := by
        refine card_le_card_of_injOn (fun m => (a + q * m).toNat) ?_ ?_
        · intro m hm
          obtain ⟨h1, h2⟩ := mem_filter.mp hm
          obtain ⟨p, p1, p2⟩ := (mem_filter.mp h1).2
          have : (p:ℝ) ≤ √N := not_lt.mp fun h => h2 ⟨p, p1, h, p2⟩
          simp only [← p2, Int.toNat_natCast]
          exact mem_coe.mpr (mem_Icc.mpr ⟨p1.pos, Nat.le_floor this⟩)
        · intro m hm m' hm' h
          obtain ⟨p, _, p2⟩ := (mem_filter.mp (mem_filter.mp hm).1).2
          obtain ⟨p', _, p2'⟩ := (mem_filter.mp (mem_filter.mp hm').1).2
          simp only [← p2, ← p2', Int.toNat_natCast] at h
          rw [h, p2'] at p2
          exact mul_left_cancel₀ (by omega : (q:ℤ) ≠ 0) (add_left_cancel p2.symm)
      rw [Nat.card_Icc, Nat.add_sub_cancel] at this
      exact le_trans (by exact_mod_cast this) (Nat.floor_le (Real.sqrt_nonneg _))
    have hW : (W.card : ℝ) = Z.card +
        (W.filter fun m => ¬ ∃ p : ℕ, p.Prime ∧ √N < p ∧ (p:ℤ) = a + q * m).card := by
      exact_mod_cast (card_filter_add_card_filter_not (s := W) _).symm
    -- `√N ≤ 2 N / ln N`
    have hsqrt : √(N:ℝ) ≤ 2 * (N / Real.log N) := by
      have h1 := Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr (by linarith : (0:ℝ) < N))
      rw [Real.log_sqrt (by linarith)] at h1
      rw [mul_div_assoc', le_div_iff₀ hlogN]
      nlinarith [Real.sq_sqrt (by linarith : (0:ℝ) ≤ N), Real.sqrt_nonneg (N:ℝ)]
    -- `ln N ≥ ln t / 2` and `N ≤ 3 t / 2`
    have hlog : Real.log t / 2 ≤ Real.log N := by
      rw [← Real.log_sqrt (by linarith)]
      refine Real.log_le_log (Real.sqrt_pos.mpr (by linarith)) (le_trans ?_ hN1)
      exact Real.sqrt_le_sqrt_iff' (by linarith) |>.mpr (by nlinarith : t ≤ (t-1)^2) |>.trans
        (Real.sqrt_sq (by linarith)).le
    have hquot : (N:ℝ) / Real.log N ≤ 3 * (t / Real.log t) := by
      calc (N:ℝ) / Real.log N ≤ (3 / 2 * t) / (Real.log t / 2) :=
            div_le_div₀ (by linarith) (by linarith) (by linarith) hlog
        _ = _ := by field_simp
    have hN0 : 0 ≤ (N:ℝ) / Real.log N := by positivity
    calc (W.card : ℝ) ≤ 2 * (Real.pi + 1) * N / Real.log N * (q / q.totient) + 2 * (N / Real.log N) := by
          rw [hW]; linarith
      _ ≤ 2 * (Real.pi + 1) * N / Real.log N * (q / q.totient) +
            2 * (N / Real.log N) * (q / q.totient) := by
          exact add_le_add le_rfl (le_mul_of_one_le_right (by positivity) hratio)
      _ = (2 * Real.pi + 4) * (N / Real.log N) * (q / q.totient) := by ring
      _ ≤ (2 * Real.pi + 4) * (3 * (t / Real.log t)) * (q / q.totient) := by gcongr
      _ = _ := by ring

end Arche.Lessons.SieveMethods.BrunTitchmarsh
