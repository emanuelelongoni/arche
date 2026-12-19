import Mathlib

set_option autoImplicit false

namespace Arche.RootsOfUnity
open Polynomial
universe u v w

variable {F : Type u} [Field F]

/-- fld.unity.separable-iff.proof, step 1. Eliminate the leading term. -/
theorem combine (n : ℕ) (hn : 1 ≤ n) :
    X * derivative (X ^ n - 1 : F[X]) - C (n : F) * (X ^ n - 1) = C (n : F) := by
  rw [map_sub, derivative_X_pow, derivative_one, sub_zero]
  have hx : (X : F[X]) * X ^ (n - 1) = X ^ n := by
    rw [← pow_succ', Nat.sub_add_cancel hn]
  rw [mul_left_comm, hx]
  ring

/-- fld.unity.separable-iff.proof, step 1. Normalize the constant to one. -/
theorem coprime (n : ℕ) (hn : 1 ≤ n) (h : (n : F) ≠ 0) :
    IsCoprime (X ^ n - 1 : F[X]) (derivative (X ^ n - 1)) := by
  refine ⟨-1, C (n : F)⁻¹ * X, ?_⟩
  have he := congrArg (C (n : F)⁻¹ * ·) (combine (F := F) n hn)
  rw [mul_sub, ← mul_assoc, ← mul_assoc, ← map_mul, inv_mul_cancel₀ h, map_one] at he
  linear_combination he

/-- fld.unity.separable-iff.proof, step 2. Evaluate the transported identity. -/
theorem no_double (f : F[X]) (K : Type v) [Field K] [Algebra F K] (a : K) :
    IsCoprime f (derivative f) → ¬ (X - C a) ^ 2 ∣ f.map (algebraMap F K) := by
  rintro ⟨A, B, h⟩ ⟨g, hg⟩
  have hd : (derivative f).map (algebraMap F K) =
      (X - C a) * (2 * g + (X - C a) * derivative g) := by
    rw [← derivative_map, hg, sq, derivative_mul, derivative_mul]
    simp only [map_sub, derivative_X, derivative_C, sub_zero]
    ring
  have hf : (f.map (algebraMap F K)).eval a = 0 := by simp [hg]
  have hf' : ((derivative f).map (algebraMap F K)).eval a = 0 := by simp [hd]
  have he := congrArg (fun q : F[X] => (q.map (algebraMap F K)).eval a) h
  have bad : (0 : K) = 1 := by
    simpa only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_one, eval_add,
      eval_mul, eval_one, hf, hf', mul_zero, add_zero] using he
  exact zero_ne_one bad

/-- fld.unity.separable-iff.proof, step 4. Differentiate after removing one factor. -/
theorem double_one (n : ℕ) (_hn : 1 ≤ n) (h : (n : F) = 0) :
    (X - 1 : F[X]) ^ 2 ∣ X ^ n - 1 := by
  have hd : derivative (X ^ n - 1 : F[X]) = 0 := by simp [derivative_X_pow, h]
  have factor : (X - 1 : F[X]) ∣ X ^ n - 1 := by
    simpa using (dvd_iff_isRoot.mpr (show IsRoot (X ^ n - 1 : F[X]) 1 by simp [IsRoot]))
  obtain ⟨g, hg⟩ := factor
  rw [hg, derivative_mul, map_sub, derivative_X, derivative_one, sub_zero, one_mul] at hd
  have root : IsRoot g 1 := by simpa [IsRoot] using congrArg (eval 1) hd
  have dg : (X - 1 : F[X]) ∣ g := by simpa using dvd_iff_isRoot.mpr root
  rw [hg, sq]
  exact mul_dvd_mul_left _ dg

/-- fld.unity.separable-iff, condition 1. Interpret the natural cast. -/
theorem nonzero_iff (n : ℕ) (hn : 1 ≤ n) :
    (n : F) ≠ 0 ↔ ringChar F = 0 ∨ ((ringChar F).Prime ∧ ¬ ringChar F ∣ n) := by
  rw [Ne, CharP.cast_eq_zero_iff F (ringChar F)]
  rcases CharP.char_is_prime_or_zero F (ringChar F) with hp | hz
  · simp [hp, hp.ne_zero]
  · simp [hz, Nat.ne_of_gt hn]

/-- fld.unity.separable-iff.proof, steps 1–4. Close the cycle at the root one. -/
theorem separable_iff (n : ℕ) (hn : 1 ≤ n) (L : Type v) [Field L] [Algebra F L]
    [IsSplittingField F L (X ^ n - 1 : F[X])] :
    ((n : F) ≠ 0 ↔ ringChar F = 0 ∨ ((ringChar F).Prime ∧ ¬ ringChar F ∣ n)) ∧
    List.TFAE [(n : F) ≠ 0, IsCoprime (X ^ n - 1 : F[X]) (derivative (X ^ n - 1)),
      ∀ (K : Type v) [Field K] [Algebra F K] (a : K),
        ¬ (X - C a) ^ 2 ∣ (X ^ n - 1 : F[X]).map (algebraMap F K),
      ∀ a : L, ¬ (X - C a) ^ 2 ∣ (X ^ n - 1 : F[X]).map (algebraMap F L)] ∧
    ((n : F) ≠ 0 → ∀ (K : Type w) [Field K] [Algebra F K] (a : K),
      ¬ (X - C a) ^ 2 ∣ (X ^ n - 1 : F[X]).map (algebraMap F K)) ∧
    ((n : F) ≠ 0 ↔ ∀ (K : Type (max u w)) [Field K] [Algebra F K] (a : K),
      ¬ (X - C a) ^ 2 ∣ (X ^ n - 1 : F[X]).map (algebraMap F K)) := by
  -- fld.unity.separable-iff.proof steps 1–2 work independently of L.
  have forward (h : (n : F) ≠ 0) (K : Type w) [Field K] [Algebra F K] (a : K) :=
    no_double _ K a (coprime n hn h)
  refine ⟨nonzero_iff n hn, ?_, forward, fun h K _ _ a =>
    no_double _ K a (coprime n hn h), ?_⟩
  case refine_2 =>
    -- fld.unity.separable-iff.proof step 4 needs K = F. A smaller universe
    -- need not contain a copy of F, whereas max u w contains ULift F.
    intro h hz
    apply h (ULift.{w} F) 1
    simpa using Polynomial.map_dvd (algebraMap F (ULift.{w} F)) (double_one n hn hz)
  tfae_have 1 → 2 := coprime n hn
  tfae_have 2 → 3 := by
    intro h K _ _ a
    exact no_double _ K a h
  tfae_have 3 → 4 := fun h => h L
  tfae_have 4 → 1 := by
    intro h hz
    apply h 1
    simpa using Polynomial.map_dvd (algebraMap F L) (double_one n hn hz)
  tfae_finish

/-- fld.unity.false-n-roots.witness step 2 and x.fld.unity.survivors.solution step 1.
The prime divides the numerator but neither factorial in the denominator. -/
theorem add_one_pow_prime {R : Type u} [CommRing R] (p : ℕ) [CharP R p]
    (hp : p.Prime) (x : R) : (x + 1) ^ p = x ^ p + 1 := by
  have middle (i : ℕ) (hi : 0 < i) (hlt : i < p) : (p.choose i : R) = 0 := by
    apply (CharP.cast_eq_zero_iff R p _).mpr
    have d := hp.dvd_factorial.mpr (le_refl p)
    rw [← Nat.choose_mul_factorial_mul_factorial hlt.le] at d
    have left := (hp.dvd_mul.mp d).resolve_right (mt hp.dvd_factorial.mp (by omega))
    exact (hp.dvd_mul.mp left).resolve_right (mt hp.dvd_factorial.mp (by omega))
  rw [add_pow, Finset.sum_range_succ, Finset.sum_eq_single 0]
  · simp [add_comm]
  · intro i hi hne
    simp [middle i (Nat.pos_of_ne_zero hne) (Finset.mem_range.mp hi)]
  · simp [hp.pos]

/-- x.fld.unity.survivors.solution, step 1. Iterate the binomial identity. -/
theorem add_one_pow_prime_pow {R : Type u} [CommRing R] (p e : ℕ) [CharP R p]
    (hp : p.Prime) (x : R) : (x + 1) ^ (p ^ e) = x ^ (p ^ e) + 1 := by
  induction e with
  | zero => simp
  | succ e ih => rw [pow_succ, pow_mul, ih, add_one_pow_prime p hp, pow_mul]

/-- x.fld.unity.survivors.solution, step 1. Pull out the characteristic power. -/
theorem collapse (p k e : ℕ) [CharP F p] (hp : p.Prime) :
    (X ^ (k * p ^ e) - 1 : F[X]) = (X ^ k - 1) ^ (p ^ e) := by
  have h := add_one_pow_prime_pow p e hp (X ^ k - 1 : F[X])
  rw [sub_add_cancel, ← pow_mul] at h
  exact sub_eq_of_eq_add h

/-- x.fld.unity.survivors.solution, step 2. Evaluate in an arbitrary extension. -/
theorem same_roots (F : Type u) [Field F] (p k e : ℕ) [CharP F p] (hp : p.Prime)
    {Ω : Type v} [Field Ω] [Algebra F Ω] (c : Ω) :
    c ^ (k * p ^ e) = 1 ↔ c ^ k = 1 := by
  have h := congrArg (aeval c) (collapse (F := F) p k e hp)
  simp only [map_sub, map_pow, aeval_X, map_one] at h
  rw [← sub_eq_zero, h, pow_eq_zero_iff (pow_ne_zero e hp.ne_zero), sub_eq_zero]

/-- x.fld.unity.survivors.solution, steps 3–4, and fld.unity.false-n-roots,
positive case. A repeated entry would supply two identical linear factors. -/
theorem distinct_roots (k : ℕ) (hk : 1 ≤ k) (h : (k : F) ≠ 0)
    (Ω : Type v) [Field Ω] [Algebra F Ω] [IsAlgClosed Ω] :
    ((X ^ k - 1 : F[X]).rootSet Ω).ncard = k := by
  classical
  let f := (X ^ k - 1 : F[X]).map (algebraMap F Ω)
  have hm : f.Monic := (monic_X_pow_sub_one (Nat.ne_of_gt hk)).map _
  have hs := IsAlgClosed.splits f
  have fac := hs.eq_prod_roots_of_monic hm
  have size : f.roots.card = k := by
    rw [← hs.natDegree_eq_card_roots]
    simp only [f, Polynomial.map_sub, Polynomial.map_pow, map_X, Polynomial.map_one]
    rw [← C_1, natDegree_X_pow_sub_C]
  have simple (a : Ω) : ¬ (X - C a) ^ 2 ∣ f :=
    no_double _ Ω a (coprime k hk h)
  have nd : f.roots.Nodup := by
    refine Multiset.nodup_iff_ne_cons_cons.mpr ?_
    intro a t ha
    apply simple a
    rw [ha, Multiset.map_cons, Multiset.map_cons, Multiset.prod_cons,
      Multiset.prod_cons, ← mul_assoc, ← sq] at fac
    exact ⟨_, fac⟩
  rw [rootSet_def, Set.ncard_coe_finset]
  change f.roots.toFinset.card = k
  rw [Multiset.toFinset_card_of_nodup nd, size]

/-- x.fld.unity.survivors.solution, steps 1–4. No finiteness is needed. -/
theorem survivors (p k e : ℕ) [CharP F p] (hp : p.Prime) (hk : ¬ p ∣ k)
    (Ω : Type v) [Field Ω] [Algebra F Ω] [IsAlgClosed Ω] :
    ((X ^ (k * p ^ e) - 1 : F[X]).rootSet Ω).ncard = k := by
  have hpos : 0 < k := Nat.pos_of_ne_zero (fun hz => hk (hz ▸ dvd_zero p))
  have nz : (k : F) ≠ 0 := mt (CharP.cast_eq_zero_iff F p k).mp hk
  have sets : (X ^ (k * p ^ e) - 1 : F[X]).rootSet Ω =
      (X ^ k - 1 : F[X]).rootSet Ω := by
    ext c
    rw [(monic_X_pow_sub_one (mul_ne_zero hpos.ne' (pow_ne_zero e hp.ne_zero))).mem_rootSet,
      (monic_X_pow_sub_one hpos.ne').mem_rootSet]
    simpa only [map_sub, map_pow, aeval_X, map_one, sub_eq_zero] using same_roots F p k e hp c
  rw [sets, distinct_roots k hpos nz Ω]

/-- x.fld.unity.survivors.solution, setup, steps 1–4 and both extreme cases. -/
theorem survivors_finite (F : Type u) [Field F] [Fintype F] (p m n : ℕ) (hp : p.Prime)
    (hF : Fintype.card F = p ^ m) (hn : 1 ≤ n) (Ω : Type v) [Field Ω] [Algebra F Ω]
    [IsAlgClosure F Ω] :
    (∃ k e : ℕ, n = k * p ^ e ∧ ¬ p ∣ k) ∧
    (∀ k e : ℕ, n = k * p ^ e → ¬ p ∣ k → ((X ^ n - 1 : F[X]).rootSet Ω).ncard = k) ∧
    (¬ p ∣ n → ((X ^ n - 1 : F[X]).rootSet Ω).ncard = n) ∧
    ((∃ e : ℕ, n = p ^ e) → (X ^ n - 1 : F[X]).rootSet Ω = {1}) := by
  let : Fact p.Prime := ⟨hp⟩
  let : CharP F p := charP_of_card_eq_prime_pow hF
  let : IsAlgClosed Ω := IsAlgClosure.isAlgClosed F
  refine ⟨?_, ?_, ?_, ?_⟩
  · obtain ⟨e, k, hk, he⟩ := Nat.exists_eq_pow_mul_and_not_dvd (Nat.ne_of_gt hn) p hp.ne_one
    exact ⟨k, e, he.trans (mul_comm _ _), hk⟩
  · intro k e he hk
    rw [he]
    exact survivors p k e hp hk Ω
  · intro h
    simpa using survivors (F := F) p n 0 hp h Ω
  · rintro ⟨e, he⟩
    ext c
    rw [(monic_X_pow_sub_one (Nat.ne_of_gt hn)).mem_rootSet]
    simpa [he, sub_eq_zero] using same_roots F p 1 e hp c

/-- fld.unity.false-n-roots.witness, steps 1–3. Work directly over the prime field. -/
theorem witness (p : ℕ) [Fact p.Prime] (Ω : Type v) [Field Ω] [Algebra (ZMod p) Ω]
    [IsAlgClosure (ZMod p) Ω] :
    derivative (X ^ p - 1 : (ZMod p)[X]) = 0 ∧
    (X ^ p - 1 : (ZMod p)[X]) = (X - 1) ^ p ∧
    (X ^ p - 1 : (ZMod p)[X]).rootSet Ω = {1} ∧ 1 < p ∧
    ¬ ((X ^ p - 1 : (ZMod p)[X]).rootSet Ω).ncard = p := by
  have hp : p.Prime := Fact.out
  have hd : derivative (X ^ p - 1 : (ZMod p)[X]) = 0 := by
    simp [derivative_X_pow]
  have power := add_one_pow_prime p hp (X - 1 : (ZMod p)[X])
  rw [sub_add_cancel] at power
  have fac := sub_eq_of_eq_add power
  have roots : (X ^ p - 1 : (ZMod p)[X]).rootSet Ω = {1} := by
    ext a
    rw [(monic_X_pow_sub_one hp.ne_zero).mem_rootSet, fac, map_pow,
      pow_eq_zero_iff hp.ne_zero, map_sub, aeval_X, map_one, sub_eq_zero, Set.mem_singleton_iff]
  exact ⟨hd, fac, roots, hp.one_lt, by rw [roots, Set.ncard_singleton]; exact hp.one_lt.ne⟩

/-- fld.unity.false-n-roots.witness, step 3. Specialize to the smallest prime. -/
theorem not_always : ¬ ∀ (F : Type) [Field F] (n : ℕ), 1 ≤ n →
    ((X ^ n - 1 : F[X]).rootSet (AlgebraicClosure F)).ncard = n := by
  intro h
  exact (witness 2 (AlgebraicClosure (ZMod 2))).2.2.2.2 (h (ZMod 2) 2 (by decide))

/-- fld.unity.false-n-roots.witness, step 4. Count the remaining roots after removing
two factors at one. -/
theorem repeated_bound (F : Type u) [Field F] (p n : ℕ) [CharP F p] (hp : p.Prime)
    (hn : 1 ≤ n) (hd : p ∣ n) (K : Type v) [Field K] [Algebra F K] :
    ((X ^ n - 1 : F[X]).rootSet K).ncard ≤ n - 1 ∧
    ((X ^ n - 1 : F[X]).rootSet K).ncard < n := by
  have hz := (CharP.cast_eq_zero_iff F p n).mpr hd
  obtain ⟨g, fac⟩ := double_one n hn hz
  have hf : (X ^ n - 1 : F[X]) ≠ 0 := (monic_X_pow_sub_one (Nat.ne_of_gt hn)).ne_zero
  have hg : g ≠ 0 := by
    intro h
    exact hf (by rw [fac, h, mul_zero])
  have deg : g.natDegree = n - 2 := by
    have d := congrArg natDegree fac
    have hx : (X - 1 : F[X]) ≠ 0 := by simpa using X_sub_C_ne_zero (1 : F)
    rw [natDegree_mul (pow_ne_zero _ hx) hg,
      natDegree_pow, ← C_1, natDegree_X_sub_C, natDegree_X_pow_sub_C] at d
    omega
  have other : (X ^ n - 1 : F[X]).rootSet K ⊆ insert 1 (g.rootSet K) := by
    intro a ha
    by_cases h : a = 1
    · exact Or.inl h
    right
    rw [mem_rootSet_of_ne hg]
    rw [mem_rootSet_of_ne hf, fac, map_mul, map_pow, map_sub, aeval_X, map_one] at ha
    exact (mul_eq_zero.mp ha).resolve_left (pow_ne_zero _ (sub_ne_zero.mpr h))
  have count := ncard_rootSet_le g K
  rw [deg] at count
  have bound := (Set.ncard_le_ncard other ((g.rootSet_finite K).insert 1)).trans
    (Set.ncard_insert_le 1 (g.rootSet K))
  have two := hp.two_le.trans (Nat.le_of_dvd hn hd)
  omega

/-- fld.unity.false-n-roots.witness, steps 1–4. -/
theorem false_n_roots :
    (∀ (p : ℕ) [Fact p.Prime] (Ω : Type v) [Field Ω] [Algebra (ZMod p) Ω]
      [IsAlgClosure (ZMod p) Ω],
      derivative (X ^ p - 1 : (ZMod p)[X]) = 0 ∧
      (X ^ p - 1 : (ZMod p)[X]) = (X - 1) ^ p ∧
      (X ^ p - 1 : (ZMod p)[X]).rootSet Ω = {1} ∧ 1 < p ∧
      ¬ ((X ^ p - 1 : (ZMod p)[X]).rootSet Ω).ncard = p) ∧
    (¬ ∀ (F : Type) [Field F] (n : ℕ), 1 ≤ n →
      ((X ^ n - 1 : F[X]).rootSet (AlgebraicClosure F)).ncard = n) ∧
    (∀ (F : Type u) [Field F] (p n : ℕ) [CharP F p], p.Prime → 1 ≤ n → p ∣ n →
      ∀ (K : Type v) [Field K] [Algebra F K],
        ((X ^ n - 1 : F[X]).rootSet K).ncard ≤ n - 1 ∧
        ((X ^ n - 1 : F[X]).rootSet K).ncard < n) :=
  ⟨fun p _ Ω _ _ _ => witness p Ω, not_always, repeated_bound⟩

end Arche.RootsOfUnity
