import Arche.Lessons.Next.N1Factoring.Quartic
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.LinearAlgebra.Determinant
import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.Tactic

/-!
# When does a power minus a constant factor?

The roots are adjoined one prime at a time. The determinant of a multiplication brings the question
whether the last root is a power back to the smaller field.
-/

namespace Arche.Lessons.Next.N1Factoring.Capelli

open Polynomial IntermediateField Quartic

/-! ## Step 1: the factorisations -/

section Factorisations

variable {K : Type*} [Field K]

/-- If `q` divides `n` and `a = b ^ q`, then `X ^ (n / q) - b` divides `X ^ n - a`. -/
theorem factors_of_power {a b : K} {n q : ℕ} (hn : 1 ≤ n) (hq : q.Prime) (hd : q ∣ n)
    (h : a = b ^ q) : Factors (X ^ n - C a : K[X]) := by
  obtain ⟨m, rfl⟩ := hd
  have hm : 0 < m := Nat.pos_of_ne_zero (by rintro rfl; simp at hn)
  have hdvd : (X ^ m - C b : K[X]) ∣ X ^ (q * m) - C a := by
    rw [h, mul_comm q, pow_mul, C_pow]; exact sub_dvd_pow_sub_pow _ _ q
  obtain ⟨k, e⟩ := hdvd
  have h0 : (X ^ (q * m) - C a : K[X]) ≠ 0 := X_pow_sub_C_ne_zero hn a
  have k0 : k ≠ 0 := by rintro rfl; exact h0 (by rw [e, mul_zero])
  have hs := congrArg natDegree e
  rw [natDegree_mul (X_pow_sub_C_ne_zero hm b) k0, natDegree_X_pow_sub_C,
    natDegree_X_pow_sub_C] at hs
  refine ⟨_, k, by rwa [natDegree_X_pow_sub_C], ?_, e⟩
  have := Nat.mul_le_mul_right m hq.two_le
  omega

/-- If `n = 4 k` and `a = -4 b ^ 4`, put `X ^ k` for `X` in the identity for `X ^ 4 + 4 b ^ 4`. -/
theorem factors_of_four {a b : K} {n : ℕ} (hn : 1 ≤ n) (hd : 4 ∣ n) (h : a = -4 * b ^ 4) :
    Factors (X ^ n - C a : K[X]) := by
  obtain ⟨k, rfl⟩ := hd
  have hk : 0 < k := by omega
  have e := congrArg (fun t : K[X] ↦ t.comp (X ^ k)) (identity_b b)
  have deg (u : K) : 0 < ((X ^ 2 + C u * X + C (2 * b ^ 2) : K[X]).comp (X ^ k)).natDegree := by
    have : (X ^ 2 + C u * X + C (2 * b ^ 2) : K[X]).natDegree = 2 := by compute_degree!
    rw [natDegree_comp, this, natDegree_X_pow]; omega
  refine ⟨(X ^ 2 + C (-(2 * b)) * X + C (2 * b ^ 2) : K[X]).comp (X ^ k), _, deg _, deg (2 * b), ?_⟩
  rw [← mul_comp]
  have e' : (X ^ 2 + C (-(2 * b)) * X + C (2 * b ^ 2) : K[X]) =
      X ^ 2 - C (2 * b) * X + C (2 * b ^ 2) := by rw [C_neg]; ring
  rw [e', ← identity_b, h, add_comp, X_pow_comp, C_comp, ← pow_mul, mul_comm k, neg_mul, C_neg,
    sub_neg_eq_add]

theorem not_irreducible_of_factors {f : K[X]} (h : Factors f) : ¬ Irreducible f := by
  rintro hi
  obtain ⟨g, k, hg, hk, e⟩ := h
  rcases hi.isUnit_or_isUnit e with hu | hu
  · exact hg.ne' (natDegree_eq_zero_of_isUnit hu)
  · exact hk.ne' (natDegree_eq_zero_of_isUnit hu)

theorem factors_iff_not_irreducible {n : ℕ} (hn : 1 ≤ n) (a : K) :
    Factors (X ^ n - C a : K[X]) ↔ ¬ Irreducible (X ^ n - C a : K[X]) := by
  refine ⟨not_irreducible_of_factors, fun h ↦ ?_⟩
  by_contra hc
  exact h (irreducible_of_not_factors (monic_X_pow_sub_C a (by omega))
    (by rwa [natDegree_X_pow_sub_C]) hc)

/-! ## Step 2: a prime exponent -/

/-- The product `c` of the roots of a factor of degree `d` satisfies `c ^ q = a ^ d`. -/
theorem constant_term {a : K} {q : ℕ} (hq : q ≠ 0) {g : K[X]} (hg : g.Monic)
    (hd : g ∣ X ^ q - C a) : ∃ c : K, c ^ q = a ^ g.natDegree := by
  let E := (X ^ q - C a : K[X]).SplittingField
  let j := algebraMap K E
  have hs : (g.map j).Splits := (SplittingField.splits (X ^ q - C a : K[X])).of_dvd
    (Polynomial.map_ne_zero (X_pow_sub_C_ne_zero (Nat.pos_of_ne_zero hq) a)) (Polynomial.map_dvd j hd)
  have root (α : E) (hα : α ∈ (g.map j).roots) : α ^ q = j a := by
    have h1 : (g.map j).eval α = 0 := (mem_roots'.1 hα).2
    obtain ⟨t, e⟩ := Polynomial.map_dvd j hd
    have h2 := congrArg (eval α) e
    rw [eval_mul, h1, zero_mul] at h2
    simpa [sub_eq_zero] using h2
  have hprod : (g.map j).roots.prod ^ q = j a ^ g.natDegree := by
    rw [← Multiset.map_id (g.map j).roots, ← Multiset.prod_map_pow]
    simp only [id]
    rw [Multiset.map_congr rfl root, Multiset.map_const',
      Multiset.prod_replicate, ← hs.natDegree_eq_card_roots, hg.natDegree_map]
  have hc := hs.coeff_zero_eq_prod_roots_of_monic (hg.map j)
  rw [coeff_map, hg.natDegree_map] at hc
  refine ⟨(-1) ^ g.natDegree * g.coeff 0, j.injective ?_⟩
  have : j ((-1) ^ g.natDegree * g.coeff 0) = (g.map j).roots.prod := by
    rw [map_mul, hc, ← mul_assoc, map_pow, map_neg, map_one, ← mul_pow]; simp
  rw [map_pow, this, hprod, map_pow]

theorem prime_exponent {a : K} {q : ℕ} (hq : q.Prime) (ha : ¬ ∃ b, a = b ^ q) :
    Irreducible (X ^ q - C a : K[X]) := by
  have hm : (X ^ q - C a : K[X]).Monic := monic_X_pow_sub_C a hq.ne_zero
  refine irreducible_of_not_factors hm (by rw [natDegree_X_pow_sub_C]; exact hq.pos) fun hf ↦ ?_
  obtain ⟨g', k', hg', hk', e'⟩ := hf
  obtain ⟨g, k, hg, hk, dg, dk, e⟩ := monic_pair hm e'
  have hs := congrArg natDegree e
  rw [hg.natDegree_mul hk, natDegree_X_pow_sub_C] at hs
  obtain ⟨c, hc⟩ := constant_term hq.ne_zero hg ⟨k, e⟩
  have a0 : a ≠ 0 := by rintro rfl; exact ha ⟨0, (zero_pow hq.ne_zero).symm⟩
  have c0 : c ≠ 0 := by
    rintro rfl; rw [zero_pow hq.ne_zero] at hc; exact pow_ne_zero _ a0 hc.symm
  have cop : Nat.Coprime g.natDegree q :=
    ((Nat.Prime.coprime_iff_not_dvd hq).2 fun h ↦ by
      have := Nat.le_of_dvd (by omega) h; omega).symm
  have bez := Nat.gcd_eq_gcd_ab g.natDegree q
  rw [cop] at bez
  set x := g.natDegree.gcdA q
  set y := g.natDegree.gcdB q
  refine ha ⟨c ^ x * a ^ y, ?_⟩
  calc a = a ^ ((g.natDegree : ℤ) * x + q * y) := by rw [← bez]; simp
    _ = (a ^ g.natDegree) ^ x * (a ^ q) ^ y := by
      rw [zpow_add₀ a0, zpow_mul, zpow_mul, zpow_natCast, zpow_natCast]
    _ = (c ^ x * a ^ y) ^ q := by
      rw [← hc, mul_pow, ← zpow_natCast (c ^ x), ← zpow_natCast (a ^ y), ← zpow_mul, ← zpow_mul,
        ← zpow_natCast c, ← zpow_natCast a, ← zpow_mul, ← zpow_mul, mul_comm x, mul_comm y]

end Factorisations

/-! ## Step 3: the root is not a power in the larger field -/

section Norm

variable {K L : Type*} [Field K] [Field L] [Algebra K L]

/-- Multiplication by `β` moves each vector of the basis `1, β, …, β ^ m` to the next one and the last
one to `a · 1`, so its determinant is `(-1) ^ m a`. -/
theorem det_root {a : K} {β : L} {m : ℕ} (b : Module.Basis (Fin (m + 1)) K L)
    (hb : ∀ i, b i = β ^ (i : ℕ)) (hβ : β ^ (m + 1) = algebraMap K L a) :
    LinearMap.det (LinearMap.mulLeft K β) = (-1) ^ m * a := by
  let c : Fin (m + 1) → K := fun j ↦ if j = Fin.last m then a else 1
  have move (j : Fin (m + 1)) : β * b j = c j • b (finRotate (m + 1) j) := by
    by_cases hj : j = Fin.last m
    · subst hj
      rw [finRotate_last, hb, hb, Algebra.smul_def]
      simp [c, ← hβ, pow_succ']
    · have := coe_finRotate_of_ne_last hj
      rw [hb, hb, this, pow_succ']
      simp [c, hj]
  have hM : LinearMap.toMatrix b b (LinearMap.mulLeft K β) =
      (Matrix.diagonal c).submatrix (finRotate (m + 1)).symm id := by
    ext i j
    rw [LinearMap.toMatrix_apply, LinearMap.mulLeft_apply, move, map_smul, smul_apply,
      Module.Basis.repr_self, Finsupp.single_apply, Matrix.submatrix_apply, Matrix.diagonal_apply]
    by_cases h : finRotate (m + 1) j = i
    · subst h; simp
    · have h' : (finRotate (m + 1)).symm i ≠ j := fun e ↦ h (by rw [← e]; simp)
      rw [ite_eq_right (Ne.symm h), smul_zero]; exact (ite_eq_right h').symm
  rw [← LinearMap.det_toMatrix b, hM, Matrix.det_permute, Matrix.det_diagonal, Equiv.Perm.sign_symm,
    sign_finRotate]
  simp [c]

/-- The odd case. If `β = γ ^ q`, then `a = N(γ) ^ q`. -/
theorem odd_step {a : K} {β : L} {q : ℕ} (ho : Odd q) (b : Module.Basis (Fin q) K L)
    (hb : ∀ i, b i = β ^ (i : ℕ)) (hβ : β ^ q = algebraMap K L a) (ha : ¬ ∃ x, a = x ^ q) :
    ¬ ∃ γ : L, β = γ ^ q := by
  rintro ⟨γ, hγ⟩
  obtain ⟨m, rfl⟩ : ∃ m, q = m + 1 := ⟨q - 1, by have := ho.pos; omega⟩
  have hm : Even m := by
    rcases Nat.even_or_odd m with h | h
    · exact h
    · exact absurd ho (by rw [Nat.not_odd_iff_even]; exact h.add_one)
  refine ha ⟨LinearMap.det (LinearMap.mulLeft K γ), ?_⟩
  rw [← map_pow, LinearMap.pow_mulLeft, ← hγ, det_root b hb hβ, hm.neg_one_pow, one_mul]

/-- The case `q = 2`. A square root of `β` or `-β` gives `a = -4 x ^ 4`. -/
theorem two_step {a : K} {β : L} (b : Module.Basis (Fin 2) K L)
    (hb : ∀ i, b i = β ^ (i : ℕ)) (hβ : β ^ 2 = algebraMap K L a) (ha : ¬ ∃ x, a = -4 * x ^ 4)
    {ε : K} (hε : ε ^ 2 = 1) : ¬ ∃ γ : L, algebraMap K L ε * β = γ ^ 2 := by
  rintro ⟨γ, hγ⟩
  obtain ⟨x, y, rfl⟩ : ∃ x y : K, γ = algebraMap K L x + algebraMap K L y * β := by
    refine ⟨b.repr γ 0, b.repr γ 1, ?_⟩
    conv_lhs => rw [← b.sum_repr γ, Fin.sum_univ_two, hb, hb]
    simp [Algebra.smul_def]
  have rel : (x ^ 2 + a * y ^ 2) • b 0 + (2 * x * y - ε) • b 1 = 0 := by
    rw [hb, hb]
    simp only [Algebra.smul_def, map_add, map_sub, map_mul, map_pow, map_ofNat, Fin.val_zero,
      Fin.val_one, pow_zero, pow_one]
    linear_combination -hγ - (algebraMap K L y) ^ 2 * hβ
  have ind := Fintype.linearIndependent_iff.1 b.linearIndependent
    ![x ^ 2 + a * y ^ 2, 2 * x * y - ε] (by simpa [Fin.sum_univ_two] using rel)
  have h0 : x ^ 2 + a * y ^ 2 = 0 := by simpa using ind 0
  have h1 : 2 * x * y - ε = 0 := by simpa using ind 1
  have h2 : 4 * x ^ 2 * y ^ 2 = 1 := by linear_combination (2 * x * y + ε) * h1 + hε
  exact ha ⟨x, by linear_combination 4 * x ^ 2 * h0 - a * h2⟩

end Norm

/-! ## Step 4: a power of a prime -/

section Tower

variable {K E : Type*} [Field K] [Field E] [Algebra K E]

/-- If a root of `X ^ n - a` generates a field of degree at least `n`, then `X ^ n - a` is the
irreducible polynomial of this root. -/
theorem minpoly_eq {a : K} {α : E} {n : ℕ} (hn : 1 ≤ n) (hα : α ^ n = algebraMap K E a)
    (h : n ≤ Module.finrank K K⟮α⟯) : Irreducible (X ^ n - C a : K[X]) := by
  have hm : (X ^ n - C a : K[X]).Monic := monic_X_pow_sub_C a (by omega)
  have hr : aeval α (X ^ n - C a : K[X]) = 0 := by simp [hα]
  have hi : IsIntegral K α := ⟨_, hm, by simpa [aeval_def] using hr⟩
  rw [adjoin.finrank hi] at h
  have := eq_of_monic_of_dvd_of_natDegree_le (minpoly.monic hi) hm (minpoly.dvd K α hr)
    (by rwa [natDegree_X_pow_sub_C])
  rw [this]
  exact minpoly.irreducible hi

theorem degree_of_irreducible {a : K} {α : E} {n : ℕ} (hn : 1 ≤ n)
    (hα : α ^ n = algebraMap K E a) (h : Irreducible (X ^ n - C a : K[X])) :
    IsIntegral K α ∧ minpoly K α = X ^ n - C a ∧ Module.finrank K K⟮α⟯ = n := by
  have hm : (X ^ n - C a : K[X]).Monic := monic_X_pow_sub_C a (by omega)
  have hr : aeval α (X ^ n - C a : K[X]) = 0 := by simp [hα]
  have hi : IsIntegral K α := ⟨_, hm, by simpa [aeval_def] using hr⟩
  have e := (minpoly.eq_of_irreducible_of_monic h hr hm).symm
  exact ⟨hi, e, by rw [adjoin.finrank hi, e, natDegree_X_pow_sub_C]⟩

end Tower

theorem exists_root {K : Type*} [Field K] (a : K) {n : ℕ} (hn : 1 ≤ n) :
    ∃ α : AlgebraicClosure K, α ^ n = algebraMap K (AlgebraicClosure K) a :=
  IsAlgClosed.exists_pow_nat_eq _ hn

/-- Step 4. Induction on the exponent `k`, for all fields at once. -/
theorem prime_power.{u} {q : ℕ} (hq : q.Prime) (k : ℕ) : ∀ (K : Type u) [Field K] (a : K),
    (¬ ∃ b, a = b ^ q) → (q = 2 → 1 ≤ k → ¬ ∃ b, a = -4 * b ^ 4) →
      Irreducible (X ^ q ^ (k + 1) - C a : K[X]) := by
  induction k with
  | zero => intro K _ a ha _; simpa using prime_exponent hq ha
  | succ k ih =>
    intro K _ a ha h4
    obtain ⟨α, hα⟩ := exists_root a (Nat.one_le_pow (k + 1 + 1) q hq.pos)
    set β := α ^ q ^ (k + 1) with hβα
    have hβ : β ^ q = algebraMap K _ a := by rw [hβα, ← pow_mul, ← pow_succ, hα]
    obtain ⟨hi, hmin, hfin⟩ := degree_of_irreducible hq.one_le hβ (prime_exponent hq ha)
    -- The field `L = K(β)` with the basis `1, β, …, β ^ (q - 1)`.
    let β' : K⟮β⟯ := AdjoinSimple.gen K β
    have hβ' : β' ^ q = algebraMap K K⟮β⟯ a := Subtype.ext (by simpa [β'] using hβ)
    have hdim : (adjoin.powerBasis hi).dim = q := by
      rw [adjoin.powerBasis_dim, hmin, natDegree_X_pow_sub_C]
    let b : Module.Basis (Fin q) K K⟮β⟯ := (adjoin.powerBasis hi).basis.reindex (finCongr hdim)
    have hb (i : Fin q) : b i = β' ^ (i : ℕ) := by
      simp [b, β', PowerBasis.coe_basis, adjoin.powerBasis_gen]
    -- The hypotheses hold for `β` over `L`.
    have two (h2 : q = 2) {ε : K} (hε : ε ^ 2 = 1) :
        ¬ ∃ γ : K⟮β⟯, algebraMap K K⟮β⟯ ε * β' = γ ^ 2 := by
      subst h2
      exact two_step b hb hβ' (h4 rfl (by omega)) hε
    have h1 : ¬ ∃ γ : K⟮β⟯, β' = γ ^ q := by
      rcases hq.eq_two_or_odd' with h2 | ho
      · have := two h2 (ε := 1) (by norm_num)
        rw [h2]; simpa using this
      · exact odd_step ho b hb hβ' ha
    have h2 : q = 2 → 1 ≤ k → ¬ ∃ γ : K⟮β⟯, β' = -4 * γ ^ 4 := by
      rintro h2 - ⟨γ, hγ⟩
      refine two h2 (ε := -1) (by norm_num) ⟨2 * γ ^ 2, ?_⟩
      rw [map_neg, map_one]; linear_combination -hγ
    have hirr := ih K⟮β⟯ β' h1 h2
    -- The degrees multiply.
    have hα' : α ^ q ^ (k + 1) = algebraMap K⟮β⟯ (AlgebraicClosure K) β' := by
      rw [← hβα]; rfl
    obtain ⟨-, -, hfin'⟩ := degree_of_irreducible (Nat.one_le_pow _ q hq.pos) hα' hirr
    have htower : Module.finrank K K⟮β⟯⟮α⟯ = q ^ (k + 1 + 1) := by
      rw [← Module.finrank_mul_finrank K K⟮β⟯ K⟮β⟯⟮α⟯, hfin, hfin', pow_succ' q (k + 1)]
    have heq : K⟮β⟯⟮α⟯.restrictScalars K = K⟮α⟯ := by
      rw [adjoin_simple_adjoin_simple]
      refine le_antisymm (adjoin_le_iff.2 ?_) (adjoin.mono _ _ _ (by simp))
      rintro z (rfl | rfl)
      · exact pow_mem (mem_adjoin_simple_self K α) _
      · exact mem_adjoin_simple_self K _
    refine minpoly_eq (Nat.one_le_pow _ q hq.pos) hα ?_
    rw [← heq]
    exact htower.ge

/-! ## Step 5: the general exponent -/

theorem irreducible_of {K : Type*} [Field K] {a : K} {n : ℕ} (hn : 1 ≤ n)
    (ha : ∀ q : ℕ, q.Prime → q ∣ n → ¬ ∃ b, a = b ^ q) (h4 : 4 ∣ n → ¬ ∃ b, a = -4 * b ^ 4) :
    Irreducible (X ^ n - C a : K[X]) := by
  obtain ⟨α, hα⟩ := exists_root a hn
  have hint : IsIntegral K α := Algebra.IsIntegral.isIntegral α
  have : FiniteDimensional K K⟮α⟯ := adjoin.finiteDimensional hint
  refine minpoly_eq hn hα (Nat.le_of_dvd Module.finrank_pos ?_)
  refine (Nat.dvd_iff_prime_pow_dvd_dvd _ _).2 fun q k hq hk ↦ ?_
  rcases k with _ | k
  · simp
  obtain ⟨m, rfl⟩ := hk
  have hirr : Irreducible (X ^ q ^ (k + 1) - C a : K[X]) := by
    refine prime_power hq k K a (ha q hq ((dvd_pow_self q k.succ_ne_zero).mul_right m)) ?_
    rintro rfl hk
    refine h4 (Dvd.dvd.mul_right ?_ m)
    exact pow_dvd_pow 2 (by omega : 2 ≤ k + 1)
  have hroot : (α ^ m) ^ q ^ (k + 1) = algebraMap K _ a := by rw [← pow_mul, mul_comm m, hα]
  obtain ⟨-, -, hfin⟩ := degree_of_irreducible (Nat.one_le_pow _ q hq.pos) hroot hirr
  rw [← hfin]
  exact finrank_dvd_of_le_right (adjoin_simple_le_iff.2 (pow_mem (mem_adjoin_simple_self K α) m))

theorem capelli_iff {K : Type*} [Field K] (a : K) {n : ℕ} (hn : 1 ≤ n) :
    Irreducible (X ^ n - C a : K[X]) ↔
      (∀ q : ℕ, q.Prime → q ∣ n → ¬ ∃ b, a = b ^ q) ∧ (4 ∣ n → ¬ ∃ b, a = -4 * b ^ 4) := by
  refine ⟨fun h ↦ ⟨?_, ?_⟩, fun h ↦ irreducible_of hn h.1 h.2⟩
  · rintro q hq hd ⟨b, hb⟩
    exact not_irreducible_of_factors (factors_of_power hn hq hd hb) h
  · rintro hd ⟨b, hb⟩
    exact not_irreducible_of_factors (factors_of_four hn hd hb) h

/-! ## Step 6: rational numbers -/

/-- If `2 ^ m` is a `q`th power of a rational number, then `q` divides the exponent `m`. -/
theorem dvd_exponent {b : ℚ} {m q : ℕ} (h : (2 : ℚ) ^ m = b ^ q) : q ∣ m := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hv := congrArg (padicValRat 2) h
  rw [padicValRat.pow, padicValRat.pow] at hv
  have h2 : padicValRat 2 (2 : ℚ) = 1 := by
    simpa using padicValRat.self (p := 2) one_lt_two
  rw [h2, mul_one] at hv
  exact Int.natCast_dvd_natCast.1 ⟨_, hv⟩

/-- ring.factoring.capelli.proof. The criterion for every field, every element and every exponent
`n ≥ 1`, and the example `X ^ n + 4`. -/
theorem capelli.{u} :
    (∀ (K : Type u) [Field K] (a : K) (n : ℕ), 1 ≤ n →
      (Irreducible (X ^ n - C a : K[X]) ↔
        (∀ q : ℕ, q.Prime → q ∣ n → ¬ ∃ b, a = b ^ q) ∧ (4 ∣ n → ¬ ∃ b, a = -4 * b ^ 4))) ∧
    ∀ n : ℕ, 1 ≤ n → (Irreducible (X ^ n + 4 : ℚ[X]) ↔ ¬ 4 ∣ n) := by
  refine ⟨fun K _ a n hn ↦ capelli_iff a hn, fun n hn ↦ ?_⟩
  have e : (X ^ n + 4 : ℚ[X]) = X ^ n - C (-4) := by rw [C_neg, sub_neg_eq_add]; rfl
  rw [e, capelli_iff (-4 : ℚ) hn]
  constructor
  · exact fun h hd ↦ h.2 hd ⟨1, by norm_num⟩
  · refine fun hd ↦ ⟨?_, fun h ↦ absurd h hd⟩
    rintro q hq - ⟨b, hb⟩
    rcases hq.eq_two_or_odd' with rfl | ho
    · nlinarith [sq_nonneg b]
    · have h : (2 : ℚ) ^ 2 = (-b) ^ q := by rw [ho.neg_pow, ← hb]; norm_num
      have h2 := (Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).1 (dvd_exponent h)
      subst h2; exact absurd ho (by decide)

/-! ## The constants `64` and `-64` -/

theorem prime_dvd_six {q : ℕ} (hq : q.Prime) (h : q ∣ 6) : q = 2 ∨ q = 3 := by
  rcases (Nat.Prime.dvd_mul hq (m := 2) (n := 3)).1 h with h | h
  · exact .inl ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).1 h)
  · exact .inr ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_three).1 h)

/-- x.ring.factoring.sixty-four.solution. The exponents for which `X ^ n - 64` and `X ^ n + 64` factor
over the rational numbers, and the factors for `X ^ 4 + 64` and `X ^ 3 + 64`. -/
theorem sixty_four :
    (∀ n : ℕ, 1 ≤ n → (Factors (X ^ n - 64 : ℚ[X]) ↔ 2 ∣ n ∨ 3 ∣ n)) ∧
    (∀ n : ℕ, 1 ≤ n → (Factors (X ^ n + 64 : ℚ[X]) ↔ 3 ∣ n ∨ 4 ∣ n)) ∧
    (X ^ 4 + 64 : ℚ[X]) = (X ^ 2 - 4 * X + 8) * (X ^ 2 + 4 * X + 8) ∧
    (X ^ 3 + 64 : ℚ[X]) = (X + 4) * (X ^ 2 - 4 * X + 16) := by
  refine ⟨fun n hn ↦ ?_, fun n hn ↦ ?_, ?_, by ring⟩
  · have e : (X ^ n - 64 : ℚ[X]) = X ^ n - C 64 := rfl
    rw [e, factors_iff_not_irreducible hn, capelli_iff _ hn, not_iff_comm, not_or]
    constructor
    · rintro ⟨h2, h3⟩
      refine ⟨?_, ?_⟩
      · rintro q hq hd ⟨b, hb⟩
        rcases prime_dvd_six hq (dvd_exponent (m := 6) (b := b) (by rw [← hb]; norm_num)) with
          rfl | rfl
        exacts [h2 hd, h3 hd]
      · rintro - ⟨b, hb⟩
        have : 0 ≤ b ^ 4 := by positivity
        linarith
    · exact fun h ↦ ⟨fun hd ↦ h.1 2 Nat.prime_two hd ⟨8, by norm_num⟩,
        fun hd ↦ h.1 3 Nat.prime_three hd ⟨4, by norm_num⟩⟩
  · have e : (X ^ n + 64 : ℚ[X]) = X ^ n - C (-64) := by rw [C_neg, sub_neg_eq_add]; rfl
    rw [e, factors_iff_not_irreducible hn, capelli_iff _ hn, not_iff_comm, not_or]
    constructor
    · rintro ⟨h3, h4⟩
      refine ⟨?_, fun h ↦ absurd h h4⟩
      rintro q hq hd ⟨b, hb⟩
      rcases hq.eq_two_or_odd' with rfl | ho
      · nlinarith [sq_nonneg b]
      · have h : (2 : ℚ) ^ 6 = (-b) ^ q := by rw [ho.neg_pow, ← hb]; norm_num
        rcases prime_dvd_six hq (dvd_exponent h) with rfl | rfl
        · exact absurd ho (by decide)
        · exact h3 hd
    · exact fun h ↦ ⟨fun hd ↦ h.1 3 Nat.prime_three hd ⟨-4, by norm_num⟩,
        fun hd ↦ h.2 hd ⟨2, by norm_num⟩⟩
  · have h := identity_b (2 : ℚ)
    have e1 : (C (4 * 2 ^ 4) : ℚ[X]) = 64 := by norm_num; rfl
    have e2 : (C (2 * 2) : ℚ[X]) = 4 := by norm_num; rfl
    have e3 : (C (2 * 2 ^ 2) : ℚ[X]) = 8 := by norm_num; rfl
    rwa [e1, e2, e3] at h

end Arche.Lessons.Next.N1Factoring.Capelli
