import Arche.Lessons.Next.N1Factoring.Quartic
import Mathlib.FieldTheory.SplittingField.Construction
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.LinearAlgebra.Determinant
import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.Tactic

/-!
# When does a power minus a constant factor?

One induction on `n`, for all fields at once, takes out one prime at a time, the odd primes first. The
determinant of a multiplication, or for `q = 2` a comparison of coefficients, brings the conditions on
the root `β` back to the smaller field.
-/

namespace Arche.Lessons.Next.N1Factoring.Capelli

open Polynomial Quartic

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

/-! ## Step 3: an odd prime -/

/-- The conditions (a) and (b) for `X ^ n - a` over `K`. -/
def Conditions {K : Type*} [Field K] (a : K) (n : ℕ) : Prop :=
  (∀ q : ℕ, q.Prime → q ∣ n → ¬ ∃ b, a = b ^ q) ∧ (4 ∣ n → ¬ ∃ b, a = -4 * b ^ 4)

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

/-- An odd prime `q` is taken out of `n = q n'`: `β` satisfies both conditions for `n'` over `L`. Here `N(γ)`
is the determinant of the multiplication by `γ`. -/
theorem odd_step {a : K} {β : L} {q n' : ℕ} (ho : Odd q) (b : Module.Basis (Fin q) K L)
    (hb : ∀ i, b i = β ^ (i : ℕ)) (hβ : β ^ q = algebraMap K L a) (ha : Conditions a (q * n')) :
    Conditions β n' := by
  obtain ⟨t, ht⟩ := ho
  let N (γ : L) : K := LinearMap.det (LinearMap.mulLeft K γ)
  have Nmul (γ δ : L) : N (γ * δ) = N γ * N δ := by
    simp only [N, LinearMap.mulLeft_mul, LinearMap.det_comp]
  have Npow (γ : L) (r : ℕ) : N (γ ^ r) = N γ ^ r := by
    simp only [N, ← LinearMap.pow_mulLeft, map_pow]
  have Nconst (c : K) : N (algebraMap K L c) = c ^ q := by
    have e : LinearMap.mulLeft K (algebraMap K L c) = c • LinearMap.id := by
      ext z; simp [Algebra.smul_def]
    simp only [N]
    rw [e, LinearMap.det_smul, LinearMap.det_id, mul_one, Module.finrank_eq_card_basis b,
      Fintype.card_fin]
  have Nβ : N β = a := by
    subst ht
    simp only [N]
    rw [det_root b hb hβ, Even.neg_one_pow (by simp), one_mul]
  refine ⟨?_, ?_⟩
  · rintro r hr hd ⟨γ, hγ⟩
    exact ha.1 r hr (hd.mul_left q) ⟨N γ, by rw [← Npow, ← hγ, Nβ]⟩
  · rintro hd ⟨γ, hγ⟩
    refine ha.2 (hd.mul_left q) ⟨2 ^ t * N γ, ?_⟩
    have e : a = (-4) ^ q * N γ ^ 4 := by
      rw [← Nβ, hγ, ← Npow, ← Nconst, ← Nmul, map_neg, map_ofNat]
    have e4 : (-4 : K) ^ q = -4 * (2 ^ t) ^ 4 := by
      have h16 : ((2 : K) ^ t) ^ 4 = ((-4) ^ 2) ^ t := by rw [← pow_mul, mul_comm t, pow_mul]; norm_num
      rw [ht, pow_succ, pow_mul, h16, mul_comm]
    rw [e, e4]; ring

/-! ## Step 4: a square root -/

/-- A square root of `β` or `-β` gives `a = -4 x ^ 4`. -/
theorem no_square {a : K} {β : L} (b : Module.Basis (Fin 2) K L)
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

/-- For a power `2 n'` of `2` with `n' ≥ 2`, `β` satisfies both conditions for `n'` over `L`. -/
theorem two_step {a : K} {β : L} {n' k : ℕ} (hk : n' = 2 ^ k) (h2 : 2 ≤ n')
    (b : Module.Basis (Fin 2) K L) (hb : ∀ i, b i = β ^ (i : ℕ)) (hβ : β ^ 2 = algebraMap K L a)
    (ha : Conditions a (2 * n')) : Conditions β n' := by
  have h4 : 4 ∣ 2 * n' := by
    obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := Nat.exists_eq_succ_of_ne_zero (by rintro rfl; omega)
    exact ⟨2 ^ j, by rw [hk, pow_succ]; ring⟩
  have two {ε : K} (hε : ε ^ 2 = 1) := no_square b hb hβ (ha.2 h4) hε
  refine ⟨?_, ?_⟩
  · rintro r hr hd ⟨γ, hγ⟩
    have : r = 2 := (Nat.prime_dvd_prime_iff_eq hr Nat.prime_two).1 (hr.dvd_of_dvd_pow (hk ▸ hd))
    subst this
    exact two (ε := 1) (by norm_num) ⟨γ, by rw [map_one, one_mul, hγ]⟩
  · rintro - ⟨γ, hγ⟩
    refine two (ε := -1) (by norm_num) ⟨2 * γ ^ 2, ?_⟩
    rw [map_neg, map_one]; linear_combination -hγ

end Norm

/-! ## Step 5: the table of the powers `β ^ j α ^ r` -/

/-- If `X ^ n' - β` is irreducible over `L`, its root `α` is a root of no polynomial over `K` of
degree less than `q n'`, except `0`. -/
theorem table {K L E : Type*} [Field K] [Field L] [Field E] [Algebra K L] [Algebra L E] [Algebra K E]
    [IsScalarTower K L E] {q n' : ℕ} (hn : 1 ≤ n') {β : L} (b : Module.Basis (Fin q) K L)
    (hb : ∀ i, b i = β ^ (i : ℕ)) (hi : Irreducible (X ^ n' - C β : L[X])) {α : E}
    (hα : α ^ n' = algebraMap L E β) {p : K[X]} (hp : aeval α p = 0)
    (hd : p.natDegree < q * n') : p = 0 := by
  -- the brackets
  let B (r : Fin n') : L := ∑ j : Fin q, p.coeff (r + n' * j) • b j
  let P : L[X] := ∑ r : Fin n', C (B r) * X ^ (r : ℕ)
  have hP : aeval α P = 0 := by
    rw [aeval_eq_sum_range' hd, Finset.sum_range, ← finProdFinEquiv.sum_comp,
      Fintype.sum_prod_type_right] at hp
    rw [← hp]
    simp only [P, B, map_sum, map_mul, aeval_C, aeval_X, map_pow]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [hb, Algebra.smul_def, map_mul, map_pow, ← hα, ← IsScalarTower.algebraMap_apply,
      Algebra.smul_def, finProdFinEquiv_apply_val, pow_add, pow_mul]
    ring
  -- `α` is a root of the irreducible polynomial `X ^ n' - β`, and `P` has a smaller degree
  have hm : (X ^ n' - C β : L[X]).Monic := monic_X_pow_sub_C β (by omega)
  have hP0 : P = 0 := by
    have e := minpoly.eq_of_irreducible_of_monic hi (x := α) (by simp [hα]) hm
    refine eq_zero_of_dvd_of_degree_lt (e ▸ minpoly.dvd L α hP) ?_
    rw [degree_X_pow_sub_C (by omega)]
    exact degree_sum_fin_lt _
  have hB (r : Fin n') : B r = 0 := by
    have h := congrArg (fun f : L[X] ↦ f.coeff r) hP0
    simpa [P, finsetSum_coeff, coeff_C_mul, coeff_X_pow, Fin.val_inj] using h
  ext i
  rw [coeff_zero]
  rcases lt_or_ge i (q * n') with h | h
  · have hc := Fintype.linearIndependent_iff.1 b.linearIndependent _ (hB ⟨i % n', Nat.mod_lt _ hn⟩)
      ⟨i / n', (Nat.div_lt_iff_lt_mul hn).2 h⟩
    simpa [Nat.mod_add_div] using hc
  · exact coeff_eq_zero_of_natDegree_lt (hd.trans_le h)

/-- If `X ^ n' - β` is irreducible over `L`, then `X ^ (q n') - a` is irreducible over `K`. -/
theorem lift_irreducible {K L : Type*} [Field K] [Field L] [Algebra K L] {a : K} {β : L} {q n' : ℕ}
    (hq : 1 ≤ q) (hn : 1 ≤ n') (b : Module.Basis (Fin q) K L) (hb : ∀ i, b i = β ^ (i : ℕ))
    (hβ : β ^ q = algebraMap K L a) (hi : Irreducible (X ^ n' - C β : L[X])) :
    Irreducible (X ^ (q * n') - C a : K[X]) := by
  have hqn : 0 < q * n' := Nat.mul_pos hq hn
  -- a root `α` in a larger field
  have : Fact (Irreducible (X ^ n' - C β : L[X])) := ⟨hi⟩
  let α := AdjoinRoot.root (X ^ n' - C β : L[X])
  have hα : α ^ n' = algebraMap L _ β := by
    have h := AdjoinRoot.eval₂_root (X ^ n' - C β : L[X])
    rw [eval₂_sub, eval₂_X_pow, eval₂_C, sub_eq_zero] at h
    exact h
  have hαa : α ^ (q * n') = algebraMap K _ a := by
    rw [mul_comm, pow_mul, hα, ← map_pow, hβ, ← IsScalarTower.algebraMap_apply]
  refine irreducible_of_not_factors (monic_X_pow_sub_C a hqn.ne')
    (by rwa [natDegree_X_pow_sub_C]) ?_
  rintro ⟨g, h, hg, hh, e⟩
  have hs := congrArg natDegree e
  rw [natDegree_mul (ne_zero_of_natDegree_gt hg) (ne_zero_of_natDegree_gt hh),
    natDegree_X_pow_sub_C] at hs
  have h0 : aeval α g * aeval α h = 0 := by rw [← map_mul, ← e]; simp [hαa]
  rcases mul_eq_zero.1 h0 with h1 | h1
  · exact ne_zero_of_natDegree_gt hg (table hn b hb hi hα h1 (by omega))
  · exact ne_zero_of_natDegree_gt hh (table hn b hb hi hα h1 (by omega))

/-! ## Step 6: the induction on `n` -/

/-- The end of Step 2: `L = K[X]/(X ^ q - a)` is a field with the basis `1, β, …, β ^ (q - 1)`. -/
theorem quotient_basis {K : Type*} [Field K] {a : K} {q : ℕ} (hq : q ≠ 0) :
    AdjoinRoot.root (X ^ q - C a : K[X]) ^ q = algebraMap K _ a ∧
    ∃ b : Module.Basis (Fin q) K (AdjoinRoot (X ^ q - C a : K[X])),
      ∀ i, b i = AdjoinRoot.root (X ^ q - C a : K[X]) ^ (i : ℕ) := by
  constructor
  · have h := AdjoinRoot.eval₂_root (X ^ q - C a : K[X])
    rw [eval₂_sub, eval₂_X_pow, eval₂_C, sub_eq_zero] at h
    exact h
  · let P := AdjoinRoot.powerBasis' (monic_X_pow_sub_C a hq)
    have hd : P.dim = q := natDegree_X_pow_sub_C (a := a)
    refine ⟨P.basis.reindex (finCongr hd), fun i ↦ ?_⟩
    rw [Module.Basis.reindex_apply, PowerBasis.basis_eq_pow]
    rfl

/-- Induction on `n`, for all fields at once: one prime at a time, the odd ones first. -/
theorem irreducible_of.{u} (n : ℕ) : ∀ (K : Type u) [Field K] (a : K), 1 ≤ n → Conditions a n →
    Irreducible (X ^ n - C a : K[X]) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro K _ a hn ha
    rcases eq_or_ne n 1 with rfl | h1
    · rw [pow_one]; exact irreducible_X_sub_C a
    by_cases hp : n.Prime
    · exact prime_exponent hp (ha.1 n hp dvd_rfl)
    -- the prime `q`
    obtain ⟨q, hq, ⟨n', rfl⟩, hcase⟩ : ∃ q : ℕ, q.Prime ∧ q ∣ n ∧
        (Odd q ∨ q = 2 ∧ ∃ k, n = 2 ^ k) := by
      by_cases ho : ∃ q : ℕ, q.Prime ∧ q ∣ n ∧ Odd q
      · obtain ⟨q, hq, hd, ho⟩ := ho; exact ⟨q, hq, hd, .inl ho⟩
      · have all {d : ℕ} (hd : d.Prime) (hdn : d ∣ n) : d = 2 :=
          hd.eq_two_or_odd'.resolve_right fun h ↦ ho ⟨d, hd, hdn, h⟩
        obtain ⟨d, hd, hdn⟩ := Nat.exists_prime_and_dvd h1
        exact ⟨2, Nat.prime_two, all hd hdn ▸ hdn, .inr ⟨rfl, _,
          Nat.eq_prime_pow_of_unique_prime_dvd (by omega) all⟩⟩
    have hn' : 2 ≤ n' := by
      rcases n' with _ | _ | n'
      · omega
      · exact absurd (by simpa using hq) hp
      · omega
    have : Fact (Irreducible (X ^ q - C a : K[X])) :=
      ⟨prime_exponent hq (ha.1 q hq (dvd_mul_right q n'))⟩
    obtain ⟨hβ, b, hb⟩ := quotient_basis (a := a) hq.ne_zero
    refine lift_irreducible hq.one_le (by omega) b hb hβ
      (ih n' (by nlinarith [hq.two_le]) _ _ (by omega) ?_)
    rcases hcase with ho | ⟨rfl, k, hk⟩
    · exact odd_step ho b hb hβ ha
    · obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := Nat.exists_eq_succ_of_ne_zero (by rintro rfl; omega)
      exact two_step (k := j) (by rw [pow_succ] at hk; omega) hn' b hb hβ ha

theorem capelli_iff {K : Type*} [Field K] (a : K) {n : ℕ} (hn : 1 ≤ n) :
    Irreducible (X ^ n - C a : K[X]) ↔
      (∀ q : ℕ, q.Prime → q ∣ n → ¬ ∃ b, a = b ^ q) ∧ (4 ∣ n → ¬ ∃ b, a = -4 * b ^ 4) := by
  refine ⟨fun h ↦ ⟨?_, ?_⟩, irreducible_of n K a hn⟩
  · rintro q hq hd ⟨b, hb⟩
    exact not_irreducible_of_factors (factors_of_power hn hq hd hb) h
  · rintro hd ⟨b, hb⟩
    exact not_irreducible_of_factors (factors_of_four hn hd hb) h

/-! ## Step 7: rational numbers -/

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
