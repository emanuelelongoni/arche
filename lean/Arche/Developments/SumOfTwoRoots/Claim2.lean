import Arche.Lessons.First.W7Extensions.FiniteDomain
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic

set_option autoImplicit false

namespace Arche.Developments.SumOfTwoRoots.Claim2

/-!
Certificate for the claim `m2` of `dev.fld.extensions.algebraic-elements.sum-of-two-roots`, stated
in the section "No room to be independent". The proof is the one of the reading: high powers fold
back, a ring of finite dimension inside a field is a field, and `mn + 1` powers have no room to be
independent.
-/

open Polynomial Module IntermediateField
open Arche.Lessons.First.W7Extensions

variable {K L : Type*} [Field K] [Field L] [Algebra K L]

/-- The products `a ^ i * b ^ j` with `i < m` and `j < n`. -/
def products (m n : ℕ) (a b : L) : Fin m × Fin n → L := fun p => a ^ p.1.val * b ^ p.2.val

/-- Folding back: if `a` is a root of a polynomial of degree at least 1, every power of `a` is a
combination of the powers below this degree. -/
theorem fold {a : L} {f : K[X]} (hf : 1 ≤ f.natDegree) (ha : aeval a f = 0) (k : ℕ) :
    a ^ k ∈ Submodule.span K (Set.range fun i : Fin f.natDegree => a ^ i.val) := by
  have f0 : f ≠ 0 := ne_zero_of_natDegree_gt hf
  -- the remainder of `X ^ k` after division by `f` has the same value at `a`
  have value : a ^ k = aeval a (X ^ k % f) := by
    have h := congrArg (aeval a) (EuclideanDomain.div_add_mod (X ^ k : K[X]) f)
    rw [map_add, map_mul, ha, zero_mul, zero_add] at h
    simpa using h.symm
  have deg : (X ^ k % f).natDegree < f.natDegree := natDegree_mod_lt _ (by omega)
  rw [value, aeval_eq_sum_range' deg]
  exact sum_mem fun i hi => Submodule.smul_mem _ _
    (Submodule.subset_span ⟨⟨i, Finset.mem_range.mp hi⟩, rfl⟩)

/-- The values of the polynomials in two variables at `(a, b)` are the combinations of the
products. -/
theorem values {a b : L} {f g : K[X]} (hf : 1 ≤ f.natDegree) (hg : 1 ≤ g.natDegree)
    (ha : aeval a f = 0) (hb : aeval b g = 0) :
    Subalgebra.toSubmodule (MvPolynomial.aeval (R := K) ![a, b]).range =
      Submodule.span K (Set.range (products f.natDegree g.natDegree a b)) := by
  apply le_antisymm
  · rintro _ ⟨p, rfl⟩
    change MvPolynomial.aeval ![a, b] p ∈ _
    induction p using MvPolynomial.induction_on' with
    | add p q hp hq => rw [map_add]; exact add_mem hp hq
    | monomial s c =>
      have h := Submodule.mul_mem_mul (fold hf ha (s 0)) (fold hg hb (s 1))
      rw [Submodule.span_mul_span] at h
      rw [MvPolynomial.aeval_monomial, Finsupp.prod_fintype _ _ (by simp), Fin.prod_univ_two,
        ← Algebra.smul_def]
      refine Submodule.smul_mem _ _ (Submodule.span_mono ?_ h)
      rintro _ ⟨_, ⟨i, rfl⟩, _, ⟨j, rfl⟩, rfl⟩
      exact ⟨(i, j), rfl⟩
  · rw [Submodule.span_le]
    rintro _ ⟨p, rfl⟩
    exact ⟨MvPolynomial.X 0 ^ p.1.val * MvPolynomial.X 1 ^ p.2.val, by simp [products]⟩

/-- No room: in a space of finite dimension the powers of an element are dependent, and this gives
an equation whose degree is at most the dimension. -/
theorem room (F : IntermediateField K L) [FiniteDimensional K F] {c : L} (hc : c ∈ F) :
    ∃ p : K[X], p ≠ 0 ∧ p.natDegree ≤ finrank K F ∧ aeval c p = 0 := by
  obtain ⟨d, hd, i, hi⟩ :=
    Fintype.not_linearIndependent_iff.mp (FiniteDomain.powers_dependent (K := K) (⟨c, hc⟩ : F))
  refine ⟨∑ j, C (d j) * X ^ (j : ℕ), fun h => hi ?_, ?_, ?_⟩
  · have := congrArg (fun p : K[X] => p.coeff (i : ℕ)) h
    simpa [coeff_C_mul, coeff_X_pow, Fin.val_inj] using this
  · exact natDegree_sum_le_of_forall_le _ _ fun j _ =>
      (natDegree_C_mul_X_pow_le _ _).trans (Nat.lt_succ_iff.mp j.2)
  · have := congrArg (Subtype.val : F → L) hd
    simpa [map_sum, Algebra.smul_def] using this

/-- The claim `m2`. Here `K⟮a, b⟯` is the smallest field that contains `K`, `a` and `b`. -/
theorem certificate {K L : Type*} [Field K] [Field L] [Algebra K L] (a b : L) (f g : K[X])
    (m n : ℕ) (hm : f.natDegree = m) (hn : g.natDegree = n) (m1 : 1 ≤ m) (n1 : 1 ≤ n)
    (ha : aeval a f = 0) (hb : aeval b g = 0) :
    -- the values of the polynomials in two variables are the combinations of the products
    (∀ c : L, (∃ p : MvPolynomial (Fin 2) K, MvPolynomial.aeval ![a, b] p = c) ↔
      c ∈ Submodule.span K (Set.range fun p : Fin m × Fin n => a ^ p.1.val * b ^ p.2.val)) ∧
    -- they are the elements of the field `K(a, b)`
    (∀ c : L, (∃ p : MvPolynomial (Fin 2) K, MvPolynomial.aeval ![a, b] p = c) ↔ c ∈ K⟮a, b⟯) ∧
    -- and this is the smallest field that contains `K`, `a` and `b`
    IsLeast {F : IntermediateField K L | a ∈ F ∧ b ∈ F} K⟮a, b⟯ ∧
    -- its dimension is at most `mn`
    FiniteDimensional K K⟮a, b⟯ ∧ finrank K K⟮a, b⟯ ≤ m * n ∧
    -- and each of its elements is a root of a nonzero polynomial of degree at most `mn`
    ∀ c ∈ K⟮a, b⟯, ∃ p : K[X], p ≠ 0 ∧ p.natDegree ≤ m * n ∧ aeval c p = 0 := by
  subst hm hn
  let A : Subalgebra K L := (MvPolynomial.aeval (R := K) ![a, b]).range
  have span : Subalgebra.toSubmodule A =
      Submodule.span K (Set.range (products f.natDegree g.natDegree a b)) := values m1 n1 ha hb
  have le : finrank K A ≤ f.natDegree * g.natDegree := by
    change finrank K (Subalgebra.toSubmodule A) ≤ _
    rw [span]
    exact (finrank_range_le_card (R := K) (products f.natDegree g.natDegree a b)).trans_eq
      (by simp)
  have fin : FiniteDimensional K A := by
    change FiniteDimensional K (Subalgebra.toSubmodule A)
    rw [span]
    exact FiniteDimensional.span_of_finite K (Set.finite_range _)
  -- a ring of finite dimension without zero divisors is a field
  have field : IsField A := FiniteDomain.proof_by_multiplication (K := K)
    (algebraMap K A).injective fun _ _ => mul_eq_zero.mp
  have least : IsLeast {F : IntermediateField K L | a ∈ F ∧ b ∈ F} K⟮a, b⟯ :=
    ⟨⟨subset_adjoin K _ (by simp), subset_adjoin K _ (by simp)⟩, fun F hF => adjoin_le_iff.mpr (by
      rintro x (rfl | rfl)
      exacts [hF.1, hF.2])⟩
  have same : A = K⟮a, b⟯.toSubalgebra := by
    apply le_antisymm
    · rintro _ ⟨p, rfl⟩
      change MvPolynomial.aeval ![a, b] p ∈ K⟮a, b⟯
      rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq']
      refine sum_mem fun s _ => mul_mem (IntermediateField.algebraMap_mem _ _)
        (prod_mem fun i _ => pow_mem ?_ _)
      fin_cases i
      exacts [least.1.1, least.1.2]
    · have h : K⟮a, b⟯ ≤ A.toIntermediateField' field :=
        least.2 ⟨⟨MvPolynomial.X 0, by simp⟩, ⟨MvPolynomial.X 1, by simp⟩⟩
      exact h
  have mem (c : L) : c ∈ A ↔ c ∈ K⟮a, b⟯ := by rw [same]; rfl
  have fin' : FiniteDimensional K K⟮a, b⟯ := by
    change FiniteDimensional K K⟮a, b⟯.toSubalgebra
    rwa [← same]
  have le' : finrank K K⟮a, b⟯ ≤ f.natDegree * g.natDegree := by
    change finrank K K⟮a, b⟯.toSubalgebra ≤ _
    rwa [← same]
  refine ⟨fun c => ?_, mem, least, fin', le', fun c hc => ?_⟩
  · change c ∈ Subalgebra.toSubmodule A ↔ _
    rw [span]
    rfl
  · obtain ⟨p, p0, dp, hp⟩ := room K⟮a, b⟯ hc
    exact ⟨p, p0, dp.trans le', hp⟩

end Arche.Developments.SumOfTwoRoots.Claim2
