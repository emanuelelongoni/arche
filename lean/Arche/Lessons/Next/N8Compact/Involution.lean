import Arche.Lessons.Next.N8Compact.ComplexVote
import Arche.Lessons.TruthInStructures.Ax

/-!
# A polynomial map that undoes itself has a fixed point

Certificate for `x.logic.compact.involution.solution`. The argument is written for a map that gives the
identity when it is applied `q` times, for a prime `q`, as in the remark; the problem is the case `q = 2`.
`Ax.runMap f` is the map `K^n → K^n` with the polynomials `f i` as components, and `Ax.monomials n d` is
the finite set of the exponents of the monomials of degree at most `d`.
-/

namespace Arche.Lessons.Next.N8Compact.Involution

open FirstOrder FirstOrder.Language FirstOrder.Ring MvPolynomial Function
open Arche.Lessons.TruthInStructures.Ax (monomials runMap bounded)

noncomputable section

variable {n : ℕ}

/-! ### Step 1: one sentence -/

/-- The names of the coefficients of a map whose components have degree at most `d`. There are finitely
many, and their number depends only on `n` and `d`. -/
abbrev Coeff (n d : ℕ) : Type := Fin n × monomials n d

/-- The letters: the coefficients, and `x_1, …, x_n`. -/
abbrev Letter (n d : ℕ) : Type := Coeff n d ⊕ Fin n

/-- The components of the map with general coefficients, applied to the elements `y`. -/
def general (d : ℕ) (y : Fin n → FreeCommRing (Letter n d)) (i : Fin n) : FreeCommRing (Letter n d) :=
  ∑ m : monomials n d, FreeCommRing.of (.inl (i, m)) * ∏ j, y j ^ (m.1 j)

/-- The expressions for `f(f(⋯ f(x)))`, with `f` applied `k` times. -/
def times (n d : ℕ) : ℕ → Fin n → FreeCommRing (Letter n d)
  | 0 => fun i => .of (.inr i)
  | k + 1 => general d (times n d k)

/-- The formula "`f` applied `k` times takes `x` to `x`". -/
def returns (n d k : ℕ) : Language.ring.Formula (Letter n d) :=
  Formula.iInf fun i : Fin n => (termOfFreeCommRing (times n d k i)).equal (Term.var (.inr i))

/-- For all coefficients: if `f` applied `q` times takes each `x` to `x`, then `f(x) = x` for some
`x`. -/
def assertion (n d q : ℕ) : Language.ring.Sentence :=
  Formula.iAlls (Coeff n d) <| Formula.relabel (Sum.inr : Coeff n d → Empty ⊕ Coeff n d) <|
    (Formula.iAlls (Fin n) (returns n d q)).imp (Formula.iExs (Fin n) (returns n d 1))

section Meaning

variable {K : Type*} [Field K]

/-- The map with the coefficients `c`. -/
def withCoeff {d : ℕ} (c : Coeff n d → K) (i : Fin n) : MvPolynomial (Fin n) K :=
  ∑ m : monomials n d, monomial m.1 (c (i, m))

theorem run_withCoeff {d : ℕ} (c : Coeff n d → K) (x : Fin n → K) (i : Fin n) :
    runMap (withCoeff c) x i = ∑ m : monomials n d, c (i, m) * ∏ j, x j ^ (m.1 j) := by
  simp only [runMap, withCoeff, map_sum, eval_monomial]
  exact Finset.sum_congr rfl fun m _ => by rw [Finsupp.prod_fintype _ _ fun _ => pow_zero _]

/-- Every polynomial map of degree at most `d` is given by its coefficients. -/
theorem exists_coeff {d : ℕ} (f : Fin n → MvPolynomial (Fin n) K) (hf : ∀ i, (f i).totalDegree ≤ d) :
    ∃ c : Coeff n d → K, withCoeff c = f := by
  refine ⟨fun a => (f a.1).coeff a.2, funext fun i => ?_⟩
  rw [withCoeff, Finset.sum_coe_sort (monomials n d) fun m => monomial m ((f i).coeff m)]
  conv_rhs => rw [(f i).as_sum]
  exact (Finset.sum_subset ((bounded (f i) d).2 (hf i)) fun m _ hm => by
    rw [notMem_support_iff.1 hm, monomial_zero]).symm

theorem degree_withCoeff {d : ℕ} (c : Coeff n d → K) (i : Fin n) :
    (withCoeff c i).totalDegree ≤ d := by
  refine totalDegree_finsetSum_le fun m _ => (totalDegree_monomial_le _ _).trans ?_
  exact (Set.Finite.mem_toFinset _).1 m.2

theorem lift_times {d : ℕ} (c : Coeff n d → K) (x : Fin n → K) (k : ℕ) :
    (fun i => FreeCommRing.lift (Sum.elim c x) (times n d k i)) = (runMap (withCoeff c))^[k] x := by
  induction k with
  | zero => exact funext fun i => FreeCommRing.lift_of _ _
  | succ k ih =>
    rw [iterate_succ_apply', ← ih]
    funext i
    rw [run_withCoeff]
    simp [times, general]

variable [CompatibleRing K]

theorem true_returns {d k : ℕ} (c : Coeff n d → K) (x : Fin n → K) :
    (returns n d k).Realize (Sum.elim c x) ↔ (runMap (withCoeff c))^[k] x = x := by
  rw [← lift_times, returns, Formula.realize_iInf, funext_iff]
  refine forall_congr' fun i => ?_
  rw [Formula.realize_equal, realize_termOfFreeCommRing]
  rfl

/-- What the sentence says. -/
theorem meaning (n d q : ℕ) : K ⊨ assertion n d q ↔ ∀ f : Fin n → MvPolynomial (Fin n) K,
    (∀ i, (f i).totalDegree ≤ d) → (∀ x, (runMap f)^[q] x = x) → ∃ x, runMap f x = x := by
  have h : K ⊨ assertion n d q ↔ ∀ c : Coeff n d → K,
      (∀ x, (runMap (withCoeff c))^[q] x = x) → ∃ x, runMap (withCoeff c) x = x := by
    rw [assertion, Sentence.Realize, Formula.realize_iAlls]
    refine forall_congr' fun c => ?_
    rw [Formula.realize_relabel, Formula.realize_imp, Formula.realize_iAlls, Formula.realize_iExs]
    exact imp_congr (forall_congr' fun x => true_returns c x) (exists_congr fun x => true_returns c x)
  rw [h]
  constructor
  · intro h f hf
    obtain ⟨c, rfl⟩ := exists_coeff f hf
    exact h c
  · exact fun h c => h _ (degree_withCoeff c)

end Meaning

/-! ### Step 2: the algebraic closures of finite fields -/

/-- The coefficients of `f` lie in a finite field `k`, and `f` maps the finite set `k^n` to itself. The
number of its elements is a power of `p`, and the points that are not fixed come in groups of `q`. -/
theorem fixed_point (p q : ℕ) [hp : Fact p.Prime] [Fact q.Prime] (hpq : p ≠ q) {K : Type*} [Field K]
    [Algebra (ZMod p) K] [alg : Algebra.IsAlgebraic (ZMod p) K] (f : Fin n → MvPolynomial (Fin n) K)
    (hf : ∀ x, (runMap f)^[q] x = x) : ∃ x, runMap f x = x := by
  classical
  -- the finite field `k`
  let s : Finset K := Finset.univ.biUnion fun i => (f i).support.image (f i).coeff
  let k := Algebra.adjoin (ZMod p) (s : Set K)
  have hc (i : Fin n) (a : Fin n →₀ ℕ) (ha : a ∈ (f i).support) : (f i).coeff a ∈ k :=
    Algebra.subset_adjoin (Finset.mem_biUnion.mpr
      ⟨i, Finset.mem_univ _, Finset.mem_image_of_mem _ ha⟩)
  have := isNoetherian_adjoin_finset s fun a _ => isAlgebraic_iff_isIntegral.mp (alg.isAlgebraic a)
  have : Finite k := Module.finite_of_finite (ZMod p)
  have := Fintype.ofFinite k
  -- the map on `k^n`
  let inc : (Fin n → k) → Fin n → K := fun x j => x j
  have inc_inj : Injective inc := fun x y h => funext fun i => Subtype.ext (congrFun h i)
  let g : (Fin n → k) → Fin n → k := fun x i =>
    ⟨runMap f (inc x) i, eval_mem (hc i) (fun j => (x j).property)⟩
  have hg : Semiconj inc g (runMap f) := fun x => rfl
  have hgq : g^[q ^ 1] = id := funext fun x => inc_inj (by
    rw [pow_one, (hg.iterate_right q).eq, hf]
    rfl)
  -- the number of points is a power of `p`
  have hk : Fintype.card (Fin n → k) = p ^ (Module.finrank (ZMod p) k * n) := by
    rw [Fintype.card_fun, Module.card_eq_pow_finrank (K := ZMod p), ZMod.card, Fintype.card_fin, pow_mul]
  -- the points that are not fixed come in groups of `q`
  have hm := Equiv.Perm.card_fixedPoints_modEq hgq
  by_contra! hn
  have h0 : Fintype.card g.fixedPoints = 0 := by
    rw [Fintype.card_eq_zero_iff]
    exact ⟨fun x => hn (inc x) (by rw [← hg.eq, show g x.1 = x.1 from x.2])⟩
  rw [h0, hk] at hm
  have hd : q ∣ p ^ (Module.finrank (ZMod p) k * n) := (Nat.modEq_zero_iff_dvd).1 hm
  exact hpq ((Nat.prime_dvd_prime_iff_eq Fact.out hp.out).1 (Nat.Prime.dvd_of_dvd_pow Fact.out hd)).symm

theorem true_mod (n d : ℕ) {q : ℕ} (hq : q.Prime) (p : Nat.Primes) (hpq : p.val ≠ q) :
    ComplexVote.K p ⊨ assertion n d q := by
  have : Fact q.Prime := ⟨hq⟩
  exact (meaning n d q).2 fun f _ hf => fixed_point p.val q hpq f hf

/-! ### Step 3: back to the complex numbers -/

/-- The remark: if `f` applied `q` times is the identity, for a prime `q`, then `f` has a fixed point.
Only the characteristic `q` is left out. -/
theorem complex_fixed_point {q : ℕ} (hq : q.Prime) (f : Fin n → MvPolynomial (Fin n) ℂ)
    (hf : ∀ z, (runMap f)^[q] z = z) : ∃ z, runMap f z = z := by
  let d := Finset.univ.sup fun i => (f i).totalDegree
  have h : ℂ ⊨ assertion n d q := by
    refine ComplexVote.true_in_complex _ ((Set.finite_singleton (⟨q, hq⟩ : Nat.Primes)).subset
      fun p hp => ?_)
    by_contra hne
    exact hp (true_mod n d hq p fun e => hne (Subtype.ext e))
  exact (meaning n d q).1 h f
    (fun i => Finset.le_sup (f := fun j => (f j).totalDegree) (Finset.mem_univ i)) hf

/-! ### Step 4: part (b) -/

/-- The map `z ↦ -z`. -/
def minus (_ : Fin 1) : MvPolynomial (Fin 1) ℂ := -X 0

theorem run_minus (z : Fin 1 → ℂ) : runMap minus z = -z := by
  funext i
  rw [Subsingleton.elim i 0]
  simp [runMap, minus]

/-- The number of the nonzero elements of a finite field of odd characteristic is even. -/
theorem even_nonzero (k : Type*) [Field k] [Finite k] (h : ringChar k ≠ 2) :
    Even (Nat.card {x : k // x ≠ 0}) := by
  classical
  have := Fintype.ofFinite k
  have h1 := FiniteField.odd_card_of_char_ne_two h
  have h2 : Fintype.card {x : k // x ≠ 0} = Fintype.card k - 1 := by
    rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq]
  rw [Nat.card_eq_fintype_card, h2, Nat.even_iff]
  omega

/-- Certifies `x.logic.compact.involution.solution`. `runMap f` is the map `ℂ^n → ℂ^n` with polynomial
components `f i`.
* (a) If `f(f(z)) = z` for all `z`, then `f(z) = z` for some `z`.
* (b) For `n = 1` the map `z ↦ -z` is such a map; it takes the nonzero numbers to nonzero numbers and has
  no fixed point among them. The number of the nonzero elements of a finite field of odd characteristic
  is even, so the count of the proof of (a) says nothing.
* The remark: the same as (a) for a map that gives the identity when it is applied `q` times, `q` a
  prime. -/
theorem involution :
    (∀ (n : ℕ) (f : Fin n → MvPolynomial (Fin n) ℂ), (∀ z, runMap f (runMap f z) = z) →
      ∃ z, runMap f z = z) ∧
    ((∃ f : Fin 1 → MvPolynomial (Fin 1) ℂ, (∀ z, runMap f z = -z) ∧
        (∀ z, runMap f (runMap f z) = z) ∧ (∀ z, z ≠ 0 → runMap f z ≠ 0) ∧
        ¬ ∃ z, z ≠ 0 ∧ runMap f z = z) ∧
      ∀ (k : Type) [Field k] [Finite k], ringChar k ≠ 2 → Even (Nat.card {x : k // x ≠ 0})) ∧
    ∀ (q : ℕ), q.Prime → ∀ (n : ℕ) (f : Fin n → MvPolynomial (Fin n) ℂ),
      (∀ z, (runMap f)^[q] z = z) → ∃ z, runMap f z = z := by
  refine ⟨fun n f hf => complex_fixed_point Nat.prime_two f hf,
    ⟨⟨minus, run_minus, fun z => ?_, fun z hz => ?_, ?_⟩, fun k _ _ => even_nonzero k⟩,
    fun q hq n f => complex_fixed_point hq f⟩
  · rw [run_minus, run_minus, neg_neg]
  · rwa [run_minus, neg_ne_zero]
  · rintro ⟨z, hz, h⟩
    rw [run_minus, neg_eq_self] at h
    exact hz h

end

end Arche.Lessons.Next.N8Compact.Involution
