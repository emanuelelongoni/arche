import Arche.Lessons.Next.N3Adjoin.Reciprocity
import Arche.Lessons.Next.N1Factoring.Quartic
import Mathlib.Algebra.Polynomial.SpecificDegree
import Mathlib.Analysis.Complex.Basic
import Mathlib.FieldTheory.IntermediateField.Algebraic
import Mathlib.Tactic

/-!
# Ask the easier question

Three applications of the reciprocity: a quadratic equation, a degree count, and a factorisation that
is found without calculating the factors.
-/

namespace Arche.Lessons.Next.N3Adjoin.EasySide

open Polynomial IntermediateField Reciprocity

-- `ℚ(a)` is a `ℚ`-algebra as an intermediate field; this is the structure that is used here.
attribute [local instance 10] DivisionRing.toRatAlgebra

/-- The degrees of the factors with their exponents, as a multiset of pairs. -/
def pieces {E : Type*} [Field E] {r : ℕ} (p : Fin r → E[X]) (e : Fin r → ℕ) : Multiset (ℕ × ℕ) :=
  (Finset.univ : Finset (Fin r)).val.map fun i => ((p i).natDegree, e i)

/-- An irreducible polynomial is a factorisation with one factor and the exponent `1`. -/
lemma factorisation_one {E : Type*} [Field E] {F : E[X]} (hF : F.Monic) (hi : Irreducible F) :
    IsFactorisation F ![F] ![1] where
  monic := by simp [hF]
  irreducible := by simp [hi]
  injective := Function.injective_of_subsingleton _
  pos := by simp
  prod_eq := by simp

/-! ### Step 1 -/

/-- Step 1 for a monic polynomial. -/
lemma stays_irreducible_monic {f : ℚ[X]} (hf : f.Monic) (hfi : Irreducible f) {a : ℝ}
    (ha : aeval a f = 0) {d : ℚ} (hd : 0 < d) {s : ℂ} (hs : s ^ 2 = -(d : ℂ)) :
    Irreducible (f.map (algebraMap ℚ ℚ⟮s⟯)) := by
  have hdeg : ∀ (E : Type) [Field E] [Algebra ℚ E],
      (X ^ 2 + C (algebraMap ℚ E d) : E[X]).natDegree = 2 := by
    intro E _ _; compute_degree!
  have hg : (X ^ 2 + C d : ℚ[X]).Monic := by monicity!
  -- `X ^ 2 + d` has no real root, so it is irreducible over `ℚ` and over `ℚ(a) ⊆ ℝ`
  have noroot : ∀ x : ℝ, x ^ 2 + (d : ℝ) ≠ 0 := fun x hx => by
    have : (0 : ℝ) < d := by exact_mod_cast hd
    nlinarith [sq_nonneg x]
  have hgi : Irreducible (X ^ 2 + C d : ℚ[X]) := by
    refine irreducible_of_degree_le_three_of_not_isRoot
      (by rw [show (X ^ 2 + C d : ℚ[X]).natDegree = 2 from hdeg ℚ]; decide) fun x hx => ?_
    have h : x ^ 2 + d = 0 := by simpa [IsRoot] using hx
    exact noroot x (by exact_mod_cast h)
  have hmap : (X ^ 2 + C d : ℚ[X]).map (algebraMap ℚ ℚ⟮a⟯)
      = X ^ 2 + C (algebraMap ℚ ℚ⟮a⟯ d) := by simp
  have hgi' : Irreducible ((X ^ 2 + C d : ℚ[X]).map (algebraMap ℚ ℚ⟮a⟯)) := by
    rw [hmap]
    refine irreducible_of_degree_le_three_of_not_isRoot (by rw [hdeg]; decide) fun x hx => ?_
    have h : x ^ 2 + algebraMap ℚ ℚ⟮a⟯ d = 0 := by simpa [IsRoot] using hx
    have h' := congrArg (algebraMap ℚ⟮a⟯ ℝ) h
    rw [map_add, map_pow, map_zero, ← IsScalarTower.algebraMap_apply] at h'
    exact noroot _ h'
  have hs0 : aeval s (X ^ 2 + C d : ℚ[X]) = 0 := by
    rw [map_add, map_pow, aeval_X, aeval_C, hs]
    exact neg_add_cancel _
  -- it has one factor there, with exponent `1`; so has `f` over `ℚ(s)`
  obtain ⟨r, q, e, hq⟩ := exists_factorisation (hf.map (algebraMap ℚ ℚ⟮s⟯))
  obtain ⟨⟨hr, σ, hσ⟩, -⟩ :=
    reciprocity hf hfi hg hgi ha hs0 (factorisation_one (hg.map _) hgi') hq
  subst hr
  have he : e 0 = 1 := by
    have h := (hσ 0).2
    rw [Subsingleton.elim (σ 0) 0] at h
    exact h.symm
  have hprod := hq.prod_eq
  rw [Fin.prod_univ_one, he, pow_one] at hprod
  exact hprod ▸ hq.irreducible 0

/-- Step 1: an irreducible rational polynomial with a real root stays irreducible over
`ℚ(√(-d))`. -/
lemma stays_irreducible {f : ℚ[X]} (hfi : Irreducible f) {a : ℝ} (ha : aeval a f = 0)
    {d : ℚ} (hd : 0 < d) {s : ℂ} (hs : s ^ 2 = -(d : ℂ)) :
    Irreducible (f.map (algebraMap ℚ ℚ⟮s⟯)) := by
  have h := stays_irreducible_monic (monic_mul_leadingCoeff_inv hfi.ne_zero)
    (irreducible_mul_leadingCoeff_inv.2 hfi) (a := a) (by rw [map_mul, ha, zero_mul]) hd hs
  rw [Polynomial.map_mul, map_C] at h
  refine (irreducible_mul_isUnit ?_).1 h
  exact isUnit_C.2 ((inv_ne_zero (leadingCoeff_ne_zero.2 hfi.ne_zero)).isUnit.map _)

/-! ### Step 2 -/

/-- The degrees with their exponents have the sum `deg F`. -/
lemma sum_pieces {E : Type*} [Field E] {F : E[X]} {r : ℕ} {p : Fin r → E[X]} {e : Fin r → ℕ}
    (h : IsFactorisation F p e) :
    ((pieces p e).map fun x => x.1 * x.2).sum = F.natDegree := by
  rw [h.prod_eq, natDegree_prod_of_monic _ _ fun i _ => (h.monic i).pow _, pieces, Multiset.map_map]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [natDegree_pow, Function.comp_apply, mul_comm]

/-- Degrees that are divisible by `3`, with positive exponents and the sum `6`. -/
lemma three_possibilities (M : Multiset (ℕ × ℕ)) :
    ((∀ x ∈ M, 3 ∣ x.1 ∧ 0 < x.1 ∧ 0 < x.2) ∧ (M.map fun x => x.1 * x.2).sum = 6) ↔
      M = {(6, 1)} ∨ M = {(3, 1), (3, 1)} ∨ M = {(3, 2)} := by
  constructor
  · rintro ⟨hM, hsum⟩
    have key : ∀ x ∈ M, ∃ k, x.1 = 3 * k ∧ 0 < k ∧ 0 < x.2 ∧ 0 < k * x.2 ∧
        x.1 * x.2 = 3 * (k * x.2) := by
      intro x hx
      obtain ⟨⟨k, hk⟩, h1, h2⟩ := hM x hx
      have hk0 : 0 < k := by omega
      exact ⟨k, hk, hk0, h2, Nat.mul_pos hk0 h2, by rw [hk]; ring⟩
    rcases M.empty_or_exists_mem with rfl | ⟨⟨u, m⟩, hx⟩
    · simp at hsum
    obtain ⟨M, rfl⟩ := Multiset.exists_cons_of_mem hx
    obtain ⟨k, hu, hk, hm, hkm, h1⟩ := key _ hx
    rw [Multiset.map_cons, Multiset.sum_cons, h1] at hsum
    simp only at hu hm hkm hsum
    rcases M.empty_or_exists_mem with rfl | ⟨⟨v, n⟩, hy⟩
    · have h2 : k * m = 2 := by
        rw [Multiset.map_zero, Multiset.sum_zero] at hsum; omega
      have hk2 : k ≤ 2 := Nat.le_of_dvd (by norm_num) ⟨m, h2.symm⟩
      interval_cases k
      · have : m = 2 := by omega
        subst this hu; right; right; rfl
      · have : m = 1 := by omega
        subst this hu; left; rfl
    · obtain ⟨M, rfl⟩ := Multiset.exists_cons_of_mem hy
      obtain ⟨l, hv, hl, hn, hln, h2⟩ := key (v, n) (Multiset.mem_cons_of_mem hy)
      rw [Multiset.map_cons, Multiset.sum_cons, h2] at hsum
      simp only at hv hn hln hsum
      rcases M.empty_or_exists_mem with rfl | ⟨⟨w, o⟩, hz⟩
      · have h3 : k * m = 1 ∧ l * n = 1 := by
          rw [Multiset.map_zero, Multiset.sum_zero] at hsum; omega
        obtain ⟨rfl, rfl⟩ := mul_eq_one.1 h3.1
        obtain ⟨rfl, rfl⟩ := mul_eq_one.1 h3.2
        subst hu hv; right; left; rfl
      · obtain ⟨M, rfl⟩ := Multiset.exists_cons_of_mem hz
        obtain ⟨j, -, -, -, hj, h4⟩ :=
          key (w, o) (Multiset.mem_cons_of_mem (Multiset.mem_cons_of_mem hz))
        rw [Multiset.map_cons, Multiset.sum_cons, h4] at hsum
        simp only at hj hsum
        omega
  · rintro (rfl | rfl | rfl) <;> simp

/-! ### Step 3 -/

/-- `X ^ 4 - 10 X ^ 2 + 1`. -/
noncomputable def quartic : ℚ[X] := X ^ 4 - 10 * X ^ 2 + 1

lemma quartic_monic : quartic.Monic := by unfold quartic; monicity!
lemma quartic_natDegree : quartic.natDegree = 4 := by unfold quartic; compute_degree!

lemma not_square (n : ℕ) (hn : ¬ IsSquare n) (x : ℚ) : x ^ 2 ≠ n := fun h =>
  hn (Rat.isSquare_natCast_iff.1 ⟨x, by rw [← h, sq]⟩)

/-- The problem says that `X ^ 4 - 10 X ^ 2 + 1` is the minimal polynomial; this is checked by a
comparison of coefficients. -/
lemma quartic_irreducible : Irreducible quartic := by
  have h2 := not_square 2 (by decide +kernel)
  have h3 := not_square 3 (by decide +kernel)
  have h6 := not_square 6 (by decide +kernel)
  push_cast at h2 h3 h6
  refine N1Factoring.Quartic.irreducible_of_not_factors quartic_monic
    (by rw [quartic_natDegree]; norm_num) fun h => ?_
  rcases N1Factoring.Quartic.cases_four quartic_monic quartic_natDegree h with
    ⟨x, hx⟩ | ⟨g, k, hg, hk, dg, dk, e⟩
  · have hx' : x ^ 4 - 10 * x ^ 2 + 1 = 0 := by simpa [quartic] using hx
    exact h6 ((x ^ 2 - 5) / 2) (by linear_combination hx' / 4)
  · obtain ⟨u, v, w, -, -, e2, e1, e0⟩ := N1Factoring.Quartic.compare (m := -10) (c := 1)
      hg hk dg dk (by rw [← e, quartic]; simp only [C_neg, C_1, map_ofNat]; ring)
    rcases mul_eq_zero.1 e1 with hu | hvw
    · subst hu
      exact h6 ((v - w) / 2 / 2) (by linear_combination (v + w - 10) / 16 * e2 - e0 / 4)
    · have hw : w = v := by linear_combination hvw
      subst hw
      have : (w - 1) * (w + 1) = 0 := by linear_combination e0
      rcases mul_eq_zero.1 this with hw | hw
      · exact h3 (u / 2) (by linear_combination hw / 2 - e2 / 4)
      · exact h2 (u / 2) (by linear_combination hw / 2 - e2 / 4)

section Roots

/-- `√2 + √3`. -/
noncomputable def α : ℝ := √2 + √3

lemma sq2 : √2 ^ 2 = (2 : ℝ) := Real.sq_sqrt (by norm_num)
lemma sq3 : √3 ^ 2 = (3 : ℝ) := Real.sq_sqrt (by norm_num)

lemma aeval_α : aeval α quartic = 0 := by
  have h : aeval α quartic = α ^ 4 - 10 * α ^ 2 + 1 := by simp [quartic, map_ofNat]
  rw [h, α]
  linear_combination (√2 ^ 2 + 4 * √2 * √3 + 6 * √3 ^ 2 - 8) * sq2
    + (√3 ^ 2 + 4 * √2 * √3 + 5) * sq3

lemma quadratic_natDegree (n : ℚ) : (X ^ 2 - C n : ℚ[X]).natDegree = 2 := by compute_degree!

lemma quadratic_irreducible (n : ℕ) (hn : ¬ IsSquare n) :
    Irreducible (X ^ 2 - C (n : ℚ) : ℚ[X]) := by
  refine irreducible_of_degree_le_three_of_not_isRoot
    (by rw [quadratic_natDegree]; decide) fun x hx => not_square n hn x ?_
  have h : x ^ 2 - (n : ℚ) = 0 := by simpa [IsRoot] using hx
  linear_combination h

lemma finrank_sqrt (n : ℕ) (hn : ¬ IsSquare n) : Module.finrank ℚ ℚ⟮√(n : ℝ)⟯ = 2 := by
  rw [finrank_adjoin (monic_X_pow_sub_C _ two_ne_zero) (quadratic_irreducible n hn)
    (by simp [Real.sq_sqrt (Nat.cast_nonneg n)]), quadratic_natDegree]

/-- `ℚ(√2 + √3)` has degree `4` and lies in `ℚ(√2, √3)`, of degree at most `4`. So the two fields are
equal, and the first contains `√2`. -/
lemma sqrt_mem : ℚ⟮α⟯ = ℚ⟮√(2 : ℝ)⟯ ⊔ ℚ⟮√(3 : ℝ)⟯ ∧ √(2 : ℝ) ∈ ℚ⟮α⟯ := by
  have h2 := finrank_sqrt 2 (by decide +kernel)
  have h3 := finrank_sqrt 3 (by decide +kernel)
  push_cast at h2 h3
  have h4 : Module.finrank ℚ ℚ⟮α⟯ = 4 := by
    rw [finrank_adjoin quartic_monic quartic_irreducible aeval_α, quartic_natDegree]
  have f2 : FiniteDimensional ℚ ℚ⟮√(2 : ℝ)⟯ := Module.finite_of_finrank_pos (by omega)
  have f3 : FiniteDimensional ℚ ℚ⟮√(3 : ℝ)⟯ := Module.finite_of_finrank_pos (by omega)
  have m2 : √(2 : ℝ) ∈ ℚ⟮√(2 : ℝ)⟯ ⊔ ℚ⟮√(3 : ℝ)⟯ :=
    (le_sup_left : ℚ⟮√(2 : ℝ)⟯ ≤ _) (mem_adjoin_simple_self ℚ _)
  have m3 : √(3 : ℝ) ∈ ℚ⟮√(2 : ℝ)⟯ ⊔ ℚ⟮√(3 : ℝ)⟯ :=
    (le_sup_right : ℚ⟮√(3 : ℝ)⟯ ≤ _) (mem_adjoin_simple_self ℚ _)
  have hle : ℚ⟮α⟯ ≤ ℚ⟮√(2 : ℝ)⟯ ⊔ ℚ⟮√(3 : ℝ)⟯ := adjoin_simple_le_iff.2 (add_mem m2 m3)
  have hs := finrank_sup_le ℚ⟮√(2 : ℝ)⟯ ℚ⟮√(3 : ℝ)⟯
  have heq := eq_of_le_of_finrank_le hle (by rw [h4]; rw [h2, h3] at hs; exact hs)
  exact ⟨heq, heq ▸ m2⟩

/-- Step 3: every factorisation of the quartic over `ℚ(√2)` has two factors of degree `2`. -/
lemma quartic_pieces {r : ℕ} {q : Fin r → ℚ⟮√(2 : ℝ)⟯[X]} {d : Fin r → ℕ}
    (hq : IsFactorisation (quartic.map (algebraMap ℚ ℚ⟮√(2 : ℝ)⟯)) q d) :
    pieces q d = {(2, 1), (2, 1)} := by
  obtain ⟨-, hmem⟩ := sqrt_mem
  -- over `ℚ(√2 + √3)` the polynomial `X ^ 2 - 2` has two factors of degree `1`
  let t : ℚ⟮α⟯ := ⟨√2, hmem⟩
  have ht : t ^ 2 = algebraMap ℚ ℚ⟮α⟯ ((2 : ℕ) : ℚ) := by
    apply (algebraMap ℚ⟮α⟯ ℝ).injective
    rw [map_pow, ← IsScalarTower.algebraMap_apply]
    refine (sq2 : √2 ^ 2 = (2 : ℝ)).trans ?_
    simp
  have ht0 : t ≠ -t := by
    intro h
    have h' : √(2 : ℝ) = -√2 := congrArg (algebraMap ℚ⟮α⟯ ℝ) h
    have : 0 < √(2 : ℝ) := Real.sqrt_pos.2 (by norm_num)
    linarith
  have hF : IsFactorisation ((X ^ 2 - C ((2 : ℕ) : ℚ) : ℚ[X]).map (algebraMap ℚ ℚ⟮α⟯))
      ![X - C t, X - C (-t)] ![1, 1] :=
    { monic := by
        intro i; fin_cases i
        · exact monic_X_sub_C _
        · exact monic_X_sub_C _
      irreducible := by
        intro i; fin_cases i
        · exact irreducible_X_sub_C _
        · exact irreducible_X_sub_C _
      injective := by
        have hne : (X - C t : ℚ⟮α⟯[X]) ≠ X - C (-t) := fun h =>
          ht0 (C_injective (sub_right_injective h))
        intro i j hij
        fin_cases i <;> fin_cases j
        · rfl
        · exact absurd hij hne
        · exact absurd hij.symm hne
        · rfl
      pos := by simp [Fin.forall_fin_two]
      prod_eq := by
        rw [Polynomial.map_sub, Polynomial.map_pow, map_X, map_C, ← ht, Fin.prod_univ_two]
        change _ = (X - C t) ^ 1 * (X - C (-t)) ^ 1
        rw [C_pow, C_neg]
        ring }
  have h0 : aeval (√(2 : ℝ)) (X ^ 2 - C ((2 : ℕ) : ℚ) : ℚ[X]) = 0 := by simp
  obtain ⟨⟨hr, σ, hσ⟩, -⟩ := reciprocity quartic_monic quartic_irreducible
    (monic_X_pow_sub_C _ two_ne_zero) (quadratic_irreducible 2 (by decide +kernel)) aeval_α h0 hF hq
  subst hr
  have hall : ∀ j, (q j).natDegree = 2 ∧ d j = 1 := by
    intro j
    obtain ⟨i, rfl⟩ := σ.surjective j
    have h := hσ i
    have hi : ((![X - C t, X - C (-t)] : Fin 2 → ℚ⟮α⟯[X]) i).natDegree = 1 ∧
        (![1, 1] : Fin 2 → ℕ) i = 1 := by
      fin_cases i <;> exact ⟨natDegree_X_sub_C _, rfl⟩
    rw [quartic_natDegree, quadratic_natDegree, hi.1, hi.2] at h
    exact ⟨by omega, h.2.symm⟩
  rw [pieces, show (fun i => ((q i).natDegree, d i)) = fun _ => (2, 1) from
    funext fun i => by rw [(hall i).1, (hall i).2]]
  rfl

end Roots

/-- The remark: the two factors. -/
lemma quartic_factors {E : Type*} [Field E] [Algebra ℚ E] (t : E) (ht : t ^ 2 = 2) :
    quartic.map (algebraMap ℚ E)
      = (X ^ 2 - C (2 * t) * X - 1) * (X ^ 2 + C (2 * t) * X - 1) := by
  have h := congrArg (C : E → E[X]) ht
  simp only [C_pow, map_ofNat] at h
  simp only [quartic, Polynomial.map_add, Polynomial.map_sub, Polynomial.map_mul,
    Polynomial.map_pow, map_X, Polynomial.map_ofNat, Polynomial.map_one, C_mul, map_ofNat]
  linear_combination 4 * X ^ 2 * h

/-- **`x.fld.adjoin.easy-side.solution`.**
(a) An irreducible `f ∈ ℚ[X]` with a real root stays irreducible over `ℚ(s)` if `s ^ 2 = -d` with a
positive rational `d`, and so over `ℚ(i)`.
(b) Let `f`, `g` be irreducible over `K`, of degrees `4` and `6`, and let `a` be a root of `f`. The
degrees of the factors of `g` (divided by its leading coefficient) over `K(a)`, with their exponents, are `6`, or `3` and `3` (two
different factors), or `3` with exponent `2`; and these are exactly the lists of degrees divisible by
`3` with the sum `6`.
(c) `X ^ 4 - 10 X ^ 2 + 1` is the minimal polynomial of `√2 + √3`, `√2` lies in `ℚ(√2 + √3)`, and over
`ℚ(√2)` the polynomial has two different factors of degree `2`, those of the remark. -/
theorem easy_side.{u, v} :
    ((∀ (f : ℚ[X]) (a : ℝ), Irreducible f → aeval a f = 0 →
        Irreducible (f.map (algebraMap ℚ ℚ⟮Complex.I⟯)) ∧
        ∀ (d : ℚ) (s : ℂ), 0 < d → s ^ 2 = -(d : ℂ) →
          Irreducible (f.map (algebraMap ℚ ℚ⟮s⟯)))) ∧
    ((∀ (K : Type u) (L : Type v) [Field K] [Field L] [Algebra K L] (f g : K[X]) (a : L),
        Irreducible f → Irreducible g → f.natDegree = 4 → g.natDegree = 6 →
        aeval a f = 0 → ∀ (r : ℕ) (p : Fin r → K⟮a⟯[X]) (e : Fin r → ℕ),
          IsFactorisation ((g * C g.leadingCoeff⁻¹).map (algebraMap K K⟮a⟯)) p e →
            pieces p e = {(6, 1)} ∨ pieces p e = {(3, 1), (3, 1)} ∨ pieces p e = {(3, 2)}) ∧
      ∀ M : Multiset (ℕ × ℕ),
        ((∀ x ∈ M, 3 ∣ x.1 ∧ 0 < x.1 ∧ 0 < x.2) ∧ (M.map fun x => x.1 * x.2).sum = 6) ↔
          M = {(6, 1)} ∨ M = {(3, 1), (3, 1)} ∨ M = {(3, 2)}) ∧
    (minpoly ℚ (√2 + √3 : ℝ) = quartic ∧ √(2 : ℝ) ∈ ℚ⟮(√2 + √3 : ℝ)⟯ ∧
      (∀ (r : ℕ) (q : Fin r → ℚ⟮√(2 : ℝ)⟯[X]) (d : Fin r → ℕ),
        IsFactorisation (quartic.map (algebraMap ℚ ℚ⟮√(2 : ℝ)⟯)) q d →
          pieces q d = {(2, 1), (2, 1)}) ∧
      ∀ t : ℚ⟮√(2 : ℝ)⟯, t ^ 2 = 2 → quartic.map (algebraMap ℚ ℚ⟮√(2 : ℝ)⟯)
        = (X ^ 2 - C (2 * t) * X - 1) * (X ^ 2 + C (2 * t) * X - 1)) := by
  refine ⟨fun f a hf ha => ⟨stays_irreducible hf ha one_pos (by simp), fun d s hd hs =>
    stays_irreducible hf ha hd hs⟩, ⟨?_, three_possibilities⟩,
    minpoly_eq quartic_monic quartic_irreducible aeval_α, sqrt_mem.2,
    fun r q d hq => quartic_pieces hq, fun t ht => quartic_factors t ht⟩
  intro K L _ _ _ f₀ g₀ a hf₀ hg₀ h4 h6 ha r p e hp
  -- divide both polynomials by their leading coefficients
  have hf := monic_mul_leadingCoeff_inv hf₀.ne_zero
  have hfi := irreducible_mul_leadingCoeff_inv.2 hf₀
  have hg := monic_mul_leadingCoeff_inv hg₀.ne_zero
  have hgi := irreducible_mul_leadingCoeff_inv.2 hg₀
  rw [← natDegree_mul_leadingCoeff_inv _ hf₀.ne_zero] at h4
  rw [← natDegree_mul_leadingCoeff_inv _ hg₀.ne_zero] at h6
  replace ha : aeval a (f₀ * C f₀.leadingCoeff⁻¹) = 0 := by rw [map_mul, ha, zero_mul]
  generalize f₀ * C f₀.leadingCoeff⁻¹ = f at hf hfi h4 ha
  generalize g₀ * C g₀.leadingCoeff⁻¹ = g at hg hgi h6 hp
  -- a root of `g` in some extension, and a factorisation of `f` there
  have : Fact (Irreducible g) := ⟨hgi⟩
  have hb : aeval (AdjoinRoot.root g) g = 0 := by rw [AdjoinRoot.aeval_eq, AdjoinRoot.mk_self]
  obtain ⟨s, q, d, hq⟩ := exists_factorisation (hf.map (algebraMap K K⟮AdjoinRoot.root g⟯))
  obtain ⟨-, h5, -⟩ := reciprocity hf hfi hg hgi ha hb hp hq
  rw [h4, h6] at h5
  refine (three_possibilities _).1 ⟨?_, by rw [sum_pieces hp, hg.natDegree_map, h6]⟩
  intro x hx
  obtain ⟨i, -, rfl⟩ := Multiset.mem_map.1 hx
  exact ⟨h5 i, (hp.irreducible i).natDegree_pos, hp.pos i⟩

end Arche.Lessons.Next.N3Adjoin.EasySide
