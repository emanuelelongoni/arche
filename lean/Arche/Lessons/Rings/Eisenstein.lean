import Mathlib

set_option autoImplicit false

namespace Arche.EisensteinDivisibility

open Polynomial

universe u

variable {R D : Type u} [CommRing R] [CommRing D]

/-- ring.reduction.eisenstein.proof, step 1. Reduce each coefficient. -/
noncomputable abbrev red (P : Ideal R) (g : R[X]) := g.map (Ideal.Quotient.mk P)

/-- ring.reduction.eisenstein.proof, step 1. Apply primality to representatives. -/
theorem quotient_domain (P : Ideal R) (hP : P.IsPrime) :
    (1 : R ⧸ P) ≠ 0 ∧ ∀ u v : R ⧸ P, u * v = 0 → u = 0 ∨ v = 0 := by
  constructor
  · intro h
    exact hP.one_notMem (Ideal.Quotient.eq_zero_iff_mem.mp (by rw [map_one, h]))
  · intro u v
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective u
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective v
    rw [← map_mul, Ideal.Quotient.eq_zero_iff_mem, Ideal.Quotient.eq_zero_iff_mem,
      Ideal.Quotient.eq_zero_iff_mem]
    exact hP.mem_or_mem

/-- ring.reduction.eisenstein.proof, step 1. Package the two laws for step 2. -/
private theorem domainLaws (P : Ideal R) (hP : P.IsPrime) : IsDomain (R ⧸ P) := by
  obtain ⟨one, zero⟩ := quotient_domain P hP
  let : Nontrivial (R ⧸ P) := ⟨1, 0, one⟩
  let : NoZeroDivisors (R ⧸ P) := ⟨fun h => zero _ _ h⟩
  exact NoZeroDivisors.to_isDomain _

/-- ring.reduction.eisenstein.proof, step 1. Compare all coefficients. -/
theorem reduce (P : Ideal R) (n : ℕ) (f g h : R[X]) (hf : f.natDegree ≤ n)
    (low : ∀ i, i < n → f.coeff i ∈ P) (eq : f = g * h) :
    red P g * red P h = C (Ideal.Quotient.mk P (f.coeff n)) * X ^ n := by
  unfold red
  rw [← Polynomial.map_mul, ← eq]
  ext k
  rw [coeff_map, coeff_C_mul_X_pow]
  rcases lt_trichotomy k n with hk | rfl | hk
  · rw [ite_eq_right hk.ne, Ideal.Quotient.eq_zero_iff_mem]
    exact low k hk
  · rw [ite_eq_left rfl]
  · rw [ite_eq_right hk.ne', coeff_eq_zero_of_natDegree_lt (hf.trans_lt hk), map_zero]

/-- ring.reduction.eisenstein.proof, step 2. Only the lowest pair contributes. -/
theorem lowest_coeff (p q : D[X]) (r s : ℕ)
    (hp : ∀ k, k < r → p.coeff k = 0) (hq : ∀ l, l < s → q.coeff l = 0) :
    (p * q).coeff (r + s) = p.coeff r * q.coeff s := by
  rw [coeff_mul]
  apply Finset.sum_eq_single_of_mem (r, s) (Finset.HasAntidiagonal.mem_antidiagonal.mpr rfl)
  rintro ⟨k, l⟩ h ne
  have sum : k + l = r + s := Finset.HasAntidiagonal.mem_antidiagonal.mp h
  have alt : k < r ∨ l < s := by
    by_contra! h'
    exact ne (Prod.ext (by dsimp; omega) (by dsimp; omega))
  change p.coeff k * q.coeff l = 0
  rcases alt with a | b
  · rw [hp k a, zero_mul]
  · rw [hq l b, mul_zero]

/-- ring.reduction.eisenstein.proof, step 2. Only the highest pair contributes. -/
theorem highest_coeff (p q : D[X]) (r s : ℕ)
    (hp : ∀ k, k > r → p.coeff k = 0) (hq : ∀ l, l > s → q.coeff l = 0) :
    (p * q).coeff (r + s) = p.coeff r * q.coeff s := by
  rw [coeff_mul]
  apply Finset.sum_eq_single_of_mem (r, s) (Finset.HasAntidiagonal.mem_antidiagonal.mpr rfl)
  rintro ⟨k, l⟩ h ne
  have sum : k + l = r + s := Finset.HasAntidiagonal.mem_antidiagonal.mp h
  have alt : k > r ∨ l > s := by
    by_contra! h'
    exact ne (Prod.ext (by dsimp; omega) (by dsimp; omega))
  change p.coeff k * q.coeff l = 0
  rcases alt with a | b
  · rw [hp k a, zero_mul]
  · rw [hq l b, mul_zero]

/-- ring.reduction.eisenstein.proof, step 2. Coincident endpoints leave one term. -/
private theorem oneTerm (p : D[X]) (he : p.natTrailingDegree = p.natDegree) :
    p = C p.leadingCoeff * X ^ p.natDegree := by
  ext k
  rw [coeff_C_mul_X_pow]
  rcases lt_trichotomy k p.natDegree with a | rfl | a
  · rw [ite_eq_right a.ne]
    exact coeff_eq_zero_of_lt_natTrailingDegree (he.symm ▸ a : k < p.natTrailingDegree)
  · rw [ite_eq_left rfl, coeff_natDegree]
  · rw [ite_eq_right a.ne', coeff_eq_zero_of_natDegree_lt a]

/-- ring.reduction.eisenstein.proof, step 2. The two endpoint sums both equal n. -/
theorem single_terms [IsDomain D] (p q : D[X]) (c : D) (n : ℕ) (hc : c ≠ 0)
    (h : p * q = C c * X ^ n) :
    ∃ (i j : ℕ) (β γ : D), β ≠ 0 ∧ γ ≠ 0 ∧ p = C β * X ^ i ∧ q = C γ * X ^ j ∧ i + j = n := by
  have nz : p * q ≠ 0 := by
    rw [h]
    exact mul_ne_zero (C_ne_zero.mpr hc) (pow_ne_zero _ X_ne_zero)
  have hp := left_ne_zero_of_mul nz
  have hq := right_ne_zero_of_mul nz
  have only (k : ℕ) (hk : (p * q).coeff k ≠ 0) : k = n := by
    by_contra ne
    apply hk
    rw [h, coeff_C_mul_X_pow, ite_eq_right ne]
  have lowSum : p.natTrailingDegree + q.natTrailingDegree = n := by
    apply only
    rw [lowest_coeff p q _ _ (fun _ a => coeff_eq_zero_of_lt_natTrailingDegree a)
      (fun _ a => coeff_eq_zero_of_lt_natTrailingDegree a)]
    exact mul_ne_zero (trailingCoeff_ne_zero.mpr hp) (trailingCoeff_ne_zero.mpr hq)
  have highSum : p.natDegree + q.natDegree = n := by
    apply only
    rw [highest_coeff p q _ _ (fun _ a => coeff_eq_zero_of_natDegree_lt a)
      (fun _ a => coeff_eq_zero_of_natDegree_lt a)]
    exact mul_ne_zero (leadingCoeff_ne_zero.mpr hp) (leadingCoeff_ne_zero.mpr hq)
  have a := natTrailingDegree_le_natDegree p
  have b := natTrailingDegree_le_natDegree q
  exact ⟨_, _, _, _, leadingCoeff_ne_zero.mpr hp, leadingCoeff_ne_zero.mpr hq,
    oneTerm p (by omega), oneTerm q (by omega), highSum⟩

/-- ring.reduction.eisenstein.proof, step 3. Read the surviving coefficient. -/
private theorem survives (P : Ideal R) (g : R[X]) (i : ℕ) (β : R ⧸ P)
    (hg : red P g = C β * X ^ i) (hb : β ≠ 0) :
    Ideal.Quotient.mk P (g.coeff i) = β ∧ g.coeff i ≠ 0 := by
  have a : Ideal.Quotient.mk P (g.coeff i) = β := by
    rw [← coeff_map]
    change (red P g).coeff i = β
    rw [hg, coeff_C_mul_X_pow, ite_eq_left rfl]
  refine ⟨a, fun z => hb ?_⟩
  rw [← a, z, map_zero]

/-- ring.reduction.eisenstein.proof, step 3. Each bound forces the other exponent positive. -/
theorem positive_exponents (P : Ideal R) (g h : R[X]) (n i j : ℕ) (β γ : R ⧸ P)
    (dg : g.degree < n) (dh : h.degree < n)
    (rg : red P g = C β * X ^ i) (rh : red P h = C γ * X ^ j)
    (hb : β ≠ 0) (hc : γ ≠ 0) (sum : i + j = n) : 0 < i ∧ 0 < j := by
  have a : i < n := WithBot.coe_lt_coe.mp
    ((le_degree_of_ne_zero (survives P g i β rg hb).2).trans_lt dg)
  have b : j < n := WithBot.coe_lt_coe.mp
    ((le_degree_of_ne_zero (survives P h j γ rh hc).2).trans_lt dh)
  omega

/-- ring.reduction.eisenstein.proof, step 4. A positive exponent kills the constant. -/
theorem constant_terms (P : Ideal R) (g : R[X]) (i : ℕ) (β : R ⧸ P)
    (rg : red P g = C β * X ^ i) (hi : 0 < i) : g.coeff 0 ∈ P := by
  rw [← Ideal.Quotient.eq_zero_iff_mem, ← coeff_map]
  change (red P g).coeff 0 = 0
  rw [rg, coeff_C_mul_X_pow, ite_eq_right hi.ne]

/-- ring.reduction.eisenstein.proof, step 4. Multiply the two constants. -/
theorem constant_product (P : Ideal R) (g h : R[X])
    (a : g.coeff 0 ∈ P) (b : h.coeff 0 ∈ P) : (g * h).coeff 0 ∈ P ^ 2 := by
  rw [mul_coeff_zero, pow_two]
  exact Ideal.mul_mem_mul a b

/-- ring.reduction.eisenstein.proof, steps 1–4. Exclude two factors of smaller degree. -/
theorem eisenstein (R : Type u) [CommRing R] (P : Ideal R) (hP : P.IsPrime)
    (n : ℕ) (f : R[X]) (hf : f.natDegree ≤ n) (top : f.coeff n ∉ P)
    (low : ∀ i, i < n → f.coeff i ∈ P) (const : f.coeff 0 ∉ P ^ 2) :
    ¬ ∃ g h : R[X], g.degree < n ∧ h.degree < n ∧ f = g * h := by
  rintro ⟨g, h, dg, dh, eq⟩
  let : IsDomain (R ⧸ P) := domainLaws P hP
  have reduced := reduce P n f g h hf low eq
  have topNZ : Ideal.Quotient.mk P (f.coeff n) ≠ 0 :=
    mt Ideal.Quotient.eq_zero_iff_mem.mp top
  obtain ⟨i, j, β, γ, hb, hc, rg, rh, sum⟩ := single_terms _ _ _ n topNZ reduced
  obtain ⟨a, b⟩ := positive_exponents P g h n i j β γ dg dh rg rh hb hc sum
  apply const
  rw [eq]
  exact constant_product P g h (constant_terms P g i β rg a) (constant_terms P h j γ rh b)

/-- ring.reduction.false-eisenstein-full-degree, claim tested in witness steps 1–3.
The top coefficient forces a nonzero product, hence both factors are nonzero. -/
def FullDegreeClaim (R : Type u) [CommRing R] : Prop :=
  ∀ (P : Ideal R), P.IsPrime → ∀ (n : ℕ) (f : R[X]), f.natDegree ≤ n →
    f.coeff n ∉ P → (∀ i, i < n → f.coeff i ∈ P) →
    ∀ g h : R[X], g ≠ 0 → h ≠ 0 → g.natDegree < n → h.natDegree < n → f = g * h →
    red P g = C (Ideal.Quotient.mk P g.leadingCoeff) * X ^ g.natDegree ∧
    red P h = C (Ideal.Quotient.mk P h.leadingCoeff) * X ^ h.natDegree

/-- ring.reduction.false-eisenstein-full-degree.witness, closing domain remark. -/
theorem full_degree_over_domain (R : Type u) [CommRing R] [IsDomain R] : FullDegreeClaim R := by
  intro P hP n f hf top low g h ng nh _ _ eq
  have deg : g.natDegree + h.natDegree = n := by
    rw [← natDegree_mul ng nh, ← eq]
    exact le_antisymm hf (le_natDegree_of_ne_zero (fun z => top (z.symm ▸ P.zero_mem)))
  let : IsDomain (R ⧸ P) := domainLaws P hP
  obtain ⟨i, j, β, γ, hb, hc, rg, rh, sum⟩ := single_terms _ _ _ n
    (mt Ideal.Quotient.eq_zero_iff_mem.mp top) (reduce P n f g h hf low eq)
  obtain ⟨a, b⟩ := survives P g i β rg hb
  obtain ⟨c, d⟩ := survives P h j γ rh hc
  have ig := le_natDegree_of_ne_zero b
  have jh := le_natDegree_of_ne_zero d
  have ei : i = g.natDegree := by omega
  have ej : j = h.natDegree := by omega
  subst i j
  rw [coeff_natDegree] at a c
  rw [a, c]
  exact ⟨rg, rh⟩

/-- ring.reduction.false-eisenstein-full-degree.witness, steps 1–3 and constant remark. -/
def SquareFacts (R : Type u) [CommRing R] : Prop :=
  let P := Ideal.span ({2} : Set R)
  let f := (X ^ 4 : R[X])
  let g := (C 2 * X ^ 3 + X ^ 2 : R[X])
  P.IsPrime ∧ f.natDegree = 4 ∧ f.coeff 4 ∉ P ∧ (∀ i, i < 4 → f.coeff i ∈ P) ∧
    g * g = f ∧ g.natDegree = 3 ∧ g.leadingCoeff = 2 ∧ red P g = X ^ 2 ∧
    red P g ≠ C (Ideal.Quotient.mk P g.leadingCoeff) * X ^ g.natDegree ∧
    C (Ideal.Quotient.mk P g.leadingCoeff) * X ^ g.natDegree = 0 ∧ f.coeff 0 ∈ P ^ 2

/-- ring.reduction.false-eisenstein-full-degree.witness, steps 1–3 in any copy of ℤ/4ℤ. -/
private theorem squareFactsOfEquiv (e : R ≃+* ZMod 4) : SquareFacts R := by
  let P := Ideal.span ({2} : Set R)
  let f := (X ^ 4 : R[X])
  let g := (C 2 * X ^ 3 + X ^ 2 : R[X])
  -- Step 1
  have two : (2 : R) ≠ 0 := by
    intro z
    have a := congrArg e z
    rw [map_ofNat, map_zero] at a
    exact (by decide : (2 : ZMod 4) ≠ 0) a
  let : Nontrivial R := ⟨2, 0, two⟩
  have mem (x : R) : x ∈ P ↔ e x = 0 ∨ e x = 2 := by
    rw [Ideal.mem_span_singleton']
    constructor
    · rintro ⟨a, rfl⟩
      rw [map_mul, map_ofNat]
      exact (by decide : ∀ t : ZMod 4, t * 2 = 0 ∨ t * 2 = 2) (e a)
    · rintro (a | a)
      · exact ⟨0, e.injective (by rw [zero_mul, map_zero, a])⟩
      · exact ⟨1, e.injective (by rw [one_mul, map_ofNat, a])⟩
  have outside : (1 : R) ∉ P := by
    rw [mem, map_one]
    decide
  -- ring.reduction.false-eisenstein-full-degree.witness, step 1: the complement of P.
  have classify : ∀ t : ZMod 4, ¬ (t = 0 ∨ t = 2) ↔ t = 1 ∨ t = 3 := by decide
  have prod11 : (1 : ZMod 4) * 1 = 1 := by decide
  have prod13 : (1 : ZMod 4) * 3 = 3 := by decide
  have prod31 : (3 : ZMod 4) * 1 = 3 := by decide
  have prod33 : (3 : ZMod 4) * 3 = 1 := by decide
  have prime : P.IsPrime := by
    refine ⟨fun ht => outside (ht.symm ▸ (Submodule.mem_top : (1 : R) ∈ (⊤ : Ideal R))), ?_⟩
    intro x y
    contrapose
    rw [not_or, mem, mem, mem, map_mul, classify, classify, classify]
    rintro ⟨hx | hx, hy | hy⟩ <;> rw [hx, hy]
    · exact .inl prod11
    · exact .inr prod13
    · exact .inr prod31
    · exact .inl prod33
  have degreeF : f.natDegree = 4 := natDegree_X_pow 4
  have top : f.coeff 4 ∉ P := by rw [show f = X ^ 4 from rfl, coeff_X_pow_self]; exact outside
  have low (i : ℕ) (hi : i < 4) : f.coeff i ∈ P := by
    rw [show f = X ^ 4 from rfl, coeff_X_pow, ite_eq_right hi.ne]
    exact P.zero_mem
  -- Step 2
  have four : (4 : R[X]) = 0 := by
    have a : (4 : R) = 0 := e.injective (by rw [map_ofNat, map_zero]; decide)
    simpa only [map_ofNat, map_zero] using congrArg (C : R →+* R[X]) a
  have square : g * g = f := by
    unfold g f
    rw [map_ofNat]
    calc
      _ = 4 * X ^ 6 + 4 * X ^ 5 + X ^ 4 := by ring
      _ = _ := by rw [four, zero_mul, zero_mul, zero_add, zero_add]
  have degreeG : g.natDegree = 3 := by
    unfold g
    rw [natDegree_add_eq_left_of_natDegree_lt, natDegree_C_mul_X_pow _ _ two]
    rw [natDegree_X_pow, natDegree_C_mul_X_pow _ _ two]
    decide
  have lead : g.leadingCoeff = 2 := by
    rw [← coeff_natDegree, degreeG]
    unfold g
    rw [coeff_add, coeff_C_mul_X_pow, coeff_X_pow, ite_eq_left rfl,
      ite_eq_right (by decide : (3 : ℕ) ≠ 2), add_zero]
  -- Step 3
  have killed : Ideal.Quotient.mk P 2 = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self _)
  have reduced : red P g = X ^ 2 := by
    unfold red g
    rw [Polynomial.map_add, Polynomial.map_mul, map_C, killed, map_zero, zero_mul,
      zero_add, Polynomial.map_pow, map_X]
  have vanished : C (Ideal.Quotient.mk P g.leadingCoeff) * X ^ g.natDegree = 0 := by
    rw [lead, killed, map_zero, zero_mul]
  have different : red P g ≠ C (Ideal.Quotient.mk P g.leadingCoeff) * X ^ g.natDegree := by
    rw [reduced, vanished]
    intro z
    have a := congrArg (fun p : (R ⧸ P)[X] => p.coeff 2) z
    exact (quotient_domain P prime).1 (by simpa only [coeff_X_pow_self, coeff_zero] using a)
  have constant : f.coeff 0 ∈ P ^ 2 := by
    unfold f
    rw [coeff_X_pow, ite_eq_right (by decide : (0 : ℕ) ≠ 4)]
    exact Ideal.zero_mem _
  exact ⟨prime, degreeF, top, low, square, degreeG, lead, reduced, different, vanished, constant⟩

/-- ring.reduction.false-eisenstein-full-degree.witness, steps 1–3 over ℤ/4ℤ. -/
theorem square_over_four : SquareFacts (ZMod 4) := squareFactsOfEquiv (RingEquiv.refl _)

/-- ring.reduction.false-eisenstein-full-degree.witness, steps 1–3 and universal refutation. -/
theorem full_degree_fails : SquareFacts (ZMod 4) ∧
    ¬ ∀ (R : Type u) [CommRing R], FullDegreeClaim R := by
  refine ⟨square_over_four, fun allR => ?_⟩
  let S := ULift.{u} (ZMod 4)
  let g := (C 2 * X ^ 3 + X ^ 2 : S[X])
  obtain ⟨prime, deg, top, low, square, dg, _, _, different, _, _⟩ :=
    squareFactsOfEquiv (ULift.ringEquiv : S ≃+* ZMod 4)
  have ng : g ≠ 0 := by
    intro z
    change g.natDegree = 3 at dg
    rw [z, natDegree_zero] at dg
    contradiction
  have lt : g.natDegree < 4 := dg.trans_lt (by decide)
  exact different (allR S _ prime 4 _ deg.le top low g g ng ng lt lt square.symm).1

end Arche.EisensteinDivisibility
