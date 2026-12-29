import Mathlib

/-!
# Certificates for claims of the inquiry "polynomials" (batch PO3)
-/

namespace Arche.Lessons.Claims.PO3

/-! ## Weighted degrees -/

section Weighted

variable {σ : Type*} {R : Type*} [CommRing R]

/-- Each letter is multiplied by a power of a new letter, the exponent being its weight. -/
noncomputable def φ (w : σ → ℕ) : MvPolynomial σ R →ₐ[R] Polynomial (MvPolynomial σ R) :=
  MvPolynomial.aeval fun i => Polynomial.C (MvPolynomial.X i) * Polynomial.X ^ w i

theorem φ_monomial (w : σ → ℕ) (s : σ →₀ ℕ) (c : R) :
    φ w (MvPolynomial.monomial s c) =
      Polynomial.C (MvPolynomial.monomial s c) * Polynomial.X ^ Finsupp.weight w s := by
  rw [φ, MvPolynomial.aeval_monomial, MvPolynomial.monomial_eq, Finsupp.weight_apply]
  simp only [Finsupp.prod, Finsupp.sum, smul_eq_mul, mul_pow, Finset.prod_mul_distrib, ← pow_mul,
    Finset.prod_pow_eq_pow_sum, map_mul, map_prod, map_pow]
  rw [IsScalarTower.algebraMap_apply R (MvPolynomial σ R) (Polynomial (MvPolynomial σ R)),
    MvPolynomial.algebraMap_eq, Polynomial.algebraMap_eq, mul_assoc]
  simp only [mul_comm]

theorem coeff_coeff_φ (w : σ → ℕ) (P : MvPolynomial σ R) (k : ℕ) (s : σ →₀ ℕ) :
    ((φ w P).coeff k).coeff s =
      if Finsupp.weight w s = k then P.coeff s else 0 := by
  classical
  induction P using MvPolynomial.induction_on' with
  | monomial u c =>
    rw [φ_monomial, Polynomial.coeff_C_mul_X_pow]
    by_cases h : u = s
    · subst h
      by_cases hk : Finsupp.weight w u = k
      · rw [if_pos hk, if_pos hk.symm]
      · rw [if_neg hk, if_neg (Ne.symm hk)]; simp
    · have h0 : (MvPolynomial.monomial u c).coeff s = 0 := by
        rw [MvPolynomial.coeff_monomial, if_neg (Ne.symm h)]
      rw [h0, ite_self]
      split_ifs
      · exact h0
      · simp
  | add p q hp hq =>
    rw [map_add, Polynomial.coeff_add, MvPolynomial.coeff_add, hp, hq, MvPolynomial.coeff_add]
    split_ifs <;> simp

theorem le_natDegree_φ (w : σ → ℕ) {P : MvPolynomial σ R} {s : σ →₀ ℕ} (hs : s ∈ P.support) :
    Finsupp.weight w s ≤ (φ w P).natDegree := by
  apply Polynomial.le_natDegree_of_ne_zero
  intro h
  have := coeff_coeff_φ w P (Finsupp.weight w s) s
  rw [h, if_pos rfl] at this
  simp only [MvPolynomial.coeff_zero, Finsupp.zero_apply] at this
  exact MvPolynomial.mem_support_iff.1 hs this.symm

theorem φ_ne_zero (w : σ → ℕ) {P : MvPolynomial σ R} (hP : P ≠ 0) : φ w P ≠ 0 := by
  obtain ⟨s, hs⟩ := MvPolynomial.ne_zero_iff.1 hP
  intro h
  have := coeff_coeff_φ w P (Finsupp.weight w s) s
  rw [h, Polynomial.coeff_zero, if_pos rfl] at this
  simp only [MvPolynomial.coeff_zero, Finsupp.zero_apply] at this
  exact hs this.symm

/-- A monomial of the leading coefficient occurs in `P` and has the top weight. -/
theorem weight_of_mem_top (w : σ → ℕ) {P : MvPolynomial σ R} {s : σ →₀ ℕ}
    (hs : s ∈ (φ w P).leadingCoeff.support) :
    Finsupp.weight w s = (φ w P).natDegree := by
  rw [MvPolynomial.mem_support_iff, Polynomial.leadingCoeff, coeff_coeff_φ] at hs
  by_contra h
  rw [if_neg h] at hs
  exact hs rfl

end Weighted

/-! ## A square outline -/

section Square

open MvPolynomial

variable {F : Type*} [Field F]

theorem eq_of_degreeOf (i j : Fin 2) (hij : i ≠ j) (g : MvPolynomial (Fin 2) F)
    (hi : g.degreeOf i ≤ 1) (hj : g.degreeOf j = 0) :
    g = C (g.coeff 0) + C (g.coeff (Finsupp.single i 1)) * X i := by
  classical
  ext s
  rw [MvPolynomial.coeff_add, MvPolynomial.coeff_C, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_X]
  by_cases h0 : s = 0
  · subst h0
    have : (0 : Fin 2 →₀ ℕ) ≠ Finsupp.single i 1 :=
      (Finsupp.single_ne_zero.2 one_ne_zero).symm
    rw [if_pos rfl, if_neg this, mul_zero, add_zero]
  by_cases h1 : s = Finsupp.single i 1
  · rw [if_neg h0, if_pos h1, zero_add, mul_one, h1]
  rw [if_neg h0, if_neg h1, mul_zero, add_zero]
  by_contra hs
  have hs' : s ∈ g.support := mem_support_iff.2 hs
  have a1 : s i ≤ 1 := degreeOf_le_iff.1 hi s hs'
  have a2 : s j ≤ 0 := degreeOf_le_iff.1 hj.le s hs'
  have key : ∀ k : Fin 2, k = i ∨ k = j := by
    intro k; omega
  have hk : ∀ k, k ≠ i → s k = 0 := fun k hk => by
    rcases key k with h | h
    · exact absurd h hk
    · subst h; omega
  rcases Nat.le_one_iff_eq_zero_or_eq_one.1 a1 with h | h
  · apply h0
    ext k
    by_cases hki : k = i
    · subst hki; simp [h]
    · simp [hk k hki]
  · apply h1
    ext k
    by_cases hki : k = i
    · subst hki; simp [h]
    · rw [hk k hki, Finsupp.single_eq_of_ne hki]

/-- `unit-square`: for `a, b, c, d ≠ 0` in a field, `a + bX + cY + dXY` is a product of two
polynomials of positive (total) degree exactly if `ad = bc`. -/
theorem unit_square (a b c d : F) (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (hd : d ≠ 0) :
    (∃ g h : MvPolynomial (Fin 2) F, 0 < g.totalDegree ∧ 0 < h.totalDegree ∧
      C a + C b * X 0 + C c * X 1 + C d * (X 0 * X 1) = g * h) ↔ a * d = b * c := by
  classical
  set f : MvPolynomial (Fin 2) F := C a + C b * X 0 + C c * X 1 + C d * (X 0 * X 1) with hf
  have ev : ∀ x y : F, eval ![x, y] f = a + b * x + c * y + d * (x * y) := by
    intro x y; simp [hf]
  constructor
  · rintro ⟨g, h, hg, hh, e⟩
    have g0 : g ≠ 0 := by rintro rfl; simp at hg
    have h0 : h ≠ 0 := by rintro rfl; simp at hh
    have df : ∀ i : Fin 2, f.degreeOf i ≤ 1 := by
      intro i
      have hX : ∀ j : Fin 2, degreeOf i (X j : MvPolynomial (Fin 2) F) = if i = j then 1 else 0 :=
        fun j => degreeOf_X i j
      have hC : ∀ (r : F) (p : MvPolynomial (Fin 2) F), degreeOf i (C r * p) ≤ degreeOf i p :=
        fun r p => degreeOf_C_mul_le p i r
      refine (degreeOf_add_le _ _ _).trans (max_le ((degreeOf_add_le _ _ _).trans
        (max_le ((degreeOf_add_le _ _ _).trans (max_le ?_ ?_)) ?_)) ?_)
      · simp [degreeOf_C]
      · refine (hC _ _).trans ?_; rw [hX]; split_ifs <;> omega
      · refine (hC _ _).trans ?_; rw [hX]; split_ifs <;> omega
      · refine (hC _ _).trans ((degreeOf_mul_le _ _ _).trans ?_)
        rw [hX, hX]; fin_cases i <;> simp
    have sum : ∀ i : Fin 2, g.degreeOf i + h.degreeOf i ≤ 1 := by
      intro i
      rw [← degreeOf_mul_eq g0 h0, ← e]; exact df i
    have s0 := sum 0
    have s1 := sum 1
    have pos : ∀ p : MvPolynomial (Fin 2) F, 0 < p.totalDegree →
        p.degreeOf 0 ≠ 0 ∨ p.degreeOf 1 ≠ 0 := by
      intro p hp
      by_contra hcon
      rw [not_or, not_not, not_not] at hcon
      have : p.totalDegree = 0 := by
        rw [totalDegree_eq_zero_iff]
        intro m hm i
        have h2 : p.degreeOf i = 0 := by
          fin_cases i
          exacts [hcon.1, hcon.2]
        exact Nat.le_zero.1 (degreeOf_le_iff.1 h2.le m hm)
      omega
    have split : ∀ (i j : Fin 2), i ≠ j → ∀ g h : MvPolynomial (Fin 2) F,
        g.degreeOf i ≤ 1 → g.degreeOf j = 0 → h.degreeOf j ≤ 1 → h.degreeOf i = 0 →
        ∃ p q r s : F, g = C p + C q * X i ∧ h = C r + C s * X j := by
      intro i j hij g h a1 a2 a3 a4
      exact ⟨_, _, _, _, eq_of_degreeOf i j hij g a1 a2, eq_of_degreeOf j i hij.symm h a3 a4⟩
    have vals : ∀ x y : F, a + b * x + c * y + d * (x * y) = eval ![x, y] g * eval ![x, y] h := by
      intro x y; rw [← ev, e, map_mul]
    have v00 := vals 0 0
    have v10 := vals 1 0
    have v01 := vals 0 1
    have v11 := vals 1 1
    have finish : ∀ p q r s : F, a = p * r → a + b = (p + q) * r → a + c = p * (r + s) →
        a + b + c + d = (p + q) * (r + s) → a * d = b * c := by
      intro p q r s h1 h2 h3 h4
      have hb' : b = q * r := by linear_combination h2 - h1
      have hc' : c = p * s := by linear_combination h3 - h1
      have hd' : d = q * s := by linear_combination h4 - h1 - hb' - hc'
      rw [h1, hb', hc', hd']; ring
    rcases pos g hg with hx | hy
    · have hx' : h.degreeOf 0 = 0 := by omega
      have hy' : h.degreeOf 1 ≠ 0 := by
        rcases pos h hh with h' | h'
        · exact absurd hx' h'
        · exact h'
      obtain ⟨p, q, r, s, eg, eh⟩ := split 0 1 (by decide) g h (by omega) (by omega) (by omega) hx'
      simp [eg, eh] at v00 v10 v01 v11
      exact finish p q r s v00 v10 v01 (by linear_combination v11)
    · have hy' : h.degreeOf 1 = 0 := by omega
      have hx' : h.degreeOf 0 ≠ 0 := by
        rcases pos h hh with h' | h'
        · exact h'
        · exact absurd hy' h'
      obtain ⟨p, q, r, s, eg, eh⟩ := split 1 0 (by decide) g h (by omega) (by omega) (by omega) hy'
      simp [eg, eh] at v00 v10 v01 v11
      exact finish r s p q (by linear_combination v00) (by linear_combination v10)
        (by linear_combination v01) (by linear_combination v11)
  · intro had
    have hdeg : ∀ (u v : F) (i : Fin 2), v ≠ 0 → 0 < (C u + C v * X i).totalDegree := by
      intro u v i hv
      have hm : Finsupp.single i 1 ∈ (C u + C v * X i : MvPolynomial (Fin 2) F).support := by
        have h2 : Finsupp.single i 1 ≠ (0 : Fin 2 →₀ ℕ) := Finsupp.single_ne_zero.2 one_ne_zero
        rw [mem_support_iff, MvPolynomial.coeff_add, MvPolynomial.coeff_C, MvPolynomial.coeff_C_mul,
          MvPolynomial.coeff_X, if_neg h2, if_pos rfl]
        simpa using hv
      have := le_totalDegree hm
      simp at this
      omega
    refine ⟨C a + C b * X 0, C 1 + C (c / a) * X 1, hdeg _ _ _ hb, hdeg _ _ _ (div_ne_zero hc ha),
      ?_⟩
    have e1 : (C c : MvPolynomial (Fin 2) F) = C a * C (c / a) := by
      rw [← C_mul]; congr 1; field_simp
    have e2 : (C d : MvPolynomial (Fin 2) F) = C b * C (c / a) := by
      rw [← C_mul]; congr 1; field_simp; linear_combination had
    rw [hf, e1, e2, C_1]; ring

end Square

/-! ## Three cubes -/

/-- `three-cubes`: if the integers `a, b, c` differ from each other by at least `2` and
`a + b + c ≠ 1`, then `a³ + b³ + c³ - 3abc` is not a prime number; and `4, 0, -3` satisfy the
differences and give the prime `37`. -/
theorem three_cubes :
    (∀ a b c : ℤ, 2 ≤ |a - b| → 2 ≤ |b - c| → 2 ≤ |c - a| → a + b + c ≠ 1 →
      ¬ ∃ p : ℕ, p.Prime ∧ a ^ 3 + b ^ 3 + c ^ 3 - 3 * a * b * c = p) ∧
    (2 ≤ |(4 : ℤ) - 0| ∧ 2 ≤ |(0 : ℤ) - (-3)| ∧ 2 ≤ |(-3 : ℤ) - 4| ∧
      (4 : ℤ) ^ 3 + 0 ^ 3 + (-3) ^ 3 - 3 * 4 * 0 * (-3) = 37 ∧ Nat.Prime 37) ∧
    (∀ (R : Type) [CommRing R] (a b c : R),
      (!![a, b, c; c, a, b; b, c, a] : Matrix (Fin 3) (Fin 3) R).det =
          a ^ 3 + b ^ 3 + c ^ 3 - 3 * a * b * c ∧
      a ^ 3 + b ^ 3 + c ^ 3 - 3 * a * b * c =
          (a + b + c) * (a ^ 2 + b ^ 2 + c ^ 2 - a * b - b * c - c * a) ∧
      a + b + c ∣ a ^ 3 + b ^ 3 + c ^ 3 - 3 * a * b * c ∧
      (∀ ω : R, ω ^ 2 + ω + 1 = 0 →
        a ^ 2 + b ^ 2 + c ^ 2 - a * b - b * c - c * a =
          (a + b * ω + c * ω ^ 2) * (a + b * ω ^ 2 + c * ω))) ∧
    (∀ a b c : ℚ, a ^ 2 + b ^ 2 + c ^ 2 - a * b - b * c - c * a =
      1 / 2 * ((a - b) ^ 2 + (b - c) ^ 2 + (c - a) ^ 2)) ∧
    (∀ a b c : ℤ, 2 ≤ |a - b| → 2 ≤ |b - c| → 2 ≤ |c - a| →
      12 ≤ a ^ 2 + b ^ 2 + c ^ 2 - a * b - b * c - c * a) := by
  have low : ∀ a b c : ℤ, 2 ≤ |a - b| → 2 ≤ |b - c| → 2 ≤ |c - a| →
      12 ≤ a ^ 2 + b ^ 2 + c ^ 2 - a * b - b * c - c * a := by
    intro a b c h1 h2 h3
    rcases le_abs.1 h1 with x | x <;> rcases le_abs.1 h2 with y | y <;>
      rcases le_abs.1 h3 with z | z <;>
      nlinarith [mul_le_mul x y (by norm_num) (by omega), mul_le_mul y z (by norm_num) (by omega),
        mul_le_mul z x (by norm_num) (by omega)]
  have alg : ∀ (R : Type) [CommRing R] (a b c : R),
      (!![a, b, c; c, a, b; b, c, a] : Matrix (Fin 3) (Fin 3) R).det =
          a ^ 3 + b ^ 3 + c ^ 3 - 3 * a * b * c ∧
      a ^ 3 + b ^ 3 + c ^ 3 - 3 * a * b * c =
          (a + b + c) * (a ^ 2 + b ^ 2 + c ^ 2 - a * b - b * c - c * a) ∧
      a + b + c ∣ a ^ 3 + b ^ 3 + c ^ 3 - 3 * a * b * c ∧
      (∀ ω : R, ω ^ 2 + ω + 1 = 0 →
        a ^ 2 + b ^ 2 + c ^ 2 - a * b - b * c - c * a =
          (a + b * ω + c * ω ^ 2) * (a + b * ω ^ 2 + c * ω)) := by
    intro R _ a b c
    have e : a ^ 3 + b ^ 3 + c ^ 3 - 3 * a * b * c =
        (a + b + c) * (a ^ 2 + b ^ 2 + c ^ 2 - a * b - b * c - c * a) := by ring
    refine ⟨?_, e, ⟨_, e⟩, fun ω hω => ?_⟩
    · rw [Matrix.det_fin_three]
      simp
      ring
    · linear_combination (-(b ^ 2 * (ω - 1)) - c ^ 2 * (ω - 1) - a * b - a * c
        - b * c * (ω ^ 2 - ω + 1)) * hω
  refine ⟨?_, ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩, alg,
    fun a b c => by ring, low⟩
  rintro a b c h1 h2 h3 hs ⟨p, hp, e⟩
  set Q : ℤ := a ^ 2 + b ^ 2 + c ^ 2 - a * b - b * c - c * a with hQ
  have hQ12 : 12 ≤ Q := low a b c h1 h2 h3
  have e' : (a + b + c) * Q = p := by rw [← e, hQ]; ring
  have hpos : (0 : ℤ) < p := by exact_mod_cast hp.pos
  have hspos : 0 < a + b + c := by
    by_contra hn
    have : (a + b + c) * Q ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (by omega) (by omega)
    omega
  have en : (a + b + c).natAbs * Q.natAbs = p := by
    rw [← Int.natAbs_mul, e', Int.natAbs_natCast]
  rw [← en, Nat.prime_mul_iff] at hp
  rcases hp with ⟨_, h⟩ | ⟨_, h⟩
  · omega
  · omega

/-! ## Mirrored with a minus -/

/-- `mirrored-with-a-minus`: over a commutative ring, with zeros on the diagonal and
`a_ji = -a_ij`, the determinant is `0` for three rows and the square of
`a₁₂a₃₄ - a₁₃a₂₄ + a₁₄a₂₃` for four. -/
theorem mirrored_with_a_minus {R : Type*} [CommRing R] :
    (∀ A : Matrix (Fin 3) (Fin 3) R, (∀ i, A i i = 0) → (∀ i j, A j i = -A i j) → A.det = 0) ∧
    (∀ A : Matrix (Fin 4) (Fin 4) R, (∀ i, A i i = 0) → (∀ i j, A j i = -A i j) →
      A.det = (A 0 1 * A 2 3 - A 0 2 * A 1 3 + A 0 3 * A 1 2) ^ 2) := by
  constructor
  · intro A h0 h
    rw [Matrix.det_fin_three]
    simp only [h0, h 0 1, h 0 2, h 1 2]
    ring
  · intro A h0 h
    rw [Matrix.det_succ_row_zero]
    simp [Fin.sum_univ_succ, Matrix.det_fin_three, Fin.succAbove,
      h0, h 0 1, h 0 2, h 0 3, h 1 2, h 1 3, h 2 3]
    ring

/-! ## The determinant holds together -/

section Det

open MvPolynomial

/-- For `n ≥ 1` and a field `F`, the determinant of the `n × n` matrix of independent letters is not
a product of two polynomials of positive degree. -/
theorem determinant_no_split (n : ℕ) (hn : 1 ≤ n) (F : Type*) [Field F] :
    ¬ ∃ g h : MvPolynomial (Fin n × Fin n) F, 0 < g.totalDegree ∧ 0 < h.totalDegree ∧
      (Matrix.mvPolynomialX (Fin n) (Fin n) F).det = g * h := by
  classical
  rintro ⟨g, h, hg, hh, e⟩
  set D := (Matrix.mvPolynomialX (Fin n) (Fin n) F).det with hD
  have g0 : g ≠ 0 := by rintro rfl; simp at hg
  have h0 : h ≠ 0 := by rintro rfl; simp at hh
  -- the monomials of the determinant
  have mono : ∀ s ∈ D.support, ∃ τ : Equiv.Perm (Fin n),
      ∀ r c, s (r, c) = if τ c = r then 1 else 0 := by
    intro s hs
    rw [hD, Matrix.det_apply] at hs
    obtain ⟨τ, _, hτ⟩ := Finset.mem_biUnion.1 (support_sum hs)
    refine ⟨τ, fun r c => ?_⟩
    have hp : (∏ i, Matrix.mvPolynomialX (Fin n) (Fin n) F (τ i) i) =
        monomial (∑ i, Finsupp.single (τ i, i) 1) (1 : F) := by
      rw [monomial_sum_one]; rfl
    rw [hp] at hτ
    have hτ' := support_smul hτ
    have := Finset.mem_singleton.1 (support_monomial_subset hτ')
    rw [this, sum_apply, Finset.sum_eq_single c]
    · simp [Finsupp.single_apply, eq_comm]
    · intro b _ hb
      exact Finsupp.single_eq_of_ne (fun h => hb (Prod.ext_iff.1 h).2.symm)
    · simp
  have le1 : ∀ v, D.degreeOf v ≤ 1 := by
    intro v
    rw [degreeOf_le_iff]
    intro s hs
    obtain ⟨τ, hτ⟩ := mono s hs
    rw [show v = (v.1, v.2) from rfl, hτ]
    split_ifs <;> omega
  -- each letter occurs
  have occ : ∀ v, D.degreeOf v ≠ 0 := by
    rintro ⟨r, c⟩ h0
    set τ : Equiv.Perm (Fin n) := Equiv.swap c r with hτ
    set x : Fin n × Fin n → F := fun p => if τ p.2 = p.1 then 1 else 0 with hx
    set y : Fin n × Fin n → F := Function.update x (r, c) 0 with hy
    have hxy : eval x D = eval y D := by
      apply eval₂Hom_congr' rfl _ rfl
      intro i hi _
      rw [hy, Function.update_of_ne]
      rintro rfl
      rw [mem_vars_iff_mem_support] at hi
      obtain ⟨d, hd, hid⟩ := hi
      exact Finsupp.mem_support_iff.1 hid (Nat.le_zero.1 (degreeOf_le_iff.1 h0.le d hd))
    have ex : ∀ z : Fin n × Fin n → F,
        eval z D = (Matrix.of fun i j => z (i, j)).det := by
      intro z
      rw [hD, RingHom.map_det]
      congr 1
      ext i j
      simp [Matrix.mvPolynomialX]
    have hy0 : eval y D = 0 := by
      rw [ex]
      apply Matrix.det_eq_zero_of_column_eq_zero c
      intro i
      rw [Matrix.of_apply, hy]
      by_cases hi : i = r
      · subst hi; simp
      · rw [Function.update_of_ne (fun h => hi (Prod.ext_iff.1 h).1), hx]
        have : τ c = r := by simp [hτ]
        simp [this, Ne.symm hi]
    have hx1 : eval x D ≠ 0 := by
      rw [ex]
      have : (Matrix.of fun i j => x (i, j)) =
          (Equiv.Perm.permMatrix F τ⁻¹) := by
        ext i j
        simp [hx, Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, Equiv.toPEquiv_apply,
          Equiv.symm_apply_eq, eq_comm]
        simp only [Equiv.eq_symm_apply, eq_comm]
      rw [this, Matrix.det_permutation]
      rcases Int.units_eq_one_or (Equiv.Perm.sign τ⁻¹) with h | h <;> rw [h] <;> simp
    exact hx1 (hxy.trans hy0)
  have sum : ∀ v, g.degreeOf v + h.degreeOf v = 1 := by
    intro v
    rw [← degreeOf_mul_eq g0 h0, ← e]
    have := le1 v
    have := occ v
    omega
  -- two letters of one line cannot be separated
  have line : ∀ p q : MvPolynomial (Fin n × Fin n) F, p ≠ 0 → q ≠ 0 → D = p * q →
      ∀ v v' : Fin n × Fin n, v ≠ v' → (v.1 = v'.1 ∨ v.2 = v'.2) →
      p.degreeOf v ≠ 0 → q.degreeOf v' ≠ 0 → False := by
    intro p q p0 q0 epq v v' hne hl hp hq
    set w : Fin n × Fin n → ℕ := fun u => (if u = v then 1 else 0) + (if u = v' then 1 else 0)
      with hw
    have wt : ∀ s : Fin n × Fin n →₀ ℕ, Finsupp.weight w s = s v + s v' := by
      intro s
      rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (fun _ => by simp)]
      simp only [hw, smul_eq_mul, mul_add, mul_ite, mul_one, mul_zero, Finset.sum_add_distrib,
        Finset.sum_ite_eq', Finset.mem_univ, if_true]
    have big : ∀ (p : MvPolynomial (Fin n × Fin n) F) (u : Fin n × Fin n), p.degreeOf u ≠ 0 →
        (u = v ∨ u = v') → 1 ≤ (φ w p).natDegree := by
      intro p u hu hv
      have : ∃ s ∈ p.support, s u ≠ 0 := by
        by_contra hc
        apply hu
        refine Nat.le_zero.1 (degreeOf_le_iff.2 fun s hs => Nat.le_zero.2 ?_)
        by_contra h
        exact hc ⟨s, hs, h⟩
      obtain ⟨s, hs, hsu⟩ := this
      have := le_natDegree_φ w hs
      rw [wt] at this
      rcases hv with rfl | rfl <;> omega
    have bp := big p v hp (Or.inl rfl)
    have bq := big q v' hq (Or.inr rfl)
    have top : (φ w D).leadingCoeff ≠ 0 := by
      rw [Polynomial.leadingCoeff_ne_zero, epq, map_mul]
      exact mul_ne_zero (φ_ne_zero w p0) (φ_ne_zero w q0)
    obtain ⟨s, hs⟩ := MvPolynomial.ne_zero_iff.1 top
    have hs' := mem_support_iff.2 hs
    have hw2 := weight_of_mem_top w hs'
    rw [epq, map_mul, Polynomial.natDegree_mul (φ_ne_zero w p0) (φ_ne_zero w q0), wt] at hw2
    have hsD : s ∈ D.support := by
      rw [mem_support_iff]
      rw [Polynomial.leadingCoeff, coeff_coeff_φ] at hs
      split_ifs at hs
      · exact hs
      · exact absurd rfl hs
    obtain ⟨τ, hτ⟩ := mono s hsD
    have a : s v + s v' ≤ 1 := by
      obtain ⟨r, c⟩ := v
      obtain ⟨r', c'⟩ := v'
      rw [hτ, hτ]
      split_ifs with h1 h2
      · exfalso
        apply hne
        rcases hl with hr | hc
        · simp only at hr
          subst hr
          have : c = c' := τ.injective (h1.trans h2.symm)
          rw [this]
        · simp only at hc
          subst hc
          rw [← h1, ← h2]
      all_goals omega
    omega
  have eh : D = h * g := by rw [e, mul_comm]
  have main : ∀ p q : MvPolynomial (Fin n × Fin n) F, p ≠ 0 → q ≠ 0 → D = p * q →
      (∀ v, p.degreeOf v + q.degreeOf v = 1) → p.degreeOf (⟨0, hn⟩, ⟨0, hn⟩) ≠ 0 →
      q.totalDegree = 0 := by
    intro p q p0 q0 epq s hp
    have step : ∀ v v' : Fin n × Fin n, (v.1 = v'.1 ∨ v.2 = v'.2) → p.degreeOf v ≠ 0 →
        p.degreeOf v' ≠ 0 := by
      intro v v' hl hv hc
      by_cases hvv : v = v'
      · subst hvv; exact hv hc
      have := s v'
      exact line p q p0 q0 epq v v' hvv hl hv (by omega)
    have all : ∀ v, q.degreeOf v = 0 := by
      intro v
      have h1 := step (⟨0, hn⟩, ⟨0, hn⟩) (⟨0, hn⟩, v.2) (Or.inl rfl) hp
      have h2 := step (⟨0, hn⟩, v.2) v (Or.inr rfl) h1
      have := s v
      omega
    rw [totalDegree_eq_zero_iff]
    intro m hm i
    exact Nat.le_zero.1 (degreeOf_le_iff.1 (all i).le m hm)
  by_cases hc : g.degreeOf (⟨0, hn⟩, ⟨0, hn⟩) = 0
  · have := sum (⟨0, hn⟩, ⟨0, hn⟩)
    have := main h g h0 g0 eh (fun v => by rw [add_comm]; exact sum v) (by omega)
    omega
  · have := main g h g0 h0 e sum hc
    omega

/-- `determinant-holds`: for `n ≥ 1` and a field `F`, the determinant of the `n × n` matrix of
independent letters is irreducible, and it is not a product of two polynomials of positive
degree. -/
theorem determinant_holds (n : ℕ) (hn : 1 ≤ n) (F : Type*) [Field F] :
    Irreducible (Matrix.mvPolynomialX (Fin n) (Fin n) F).det ∧
    ¬ ∃ g h : MvPolynomial (Fin n × Fin n) F, 0 < g.totalDegree ∧ 0 < h.totalDegree ∧
      (Matrix.mvPolynomialX (Fin n) (Fin n) F).det = g * h := by
  classical
  have ns := determinant_no_split n hn F
  refine ⟨?_, ns⟩
  set D := (Matrix.mvPolynomialX (Fin n) (Fin n) F).det with hD
  have D0 : D ≠ 0 := Matrix.det_mvPolynomialX_ne_zero (Fin n) F
  have unit : ∀ p : MvPolynomial (Fin n × Fin n) F, p ≠ 0 → p.totalDegree = 0 → IsUnit p := by
    intro p p0 hp
    rw [totalDegree_eq_zero_iff_eq_C] at hp
    have c0 : p.coeff 0 ≠ 0 := by
      intro h
      apply p0
      rw [hp, h, C_0]
    rw [hp]
    exact (isUnit_iff_ne_zero.2 c0).map C
  have Dd : D.totalDegree ≠ 0 := by
    intro h
    rw [totalDegree_eq_zero_iff_eq_C] at h
    have ex : ∀ z : Fin n × Fin n → F, eval z D = (Matrix.of fun i j => z (i, j)).det := by
      intro z
      rw [hD, RingHom.map_det]
      congr 1
      ext i j
      simp [Matrix.mvPolynomialX]
    have h1 := ex (fun p => if p.1 = p.2 then 1 else 0)
    have h0 := ex (fun _ => 0)
    have m1 : (Matrix.of fun i j : Fin n => if i = j then (1 : F) else 0) = 1 := by
      ext i j
      simp [Matrix.one_apply]
    have m0 : (Matrix.of fun _ _ : Fin n => (0 : F)) = 0 := by
      ext i j
      simp
    have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
    rw [h, eval_C] at h1 h0
    rw [m1, Matrix.det_one] at h1
    rw [m0, Matrix.det_zero] at h0
    exact one_ne_zero (h1.symm.trans h0)
  refine ⟨fun h => ?_, fun g h e => ?_⟩
  · exact Dd (MvPolynomial.isUnit_iff_totalDegree_of_isReduced.1 h).2
  · have g0 : g ≠ 0 := by
      rintro rfl
      exact D0 (by rw [e, zero_mul])
    have h0 : h ≠ 0 := by
      rintro rfl
      exact D0 (by rw [e, mul_zero])
    by_cases hg : g.totalDegree = 0
    · exact Or.inl (unit g g0 hg)
    by_cases hh : h.totalDegree = 0
    · exact Or.inr (unit h h0 hh)
    exact absurd ⟨g, h, Nat.pos_of_ne_zero hg, Nat.pos_of_ne_zero hh, e⟩ ns

end Det

/-! ## One less than a product -/

open Polynomial in
/-- `one-less`: for distinct integers `a₁, …, aₙ` with `n ≥ 1`, `∏ (X - aᵢ) - 1` is not a product
of two polynomials of positive degree in `ℤ[X]`. -/
theorem one_less (n : ℕ) (hn : 1 ≤ n) (a : Fin n → ℤ) (ha : Function.Injective a) :
    ¬ ∃ g h : ℤ[X], 0 < g.natDegree ∧ 0 < h.natDegree ∧ (∏ i, (X - C (a i))) - 1 = g * h := by
  rintro ⟨g, h, hg, hh, e⟩
  have g0 : g ≠ 0 := by rintro rfl; simp at hg
  have h0 : h ≠ 0 := by rintro rfl; simp at hh
  set P : ℤ[X] := ∏ i, (X - C (a i)) with hP
  have Pm : P.Monic := monic_prod_of_monic _ _ fun i _ => monic_X_sub_C _
  have Pd : P.natDegree = n := by rw [hP, natDegree_finsetProd_X_sub_C_eq_card]; simp
  have h1P : (1 : ℤ[X]).degree < P.degree := by
    rw [degree_one, degree_eq_natDegree Pm.ne_zero, Pd]; exact_mod_cast hn
  have fm : (P - 1).Monic := Pm.sub_of_left h1P
  have fd : (P - 1).natDegree = n := by
    rw [← C_1, natDegree_sub_C, Pd]
  have dsum : g.natDegree + h.natDegree = n := by
    rw [← natDegree_mul g0 h0, ← e, fd]
  have val : ∀ i, (g + h).eval (a i) = 0 := by
    intro i
    have hPi : P.eval (a i) = 0 := by
      rw [hP, eval_prod]
      exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp)
    have := congrArg (eval (a i)) e
    rw [eval_sub, hPi, eval_one, eval_mul, zero_sub] at this
    rcases Int.mul_eq_neg_one_iff_eq_one_or_neg_one.1 this.symm with ⟨x, y⟩ | ⟨x, y⟩ <;>
      simp [eval_add, x, y]
  have zero : g + h = 0 := by
    refine eq_zero_of_natDegree_lt_card_of_eval_eq_zero (g + h) ha val ?_
    rw [Fintype.card_fin]
    exact lt_of_le_of_lt (natDegree_add_le _ _) (max_lt (by omega) (by omega))
  have hh' : h = -g := eq_neg_of_add_eq_zero_right zero
  have lc := fm.leadingCoeff
  rw [e, hh', mul_neg, leadingCoeff_neg, leadingCoeff_mul] at lc
  nlinarith [mul_self_nonneg g.leadingCoeff]

/-! ## Powers of three -/

/-- `powers-of-three`: if `n ≥ 1` and `4ⁿ + 2ⁿ + 1` is prime, then `n` is a power of `3`. -/
theorem powers_of_three :
    (∀ n : ℕ, 1 ≤ n → (4 ^ n + 2 ^ n + 1).Prime → ∃ k, n = 3 ^ k) ∧
    (4 ^ 1 + 2 ^ 1 + 1 = 7 ∧ Nat.Prime 7) ∧ (4 ^ 3 + 2 ^ 3 + 1 = 73 ∧ Nat.Prime 73) ∧
    (4 ^ 9 + 2 ^ 9 + 1 = 262657 ∧ Nat.Prime 262657) := by
  refine ⟨?_, by norm_num, by norm_num, by norm_num⟩
  intro n hn hp
  obtain ⟨k, m, h3, e⟩ := Nat.exists_eq_pow_mul_and_not_dvd (n := n) (by omega) 3 (by norm_num)
  by_cases hm : m = 1
  · exact ⟨k, by rw [e, hm, mul_one]⟩
  exfalso
  have hm0 : m ≠ 0 := by rintro rfl; simp at h3
  have hm2 : 2 ≤ m := by omega
  set x := 2 ^ (3 ^ k) with hx
  have hx2 : 2 ≤ x := by
    rw [hx]; exact le_self_pow₀ (by norm_num) (pow_ne_zero _ (by norm_num))
  have hN : 4 ^ n + 2 ^ n + 1 = (x ^ m) ^ 2 + x ^ m + 1 := by
    have h2 : x ^ m = 2 ^ n := by rw [hx, ← pow_mul, ← e]
    rw [h2, ← pow_mul, mul_comm n, pow_mul]; norm_num
  set d := x ^ 2 + x + 1 with hd
  have hdvd : d ∣ (x ^ m) ^ 2 + x ^ m + 1 := by
    rw [← ZMod.natCast_eq_zero_iff]
    have h0 : (x : ZMod d) ^ 2 + (x : ZMod d) + 1 = 0 := by
      have : ((d : ℕ) : ZMod d) = 0 := ZMod.natCast_self d
      rw [hd] at this ⊢; push_cast at this ⊢; exact this
    have h1 : (x : ZMod d) ^ 3 = 1 := by linear_combination ((x : ZMod d) - 1) * h0
    have hr : (x : ZMod d) ^ m = (x : ZMod d) ^ (m % 3) := by
      conv_lhs => rw [← Nat.div_add_mod m 3, pow_add, pow_mul, h1, one_pow, one_mul]
    push_cast
    rw [hr]
    have : m % 3 = 1 ∨ m % 3 = 2 := by omega
    rcases this with h | h <;> rw [h]
    · linear_combination h0
    · linear_combination h0 + (x : ZMod d) * h1
  rw [← hN] at hdvd
  have hlt : d < 4 ^ n + 2 ^ n + 1 := by
    rw [hN, hd]
    have h1 : x ^ 2 ≤ x ^ m := Nat.pow_le_pow_right (by omega) hm2
    have h2 : x < x ^ 2 := by nlinarith
    have h3' : x ^ m ≤ (x ^ m) ^ 2 := le_self_pow₀ (Nat.one_le_pow _ _ (by omega)) (by norm_num)
    omega
  have hd1 : d ≠ 1 := by rw [hd]; omega
  rcases hp.eq_one_or_self_of_dvd d hdvd with h | h
  · exact hd1 h
  · omega

/-! ## Two letters apart -/

section Apart

variable {F : Type*} [Field F]

/-- The image of `f(Xᵢ)` under the weighting, with its degree and leading coefficient. -/
theorem φ_aeval_X (w : Fin 2 → ℕ) (i : Fin 2) (hw : 0 < w i) (f : Polynomial F)
    (hf : 0 < f.natDegree) :
    (φ w (Polynomial.aeval (MvPolynomial.X i : MvPolynomial (Fin 2) F) f)).natDegree =
        f.natDegree * w i ∧
      (φ w (Polynomial.aeval (MvPolynomial.X i : MvPolynomial (Fin 2) F) f)).leadingCoeff =
        MvPolynomial.C f.leadingCoeff * MvPolynomial.X i ^ f.natDegree := by
  set q : Polynomial (MvPolynomial (Fin 2) F) :=
    Polynomial.C (MvPolynomial.X i) * Polynomial.X ^ w i with hq
  have e : φ w (Polynomial.aeval (MvPolynomial.X i : MvPolynomial (Fin 2) F) f) =
      (f.map (MvPolynomial.C : F →+* MvPolynomial (Fin 2) F)).comp q := by
    rw [← Polynomial.aeval_algHom_apply,
      show φ w (MvPolynomial.X i : MvPolynomial (Fin 2) F) = q by rw [φ, MvPolynomial.aeval_X],
      Polynomial.comp, Polynomial.eval₂_map, Polynomial.aeval_def]
    congr 1
  have qd : q.natDegree = w i :=
    Polynomial.natDegree_C_mul_X_pow _ _ (MvPolynomial.X_ne_zero i)
  have ql : q.leadingCoeff = MvPolynomial.X i := Polynomial.leadingCoeff_C_mul_X_pow _ _
  have hinj : Function.Injective (MvPolynomial.C : F →+* MvPolynomial (Fin 2) F) :=
    MvPolynomial.C_injective (Fin 2) F
  rw [e]
  constructor
  · rw [Polynomial.natDegree_comp, Polynomial.natDegree_map_eq_of_injective hinj, qd]
  · rw [Polynomial.leadingCoeff_comp (by omega), Polynomial.leadingCoeff_map_of_injective hinj,
      Polynomial.natDegree_map_eq_of_injective hinj, ql]

/-- `two-letters-apart`: if `f, g` over a field have coprime degrees `a, b ≥ 1`, then
`f(X) + g(Y)` is irreducible in `F[X, Y]`. -/
theorem two_letters_apart (f g : Polynomial F) (ha : 1 ≤ f.natDegree) (hb : 1 ≤ g.natDegree)
    (hab : Nat.Coprime f.natDegree g.natDegree) :
    Irreducible (Polynomial.aeval (MvPolynomial.X 0 : MvPolynomial (Fin 2) F) f +
      Polynomial.aeval (MvPolynomial.X 1 : MvPolynomial (Fin 2) F) g) := by
  classical
  set a := f.natDegree with had
  set b := g.natDegree with hbd
  set S := Polynomial.aeval (MvPolynomial.X 0 : MvPolynomial (Fin 2) F) f +
      Polynomial.aeval (MvPolynomial.X 1 : MvPolynomial (Fin 2) F) g with hS
  set w : Fin 2 → ℕ := ![b, a] with hw
  have w0 : w 0 = b := rfl
  have w1 : w 1 = a := rfl
  have f0 : f.leadingCoeff ≠ 0 :=
    Polynomial.leadingCoeff_ne_zero.2 (by rintro rfl; simp [a] at ha)
  have g0 : g.leadingCoeff ≠ 0 :=
    Polynomial.leadingCoeff_ne_zero.2 (by rintro rfl; simp [b] at hb)
  obtain ⟨d1, l1⟩ := φ_aeval_X w 0 (by rw [w0]; omega) f (by omega)
  obtain ⟨d2, l2⟩ := φ_aeval_X w 1 (by rw [w1]; omega) g (by omega)
  rw [← had, w0] at d1
  rw [← hbd, w1] at d2
  rw [← had] at l1
  rw [← hbd] at l2
  set T : MvPolynomial (Fin 2) F := MvPolynomial.C f.leadingCoeff * MvPolynomial.X 0 ^ a +
    MvPolynomial.C g.leadingCoeff * MvPolynomial.X 1 ^ b with hT
  have ψY : MvPolynomial.aeval (![0, Polynomial.X] : Fin 2 → Polynomial F) T =
      Polynomial.C g.leadingCoeff * Polynomial.X ^ b := by
    simp [hT, zero_pow (by omega : a ≠ 0)]
  have ψX : MvPolynomial.aeval (![Polynomial.X, 0] : Fin 2 → Polynomial F) T =
      Polynomial.C f.leadingCoeff * Polynomial.X ^ a := by
    simp [hT, zero_pow (by omega : b ≠ 0)]
  have T0 : T ≠ 0 := by
    intro h
    rw [h, map_zero] at ψY
    exact mul_ne_zero (Polynomial.C_ne_zero.2 g0) (pow_ne_zero _ Polynomial.X_ne_zero) ψY.symm
  have hdeq : (φ w (Polynomial.aeval (MvPolynomial.X 0 : MvPolynomial (Fin 2) F) f)).degree =
      (φ w (Polynomial.aeval (MvPolynomial.X 1 : MvPolynomial (Fin 2) F) g)).degree := by
    rw [Polynomial.degree_eq_natDegree, Polynomial.degree_eq_natDegree, d1, d2, mul_comm]
    · exact Polynomial.ne_zero_of_natDegree_gt (n := 0) (by rw [d2]; positivity)
    · exact Polynomial.ne_zero_of_natDegree_gt (n := 0) (by rw [d1]; positivity)
  have hlc : (φ w (Polynomial.aeval (MvPolynomial.X 0 : MvPolynomial (Fin 2) F) f)).leadingCoeff +
      (φ w (Polynomial.aeval (MvPolynomial.X 1 : MvPolynomial (Fin 2) F) g)).leadingCoeff ≠ 0 := by
    rw [l1, l2]; exact T0
  have Sl : (φ w S).leadingCoeff = T := by
    rw [hS, map_add, Polynomial.leadingCoeff_add_of_degree_eq hdeq hlc, l1, l2]
  have Sd : (φ w S).natDegree = a * b := by
    rw [hS, map_add]
    have := Polynomial.degree_add_eq_of_leadingCoeff_add_ne_zero hlc
    rw [← hdeq, max_self] at this
    rw [Polynomial.natDegree_eq_of_degree_eq this, d1]
  have zero_deg : ∀ P : MvPolynomial (Fin 2) F, (φ w P).natDegree = 0 → P.totalDegree = 0 := by
    intro P hP
    rw [MvPolynomial.totalDegree_eq_zero_iff]
    intro s hs i
    have h := le_natDegree_φ w hs
    rw [hP, Nat.le_zero] at h
    by_contra hsi
    have := Finsupp.le_weight_of_ne_zero' w hsi
    have wi : 0 < w i := by
      fin_cases i
      exacts [hb, ha]
    omega
  have S0 : S ≠ 0 := by
    intro h
    rw [h, map_zero, Polynomial.natDegree_zero] at Sd
    have : 0 < a * b := Nat.mul_pos ha hb
    omega
  constructor
  · intro hu
    have := (hu.map (φ w)).map (Polynomial.evalRingHom (0 : MvPolynomial (Fin 2) F))
    have h1 := (MvPolynomial.isUnit_iff_totalDegree_of_isReduced.1 hu).2
    have h2 : (φ w S).natDegree = 0 := by
      rw [MvPolynomial.totalDegree_eq_zero_iff_eq_C] at h1
      rw [h1, φ, MvPolynomial.aeval_C]
      exact Polynomial.natDegree_C _
    rw [Sd] at h2
    have : 0 < a * b := Nat.mul_pos ha hb
    omega
  · intro P Q e
    have P0 : P ≠ 0 := by rintro rfl; exact S0 (by rw [e, zero_mul])
    have Q0 : Q ≠ 0 := by rintro rfl; exact S0 (by rw [e, mul_zero])
    have dsum : (φ w P).natDegree + (φ w Q).natDegree = a * b := by
      rw [← Polynomial.natDegree_mul (φ_ne_zero w P0) (φ_ne_zero w Q0), ← map_mul, ← e, Sd]
    have prod : (φ w P).leadingCoeff * (φ w Q).leadingCoeff = T := by
      rw [← Polynomial.leadingCoeff_mul, ← map_mul, ← e, Sl]
    have key : ∀ (R R' : MvPolynomial (Fin 2) F),
        (φ w R).leadingCoeff * (φ w R').leadingCoeff = T →
        (φ w R).natDegree = 0 ∨ a * b ≤ (φ w R).natDegree := by
      intro R R' hR
      have pure : ∀ (v : Fin 2 → Polynomial F) (c : F) (m : ℕ), c ≠ 0 →
          MvPolynomial.aeval v T = Polynomial.C c * Polynomial.X ^ m →
          ∀ j : Fin 2, v j = 0 →
          ∃ s ∈ (φ w R).leadingCoeff.support, s j = 0 := by
        intro v c m hc hv j hj
        by_contra hcon
        have : MvPolynomial.aeval v (φ w R).leadingCoeff = 0 := by
          conv_lhs => rw [(φ w R).leadingCoeff.as_sum]
          rw [map_sum]
          refine Finset.sum_eq_zero fun s hs => ?_
          have hsj : s j ≠ 0 := fun h => hcon ⟨s, hs, h⟩
          rw [MvPolynomial.aeval_monomial, Finsupp.prod,
            Finset.prod_eq_zero (Finsupp.mem_support_iff.2 hsj)
              (by rw [hj, zero_pow hsj]), mul_zero]
        rw [← hR, map_mul, this, zero_mul] at hv
        exact mul_ne_zero (Polynomial.C_ne_zero.2 hc) (pow_ne_zero _ Polynomial.X_ne_zero) hv.symm
      obtain ⟨s, hs, hs0⟩ := pure _ _ _ g0 ψY 0 rfl
      obtain ⟨t, ht, ht1⟩ := pure _ _ _ f0 ψX 1 rfl
      have wt : ∀ u : Fin 2 →₀ ℕ, Finsupp.weight w u = u 0 * b + u 1 * a := by
        intro u
        rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (fun _ => by simp), Fin.sum_univ_two,
          w0, w1, smul_eq_mul, smul_eq_mul]
      have hs' := weight_of_mem_top w hs
      have ht' := weight_of_mem_top w ht
      rw [wt, hs0, zero_mul, zero_add] at hs'
      rw [wt, ht1, zero_mul, add_zero] at ht'
      have hdvd : a ∣ t 0 * b := by rw [ht', ← hs']; exact dvd_mul_left _ _
      obtain ⟨k, hk⟩ := hab.dvd_of_dvd_mul_right hdvd
      rcases Nat.eq_zero_or_pos k with h | h
      · left; rw [← ht', hk, h, mul_zero, zero_mul]
      · right; rw [← ht', hk]
        exact Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ h)
    have unit : ∀ R : MvPolynomial (Fin 2) F, R ≠ 0 → (φ w R).natDegree = 0 → IsUnit R := by
      intro R R0 h
      have := zero_deg R h
      rw [MvPolynomial.totalDegree_eq_zero_iff_eq_C] at this
      rw [this]
      refine (isUnit_iff_ne_zero.2 fun hc => R0 ?_).map MvPolynomial.C
      rw [this, hc, map_zero]
    rcases key P Q prod with h | h
    · exact Or.inl (unit P P0 h)
    · exact Or.inr (unit Q Q0 (by omega))

end Apart

end Arche.Lessons.Claims.PO3
