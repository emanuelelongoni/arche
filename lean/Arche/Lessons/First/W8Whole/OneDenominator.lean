import Mathlib
import Arche.Lessons.First.W8Whole.Minimal
import Arche.Lessons.First.W8Whole.Powers

/-!
# When a denominator is only apparent

Certifies the example `nt.whole.eg-halves` (the golden number and `(1 + √3)/2`) and
`nt.whole.false-generated.witness` (two rings of integers that are larger than the integer
polynomials in a generator).
-/

namespace Arche.Lessons.First.W8Whole.OneDenominator

open Polynomial Arche.Lessons.First.W7Extensions.OneElement
open Arche.Lessons.First.W8Whole.Minimal Arche.Lessons.First.W8Whole.Powers
open scoped IntermediateField

/-- The real square root of `d`, as a complex number. -/
noncomputable def root (d : ℕ) : ℂ := ((√(d : ℝ) : ℝ) : ℂ)

theorem root_sq (d : ℕ) : root d ^ 2 = d := by
  have h : √(d : ℝ) ^ 2 = d := Real.sq_sqrt (Nat.cast_nonneg d)
  rw [root]
  exact_mod_cast congrArg (Complex.ofReal) h

/-- If `√p` occurs with a coefficient that is not 0, the number is irrational. -/
theorem irrational {p : ℕ} (hp : p.Prime) (a : ℚ) {b : ℚ} (hb : b ≠ 0) (q : ℚ) :
    algebraMap ℚ ℂ q ≠ a + b * root p := by
  intro h
  have hb' : (b : ℝ) ≠ 0 := by exact_mod_cast hb
  have h1 : (q : ℝ) = a + b * √(p : ℝ) := by
    rw [eq_ratCast, root] at h
    exact_mod_cast h
  refine hp.irrational_sqrt.ne_rat ((q - a) / b) ?_
  push_cast
  field_simp
  linarith

/-- The golden number `φ` and its neighbour `β`. -/
noncomputable def phi : ℂ := (1 + root 5) / 2
noncomputable def beta : ℂ := (1 + root 3) / 2

theorem phi_sq : phi ^ 2 = phi + 1 := by
  have := root_sq 5
  push_cast at this
  rw [phi]; linear_combination this / 4

theorem beta_sq : beta ^ 2 = beta + 1 / 2 := by
  have := root_sq 3
  push_cast at this
  rw [beta]; linear_combination this / 4

theorem phi_irrational (q : ℚ) : algebraMap ℚ ℂ q ≠ phi := fun h =>
  irrational Nat.prime_five (1 / 2) (b := 1 / 2) (by norm_num) q
    (h.trans (by rw [phi]; push_cast; ring))

theorem beta_irrational (q : ℚ) : algebraMap ℚ ℂ q ≠ beta := fun h =>
  irrational Nat.prime_three (1 / 2) (b := 1 / 2) (by norm_num) q
    (h.trans (by rw [beta]; push_cast; ring))

/-- `X² - X - c`. -/
noncomputable def quad (c : ℚ) : ℚ[X] := X ^ 2 - X - C c

theorem quad_natDegree (c : ℚ) : (quad c).natDegree = 2 := by unfold quad; compute_degree!

theorem quad_monic (c : ℚ) : (quad c).Monic := by unfold quad; monicity!

theorem phi_minimal : Generates phi (quad 1) :=
  generates_quadratic (quad_monic 1) (quad_natDegree 1)
    (by simp [quad, phi_sq]) phi_irrational

theorem beta_minimal : Generates beta (quad (1 / 2)) :=
  generates_quadratic (quad_monic _) (quad_natDegree _)
    (by
      simp only [quad, map_sub, map_pow, aeval_X, aeval_C, beta_sq, eq_ratCast]
      push_cast; ring) beta_irrational

/-- By `nt.whole.minimal`, `φ` is an algebraic integer. -/
theorem phi_whole : IsIntegral ℤ phi := by
  refine (((minimal phi ⟨_, phi_minimal.1.ne_zero, W7Extensions.OneElement.root phi_minimal⟩).2 _
    phi_minimal).1).2 fun i => ?_
  refine ⟨(X ^ 2 - X - C 1 : ℤ[X]).coeff i, ?_⟩
  rw [← eq_intCast (Int.castRingHom ℚ), ← coeff_map]
  simp [quad]

/-- By `nt.whole.minimal`, `β` is not: the constant coefficient is `-1/2`. -/
theorem beta_not_whole : ¬ IsIntegral ℤ beta := by
  intro h
  obtain ⟨c, hc⟩ := (((minimal beta
    ⟨_, beta_minimal.1.ne_zero, W7Extensions.OneElement.root beta_minimal⟩).2 _
    beta_minimal).1).1 h 0
  have h0 : (quad (1 / 2)).coeff 0 = -(1 / 2) := by simp [quad]
  rw [h0] at hc
  have h2 : 2 * c = -1 := by exact_mod_cast (by linarith : 2 * (c : ℚ) = -1)
  omega

/-- No fraction appears in the powers of `φ`. -/
theorem phi_powers (k : ℕ) : ∃ a b : ℤ, phi ^ k = a * phi + b := by
  induction k with
  | zero => exact ⟨0, 1, by simp⟩
  | succ k ih =>
    obtain ⟨a, b, h⟩ := ih
    refine ⟨a + b, a, ?_⟩
    rw [pow_succ, h]
    push_cast
    linear_combination (a : ℂ) * phi_sq

/-- The integers `x_k`, `y_k` with `(2 + √3)^k = x_k + y_k √3`. -/
def pair : ℕ → ℤ × ℤ
  | 0 => (1, 0)
  | k + 1 => (2 * (pair k).1 + 3 * (pair k).2, (pair k).1 + 2 * (pair k).2)

theorem pair_plus (k : ℕ) : (2 + root 3) ^ k = (pair k).1 + (pair k).2 * root 3 := by
  induction k with
  | zero => simp [pair]
  | succ k ih =>
    have := root_sq 3
    push_cast at this
    rw [pow_succ, ih, pair]
    push_cast
    linear_combination ((pair k).2 : ℂ) * this

/-- The same formula for `2 - √3`. -/
theorem pair_minus (k : ℕ) : (2 - root 3) ^ k = (pair k).1 - (pair k).2 * root 3 := by
  induction k with
  | zero => simp [pair]
  | succ k ih =>
    have := root_sq 3
    push_cast at this
    rw [pow_succ, ih, pair]
    push_cast
    linear_combination ((pair k).2 : ℂ) * this

/-- Multiplying the two formulas. -/
theorem pell (k : ℕ) : (pair k).1 ^ 2 - 3 * (pair k).2 ^ 2 = 1 := by
  have h3 := root_sq 3
  push_cast at h3
  have h : (2 + root 3) ^ k * (2 - root 3) ^ k = 1 := by
    rw [← mul_pow, show (2 + root 3) * (2 - root 3) = 1 by linear_combination -h3, one_pow]
  rw [pair_plus, pair_minus] at h
  have : ((pair k).1 : ℂ) ^ 2 - 3 * ((pair k).2 : ℂ) ^ 2 = 1 := by
    linear_combination h + ((pair k).2 : ℂ) ^ 2 * h3
  exact_mod_cast this

/-- If `x_k` and `y_k` were both even or both odd, the left side would be even. -/
theorem pair_odd (k : ℕ) : Odd ((pair k).1 - (pair k).2) := by
  by_contra h
  rw [Int.not_odd_iff_even] at h
  have h1 : Even ((pair k).1 ^ 2 - 3 * (pair k).2 ^ 2) := by
    rw [show (pair k).1 ^ 2 - 3 * (pair k).2 ^ 2
      = ((pair k).1 - (pair k).2) * ((pair k).1 + (pair k).2) - 2 * (pair k).2 ^ 2 by ring]
    exact (h.mul_right _).sub (even_two_mul _)
  rw [pell] at h1
  exact absurd h1 (by decide)

/-- The coordinates of the even powers of `β`. -/
theorem beta_even (k : ℕ) : beta ^ (2 * k)
    = (((pair k).1 - (pair k).2 : ℚ) / 2 ^ k : ℚ) + ((2 * (pair k).2 : ℚ) / 2 ^ k : ℚ) * beta := by
  have h3 := root_sq 3
  push_cast at h3
  have h : beta ^ 2 = (2 + root 3) / 2 := by rw [beta]; linear_combination h3 / 4
  have h' : root 3 = 2 * beta - 1 := by rw [beta]; ring
  rw [pow_mul, h, div_pow, pair_plus, h']
  push_cast
  ring

/-- The first coordinate of `β^{2k}` has the denominator `2^k`. -/
theorem beta_den (k : ℕ) : (((pair k).1 - (pair k).2 : ℚ) / 2 ^ k).den = 2 ^ k := by
  have hc : ((pair k).1 - (pair k).2).natAbs.Coprime ((2 ^ k : ℤ)).natAbs := by
    rw [Int.natAbs_pow]
    exact Nat.Coprime.pow_right _ (Nat.coprime_two_right.2 (Int.natAbs_odd.2 (pair_odd k)))
  have := Rat.den_div_eq_of_coprime (a := (pair k).1 - (pair k).2) (b := 2 ^ k) (by positivity) hc
  push_cast at this
  exact_mod_cast this

/-- No denominator is enough for all powers of `β`. The lists `x k` are the coordinates of the
powers of `β`, as in `nt.whole.powers`. -/
theorem no_denominator (x : ℕ → Fin 2 → ℚ)
    (hx : ∀ k, beta ^ k = ∑ j, (x k j : ℂ) * beta ^ (j : ℕ)) :
    ¬ ∃ N : ℤ, 1 ≤ N ∧ ∀ k j, ∃ z : ℤ, (z : ℚ) = N * x k j := by
  rintro ⟨N, hN, h⟩
  -- take `k = N`, so that `2^k > N`
  obtain ⟨k, rfl⟩ : ∃ k : ℕ, N = k := ⟨N.toNat, by omega⟩
  obtain ⟨z, hz⟩ := h (2 * k) 0
  have h0 : x (2 * k) = ![((pair k).1 - (pair k).2 : ℚ) / 2 ^ k, (2 * (pair k).2 : ℚ) / 2 ^ k] :=
    unique beta_minimal (quad_natDegree _) (by
      rw [← hx, beta_even]
      simp [Fin.sum_univ_two])
  rw [h0, Matrix.cons_val_zero] at hz
  have hd : (((pair k).1 - (pair k).2 : ℚ) / 2 ^ k).den ∣ k := by
    set q := ((pair k).1 - (pair k).2 : ℚ) / 2 ^ k
    have h1 : z * q.den = k * q.num := by
      have := Rat.mul_den_eq_num q
      exact_mod_cast (by rw [hz, mul_assoc, this, Int.cast_natCast] : (z : ℚ) * q.den = k * q.num)
    have h2 : (q.den : ℤ) ∣ k * q.num := ⟨z, by rw [← h1, mul_comm]⟩
    exact_mod_cast (Int.isCoprime_iff_gcd_eq_one.2 (by
      simpa [Int.gcd, Nat.coprime_comm] using q.reduced.symm)).dvd_of_dvd_mul_right h2
  rw [beta_den] at hd
  exact absurd (Nat.le_of_dvd (by omega) hd) (not_le.2 Nat.lt_two_pow_self)

/-- `nt.whole.eg-halves`: the equations and minimal polynomials, the powers that are listed, and the
denominators of the even powers of `β`. -/
theorem halves :
    (phi ^ 2 = phi + 1 ∧ beta ^ 2 = beta + 1 / 2 ∧
      Generates phi (X ^ 2 - X - C 1 : ℚ[X]) ∧ Generates beta (X ^ 2 - X - C (1 / 2) : ℚ[X]) ∧
      IsIntegral ℤ phi ∧ ¬ IsIntegral ℤ beta) ∧
    (phi ^ 3 = 2 * phi + 1 ∧ phi ^ 4 = 3 * phi + 2 ∧ phi ^ 5 = 5 * phi + 3 ∧
      ∀ k : ℕ, ∃ a b : ℤ, phi ^ k = a * phi + b) ∧
    (beta ^ 3 = 3 / 2 * beta + 1 / 2 ∧ beta ^ 4 = 2 * beta + 3 / 4 ∧
      beta ^ 5 = 11 / 4 * beta + 1 ∧ beta ^ 6 = 15 / 4 * beta + 11 / 8) ∧
    (∀ k : ℕ, ∃ x y : ℤ, (2 + root 3) ^ k = x + y * root 3 ∧ x ^ 2 - 3 * y ^ 2 = 1 ∧ Odd (x - y) ∧
      beta ^ (2 * k) = (((x - y : ℚ) / 2 ^ k : ℚ) : ℂ) + ((2 * y : ℚ) / 2 ^ k : ℚ) * beta ∧
      ((x - y : ℚ) / 2 ^ k).den = 2 ^ k) ∧
    (2 + root 3) ^ 3 = 26 + 15 * root 3 ∧
    ∀ x : ℕ → Fin 2 → ℚ, (∀ k, beta ^ k = ∑ j, (x k j : ℂ) * beta ^ (j : ℕ)) →
      ¬ ∃ N : ℤ, 1 ≤ N ∧ ∀ k j, ∃ z : ℤ, (z : ℚ) = N * x k j := by
  have p3 : phi ^ 3 = 2 * phi + 1 := by linear_combination (phi + 1) * phi_sq
  have p4 : phi ^ 4 = 3 * phi + 2 := by linear_combination phi * p3 + 2 * phi_sq
  have p5 : phi ^ 5 = 5 * phi + 3 := by linear_combination phi * p4 + 3 * phi_sq
  have b3 : beta ^ 3 = 3 / 2 * beta + 1 / 2 := by linear_combination (beta + 1) * beta_sq
  have b4 : beta ^ 4 = 2 * beta + 3 / 4 := by linear_combination beta * b3 + 3 / 2 * beta_sq
  have b5 : beta ^ 5 = 11 / 4 * beta + 1 := by linear_combination beta * b4 + 2 * beta_sq
  have b6 : beta ^ 6 = 15 / 4 * beta + 11 / 8 := by linear_combination beta * b5 + 11 / 4 * beta_sq
  refine ⟨⟨phi_sq, beta_sq, phi_minimal, beta_minimal, phi_whole, beta_not_whole⟩,
    ⟨p3, p4, p5, phi_powers⟩, ⟨b3, b4, b5, b6⟩,
    fun k => ⟨_, _, pair_plus k, pell k, pair_odd k, beta_even k, beta_den k⟩, ?_, no_denominator⟩
  rw [pair_plus]
  norm_num [pair]

/-! ### Whole numbers that are not integer polynomials in the generator -/

/-- Every polynomial with integer coefficients in an algebraic integer `θ` has integer coordinates
with respect to `1, θ, …, θ^{n-1}`. -/
theorem integer_coordinates {θ : ℂ} {m : ℚ[X]} {n : ℕ} (hm : Generates θ m) (hn : m.natDegree = n)
    (hθ : IsIntegral ℤ θ) (f : ℤ[X]) : ∃ z : Fin n → ℤ, aeval θ f = ∑ j, (z j : ℂ) * θ ^ (j : ℕ) := by
  refine mem_low.1 ?_
  rw [aeval_eq_sum_range]
  exact sum_mem fun k _ => Submodule.smul_mem _ _ (step2 hm hn hθ k)

/-- `√5` is a root of `X² - 5`, and this is its minimal polynomial. -/
theorem root_five_whole : IsIntegral ℤ (root 5) :=
  ⟨X ^ 2 - C 5, monic_X_pow_sub_C 5 two_ne_zero, by simp [root_sq]⟩

/-- Since `θ² = 5`, every integer polynomial in `θ = √5` is `a + b√5`. -/
theorem root_five_poly (f : ℤ[X]) : ∃ a b : ℤ, aeval (root 5) f = a + b * root 5 := by
  induction f using Polynomial.induction_on' with
  | add p q hp hq =>
    obtain ⟨a, b, h⟩ := hp
    obtain ⟨c, d, h'⟩ := hq
    exact ⟨a + c, b + d, by rw [map_add, h, h']; push_cast; ring⟩
  | monomial k c =>
    have hk : ∃ a b : ℤ, root 5 ^ k = a + b * root 5 := by
      induction k with
      | zero => exact ⟨1, 0, by simp⟩
      | succ k ih =>
        obtain ⟨a, b, h⟩ := ih
        have h5 := root_sq 5
        push_cast at h5
        exact ⟨5 * b, a, by rw [pow_succ, h]; push_cast; linear_combination (b : ℂ) * h5⟩
    obtain ⟨a, b, h⟩ := hk
    exact ⟨c * a, c * b, by rw [aeval_monomial, h, eq_intCast]; push_cast; ring⟩

/-- `φ` lies in `ℚ(√5)`, it is an algebraic integer by its equation, and its coordinates are
`1/2, 1/2`. So it is not an integer polynomial in `√5`. -/
theorem square_root : phi ∈ ℚ⟮root 5⟯ ∧ IsIntegral ℤ phi ∧ ∀ f : ℤ[X], aeval (root 5) f ≠ phi := by
  refine ⟨?_, ⟨X ^ 2 - X - C 1, by monicity!, by simp [phi_sq]⟩, fun f hf => ?_⟩
  · have h := IntermediateField.mem_adjoin_simple_self ℚ (root 5)
    exact div_mem (add_mem (one_mem _) h) (ofNat_mem _ 2)
  · obtain ⟨a, b, h⟩ := root_five_poly f
    rw [h, phi] at hf
    by_cases hb : 2 * b = 1
    · omega
    · refine irrational Nat.prime_five (b := b - 1 / 2) a ?_ (1 / 2) ?_
      · intro h0
        exact hb (by exact_mod_cast (by linarith : 2 * (b : ℚ) = 1))
      · rw [eq_ratCast]; push_cast; linear_combination -hf

/-- The real cube root of 10. -/
noncomputable def cubeRoot : ℂ := (((10 : ℝ) ^ (1 / 3 : ℝ) : ℝ) : ℂ)

theorem cubeRoot_cube : cubeRoot ^ 3 = 10 := by
  have h : ((10 : ℝ) ^ (1 / 3 : ℝ)) ^ 3 = 10 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
  rw [cubeRoot]
  exact_mod_cast congrArg Complex.ofReal h

theorem cubic_natDegree : (X ^ 3 - C 10 : ℚ[X]).natDegree = 3 := by compute_degree!

/-- `X³ - 10` has no rational root: such a root would be an integer. -/
theorem no_rational_root (q : ℚ) : q ^ 3 ≠ 10 := by
  intro h
  obtain ⟨c, rfl⟩ := Arche.Lessons.Characters.Integers.integers.2.2 q
    ⟨X ^ 3 - C 10, monic_X_pow_sub_C 10 three_ne_zero, by
      have h' : (q : ℂ) ^ 3 = 10 := by exact_mod_cast congrArg (Rat.cast (K := ℂ)) h
      simp [h']⟩
  have h : c ^ 3 = 10 := by exact_mod_cast h
  have h1 : 2 < c := by by_contra! hc; nlinarith [sq_nonneg (c + 1), sq_nonneg c]
  nlinarith [sq_nonneg (c - 3), sq_nonneg c]

/-- So `X³ - 10` is irreducible, and it is the minimal polynomial of the cube root. -/
theorem cubic_minimal : Generates cubeRoot (X ^ 3 - C 10 : ℚ[X]) := by
  have hmon : (X ^ 3 - C 10 : ℚ[X]).Monic := monic_X_pow_sub_C 10 three_ne_zero
  refine generates_of_irreducible hmon ?_ (by simp [cubeRoot_cube])
  rw [hmon.irreducible_iff_roots_eq_zero_of_degree_le_three (by rw [cubic_natDegree]; norm_num)
    cubic_natDegree.le]
  refine Multiset.eq_zero_of_forall_notMem fun q hq => no_rational_root q ?_
  have := (mem_roots hmon.ne_zero).1 hq
  simpa [sub_eq_zero] using this

/-- `α = (1 + θ + θ²)/3` with `θ³ = 10`. -/
noncomputable def third : ℂ := (1 + cubeRoot + cubeRoot ^ 2) / 3

/-- From `(θ - 1)(1 + θ + θ²) = 9` we get `α = 3/(θ - 1)`, so `θ = 1 + 3/α`. Put into `θ³ = 10` this
is the equation of `α`. -/
theorem third_equation : third = 3 / (cubeRoot - 1) ∧ cubeRoot = 1 + 3 / third ∧
    third ^ 3 - third ^ 2 - 3 * third - 3 = 0 := by
  have h9 : (cubeRoot - 1) * (1 + cubeRoot + cubeRoot ^ 2) = 9 := by
    linear_combination cubeRoot_cube
  have h1 : cubeRoot - 1 ≠ 0 := by rintro h; rw [h, zero_mul] at h9; norm_num at h9
  have h2 : third = 3 / (cubeRoot - 1) := by
    rw [third, eq_div_iff h1]; linear_combination h9 / 3
  have h3 : third ≠ 0 := by rw [h2]; exact div_ne_zero three_ne_zero h1
  have h4 : cubeRoot = 1 + 3 / third := by rw [h2]; field_simp; ring
  refine ⟨h2, h4, ?_⟩
  have h := cubeRoot_cube
  rw [h4] at h
  have h5 : third ^ 3 / 9 * (1 + 3 / third) ^ 3 = third ^ 3 / 9 * 10 := by rw [h]
  have h6 : third ^ 3 / 9 * (1 + 3 / third) ^ 3 = (third + 3) ^ 3 / 9 := by field_simp
  rw [h6] at h5
  linear_combination -h5

theorem cube_root : IsIntegral ℤ cubeRoot ∧ third ∈ ℚ⟮cubeRoot⟯ ∧ IsIntegral ℤ third ∧
    ∀ f : ℤ[X], aeval cubeRoot f ≠ third := by
  have hw : IsIntegral ℤ cubeRoot :=
    ⟨X ^ 3 - C 10, monic_X_pow_sub_C 10 three_ne_zero, by simp [cubeRoot_cube]⟩
  refine ⟨hw, ?_, ⟨X ^ 3 - X ^ 2 - C 3 * X - C 3, by monicity!, ?_⟩, fun f hf => ?_⟩
  · have h := IntermediateField.mem_adjoin_simple_self ℚ cubeRoot
    exact div_mem (add_mem (add_mem (one_mem _) h) (pow_mem h 2)) (ofNat_mem _ 3)
  · simpa using third_equation.2.2
  · -- the coordinates `1/3, 1/3, 1/3` are not integers
    obtain ⟨z, hz⟩ := integer_coordinates cubic_minimal cubic_natDegree hw f
    have h := unique cubic_minimal cubic_natDegree (x := fun j => (z j : ℚ)) (y := fun _ => 1 / 3) (by
      have : third = ∑ j : Fin 3, ((1 / 3 : ℚ) : ℂ) * cubeRoot ^ (j : ℕ) := by
        rw [third, Fin.sum_univ_three]; simp; ring
      rw [← this, ← hf, hz]
      simp)
    have h0 : (z 0 : ℚ) = 1 / 3 := congrFun h 0
    have : 3 * z 0 = 1 := by exact_mod_cast (by linarith : 3 * (z 0 : ℚ) = 1)
    omega

/-- `nt.whole.false-generated.witness`: the claim that every algebraic integer in `ℚ(θ)` is an
integer polynomial in the algebraic integer `θ` is false. Both numbers of the witness refute it. -/
theorem false_generated :
    (IsIntegral ℤ (root 5) ∧ phi ∈ ℚ⟮root 5⟯ ∧ IsIntegral ℤ phi ∧
      ∀ f : ℤ[X], aeval (root 5) f ≠ phi) ∧
    (IsIntegral ℤ cubeRoot ∧ third ∈ ℚ⟮cubeRoot⟯ ∧ IsIntegral ℤ third ∧
      ∀ f : ℤ[X], aeval cubeRoot f ≠ third) ∧
    ¬ ∀ θ : ℂ, IsIntegral ℤ θ → ∀ α ∈ ℚ⟮θ⟯, IsIntegral ℤ α → ∃ f : ℤ[X], aeval θ f = α := by
  refine ⟨⟨root_five_whole, square_root⟩, cube_root, fun h => ?_⟩
  obtain ⟨f, hf⟩ := h _ root_five_whole _ square_root.1 square_root.2.1
  exact square_root.2.2 f hf

end Arche.Lessons.First.W8Whole.OneDenominator
