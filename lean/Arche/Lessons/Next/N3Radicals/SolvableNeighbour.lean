import Arche.Lessons.Galois.Radicals

/-! # A quintic with a formula (`fld.radical.eg-solvable-neighbour`) -/

namespace Arche.Lessons.Next.N3Radicals.SolvableNeighbour

open Polynomial IntermediateField Arche.Lessons.Galois.Radicals

/-! ### Eisenstein's criterion -/

/-- The polynomial `x⁵ - 5x + 12`. -/
noncomputable def f (R : Type*) [CommRing R] : R[X] := X ^ 5 - 5 * X + 12

theorem f_eval {R : Type*} [CommRing R] (x : R) : (f R).eval x = x ^ 5 - 5 * x + 12 := by
  simp [f]

theorem f_map {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) : (f R).map φ = f S := by
  simp [f]

theorem f_monic (R : Type*) [CommRing R] : (f R).Monic := by
  unfold f; monicity!

/-- The polynomial with `x - 2` in the place of `x`. -/
theorem shifted (R : Type*) [CommRing R] : (f R).comp (X - 2) =
    X ^ 5 - 10 * X ^ 4 + 40 * X ^ 3 - 80 * X ^ 2 + 75 * X - 10 := by
  simp only [f, add_comp, sub_comp, mul_comp, pow_comp, X_comp, ofNat_comp]
  ring

theorem irreducible : Irreducible (f ℚ) := by
  let g : ℤ[X] := X ^ 5 - 10 * X ^ 4 + 40 * X ^ 3 - 80 * X ^ 2 + 75 * X - 10
  have hg : g = X ^ 5 - C 10 * X ^ 4 + C 40 * X ^ 3 - C 80 * X ^ 2 + C 75 * X - C 10 := by
    simp [g]
  have hd : g.natDegree = 5 := by rw [hg]; compute_degree!
  have hm : g.Monic := by rw [hg]; monicity!
  have hc : ∀ k, g.coeff k = (if k = 5 then 1 else 0) - 10 * (if k = 4 then 1 else 0) +
      40 * (if k = 3 then 1 else 0) - 80 * (if k = 2 then 1 else 0) +
      75 * (if k = 1 then 1 else 0) - (if k = 0 then 10 else 0) := fun k => by
    rw [hg]
    simp only [coeff_sub, coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C]
  have h5 : (Ideal.span {(5 : ℤ)}).IsPrime :=
    (Ideal.span_singleton_prime (by norm_num)).2 (by norm_num)
  -- Eisenstein's criterion for the prime number 5
  have hirr : Irreducible g := by
    refine irreducible_of_eisenstein_criterion h5 ?_ ?_ ?_ ?_ hm.isPrimitive
    · rw [hm.leadingCoeff, Ideal.mem_span_singleton]; norm_num
    · intro k hk
      have hk : k < 5 := by
        rw [degree_eq_natDegree hm.ne_zero, hd] at hk; exact_mod_cast hk
      rw [hc, Ideal.mem_span_singleton]
      interval_cases k <;> norm_num
    · rw [degree_eq_natDegree hm.ne_zero, hd]; norm_num
    · rw [hc, Ideal.span_singleton_pow, Ideal.mem_span_singleton]; norm_num
  have hQ := (hm.irreducible_iff_irreducible_map_fraction_map (K := ℚ)).1 hirr
  have e : g.map (algebraMap ℤ ℚ) = (algEquivAevalXAddC (-2 : ℚ)) (f ℚ) := by
    have h2 : (X + C (-2) : ℚ[X]) = X - 2 := by rw [map_neg, map_ofNat, sub_eq_add_neg]
    rw [algEquivAevalXAddC_apply, h2, ← comp_eq_aeval, shifted]
    simp [g]
  rw [e] at hQ
  exact (MulEquiv.irreducible_iff (algEquivAevalXAddC (-2 : ℚ))).1 hQ

/-! ### The product of the five factors -/

section product
variable {R : Type*} [CommRing R]

/-- The product of the five factors in any commutative ring with `1 + ζ + ζ² + ζ³ + ζ⁴ = 0`. -/
theorem product {z : R} (hs : 1 + z + z ^ 2 + z ^ 3 + z ^ 4 = 0) (x a b c d : R) :
    ∏ k : Fin 5, (x - (z ^ (k : ℕ) * a + z ^ (2 * (k : ℕ)) * b + z ^ (3 * (k : ℕ)) * c +
      z ^ (4 * (k : ℕ)) * d)) =
    x ^ 5 + -5 * (a * d + b * c) * x ^ 3 +
      -5 * (a ^ 2 * c + b ^ 2 * a + c ^ 2 * d + d ^ 2 * b) * x ^ 2 +
      (-5 * (a ^ 3 * b + c ^ 3 * a + b ^ 3 * d + d ^ 3 * c) +
        5 * (a ^ 2 * d ^ 2 + b ^ 2 * c ^ 2) - 5 * (a * b * c * d)) * x +
      (-(a ^ 5 + b ^ 5 + c ^ 5 + d ^ 5) +
        5 * (a ^ 3 * c * d + b ^ 3 * a * c + c ^ 3 * b * d + d ^ 3 * a * b) -
        5 * (a ^ 2 * b ^ 2 * d + a ^ 2 * c ^ 2 * b + c ^ 2 * d ^ 2 * a + b ^ 2 * d ^ 2 * c)) := by
  have h5 : z ^ 5 = 1 := by linear_combination (z - 1) * hs
  -- the four factors with `k ≠ 0`, with small exponents
  have e6 : z ^ 6 = z := by linear_combination z * h5
  have e8 : z ^ 8 = z ^ 3 := by linear_combination z ^ 3 * h5
  have e9 : z ^ 9 = z ^ 4 := by linear_combination z ^ 4 * h5
  have e12 : z ^ 12 = z ^ 2 := by linear_combination (z ^ 7 + z ^ 2) * h5
  have e16 : z ^ 16 = z := by linear_combination (z ^ 11 + z ^ 6 + z) * h5
  rw [Fin.prod_univ_five]
  norm_num only [Fin.val_zero, Fin.val_one, Fin.val_two, show ((3 : Fin 5) : ℕ) = 3 from rfl,
    show ((4 : Fin 5) : ℕ) = 4 from rfl]
  rw [e6, e8, e9, e12, e16]
  -- the factors for `k` and `5 - k` together
  have p1 : (x - (z * a + z ^ 2 * b + z ^ 3 * c + z ^ 4 * d)) *
      (x - (z ^ 4 * a + z ^ 3 * b + z ^ 2 * c + z * d)) =
      x ^ 2 - x * ((z + z ^ 4) * (a + d) + (z ^ 2 + z ^ 3) * (b + c)) +
        (a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 + (z + z ^ 4) * (a * b + b * c + c * d) +
          (z ^ 2 + z ^ 3) * (a * c + a * d + b * d)) := by
    linear_combination (a ^ 2 + a * b * z + a * c * z ^ 2 + a * d * z ^ 3 + b ^ 2 + b * c * z +
      b * d * z ^ 2 + c ^ 2 + c * d * z + d ^ 2) * h5
  have p2 : (x - (z ^ 2 * a + z ^ 4 * b + z * c + z ^ 3 * d)) *
      (x - (z ^ 3 * a + z * b + z ^ 4 * c + z ^ 2 * d)) =
      x ^ 2 - x * ((z ^ 2 + z ^ 3) * (a + d) + (z + z ^ 4) * (b + c)) +
        (a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 + (z ^ 2 + z ^ 3) * (a * b + b * c + c * d) +
          (z + z ^ 4) * (a * c + a * d + b * d)) := by
    linear_combination (a ^ 2 + a * b * z ^ 2 + a * c * z + a * d * z + b ^ 2 + b * c * z ^ 3 +
      b * d * z + c ^ 2 + c * d * z ^ 2 + d ^ 2) * h5
  have hv : z ^ 2 + z ^ 3 = -1 - (z + z ^ 4) := by linear_combination hs
  have hw : (z + z ^ 4) ^ 2 + (z + z ^ 4) - 1 = 0 := by
    linear_combination hs + (z ^ 3 + 2) * h5
  rw [hv] at p1 p2
  generalize z + z ^ 4 = w at p1 p2 hw
  calc _ = (x - (a + b + c + d)) *
        ((x - (z * a + z ^ 2 * b + z ^ 3 * c + z ^ 4 * d)) *
          (x - (z ^ 4 * a + z ^ 3 * b + z ^ 2 * c + z * d))) *
        ((x - (z ^ 2 * a + z ^ 4 * b + z * c + z ^ 3 * d)) *
          (x - (z ^ 3 * a + z * b + z ^ 4 * c + z ^ 2 * d))) := by ring
    _ = _ := by
      rw [p1, p2]
      linear_combination (-(x - a - b - c - d) *
        (-a * b + a * c + a * d + a * x - b * c + b * d - b * x - c * d - c * x + d * x) ^ 2) * hw

end product

/-! ### The numbers `a, b, c, d` -/

/-- `r = √((25 - 11√5)/5)` -/
noncomputable def r : ℝ := √((25 - 11 * √5) / 5)

/-- `r' = √((25 + 11√5)/5)` -/
noncomputable def r' : ℝ := √((25 + 11 * √5) / 5)

/-- The four real numbers of the example, given by their fifth powers. -/
def Four (a b c d : ℝ) : Prop :=
  a ^ 5 = -1 + 2 / √5 + 3 / 5 * r ∧ d ^ 5 = -1 + 2 / √5 - 3 / 5 * r ∧
    c ^ 5 = -1 - 2 / √5 + 3 / 5 * r' ∧ b ^ 5 = -1 - 2 / √5 - 3 / 5 * r'

theorem hs : √5 ^ 2 - 5 = 0 := by rw [Real.sq_sqrt (by norm_num)]; norm_num

theorem inv5 : 1 / √5 = √5 / 5 := by
  have : √5 ≠ 0 := by positivity
  field_simp; linarith [hs]

theorem two5 : 2 / √5 = 2 * √5 / 5 := by
  rw [show 2 / √5 = 2 * (1 / √5) by ring, inv5]; ring

theorem hr : r ^ 2 - (5 - 11 / 5 * √5) = 0 := by
  have : 0 ≤ (25 - 11 * √5) / 5 := by nlinarith [hs, Real.sqrt_nonneg 5]
  rw [r, Real.sq_sqrt this]; ring

/-- `r' = (11 + 5√5)/2 · r`, as both sides are not negative and have the same square. -/
theorem r'_eq : r' = (11 + 5 * √5) / 2 * r := by
  have h1 : 0 ≤ r' := Real.sqrt_nonneg _
  have h2 : 0 ≤ (11 + 5 * √5) / 2 * r := by have : 0 ≤ r := Real.sqrt_nonneg _; positivity
  refine (sq_eq_sq₀ h1 h2).1 ?_
  rw [r', Real.sq_sqrt (by positivity)]
  have hs := hs; have hr := hr
  generalize √5 = s at *
  generalize r = r at *
  symm; rw [← sub_eq_zero]
  linear_combination (25*r^2/4 - 121/2)*hs + (55*s/2 + 123/2)*hr

theorem odd5 : Function.Injective fun x : ℝ => x ^ 5 := (Odd.strictMono_pow (by decide)).injective

theorem exists_four : ∃ a b c d, Four a b c d := by
  have h0 {y : ℝ} (hy : 0 ≤ y) : ∃ x : ℝ, x ^ 5 = y :=
    ⟨y ^ ((5 : ℕ) : ℝ)⁻¹, Real.rpow_inv_natCast_pow hy (by norm_num)⟩
  have h (y : ℝ) : ∃ x : ℝ, x ^ 5 = y := by
    rcases le_total 0 y with hy | hy
    · exact h0 hy
    · obtain ⟨x, hx⟩ := h0 (neg_nonneg.2 hy)
      exact ⟨-x, by rw [Odd.neg_pow (by decide), hx, neg_neg]⟩
  obtain ⟨a, ha⟩ := h (-1 + 2 / √5 + 3 / 5 * r)
  obtain ⟨d, hd⟩ := h (-1 + 2 / √5 - 3 / 5 * r)
  obtain ⟨c, hc⟩ := h (-1 - 2 / √5 + 3 / 5 * r')
  obtain ⟨b, hb⟩ := h (-1 - 2 / √5 - 3 / 5 * r')
  exact ⟨a, b, c, d, ha, hd, hc, hb⟩

section values
variable {a b c d : ℝ}

theorem ad (h : Four a b c d) : a * d = -(1 / √5) := by
  obtain ⟨ha, hd, -, -⟩ := h
  apply odd5
  change (a * d) ^ 5 = (-(1 / √5)) ^ 5
  rw [mul_pow, ha, hd, inv5, two5]
  have hs := hs; have hr := hr
  generalize √5 = s at *
  generalize r = r at *
  linear_combination (s^3/3125 + s/625 + 4/25)*hs + (-9/25)*hr

theorem bc (h : Four a b c d) : b * c = 1 / √5 := by
  obtain ⟨-, -, hc, hb⟩ := h
  apply odd5
  change (b * c) ^ 5 = (1 / √5) ^ 5
  rw [mul_pow, hb, hc, inv5, two5, r'_eq]
  have hs := hs; have hr := hr
  generalize √5 = s at *
  generalize r = r at *
  linear_combination (-9*r^2/4 - s^3/3125 - s/625 + 1097/50)*hs + (-99*s/10 - 1107/50)*hr

theorem aac (h : Four a b c d) : a ^ 2 * c = (-2 * √5 + (5 + 3 * √5) * r) / 10 := by
  obtain ⟨ha, -, hc, -⟩ := h
  apply odd5
  change (a ^ 2 * c) ^ 5 = ((-2 * √5 + (5 + 3 * √5) * r) / 10) ^ 5
  rw [show (a ^ 2 * c) ^ 5 = (a ^ 5) ^ 2 * c ^ 5 by ring, ha, hc, two5, r'_eq]
  have hs := hs; have hr := hr
  generalize √5 = s at *
  generalize r = r at *
  symm
  linear_combination (243*r^5*s^3/100000 + 81*r^5*s^2/4000 + 1593*r^5*s/20000 + 171*r^5/800 -
      81*r^4*s^3/10000 - 27*r^4*s^2/500 - 351*r^4*s/2000 - 21*r^4/50 + 27*r^3*s^3/2500 +
      27*r^3*s^2/500 + 18*r^3*s/125 - 953*r^3/1250 - 9*r^2*s^3/1250 - 3*r^2*s^2/125 -
      7*r^2*s/125 + 307*r^2/250 + 3*r*s^3/1250 + r*s^2/250 - 57*r*s/250 + 2*r/5 - s^3/3125 +
      39*s/625 - 4/25)*hs + (123*r^3*s/250 + 11*r^3/10 - 47*r^2*s/50 - 21*r^2/10 + 11*r*s/50
      + r/2 - 1/25)*hr

theorem bba (h : Four a b c d) : b ^ 2 * a = (√5 + (5 + 2 * √5) * r) / 5 := by
  obtain ⟨ha, -, -, hb⟩ := h
  apply odd5
  change (b ^ 2 * a) ^ 5 = ((√5 + (5 + 2 * √5) * r) / 5) ^ 5
  rw [show (b ^ 2 * a) ^ 5 = (b ^ 5) ^ 2 * a ^ 5 by ring, ha, hb, two5, r'_eq]
  have hs := hs; have hr := hr
  generalize √5 = s at *
  generalize r = r at *
  symm
  linear_combination (32*r^5*s^3/3125 + 16*r^5*s^2/125 + 432*r^5*s/625 + 56*r^5/25 +
      16*r^4*s^3/625 + 32*r^4*s^2/125 + 136*r^4*s/125 + 72*r^4/25 + 16*r^3*s^3/625 +
      24*r^3*s^2/125 + 76*r^3*s/125 - 29983*r^3/2500 + 8*r^2*s^3/625 + 8*r^2*s^2/125 -
      189*r^2*s/250 - 8139*r^2/500 + 2*r*s^3/625 + r*s^2/125 - 58*r*s/125 + 43*r/10 +
      s^3/3125 - 39*s/625 + 113/50)*hs + (682*r^3*s/125 + 61*r^3/5 + 161*r^2*s/25 + 72*r^2/5
      - 123*r*s/50 - 11*r/2 - 11*s/10 - 123/50)*hr

/-- The value of `a²c` with `-r` in the place of `r`. -/
theorem ddb (h : Four a b c d) : d ^ 2 * b = (-2 * √5 - (5 + 3 * √5) * r) / 10 := by
  obtain ⟨-, hd, -, hb⟩ := h
  apply odd5
  change (d ^ 2 * b) ^ 5 = ((-2 * √5 - (5 + 3 * √5) * r) / 10) ^ 5
  rw [show (d ^ 2 * b) ^ 5 = (d ^ 5) ^ 2 * b ^ 5 by ring, hd, hb, two5, r'_eq]
  have hs := hs; have hr := hr
  generalize √5 = s at *
  generalize r = r at *
  symm
  linear_combination (-243*r^5*s^3/100000 - 81*r^5*s^2/4000 - 1593*r^5*s/20000 - 171*r^5/800 -
      81*r^4*s^3/10000 - 27*r^4*s^2/500 - 351*r^4*s/2000 - 21*r^4/50 - 27*r^3*s^3/2500 -
      27*r^3*s^2/500 - 18*r^3*s/125 + 953*r^3/1250 - 9*r^2*s^3/1250 - 3*r^2*s^2/125 -
      7*r^2*s/125 + 307*r^2/250 - 3*r*s^3/1250 - r*s^2/250 + 57*r*s/250 - 2*r/5 - s^3/3125 +
      39*s/625 - 4/25)*hs + (-123*r^3*s/250 - 11*r^3/10 - 47*r^2*s/50 - 21*r^2/10 -
      11*r*s/50 - r/2 - 1/25)*hr

/-- The value of `b²a` with `-r` in the place of `r`. -/
theorem ccd (h : Four a b c d) : c ^ 2 * d = (√5 - (5 + 2 * √5) * r) / 5 := by
  obtain ⟨-, hd, hc, -⟩ := h
  apply odd5
  change (c ^ 2 * d) ^ 5 = ((√5 - (5 + 2 * √5) * r) / 5) ^ 5
  rw [show (c ^ 2 * d) ^ 5 = (c ^ 5) ^ 2 * d ^ 5 by ring, hd, hc, two5, r'_eq]
  have hs := hs; have hr := hr
  generalize √5 = s at *
  generalize r = r at *
  symm
  linear_combination (-32*r^5*s^3/3125 - 16*r^5*s^2/125 - 432*r^5*s/625 - 56*r^5/25 +
      16*r^4*s^3/625 + 32*r^4*s^2/125 + 136*r^4*s/125 + 72*r^4/25 - 16*r^3*s^3/625 -
      24*r^3*s^2/125 - 76*r^3*s/125 + 29983*r^3/2500 + 8*r^2*s^3/625 + 8*r^2*s^2/125 -
      189*r^2*s/250 - 8139*r^2/500 - 2*r*s^3/625 - r*s^2/125 + 58*r*s/125 - 43*r/10 +
      s^3/3125 - 39*s/625 + 113/50)*hs + (-682*r^3*s/125 - 61*r^3/5 + 161*r^2*s/25 +
      72*r^2/5 + 123*r*s/50 + 11*r/2 - 11*s/10 - 123/50)*hr

/-- The coefficient `A`. -/
theorem coeffA (h : Four a b c d) : a * d + b * c = 0 := by rw [ad h, bc h]; ring

/-- The coefficient `B`. -/
theorem coeffB (h : Four a b c d) : a ^ 2 * c + b ^ 2 * a + c ^ 2 * d + d ^ 2 * b = 0 := by
  rw [aac h, bba h, ccd h, ddb h]; ring

/-- `a³b = (a²c)(ab²)/(bc)`, and in the same way for `d³c`. -/
theorem first_pair (h : Four a b c d) :
    a ^ 3 * b + d ^ 3 * c = (4 - 2 * √5) / 5 := by
  have hbc := bc h
  have h0 : b * c ≠ 0 := by rw [hbc]; positivity
  have e1 : a ^ 3 * b = (a ^ 2 * c) * (b ^ 2 * a) / (b * c) := by
    rw [eq_div_iff h0]; ring
  have e2 : d ^ 3 * c = (d ^ 2 * b) * (c ^ 2 * d) / (b * c) := by
    rw [eq_div_iff h0]; ring
  rw [e1, e2, hbc, aac h, bba h, ddb h, ccd h, div_div_eq_mul_div, div_div_eq_mul_div, div_one,
    div_one]
  have hs := hs; have hr := hr
  generalize √5 = s at *
  generalize r = r at *
  linear_combination (6*r^2*s/25 + r^2 - 2*s/25 - 121/25)*hs + (11*s/5 + 5)*hr

theorem second_pair (h : Four a b c d) :
    c ^ 3 * a + b ^ 3 * d = (4 + 2 * √5) / 5 := by
  have had := ad h
  have h0 : a * d ≠ 0 := by rw [had]; exact neg_ne_zero.2 (by positivity)
  have e1 : c ^ 3 * a = (c ^ 2 * d) * (a ^ 2 * c) / (a * d) := by
    rw [eq_div_iff h0]; ring
  have e2 : b ^ 3 * d = (b ^ 2 * a) * (d ^ 2 * b) / (a * d) := by
    rw [eq_div_iff h0]; ring
  rw [e1, e2, had, aac h, bba h, ddb h, ccd h, div_neg, div_neg, div_div_eq_mul_div,
    div_div_eq_mul_div, div_one, div_one]
  have hs := hs; have hr := hr
  generalize √5 = s at *
  generalize r = r at *
  linear_combination (6*r^2*s/25 + r^2 + 2*s/25 - 121/25)*hs + (11*s/5 + 5)*hr

theorem sq5 : (1 / √5) ^ 2 = 1 / 5 := by rw [div_pow, Real.sq_sqrt (by norm_num)]; norm_num

theorem coeffC (h : Four a b c d) :
    -5 * (a ^ 3 * b + c ^ 3 * a + b ^ 3 * d + d ^ 3 * c) +
      5 * (a ^ 2 * d ^ 2 + b ^ 2 * c ^ 2) - 5 * (a * b * c * d) = -5 := by
  have h1 := first_pair h
  have h2 := second_pair h
  have h3 : a ^ 2 * d ^ 2 + b ^ 2 * c ^ 2 = 2 / 5 := by
    rw [← mul_pow, ← mul_pow, ad h, bc h, neg_sq, sq5]; norm_num
  have h4 : a * b * c * d = -(1 / 5) := by
    rw [show a * b * c * d = (a * d) * (b * c) by ring, ad h, bc h, ← sq5]; ring
  linear_combination -5 * h1 - 5 * h2 + 5 * h3 - 5 * h4

theorem coeffD (h : Four a b c d) :
    -(a ^ 5 + b ^ 5 + c ^ 5 + d ^ 5) +
      5 * (a ^ 3 * c * d + b ^ 3 * a * c + c ^ 3 * b * d + d ^ 3 * a * b) -
      5 * (a ^ 2 * b ^ 2 * d + a ^ 2 * c ^ 2 * b + c ^ 2 * d ^ 2 * a + b ^ 2 * d ^ 2 * c) = 12 := by
  have h1 : a ^ 5 + b ^ 5 + c ^ 5 + d ^ 5 = -4 := by
    obtain ⟨ha, hd, hc, hb⟩ := h; rw [ha, hb, hc, hd]; ring
  have p1 : a ^ 2 * c + d ^ 2 * b = -(2 * √5 / 5) := by rw [aac h, ddb h]; ring
  have p2 : b ^ 2 * a + c ^ 2 * d = 2 * √5 / 5 := by rw [bba h, ccd h]; ring
  have h2 : a ^ 3 * c * d + b ^ 3 * a * c + c ^ 3 * b * d + d ^ 3 * a * b = 4 / 5 := by
    rw [show a ^ 3 * c * d + b ^ 3 * a * c + c ^ 3 * b * d + d ^ 3 * a * b =
      (a ^ 2 * c + d ^ 2 * b) * (a * d) + (b ^ 2 * a + c ^ 2 * d) * (b * c) by ring,
      p1, p2, ad h, bc h, inv5]
    linear_combination 4 / 25 * hs
  have h3 : a ^ 2 * b ^ 2 * d + a ^ 2 * c ^ 2 * b + c ^ 2 * d ^ 2 * a + b ^ 2 * d ^ 2 * c =
      -(4 / 5) := by
    rw [show a ^ 2 * b ^ 2 * d + a ^ 2 * c ^ 2 * b + c ^ 2 * d ^ 2 * a + b ^ 2 * d ^ 2 * c =
      (a ^ 2 * c + d ^ 2 * b) * (b * c) + (b ^ 2 * a + c ^ 2 * d) * (a * d) by ring,
      p1, p2, ad h, bc h, inv5]
    linear_combination -4 / 25 * hs
  linear_combination -h1 + 5 * h2 - 5 * h3

end values

/-! ### The real root -/

theorem real_unique {x y : ℝ} (hx : (f ℝ).eval x = 0) (hy : (f ℝ).eval y = 0) : x = y := by
  rw [f_eval] at hx hy
  -- a real root is smaller than `-1`
  have key {x : ℝ} (hx : x ^ 5 - 5 * x + 12 = 0) : x < -1 := by
    by_contra! h
    have h1 : 0 ≤ (x - 1) ^ 2 * (x ^ 3 + 2 * x ^ 2 + 3 * x + 4) := by
      refine mul_nonneg (sq_nonneg _) ?_
      nlinarith [mul_nonneg (by linarith : 0 ≤ x + 1) (sq_nonneg (x + 1 / 2))]
    nlinarith
  have h1 := key hx
  have h2 := key hy
  by_contra hne
  have h3 : x ^ 4 + x ^ 3 * y + x ^ 2 * y ^ 2 + x * y ^ 3 + y ^ 4 = 5 :=
    mul_left_cancel₀ (sub_ne_zero.2 hne) (by linear_combination hx - hy)
  obtain ⟨u, hu, rfl⟩ : ∃ u, 0 < u ∧ x = -1 - u := ⟨-1 - x, by linarith, by ring⟩
  obtain ⟨v, hv, rfl⟩ : ∃ v, 0 < v ∧ y = -1 - v := ⟨-1 - y, by linarith, by ring⟩
  have : 0 < 10 * u + 10 * v + (10 * u ^ 2 + 10 * u * v + 10 * v ^ 2) +
      5 * (u + v) * (u ^ 2 + v ^ 2) + (u ^ 4 + u ^ 3 * v + u ^ 2 * v ^ 2 + u * v ^ 3 + v ^ 4) := by
    positivity
  linarith

/-! ### Radicals -/

/-- One more root in a chain of single steps. -/
theorem more {M : IntermediateField ℚ ℂ} (hM : Tower M) (x : ℂ) {m : ℕ} (hm : m ≠ 0)
    (hx : x ^ m ∈ M) : ∃ M' : IntermediateField ℚ ℂ, Tower M' ∧ M ≤ M' ∧ x ∈ M' :=
  ⟨_, hM.step x m hm hx, le_sup_left,
    (show ℚ⟮x⟯ ≤ M ⊔ ℚ⟮x⟯ from le_sup_right) (mem_adjoin_simple_self ℚ x)⟩

theorem radical_chain {a b c d : ℝ} (h : Four a b c d) {z : ℂ} (hz : z ^ 5 = 1) :
    ∃ M : IntermediateField ℚ ℂ, Tower M ∧ (a : ℂ) ∈ M ∧ (b : ℂ) ∈ M ∧ (c : ℂ) ∈ M ∧
      (d : ℂ) ∈ M ∧ z ∈ M := by
  have hr := hr
  obtain ⟨ha, hd, hc, hb⟩ := h
  rw [two5] at ha hb hc hd
  rw [r'_eq] at hb hc
  obtain ⟨M₁, t₁, -, m₁⟩ := more .start ((√5 : ℝ) : ℂ) two_ne_zero (by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]; exact ofNat_mem _ 5)
  obtain ⟨M₂, t₂, l₂, m₂⟩ := more t₁ (r : ℂ) two_ne_zero (by
    rw [← Complex.ofReal_pow, sub_eq_zero.1 hr]; push_cast
    exact sub_mem (ofNat_mem _ 5) (mul_mem (div_mem (ofNat_mem _ 11) (ofNat_mem _ 5)) m₁))
  have s₂ := l₂ m₁
  have n (k : ℕ) [k.AtLeastTwo] : (OfNat.ofNat k : ℂ) ∈ M₂ := ofNat_mem _ k
  have e1 : (2 * (√5 : ℝ) / 5 : ℂ) ∈ M₂ := div_mem (mul_mem (n 2) s₂) (n 5)
  have e2 : (3 / 5 * r : ℂ) ∈ M₂ := mul_mem (div_mem (n 3) (n 5)) m₂
  have e3 : (3 / 5 * ((11 + 5 * (√5 : ℝ)) / 2 * r) : ℂ) ∈ M₂ :=
    mul_mem (div_mem (n 3) (n 5)) (mul_mem (div_mem (add_mem (n 11) (mul_mem (n 5) s₂)) (n 2)) m₂)
  have e0 : (-1 : ℂ) ∈ M₂ := neg_mem (one_mem _)
  obtain ⟨M₃, t₃, l₃, m₃⟩ := more t₂ (a : ℂ) (m := 5) (by norm_num) (by
    rw [← Complex.ofReal_pow, ha]; push_cast; exact add_mem (add_mem e0 e1) e2)
  obtain ⟨M₄, t₄, l₄, m₄⟩ := more t₃ (b : ℂ) (m := 5) (by norm_num) (l₃ (by
    rw [← Complex.ofReal_pow, hb]; push_cast; exact sub_mem (sub_mem e0 e1) e3))
  obtain ⟨M₅, t₅, l₅, m₅⟩ := more t₄ (c : ℂ) (m := 5) (by norm_num) (l₄ (l₃ (by
    rw [← Complex.ofReal_pow, hc]; push_cast; exact add_mem (sub_mem e0 e1) e3)))
  obtain ⟨M₆, t₆, l₆, m₆⟩ := more t₅ (d : ℂ) (m := 5) (by norm_num) (l₅ (l₄ (l₃ (by
    rw [← Complex.ofReal_pow, hd]; push_cast; exact sub_mem (add_mem e0 e1) e2))))
  obtain ⟨M₇, t₇, l₇, m₇⟩ := more t₆ z (m := 5) (by norm_num) (by rw [hz]; exact one_mem _)
  exact ⟨M₇, t₇, l₇ (l₆ (l₅ (l₄ m₃))), l₇ (l₆ (l₅ m₄)), l₇ (l₆ m₅), l₇ m₆, m₇⟩

/-! ### The example -/

/-- `ζ = e^(2πi/5)` -/
noncomputable def ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I / 5)

theorem prim : IsPrimitiveRoot ζ 5 := by
  exact Complex.isPrimitiveRoot_exp 5 (by norm_num)

theorem zsum : 1 + ζ + ζ ^ 2 + ζ ^ 3 + ζ ^ 4 = 0 := by
  have := prim.geom_sum_eq_zero (by norm_num)
  simpa [Finset.sum_range_succ] using this

/-- The number `ζᵏa + ζ²ᵏb + ζ³ᵏc + ζ⁴ᵏd`. -/
noncomputable def root (a b c d : ℝ) (k : Fin 5) : ℂ :=
  ζ ^ (k : ℕ) * a + ζ ^ (2 * (k : ℕ)) * b + ζ ^ (3 * (k : ℕ)) * c + ζ ^ (4 * (k : ℕ)) * d

theorem factors {a b c d : ℝ} (h : Four a b c d) : f ℂ = ∏ k, (X - C (root a b c d k)) := by
  have hz : (1 : ℂ[X]) + C ζ + C ζ ^ 2 + C ζ ^ 3 + C ζ ^ 4 = 0 := by
    simpa using congrArg C zsum
  have hp := product hz X (C (a : ℂ)) (C (b : ℂ)) (C (c : ℂ)) (C (d : ℂ))
  have cast {x y : ℝ} (e : x = y) : C (x : ℂ) = C (y : ℂ) := by rw [e]
  have hA := cast (coeffA h)
  have hB := cast (coeffB h)
  have hC := cast (coeffC h)
  have hD := cast (coeffD h)
  push_cast at hA hB hC hD
  simp only [map_add, map_sub, map_mul, map_pow, map_neg, map_zero, map_ofNat] at hA hB hC hD
  simp only [root, map_add, map_mul, map_pow]
  rw [hp, hA, hB, hC, hD, f]; ring

/-- `fld.radical.eg-solvable-neighbour`. Let `f = x⁵ - 5x + 12`.
With `x - 2` in the place of `x` it becomes the polynomial of the prose, and it is irreducible over
`ℚ`. It is solvable by radicals: a chain of fields with single steps, `Tower` in the certificate of
`fld.galois.radicals`, ends in a field that contains the splitting field.
There are exactly one `a`, `b`, `c`, `d` with the given fifth powers. Their sum is the only real root,
between `-1.84209` and `-1.84208`; the five numbers `ζᵏa + ζ²ᵏb + ζ³ᵏc + ζ⁴ᵏd` are different, the one
with `k = 0` is the sum, and they are all the roots. -/
theorem main :
    (f ℚ).comp (X - 2) = X ^ 5 - 10 * X ^ 4 + 40 * X ^ 3 - 80 * X ^ 2 + 75 * X - 10 ∧
    Irreducible (f ℚ) ∧
    (∃ M : IntermediateField ℚ ℂ, Tower M ∧ adjoin ℚ ((f ℚ).rootSet ℂ) ≤ M ∧
      IsSplittingField ℚ (adjoin ℚ ((f ℚ).rootSet ℂ)) (f ℚ)) ∧
    (∃! p : ℝ × ℝ × ℝ × ℝ, Four p.1 p.2.1 p.2.2.1 p.2.2.2) ∧
    ∀ a b c d : ℝ, Four a b c d →
      (∀ x : ℝ, x ^ 5 - 5 * x + 12 = 0 ↔ x = a + b + c + d) ∧
      -1.84209 < a + b + c + d ∧ a + b + c + d < -1.84208 ∧
      root a b c d 0 = ((a + b + c + d : ℝ) : ℂ) ∧
      Function.Injective (root a b c d) ∧
      ∀ x : ℂ, x ^ 5 - 5 * x + 12 = 0 ↔ ∃ k, x = root a b c d k := by
  have all {a b c d : ℝ} (h : Four a b c d) (x : ℂ) :
      x ^ 5 - 5 * x + 12 = 0 ↔ ∃ k, x = root a b c d k := by
    rw [← f_eval, factors h, eval_prod, Finset.prod_eq_zero_iff]
    simp [sub_eq_zero]
  have zero (a b c d : ℝ) : root a b c d 0 = ((a + b + c + d : ℝ) : ℂ) := by simp [root]
  refine ⟨shifted ℚ, irreducible, ?_, ?_, fun a b c d h => ?_⟩
  · obtain ⟨a, b, c, d, h⟩ := exists_four
    obtain ⟨M, hM, ma, mb, mc, md, mz⟩ := radical_chain h prim.pow_eq_one
    refine ⟨M, hM, adjoin_le_iff.2 fun x hx => ?_,
      adjoin_rootSet_isSplittingField (IsAlgClosed.splits _)⟩
    have hx := (mem_rootSet.1 hx).2
    rw [aeval_def, ← eval_map, f_map, f_eval] at hx
    obtain ⟨k, rfl⟩ := (all h x).1 hx
    exact add_mem (add_mem (add_mem (mul_mem (pow_mem mz _) ma) (mul_mem (pow_mem mz _) mb))
      (mul_mem (pow_mem mz _) mc)) (mul_mem (pow_mem mz _) md)
  · obtain ⟨a, b, c, d, h⟩ := exists_four
    refine ⟨(a, b, c, d), h, ?_⟩
    rintro ⟨a', b', c', d'⟩ ⟨ha, hd, hc, hb⟩
    dsimp only at ha hb hc hd
    rw [odd5 (ha.trans h.1.symm), odd5 (hd.trans h.2.1.symm), odd5 (hc.trans h.2.2.1.symm),
      odd5 (hb.trans h.2.2.2.symm)]
  · have hroot : (f ℝ).eval (a + b + c + d) = 0 := by
      have := (all h _).2 ⟨0, (zero a b c d).symm⟩
      rw [f_eval]; exact_mod_cast this
    have huniq (x : ℝ) : x ^ 5 - 5 * x + 12 = 0 ↔ x = a + b + c + d := by
      rw [← f_eval]
      exact ⟨fun hx => real_unique hx hroot, fun hx => by rw [hx, hroot]⟩
    obtain ⟨y, hy, hy0⟩ := intermediate_value_Ioo (f := fun x : ℝ => x ^ 5 - 5 * x + 12)
      (by norm_num : (-1.84209 : ℝ) ≤ -1.84208) (by fun_prop)
      (show (0 : ℝ) ∈ Set.Ioo _ _ by constructor <;> norm_num)
    have hy' := (huniq y).1 hy0
    refine ⟨huniq, hy' ▸ hy.1, hy' ▸ hy.2, zero a b c d, ?_, all h⟩
    -- an irreducible polynomial over `ℚ` has different roots
    have hsep : (f ℂ).Separable := by
      rw [← f_map (algebraMap ℚ ℂ)]; exact irreducible.separable.map
    rw [factors h] at hsep
    exact separable_prod_X_sub_C_iff.1 hsep

end Arche.Lessons.Next.N3Radicals.SolvableNeighbour
