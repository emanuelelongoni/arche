import Arche.Lessons.InverseGalois.RealRoots

/-!
# No formula in every prime degree from five on

Certifies `fld.radical.every-prime.proof`: the real roots of `x ^ p - p x + 1` are counted, and the
theorem on the real roots of an equation of prime degree is applied.
-/

namespace Arche.Lessons.Next.N3Radicals.EveryPrime

open Polynomial Arche.Lessons.InverseGalois

noncomputable section

/-- The polynomial `x ^ p - p x + 1` with whole coefficients. -/
def g (p : ℕ) : ℤ[X] := X ^ p - C (p : ℤ) * X + 1

/-- The same polynomial over the rational numbers. -/
def f (p : ℕ) : ℚ[X] := X ^ p - C (p : ℚ) * X + 1

lemma map_g (p : ℕ) : (g p).map (Int.castRingHom ℚ) = f p := by simp [g, f]

variable {p : ℕ}

lemma small_degree (h : 2 ≤ p) : (1 - C (p : ℤ) * X : ℤ[X]).degree < p := by
  refine lt_of_le_of_lt (b := (1 : WithBot ℕ)) (by compute_degree) ?_
  exact_mod_cast h

lemma g_eq (p : ℕ) : g p = X ^ p + (1 - C (p : ℤ) * X) := by unfold g; ring

lemma g_monic (h : 2 ≤ p) : (g p).Monic := by
  rw [g_eq]; exact monic_X_pow_add (small_degree h)

lemma g_natDegree (h : 2 ≤ p) : (g p).natDegree = p := by
  rw [g_eq, natDegree_add_eq_left_of_degree_lt (by rw [degree_X_pow]; exact small_degree h),
    natDegree_X_pow]

/-- Step 1. The coefficients after the substitution of `x - 1` for `x`: Eisenstein's criterion applies
with the prime `p`. -/
lemma shifted (hp : p.Prime) (h2 : p ≠ 2) : Irreducible ((g p).comp (X - C 1)) := by
  have : Fact p.Prime := ⟨hp⟩
  have two := hp.two_le
  have odd := hp.odd_of_ne_two h2
  set q := (g p).comp (X - C 1) with hq
  have mon : q.Monic := (g_monic two).comp_X_sub_C 1
  have nd : q.natDegree = p := by
    rw [hq, natDegree_comp, natDegree_X_sub_C, mul_one, g_natDegree two]
  have prime : (Ideal.span {(p : ℤ)}).IsPrime :=
    (Ideal.span_singleton_prime (by exact_mod_cast hp.ne_zero)).mpr (Nat.prime_iff_prime_int.mp hp)
  -- the constant coefficient is `-1 + p + 1 = p`
  have c0 : q.coeff 0 = p := by
    rw [coeff_zero_eq_eval_zero, hq, eval_comp]
    simp [g, odd.neg_one_pow]
  -- modulo `p` all the others vanish
  have modp : q.map (Int.castRingHom (ZMod p)) = X ^ p := by
    rw [hq, Polynomial.map_comp]
    simp only [g, Polynomial.map_add, Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_pow,
      map_X, map_C, Polynomial.map_one, map_one]
    simp [sub_pow_char]
  refine irreducible_of_eisenstein_criterion prime ?_ ?_ ?_ ?_ mon.isPrimitive
  · rw [mon.leadingCoeff]
    exact fun h => prime.ne_top ((Ideal.eq_top_iff_one _).mpr h)
  · intro n hn
    rw [degree_eq_natDegree mon.ne_zero, nd] at hn
    have hn : n < p := by exact_mod_cast hn
    have := congrArg (fun r => r.coeff n) modp
    simp only [coeff_map, coeff_X_pow, ite_eq_right hn.ne] at this
    exact Ideal.mem_span_singleton.mpr ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp this)
  · rw [degree_eq_natDegree mon.ne_zero, nd]
    exact_mod_cast hp.pos
  · rw [c0, Ideal.span_singleton_pow, Ideal.mem_span_singleton]
    intro h
    have h' : p ^ 2 ∣ p := by exact_mod_cast h
    have := Nat.le_of_dvd hp.pos h'
    nlinarith

/-- Step 1. The polynomial is irreducible over the rational numbers. -/
theorem irreducible (hp : p.Prime) (h2 : p ≠ 2) : Irreducible (f p) := by
  have hi : Irreducible (g p) := by
    refine (MulEquiv.irreducible_iff (algEquivAevalXAddC (-1 : ℤ))).mp ?_
    have : algEquivAevalXAddC (-1 : ℤ) (g p) = (g p).comp (X - C 1) := by
      rw [algEquivAevalXAddC_apply, comp, aeval_def, sub_eq_add_neg, ← C_neg]
      rfl
    rw [this]
    exact shifted hp h2
  rw [← map_g]
  exact (IsPrimitive.Int.irreducible_iff_irreducible_map_cast
    (g_monic hp.two_le).isPrimitive).mp hi

lemma f_natDegree (h : 2 ≤ p) : (f p).natDegree = p := by
  rw [← map_g, (g_monic h).natDegree_map, g_natDegree h]

/-- The real function `x ^ p - p x + 1`. -/
def F (p : ℕ) (x : ℝ) : ℝ := x ^ p - p * x + 1

lemma F_continuous (p : ℕ) : Continuous (F p) := by unfold F; fun_prop

/-- The derivative is `p (x ^ (p - 1) - 1)`. -/
lemma F_deriv (p : ℕ) (x : ℝ) : deriv (F p) x = p * (x ^ (p - 1) - 1) := by
  have := (((hasDerivAt_pow p x).sub ((hasDerivAt_id x).const_mul (p : ℝ))).add_const 1).deriv
  refine (Eq.trans ?_ this).trans (by ring)
  rfl

/-- The derivative is positive for `|x| > 1`. -/
lemma deriv_pos (h : 2 ≤ p) (odd : Odd p) {x : ℝ} (hx : 1 < |x|) : 0 < deriv (F p) x := by
  rw [F_deriv]
  have ev : Even (p - 1) := Nat.Odd.sub_odd odd odd_one
  have : 1 < x ^ (p - 1) := by rw [← ev.pow_abs]; exact one_lt_pow₀ hx (by omega)
  have hp : (0 : ℝ) < p := by exact_mod_cast (by omega : 0 < p)
  exact mul_pos hp (by linarith)

/-- The derivative is negative for `|x| < 1`. -/
lemma deriv_neg (h : 2 ≤ p) (odd : Odd p) {x : ℝ} (hx : |x| < 1) : deriv (F p) x < 0 := by
  rw [F_deriv]
  have ev : Even (p - 1) := Nat.Odd.sub_odd odd odd_one
  have : x ^ (p - 1) < 1 := by
    rw [← ev.pow_abs]; exact pow_lt_one₀ (abs_nonneg x) hx (by omega)
  have hp : (0 : ℝ) < p := by exact_mod_cast (by omega : 0 < p)
  exact mul_neg_of_pos_of_neg hp (by linarith)

lemma large (h : 5 ≤ p) : 2 * p + 1 < 2 ^ p := by
  induction p, h using Nat.le_induction with
  | base => decide
  | succ n _ ih => rw [pow_succ]; omega

/-- Step 2. There is exactly one root in each of the three intervals. -/
theorem three_real (hp : p.Prime) (h5 : 5 ≤ p) : Nat.card ((f p).rootSet ℝ) = 3 := by
  have two := hp.two_le
  have odd := hp.odd_of_ne_two (by omega)
  have hc := F_continuous p
  have up1 : StrictMonoOn (F p) (Set.Iic (-1)) :=
    strictMonoOn_of_deriv_pos (convex_Iic _) hc.continuousOn fun x hx => by
      rw [interior_Iic, Set.mem_Iio] at hx
      exact deriv_pos two odd (lt_abs.mpr (Or.inr (by linarith)))
  have down : StrictAntiOn (F p) (Set.Icc (-1) 1) :=
    strictAntiOn_of_deriv_neg (convex_Icc _ _) hc.continuousOn fun x hx => by
      rw [interior_Icc] at hx
      exact deriv_neg two odd (abs_lt.mpr hx)
  have up2 : StrictMonoOn (F p) (Set.Ici 1) :=
    strictMonoOn_of_deriv_pos (convex_Ici _) hc.continuousOn fun x hx => by
      rw [interior_Ici, Set.mem_Ioi] at hx
      exact deriv_pos two odd (lt_abs.mpr (Or.inl hx))
  have hp5 : (5 : ℝ) ≤ p := by exact_mod_cast h5
  have big : (2 * p + 1 : ℝ) < 2 ^ p := by
    have := large h5
    exact_mod_cast this
  have vm1 : F p (-1) = p := by simp [F, odd.neg_one_pow]
  have v1 : F p 1 = 2 - p := by simp [F]; ring
  have vm2 : F p (-2) < 0 := by rw [F, odd.neg_pow]; linarith
  have v2 : 0 < F p 2 := by rw [F]; linarith
  obtain ⟨a, ha, ea⟩ := intermediate_value_Ioo (by norm_num : (-2 : ℝ) ≤ -1) hc.continuousOn
    (show (0 : ℝ) ∈ Set.Ioo _ _ from ⟨vm2, by rw [vm1]; linarith⟩)
  obtain ⟨b, hb, eb⟩ := intermediate_value_Ioo' (by norm_num : (-1 : ℝ) ≤ 1) hc.continuousOn
    (show (0 : ℝ) ∈ Set.Ioo _ _ from ⟨by rw [v1]; linarith, by rw [vm1]; linarith⟩)
  obtain ⟨c, hc', ec⟩ := intermediate_value_Ioo (by norm_num : (1 : ℝ) ≤ 2) hc.continuousOn
    (show (0 : ℝ) ∈ Set.Ioo _ _ from ⟨by rw [v1]; linarith, v2⟩)
  have set : (f p).rootSet ℝ = {a, b, c} := by
    ext x
    have mem : x ∈ (f p).rootSet ℝ ↔ F p x = 0 := by
      rw [mem_rootSet, and_iff_right (irreducible hp (by omega)).ne_zero]
      simp [f, F]
    rw [mem]
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · intro hx
      rcases le_total x (-1) with h | h
      · exact Or.inl (up1.injOn h ha.2.le (hx.trans ea.symm))
      rcases le_total x 1 with h' | h'
      · exact Or.inr (Or.inl (down.injOn ⟨h, h'⟩ ⟨hb.1.le, hb.2.le⟩ (hx.trans eb.symm)))
      · exact Or.inr (Or.inr (up2.injOn h' hc'.1.le (hx.trans ec.symm)))
    · rintro (rfl | rfl | rfl) <;> assumption
  have ab := ha.2.trans hb.1
  have bc := hb.2.trans hc'.1
  rw [Nat.card_coe_set_eq, set]
  exact Set.ncard_eq_three.mpr ⟨a, b, c, ab.ne, (ab.trans bc).ne, bc.ne, rfl⟩

/-- `fld.radical.every-prime.proof`. For a prime `p ≥ 5` the polynomial `x ^ p - p x + 1` is irreducible
over `ℚ`, has exactly three real roots, and is not solvable by radicals. -/
theorem main (p : ℕ) (hp : p.Prime) (h5 : 5 ≤ p) :
    Irreducible (X ^ p - C (p : ℚ) * X + 1 : ℚ[X]) ∧
    Nat.card ((X ^ p - C (p : ℚ) * X + 1 : ℚ[X]).rootSet ℝ) = 3 ∧
    ¬ PrimeDegree.SolvableByRadicals (X ^ p - C (p : ℚ) * X + 1 : ℚ[X]) := by
  have irr := irreducible hp (by omega : p ≠ 2)
  refine ⟨irr, three_real hp h5, fun rad => ?_⟩
  -- Step 3
  have h := RealRoots.kronecker (f p) irr p hp (by omega) (f_natDegree hp.two_le) rad
  rw [three_real hp h5] at h
  omega

end

end Arche.Lessons.Next.N3Radicals.EveryPrime
