import Mathlib

open Polynomial Finset
namespace Arche.Lessons.Modular.WolstenholmePolynomial

variable {p : ℕ} [hp : Fact p.Prime]

noncomputable def f (p : ℕ) : ℤ[X] :=
  ∏ i ∈ range (p-1), (X - C ((i:ℤ)+1))

private lemma inner (h : 5 ≤ p) : (p:ℤ) ∣ (f p).coeff 2 := by
  let g : (ZMod p)[X] := X^p-X
  have roots : g.roots = univ.val := by
    simpa [ZMod.card,g] using FiniteField.roots_X_pow_card_sub_X (ZMod p)
  have mon : g.Monic := monic_X_pow_sub (by rw [degree_X]; exact_mod_cast hp.out.one_lt)
  have fac : (∏ x : ZMod p, (X-C x)) = g := by
    have e := prod_multiset_X_sub_C_of_monic_of_roots_card_eq mon
      (by rw [roots]; simp [g, natDegree_X_pow_sub_X hp.out.one_lt, ZMod.card])
    rw [roots] at e
    exact e
  have eq : X * (f p).map (Int.castRingHom (ZMod p)) = g := by
    trans ∏ i ∈ range p, (X-C (i : ZMod p))
    · conv_rhs => arg 1; rw [← Nat.sub_add_cancel hp.out.pos]
      rw [prod_range_succ', mul_comm, f, Polynomial.map_prod]
      simp [Polynomial.map_sub]
    · rw [← fac]
      apply prod_bij' (fun (i : ℕ) _ => (i : ZMod p)) (fun x _ => x.val)
      · simp
      · exact fun x _ => mem_range.mpr x.val_lt
      · exact fun i hi => ZMod.val_cast_of_lt (mem_range.mp hi)
      · simp
      · simp
  have e := congrArg (fun q : (ZMod p)[X] => q.coeff (2+1)) eq
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
  simpa [coeff_X_mul, coeff_map, g, coeff_X_pow, coeff_X, show p ≠ 3 by omega,
    show 3 ≠ p by omega] using e

private lemma values (h : 5 ≤ p) :
    (f p).eval (p:ℤ) = (p-1).factorial ∧ (f p).coeff 0 = (p-1).factorial ∧
    (f p).eval (-(p:ℤ)) = ((2*p-1).choose (p-1) : ℤ) * (p-1).factorial := by
  have sign := hp.out.even_sub_one (by omega)
  have neg (u : ℕ → ℤ) : (∏ i ∈ range (p-1), -u i) = ∏ i ∈ range (p-1), u i := by
    rw [prod_neg, card_range, sign.neg_one_pow, one_mul]
  have fact : ((p-1).factorial : ℤ) = ∏ i ∈ range (p-1), ((i:ℤ)+1) := by
    rw [Nat.factorial_eq_prod_range_add_one]; push_cast; rfl
  refine ⟨?_,?_,?_⟩
  · rw [fact, ← prod_range_reflect _ (p-1), f, eval_prod]
    apply prod_congr rfl
    intro i hi
    simp only [eval_sub, eval_X, eval_C]
    simp only [mem_range] at hi
    omega
  · rw [coeff_zero_eq_eval_zero, f, eval_prod, fact]
    simp only [eval_sub, eval_X, eval_C, zero_sub]
    exact neg _
  · have e := Nat.ascFactorial_eq_factorial_mul_choose p (p-1)
    rw [show p+(p-1) = 2*p-1 by omega, Nat.ascFactorial_eq_prod_range] at e
    rw [mul_comm, ← Nat.cast_mul, ← e, Nat.cast_prod, f, eval_prod]
    rw [← neg (fun i => ((p+1+i : ℕ) : ℤ))]
    apply prod_congr rfl
    intro i _
    simp
    ring

private lemma expandAt (q : ℤ[X]) (x : ℤ) :
    q.eval x - q.coeff 0 = x*q.coeff 1 + x^2*q.coeff 2 + x^3*q.divX.divX.divX.eval x := by
  have step (u : ℤ[X]) : u.eval x = u.divX.eval x*x + u.coeff 0 := by
    conv_lhs => rw [← divX_mul_X_add u]
    simp
  rw [step q, step q.divX, step q.divX.divX]
  simp only [coeff_divX]
  ring

/-- nt.modular.wolstenholme.proof-one-polynomial-at-two-points. -/
theorem polynomial (h : 5 ≤ p) : (2*p-1).choose (p-1) ≡ 1 [MOD p^3] := by
  obtain ⟨plus,zero,minus⟩ := values h
  obtain ⟨b,hb⟩ := inner h
  have lin : (p:ℤ)^2 ∣ (f p).coeff 1 := by
    apply Int.dvd_of_mul_dvd_mul_left (show (p:ℤ) ≠ 0 by omega)
    have e := expandAt (f p) p
    rw [plus,zero,hb] at e
    refine ⟨-b - (f p).divX.divX.divX.eval (p:ℤ), ?_⟩
    linear_combination -e
  obtain ⟨a,ha⟩ := lin
  have diff : (p:ℤ)^3 ∣ (f p).eval (-(p:ℤ)) - (f p).coeff 0 := by
    rw [expandAt, ha, hb]
    exact ⟨-a+b-(f p).divX.divX.divX.eval (-(p:ℤ)), by ring⟩
  rw [minus,zero] at diff
  have co := hp.out.coprime_iff_not_dvd.mpr
    (show ¬p ∣ (p-1).factorial by rw [hp.out.dvd_factorial]; omega)
  symm
  apply Nat.ModEq.cancel_right_of_coprime (co.pow_left 3)
  rw [Nat.modEq_iff_dvd, one_mul, Nat.cast_pow, Nat.cast_mul]
  exact diff

/-- nt.modular.eg-wolstenholme, with signed coefficients. -/
theorem examples :
    (X-1 : ℤ[X])*(X-2)*(X-3)*(X-4) = X^4-10*X^3+35*X^2-50*X+24 ∧
    (5:ℤ) ∣ -10 ∧ (5:ℤ) ∣ 35 ∧ (5:ℤ) ∣ -50 ∧ (25:ℤ) ∣ -50 ∧
    24 ≡ -1 [ZMOD 5] ∧
    (1+1/2+1/3+1/4 : ℚ) = 50/24 ∧ (50/24 : ℚ) = 25/12 ∧
    Nat.choose 9 4 = 126 ∧ 126 = 1+5^3 ∧
    (X-1 : ℤ[X])*(X-2)*(X-3)*(X-4)*(X-5)*(X-6) =
      X^6-21*X^5+175*X^4-735*X^3+1624*X^2-1764*X+720 ∧
    (7:ℤ) ∣ -21 ∧ (7:ℤ) ∣ 175 ∧ (7:ℤ) ∣ -735 ∧ (7:ℤ) ∣ 1624 ∧
    (7:ℤ) ∣ -1764 ∧ 720 = 7*103-1 ∧ (-1764:ℤ) = -(49*36) ∧
    (1+1/2+1/3+1/4+1/5+1/6 : ℚ) = 49/20 ∧
    Nat.choose 13 6 = 1716 ∧ 1716 = 1+5*7^3 ∧
    (X-1 : ℤ[X])*(X-2) = X^2-3*X+2 ∧
    (3:ℤ) ∣ -3 ∧ ¬(9:ℤ) ∣ -3 ∧ (1+1/2 : ℚ) = 3/2 ∧
    Nat.choose 5 2 = 10 ∧ 10 = 1+3^2 := by
  refine ⟨by ring, by decide, by decide, by decide, by decide, by decide,
    by norm_num, by norm_num, by decide, by decide, by ring, by decide, by decide,
    by decide, by decide, by decide, by decide, by decide, by norm_num, by decide,
    by decide, by ring, by decide, by decide, by norm_num, by decide, by decide⟩

end Arche.Lessons.Modular.WolstenholmePolynomial
