import Arche.Lessons.Rings.Reciprocal

namespace Arche.Reciprocal
open Polynomial
variable {K : Type*} [Field K] {p q : K[X]}

theorem oddEval (s : p.reverse = p) (o : Odd p.natDegree) : eval (-1) p = 0 := by
  obtain ⟨n,d⟩ := o
  let t (i : ℕ) := p.coeff i * (-1:K)^i
  have pair (i : ℕ) (hi : i < n+1) : t i + t (n+1+(n-i)) = 0 := by
    let j := n+1+(n-i)
    have co : p.coeff i = p.coeff j := by
      calc p.coeff i = p.reverse.coeff i := by rw [s]
           _ = p.coeff j := by
            rw [coeff_reverse,revAt_le (by omega)]
            congr 1
            unfold j
            omega
    have pow : (-1:K)^j = -(-1:K)^i := by
      have e : j = i + (2*(n-i)+1) := by unfold j; omega
      rw [e,pow_add,Odd.neg_one_pow (show Odd (2*(n-i)+1) from ⟨_,rfl⟩),mul_neg_one]
    change p.coeff i * (-1:K)^i + p.coeff j * (-1:K)^j = 0
    rw [co,pow,mul_neg,add_neg_cancel]
  rw [eval_eq_sum_range,d,show 2*n+1+1 = n+1+(n+1) by omega]
  change ∑ i ∈ Finset.range (n+1+(n+1)), t i = 0
  rw [Finset.sum_range_add,← Finset.sum_range_reflect (fun i => t (n+1+i)) (n+1),
    ← Finset.sum_add_distrib]
  exact Finset.sum_eq_zero fun i hi => pair i (Finset.mem_range.mp hi)

theorem evenDegree (s : p.reverse = p) (irr : Irreducible p)
    (exc : ¬ Associated p (1+X)) : Even p.natDegree := by
  by_contra he
  have root := oddEval s (Nat.not_even_iff_odd.mp he)
  have dvd : 1+X ∣ p := by
    rw [add_comm,← sub_neg_eq_add,← C_1,← C_neg]
    exact dvd_iff_isRoot.mpr root
  have nu : ¬ IsUnit (1+X : K[X]) :=
    (irreducible_of_degree_eq_one (by compute_degree!) : Irreducible (1+X : K[X])).not_isUnit
  exact exc ((irr.dvd_iff.mp dvd).resolve_left nu)

theorem counterOdd :
    (C 2 + C 2*X : ℚ[X]) ≠ 1+X ∧
    (C 2 + C 2*X : ℚ[X]).reverse = C 2+C 2*X ∧
    Irreducible (C 2 + C 2*X : ℚ[X]) ∧ (C 2 + C 2*X : ℚ[X]).natDegree = 1 ∧
    Associated (C 2 + C 2*X : ℚ[X]) (1+X) := by
  let f : ℚ[X] := C 2+C 2*X
  have d : f.natDegree = 1 := by unfold f; compute_degree!
  refine ⟨?_,?_,irreducible_of_degree_eq_one (by compute_degree!),d,?_⟩
  · intro h
    have := congrArg (eval (0:ℚ)) h
    norm_num at this
  · change f.reverse = f
    ext i
    rw [coeff_reverse,d]
    by_cases h : i ≤ 1
    · rw [revAt_le h]
      interval_cases i <;> norm_num [f,coeff_C]
    rw [revAt_eq_self_of_lt (by omega)]
  · rw [show (C 2 + C 2*X : ℚ[X]) = C 2*(1+X) by rw [mul_add,mul_one]]
    exact associated_unit_mul_left _ _ (isUnit_C.mpr (isUnit_iff_ne_zero.mpr (by norm_num)))

private theorem scales (h : Associated p q) :
    ∃ a : K, a ≠ 0 ∧ p = C a * q := by
  obtain ⟨u,e⟩ := h.symm
  obtain ⟨a,ha,eq⟩ := Polynomial.isUnit_iff.mp u.isUnit
  exact ⟨a,ha.ne_zero,by rw [eq,mul_comm,e]⟩

theorem matching (ip : Irreducible p) (iq : Irreducible q)
    (s : (p*q).reverse = p*q) (div : p ∣ p.reverse) :
    ∃ a : K, (a = 1 ∨ a = -1) ∧ p = C a * p.reverse ∧ q = C a * q.reverse := by
  have n := start (mul_ne_zero ip.ne_zero iq.ne_zero)
  rw [s,mul_coeff_zero] at n
  have p0 := left_ne_zero_of_mul n
  have i := reverseIrr p0 ip
  obtain ⟨a,_,e⟩ := scales ((i.dvd_iff.mp div).resolve_left ip.not_isUnit).symm
  have v : p.coeff 0 = a * p.leadingCoeff := by
    simpa only [coeff_C_mul,coeff_zero_reverse] using congrArg (fun r : K[X] => r.coeff 0) e
  have w : p.leadingCoeff = a * p.coeff 0 := by
    have t := congrArg (fun r : K[X] => r.coeff p.natDegree) e
    change p.coeff p.natDegree = _
    simpa only [coeff_C_mul,coeff_reverse,revAt_le le_rfl,tsub_self] using t
  have sq : a^2 = 1 := by
    rw [w,← mul_assoc,← pow_two] at v
    exact mul_right_cancel₀ p0 (v.symm.trans (one_mul _).symm)
  refine ⟨a,sq_eq_one_iff.mp sq,e,?_⟩
  have er : p.reverse = C a * p := by
    calc p.reverse = (C a*C a)*p.reverse := by rw [← map_mul,← pow_two,sq,map_one,one_mul]
         _ = _ := by rw [mul_assoc,← e]
  apply mul_left_cancel₀ ip.ne_zero
  rw [← mul_assoc,mul_comm p (C a),← er,← (laws p q).1,s]

theorem exchanged (ip : Irreducible p) (iq : Irreducible q)
    (s : (p*q).reverse = p*q) (div : p ∣ q.reverse) :
    ∃ a : K, a ≠ 0 ∧ p = C a * q.reverse ∧ q = C a⁻¹ * p.reverse := by
  have n := start (mul_ne_zero ip.ne_zero iq.ne_zero)
  rw [s,mul_coeff_zero] at n
  have i := reverseIrr (right_ne_zero_of_mul n) iq
  obtain ⟨a,ha,e⟩ := scales ((i.dvd_iff.mp div).resolve_left ip.not_isUnit).symm
  refine ⟨a,ha,e,?_⟩
  apply mul_left_cancel₀ ip.ne_zero
  calc p*q = p.reverse*q.reverse := by rw [← (laws p q).1,s]
       _ = (C a*C a⁻¹) * (p.reverse*q.reverse) := by rw [← map_mul,mul_inv_cancel₀ ha,map_one,one_mul]
       _ = C a*q.reverse * (C a⁻¹*p.reverse) := by ring
       _ = _ := by rw [← e]

theorem direct (ip : Irreducible p) (iq : Irreducible q) (s : (p*q).reverse = p*q) :
    (p ∣ p.reverse ∨ p ∣ q.reverse) ∧
    (p ∣ p.reverse → ∃ a : K, (a = 1 ∨ a = -1) ∧ p = C a * p.reverse ∧ q = C a * q.reverse) := by
  have d : p ∣ p.reverse*q.reverse := by rw [← (laws p q).1,s]; exact dvd_mul_right _ _
  exact ⟨ip.prime.dvd_or_dvd d,matching ip iq s⟩

theorem alternatives (ip : Irreducible p) (iq : Irreducible q) (s : (p*q).reverse = p*q) :
    (p ∣ q.reverse → ∃ a : K, a ≠ 0 ∧ p = C a * q.reverse ∧ q = C a⁻¹ * p.reverse) ∧
    ((∃ a : K, (a = 1 ∨ a = -1) ∧ p = C a * p.reverse ∧ q = C a * q.reverse) ∨
    (∃ a : K, a ≠ 0 ∧ p = C a * q.reverse ∧ q = C a⁻¹ * p.reverse)) := by
  refine ⟨exchanged ip iq s,?_⟩
  exact (direct ip iq s).1.imp (direct ip iq s).2 (exchanged ip iq s)

theorem classification (ip : Irreducible p) (iq : Irreducible q) (s : (p*q).reverse = p*q) :
    (p ∣ p.reverse ∨ p ∣ q.reverse) ∧
    (p ∣ p.reverse → ∃ a : K, (a = 1 ∨ a = -1) ∧ p = C a * p.reverse ∧ q = C a * q.reverse) ∧
    (p ∣ q.reverse → ∃ a : K, a ≠ 0 ∧ p = C a * q.reverse ∧ q = C a⁻¹ * p.reverse) ∧
    ((∃ a : K, (a = 1 ∨ a = -1) ∧ p = C a * p.reverse ∧ q = C a * q.reverse) ∨
    (∃ a : K, a ≠ 0 ∧ p = C a * q.reverse ∧ q = C a⁻¹ * p.reverse)) :=
  ⟨(direct ip iq s).1,(direct ip iq s).2,alternatives ip iq s⟩

/-- The direct match and a pair for which both signs are negative. -/
theorem directExercise (ip : Irreducible p) (iq : Irreducible q) (s : (p*q).reverse = p*q) :
    ((p ∣ p.reverse ∨ p ∣ q.reverse) ∧
      (p ∣ p.reverse → ∃ a : K, (a = 1 ∨ a = -1) ∧ p = C a * p.reverse ∧ q = C a * q.reverse)) ∧
    let f := (X - 1 : ℚ[X])
    Irreducible f ∧ f.reverse = 1 - X ∧ f = C (-1) * f.reverse ∧
      f*f = X^2 - 2*X + 1 ∧ (f*f).reverse = f*f := by
  refine ⟨direct ip iq s, ?_⟩
  let f := (X - 1 : ℚ[X])
  have d : f.natDegree = 1 := by unfold f; compute_degree!
  have rev : f.reverse = 1 - X := by
    ext i
    rw [coeff_reverse,d]
    by_cases h : i ≤ 1
    · rw [revAt_le h]
      interval_cases i <;> simp [f, coeff_one]
    rw [revAt_eq_self_of_lt (by omega)]
    simp [f, coeff_X, coeff_one, show i ≠ 1 by omega, show i ≠ 0 by omega]
  change Irreducible f ∧ f.reverse = 1 - X ∧ f = C (-1) * f.reverse ∧
    f*f = X^2 - 2*X + 1 ∧ (f*f).reverse = f*f
  refine ⟨irreducible_of_degree_eq_one (by unfold f; compute_degree!),rev,?_,?_,?_⟩
  · rw [rev,map_neg,map_one]
    unfold f
    ring
  · unfold f
    ring
  · rw [(laws f f).1,rev]
    unfold f
    ring

end Arche.Reciprocal
