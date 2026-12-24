import Mathlib

namespace Arche.Lessons.Approximation.Roots

private lemma halfSquare {p q : ℤ} (h : p^2 = 2*q^2) : 2 ∣ p := by
  by_contra hn
  obtain ⟨k,hk⟩ := Int.not_even_iff_odd.mp (mt even_iff_two_dvd.mp hn)
  have ho : Odd (p^2) := ⟨2*k^2+2*k, by rw [hk]; ring⟩
  exact Int.not_even_iff_odd.mpr ho (even_iff_two_dvd.mpr ⟨_,h⟩)

/-- nt.approx.root-two.proof-by-parity. Repeated halving decreases the denominator. -/
theorem parity (p q : ℤ) (hq : 1 ≤ q) : p^2 ≠ 2*q^2 := by
  intro h
  obtain ⟨r,hr⟩ := halfSquare h
  have hq2 : q^2 = 2*r^2 := by rw [hr] at h; nlinarith
  obtain ⟨s,hs⟩ := halfSquare hq2
  exact parity r s (by omega) (by rw [hs] at hq2; nlinarith)
termination_by q.toNat
decreasing_by omega

private noncomputable abbrev v := padicValInt 2

private lemma splitOdd (m : ℤ) (hm : m ≠ 0) :
    ∃ r : ℤ, m = 2^v m * r ∧ Odd r := by
  obtain ⟨r,hr⟩ := padicValInt_dvd (p := 2) m
  refine ⟨r, hr, Int.not_even_iff_odd.mp fun he => ?_⟩
  have h := (padicValInt_dvd_iff (p := 2) (v m+1) m).mp (by
    rw [pow_succ]
    conv_rhs => rw [hr]
    exact mul_dvd_mul_left _ (even_iff_two_dvd.mp he))
  exact Nat.not_succ_le_self _ (h.resolve_left hm)

private lemma count (m n : ℤ) (hm : m ≠ 0) (hn : n ≠ 0) :
    v (m*n) = v m + v n := by
  obtain ⟨r,hr,or'⟩ := splitOdd m hm
  obtain ⟨s,hs,os⟩ := splitOdd n hn
  have e : m*n = 2^(v m+v n)*(r*s) := by
    rw [pow_add]; linear_combination n*hr + (2:ℤ)^v m*r*hs
  apply le_antisymm
  · by_contra! h
    have d := dvd_trans (pow_dvd_pow (2:ℤ) h) (padicValInt_dvd (p := 2) (m*n))
    rw [pow_succ, e] at d
    exact Int.not_even_iff_odd.mpr (or'.mul os)
      (even_iff_two_dvd.mpr ((mul_dvd_mul_iff_left (by positivity : (2:ℤ)^(v m+v n) ≠ 0)).mp d))
  · exact ((padicValInt_dvd_iff (p := 2) _ _).mp ⟨_,e⟩).resolve_left (mul_ne_zero hm hn)

/-- nt.approx.root-two.proof-by-counting-twos. No coprimality is needed. -/
theorem counting (p q : ℤ) (hq : q ≠ 0) : p^2 ≠ 2*q^2 := by
  intro e
  have hp : p ≠ 0 := by intro h; simp [h,hq] at e
  rw [sq,sq] at e
  have h := congrArg v e
  have two : v 2 = 1 := padicValInt.self (p := 2) (by decide)
  rw [count p p hp hp, count 2 _ (by decide) (mul_ne_zero hq hq), two, count q q hq hq] at h
  omega

/-- nt.approx.root-two.proof-by-small-powers. -/
theorem smallPowers : Irrational (Real.sqrt 2) := by
  have h := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)
  have l := Real.sqrt_nonneg 2
  have form (k : ℕ) : ∃ a b : ℤ, (Real.sqrt 2-1)^k = a+b*Real.sqrt 2 := by
    induction k with
    | zero => exact ⟨1,0,by simp⟩
    | succ k ih =>
      obtain ⟨a,b,e⟩ := ih
      refine ⟨2*b-a,a-b,?_⟩
      rw [pow_succ,e]; push_cast; linear_combination (b:ℝ)*h
  rintro ⟨r,er⟩
  have dq : (0:ℝ) < r.den := by exact_mod_cast r.den_pos
  have num : (r.den:ℝ)*Real.sqrt 2 = r.num := by
    rw [← er]; exact_mod_cast r.den_mul_eq_num
  obtain ⟨k,hk⟩ := exists_pow_lt_of_lt_one (by positivity : (0:ℝ) < 1/r.den)
    (by norm_num : (1:ℝ)/2 < 1)
  obtain ⟨a,b,e⟩ := form k
  let z : ℤ := r.den*a+r.num*b
  have ez : (z:ℝ) = r.den*(Real.sqrt 2-1)^k := by
    unfold z; rw [e]; push_cast; rw [← num]; ring
  have pos : 0 < Real.sqrt 2-1 := by nlinarith
  have zp : 0 < z := by exact_mod_cast (show (0:ℝ) < z by rw [ez]; positivity)
  have ub := (lt_div_iff₀' dq).mp
    ((pow_le_pow_left₀ pos.le (by nlinarith : Real.sqrt 2-1 ≤ 1/2) k).trans_lt hk)
  rw [← ez] at ub
  have : z < 1 := by exact_mod_cast ub
  omega

private lemma reduced (r : ℚ) (k : ℕ) (d : (r.den:ℤ) ∣ r.num^k) : r.den = 1 := by
  by_contra h
  obtain ⟨p,hp,hd⟩ := Nat.exists_prime_and_dvd h
  have prime : Prime (p:ℤ) := Int.prime_iff_natAbs_prime.mpr (by simpa)
  have dp := prime.dvd_of_dvd_pow (dvd_trans (by exact_mod_cast hd : (p:ℤ) ∣ r.den) d)
  have da : p ∣ r.num.natAbs := by simpa using Int.natAbs_dvd_natAbs.mpr dp
  exact hp.not_dvd_one (r.reduced.gcd_eq_one ▸ Nat.dvd_gcd da hd)

/-- nt.approx.rational-root.proof. Coefficients below the leading term are indexed from zero. -/
theorem rationalRoot (n : ℕ) (hn : 1 ≤ n) (c : ℕ → ℤ) (r : ℚ)
    (h : r^n + ∑ i ∈ Finset.range n, (c i:ℚ)*r^i = 0) :
    ∃ z : ℤ, r = z ∧ z ∣ c 0 := by
  have clear : r.num^n + ∑ i ∈ Finset.range n, c i*r.num^i*(r.den:ℤ)^(n-i) = 0 := by
    apply Int.cast_injective (α := ℚ)
    push_cast
    rw [← r.den_mul_eq_num, mul_pow, ← zero_mul ((r.den:ℚ)^n)] -- scale each term
    conv_rhs => rw [← h]
    rw [add_mul, Finset.sum_mul, mul_comm ((r.den:ℚ)^n)]
    congr 1
    apply Finset.sum_congr rfl
    intro i hi
    rw [mul_pow]
    conv_rhs => rw [← Nat.add_sub_of_le (Finset.mem_range.mp hi).le, pow_add]
    ring
  have den := reduced r n (by
    rw [eq_neg_of_add_eq_zero_left clear]
    apply dvd_neg.mpr
    exact Finset.dvd_sum fun i hi => dvd_mul_of_dvd_right
      (dvd_pow_self _ (by have := Finset.mem_range.mp hi; omega)) _)
  have whole : r = (r.num:ℚ) := by simpa [den] using r.den_mul_eq_num
  refine ⟨_,whole,?_⟩
  obtain ⟨m,hm⟩ := Nat.exists_eq_succ_of_ne_zero (show n ≠ 0 by omega)
  rw [hm,Finset.sum_range_succ'] at clear
  simp only [den,Nat.cast_one,one_pow,mul_one,pow_zero] at clear
  rw [← add_assoc] at clear
  rw [eq_neg_of_add_eq_zero_right clear]
  apply dvd_neg.mpr
  exact dvd_add (dvd_pow_self _ (by omega)) (Finset.dvd_sum fun i _ =>
    dvd_mul_of_dvd_right (dvd_pow_self _ (by omega)) _)

/-- nt.approx.root-n.proof-by-prime-divisors. -/
theorem primeRoot (n : ℕ) (r : ℚ) (h : (r:ℝ) = Real.sqrt n) :
    ∃ z : ℤ, Real.sqrt n = z := by
  have eq : r.num^2 = (n:ℤ)*r.den^2 := by
    apply Int.cast_injective (α := ℝ)
    push_cast
    have e : (r.den:ℝ)*r = r.num := by exact_mod_cast r.den_mul_eq_num
    rw [← e,h,mul_pow,Real.sq_sqrt (by positivity),mul_comm]
  have den := reduced r 2 (eq.symm ▸ dvd_mul_of_dvd_right (dvd_pow_self _ (by decide : 2 ≠ 0)) _)
  exact ⟨r.num,by rw [← h,Rat.cast_def,den]; simp⟩

/-- nt.approx.root-n.proof-by-descent. -/
theorem descent (n : ℕ) (r : ℚ) (h : (r:ℝ) = Real.sqrt n) :
    ∃ z : ℤ, Real.sqrt n = z := by
  classical
  let x := Real.sqrt n
  let P (q : ℕ) := 0 < q ∧ ∃ p : ℤ, (q:ℝ)*x = p
  have ex : ∃ q, P q := ⟨r.den,r.den_pos,r.num,by
    unfold x; rw [← h]; exact_mod_cast r.den_mul_eq_num⟩
  let q := Nat.find ex
  obtain ⟨hq,p,hp⟩ : P q := Nat.find_spec ex
  let m := ⌊x⌋
  let d : ℤ := p-q*m
  have ed : (d:ℝ) = q*(x-m) := by unfold d; push_cast; rw [← hp]; ring
  have pos : (0:ℝ) < q := by positivity
  have lo : 0 ≤ d := by exact_mod_cast (show (0:ℝ) ≤ d by
    rw [ed]; exact mul_nonneg pos.le (sub_nonneg.mpr (Int.floor_le x)))
  have hi : d < (q:ℤ) := by
    have u := mul_lt_mul_of_pos_left (Int.lt_floor_add_one x) pos
    exact_mod_cast (show (d:ℝ) < q by rw [ed]; unfold m; linarith)
  have zero : d = 0 := by
    by_contra hn
    apply Nat.find_min ex (show d.toNat < q by omega)
    refine ⟨by omega, (q:ℤ)*n-m*p,?_⟩
    rw [← Int.cast_natCast,Int.toNat_of_nonneg lo,ed]
    push_cast
    rw [← hp]
    unfold x
    linear_combination (q:ℝ)*Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) n)
  rw [zero,Int.cast_zero] at ed
  exact ⟨m, sub_eq_zero.mp ((mul_eq_zero.mp ed.symm).resolve_left pos.ne')⟩

end Arche.Lessons.Approximation.Roots
