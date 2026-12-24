import Mathlib

namespace Arche.Lessons.EllipticCurves.Congruent

def Triangle (n a b c : ℚ) : Prop :=
  0 < a ∧ 0 < b ∧ 0 < c ∧ a^2+b^2=c^2 ∧ a*b/2=n

/-- nt.elliptic.congruent.proof, step 1. -/
theorem correspondence (n : ℤ) (hn : 1 ≤ n) :
    (∃ a b c, Triangle n a b c) ↔
    ∃ x y : ℚ, y ≠ 0 ∧ y^2=x^3-(n:ℚ)^2*x := by
  have hn' : 0 < (n : ℚ) := by exact_mod_cast (show 0 < n by omega)
  constructor
  · rintro ⟨a,b,c,ha,hb,hc,h,t⟩
    let x := c^2/4
    have low : x-n = ((a-b)/2)^2 := by unfold x; linarith
    have high : x+n = ((a+b)/2)^2 := by unfold x; linarith
    have curve : (c*(a^2-b^2)/8)^2 = x^3-(n:ℚ)^2*x := by
      rw [show x^3-(n:ℚ)^2*x = x*(x-n)*(x+n) by ring, low, high]
      unfold x; ring
    have ne : a ≠ b := by
      rintro rfl
      have q : (c/a)^2 = 2 := by field_simp; linarith
      apply irrational_sqrt_two.ne_rat (c/a)
      have e : ((↑(c/a) : ℝ))^2 = 2 := by exact_mod_cast q
      rw [← e, Real.sqrt_sq (by positivity)]
    exact ⟨x, _, div_ne_zero (mul_ne_zero hc.ne'
      (by rw [sq_sub_sq]; exact mul_ne_zero (by positivity) (sub_ne_zero.mpr ne)))
      (by norm_num), curve⟩
  · rintro ⟨x,y,hy,e⟩
    have prod : x*(x^2-(n:ℚ)^2)=y^2 := by linarith
    have nz : x*(x^2-(n:ℚ)^2) ≠ 0 := by rw [prod]; positivity
    have hx := left_ne_zero_of_mul nz
    have hd := right_ne_zero_of_mul nz
    refine ⟨|(x^2-(n:ℚ)^2)/y|, |2*(n:ℚ)*x/y|, (x^2+(n:ℚ)^2)/|y|,
      abs_pos.mpr (div_ne_zero hd hy), abs_pos.mpr (by positivity), by positivity, ?_, ?_⟩
    · rw [sq_abs, sq_abs, div_pow, div_pow, div_pow, sq_abs]
      ring
    · rw [← abs_mul, show (x^2-(n:ℚ)^2)/y*(2*(n:ℚ)*x/y) =
        2*n*(x*(x^2-(n:ℚ)^2))/y^2 by ring, prod, mul_div_cancel_right₀ _ (by positivity),
        abs_of_pos (by positivity)]
      ring

private lemma root {a b k : ℤ} (ha : 0 < a) (h : IsCoprime a b) (e : a*b=k^2) :
    ∃ r : ℤ, 0 < r ∧ a=r^2 := by
  obtain ⟨r,h'|h'⟩ := Int.sq_of_gcd_eq_one (Int.isCoprime_iff_gcd_eq_one.mp h) e
  · exact ⟨|r|, abs_pos.mpr (by intro hr; subst r; norm_num at h'; omega), by rwa [sq_abs]⟩
  · nlinarith

private lemma factors {m n k : ℤ} (hn : 0 < n) (hm : n < m) (h : IsCoprime m n)
    (ho : (m+n)%2=1) (e : m*n*(m+n)*(m-n)=k^2) :
    ∃ r s u v : ℤ, 0 < r ∧ 0 < s ∧ 0 < u ∧ 0 < v ∧
      m=r^2 ∧ n=s^2 ∧ m+n=u^2 ∧ m-n=v^2 := by
  have mp : IsCoprime m (m+n) := by simpa using h.mul_add_left_right 1
  have np : IsCoprime n (m+n) := by simpa using h.symm.add_mul_left_right 1
  have md : IsCoprime m (m-n) := by
    simpa [sub_eq_add_neg] using h.neg_right.mul_add_left_right 1
  have nd : IsCoprime n (m-n) := by
    simpa [sub_eq_add_neg] using h.symm.add_mul_left_right (-1)
  have pd : IsCoprime (m+n) (m-n) := by
    have odd : Odd (m+n) := ⟨(m+n)/2, by omega⟩
    have t := (odd.isCoprime_two.mul_right np.symm).neg_right.add_mul_left_right 1
    convert t using 1
    ring
  obtain ⟨r,hr,er⟩ := root (by omega : 0 < m) ((h.mul_right mp).mul_right md)
    (by linear_combination e : m*(n*(m+n)*(m-n))=k^2)
  obtain ⟨s,hs,es⟩ := root hn ((h.symm.mul_right np).mul_right nd)
    (by linear_combination e : n*(m*(m+n)*(m-n))=k^2)
  obtain ⟨u,hu,eu⟩ := root (by omega : 0 < m+n) ((mp.symm.mul_right np.symm).mul_right pd)
    (by linear_combination e : (m+n)*(m*n*(m-n))=k^2)
  obtain ⟨v,hv,ev⟩ := root (by omega : 0 < m-n) ((md.symm.mul_right nd.symm).mul_right pd.symm)
    (by linear_combination e : (m-n)*(m*n*(m+n))=k^2)
  exact ⟨r,s,u,v,hr,hs,hu,hv,er,es,eu,ev⟩

def Bad (c : ℤ) := ∃ a b k : ℤ, 0 < a ∧ 0 < b ∧ 0 < c ∧
  PythagoreanTriple a b c ∧ a*b=2*k^2

private lemma smaller {a b c k : ℤ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (t : PythagoreanTriple a b c) (area : a*b=2*k^2)
    (g : a.gcd b = 1) (odd : a%2=1) : ∃ d : ℤ, d.natAbs < c.natAbs ∧ Bad d := by
  obtain ⟨m,n,ea,eb,ec,cp,par,hm⟩ := t.coprime_classification' g odd hc
  have hn : 0 < n := by by_contra! h; nlinarith
  have lt : n < m := by by_contra! h; nlinarith
  have prod : m*n*(m+n)*(m-n)=k^2 := by rw [ea,eb] at area; linarith
  obtain ⟨r,s,u,v,hr,hs,hu,hv,er,es,eu,ev⟩ :=
    factors hn lt (Int.isCoprime_iff_gcd_eq_one.mpr cp) (by omega) prod
  have uv : v < u := by by_contra! h; nlinarith
  have ou : u%2=1 := by
    have h : u^2%2=1 := by omega
    rw [sq, Int.mul_emod] at h
    rcases Int.emod_two_eq_zero_or_one u with e|e <;> simp [e] at h ⊢
  have ov : v%2=1 := by
    have h : v^2%2=1 := by omega
    rw [sq, Int.mul_emod] at h
    rcases Int.emod_two_eq_zero_or_one v with e|e <;> simp [e] at h ⊢
  let A := (u+v)/2
  let B := (u-v)/2
  have eA : 2*A=u+v := by unfold A; omega
  have eB : 2*B=u-v := by unfold B; omega
  have right : PythagoreanTriple A B r := by
    have hh : (2*A)^2+(2*B)^2=4*r^2 := by rw [eA,eB]; linarith
    unfold PythagoreanTriple; linarith
  have ar : s^2=2*A*B := by
    have hh : (2*A)*(2*B)=2*s^2 := by rw [eA,eB]; linarith
    linarith
  have even : Even (s^2) := ⟨A*B, by linarith⟩
  obtain ⟨j,hj⟩ := (Int.even_pow.mp even).1
  have small : r < c := by nlinarith [show r ≤ m by nlinarith]
  refine ⟨r, by omega, A,B,j,by omega,by omega,hr,right,?_⟩
  rw [hj] at ar
  linarith

/-- nt.elliptic.congruent.proof, step 2. Minimise the hypotenuse. -/
theorem descent (c : ℤ) : ¬ Bad c := by
  induction c using (measure (fun z : ℤ => z.natAbs)).wf.induction with
  | h c ih =>
    rintro ⟨a,b,k,ha,hb,hc,t,area⟩
    have g : a.gcd b = 1 := by
      let d : ℤ := a.gcd b
      obtain ⟨x,hx⟩ : d ∣ a := Int.gcd_dvd_left _ _
      obtain ⟨y,hy⟩ : d ∣ b := Int.gcd_dvd_right _ _
      obtain ⟨z,hz⟩ : d ∣ c := t.gcd_dvd
      have hd : 0 < d := by
        have : d ≠ 0 := by intro e; rw [e,zero_mul] at hx; omega
        unfold d at *; omega
      by_contra ne
      have big : 1 < d := by unfold d; omega
      have pos : 0 < z := by by_contra! h; nlinarith
      have small : z < c := by nlinarith
      have dk : d ∣ k := by
        apply (Int.pow_dvd_pow_iff (by decide : 2 ≠ 0)).mp
        by_cases even : Even x
        · obtain ⟨w,hw⟩ := even
          refine ⟨w*y, ?_⟩
          rw [hx,hy,hw] at area; linarith
        have ey : Even y := by
          have norm : PythagoreanTriple x y z := by
            unfold PythagoreanTriple at *
            rw [hx,hy,hz] at t
            apply mul_left_cancel₀ (show d^2 ≠ 0 by positivity)
            linear_combination t
          unfold PythagoreanTriple at norm
          have mod4 (w : ℤ) : w*w%4 = w%2 := by
            rw [Int.mul_emod]
            have h : w%4 = 0 ∨ w%4 = 1 ∨ w%4 = 2 ∨ w%4 = 3 := by omega
            rcases h with e|e|e|e <;> rw [e] <;> omega
          have q := congrArg (fun w : ℤ => w%4) norm
          change (x*x+y*y)%4=z*z%4 at q
          rw [Int.add_emod, mod4, mod4, mod4] at q
          rw [Int.even_iff] at even ⊢
          omega
        obtain ⟨w,hw⟩ := ey
        refine ⟨x*w, ?_⟩
        rw [hx,hy,hw] at area; linarith
      obtain ⟨j,hj⟩ := dk
      apply ih z (show z.natAbs < c.natAbs by omega)
      refine ⟨x,y,j,by by_contra! h; nlinarith,by by_contra! h; nlinarith,pos,?_,?_⟩
      · unfold PythagoreanTriple at *
        rw [hx,hy,hz] at t
        apply mul_left_cancel₀ (show d^2 ≠ 0 by positivity)
        linear_combination t
      · rw [hx,hy,hj] at area
        apply mul_left_cancel₀ (show d^2 ≠ 0 by positivity)
        linear_combination area
    have next : ∃ d : ℤ, d.natAbs < c.natAbs ∧ Bad d := by
      rcases t.even_odd_of_coprime g with h|h
      · exact smaller hb ha hc t.symm (by rwa [mul_comm]) (by rwa [Int.gcd_comm]) h.2
      · exact smaller ha hb hc t area g h.1
    obtain ⟨d,lt,bad⟩ := next
    exact ih d lt bad

/-- nt.elliptic.congruent.proof, step 3. Clear all three denominators. -/
theorem noOne : ¬ ∃ a b c, Triangle 1 a b c := by
  rintro ⟨a,b,c,ha,hb,hc,t,area⟩
  let N : ℤ := a.den*b.den*(c.den : ℤ)
  have hn : 0 < (N : ℚ) := by
    have := a.den_pos
    have := b.den_pos
    have := c.den_pos
    unfold N; positivity
  let A : ℤ := a.num*b.den*(c.den : ℤ)
  let B : ℤ := b.num*a.den*(c.den : ℤ)
  let C : ℤ := c.num*a.den*(b.den : ℤ)
  have ea : (A : ℚ) = N*a := by unfold A N; push_cast; rw [← a.den_mul_eq_num]; ring
  have eb : (B : ℚ) = N*b := by unfold B N; push_cast; rw [← b.den_mul_eq_num]; ring
  have ec : (C : ℚ) = N*c := by unfold C N; push_cast; rw [← c.den_mul_eq_num]; ring
  apply descent C
  refine ⟨A,B,N,?_,?_,?_,?_,?_⟩
  · exact_mod_cast (show 0 < (A : ℚ) by rw [ea]; positivity)
  · exact_mod_cast (show 0 < (B : ℚ) by rw [eb]; positivity)
  · exact_mod_cast (show 0 < (C : ℚ) by rw [ec]; positivity)
  · unfold PythagoreanTriple
    exact_mod_cast (show (A:ℚ)*A+(B:ℚ)*B=(C:ℚ)*C by
      rw [ea,eb,ec]; linear_combination (N:ℚ)^2*t)
  · exact_mod_cast (show (A:ℚ)*B=2*(N:ℚ)^2 by
      rw [ea,eb]; linear_combination 2*(N:ℚ)^2*area)


/-- nt.elliptic.congruent.proof. Both directions and both exclusions. -/
theorem congruent (n : ℤ) (hn : 1 ≤ n) :
    ((∃ a b c, Triangle n a b c) ↔
      ∃ x y : ℚ, y ≠ 0 ∧ y^2=x^3-(n:ℚ)^2*x) ∧
    (∀ c : ℤ, ¬ Bad c) ∧ (¬ ∃ a b c, Triangle 1 a b c) ∧
    (¬ ∃ x y : ℚ, y ≠ 0 ∧ y^2=x^3-x) := by
  refine ⟨correspondence n hn, descent, noOne, ?_⟩
  have h := (correspondence 1 le_rfl).not.mp (by simpa using noOne)
  simpa using h

end Arche.Lessons.EllipticCurves.Congruent
