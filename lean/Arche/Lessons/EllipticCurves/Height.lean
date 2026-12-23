import Mathlib
namespace Arche.Lessons.EllipticCurves.Height
open WeierstrassCurve Affine

def curve (a b : ℤ) : Affine ℚ := ⟨0,0,0,a,b⟩
variable {a b : ℤ}

noncomputable def h : (curve a b).Point → ℝ
  | .zero => 0
  | .some x _ _ => Real.log (max |(x.num : ℝ)| (x.den : ℝ))

lemma fractions (c : ℝ) :
    {x : ℚ | Real.log (max |(x.num : ℝ)| (x.den : ℝ)) ≤ c}.Finite := by
  obtain ⟨N,hN⟩ := exists_nat_gt (Real.exp c)
  refine (((Set.finite_Icc (-(N:ℤ)) N).prod (Set.finite_Iic N)).image
    (fun p : ℤ × ℕ => (p.1 : ℚ) / p.2)).subset ?_
  intro x hx
  have pos : (0:ℝ) < x.den := by exact_mod_cast x.den_pos
  have t := (Real.log_le_iff_le_exp (lt_of_lt_of_le pos (le_max_right _ _))).mp hx
  obtain ⟨m,d⟩ := max_le_iff.mp (t.trans hN.le)
  refine ⟨(x.num,x.den), ⟨?_,?_⟩, Rat.num_div_den x⟩
  · change -(N:ℤ) ≤ x.num ∧ x.num ≤ N
    exact_mod_cast abs_le.mp m
  · change x.den ≤ N
    exact_mod_cast d

def fiber (a b : ℤ) (x : ℚ) : Set (curve a b).Point :=
  {P | ∃ y H, P = Point.some x y H}

lemma twoValues (x : ℚ) : (fiber a b x).Finite := by
  classical
  by_cases e : (fiber a b x).Nonempty
  · obtain ⟨_,y,H,rfl⟩ := e
    have eqn (z : ℚ) (hz : (curve a b).Nonsingular x z) :
        z^2 = x^3+a*x+b := by simpa [equation_iff,curve] using hz.1
    let g (z : ℚ) : (curve a b).Point :=
      if k : (curve a b).Nonsingular x z then .some x z k else 0
    refine (((Set.finite_singleton (-y)).insert y).image g).subset ?_
    rintro _ ⟨z,k,rfl⟩
    exact ⟨z, by simpa using sq_eq_sq_iff_eq_or_eq_neg.mp ((eqn z k).trans (eqn y H).symm), by simp [g,k]⟩
  · rw [Set.not_nonempty_iff_eq_empty.mp e]
    exact Set.finite_empty

/-- nt.elliptic.height.proof (a), bounded fractions and their two possible ordinates. -/
theorem finiteHeight (a b : ℤ) (c : ℝ) :
    {P : (curve a b).Point | h P ≤ c}.Finite := by
  refine (((fractions c).biUnion (fun x _ => twoValues (a:=a) (b:=b) x)).insert 0).subset ?_
  intro P hp
  cases P with
  | zero => exact Set.mem_insert _ _
  | some x y H => exact Or.inr (Set.mem_biUnion hp ⟨y,H,rfl⟩)

/-- nt.elliptic.height.proof (b), the secant fraction before reduction. -/
theorem translate {x y u v : ℚ} (p : y^2=x^3+a*x+b) (q : v^2=u^3+a*u+b)
    (n : x ≠ u) :
    ((y-v)/(x-u))^2-x-u =
      (u*x^2+(u^2+a)*x+a*u+2*b-2*v*y)/(x-u)^2 := by
  have hn := sub_ne_zero.mpr n
  field_simp
  linear_combination p + q

/-- nt.elliptic.height.proof (b), the ordinate estimate. -/
theorem ordinate (A B m d n : ℝ) (p : n^2=m^3+A*m*d^4+B*d^6) :
    let H := max |m| (d^2)
    n^2 ≤ (1+|A|+|B|)*H^3 := by
  intro H
  have hm : |m| ≤ H := le_max_left _ _
  have hd : d^2 ≤ H := le_max_right _ _
  have h0 : 0 ≤ H := (sq_nonneg d).trans hd
  calc
    _ ≤ |m^3+A*m*d^4+B*d^6| := p.le.trans (le_abs_self _)
    _ ≤ |m^3|+|A*m*d^4|+|B*d^6| :=
      (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
    _ = |m|^3+|A| *|m| *(d^2)^2+|B| *(d^2)^3 := by
      rw [show d^4=(d^2)^2 by ring, show d^6=(d^2)^3 by ring]
      simp [abs_mul,abs_pow]
    _ ≤ H^3+|A| *H*H^2+|B| *H^3 := by gcongr
    _ = _ := by ring

def F (a b m e : ℂ) := m^4-2*a*m^2*e^2-8*b*m*e^3+a^2*e^4
def G (a b m e : ℂ) := 4*e*(m^3+a*m*e^2+b*e^3)

/-- nt.elliptic.height.proof (c), the common zero argument over the complex numbers. -/
theorem commonZero {A B m e : ℂ} (disc : 4*A^3+27*B^2 ≠ 0)
    (hf : F A B m e = 0) (hg : G A B m e = 0) : m=0 ∧ e=0 := by
  unfold F at hf
  by_cases he : e=0
  · subst e
    simpa using hf
  unfold G at hg
  have root := (mul_eq_zero.mp hg).resolve_left (by exact mul_ne_zero (by norm_num) he)
  have der : 3*m^2+A*e^2=0 := by
    apply sq_eq_zero_iff.mp
    linear_combination hf + 8*m*root
  have bval : B*e^3=2*m^3 := by linear_combination root - m*der
  apply False.elim
  apply mul_ne_zero disc (pow_ne_zero 6 he)
  calc
    _ = 4*(A*e^2)^3+27*(B*e^3)^2 := by ring
    _ = 0 := by rw [bval,show A*e^2 = -3*m^2 by linear_combination der]; ring

/-- nt.elliptic.height.proof (c), the common-divisor calculation. -/
theorem cancellation {m e R u v s t D f g : ℤ} (cop : IsCoprime m e)
    (i : u*f+v*g=R*m^7) (j : s*f+t*g=R*e^7) (df : D ∣ f) (dg : D ∣ g) :
    D ∣ R := by
  have dm : D ∣ R*m^7 := i ▸ dvd_add (dvd_mul_of_dvd_right df _) (dvd_mul_of_dvd_right dg _)
  have de : D ∣ R*e^7 := j ▸ dvd_add (dvd_mul_of_dvd_right df _) (dvd_mul_of_dvd_right dg _)
  obtain ⟨x,y,hxy⟩ := (cop.pow : IsCoprime (m^7) (e^7))
  rw [show R = x*(R*m^7)+y*(R*e^7) by linear_combination -R*hxy]
  exact dvd_add (dvd_mul_of_dvd_right dm _) (dvd_mul_of_dvd_right de _)

end Arche.Lessons.EllipticCurves.Height
