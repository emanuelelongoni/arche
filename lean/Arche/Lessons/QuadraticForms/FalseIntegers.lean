import Mathlib
import Arche.Lessons.QuadraticForms.TwoAdic

/-! nt.quadratic.false-integers.witness: `x² + 11y² = 3` has solutions in the real numbers and in all `ℤ_p`, but
none in integers. -/

namespace Arche.Lessons.QuadraticForms.FalseIntegers
open PadicInt Padic.Squares Finset

/-- The value of the form `∑ cᵢⱼ xᵢ xⱼ` with integer coefficients at a point with coordinates in any ring. -/
def value {n : ℕ} (c : Fin n → Fin n → ℤ) {R : Type*} [CommRing R] (x : Fin n → R) : R :=
  ∑ i, ∑ j, (c i j : R)*x i*x j

/-- nt.quadratic.false-integers, the refuted claim. -/
def Claim : Prop :=
  ∀ (n : ℕ) (c : Fin n → Fin n → ℤ), (∀ x : Fin n → ℝ, x ≠ 0 → 0 < value c x) → ∀ m : ℤ, 0 < m →
    (∃ x : Fin n → ℝ, value c x = m) → (∀ (p : ℕ) [Fact p.Prime], ∃ x : Fin n → ℤ_[p], value c x = m) →
    ∃ x : Fin n → ℤ, value c x = m

/-- There is no integer solution. -/
lemma noInteger (x y : ℤ) : x^2+11*y^2 ≠ 3 := by
  intro h
  by_cases hy : y = 0
  · subst hy
    have h1 : x < 2 := by nlinarith
    have h2 : -2 < x := by nlinarith
    interval_cases x <;> omega
  · have : 1 ≤ y^2 := by have := pow_pos (abs_pos.mpr hy) 2; rw [sq_abs] at this; omega
    nlinarith [sq_nonneg x]

/-- `1/2` lies in `ℤ_p` for odd `p`. -/
lemma half {p : ℕ} [hp : Fact p.Prime] (h : p ≠ 2) : ∃ s : ℤ_[p], 2*s = 1 := by
  have u : IsUnit (2 : ℤ_[p]) := by
    rw [PadicInt.isUnit_iff,← Nat.cast_ofNat (R := ℤ_[p]) (n := 2),norm_natCast_eq_one_iff]
    exact hp.out.coprime_iff_not_dvd.mpr fun d => h ((Nat.prime_dvd_prime_iff_eq hp.out Nat.prime_two).mp d)
  exact u.exists_right_inv

/-- For `p = 2` let `11k = -3`. Then `1+8k = y²`, and `(4,y)` is a solution. -/
lemma twoAdic : ∃ y : ℤ_[2], (4 : ℤ_[2])^2+11*y^2 = 3 := by
  have r11 : TwoAdic.r 11 = 3 := by rw [TwoAdic.r,map_ofNat]; decide
  have u : IsUnit (11 : ℤ_[2]) := TwoAdic.rUnit.mpr (.inr (.inl r11))
  obtain ⟨i,hi⟩ := u.exists_right_inv
  let k := -3*i
  have hk : 11*k = -3 := by linear_combination -3*hi
  have r1 : TwoAdic.r (1+8*k) = 1 := by
    have e : (8 : ℤ_[2]) ∣ 1+8*k-1 := ⟨k,by ring⟩
    rw [TwoAdic.eight,TwoAdic.r,map_sub,map_one] at e
    exact sub_eq_zero.mp e
  obtain ⟨y,hy⟩ := (two _ (TwoAdic.rUnit.mpr (.inl r1))).mpr ⟨k,by ring⟩
  exact ⟨y,by linear_combination -11*hy+8*hk⟩

lemma padic (p : ℕ) [Fact p.Prime] : ∃ x y : ℤ_[p], x^2+11*y^2 = 3 := by
  by_cases h : p = 2
  · subst h; exact ⟨4,twoAdic⟩
  · obtain ⟨s,hs⟩ := half h
    exact ⟨s,s,by linear_combination 3*(2*s+1)*hs⟩

/-- The form `x² + 11y²`. -/
def coeff : Fin 2 → Fin 2 → ℤ := ![![1,0],![0,11]]

lemma coeffValue {R : Type*} [CommRing R] (x : Fin 2 → R) : value coeff x = x 0^2+11*x 1^2 := by
  simp [value,coeff]; ring

lemma positive (x : Fin 2 → ℝ) (h : x ≠ 0) : 0 < value coeff x := by
  rw [coeffValue]
  by_contra n
  have h0 : x 0 = 0 := by nlinarith [sq_nonneg (x 0),sq_nonneg (x 1)]
  have h1 : x 1 = 0 := by nlinarith [sq_nonneg (x 0),sq_nonneg (x 1)]
  exact h (funext fun i => by fin_cases i <;> assumption)

/-- A vector `(a,c)` with `3a²+2ac+4c² = 1` and its orthogonal vector `(-(a+4c),3a+c)` give an isometry with
`x² + 11y²`, with determinant `1`. -/
lemma basis {R : Type*} [CommRing R] {a c : R} (h : 3*a^2+2*a*c+4*c^2 = 1) :
    a*(3*a+c)-(-(a+4*c))*c = 1 ∧ ∀ x y : R,
      3*(a*x+(-(a+4*c))*y)^2+2*(a*x+(-(a+4*c))*y)*(c*x+(3*a+c)*y)+4*(c*x+(3*a+c)*y)^2 = x^2+11*y^2 :=
  ⟨by linear_combination h,fun x y => by linear_combination (x^2+11*y^2)*h⟩

/-- What is true: `3x²+2xy+4y²` is isometric to `x²+11y²` over all `ℤ_p`. -/
lemma sameGenus (p : ℕ) [Fact p.Prime] : ∃ a b c d : ℤ_[p], a*d-b*c = 1 ∧ ∀ x y : ℤ_[p],
    3*(a*x+b*y)^2+2*(a*x+b*y)*(c*x+d*y)+4*(c*x+d*y)^2 = x^2+11*y^2 := by
  obtain ⟨a,c,h⟩ : ∃ a c : ℤ_[p], 3*a^2+2*a*c+4*c^2 = 1 := by
    by_cases h : p = 2
    · subst h
      obtain ⟨y,hy⟩ := twoAdic
      have r3 : TwoAdic.r 3 = 3 := by rw [TwoAdic.r,map_ofNat]
      obtain ⟨i,hi⟩ := (TwoAdic.rUnit.mpr (.inr (.inl r3)) : IsUnit (3 : ℤ_[2])).exists_right_inv
      -- `3·(3a²+2ac+4c²) = (3a+c)²+11c²`
      refine ⟨i*(4-y),y,?_⟩
      linear_combination i*hy+(i*(4-y)^2-4*y^2+1)*hi
    · obtain ⟨s,hs⟩ := half h
      exact ⟨0,s,by linear_combination (2*s+1)*hs⟩
  exact ⟨a,_,c,_,basis h⟩

/-- nt.quadratic.false-integers.witness: the claim is false. The form `x² + 11y²` is positive definite, the number
`3` is a value over `ℝ` and over each `ℤ_p`, even over `ℚ`, but not over `ℤ`. The form `3x² + 2xy + 4y²` has the
same determinant, it is isometric to the first form over each `ℤ_p`, and it has the value `3` over `ℤ`. -/
theorem falseIntegers : ¬ Claim ∧
    ((∀ x y : ℝ, (x,y) ≠ (0,0) → 0 < x^2+11*y^2) ∧ (∀ x y : ℤ, x^2+11*y^2 ≠ 3) ∧ (∃ x y : ℝ, x^2+11*y^2 = 3) ∧
      ∀ (p : ℕ) [Fact p.Prime], ∃ x y : ℤ_[p], x^2+11*y^2 = 3) ∧
    (∃ x y : ℚ, x^2+11*y^2 = 3) ∧ (!![3,1;1,4] : Matrix _ _ ℤ).det = (!![1,0;0,11] : Matrix _ _ ℤ).det ∧
    (∀ (p : ℕ) [Fact p.Prime], ∃ a b c d : ℤ_[p], a*d-b*c = 1 ∧ ∀ x y : ℤ_[p],
      3*(a*x+b*y)^2+2*(a*x+b*y)*(c*x+d*y)+4*(c*x+d*y)^2 = x^2+11*y^2) ∧
    ∃ x y : ℤ, 3*x^2+2*x*y+4*y^2 = 3 := by
  have real : ∃ x y : ℝ, x^2+11*y^2 = 3 := ⟨1/2,1/2,by norm_num⟩
  refine ⟨fun claim => ?_,⟨fun x y h => ?_,noInteger,real,padic⟩,⟨1/2,1/2,by norm_num⟩,by simp [Matrix.det_fin_two],
    sameGenus,1,0,by norm_num⟩
  · obtain ⟨a,b,hr⟩ := real
    obtain ⟨x,hx⟩ := claim 2 coeff positive 3 (by norm_num) ⟨![a,b],by rw [coeffValue]; simpa using hr⟩ (fun p _ => by
      obtain ⟨a,b,h⟩ := padic p
      exact ⟨![a,b],by rw [coeffValue]; simpa using h⟩)
    rw [coeffValue] at hx
    exact noInteger _ _ (by simpa using hx)
  · have := positive ![x,y] (fun z => h (by
      have h0 : x = 0 := congrFun z 0
      have h1 : y = 0 := congrFun z 1
      rw [h0,h1]))
    rw [coeffValue] at this; simpa using this

end Arche.Lessons.QuadraticForms.FalseIntegers
