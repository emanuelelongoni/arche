import Arche.Lessons.EllipticCurves.FrobeniusPolynomials

/-! The steps of nt.elliptic.frobenius-degrees.proof that concern rational functions:
the degree of a quotient, Step 2 and Step 4 for the first coordinates.
The points are in `FrobeniusDegrees.lean`. -/

namespace Arche.Lessons.EllipticCurves.FrobeniusRational
open FrobeniusPolynomials RatFunc
open Polynomial hiding X C
open scoped Polynomial
variable {F : Type*} [Field F]

/-- The numerator in lowest terms, from any coprime representation. -/
lemma lowest {g h : F[X]} (cop : IsCoprime g h) (nh : h ≠ 0) :
    (algebraMap F[X] (RatFunc F) g/algebraMap F[X] (RatFunc F) h).num.natDegree =
      g.natDegree ∧
    intDegree (algebraMap F[X] (RatFunc F) g/algebraMap F[X] (RatFunc F) h) =
      g.natDegree-h.natDegree := by
  set x := algebraMap F[X] (RatFunc F) g/algebraMap F[X] (RatFunc F) h with hx
  have nh' := RatFunc.algebraMap_ne_zero nh
  have nd' := RatFunc.algebraMap_ne_zero x.denom_ne_zero
  have e : x.num*h = g*x.denom := by
    apply RatFunc.algebraMap_injective F
    rw [map_mul,map_mul,← div_eq_div_iff nd' nh',num_div_denom]
  have a1 : Associated x.num g := by
    apply associated_of_dvd_dvd
    · exact (isCoprime_num_denom x).dvd_of_dvd_mul_right ⟨h,e.symm⟩
    · exact cop.dvd_of_dvd_mul_right ⟨x.denom,e⟩
  have a2 : Associated x.denom h := by
    apply associated_of_dvd_dvd
    · exact (isCoprime_num_denom x).symm.dvd_of_dvd_mul_left ⟨g,by rw [e,mul_comm]⟩
    · exact cop.symm.dvd_of_dvd_mul_left ⟨x.num,by rw [← e,mul_comm]⟩
  have d1 := natDegree_eq_of_degree_eq (degree_eq_degree_of_associated a1)
  have d2 := natDegree_eq_of_degree_eq (degree_eq_degree_of_associated a2)
  exact ⟨d1,by rw [intDegree,d1,d2]⟩

/-- `deg x ≤ n`, where the degree of `0` is `-∞`. -/
def DegLe (x : RatFunc F) (n : ℤ) : Prop := x = 0 ∨ intDegree x ≤ n

lemma DegLe.mono {x : RatFunc F} {m n : ℤ} (h : DegLe x m) (le : m ≤ n) : DegLe x n :=
  h.imp id (fun t => t.trans le)

lemma DegLe.add {x y : RatFunc F} {n : ℤ} (hx : DegLe x n) (hy : DegLe y n) :
    DegLe (x+y) n := by
  by_cases z : x+y = 0
  · exact Or.inl z
  rcases hx with rfl|hx
  · rwa [zero_add]
  rcases hy with rfl|hy
  · rw [add_zero]; exact Or.inr hx
  exact Or.inr ((intDegree_add_le z).trans (max_le hx hy))

lemma DegLe.mul {x y : RatFunc F} {m n : ℤ} (hx : DegLe x m) (hy : DegLe y n) :
    DegLe (x*y) (m+n) := by
  by_cases zx : x = 0
  · exact Or.inl (by rw [zx,zero_mul])
  by_cases zy : y = 0
  · exact Or.inl (by rw [zy,mul_zero])
  exact Or.inr (by rw [intDegree_mul zx zy]; exact add_le_add (hx.resolve_left zx) (hy.resolve_left zy))

lemma DegLe.neg {x : RatFunc F} {n : ℤ} (h : DegLe x n) : DegLe (-x) n :=
  h.imp (fun z => by rw [z,neg_zero]) (fun z => by rwa [intDegree_neg])

lemma degC (c : F) : DegLe (C c) 0 := Or.inr (intDegree_C c).le

/-- The degree of a sum with two different degrees is the larger one. -/
lemma degAdd {x y : RatFunc F} {n : ℤ} (hx : x ≠ 0) (hy : DegLe y n)
    (lt : n < intDegree x) : x+y ≠ 0 ∧ intDegree (x+y) = intDegree x := by
  have key : ¬ DegLe (x+y) (intDegree x-1) := by
    intro h
    have := h.add (hy.neg.mono (by omega))
    rw [add_neg_cancel_right] at this
    have := this.resolve_left hx
    omega
  have nz : x+y ≠ 0 := fun z => key (Or.inl z)
  have up := (DegLe.add (Or.inr le_rfl : DegLe x (intDegree x)) (hy.mono lt.le)).resolve_left nz
  have : ¬ intDegree (x+y) ≤ intDegree x-1 := fun h => key (Or.inr h)
  exact ⟨nz,by omega⟩

/-- Step 2. The degree of the sum is smaller than the degree of the product,
so both roots have a positive degree. -/
theorem positive {a b : F} {x u v : RatFunc F} (dx : 0 < intDegree x) (ne : x ≠ X)
    (sum : u+v = (2*(x+X)*(x*X+C a)+4*C b)/(x-X)^2)
    (prod : u*v = ((x*X-C a)^2-4*C b*(x+X))/(x-X)^2) :
    0 < intDegree u ∧ 0 < intDegree v := by
  have nx : x ≠ 0 := by rintro rfl; simp at dx
  have nX : (X : RatFunc F) ≠ 0 := RatFunc.X_ne_zero
  have sX : DegLe (X : RatFunc F) 1 := Or.inr intDegree_X.le
  have sx : DegLe x (intDegree x) := Or.inr le_rfl
  set δ := intDegree x with hδ
  have sm : DegLe (x+X) δ := sx.add (sX.mono dx)
  have num1 : DegLe (2*(x+X)*(x*X+C a)+4*C b) (2*δ+1) := by
    have c2 : DegLe (2 : RatFunc F) 0 := map_ofNat (C : F →+* RatFunc F) 2 ▸ degC (2:F)
    have c4 : DegLe (4 : RatFunc F) 0 := map_ofNat (C : F →+* RatFunc F) 4 ▸ degC (4:F)
    exact (((c2.mul sm).mul ((sx.mul sX).add ((degC a).mono (by omega)))).mono (by omega)).add
      ((c4.mul (degC b)).mono (by omega))
  have big := degAdd (mul_ne_zero nx nX) (degC a).neg (by
    rw [intDegree_mul nx nX,intDegree_X]; omega)
  rw [intDegree_mul nx nX,intDegree_X,← hδ,← sub_eq_add_neg] at big
  have num2 : (x*X-C a)^2-4*C b*(x+X) ≠ 0 ∧
      intDegree ((x*X-C a)^2-4*C b*(x+X)) = 2*δ+2 := by
    have c4 : DegLe (4 : RatFunc F) 0 := map_ofNat (C : F →+* RatFunc F) 4 ▸ degC (4:F)
    have d : intDegree ((x*X-C a)^2) = 2*δ+2 := by
      rw [pow_two,intDegree_mul big.1 big.1,big.2]; ring
    have := degAdd (pow_ne_zero 2 big.1) ((c4.mul (degC b)).mul sm).neg (by rw [d]; omega)
    rwa [d,← sub_eq_add_neg] at this
  have nd : x-X ≠ 0 := sub_ne_zero.mpr ne
  have nd2 := pow_ne_zero 2 nd
  have den : intDegree ((x-X)^2) ≤ 2*δ := by
    have := (sx.add (sX.neg.mono (show (1:ℤ) ≤ δ by omega))).resolve_left
      (by rwa [← sub_eq_add_neg])
    rw [← sub_eq_add_neg] at this
    rw [pow_two,intDegree_mul nd nd]; omega
  have np : u*v ≠ 0 := by rw [prod]; exact div_ne_zero num2.1 nd2
  have nu := left_ne_zero_of_mul np
  have nv := right_ne_zero_of_mul np
  have dp : intDegree u+intDegree v = 2*δ+2-intDegree ((x-X)^2) := by
    rw [← intDegree_mul nu nv,prod,intDegree_div num2.1 nd2,num2.2]
  have ds : DegLe (u+v) (2*δ+1-intDegree ((x-X)^2)) := by
    by_cases z : 2*(x+X)*(x*X+C a)+4*C b = 0
    · exact Or.inl (by rw [sum,z,zero_div])
    · right
      rw [sum,intDegree_div z nd2]
      have := num1.resolve_left z
      omega
  have half {u v : RatFunc F} (nu : u ≠ 0) (nv : v ≠ 0)
      (dp : intDegree u+intDegree v = 2*δ+2-intDegree ((x-X)^2))
      (ds : DegLe (u+v) (2*δ+1-intDegree ((x-X)^2))) : 0 < intDegree u := by
    by_contra le
    have := degAdd nv (Or.inr le_rfl : DegLe u (intDegree u)) (by omega)
    rw [add_comm v u] at this
    have := ds.resolve_left this.1
    omega
  exact ⟨half nu nv dp ds,half nv nu (by rwa [add_comm]) (by rwa [add_comm])⟩

/-- Step 4. The degrees of the three numerators. -/
theorem recursion {a b : F} (two : (2:F) ≠ 0) (disc : 4*a^3+27*b^2 ≠ 0)
    {x u v : RatFunc F} (dx : 0 < intDegree x) (ne : x ≠ X)
    (sum : u+v = (2*(x+X)*(x*X+C a)+4*C b)/(x-X)^2)
    (prod : u*v = ((x*X-C a)^2-4*C b*(x+X))/(x-X)^2) :
    u.num.natDegree+v.num.natDegree = 2*x.num.natDegree+2 := by
  let ι := algebraMap F[X] (RatFunc F)
  have rep (z : RatFunc F) : ι z.denom ≠ 0 ∧ z = ι z.num/ι z.denom :=
    ⟨RatFunc.algebraMap_ne_zero z.denom_ne_zero,(num_div_denom z).symm⟩
  have iX : ι Polynomial.X = X := RatFunc.algebraMap_X
  have iC (c : F) : ι (Polynomial.C c) = C c := RatFunc.algebraMap_C c
  obtain ⟨nh,ex⟩ := rep x
  obtain ⟨nh₁,eu⟩ := rep u
  obtain ⟨nh₂,ev⟩ := rep v
  have cop := isCoprime_num_denom x
  have dg : x.denom.natDegree < x.num.natDegree := by unfold intDegree at dx; omega
  generalize x.num = g at *
  generalize x.denom = h at *
  have cu := isCoprime_num_denom u
  have cv := isCoprime_num_denom v
  have hu := u.denom_ne_zero
  have hv := v.denom_ne_zero
  generalize u.num = g₁ at *
  generalize u.denom = h₁ at *
  generalize v.num = g₂ at *
  generalize v.denom = h₂ at *
  have ngX : ι g-X*ι h ≠ 0 := by
    intro z
    apply ne
    rw [ex,div_eq_iff nh]
    linear_combination z
  have ngX' : ι g-ι h*X ≠ 0 := by rwa [mul_comm (ι h)]
  let A : F[X] := (g-Polynomial.X*h)^2
  let D : F[X] := (Polynomial.X*g-Polynomial.C a*h)^2-4*Polynomial.C b*h*(g+Polynomial.X*h)
  have iA : ι A = (ι g-X*ι h)^2 := by simp only [A,map_pow,map_sub,map_mul,iX]
  have nA : A ≠ 0 := by
    intro z
    rw [z,map_zero] at iA
    exact pow_ne_zero 2 ngX iA.symm
  have degD : D ≠ 0 ∧ D.natDegree = 2*g.natDegree+2 := by
    have ng : g ≠ 0 := by rintro rfl; simp at dg
    have dXg : (Polynomial.X*g).natDegree = g.natDegree+1 := natDegree_X_mul ng
    have d1 : (Polynomial.X*g-Polynomial.C a*h).natDegree = g.natDegree+1 := by
      rw [natDegree_sub_eq_left_of_natDegree_lt,dXg]
      rw [dXg]
      exact (natDegree_C_mul_le _ _).trans_lt (by omega)
    have d2 : (4*Polynomial.C b*h*(g+Polynomial.X*h)).natDegree ≤ 2*g.natDegree := by
      have e : 4*Polynomial.C b*h*(g+Polynomial.X*h) =
          Polynomial.C (4*b)*(h*(g+Polynomial.X*h)) := by
        rw [Polynomial.C_mul,map_ofNat]; ring
      rw [e]
      have t1 : (Polynomial.X*h).natDegree ≤ g.natDegree :=
        natDegree_mul_le.trans (by rw [natDegree_X]; omega)
      have t2 := natDegree_add_le_of_degree_le le_rfl t1
      have t3 := natDegree_mul_le (p := h) (q := g+Polynomial.X*h)
      exact (natDegree_C_mul_le _ _).trans (by omega)
    have d3 : ((Polynomial.X*g-Polynomial.C a*h)^2).natDegree = 2*g.natDegree+2 := by
      rw [natDegree_pow,d1]; ring
    have d4 : D.natDegree = 2*g.natDegree+2 := by
      unfold D
      rw [natDegree_sub_eq_left_of_natDegree_lt (by omega),d3]
    exact ⟨fun z => by rw [z,natDegree_zero] at d4; omega,d4⟩
  rw [← degD.2]
  apply readOff (A := A) (D := D) (fun π irr dA dB dC => noCommonFactor two disc cop irr dA dB dC)
    cu cv hu hv nA degD.1
  · apply RatFunc.algebraMap_injective F
    change ι _ = ι _
    rw [eu,ev,ex] at sum
    simp only [map_mul,map_add,map_pow,map_ofNat,iX,iC,iA]
    have e : (ι g/ι h-X)^2 = (ι g-X*ι h)^2/(ι h)^2 := by field_simp
    rw [e] at sum
    field_simp at sum
    linear_combination sum
  · apply RatFunc.algebraMap_injective F
    change ι _ = ι _
    rw [eu,ev,ex] at prod
    simp only [D,map_mul,map_add,map_sub,map_pow,map_ofNat,iX,iC,iA]
    have e : (ι g/ι h-X)^2 = (ι g-X*ι h)^2/(ι h)^2 := by field_simp
    rw [e] at prod
    field_simp at prod
    linear_combination prod

end Arche.Lessons.EllipticCurves.FrobeniusRational
