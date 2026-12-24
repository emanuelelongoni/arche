import Arche.Lessons.Rings.PrimitiveProducts

/-! The steps of nt.elliptic.frobenius-degrees.proof that concern polynomials only:
the coprimality of Step 3, the comparison of coefficients in Step 4, and the
cancellation in Step 5. The points are in `FrobeniusDegrees.lean`. -/

namespace Arche.Lessons.EllipticCurves.FrobeniusPolynomials
open Polynomial
variable {F : Type*} [Field F]

/-- The cubic polynomial `f(t)`. -/
noncomputable def cubic (a b : F) : F[X] := X^3+C a*X+C b

/-- The derivative `f'(t)`. -/
noncomputable def cubic' (a : F) : F[X] := 3*X^2+C a

/-- `f` and `f'` are coprime if the discriminant is not zero. -/
lemma cubicCoprime {a b : F} (disc : 4*a^3+27*b^2 ≠ 0) :
    IsCoprime (cubic a b) (cubic' a) := by
  have u : C (4*a^3+27*b^2)⁻¹ * C (4*a^3+27*b^2) = (1:F[X]) := by
    rw [← C_mul,inv_mul_cancel₀ disc,C_1]
  refine ⟨C (4*a^3+27*b^2)⁻¹*(27*C b-18*C a*X),
    C (4*a^3+27*b^2)⁻¹*(6*C a*X^2-9*C b*X+4*C a^2),?_⟩
  rw [← u]
  unfold cubic cubic'
  simp only [map_add,map_mul,map_pow,map_ofNat]
  ring

/-- Step 3. The three coefficients have no common irreducible factor. -/
theorem noCommonFactor {a b : F} (two : (2:F) ≠ 0) (disc : 4*a^3+27*b^2 ≠ 0)
    {g h π : F[X]} (cop : IsCoprime g h) (irr : Irreducible π)
    (dA : π ∣ (g-X*h)^2)
    (dB : π ∣ 2*(g+X*h)*(X*g+C a*h)+4*C b*h^2)
    (dC : π ∣ (X*g-C a*h)^2-4*C b*h*(g+X*h)) : False := by
  have pr := irr.prime
  -- Modulo `π`, `g = t h`; and `π` does not divide `h`.
  have w : π ∣ g-X*h := pr.dvd_of_dvd_pow dA
  have nh : ¬ π ∣ h := by
    intro d
    have dg : π ∣ g := by simpa using dvd_add w (d.mul_left X)
    exact irr.not_isUnit (cop.isUnit_of_dvd' dg d)
  have nh2 : ¬ π ∣ h^2 := fun d => nh (pr.dvd_of_dvd_pow d)
  have four : IsUnit (4:F[X]) := by
    have : (4:F) ≠ 0 := by rw [show (4:F)=2^2 by ring]; exact pow_ne_zero 2 two
    exact (map_ofNat (C : F →+* F[X]) 4) ▸ isUnit_C.mpr this.isUnit
  -- Insert `g = t h` in `B`.
  have b1 : π ∣ 4*(h^2*cubic a b) := by
    have e : 4*(h^2*cubic a b) = 2*(g+X*h)*(X*g+C a*h)+4*C b*h^2 -
        (g-X*h)*(4*X^2*h+2*X*g+2*C a*h) := by unfold cubic; ring
    rw [e]
    exact dvd_sub dB (w.mul_right _)
  have df : π ∣ cubic a b :=
    (pr.dvd_or_dvd ((four.dvd_mul_left).mp b1)).resolve_left nh2
  -- Insert `g = t h` in `C`.
  have c1 : π ∣ h^2*(cubic' a^2-8*X*cubic a b) := by
    have e : h^2*(cubic' a^2-8*X*cubic a b) = (X*g-C a*h)^2-4*C b*h*(g+X*h) -
        (g-X*h)*(2*X*h*(X^2-C a)+X^2*(g-X*h)-4*C b*h) := by unfold cubic cubic'; ring
    rw [e]
    exact dvd_sub dC (w.mul_right _)
  have c2 := (pr.dvd_or_dvd c1).resolve_left nh2
  have df' : π ∣ cubic' a := by
    apply pr.dvd_of_dvd_pow (n := 2)
    have := dvd_add c2 (df.mul_left (8*X))
    rwa [sub_add_cancel] at this
  exact irr.not_isUnit ((cubicCoprime disc).isUnit_of_dvd' df df')

/-- Two primitive polynomials that differ by a factor from the field of fractions
differ by a unit. -/
lemma constantFactor {p r : F[X][X]} (hp : p.IsPrimitive) (hr : r.IsPrimitive)
    {u v : F[X]} (hu : u ≠ 0) (e : C u*p = C v*r) : Associated u v := by
  classical
  obtain ⟨u',v',cop,eu,ev⟩ : ∃ u' v', IsCoprime u' v' ∧
      u = EuclideanDomain.gcd u v*u' ∧ v = EuclideanDomain.gcd u v*v' := by
    obtain ⟨u',hu'⟩ := EuclideanDomain.gcd_dvd_left u v
    obtain ⟨v',hv'⟩ := EuclideanDomain.gcd_dvd_right u v
    have nd : EuclideanDomain.gcd u v ≠ 0 := fun z =>
      hu (EuclideanDomain.gcd_eq_zero_iff.mp z).1
    refine ⟨u',v',?_,hu',hv'⟩
    refine ⟨EuclideanDomain.gcdA u v,EuclideanDomain.gcdB u v,mul_left_cancel₀ nd ?_⟩
    have z := EuclideanDomain.gcd_eq_gcd_ab u v
    linear_combination -z-EuclideanDomain.gcdA u v*hu'-EuclideanDomain.gcdB u v*hv'
  generalize EuclideanDomain.gcd u v = d at eu ev
  have nd : d ≠ 0 := by rintro rfl; exact hu (by rw [eu,zero_mul])
  have e' : C u'*p = C v'*r := by
    apply mul_left_cancel₀ (C_ne_zero.mpr nd)
    rw [← mul_assoc,← mul_assoc,← C_mul,← C_mul,← eu,← ev,e]
  have U : IsUnit u' := by
    apply hr
    rw [C_dvd_iff_dvd_coeff]
    intro i
    apply cop.dvd_of_dvd_mul_left
    rw [← coeff_C_mul,← e',coeff_C_mul]
    exact dvd_mul_right _ _
  have V : IsUnit v' := by
    apply hp
    rw [C_dvd_iff_dvd_coeff]
    intro i
    apply cop.symm.dvd_of_dvd_mul_left
    rw [← coeff_C_mul,e',coeff_C_mul]
    exact dvd_mul_right _ _
  rw [eu,ev]
  exact (associated_mul_unit_left d u' U).trans (associated_mul_unit_right d v' V)

/-- A linear polynomial with coprime coefficients is primitive. -/
lemma linearPrimitive {g h : F[X]} (cop : IsCoprime g h) :
    (C h*X-C g : F[X][X]).IsPrimitive := by
  intro r hr
  rw [C_dvd_iff_dvd_coeff] at hr
  have h0 := hr 0
  have h1 := hr 1
  simp at h0 h1
  exact cop.isUnit_of_dvd' h0 h1

/-- Step 4. If the roots `g₁/h₁`, `g₂/h₂` of `A Z² - B Z + D` are in lowest terms and
the coefficients have no common factor, then `deg g₁ + deg g₂ = deg D`. -/
theorem readOff {A B D g₁ h₁ g₂ h₂ : F[X]}
    (cop : ∀ π, Irreducible π → π ∣ A → π ∣ B → π ∣ D → False)
    (c₁ : IsCoprime g₁ h₁) (c₂ : IsCoprime g₂ h₂) (n₁ : h₁ ≠ 0) (n₂ : h₂ ≠ 0)
    (nA : A ≠ 0) (nD : D ≠ 0)
    (sum : A*(g₁*h₂+g₂*h₁) = B*(h₁*h₂)) (prod : A*(g₁*g₂) = D*(h₁*h₂)) :
    g₁.natDegree+g₂.natDegree = D.natDegree := by
  let p : F[X][X] := C A*X^2-C B*X+C D
  let r : F[X][X] := (C h₁*X-C g₁)*(C h₂*X-C g₂)
  have hp : p.IsPrimitive := by
    intro u hu
    rw [C_dvd_iff_dvd_coeff] at hu
    have d0 := hu 0
    have d1 := hu 1
    have d2 := hu 2
    simp [p,coeff_X,coeff_C] at d0 d1 d2
    by_contra nu
    obtain ⟨π,irr,d⟩ := WfDvdMonoid.exists_irreducible_factor nu
      (fun z => nA (zero_dvd_iff.mp (z ▸ d2)))
    exact cop π irr (d.trans d2) (d.trans d1) (d.trans d0)
  -- Gauss: the product of the two linear polynomials is primitive.
  have hr : r.IsPrimitive := PrimitiveProducts.primitive_iff_isPrimitive.mp
    (PrimitiveProducts.gauss_ufd F[X] _ _
      (PrimitiveProducts.primitive_iff_isPrimitive.mpr (linearPrimitive c₁))
      (PrimitiveProducts.primitive_iff_isPrimitive.mpr (linearPrimitive c₂)))
  have e : C (h₁*h₂)*p = C A*r := by
    have s := congrArg (C : F[X] →+* F[X][X]) sum
    have t := congrArg (C : F[X] →+* F[X][X]) prod
    unfold p r
    simp only [map_mul,map_add] at s t ⊢
    linear_combination X*s-t
  have as := constantFactor hp hr (mul_ne_zero n₁ n₂) e
  have ng : g₁*g₂ ≠ 0 := by
    intro z
    rw [z,mul_zero] at prod
    exact mul_ne_zero nD (mul_ne_zero n₁ n₂) prod.symm
  have deg := congrArg natDegree prod
  rw [natDegree_mul nA ng,natDegree_mul nD (mul_ne_zero n₁ n₂),
    natDegree_eq_of_degree_eq (degree_eq_degree_of_associated as),
    natDegree_mul (left_ne_zero_of_mul ng) (right_ne_zero_of_mul ng)] at deg
  omega

section Count
variable [Fintype F] {a b : F}

/-- The number of points over `c`. -/
noncomputable def fibre (a b c : F) : ℕ := Nat.card {y : F // y^2 = c^3+a*c+b}

/-- The numerator of the first coordinate of `P₋₁`, before cancellation. -/
noncomputable def numer (a b : F) (q m : ℕ) : F[X] :=
  cubic a b*(cubic a b^m+1)^2-(X^q+X)*(X^q-X)^2

/-- Step 5. The powers `t^(3q)` cancel, and the degree is `2q+1`. -/
lemma numerDegree {q m : ℕ} (hq : Fintype.card F = q) (hm : q = 2*m+1) (pos : 0 < m) :
    (numer a b q m).natDegree = 2*q+1 := by
  have frob : cubic a b^q = X^(3*q)+C a*X^q+C b := by
    rw [← hq,← FiniteField.Polynomial.expand_card]
    rw [mul_comm 3,pow_mul]
    simp only [cubic,map_add,map_mul,map_pow,expand_X,expand_C]
  let R : F[X] := 2*cubic a b^(m+1)+cubic a b+C a*X^q+C b+X^(q+2)-X^3
  have e : numer a b q m = X^(2*q+1)+R := by
    have s : cubic a b*(cubic a b^m)^2 = cubic a b^q := by rw [hm]; ring
    have t : numer a b q m = cubic a b*(cubic a b^m)^2+2*cubic a b^(m+1)+cubic a b
        -(X^q+X)*(X^q-X)^2 := by unfold numer; ring
    rw [t,s,frob]
    unfold R
    ring
  have dc : (cubic a b).natDegree ≤ 3 := by unfold cubic; compute_degree
  have dR : R.natDegree < 2*q+1 := by
    have d1 : (2*cubic a b^(m+1)).natDegree ≤ 2*q := by
      have : (2*cubic a b^(m+1)).natDegree ≤ (cubic a b^(m+1)).natDegree := by
        rw [← map_ofNat (C : F →+* F[X]) 2]; exact natDegree_C_mul_le _ _
      have t := natDegree_pow_le_of_le (m+1) dc
      omega
    have d2 : (C a*X^q : F[X]).natDegree ≤ 2*q :=
      (natDegree_C_mul_X_pow_le _ _).trans (by omega)
    have d3 : (X^(q+2) : F[X]).natDegree ≤ 2*q := (natDegree_X_pow_le _).trans (by omega)
    have d4 : (X^3 : F[X]).natDegree ≤ 2*q := (natDegree_X_pow_le _).trans (by omega)
    have d5 : (C b : F[X]).natDegree ≤ 2*q := by simp
    refine Nat.lt_succ_of_le ?_
    exact (natDegree_sub_le_of_le (natDegree_add_le_of_degree_le (natDegree_add_le_of_degree_le
      (natDegree_add_le_of_degree_le (natDegree_add_le_of_degree_le d1 (dc.trans (by omega)))
      d2) d5) d3) d4).trans (max_self _).le
  rw [e,natDegree_add_eq_left_of_natDegree_lt (by rwa [natDegree_X_pow]),natDegree_X_pow]

/-- Step 5. The factors `t-c` that cancel, in the three cases. -/
lemma local' (two : (2:F) ≠ 0) (disc : 4*a^3+27*b^2 ≠ 0) {q m : ℕ}
    (hq : Fintype.card F = q) (hm : q = 2*m+1) (pos : 0 < m) (c : F) :
    fibre a b c ≤ 2 ∧ (X-C c)^(2-fibre a b c) ∣ numer a b q m ∧
      (fibre a b c ≠ 0 → ¬ (X-C c)^(2-fibre a b c+1) ∣ numer a b q m) := by
  have ev : (cubic a b).eval c = c^3+a*c+b := by simp [cubic]
  have root : (X-C c) ∣ X^q-X := by
    rw [dvd_iff_isRoot]
    simp [IsRoot,← hq,FiniteField.pow_card]
  have sq2 : (X-C c)^2 ∣ (X^q+X)*(X^q-X)^2 := (pow_dvd_pow_of_dvd root 2).mul_left _
  by_cases z : c^3+a*c+b = 0
  · -- One factor cancels, one point.
    have n : fibre a b c = 1 := by
      unfold fibre
      rw [z,Nat.card_eq_one_iff_unique]
      exact ⟨⟨fun x y => Subtype.ext ((pow_eq_zero_iff two_ne_zero).mp x.2 |>.trans
        ((pow_eq_zero_iff two_ne_zero).mp y.2).symm)⟩,⟨⟨0,by simp⟩⟩⟩
    have df : (X-C c) ∣ cubic a b := dvd_iff_isRoot.mpr (ev.trans z)
    rw [n]
    refine ⟨by decide,?_,fun _ d => ?_⟩
    · exact dvd_sub (by simpa using df.mul_right _) ((pow_dvd_pow _ (by decide)).trans sq2)
    · have d1 : (X-C c)^2 ∣ cubic a b*(cubic a b^m+1)^2 := by
        have := dvd_add d sq2
        simpa [numer] using this
      have cop : IsCoprime ((X-C c)^2) ((cubic a b^m+1)^2) := by
        apply IsCoprime.pow
        rw [(irreducible_X_sub_C c).coprime_iff_not_dvd,dvd_iff_isRoot]
        simp [IsRoot,ev,z,pos.ne']
      obtain ⟨u,hu⟩ := cop.dvd_of_dvd_mul_right d1
      have der : cubic' a = derivative (cubic a b) := by
        simp only [cubic,cubic',derivative_add,derivative_X_pow,derivative_mul,derivative_C,
          derivative_X,Nat.cast_ofNat,map_ofNat]
        ring
      have df' : (X-C c) ∣ cubic' a := by
        rw [der,hu,dvd_iff_isRoot]
        simp [IsRoot,derivative_mul,derivative_pow]
      exact (irreducible_X_sub_C c).not_isUnit
        ((cubicCoprime disc).isUnit_of_dvd' df df')
  have half : q/2 = m := by omega
  have ch : ringChar F ≠ 2 := by
    intro h
    apply two
    have := ringChar.Nat.cast_ringChar (R := F)
    rw [h] at this
    exact_mod_cast this
  by_cases sq : IsSquare (c^3+a*c+b)
  · -- No factor cancels, two points.
    have one : (c^3+a*c+b)^m = 1 := by
      have := (FiniteField.isSquare_iff ch z).mp sq
      rwa [hq,half] at this
    obtain ⟨w,hw⟩ := sq
    have nw : w ≠ 0 := by rintro rfl; exact z (by simpa using hw)
    have n : fibre a b c = 2 := by
      unfold fibre
      have s : {y : F | y^2 = c^3+a*c+b} = {w,-w} := by
        ext y
        change y^2 = _ ↔ _
        rw [hw,← pow_two,sq_eq_sq_iff_eq_or_eq_neg]
        simp
      have := congrArg Set.ncard s
      rw [Set.ncard_pair (fun e => mul_ne_zero two nw (by linear_combination e))] at this
      exact this
    rw [n]
    refine ⟨le_rfl,by simp,fun _ d => ?_⟩
    rw [Nat.sub_self,zero_add,pow_one,dvd_iff_isRoot] at d
    have r0 : c^q-c = 0 := by rw [← hq,FiniteField.pow_card,sub_self]
    have : 2*(2*(c^3+a*c+b)) = 0 := by
      have e : (numer a b q m).eval c = 0 := d
      simp only [numer,eval_sub,eval_mul,eval_pow,eval_add,ev,eval_one,eval_X,one,r0] at e
      linear_combination e
    exact mul_ne_zero two (mul_ne_zero two z) this
  · -- Two factors cancel, no point.
    have n : fibre a b c = 0 := by
      unfold fibre
      rw [Nat.card_eq_zero]
      exact Or.inl ⟨fun y => sq ⟨y.1,y.2.symm.trans (pow_two _)⟩⟩
    have minus : (c^3+a*c+b)^m = -1 := by
      have d := FiniteField.pow_dichotomy ch z
      have s := (FiniteField.isSquare_iff ch z).not.mp sq
      rw [hq,half] at d s
      exact d.resolve_left s
    rw [n]
    refine ⟨by decide,?_,fun h => (h rfl).elim⟩
    apply dvd_sub _ sq2
    apply Dvd.dvd.mul_left
    apply pow_dvd_pow_of_dvd
    rw [dvd_iff_isRoot]
    simp [IsRoot,ev,minus]

/-- Step 5. After cancellation the numerator has the degree `1+∑ (points over c)`. -/
theorem cancelled (two : (2:F) ≠ 0) (disc : 4*a^3+27*b^2 ≠ 0) {q m : ℕ}
    (hq : Fintype.card F = q) (hm : q = 2*m+1) (pos : 0 < m) :
    ∃ G g h : F[X], numer a b q m = G*g ∧ (X^q-X)^2 = G*h ∧ IsCoprime g h ∧
      g.natDegree = 1+∑ c, fibre a b c := by
  classical
  have loc := local' (a := a) (b := b) two disc hq hm pos
  have pw (k : F → ℕ) : ((Finset.univ : Finset F) : Set F).Pairwise
      (Function.onFun IsCoprime fun c => (X-C c)^k c) := by
    intro x _ y _ ne
    exact (pairwise_coprime_X_sub_C Function.injective_id ne).pow
  obtain ⟨g,hg⟩ : ∏ c, (X-C c)^(2-fibre a b c) ∣ numer a b q m :=
    Finset.prod_dvd_of_coprime (pw _) (fun c _ => (loc c).2.1)
  have split : (X^q-X : F[X]) = ∏ c, (X-C c) := by
    have one : 1 < q := by omega
    have mon : (X^q-X : F[X]).Monic := monic_X_pow_sub (by rw [degree_X]; exact_mod_cast one)
    have rs : (X^q-X : F[X]).roots = Finset.univ.val := by
      rw [← hq]; exact FiniteField.roots_X_pow_card_sub_X F
    have := prod_multiset_X_sub_C_of_monic_of_roots_card_eq mon (by
      rw [rs,natDegree_X_pow_sub_X one,← hq]; rfl)
    rw [rs] at this
    exact this.symm
  refine ⟨_,g,∏ c, (X-C c)^fibre a b c,hg,?_,?_,?_⟩
  · rw [split,← Finset.prod_pow,← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun c _ => ?_
    rw [← pow_add,Nat.sub_add_cancel (loc c).1]
  · apply IsCoprime.prod_right
    intro c _
    by_cases n : fibre a b c = 0
    · rw [n,pow_zero]; exact isCoprime_one_right
    apply IsCoprime.pow_right
    apply IsCoprime.symm
    rw [(irreducible_X_sub_C c).coprime_iff_not_dvd]
    intro d
    apply (loc c).2.2 n
    rw [hg,pow_succ]
    exact mul_dvd_mul (Finset.dvd_prod_of_mem (fun c => (X-C c)^(2-fibre a b c))
      (Finset.mem_univ c)) d
  · have deg := congrArg natDegree hg
    have ng : g ≠ 0 := by
      rintro rfl
      rw [mul_zero] at hg
      have := numerDegree (a := a) (b := b) hq hm pos
      rw [hg,natDegree_zero] at this
      omega
    have mon : (∏ c, (X-C c)^(2-fibre a b c)).Monic :=
      monic_prod_of_monic _ _ fun c _ => (monic_X_sub_C c).pow _
    rw [numerDegree hq hm pos,natDegree_mul mon.ne_zero ng,
      natDegree_prod_of_monic _ _ fun c _ => (monic_X_sub_C c).pow _] at deg
    simp only [natDegree_pow,natDegree_X_sub_C,mul_one] at deg
    have tot : ∑ c, (2-fibre a b c)+∑ c, fibre a b c = 2*q := by
      rw [← Finset.sum_add_distrib,Finset.sum_congr rfl fun c _ =>
        Nat.sub_add_cancel (loc c).1]
      simp [hq,mul_comm]
    omega

end Count
end Arche.Lessons.EllipticCurves.FrobeniusPolynomials
