import Mathlib
import Arche.Lessons.QuadraticForms.HasseMinkowski
import Arche.Lessons.SumsOfSquares.ThreeSquares

/-! nt.quadratic.three-squares.proof: the theorem of Gauss on sums of three squares. -/

namespace Arche.Lessons.QuadraticForms.ThreeSquares
open Shared Representing Diagonal Local QuadraticMap PadicInt Padic.Squares OddPrimes Shared2 Quaternary

/-- The numbers `4^a(8b+7)`. -/
def Special (n : ℕ) : Prop := ∃ a b : ℕ, n = 4^a*(8*b+7)

lemma onesNe {K : Type*} [Field K] (i : Fin 3) : (![1,1,1] : Fin 3 → K) i ≠ 0 := by
  fin_cases i <;> exact one_ne_zero

/-- Step 1, for odd `p`: already `⟨1,1,1⟩` is isotropic, since `(-1,-1) = 1`. -/
lemma oddValue {p : ℕ} [Fact p.Prime] (h : p ≠ 2) (t : ℚ_[p]) : ∃ x, diag ![1,1,1] x = t := by
  have u : IsUnit (-1 : ℤ_[p]) := isUnit_one.neg
  have s := hilb_one.mp (OddPrimes.units h u u)
  push_cast at s
  refine allValues twoNe (nondegenerate twoNe onesNe) ((threeVariables (one_ne_zero' ℚ_[p])).mpr ?_) t
  change Solvable (-(1*1 : ℚ_[p])) (-(1*1))
  rwa [one_mul]

/-- Step 1, for `p = 2`: if `n ∼ -1`, then `n = 4^a(8b+7)`. -/
lemma special {n : ℕ} (hn : 0 < n) (h : Sim (n : ℚ_[2]) (-1)) : Special n := by
  obtain ⟨e,u,odd,rfl⟩ := Nat.exists_eq_two_pow_mul_odd hn.ne'
  have uu : IsUnit (-(u : ℤ_[2])) := by
    rw [IsUnit.neg_iff,PadicInt.isUnit_iff,PadicInt.norm_natCast_eq_one_iff]
    exact (Nat.coprime_two_left).mpr odd
  have sq := (sim_iff_mul (neg_ne_zero.mpr one_ne_zero)).mp h
  have ne : (((2^e*u : ℕ)) : ℚ_[2])*(-1) ≠ 0 := mul_ne_zero (Nat.cast_ne_zero.mpr hn.ne') (neg_ne_zero.mpr one_ne_zero)
  obtain ⟨even,s⟩ := (criterion _ ne ((e : ℤ),-(u : ℤ_[2])) ⟨uu,by push_cast; rw [zpow_natCast]; ring⟩).mp sq
  have r7 := (TwoAdic.eight _).mp ((two _ uu).mp s)
  have m : ((u+1 : ℕ) : ZMod 8) = 0 := by
    rw [TwoAdic.r,map_sub,map_neg,map_natCast,map_one] at r7
    push_cast; linear_combination -r7
  rw [ZMod.natCast_eq_zero_iff] at m
  obtain ⟨a,ha⟩ := (Int.even_natCast e).mp even
  refine ⟨a,u/8,?_⟩
  rw [ha,← two_mul,pow_mul,show 8*(u/8)+7 = u by omega]; norm_num

/-- Step 1: rational numbers. -/
theorem rational {n : ℕ} (hn : 0 < n) (h : ¬ Special n) : ∃ x y z : ℚ, x^2+y^2+z^2 = n := by
  have n0 : (n : ℚ) ≠ 0 := by exact_mod_cast hn.ne'
  -- the form `⟨1,1,1,-n⟩` is isotropic everywhere
  have key : ∃ x, diag (![1,1,1] : Fin 3 → ℚ) x = n := by
    refine (valueDiag two_ne_zero onesNe (n : ℚ)).mpr (HasseMinkowski.zeros _
      (Fin.cases (neg_ne_zero.mpr n0) onesNe) fun v => ?_)
    have ones : (fun i => ((![1,1,1] : Fin 3 → ℚ) i : v.Completion)) = ![1,1,1] := by
      funext i; fin_cases i <;> exact Rat.cast_one
    have two : (2 : v.Completion) ≠ 0 := two_ne_zero
    rw [HasseMinkowski.castCons,ones,Rat.cast_neg]
    refine (valueDiag two onesNe _).mp ?_
    cases v with
    | infinite =>
      refine ⟨(![√n,0,0] : Fin 3 → ℝ),?_⟩
      change diag (![1,1,1] : Fin 3 → ℝ) ![√n,0,0] = ((n : ℚ) : ℝ)
      rw [tripleValue,Real.sq_sqrt (Nat.cast_nonneg n)]; push_cast; ring
    | prime p =>
      change ∃ x, diag (![1,1,1] : Fin 3 → ℚ_[p]) x = ((n : ℚ) : ℚ_[p])
      by_cases p2 : (p : ℕ) = 2
      · obtain ⟨p,hp⟩ := p
        change p = 2 at p2
        subst p2
        -- `⟨1,1,1⟩` has all values that are not similar to `-1`
        refine ternaryValue one_ne_zero one_ne_zero one_ne_zero (castNe n0) fun s => h (special hn ?_)
        simpa using s
      · exact oddValue p2 _
  obtain ⟨x,hx⟩ := key
  rw [diag_apply,Fin.sum_univ_three] at hx
  exact ⟨x 0,x 1,x 2,by simpa using hx⟩

/-- An integer `y` with `|x/t-y| ≤ 1/2`. -/
lemma nearest (x : ℤ) {t : ℤ} (ht : 0 < t) : ∃ y : ℤ, (2*(t*y-x))^2 ≤ t^2 := by
  refine ⟨round ((x : ℚ)/t),?_⟩
  have h := abs_sub_round ((x : ℚ)/t)
  have t0 : (0 : ℚ) < t := by exact_mod_cast ht
  have k : (2*(t*(round ((x : ℚ)/t) : ℚ)-x))^2 ≤ (t : ℚ)^2 := by
    have e : 2*(t*(round ((x : ℚ)/t) : ℚ)-x) = -(2*t*((x : ℚ)/t-round ((x : ℚ)/t))) := by field_simp; ring
    rw [e,neg_sq,mul_pow,← sq_abs ((x : ℚ)/t-_)]
    nlinarith [abs_nonneg ((x : ℚ)/t-round ((x : ℚ)/t)),pow_le_pow_left₀ (abs_nonneg _) h 2,pow_pos t0 2]
  exact_mod_cast k

/-- Step 2, the identities. With `a = y·y-n`, `b = 2(nt-x·y)`, `t' = at+b` and `x' = ax+by` we have
`x'·x' = nt'²` and `tt' = (ty-x)·(ty-x)`. -/
lemma secondPoint {n t x₁ x₂ x₃ y₁ y₂ y₃ a b t' : ℤ} (h : t^2*n = x₁^2+x₂^2+x₃^2) (ha : a = y₁^2+y₂^2+y₃^2-n)
    (hb : b = 2*(n*t-(x₁*y₁+x₂*y₂+x₃*y₃))) (ht : t' = a*t+b) :
    t'^2*n = (a*x₁+b*y₁)^2+(a*x₂+b*y₂)^2+(a*x₃+b*y₃)^2 ∧
      t*t' = (t*y₁-x₁)^2+(t*y₂-x₂)^2+(t*y₃-x₃)^2 := by
  subst ht hb ha
  exact ⟨by linear_combination (y₁^2+y₂^2+y₃^2-n)^2*h,by linear_combination h⟩

/-- Step 2 (Davenport and Cassels): the least denominator is one. -/
theorem integral {n : ℤ} (h : ∃ x y z : ℚ, x^2+y^2+z^2 = n) : ∃ x y z : ℤ, x^2+y^2+z^2 = n := by
  classical
  have ex : ∃ t : ℕ, 0 < t ∧ ∃ x y z : ℤ, (t : ℤ)^2*n = x^2+y^2+z^2 := by
    obtain ⟨x,y,z,e⟩ := h
    refine ⟨x.den*y.den*z.den,Nat.mul_pos (Nat.mul_pos x.den_pos y.den_pos) z.den_pos,
      x.num*y.den*z.den,y.num*x.den*z.den,z.num*x.den*y.den,?_⟩
    have hx : (x.num : ℚ) = x*x.den := (Rat.mul_den_eq_num x).symm
    have hy : (y.num : ℚ) = y*y.den := (Rat.mul_den_eq_num y).symm
    have hz : (z.num : ℚ) = z*z.den := (Rat.mul_den_eq_num z).symm
    have : (((x.den*y.den*z.den : ℕ) : ℚ))^2*n = (x.num*y.den*z.den)^2+(y.num*x.den*z.den)^2+(z.num*x.den*y.den)^2 := by
      rw [← e,hx,hy,hz]; push_cast; ring
    exact_mod_cast this
  -- the least `t`
  let t := Nat.find ex
  obtain ⟨pos,x₁,x₂,x₃,e⟩ : 0 < t ∧ _ := Nat.find_spec ex
  have least : ∀ s : ℕ, 0 < s → (∃ x y z : ℤ, (s : ℤ)^2*n = x^2+y^2+z^2) → t ≤ s := fun s h k => Nat.find_min' ex ⟨h,k⟩
  change (t : ℤ)^2*n = _ at e
  clear_value t
  have tp : (0 : ℤ) < t := by exact_mod_cast pos
  obtain ⟨y₁,h1⟩ := nearest x₁ tp
  obtain ⟨y₂,h2⟩ := nearest x₂ tp
  obtain ⟨y₃,h3⟩ := nearest x₃ tp
  obtain ⟨p1,p2⟩ := secondPoint e (y₁ := y₁) (y₂ := y₂) (y₃ := y₃) rfl rfl rfl
  set t' : ℤ := (y₁^2+y₂^2+y₃^2-n)*t+2*(n*t-(x₁*y₁+x₂*y₂+x₃*y₃))
  by_cases z : (t*y₁-x₁)^2+(t*y₂-x₂)^2+(t*y₃-x₃)^2 = 0
  · -- the rational point is an integer point
    have z1 : t*y₁-x₁ = 0 := by
      refine pow_eq_zero_iff two_ne_zero |>.mp (le_antisymm ?_ (sq_nonneg (t*y₁-x₁)))
      linarith [sq_nonneg (t*y₁-x₁),sq_nonneg (t*y₂-x₂),sq_nonneg (t*y₃-x₃)]
    have z2 : t*y₂-x₂ = 0 := by
      refine pow_eq_zero_iff two_ne_zero |>.mp (le_antisymm ?_ (sq_nonneg (t*y₂-x₂)))
      linarith [sq_nonneg (t*y₁-x₁),sq_nonneg (t*y₂-x₂),sq_nonneg (t*y₃-x₃)]
    have z3 : t*y₃-x₃ = 0 := by
      refine pow_eq_zero_iff two_ne_zero |>.mp (le_antisymm ?_ (sq_nonneg (t*y₃-x₃)))
      linarith [sq_nonneg (t*y₁-x₁),sq_nonneg (t*y₂-x₂),sq_nonneg (t*y₃-x₃)]
    refine ⟨y₁,y₂,y₃,mul_left_cancel₀ (pow_ne_zero 2 tp.ne') ?_⟩
    rw [e,← sub_eq_zero.mp z1,← sub_eq_zero.mp z2,← sub_eq_zero.mp z3]; ring
  · -- `0 < t' < t`
    have gt : 0 < (t*y₁-x₁)^2+(t*y₂-x₂)^2+(t*y₃-x₃)^2 := lt_of_le_of_ne (by positivity) (Ne.symm z)
    have lower : 0 < t' := by
      by_contra n
      have := mul_nonpos_of_nonneg_of_nonpos tp.le (not_lt.mp n)
      omega
    have upper : t' < t := by
      by_contra n
      have := mul_le_mul_of_nonneg_left (not_lt.mp n) tp.le
      linarith [mul_pos tp tp]
    have := least t'.toNat (by omega) ⟨_,_,_,by rw [Int.toNat_of_nonneg lower.le]; exact p1⟩
    omega

/-- nt.quadratic.three-squares.proof: a positive integer is a sum of three squares exactly if it is not of the form
`4^a(8b+7)`. -/
theorem threeSquares (n : ℕ) (hn : 0 < n) :
    (∃ x y z : ℤ, (n : ℤ) = x^2+y^2+z^2) ↔ ¬ ∃ a b : ℕ, n = 4^a*(8*b+7) := by
  constructor
  · rintro ⟨x,y,z,e⟩ ⟨a,b,rfl⟩
    exact SumsOfSquares.ThreeSquares.obstruction a b x y z (by rw [← e]; push_cast; ring)
  · intro h
    obtain ⟨x,y,z,e⟩ := rational hn h
    obtain ⟨x,y,z,e⟩ := integral (n := n) ⟨x,y,z,by exact_mod_cast e⟩
    exact ⟨x,y,z,e.symm⟩

end Arche.Lessons.QuadraticForms.ThreeSquares
