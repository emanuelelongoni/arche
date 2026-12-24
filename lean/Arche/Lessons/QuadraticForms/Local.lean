import Mathlib
import Arche.Lessons.QuadraticForms.Invariant

/-! nt.quadratic.local.proof, steps 1 to 3: values and zeros of quadratic forms over the `p`-adic numbers. -/

namespace Arche.Lessons.QuadraticForms.Local
open Shared Representing Diagonal Invariant QuadraticMap Module

variable {p : ℕ} [hp : Fact p.Prime] {n m : ℕ}

lemma twoNe : (2 : ℚ_[p]) ≠ 0 := two_ne_zero

lemma padicMultiplicative : MulFirst ℚ_[p] := fun _ _ _ => Formulas.padicMul

lemma mulSecond {a b b' : ℚ_[p]} (ha : a ≠ 0) (hb : b ≠ 0) (hb' : b' ≠ 0) :
    hilb a (b*b') = hilb a b * hilb a b' := by
  rw [swap,Formulas.padicMul hb hb' ha,swap b,swap b']

lemma pairNe {a b : ℚ_[p]} (ha : a ≠ 0) (hb : b ≠ 0) (i : Fin 2) : ![a,b] i ≠ 0 := by
  fin_cases i <;> simp [ha,hb]

/-- nt.quadratic.local.proof, step 1. -/
theorem binaryValue {a b t : ℚ_[p]} (ha : a ≠ 0) (hb : b ≠ 0) (ht : t ≠ 0) :
    (∃ x, diag ![a,b] x = t) ↔ hilb t (-(a*b)) = hilb a b := by
  -- the value `t` means that `⟨a,b,-t⟩` is isotropic, so that `(at,bt) = 1`
  have h1 : (∃ x, diag ![a,b] x = t) ↔ hilb (a*t) (b*t) = 1 := by
    rw [value_iff twoNe (nondegenerate twoNe (pairNe ha hb)) t,hilb_one]
    constructor
    · rintro ⟨⟨x,z⟩,ne,e⟩
      refine ⟨x 0,x 1,t*z,fun h => ne ?_,?_⟩
      · simp only [Prod.mk.injEq] at h
        refine Prod.ext (funext fun i => ?_) ((mul_eq_zero.mp h.2.2).resolve_left ht)
        fin_cases i
        · exact h.1
        · exact h.2.1
      · rw [QuadraticMap.prod_apply,line_apply,diag_apply,Fin.sum_univ_two] at e
        simp only [Matrix.cons_val_zero,Matrix.cons_val_one] at e
        linear_combination -t*e
    · rintro ⟨x,y,z,ne,e⟩
      refine ⟨(![x,y],z/t),fun h => ne ?_,?_⟩
      · have h1 : x = 0 := congrArg (fun p => p.1 0) h
        have h2 : y = 0 := congrArg (fun p => p.1 1) h
        have h3 : z/t = 0 := congrArg Prod.snd h
        rw [h1,h2,(div_eq_zero_iff.mp h3).resolve_right ht]
      · rw [QuadraticMap.prod_apply,line_apply,pairValue]
        field_simp; linear_combination -e
  -- `(at,bt) = (a,b)(a,t)(t,b)(t,t)` and `(t,t) = (t,-1)`
  have tt : hilb t t = hilb t (-1) := by
    rw [twist ht t,show -(t*t) = -1*t^2 by ring,sqRight _ _ ht]
  have h2 : hilb (a*t) (b*t) = hilb a b * hilb t (-(a*b)) := by
    rw [Formulas.padicMul ha ht (mul_ne_zero hb ht),mulSecond ha hb ht,mulSecond ht hb ht,tt,
      show -(a*b) = -1*(a*b) by ring,mulSecond ht (by simp) (mul_ne_zero ha hb),mulSecond ht ha hb,swap a t]
    simp only [mul_assoc,mul_comm]
  rw [h1,h2]
  constructor
  · intro h
    rw [← mul_one (hilb t _),← h,mul_left_comm,← _root_.sq,Int.units_sq,mul_one]
  · intro h; rw [h,← _root_.sq,Int.units_sq]

/-- Step 2. If `e` and `f` are in different classes, the two conditions `(x,e) = s` and `(x,f) = r` have a common
solution, unless one of them is impossible because `e` or `f` is a square. -/
lemma prescribe {e f : ℚ_[p]} (he : e ≠ 0) (hf : f ≠ 0) (ne : ¬ IsSquare (e*f)) (s r : ℤˣ)
    (hs : IsSquare e → s = 1) (hr : IsSquare f → r = 1) : ∃ x, x ≠ 0 ∧ hilb x e = s ∧ hilb x f = r := by
  have one (c : ℚ_[p]) : hilb 1 c = 1 := ofSquareLeft _ IsSquare.one
  by_cases se : IsSquare e
  · have sf : ¬ IsSquare f := fun h => ne (se.mul h)
    obtain ⟨y,hy,k⟩ := Formulas.padicWitness hf sf
    rcases Int.units_eq_one_or r with rfl | rfl
    · exact ⟨1,one_ne_zero,by rw [one,hs se],one _⟩
    · exact ⟨y,hy,by rw [ofSquare _ se,hs se],by rw [swap,k]⟩
  by_cases sf : IsSquare f
  · obtain ⟨y,hy,k⟩ := Formulas.padicWitness he se
    rcases Int.units_eq_one_or s with rfl | rfl
    · exact ⟨1,one_ne_zero,one _,by rw [one,hr sf]⟩
    · exact ⟨y,hy,by rw [swap,k],by rw [ofSquare _ sf,hr sf]⟩
  -- neither homomorphism is trivial, and they are different, so each pair of signs occurs
  obtain ⟨u,hu,hue⟩ := Formulas.padicWitness he se
  obtain ⟨w,hw,hwf⟩ := Formulas.padicWitness hf sf
  obtain ⟨d,hd,hdd⟩ := Formulas.padicWitness (mul_ne_zero he hf) ne
  rw [Formulas.padicMul he hf hd,swap e,swap f] at hdd
  rw [swap] at hue hwf
  have pr {x y : ℚ_[p]} (hx : x ≠ 0) (hy : y ≠ 0) : hilb (x*y) e = hilb x e*hilb y e ∧ hilb (x*y) f = hilb x f*hilb y f :=
    ⟨Formulas.padicMul hx hy he,Formulas.padicMul hx hy hf⟩
  have pairs : (∃ x, x ≠ 0 ∧ hilb x e = -1 ∧ hilb x f = 1) ∧ ∃ x, x ≠ 0 ∧ hilb x e = 1 ∧ hilb x f = -1 := by
    rcases Int.units_eq_one_or (hilb d e) with h | h <;> rcases Int.units_eq_one_or (hilb d f) with k | k
    · rw [h,k] at hdd; exact absurd hdd (by decide)
    · refine ⟨?_,d,hd,h,k⟩
      rcases Int.units_eq_one_or (hilb u f) with l | l
      · exact ⟨u,hu,hue,l⟩
      · exact ⟨u*d,mul_ne_zero hu hd,by rw [(pr hu hd).1,hue,h]; rfl,by rw [(pr hu hd).2,l,k]; rfl⟩
    · refine ⟨⟨d,hd,h,k⟩,?_⟩
      rcases Int.units_eq_one_or (hilb w e) with l | l
      · exact ⟨w,hw,l,hwf⟩
      · exact ⟨w*d,mul_ne_zero hw hd,by rw [(pr hw hd).1,l,h]; rfl,by rw [(pr hw hd).2,hwf,k]; rfl⟩
    · rw [h,k] at hdd; exact absurd hdd (by decide)
  obtain ⟨⟨x,hx,x1,x2⟩,y,hy,y1,y2⟩ := pairs
  rcases Int.units_eq_one_or s with rfl | rfl <;> rcases Int.units_eq_one_or r with rfl | rfl
  · exact ⟨1,one_ne_zero,one _,one _⟩
  · exact ⟨y,hy,y1,y2⟩
  · exact ⟨x,hx,x1,x2⟩
  · exact ⟨x*y,mul_ne_zero hx hy,by rw [(pr hx hy).1,x1,y1]; rfl,by rw [(pr hx hy).2,x2,y2]; rfl⟩

lemma tripleValue {K : Type*} [Field K] (a b c x y z : K) : diag ![a,b,c] ![x,y,z] = a*x^2+b*y^2+c*z^2 := by
  rw [diag_apply,Fin.sum_univ_three]; rfl

/-- nt.quadratic.local.proof, step 2: three variables. -/
theorem ternaryValue {a b c t : ℚ_[p]} (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (ht : t ≠ 0)
    (h : ¬ Sim t (-(a*b*c))) : ∃ x, diag ![a,b,c] x = t := by
  have hab : -(a*b) ≠ 0 := neg_ne_zero.mpr (mul_ne_zero ha hb)
  have htc : t*c ≠ 0 := mul_ne_zero ht hc
  have habc : -(a*b*c) ≠ 0 := neg_ne_zero.mpr (mul_ne_zero (mul_ne_zero ha hb) hc)
  have tcEq : t*c = -(t*-c) := by ring
  obtain ⟨x,hx,h1,h2⟩ := prescribe hab htc
    (by rwa [sim_iff_mul habc,show t*-(a*b*c) = -(a*b)*(t*c) by ring] at h) (hilb a b) (hilb t (-c))
    (fun s => by rw [twist ha b,ofSquare _ s]) (fun s => by rw [twist ht (-c),← tcEq,ofSquare _ s])
  obtain ⟨y,hy⟩ := (binaryValue ha hb hx).mpr h1
  obtain ⟨z,hz⟩ := (binaryValue ht (neg_ne_zero.mpr hc) hx).mpr (by rw [← tcEq]; exact h2)
  rw [diag_apply,Fin.sum_univ_two] at hy hz
  simp only [Matrix.cons_val_zero,Matrix.cons_val_one] at hy hz
  refine (value_iff twoNe (nondegenerate twoNe fun i => ?_) t).mpr ⟨(![y 0,y 1,z 1],z 0),fun e => hx ?_,?_⟩
  · fin_cases i <;> simp [ha,hb,hc]
  · have e0 : y 0 = 0 := congrArg (fun q => q.1 0) e
    have e1 : y 1 = 0 := congrArg (fun q => q.1 1) e
    rw [← hy,e0,e1]; ring
  · rw [QuadraticMap.prod_apply,line_apply,tripleValue]; linear_combination hy-hz

/-- Setting the other variables to zero. -/
lemma restrict {K : Type*} [Field K] (a : Fin n → K) {ι : Fin m → Fin n} (inj : Function.Injective ι) (x : Fin m → K) :
    ∃ y : Fin n → K, (∀ i, y (ι i) = x i) ∧ diag a y = diag (a ∘ ι) x := by
  classical
  refine ⟨Function.extend ι x 0,inj.extend_apply _ _,?_⟩
  rw [diag_apply,diag_apply]
  symm
  refine Finset.sum_of_injOn ι inj.injOn (by simp) (fun i _ hi => ?_) fun i _ => by simp [inj.extend_apply]
  rw [Function.extend_apply' _ _ _ (by simpa using hi)]; simp

lemma restrictZero {K : Type*} [Field K] (a : Fin n → K) {ι : Fin m → Fin n} (inj : Function.Injective ι)
    (h : Isotropic (diag (a ∘ ι))) : Isotropic (diag a) := by
  obtain ⟨x,ne,hx⟩ := h
  obtain ⟨y,hy,e⟩ := restrict a inj x
  exact ⟨y,fun z => ne (funext fun i => by rw [← hy i,z]; rfl),e.trans hx⟩

lemma isotropicCongr {K V W : Type*} [Field K] [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
    {q : QuadraticForm K V} {q' : QuadraticForm K W} (h : q.Equivalent q') (iso : Isotropic q') : Isotropic q := by
  obtain ⟨e⟩ := h
  obtain ⟨x,ne,hx⟩ := iso
  refine ⟨e.symm x,fun z => ne ?_,(e.symm.map_app x).trans hx⟩
  rw [← e.apply_symm_apply x,z]; exact map_zero e.toLinearEquiv

/-- nt.quadratic.local.proof, step 2: four variables. -/
theorem quaternaryZero {a : Fin 4 → ℚ_[p]} (ha : ∀ i, a i ≠ 0) (h : ¬ IsSquare (∏ i, a i)) : Isotropic (diag a) := by
  have hn := neg_ne_zero.mpr (ha 3)
  obtain ⟨x,hx⟩ := ternaryValue (ha 0) (ha 1) (ha 2) hn (by
    rw [sim_iff_mul (neg_ne_zero.mpr (mul_ne_zero (mul_ne_zero (ha 0) (ha 1)) (ha 2)))]
    rwa [Fin.prod_univ_four,show a 0*a 1*a 2*a 3 = -a 3*-(a 0*a 1*a 2) by ring] at h)
  rw [diag_apply,Fin.sum_univ_three] at hx
  refine ⟨![x 0,x 1,x 2,1],fun e => one_ne_zero (congrFun e 3),?_⟩
  rw [diag_apply,Fin.sum_univ_four]
  simp at hx ⊢; linear_combination hx

/-- Step 3: `⟨1,1,1,1,1⟩` is isotropic. -/
lemma fiveSquares : ∃ y : Fin 5 → ℚ_[p], y ≠ 0 ∧ ∑ i, y i^2 = 0 := by
  by_cases h : p = 2
  · subst h
    have e : TwoAdic.r (-7) = 1 := by rw [TwoAdic.r,map_neg,map_ofNat]; decide
    obtain ⟨c,-,hc⟩ := TwoAdic.root e
    refine ⟨![2,1,1,1,c],fun e => one_ne_zero (congrFun e 1),?_⟩
    have c7 : (((-7 : ℤ_[2])) : ℚ_[2]) = -7 := rfl
    rw [c7] at hc
    simp only [Fin.sum_univ_five,Matrix.cons_val]
    rw [hc]; norm_num
  · have u : IsUnit (-1 : ℤ_[p]) := isUnit_one.neg
    obtain ⟨x,y,z,ne,e⟩ := hilb_one.mp (OddPrimes.units h u u)
    refine ⟨![x,y,z,0,0],fun h => ne ?_,?_⟩
    · have h0 : x = 0 := congrFun h 0
      have h1 : y = 0 := congrFun h 1
      have h2 : z = 0 := congrFun h 2
      rw [h0,h1,h2]
    · push_cast at e
      simp only [Fin.sum_univ_five,Matrix.cons_val]
      linear_combination e

/-- nt.quadratic.local.proof, step 3, for exactly five variables. -/
lemma fiveZero {a : Fin 5 → ℚ_[p]} (ha : ∀ i, a i ≠ 0) : Isotropic (diag a) := by
  by_cases h : ∃ i : Fin 5, ¬ IsSquare (∏ j, a (i.succAbove j))
  · obtain ⟨i,hi⟩ := h
    exact restrictZero a (Fin.succAbove_right_injective (p := i)) (quaternaryZero (fun _ => ha _) hi)
  push Not at h
  let d := ∏ i, a i
  have hd : d ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ => ha i
  have sim (i) : ∃ c, c ≠ 0 ∧ a i = d*c^2 := by
    refine Sim.exists ((sim_iff_mul hd).mpr ?_) (ha i) hd
    rw [show d = _ from Fin.prod_univ_succAbove a i,← mul_assoc]
    exact (IsSquare.mul_self _).mul (h i)
  choose c hc e using sim
  obtain ⟨y,ne,hy⟩ := fiveSquares (p := p)
  refine ⟨fun i => y i/c i,fun z => ne (funext fun i => ?_),?_⟩
  · exact (div_eq_zero_iff.mp (congrFun z i)).resolve_right (hc i)
  · rw [diag_apply,← mul_zero d,← hy,Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    have := hc i
    rw [e i]; field_simp

/-- nt.quadratic.local.proof, step 3. -/
theorem manyVariables {V : Type*} [AddCommGroup V] [Module ℚ_[p] V] [FiniteDimensional ℚ_[p] V]
    {q : QuadraticForm ℚ_[p] V} (nd : q.Nondegenerate) (h : 5 ≤ finrank ℚ_[p] V) : Isotropic q := by
  obtain ⟨a,ha,e⟩ := diagonalise twoNe nd rfl
  exact isotropicCongr e (restrictZero a (Fin.castLE_injective h) (fiveZero fun _ => ha _))

end Arche.Lessons.QuadraticForms.Local
