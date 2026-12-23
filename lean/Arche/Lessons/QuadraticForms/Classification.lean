import Mathlib
import Arche.Lessons.QuadraticForms.Local

/-! nt.quadratic.local.proof, step 4 and the whole statement. -/

namespace Arche.Lessons.QuadraticForms.Classification
open Shared Representing Diagonal Invariant Local QuadraticMap Module Padic.Squares

variable {p : ℕ} [hp : Fact p.Prime] {n m : ℕ}

lemma squareTrans {K : Type*} [Field K] {a b c : K} (hb : b ≠ 0) (h : IsSquare (a*b)) (k : IsSquare (b*c)) :
    IsSquare (a*c) := by
  obtain ⟨s,hs⟩ := h
  obtain ⟨t,ht⟩ := k
  exact ⟨s*t/b,by field_simp; linear_combination b*c*hs+s^2*ht⟩

/-- A unit that is not a square. -/
lemma nonsquareUnit : ∃ u : ℤ_[p], IsUnit u ∧ ¬ IsSquare u := by
  by_cases h : p = 2
  · subst h
    have r3 : TwoAdic.r 3 = 3 := by rw [TwoAdic.r,map_ofNat]
    have u3 : IsUnit (3 : ℤ_[2]) := TwoAdic.rUnit.mpr (.inr (.inl r3))
    refine ⟨3,u3,fun s => ?_⟩
    have := (TwoAdic.eight _).mp ((two 3 u3).mp s)
    rw [TwoAdic.r,map_sub,map_one] at this
    change TwoAdic.r 3-1 = 0 at this
    rw [r3] at this; exact absurd this (by decide)
  · obtain ⟨x,hx⟩ := FiniteField.exists_nonsquare (F := ZMod p) (by rwa [ZMod.ringChar_zmod_n])
    obtain ⟨u,rfl⟩ := OddPrimes.lift x
    have hu : IsUnit u := (unitRed u).mpr (by intro z; rw [z] at hx; exact hx IsSquare.zero)
    exact ⟨u,hu,fun s => hx ((odd h u hu).mp s)⟩

/-- There are more than two classes modulo squares: a unit that is not a square, `p` and `1` are in three of them. -/
lemma avoid {e f : ℚ_[p]} (he : e ≠ 0) (hf : f ≠ 0) : ∃ t, t ≠ 0 ∧ ¬ Sim t e ∧ ¬ Sim t f := by
  obtain ⟨u,hu,ns⟩ := nonsquareUnit (p := p)
  have nu := OddPrimes.unitNe hu
  have np := OddPrimes.pNe (p := p)
  have h1 : ¬ IsSquare (1*(u : ℚ_[p])) := by rwa [one_mul,integralSquare u hu]
  have odd {w : ℤ_[p]} (hw : IsUnit w) : ¬ IsSquare ((w : ℚ_[p])*(p : ℚ_[p])) := fun s => by
    have c := (criterion ((w : ℚ_[p])*(p : ℚ_[p])) (mul_ne_zero (OddPrimes.unitNe hw) np) (1,w) ⟨hw,by simp [mul_comm]⟩).mp s
    exact Int.not_even_one c.1
  have h2 := odd hu
  have h3 : ¬ IsSquare ((1 : ℚ_[p])*(p : ℚ_[p])) := by simpa using odd isUnit_one
  -- two of the three numbers cannot be in the class of the same `g`
  have two {x y g : ℚ_[p]} (hg : g ≠ 0) (n : ¬ IsSquare (x*y)) (a : Sim x g) : ¬ Sim y g := fun b =>
    n (squareTrans hg ((sim_iff_mul hg).mp a) (by rw [mul_comm]; exact (sim_iff_mul hg).mp b))
  by_contra! all
  have a1 := all 1 one_ne_zero
  have a2 := all u nu
  have a3 := all p np
  have e1 := two (x := 1) (y := u) he h1
  have e2 := two (x := u) (y := (p : ℚ_[p])) he h2
  have e3 := two (x := 1) (y := (p : ℚ_[p])) he h3
  have f1 := two (x := 1) (y := u) hf h1
  have f2 := two (x := u) (y := (p : ℚ_[p])) hf h2
  have f3 := two (x := 1) (y := (p : ℚ_[p])) hf h3
  tauto

/-- Step 4. A form in at least three variables has all values except those of at most one class. -/
lemma mostValues {a : Fin (n+3) → ℚ_[p]} (ha : ∀ i, a i ≠ 0) : ∃ e, e ≠ 0 ∧ ∀ t, t ≠ 0 → ¬ Sim t e → ∃ x, diag a x = t := by
  refine ⟨-(a 0*a 1*a 2),neg_ne_zero.mpr (mul_ne_zero (mul_ne_zero (ha _) (ha _)) (ha _)),fun t ht h => ?_⟩
  obtain ⟨x,hx⟩ := ternaryValue (ha 0) (ha 1) (ha 2) ht h
  have inj : Function.Injective (![0,1,2] : Fin 3 → Fin (n+3)) := by
    have two : 2 % (n+3) = 2 := Nat.mod_eq_of_lt (by omega)
    intro i j; fin_cases i <;> fin_cases j <;> simp [Fin.ext_iff,two]
  obtain ⟨y,-,hy⟩ := restrict a inj x
  refine ⟨y,hy.trans ?_⟩
  rw [← hx]; congr 1

lemma hassePair (a : Fin 2 → ℚ_[p]) : hasse a = hilb (a 0) (a 1) := by
  rw [← Fin.cons_self_tail a,hasse_cons,Fin.prod_univ_one,show hasse (Fin.tail a) = 1 by simp [hasse],mul_one]; rfl

/-- Step 4. Two forms with the same invariants in at least two variables have a common value. -/
lemma commonValue {a b : Fin (n+2) → ℚ_[p]} (ha : ∀ i, a i ≠ 0) (hb : ∀ i, b i ≠ 0)
    (hd : IsSquare ((∏ i, a i)*∏ i, b i)) (hh : hasse a = hasse b) :
    ∃ t, t ≠ 0 ∧ (∃ x, diag a x = t) ∧ ∃ y, diag b y = t := by
  match n with
  | 0 =>
    -- the condition of step 1 is the same for both forms
    have e (c : Fin 2 → ℚ_[p]) : ![c 0,c 1] = c := by ext i; fin_cases i <;> rfl
    have va : ∃ x, diag ![a 0,a 1] x = a 0 := ⟨![1,0],by rw [pairValue]; ring⟩
    refine ⟨a 0,ha 0,by rwa [e] at va,?_⟩
    rw [← e b,binaryValue (hb 0) (hb 1) (ha 0),← hassePair b,← hh,hassePair a,
      ← (binaryValue (ha 0) (ha 1) (ha 0)).mp va]
    have pa := mul_ne_zero (ha 0) (ha 1)
    have pb := mul_ne_zero (hb 0) (hb 1)
    refine simRight ((sim_iff_mul (neg_ne_zero.mpr pa)).mpr ?_) (neg_ne_zero.mpr pb) (neg_ne_zero.mpr pa) _
    rw [Fin.prod_univ_two,Fin.prod_univ_two] at hd
    rwa [neg_mul_neg,mul_comm]
  | n+1 =>
    obtain ⟨e,he,h1⟩ := mostValues ha
    obtain ⟨f,hf,h2⟩ := mostValues hb
    obtain ⟨t,ht,k1,k2⟩ := avoid he hf
    exact ⟨t,ht,h1 t ht k1,h2 t ht k2⟩

/-- nt.quadratic.local.proof, step 4: the invariants determine a diagonal form. -/
theorem classify (a b : Fin n → ℚ_[p]) (ha : ∀ i, a i ≠ 0) (hb : ∀ i, b i ≠ 0)
    (hd : IsSquare ((∏ i, a i)*∏ i, b i)) (hh : hasse a = hasse b) : (diag a).Equivalent (diag b) := by
  induction n with
  | zero => rw [Subsingleton.elim a b]
  | succ n ih =>
    match n with
    | 0 =>
      rw [Fin.prod_univ_one,Fin.prod_univ_one] at hd
      obtain ⟨s,hs,e⟩ := ((sim_iff_mul (ha 0)).mpr (by rwa [mul_comm])).exists (hb 0) (ha 0)
      exact (oneVariable (hb 0)).mpr ⟨s,hs,e⟩
    | n+1 =>
      obtain ⟨t,ht,va,vb⟩ := commonValue ha hb hd hh
      obtain ⟨c,hc,ea⟩ := splitValue twoNe ha ht va
      obtain ⟨d,hd',eb⟩ := splitValue twoNe hb ht vb
      have nz {c : Fin (n+1) → ℚ_[p]} (h : ∀ i, c i ≠ 0) (i) : (Fin.cons t c : Fin (n+2) → ℚ_[p]) i ≠ 0 := Fin.cases ht h i
      obtain ⟨a1,s,a2⟩ := invariants twoNe padicMultiplicative ha (nz hc) ea
      obtain ⟨b1,r,b2⟩ := invariants twoNe padicMultiplicative hb (nz hd') eb
      have pa := Finset.prod_ne_zero_iff.mpr fun i (_ : i ∈ Finset.univ) => ha i
      have pb := Finset.prod_ne_zero_iff.mpr fun i (_ : i ∈ Finset.univ) => hb i
      have pc := Finset.prod_ne_zero_iff.mpr fun i (_ : i ∈ Finset.univ) => hc i
      have pd := Finset.prod_ne_zero_iff.mpr fun i (_ : i ∈ Finset.univ) => hd' i
      rw [Fin.prod_univ_succ] at a2 b2
      simp only [Fin.cons_zero,Fin.cons_succ] at a2 b2
      -- the determinants of the remaining forms agree
      have det : IsSquare ((∏ i, c i)*∏ i, d i) := by
        obtain ⟨w,hw⟩ := hd
        exact ⟨w*s*r/t,by field_simp; linear_combination a2*(t*∏ i, d i)+(∏ i, a i)*s^2*b2+s^2*r^2*hw⟩
      -- `ε(q) = (t,d(q₁)) ε(q₁)`
      have eps : hasse c = hasse d := by
        rw [a1,b1,hasse_cons,hasse_cons,mulProd padicMultiplicative ht hc,mulProd padicMultiplicative ht hd',
          simRight ((sim_iff_mul pd).mpr det) pc pd] at hh
        exact mul_left_cancel hh
      exact ea.trans ((consCongr t (ih c d hc hd' det eps)).trans eb.symm)

/-- nt.quadratic.local.proof: the values of forms in two and three variables, zeros of forms in four and at least
five variables, and the classification by the number of variables, the determinant and the Hasse invariant, which
are computed from any diagonal forms of the two given forms. -/
theorem localForms (p : ℕ) [Fact p.Prime] :
    (∀ a b t : ℚ_[p], a ≠ 0 → b ≠ 0 → t ≠ 0 → ((∃ x, diag ![a,b] x = t) ↔ hilb t (-(a*b)) = hilb a b)) ∧
    (∀ a b c t : ℚ_[p], a ≠ 0 → b ≠ 0 → c ≠ 0 → t ≠ 0 → ¬ Sim t (-(a*b*c)) → ∃ x, diag ![a,b,c] x = t) ∧
    (∀ {V : Type*} [AddCommGroup V] [Module ℚ_[p] V] (q : QuadraticForm ℚ_[p] V) (a : Fin 4 → ℚ_[p]),
      (∀ i, a i ≠ 0) → q.Equivalent (diag a) → ¬ IsSquare (∏ i, a i) → Isotropic q) ∧
    (∀ {V : Type*} [AddCommGroup V] [Module ℚ_[p] V] [FiniteDimensional ℚ_[p] V] (q : QuadraticForm ℚ_[p] V),
      q.Nondegenerate → 5 ≤ finrank ℚ_[p] V → Isotropic q) ∧
    ∀ {V W : Type*} [AddCommGroup V] [Module ℚ_[p] V] [AddCommGroup W] [Module ℚ_[p] W]
      (q : QuadraticForm ℚ_[p] V) (q' : QuadraticForm ℚ_[p] W) {n m : ℕ} (a : Fin n → ℚ_[p]) (b : Fin m → ℚ_[p]),
      (∀ i, a i ≠ 0) → (∀ i, b i ≠ 0) → q.Equivalent (diag a) → q'.Equivalent (diag b) →
      (q.Equivalent q' ↔ n = m ∧ Sim (∏ i, a i) (∏ i, b i) ∧ hasse a = hasse b) := by
  refine ⟨fun _ _ _ ha hb ht => binaryValue ha hb ht,fun _ _ _ _ ha hb hc ht h => ternaryValue ha hb hc ht h,
    fun _ _ ha e h => isotropicCongr e (quaternaryZero ha h),fun q nd h => manyVariables nd h,?_⟩
  intro V W _ _ _ _ q q' n m a b ha hb ea eb
  have pb := Finset.prod_ne_zero_iff.mpr fun i (_ : i ∈ Finset.univ) => hb i
  constructor
  · intro h
    have e := ea.symm.trans (h.trans eb)
    obtain ⟨f⟩ := e
    obtain rfl : n = m := by simpa using f.toLinearEquiv.finrank_eq
    obtain ⟨h1,s,h2⟩ := invariants twoNe padicMultiplicative ha hb ⟨f⟩
    exact ⟨rfl,(sim_iff_mul pb).mpr ⟨(∏ i, a i)*s,by rw [h2]; ring⟩,h1⟩
  · rintro ⟨rfl,h1,h2⟩
    exact ea.trans ((classify a b ha hb ((sim_iff_mul pb).mp h1) h2).trans eb.symm)

end Arche.Lessons.QuadraticForms.Classification
