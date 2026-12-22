import Mathlib

noncomputable section

namespace Arche.Rings.QuadraticEvaluation

open Polynomial
open scoped ComplexConjugate

def w : ℂ := (Real.sqrt 5 : ℝ) * Complex.I

theorem square : w ^ 2 = -5 := by
  rw [w, mul_pow, ← Complex.ofReal_pow, Real.sq_sqrt (by norm_num), Complex.I_sq]
  norm_num

theorem conjugate : conj w = -w := by simp [w]

def value (t : ℂ) : ℚ[X] →+* ℂ := eval₂RingHom (algebraMap ℚ ℂ) t

@[simp] theorem constants (t : ℂ) (a : ℚ) : value t (C a) = (a : ℂ) := by
  simp [value]

@[simp] theorem variableValue (t : ℂ) : value t X = t := by simp [value]

def pair (x : ℂ) := ∃ a b : ℚ, x = (a : ℂ) + (b : ℂ) * w

theorem pairAdd {x y : ℂ} (hx : pair x) (hy : pair y) : pair (x + y) := by
  obtain ⟨a,b,rfl⟩ := hx
  obtain ⟨c,d,rfl⟩ := hy
  exact ⟨a+c,b+d,by push_cast; ring⟩

theorem pairMul {x y : ℂ} (hx : pair x) (hy : pair y) : pair (x * y) := by
  obtain ⟨a,b,rfl⟩ := hx
  obtain ⟨c,d,rfl⟩ := hy
  refine ⟨a*c-5*b*d,a*d+b*c,?_⟩
  push_cast
  linear_combination (b : ℂ) * d * square

theorem normIdentity (a b : ℚ) :
    ((a : ℂ) + b*w) * (a - b*w) = ((a^2 + 5*b^2 : ℚ) : ℂ) := by
  push_cast
  linear_combination -(b : ℂ)^2 * square

theorem normNe (a b : ℚ) (h : (a : ℂ) + b*w ≠ 0) : a^2 + 5*b^2 ≠ 0 := by
  intro e
  have ha : a = 0 := by nlinarith [sq_nonneg a, sq_nonneg b]
  have hb : b = 0 := by nlinarith [sq_nonneg a, sq_nonneg b]
  exact h (by simp [ha,hb])

theorem inverse (a b : ℚ) (h : (a : ℂ) + b*w ≠ 0) :
    ((a : ℂ) + b*w)⁻¹ = (a - b*w) / ((a^2 + 5*b^2 : ℚ) : ℂ) := by
  have hn : ((a^2 + 5*b^2 : ℚ) : ℂ) ≠ 0 := by exact_mod_cast normNe a b h
  apply inv_eq_of_mul_eq_one_right
  rw [← mul_div_assoc, normIdentity, div_self hn]

theorem rationalize (a b c d : ℚ) (h : (c : ℂ) + d*w ≠ 0) :
    ((a : ℂ) + b*w) / (c + d*w) =
      (((a*c+5*b*d)/(c^2+5*d^2) : ℚ) : ℂ) +
        (((b*c-a*d)/(c^2+5*d^2) : ℚ) : ℂ)*w := by
  rw [div_eq_mul_inv, inverse c d h]
  push_cast
  linear_combination -(b : ℂ) * d * ((c : ℂ)^2 + 5*(d : ℂ)^2)⁻¹ * square

def fieldOfPairs : Subfield ℂ where
  carrier := {x | pair x}
  zero_mem' := ⟨0,0,by simp⟩
  one_mem' := ⟨1,0,by simp⟩
  add_mem' := pairAdd
  mul_mem' := pairMul
  neg_mem' := by
    rintro _ ⟨a,b,rfl⟩
    exact ⟨-a,-b,by push_cast; ring⟩
  inv_mem' := by
    rintro x ⟨a,b,rfl⟩
    by_cases h : (a : ℂ) + b*w = 0
    · exact ⟨0,0,by simp [h]⟩
    refine ⟨a/(a^2+5*b^2), -b/(a^2+5*b^2), ?_⟩
    rw [inverse a b h]
    push_cast
    ring

theorem powers (n : ℕ) :
    w ^ (2*n) = (-5 : ℂ)^n ∧ w ^ (2*n+1) = (-5 : ℂ)^n * w := by
  rw [pow_succ, pow_mul, square]
  exact ⟨rfl,rfl⟩

theorem polynomialValue (p : ℚ[X]) : value w p ∈ fieldOfPairs := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add]; exact fieldOfPairs.add_mem hp hq
  | monomial n a =>
    rw [← C_mul_X_pow_eq_monomial, map_mul, constants, map_pow, variableValue]
    rcases Nat.even_or_odd n with ⟨m, hm⟩ | ⟨m, hm⟩
    · rw [hm, ← two_mul, (powers m).1]
      exact ⟨a*(-5)^m,0,by push_cast; ring⟩
    · rw [hm, (powers m).2]
      exact ⟨0,a*(-5)^m,by push_cast; ring⟩

def rationalValue (x : ℂ) := ∃ p q : ℚ[X], value w q ≠ 0 ∧ x = value w p / value w q

theorem normalForm (x : ℂ) : rationalValue x ↔ pair x := by
  constructor
  · rintro ⟨p,q,hq,rfl⟩
    obtain ⟨a,b,hp⟩ := polynomialValue p
    obtain ⟨c,d,hd⟩ := polynomialValue q
    rw [hd] at hq
    rw [hp,hd]
    exact ⟨_,_,rationalize a b c d hq⟩
  · rintro ⟨a,b,rfl⟩
    exact ⟨C a + C b * X,1,by simp,by simp⟩

theorem generated (x : ℂ) : x ∈ fieldOfPairs ↔ x ∈ IntermediateField.adjoin ℚ {w} := by
  let T := IntermediateField.adjoin ℚ ({w} : Set ℂ)
  have hw : w ∈ T := IntermediateField.subset_adjoin ℚ _ (Set.mem_singleton w)
  have rat (q : ℚ) : (q : ℂ) ∈ T := T.algebraMap_mem q
  let S : IntermediateField ℚ ℂ := fieldOfPairs.toIntermediateField
    (fun q => ⟨q,0,by simp⟩)
  have le : T ≤ S := IntermediateField.adjoin_le_iff.mpr
    (Set.singleton_subset_iff.mpr (show w ∈ fieldOfPairs from ⟨0,1,by simp⟩))
  exact ⟨by rintro ⟨a,b,rfl⟩; exact T.add_mem (rat a) (T.mul_mem (rat b) hw),fun h => le h⟩

theorem quadraticField : ∃ K : Subfield ℂ, ∀ x, (x ∈ K ↔ rationalValue x) ∧
    (x ∈ K ↔ ∃ a b : ℚ, x = (a : ℂ) + b*w) ∧
    (x ∈ K ↔ x ∈ IntermediateField.adjoin ℚ {w}) :=
  ⟨fieldOfPairs, fun x => ⟨(normalForm x).symm, Iff.rfl, generated x⟩⟩

def f : ℚ[X] := C 1 * X^2 + C (-2) * X + C 6

theorem noRoot (x : ℚ) : ¬ f.IsRoot x := by
  rw [IsRoot.def, f]
  simp
  nlinarith [sq_nonneg (x-1)]

theorem irr : Irreducible f := by
  apply irreducible_of_degree_le_three_of_not_isRoot _ noRoot
  unfold f
  rw [natDegree_quadratic (by norm_num)]
  decide

theorem maximal : (Ideal.span {f}).IsMaximal := by
  apply Ideal.isMaximal_iff.mpr
  constructor
  · rw [← Ideal.eq_top_iff_one, Ideal.span_singleton_eq_top]
    exact irr.not_isUnit
  · intro J x hj hx hJ
    let g := Submodule.IsPrincipal.generator J
    have hg : Ideal.span {g} = J := Ideal.span_singleton_generator J
    have hd : g ∣ f := Ideal.mem_span_singleton.mp (hg.symm ▸ hj (Ideal.mem_span_singleton_self _))
    obtain ⟨q,hq⟩ := hd
    rcases irr.isUnit_or_isUnit hq with hu | hu
    · rw [← hg, Ideal.span_singleton_eq_top.mpr hu]; trivial
    · exfalso
      apply hx
      have gx : g ∣ x := Ideal.mem_span_singleton.mp (hg.symm ▸ hJ)
      apply Ideal.mem_span_singleton.mpr
      rw [hq]
      obtain ⟨t, rfl⟩ := gx
      exact mul_dvd_mul dvd_rfl (hu.dvd)

theorem fieldQuotient : Irreducible f ∧ (Ideal.span {f}).IsMaximal ∧
    IsField (ℚ[X] ⧸ Ideal.span {f}) :=
  ⟨irr,maximal,(Ideal.Quotient.maximal_ideal_iff_isField_quotient _).mp maximal⟩

theorem shiftedMem (p : ℚ[X]) : value (1+w) p ∈ fieldOfPairs := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add]; exact fieldOfPairs.add_mem hp hq
  | monomial n a =>
    rw [← C_mul_X_pow_eq_monomial, map_mul, constants, map_pow, variableValue]
    have h : 1 + w ∈ fieldOfPairs := ⟨1,1,by simp⟩
    exact fieldOfPairs.mul_mem (show (a : ℂ) ∈ fieldOfPairs from ⟨a,0,by simp⟩) (fieldOfPairs.pow_mem h _)

def shifted : ℚ[X] →+* fieldOfPairs where
  toFun p := ⟨value (1+w) p, shiftedMem p⟩
  map_zero' := Subtype.ext (map_zero _)
  map_one' := Subtype.ext (map_one _)
  map_add' p q := Subtype.ext (map_add _ p q)
  map_mul' p q := Subtype.ext (map_mul _ p q)

theorem onto : Function.Surjective shifted := by
  rintro ⟨x, a, b, rfl⟩
  refine ⟨C a + C b * (X - 1), Subtype.ext ?_⟩
  change value (1+w) _ = _
  simp

theorem conjugateValue (p : ℚ[X]) : conj (value (1+w) p) = value (1-w) p := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add, map_add, hp, hq, map_add]
  | monomial n a =>
    rw [← C_mul_X_pow_eq_monomial]
    simp [conjugate, sub_eq_add_neg]

theorem factorization :
    f.map (algebraMap ℚ ℂ) = (X-C (1+w)) * (X-C (1-w)) := by
  have hw : (C w : ℂ[X])^2 = -5 := by rw [← map_pow, square]; simp [C_ofNat]
  simp [f,C_ofNat]
  linear_combination hw

theorem shiftedKer : RingHom.ker shifted = Ideal.span {f} := by
  ext p
  rw [RingHom.mem_ker, Ideal.mem_span_singleton]
  change shifted p = 0 ↔ _
  rw [← Subtype.val_inj]
  change value (1+w) p = 0 ↔ f ∣ p
  have mon : f.Monic := by
    unfold Monic leadingCoeff f
    rw [natDegree_quadratic (by norm_num)]
    simp [coeff_X_pow,coeff_mul_X]
  have descent : f.map (algebraMap ℚ ℂ) ∣ p.map (algebraMap ℚ ℂ) ↔ f ∣ p := by
    rw [← modByMonic_eq_zero_iff_dvd mon, ← modByMonic_eq_zero_iff_dvd (mon.map _),
      ← map_modByMonic _ mon]
    exact ⟨fun H => map_injective _ (algebraMap ℚ ℂ).injective (by rw [H, Polynomial.map_zero]),
      fun H => by rw [H, Polynomial.map_zero]⟩
  rw [← descent, factorization]
  have dvd (x : ℂ) : X - C x ∣ p.map (algebraMap ℚ ℂ) ↔ value x p = 0 := by
    rw [dvd_iff_isRoot, IsRoot.def, eval_map]
    rfl
  constructor
  · intro hp
    have hc : value (1-w) p = 0 := by rw [← conjugateValue, hp, map_zero]
    have ne : (1+w) - (1-w) ≠ 0 := by
      intro he
      have hw : w = 0 := by linear_combination he / 2
      have hs := square
      norm_num [hw] at hs
    obtain ⟨q,hq⟩ := (dvd _).mpr hp
    have hz : eval (1-w) (p.map (algebraMap ℚ ℂ)) = 0 := by rw [eval_map]; exact hc
    rw [hq,eval_mul,eval_sub,eval_X,eval_C] at hz
    have hqz : q.IsRoot (1-w) :=
      (mul_eq_zero.mp hz).resolve_left (sub_ne_zero.mpr (Ne.symm (sub_ne_zero.mp ne)))
    obtain ⟨r,hr⟩ := dvd_iff_isRoot.mpr hqz
    exact ⟨r,by rw [hq,hr,mul_assoc]⟩
  · exact fun h => (dvd _).mp (dvd_of_mul_right_dvd h)

theorem evaluation :
    Function.Surjective shifted ∧ RingHom.ker shifted = Ideal.span {f} ∧
    ∃ e : (ℚ[X] ⧸ Ideal.span {f}) ≃+* fieldOfPairs,
      ∀ p, (e (Ideal.Quotient.mk _ p) : ℂ) = value (1+w) p := by
  exact ⟨onto, shiftedKer, (Ideal.quotEquivOfEq shiftedKer.symm).trans
    (RingHom.quotientKerEquivOfSurjective onto), fun _ => rfl⟩

end Arche.Rings.QuadraticEvaluation
