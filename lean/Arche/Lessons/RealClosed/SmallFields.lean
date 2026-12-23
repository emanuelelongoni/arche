import Arche.Lessons.RealClosed.Embeddings
import Arche.Lessons.RealClosed.OneQuantifier
import Arche.Lessons.RealClosed.ParametricChains
import Arche.Lessons.RealClosed.Closure
import Mathlib.FieldTheory.AlgebraicClosure
import Mathlib.Order.CountableDenseLinearOrder

/-! # The same small field in two large ones (steps 1 and 2 of
logic.real.elimination.proof-by-closures)

From the file `ParametricChains` only the notation `asPoly` for a polynomial `p(X, c)` is used. -/

open Polynomial
namespace Arche.Lessons.RealClosed.SmallFields
open Shared Closed ClosureExists Closure Conditions OneQuantifier Embeddings
open ParametricChains (asPoly eval_asPoly)

universe u
variable {β : Type u}

/-! ### Step 1: one quantifier in a small field -/

section StepOne
variable {S R : Type*} [Field S] [LinearOrder S] [IsStrictOrderedRing S] [IsRealClosed S]
  [Field R] [LinearOrder R] [IsStrictOrderedRing R] [Algebra S R]

/-- By (d) of logic.real.closed the roots in `R` of a polynomial `f ≠ 0` over `S` lie in `S`. -/
lemma exists_eq_of_root {f : S[X]} (hf : f ≠ 0) {x : R} (hx : aeval x f = 0) :
    ∃ s : S, algebraMap S R s = x := by
  have hint : IsIntegral S x := (show IsAlgebraic S x from ⟨f, hf, hx⟩).isIntegral
  have : Fact (Irreducible (minpoly S x)) := ⟨minpoly.irreducible hint⟩
  let j : AdjoinRoot (minpoly S x) →ₐ[S] R :=
    AdjoinRoot.liftAlgHom (minpoly S x) (Algebra.ofId S R) x (minpoly.aeval S x)
  let o : LinearOrder (AdjoinRoot (minpoly S x)) := LinearOrder.lift' j j.toRingHom.injective
  have ho : IsStrictOrderedRing (AdjoinRoot (minpoly S x)) :=
    Function.Injective.isStrictOrderedRing j (map_zero j) (map_one j) (map_add j) (map_mul j)
      Iff.rfl Iff.rfl
  have := (AdjoinRoot.powerBasis (minpoly.ne_zero hint)).finite
  have halg : Algebra.IsAlgebraic S (AdjoinRoot (minpoly S x)) := .of_finite S _
  obtain ⟨s, hs⟩ := noOrderedExtension (squaresAndOddRoots_iff_isRealClosed.2 ‹_›) _ halg
    ⟨o, ho, fun a b => by
      change j _ ≤ j _ ↔ _
      rw [j.commutes, j.commutes]
      exact (strictMono (algebraMap S R)).le_iff_le⟩ (AdjoinRoot.root (minpoly S x))
  refine ⟨s, ?_⟩
  rw [← j.commutes, hs]
  exact AdjoinRoot.liftAlgHom_root _ _ _ _

/-- A place of `S` between the elements of a finite set `Z ⊆ S`, on the same side as `b ∈ R`. -/
lemma exists_place (Z : Finset S) (b : R) (hb : ∀ z ∈ Z, algebraMap S R z ≠ b) :
    ∃ b' : S, ∀ z ∈ Z, (algebraMap S R z < b ∧ z < b') ∨ (b < algebraMap S R z ∧ b' < z) := by
  obtain ⟨m, h1, h2⟩ := Order.exists_between_finsets (Z.filter fun z => algebraMap S R z < b)
    (Z.filter fun z => b < algebraMap S R z) (fun x hx y hy =>
      (strictMono (algebraMap S R)).lt_iff_lt.1
        ((Finset.mem_filter.1 hx).2.trans (Finset.mem_filter.1 hy).2))
  refine ⟨m, fun z hz => ?_⟩
  rcases (hb z hz).lt_or_gt with h | h
  · exact .inl ⟨h, h1 z (Finset.mem_filter.2 ⟨hz, h⟩)⟩
  · exact .inr ⟨h, h2 z (Finset.mem_filter.2 ⟨hz, h⟩)⟩

omit [LinearOrder S] [IsStrictOrderedRing S] [IsRealClosed S] [LinearOrder R]
  [IsStrictOrderedRing R] in
lemma eval_eq_aeval_asPoly (c : β → S) (p : Poly (Option β)) (x : R) :
    (p.eval fun o => o.elim x fun a => algebraMap S R (c a)) = aeval x (asPoly c p) := by
  refine ((Poly.map_eval _ (aeval x : S[X] →ₐ[S] R).toRingHom p).trans
    (congrArg p.eval (funext fun o => ?_))).symm
  cases o <;> simp

/-- Step 1. Let `S ⊆ R` be real closed and `c ∈ S^m`. If the condition `ψ(b, c)` holds for some `b ∈ R`,
then it holds for some `b' ∈ S`. -/
theorem exists_small [IsRealClosed R] (ψ : Comb (Option β)) (c : β → S) {b : R}
    (hb : ψ.Holds fun o => o.elim b fun a => algebraMap S R (c a)) :
    ∃ b' : S, ψ.Holds fun o => o.elim b' c := by
  classical
  -- If `b ∈ S`, take `b' = b`.
  by_cases hS : ∃ s : S, algebraMap S R s = b
  · obtain ⟨s, rfl⟩ := hS
    refine ⟨s, (holds_comp (algebraMap S R) (strictMono _) _ ψ).1 ?_⟩
    convert hb using 2 with o
    cases o <;> rfl
  obtain ⟨s, hs, h1, h2⟩ := (holds_systems _ ψ).1 hb
  simp only [eval_eq_aeval_asPoly] at h1 h2
  obtain ⟨b', hb'⟩ := exists_place (s.2.toFinset.biUnion fun p => (asPoly c p).roots.toFinset) b
    fun z _ h => hS ⟨z, h⟩
  refine ⟨b', (holds_systems _ ψ).2 ⟨s, hs, fun p hp => ?_, fun p hp => ?_⟩⟩
  · -- An equation with the solution `b` is `0 = 0`.
    have h0 : asPoly c p = 0 := by
      by_contra h0
      exact hS (exists_eq_of_root h0 (h1 p hp))
    rw [← eval_asPoly, h0, eval_zero]
  · -- No root of `p(X, c)` lies between `b` and `b'`, so the signs agree.
    have hne : asPoly c p ≠ 0 := by
      intro h0; have := h2 p hp; rw [h0, map_zero] at this; exact this.false
    have hno : ∀ x : R, ((asPoly c p).map (algebraMap S R)).eval x = 0 →
        (x < b ∧ x < algebraMap S R b') ∨ (b < x ∧ algebraMap S R b' < x) := by
      intro x hx
      rw [eval_map_algebraMap] at hx
      obtain ⟨z, rfl⟩ := exists_eq_of_root hne hx
      have hz : (asPoly c p).eval z = 0 := by
        rw [aeval_algebraMap_apply, map_eq_zero_iff _ (algebraMap S R).injective] at hx
        simpa using hx
      have hm := strictMono (algebraMap S R)
      rw [hm.lt_iff_lt, hm.lt_iff_lt]
      exact hb' z (Finset.mem_biUnion.2 ⟨p, by simpa using hp, by simp [hne, hz]⟩)
    have key : SignType.sign (((asPoly c p).map (algebraMap S R)).eval b) =
        SignType.sign (((asPoly c p).map (algebraMap S R)).eval (algebraMap S R b')) := by
      rcases le_total b (algebraMap S R b') with h | h
      · refine sign_eq_of_no_root h fun x h3 h4 h5 => ?_
        rcases hno x h5 with h6 | h6
        · exact h3.not_gt h6.1
        · exact h4.not_gt h6.2
      · refine (sign_eq_of_no_root h fun x h3 h4 h5 => ?_).symm
        rcases hno x h5 with h6 | h6
        · exact h3.not_gt h6.2
        · exact h4.not_gt h6.1
    have h3 := h2 p hp
    rw [← eval_map_algebraMap, ← sign_eq_one_iff, key, sign_eq_one_iff, eval_map_algebraMap,
      aeval_algebraMap_apply, ← map_zero (algebraMap S R),
      (strictMono (algebraMap S R)).lt_iff_lt] at h3
    rw [← eval_asPoly]
    simpa using h3

end StepOne

/-! ### Step 2: two models with the same signs -/

instance {K R : Type*} [Field K] [Field R] [LinearOrder R] [IsStrictOrderedRing R] [Algebra K R]
    (F : IntermediateField K R) : IsStrictOrderedRing F :=
  Function.Injective.isStrictOrderedRing Subtype.val rfl rfl (fun _ _ => rfl) (fun _ _ => rfl)
    Iff.rfl Iff.rfl

/-- The elements of `R` that are algebraic over `K` form a real closure of `K`. -/
lemma isRealClosure_algebraicClosure {K R : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    [Field R] [LinearOrder R] [IsStrictOrderedRing R] [IsRealClosed R] [Algebra K R]
    (h : StrictMono (algebraMap K R)) : IsRealClosure K (algebraicClosure K R) where
  closed := by
    have hR := squaresAndOddRoots_iff_isRealClosed.2 ‹IsRealClosed R›
    refine squaresAndOddRoots_iff_isRealClosed.1 ⟨fun a ha => ?_, fun f hf => ?_⟩
    · obtain ⟨b, hb⟩ := hR.square a ha
      refine ⟨⟨b, mem_algebraicClosure_iff.2 ?_⟩, Subtype.ext hb⟩
      exact .of_pow two_pos (hb ▸ mem_algebraicClosure_iff.1 a.2)
    · obtain ⟨x, hx⟩ := hR.root (f.map (algebraMap (algebraicClosure K R) R)) (by
        rwa [natDegree_map])
      have hx' : IsAlgebraic (algebraicClosure K R) x :=
        ⟨f, by rintro rfl; simp at hf, by rw [← eval_map_algebraMap]; exact hx⟩
      refine ⟨⟨x, mem_algebraicClosure_iff.2 (hx'.restrictScalars K)⟩, Subtype.ext ?_⟩
      rw [eval_map_algebraMap] at hx
      exact (aeval_algebraMap_apply R (⟨x, _⟩ : algebraicClosure K R) f).symm.trans hx
  algebraic := inferInstance
  le_iff x y := h.le_iff_le

/-- Every polynomial over `ℤ` is given by an expression. -/
lemma exists_toMv (q : MvPolynomial β ℤ) : ∃ p : Poly β, p.toMv = q := by
  induction q using MvPolynomial.induction_on with
  | C n => exact ⟨.int n, by simp [Poly.toMv, Poly.eval]⟩
  | add p q hp hq =>
    obtain ⟨p, rfl⟩ := hp
    obtain ⟨q, rfl⟩ := hq
    exact ⟨p + q, by simp [Poly.toMv]⟩
  | mul_X p b hp =>
    obtain ⟨p, rfl⟩ := hp
    exact ⟨p * .var b, by simp [Poly.toMv]⟩

/-- A fraction `x/y` has the sign of `xy`. -/
lemma sign_div {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R] (x : R) {y : R}
    (hy : y ≠ 0) : SignType.sign (x / y) = SignType.sign x * SignType.sign y := by
  have h : x / y = x * y * (y⁻¹) ^ 2 := by field_simp
  rw [h, sign_mul, sign_mul, sign_pos (by positivity : 0 < (y⁻¹) ^ 2), mul_one]

section StepTwo
variable {R R' : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]
  [Field R'] [LinearOrder R'] [IsStrictOrderedRing R']

/-- The fields `ℚ(c)` and `ℚ(c')` are isomorphic as ordered fields if all polynomials over `ℤ` have the
same signs at `c` and at `c'`. Here one ordered field `K` is embedded in both fields. -/
lemma exists_common_field {c : β → R} {c' : β → R'}
    (h : ∀ p : Poly β, SignType.sign (p.eval c) = SignType.sign (p.eval c')) :
    ∃ (K : Type u) (_ : Field K) (_ : LinearOrder K) (_ : IsStrictOrderedRing K) (i : K →+* R)
      (i' : K →+* R') (κ : β → K), StrictMono i ∧ StrictMono i' ∧ (∀ b, i (κ b) = c b) ∧
        ∀ b, i' (κ b) = c' b := by
  let f : MvPolynomial β ℤ →+* R := (MvPolynomial.aeval c).toRingHom
  let f' : MvPolynomial β ℤ →+* R' := (MvPolynomial.aeval c').toRingHom
  have hf : ∀ q, SignType.sign (f q) = SignType.sign (f' q) := by
    intro q
    obtain ⟨p, rfl⟩ := exists_toMv q
    have := h p
    rwa [Poly.eval_eq_aeval, Poly.eval_eq_aeval] at this
  have hker : ∀ q, f q = 0 ↔ f' q = 0 := fun q => by
    rw [← sign_eq_zero_iff, hf, sign_eq_zero_iff]
  let A := MvPolynomial β ℤ ⧸ RingHom.ker f
  let j : A →+* R := RingHom.kerLift f
  let j' : A →+* R' := Ideal.Quotient.lift _ f' fun q hq => (hker q).1 hq
  have hj : Function.Injective j := RingHom.kerLift_injective f
  have hsign : ∀ a, SignType.sign (j a) = SignType.sign (j' a) := by
    intro a
    obtain ⟨q, rfl⟩ := Ideal.Quotient.mk_surjective a
    exact hf q
  have hj' : Function.Injective j' := by
    refine (injective_iff_map_eq_zero j').2 fun a ha => (injective_iff_map_eq_zero j).1 hj a ?_
    rw [← sign_eq_zero_iff, hsign, ha, sign_zero]
  have : IsDomain A := hj.isDomain j
  let K := FractionRing A
  let i : K →+* R := IsFractionRing.lift hj
  let i' : K →+* R' := IsFractionRing.lift hj'
  let o : LinearOrder K := LinearOrder.lift' i i.injective
  have ho : IsStrictOrderedRing K :=
    Function.Injective.isStrictOrderedRing i (map_zero i) (map_one i) (map_add i) (map_mul i)
      Iff.rfl Iff.rfl
  have hii : ∀ x : K, SignType.sign (i x) = SignType.sign (i' x) := by
    intro x
    obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective (A := A) x
    have hb0 : b ≠ 0 := nonZeroDivisors.ne_zero hb
    have e : i (algebraMap A K a / algebraMap A K b) = j a / j b := by
      rw [map_div₀]
      exact congrArg₂ (· / ·) (IsFractionRing.lift_algebraMap hj a) (IsFractionRing.lift_algebraMap hj b)
    have e' : i' (algebraMap A K a / algebraMap A K b) = j' a / j' b := by
      rw [map_div₀]
      exact congrArg₂ (· / ·) (IsFractionRing.lift_algebraMap hj' a)
        (IsFractionRing.lift_algebraMap hj' b)
    rw [e, e', sign_div _ ((map_ne_zero_iff j hj).2 hb0), sign_div _ ((map_ne_zero_iff j' hj').2 hb0),
      hsign, hsign]
  refine ⟨K, inferInstance, o, ho, i, i', fun b => algebraMap A K (Ideal.Quotient.mk _ (.X b)),
    fun x y hxy => hxy, fun x y hxy => ?_, fun b => ?_, fun b => ?_⟩
  · have h1 : 0 < i (y - x) := by rw [map_sub]; exact sub_pos.2 hxy
    rw [← sign_eq_one_iff, hii, sign_eq_one_iff, map_sub] at h1
    exact sub_pos.1 h1
  · exact (IsFractionRing.lift_algebraMap hj _).trans (MvPolynomial.aeval_X c b)
  · exact (IsFractionRing.lift_algebraMap hj' _).trans (MvPolynomial.aeval_X c' b)

/-- Step 2. Let `R` and `R'` be real closed, and let each polynomial over `ℤ` have the same sign at `c`
and at `c'`. If `∃ x ψ(x, c)` holds in `R`, then `∃ x ψ(x, c')` holds in `R'`. -/
theorem exists_of_same_signs [IsRealClosed R] [IsRealClosed R'] {c : β → R} {c' : β → R'}
    (h : ∀ p : Poly β, SignType.sign (p.eval c) = SignType.sign (p.eval c')) (ψ : Comb (Option β))
    (hφ : ∃ b : R, ψ.Holds fun o => o.elim b c) : ∃ b : R', ψ.Holds fun o => o.elim b c' := by
  obtain ⟨K, _, _, _, i, i', κ, hi, hi', hκ, hκ'⟩ := exists_common_field h
  let _ := i.toAlgebra
  let _ := i'.toAlgebra
  have hS := isRealClosure_algebraicClosure (K := K) (R := R) hi
  have hS' := isRealClosure_algebraicClosure (K := K) (R := R') hi'
  have := hS.closed
  have := hS'.closed
  obtain ⟨⟨e, -⟩, hmono⟩ := existsUnique_algEquiv hS hS'
  obtain ⟨b, hb⟩ := hφ
  obtain ⟨b', hb'⟩ := exists_small (S := algebraicClosure K R) ψ (fun a => algebraMap K _ (κ a))
    (b := b) (by convert hb using 4 with o a; exact hκ a)
  refine ⟨(e b' : algebraicClosure K R'), ?_⟩
  have h1 := (holds_comp e.toRingEquiv.toRingHom (hmono e) _ ψ).2 hb'
  have h2 := (holds_comp (algebraMap (algebraicClosure K R') R') (strictMono _) _ ψ).2 h1
  convert h2 using 2 with o
  rcases o with _ | a
  · rfl
  · change c' a = ((e (algebraMap K _ (κ a)) : algebraicClosure K R') : R')
    rw [e.commutes]
    exact (hκ' a).symm

end StepTwo
end Arche.Lessons.RealClosed.SmallFields
