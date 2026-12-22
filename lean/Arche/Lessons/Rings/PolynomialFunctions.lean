import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Field.ZMod
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Algebra.Field.Subfield.Basic

namespace Arche.PolynomialFunctions
open MvPolynomial
variable {R : Type*} [CommRing R] {n : ℕ}

theorem functions (p q : MvPolynomial (Fin n) R) (a : Fin n → R) :
    (p = q → eval a p = eval a q) ∧ eval a 0 = 0 ∧ eval a (p + q) = eval a p + eval a q ∧
    eval a (p * q) = eval a p * eval a q ∧ eval a 1 = 1 ∧
    (∀ r : R, eval a (C r) = r) ∧ (∀ i, eval a (X i) = a i) ∧
    eval a p = ∑ d ∈ p.support, p.coeff d * ∏ i, a i ^ d i := by
  refine ⟨fun h => congrArg (eval a) h,map_zero _,map_add _ _ _,?_,map_one _,
    fun r => eval_C _,fun i => eval_X _,eval_eq' _ _⟩
  induction p using MvPolynomial.induction_on' with
  | add p r hp hr => rw [add_mul, map_add, hp, hr, map_add, add_mul]
  | monomial d c =>
    induction q using MvPolynomial.induction_on' with
    | add q r hq hr => rw [mul_add, map_add, hq, hr, map_add, mul_add]
    | monomial e b =>
      rw [monomial_mul_monomial, eval_monomial, eval_monomial, eval_monomial,
        Finsupp.prod_add_index (by simp) (by intros; simp [pow_add])]
      ac_rfl

theorem single {A : Type*} [Ring A] (p q : Polynomial A) :
    (p = q → ∀ r, p.eval r = q.eval r) ∧ ∀ r : A, (0 : Polynomial A).eval r = 0 :=
  ⟨by rintro rfl _; rfl, fun _ => Polynomial.eval_zero⟩

theorem grid [IsDomain R] {S : Set R} (hs : S.Infinite)
    (p : MvPolynomial (Fin n) R) (h : ∀ a : Fin n → R, (∀ i, a i ∈ S) → eval a p = 0) :
    p = 0 := by
  induction n with
  | zero =>
    apply (MvPolynomial.isEmptyRingEquiv R (Fin 0)).injective
    have hz := h 0 finZeroElim
    rw [eval_zero] at hz
    simpa [constantCoeff] using hz
  | succ n ih =>
    let f := finSuccEquiv R n p
    have line (a : Fin n → R) (ha : ∀ i, a i ∈ S) :
        Polynomial.map (eval a) f = 0 := by
      apply Polynomial.eq_zero_of_infinite_isRoot
      apply hs.mono
      intro r hr
      change Polynomial.eval r (Polynomial.map (eval a) (finSuccEquiv R n p)) = 0
      rw [← eval_eq_eval_mv_eval']
      apply h
      intro i
      exact i.cases (by simpa using hr) (fun j => by simpa using ha j)
    apply (finSuccEquiv R n).injective
    rw [map_zero]
    ext i : 2
    rw [Polynomial.coeff_zero]
    apply ih
    intro a ha
    rw [← coeff_eval_eq_eval_coeff,show Polynomial.map (eval a) (finSuccEquiv R n p) = 0 from
      line a ha, Polynomial.coeff_zero]

theorem identity [IsDomain R] [Infinite R] (p q : MvPolynomial (Fin n) R) :
    ((∀ a, eval a p = 0) ↔ p = 0) ∧ ((∀ a, eval a p = eval a q) ↔ p = q) := by
  constructor
  · exact ⟨fun h => grid Set.infinite_univ p (fun a _ => h a),by rintro rfl a; exact map_zero _⟩
  · constructor
    · intro h
      apply sub_eq_zero.mp
      exact grid Set.infinite_univ (p-q) fun a _ => by rw [map_sub,h,sub_self]
    · rintro rfl a; rfl

section Coordinate
variable {K E : Type*} [Field K] [Field E] [Algebra K E]

noncomputable def component (l : E →ₗ[K] K) (p : MvPolynomial (Fin n) E) :
    MvPolynomial (Fin n) K :=
  ∑ d ∈ p.support, monomial d (l (p.coeff d))

theorem componentCoeff (l : E →ₗ[K] K) (p : MvPolynomial (Fin n) E) (d : Fin n →₀ ℕ) :
    (component l p).coeff d = l (p.coeff d) := by
  classical
  rw [component,coeff_sum]
  simp_rw [coeff_monomial]
  rw [Finset.sum_ite_eq']
  split
  · rfl
  · rename_i h
    rw [notMem_support_iff.mp h,map_zero]

theorem componentEval (l : E →ₗ[K] K) (p : MvPolynomial (Fin n) E) (a : Fin n → K) :
    eval a (component l p) = l (eval (fun i => algebraMap K E (a i)) p) := by
  rw [component,map_sum,eval_eq,map_sum]
  apply Finset.sum_congr rfl
  intro d hd
  rw [eval_monomial]
  have h := l.map_smul (∏ i ∈ d.support, a i ^ d i) (p.coeff d)
  rw [Algebra.smul_def,map_prod,smul_eq_mul] at h
  simp_rw [map_pow] at h
  rw [Finsupp.prod]
  rw [mul_comm (p.coeff d),h,mul_comm]

theorem subfield [Infinite K] (p : MvPolynomial (Fin n) E)
    (h : ∀ a : Fin n → K, eval (fun i => algebraMap K E (a i)) p = 0) : p = 0 := by
  let b := Module.Free.chooseBasis K E
  have eq (i : Module.Free.ChooseBasisIndex K E) : component (b.coord i) p = 0 := by
    apply (identity _ 0).1.mp
    intro a
    rw [componentEval,h,map_zero]
  ext d
  change p.coeff d = 0
  rw [← b.forall_coord_eq_zero_iff]
  intro i
  rw [← componentCoeff,eq]
  rfl

end Coordinate
abbrev F := ZMod 2
noncomputable def unary : Polynomial F := Polynomial.X ^ 2 - Polynomial.X
noncomputable def binary : MvPolynomial (Fin 2) F := (X 0 ^ 2 - X 0) * X 1

theorem finiteField :
    IsDomain F ∧ (1 : F) ≠ 0 ∧ unary ≠ 0 ∧ (∀ t, unary.eval t = 0) ∧
    binary ≠ 0 ∧ (∀ a, eval a binary = 0) := by
  have sq : ∀ t : F, t ^ 2 - t = 0 := by decide
  have hn : unary ≠ 0 := by
    intro h
    have e := congrArg (fun p : Polynomial F => p.coeff 2) h
    simp [unary,Polynomial.coeff_X_pow,Polynomial.coeff_X] at e
  refine ⟨inferInstance,one_ne_zero,hn,?_,?_,?_⟩
  · intro t
    simpa [unary] using sq t
  · intro h
    let a : Fin 2 → Polynomial F := ![Polynomial.X,1]
    have e := congrArg (eval₂Hom Polynomial.C a) h
    apply hn
    rw [binary,map_mul,map_sub,map_pow,eval₂Hom_X',eval₂Hom_X',map_zero] at e
    simpa [unary,a] using e
  · intro a
    simp [binary,sq]

noncomputable def difference : MvPolynomial (Fin 2) ℝ := X 0 - X 1

theorem diagonal :
    IsDomain ℝ ∧ Infinite ℝ ∧ difference ≠ 0 ∧
    (∀ a, eval a difference = 0 ↔ a 0 = a 1) ∧
    {a | eval a difference = 0}.Infinite ∧
    ∀ x : ℝ, {y : ℝ | eval ![x,y] difference = 0} = {x} := by
  have e (a : Fin 2 → ℝ) : eval a difference = 0 ↔ a 0 = a 1 := by
    simp [difference, sub_eq_zero]
  refine ⟨inferInstance,inferInstance,?_,e,?_,?_⟩
  · intro h
    have w := (e ![1,0]).mp (by rw [h,map_zero])
    exact one_ne_zero (show (1:ℝ) = 0 from w)
  · have inj : Function.Injective (fun x : ℝ => fun _ : Fin 2 => x) :=
      fun x y h => congrFun h 0
    apply (Set.infinite_range_of_injective inj).mono
    rintro _ ⟨x,rfl⟩
    exact (e _).mpr rfl
  · intro x
    ext y
    simp [e,eq_comm]

theorem extraVariables (n : ℕ) :
    let p : MvPolynomial (Fin (n+2)) ℝ := X 0 - X 1
    p ≠ 0 ∧ {a | eval a p = 0}.Infinite := by
  intro p
  constructor
  · intro h
    let a : Fin (n+2) → ℝ := fun i => if i = 0 then 1 else 0
    have e := congrArg (eval a) h
    simp [p,a] at e
  · have inj : Function.Injective (fun x : ℝ => fun _ : Fin (n+2) => x) :=
      fun x y h => congrFun h 0
    apply (Set.infinite_range_of_injective inj).mono
    rintro _ ⟨x,rfl⟩
    simp [p]

theorem exercise [IsDomain R] [Infinite R] (p : MvPolynomial (Fin n) R) :
    ((∀ a, eval a p = 0) → p = 0) ∧ difference ≠ 0 ∧
    {a | eval a difference = 0}.Infinite ∧
    (∀ x : ℝ, {y : ℝ | eval ![x,y] difference = 0} = {x}) ∧
    ∀ m : ℕ, let f : MvPolynomial (Fin (m+2)) ℝ := X 0 - X 1
             f ≠ 0 ∧ {a | eval a f = 0}.Infinite :=
  ⟨(identity p 0).1.mp,diagonal.2.2.1,diagonal.2.2.2.2.1,diagonal.2.2.2.2.2,extraVariables⟩

theorem positiveValues :
    {x : ℝ | 0 < x}.Infinite ∧ (0 : ℝ) ∉ {x : ℝ | 0 < x} ∧
    ∀ (n : ℕ) (p : MvPolynomial (Fin n) ℝ),
      (∀ a, (∀ i, 0 < a i) → eval a p = 0) → p = 0 :=
  ⟨Set.Ioi_infinite 0,lt_irrefl (0 : ℝ),fun _ p => grid (Set.Ioi_infinite 0) p⟩

noncomputable def ordered {A : Type*} [Ring A] (p : (Fin n → ℕ) →₀ A) (a : Fin n → A) : A :=
  p.sum fun d c => c * (List.ofFn fun i => a i ^ d i).prod

theorem equality {A : Type*} [Ring A] (p q : (Fin n → ℕ) →₀ A) (u v : Polynomial A) :
    (p = q → ∀ a, ordered p a = ordered q a) ∧ (∀ a : Fin n → A, ordered 0 a = 0) ∧
    (u = v → ∀ r, u.eval r = v.eval r) ∧ ∀ r : A, (0 : Polynomial A).eval r = 0 :=
  ⟨by rintro rfl _; rfl, fun _ => rfl, single u v⟩

theorem counterexample (n : ℕ) :
    IsDomain ℝ ∧ Infinite ℝ ∧ difference ≠ 0 ∧
    (∀ a, eval a difference = 0 ↔ a 0 = a 1) ∧
    {a | eval a difference = 0}.Infinite ∧
    (∀ x : ℝ, {y : ℝ | eval ![x,y] difference = 0} = {x}) ∧
    (let p : MvPolynomial (Fin (n+2)) ℝ := X 0 - X 1
     p ≠ 0 ∧ {a | eval a p = 0}.Infinite) :=
  ⟨inferInstance,inferInstance,diagonal.2.2.1,diagonal.2.2.2.1,diagonal.2.2.2.2.1,
    diagonal.2.2.2.2.2,extraVariables n⟩

theorem viaGrid {K E : Type*} [Field K] [Field E] [Algebra K E] [Infinite K]
    (p : MvPolynomial (Fin n) E)
    (h : ∀ a : Fin n → K, eval (fun i => algebraMap K E (a i)) p = 0) : p = 0 := by
  apply grid (Set.infinite_range_of_injective (algebraMap K E).injective)
  intro a ha
  choose b hb using ha
  exact (funext hb : (fun i => algebraMap K E (b i)) = a) ▸ h b
end Arche.PolynomialFunctions
