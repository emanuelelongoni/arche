import Arche.Lessons.Rings.Euclid
import Arche.Lessons.Rings.FormalSeries
import Arche.Lessons.Rings.PrimitiveProducts

namespace Arche.PolyInheritance
noncomputable section
open Polynomial
open Arche.Lessons.Rings.Euclid

theorem induced {R S : Type*} [Ring R] [Ring S] (σ : R →+* S) :
    ∃ φ : R[X] →+* S[X], φ X = X ∧ ∀ p n, (φ p).coeff n = σ (p.coeff n) := by
  let φ : R[X] →+* S[X] :=
    { toFun := fun p => p.map σ
      map_one' := by ext n; simp only [coeff_map,coeff_one,apply_ite σ,map_one,map_zero]
      map_zero' := by ext n; simp only [coeff_map,coeff_zero,map_zero]
      map_add' := by intros; ext; simp [coeff_map]
      map_mul' := by
        intro p q
        ext n
        simp only [coeff_map,coeff_mul,map_sum,map_mul] }
  refine ⟨φ,?_,fun _ _ => coeff_map _ _⟩
  change X.map σ = X
  ext n
  simp only [coeff_map,coeff_X,apply_ite σ,map_one,map_zero]

variable {R : Type*} [CommRing R] [IsDomain R]

theorem productDegree (p q : R[X]) : (p*q).degree = p.degree + q.degree := by
  by_cases hp : p = 0
  · simp [hp]
  by_cases hq : q = 0
  · simp [hq]
  have top : (p*q).coeff (p.natDegree + q.natDegree) ≠ 0 := by
    rw [coeff_mul_degree_add_degree]
    exact mul_ne_zero (leadingCoeff_ne_zero.mpr hp) (leadingCoeff_ne_zero.mpr hq)
  refine le_antisymm (degree_mul_le _ _) ?_
  rw [degree_eq_natDegree hp,degree_eq_natDegree hq]
  exact le_degree_of_ne_zero top

theorem units (p : R[X]) : IsUnit p ↔ ∃ a : R, IsUnit a ∧ p = C a := by
  constructor
  · intro hu
    obtain ⟨q,hq⟩ := (hu.dvd : p ∣ 1)
    have nq : q ≠ 0 := by intro e; simp [e] at hq
    have d := productDegree p q
    rw [← hq,degree_one,degree_eq_natDegree hu.ne_zero,degree_eq_natDegree nq,
      ← Nat.cast_add] at d
    have h : p.natDegree + q.natDegree = 0 := WithBot.coe_eq_coe.mp d.symm
    have hc := eq_C_of_natDegree_eq_zero (show p.natDegree = 0 by omega)
    have inv : p.coeff 0 * q.coeff 0 = 1 := by
      simpa using congrArg (fun f : R[X] => f.coeff 0) hq.symm
    exact ⟨_,IsUnit.of_mul_eq_one _ inv,hc⟩
  · rintro ⟨a,ha,rfl⟩
    obtain ⟨b,hb⟩ := (ha.dvd : a ∣ 1)
    exact IsUnit.of_mul_eq_one (C b) (by rw [← map_mul,← hb,map_one])

theorem modFour :
    let f : (ZMod 4)[X] := 1 + C 2 * X
    f.degree = 1 ∧ f^2 = 1 ∧ IsUnit f ∧ (f*f).degree ≠ f.degree + f.degree := by
  intro f
  let : Nontrivial (ZMod 4) := ⟨0,1,by decide⟩
  have two : (2 : ZMod 4) ≠ 0 := by decide
  have d : f.degree = 1 := by
    rw [show f = C 2 * X + C 1 from by simp [f,add_comm],degree_linear two]
  have four : (4 : (ZMod 4)[X]) = 0 := by
    simpa only [map_ofNat,map_zero] using congrArg (C : ZMod 4 →+* (ZMod 4)[X]) (show (4 : ZMod 4) = 0 by decide)
  have e : f^2 = 1 := by
    calc
      _ = 1 + 4*X + 4*X^2 := by unfold f; rw [map_ofNat]; ring
      _ = 1 := by rw [four]; ring
  refine ⟨d,e,IsUnit.of_mul_eq_one f (by rw [← sq,e]),?_⟩
  rw [← sq,e,d,degree_one]
  decide

omit [IsDomain R] in
theorem reduction (p : R) (hp : Prime p) :
    let π := Ideal.Quotient.mk (Ideal.span {p})
    Function.Surjective π ∧ (∀ a, π a = 0 ↔ p ∣ a) ∧ IsDomain (R ⧸ Ideal.span {p}) := by
  refine ⟨Ideal.Quotient.mk_surjective,fun a => ?_,?_⟩
  · exact Ideal.Quotient.eq_zero_iff_mem.trans Ideal.mem_span_singleton
  · obtain ⟨one,zero⟩ := Arche.PrimitiveProducts.residue_domain p hp
    let : Nontrivial (R ⧸ Ideal.span {p}) := ⟨1,0,one⟩
    let : NoZeroDivisors (R ⧸ Ideal.span {p}) := ⟨fun e => zero _ _ e⟩
    exact NoZeroDivisors.to_isDomain _

private theorem oneVariable (A : Type*) [CommRing A] [IsDomain A] : IsDomain A[X] := by
  obtain ⟨_,ho,hp⟩ := Arche.FormalSeries.polynomialDomain (D := A)
  let : Nontrivial A[X] := ⟨1,0,ho⟩
  let : NoZeroDivisors A[X] := ⟨fun {x y} e => or_iff_not_imp_left.mpr
    fun hx => by_contra fun hy => hp x y hx hy e⟩
  exact NoZeroDivisors.to_isDomain _

theorem many (R : Type*) [CommRing R] [IsDomain R] (n : ℕ) :
    IsDomain (MvPolynomial (Fin n) R) := by
  induction n with
  | zero => exact MulEquiv.isDomain R (MvPolynomial.isEmptyRingEquiv R (Fin 0)).toMulEquiv
  | succ n ih =>
    let A := MvPolynomial (Fin n) R
    let : IsDomain A := ih
    let : IsDomain A[X] := oneVariable A
    exact MulEquiv.isDomain A[X] (MvPolynomial.finSuccEquiv R n).toRingEquiv.toMulEquiv

def AllPrincipal (A : Type*) [CommRing A] :=
  ∀ I : Ideal A, ∃ a : A, I = Ideal.span {a}

theorem evenConstant (f : ℤ[X]) :
    f ∈ Ideal.span ({X,C (2:ℤ)} : Set ℤ[X]) ↔ 2 ∣ f.coeff 0 := by
  rw [Ideal.mem_span_pair]
  constructor
  · rintro ⟨a,b,rfl⟩
    exact ⟨b.coeff 0,by simp [mul_comm]⟩
  · rintro ⟨b,hb⟩
    have hz : (f - C b * C 2).coeff 0 = 0 := by simp [hb,mul_comm]
    obtain ⟨a,ha⟩ := X_dvd_iff.mpr hz
    exact ⟨a,C b,by rw [mul_comm a,← ha]; ring⟩

theorem integerFailure :
    IsDomain ℤ ∧ AllPrincipal ℤ ∧ IsDomain ℤ[X] ∧ ¬ AllPrincipal ℤ[X] ∧
    (∀ f : ℤ[X], f ∈ Ideal.span ({X,C (2:ℤ)} : Set ℤ[X]) ↔ 2 ∣ f.coeff 0) ∧
    let I := Ideal.span ({X,C (2 : ℤ)} : Set ℤ[X])
    (∀ p, p ∈ I ↔ ∃ a b : ℤ[X], a * X + b * C 2 = p) ∧
    (X : ℤ[X])^2 ∈ I ∧
    (¬∃ a b : ℤ, C a * X + C (2*b) = (X : ℤ[X])^2) ∧
    ¬∃ g, I = Ideal.span {g} := by
  let I := Ideal.span ({X,C (2 : ℤ)} : Set ℤ[X])
  have x : X ∈ I := Ideal.subset_span (by simp)
  have no : ¬∃ g, I = Ideal.span {g} := by
    rintro ⟨g,hg⟩
    have two : C (2 : ℤ) ∈ I := Ideal.subset_span (by simp)
    obtain ⟨a,ha⟩ := Ideal.mem_span_singleton.mp (hg ▸ two)
    have gn : g ≠ 0 := by intro e; simp [e] at ha
    have an : a ≠ 0 := by intro e; simp [e] at ha
    have d := productDegree g a
    rw [← ha,degree_C (by decide : (2 : ℤ) ≠ 0),degree_eq_natDegree gn,degree_eq_natDegree an,
      ← Nat.cast_add] at d
    have sum : g.natDegree + a.natDegree = 0 := WithBot.coe_eq_coe.mp d.symm
    have ec := (evenConstant g).mp (by change g ∈ I; rw [hg]; exact Ideal.mem_span_singleton_self _)
    obtain ⟨h,hh⟩ := Ideal.mem_span_singleton.mp (hg ▸ x)
    rw [eq_C_of_natDegree_eq_zero (show g.natDegree = 0 by omega)] at hh
    have hc := congrArg (fun p : ℤ[X] => p.coeff 1) hh
    simp at hc
    exact (by decide : ¬(2:ℤ) ∣ 1) (hc.symm ▸ dvd_mul_of_dvd_left ec (h.coeff 1))
  refine ⟨inferInstance,?_,oneVariable ℤ,fun h => no (h _),evenConstant,
    fun _ => Ideal.mem_span_pair,?_,?_,no⟩
  · intro J
    obtain ⟨a,ha,_⟩ := (generator ℤ).2 ⟨_,integers⟩ J
    exact ⟨a,ha⟩
  · rw [sq]
    exact I.mul_mem_left X x
  · rintro ⟨a,b,e⟩
    have c := congrArg (fun p : ℤ[X] => p.coeff 2) e
    simp only [coeff_add,coeff_mul_X,coeff_C,coeff_X_pow] at c; norm_num at c

section Origin
open MvPolynomial
variable (K : Type*) [Field K]

theorem origin (n : ℕ) (hn : 2 ≤ n) :
    let I := MvPolynomial.idealOfVars (Fin n) K
    IsDomain (MvPolynomial (Fin n) K) ∧
    (∀ p : MvPolynomial (Fin n) K, p ∈ I ↔ MvPolynomial.constantCoeff p = 0) ∧
    (∀ p : MvPolynomial (Fin n) K, p ∈ I ↔ MvPolynomial.eval (0 : Fin n → K) p = 0) ∧
    (¬ ∃ g, I = Ideal.span {g}) ∧ ¬ AllPrincipal (MvPolynomial (Fin n) K) := by
  intro I
  have vars (i : Fin n) : MvPolynomial.X i ∈ I := Ideal.subset_span ⟨i,rfl⟩
  have zero : I ≤ RingHom.ker (MvPolynomial.constantCoeff (σ := Fin n) (R := K)) := by
    refine Ideal.span_le.mpr ?_
    rintro _ ⟨i,rfl⟩
    simp
  have mem (p : MvPolynomial (Fin n) K) : p ∈ I ↔ MvPolynomial.constantCoeff p = 0 := by
    refine ⟨fun h => RingHom.mem_ker.mp (zero h),?_⟩
    have tail : p - MvPolynomial.C (MvPolynomial.constantCoeff p) ∈ I := by
      induction p using MvPolynomial.induction_on with
      | C a => simp
      | add p q hp hq =>
        rw [map_add,map_add,add_sub_add_comm]
        exact I.add_mem hp hq
      | mul_X p i _ =>
        simpa using I.mul_mem_left p (vars i)
    intro e
    simpa [e] using tail
  have no : ¬ ∃ g, I = Ideal.span {g} := by
    rintro ⟨g,hg⟩
    let i : Fin n := ⟨0,by omega⟩
    let j : Fin n := ⟨1,by omega⟩
    have ij : i ≠ j := by simp [i,j]
    have cg := (mem g).mp (by rw [hg]; exact Ideal.mem_span_singleton_self _)
    have div (l : Fin n) : g ∣ MvPolynomial.X l :=
      Ideal.mem_span_singleton.mp (hg ▸ vars l)
    obtain ⟨a,ha⟩ := div i
    have gn : g ≠ 0 := by intro e; simp [e] at ha
    have absent (l k : Fin n) (hne : l ≠ k) : g.degreeOf l = 0 := by
      obtain ⟨b,hb⟩ := div k
      have bn : b ≠ 0 := by intro e; simp [e] at hb
      have d := degreeOf_mul_eq (n := l) gn bn
      rw [← hb,degreeOf_X_of_ne hne] at d
      omega
    have empty : g.vars = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro l
      rw [mem_vars_iff_degreeOf_ne_zero,not_not]
      by_cases h : l = i
      · exact h.symm ▸ absent i j ij
      exact absent l i h
    have e := vars_eq_empty_iff_eq_C.mp empty
    change g.coeff 0 = 0 at cg
    rw [cg,map_zero] at e
    exact gn e
  exact ⟨many K n,mem,by rw [MvPolynomial.eval_zero]; exact mem,no,fun h => no (h _)⟩
end Origin

theorem fieldFailure (K : Type*) [Field K] :
    IsPair (fun a : Nonzero K[X] => a.val.natDegree) ∧ IsEuclideanDomain K[X] ∧
    IsDomain K[X][X] ∧ ¬ AllPrincipal K[X][X] ∧ ¬ IsEuclideanDomain K[X][X] := by
  have hd : IsPair (fun a : Nonzero K[X] => a.val.natDegree) := by
    constructor
    · intro a b
      have d := productDegree a.val b.val
      rw [degree_eq_natDegree (mul_ne_zero a.property b.property),degree_eq_natDegree a.property,
        degree_eq_natDegree b.property,← Nat.cast_add] at d
      change a.val.natDegree ≤ (a.val*b.val).natDegree
      rw [show (a.val*b.val).natDegree = _ from WithBot.coe_eq_coe.mp d]
      exact Nat.le_add_right _ _
    intro a b
    refine ⟨b/a.val,b%a.val,(EuclideanDomain.div_add_mod' _ _).symm,?_⟩
    by_cases h : b%a.val = 0
    · exact Or.inl h
    exact Or.inr ⟨h,natDegree_lt_natDegree h (degree_mod_lt _ a.property)⟩
  have no : ¬ AllPrincipal K[X][X] := by
    let e := (MvPolynomial.finSuccEquiv K 1).toRingEquiv.trans
      (Polynomial.mapEquiv (MvPolynomial.uniqueAlgEquiv K (Fin 1)).toRingEquiv)
    intro h
    apply (origin K 2 (by decide)).2.2.2.2
    intro I
    obtain ⟨g,hg⟩ := h (Ideal.comap e.symm.toRingHom I)
    refine ⟨e.symm g,?_⟩
    rw [← Ideal.map_comap_of_surjective e.symm.toRingHom e.symm.surjective I,hg,
      Ideal.map_span,Set.image_singleton]
    rfl
  refine ⟨hd,⟨_,hd⟩,oneVariable K[X],no,?_⟩
  intro eucl
  apply no
  intro I
  obtain ⟨g,hg,_⟩ := (generator _).2 eucl I
  exact ⟨g,hg⟩

end
end Arche.PolyInheritance
