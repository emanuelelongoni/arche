import Arche.Lessons.Rings.PrincipalTests
import Mathlib.Algebra.EuclideanDomain.Int
import Mathlib.Tactic.LinearCombination
import Mathlib.RingTheory.PrincipalIdealDomain
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.RingTheory.EuclideanDomain
import Mathlib.Tactic.Ring

namespace Arche.PrincipalFamilies
open Ideal
variable {R : Type*} [CommRing R] {ι : Type*}

abbrev J (a : R) := Ideal.span ({a} : Set R)
abbrev S (v : ι → R) := Ideal.span (Set.range v)
abbrev T (v : ι → R) := ⨅ i, J (v i)
def G (v : ι → R) (d : R) := (∀ i, d ∣ v i) ∧ ∀ e, (∀ i, e ∣ v i) → e ∣ d
def L (v : ι → R) (m : R) := (∀ i, v i ∣ m) ∧ ∀ e, (∀ i, v i ∣ e) → m ∣ e
def Relative (v : ι → R) := ∀ e, (∀ i, e ∣ v i) → IsUnit e

theorem upper (v : ι → R) (d : R) : S v ≤ J d ↔ ∀ i, d ∣ v i := by
  rw [Ideal.span_le]
  exact ⟨fun h i => Ideal.mem_span_singleton.mp (h ⟨i,rfl⟩),
    by rintro h _ ⟨i,rfl⟩; exact Ideal.mem_span_singleton.mpr (h i)⟩

theorem lower (v : ι → R) (m : R) : m ∈ T v ↔ ∀ i, v i ∣ m := by
  simp only [T,Ideal.mem_iInf,J,Ideal.mem_span_singleton]

variable [IsPrincipalIdealRing R]

theorem gcdTest (v : ι → R) (d : R) : G v d ↔ J d = S v := by
  obtain ⟨g,hg⟩ := Submodule.IsPrincipal.principal (S v)
  have eg : S v = J g := hg
  constructor
  · intro h
    refine le_antisymm ?_ ((upper _ _).mpr h.1)
    rw [eg,Ideal.span_singleton_le_iff_mem,Ideal.mem_span_singleton]
    exact h.2 g ((upper _ _).mp eg.le)
  · intro e
    refine ⟨(upper _ _).mp e.ge,fun a ha => ?_⟩
    exact Ideal.mem_span_singleton.mp ((upper _ _).mpr ha
      (show d ∈ S v from e ▸ Ideal.mem_span_singleton_self d))

theorem lcmTest (v : ι → R) (m : R) :
    (∀ x, x ∈ T v ↔ ∀ i, v i ∣ x) ∧ (L v m ↔ J m = T v) ∧ (∃ x, L v x) ∧
      (T v = ⊥ → ∀ x, L v x ↔ x=0) := by
  have eq (z : R) : L v z ↔ J z = T v := by
    constructor
    · intro h
      exact le_antisymm ((Ideal.span_singleton_le_iff_mem _).mpr ((lower _ _).mpr h.1))
        fun x hx => Ideal.mem_span_singleton.mpr (h.2 x ((lower _ _).mp hx))
    · intro e
      refine ⟨(lower _ _).mp ((Ideal.span_singleton_le_iff_mem _).mp e.le),fun x hx => ?_⟩
      exact Ideal.mem_span_singleton.mp (e.ge ((lower _ _).mpr hx))
  obtain ⟨a,ha⟩ := Submodule.IsPrincipal.principal (T v)
  refine ⟨lower v,eq m,⟨a,(eq _).mpr (Eq.symm ha)⟩,?_⟩
  intro zero x
  rw [eq,zero,Ideal.span_singleton_eq_bot]

theorem extrema (v : ι → R) : (∃ d, G v d) ∧ ∃ m, L v m := by
  obtain ⟨a,ha⟩ := Submodule.IsPrincipal.principal (S v)
  exact ⟨⟨a,(gcdTest _ _).mpr (Eq.symm ha)⟩,(lcmTest v 0).2.2.1⟩

theorem finiteTests [Fintype ι] (v : ι → R) (d m : R) :
    (G v d ↔ J d = ⨆ i, J (v i)) ∧ (⨆ i, J (v i)) = S v ∧ (L v m ↔ J m = T v) ∧
    ∀ x, x ∈ (⨆ i, J (v i)) ↔ ∃ c : ι → R, ∑ i, c i * v i = x := by
  have e : (⨆ i, J (v i)) = S v := by
    apply le_antisymm
    · exact iSup_le fun i => (Ideal.span_singleton_le_iff_mem _).mpr (Ideal.subset_span ⟨i,rfl⟩)
    · apply Ideal.span_le.mpr
      rintro _ ⟨i,rfl⟩
      exact (le_iSup (fun i => J (v i)) i : J (v i) ≤ _) (Ideal.mem_span_singleton_self _)
  refine ⟨by rw [e,gcdTest],e,(lcmTest _ _).2.1,fun x => ?_⟩
  rw [e]; exact Ideal.mem_span_range_iff_exists_fun

theorem bezout [Fintype ι] (v : ι → R) :
    (Relative v ↔ S v = ⊤) ∧ (S v = ⊤ ↔ ∃ c : ι → R, ∑ i, c i * v i = 1) := by
  refine ⟨⟨?_,?_⟩,(Ideal.eq_top_iff_one _).trans Ideal.mem_span_range_iff_exists_fun⟩
  · intro h
    obtain ⟨d,hd⟩ := (extrema v).1
    rw [← (gcdTest _ _).mp hd,Ideal.span_singleton_eq_top]
    exact h d hd.1
  · intro h d hd
    exact Ideal.span_singleton_eq_top.mp (top_unique (h ▸ (upper _ _).mpr hd))

theorem twoIdeals (a b : R) :
    J a ⊔ J b = ⊤ ↔ ∀ e, e ∣ a → e ∣ b → IsUnit e := by
  let v : Bool → R := fun t => if t then a else b
  have e : S v = J a ⊔ J b := by
    rw [← (finiteTests v a b).2.1]
    simp [v,iSup_bool_eq]
  obtain ⟨d,hd⟩ := (extrema v).1
  rw [← e,← (gcdTest _ _).mp hd,Ideal.span_singleton_eq_top]
  have hrel : IsUnit d ↔ Relative v :=
    ⟨fun h x hx => isUnit_of_dvd_one ((hd.2 x hx).trans h.dvd),fun h => h d hd.1⟩
  rw [hrel]
  constructor
  · intro h c ha hb
    exact h c (by intro i; cases i <;> simp [v,ha,hb])
  · intro h c hc
    exact h c (hc true) (hc false)

variable [IsDomain R]

omit [IsPrincipalIdealRing R] in
theorem coefficients {v : ι → R} {d : R} (hd : G v d) (dn : d ≠ 0)
    {κ : Type*} (s : Finset κ) (c : κ → R) (j : κ → ι)
    (e : ∑ i ∈ s, c i * v (j i) = d) : ∀ a, (∀ i ∈ s, a ∣ c i) → IsUnit a := by
  classical
  intro a ha
  have fac : ∀ i, ∃ t, i ∈ s → c i = a*t := by
    intro i
    by_cases h : i ∈ s
    · obtain ⟨t,ht⟩ := ha i h
      exact ⟨t,fun _ => ht⟩
    exact ⟨0,fun h' => (h h').elim⟩
  choose t ht using fac
  have eq : d = a * (∑ i ∈ s, t i * v (j i)) := by
    rw [Finset.mul_sum,← e]
    exact Finset.sum_congr rfl fun i hi => by rw [ht i hi,mul_assoc]
  have div : d ∣ ∑ i ∈ s, t i * v (j i) :=
    Finset.dvd_sum fun i _ => dvd_mul_of_dvd_right (hd.1 _) _
  obtain ⟨y,hy⟩ := div
  apply isUnit_of_dvd_one
  refine ⟨y,mul_left_cancel₀ dn ?_⟩
  calc d * 1 = d := mul_one _
       _ = a * _ := eq
       _ = d * (a*y) := by rw [hy]; ring

theorem primitive [Nonempty ι] {v : ι → R} {d : R} (hd : G v d) :
    ∃ (s : Finset ι) (c : ι → R), s.Nonempty ∧ (∑ i ∈ s, c i * v i = d) ∧
      ∀ a, (∀ i ∈ s, a ∣ c i) → IsUnit a := by
  classical
  by_cases dz : d = 0
  · subst d
    obtain ⟨i⟩ := ‹Nonempty ι›
    refine ⟨{i},fun _ => 1,Finset.singleton_nonempty _,?_,fun a ha =>
      isUnit_of_dvd_one (ha i (by simp))⟩
    simp [zero_dvd_iff.mp (hd.1 i)]
  have dm : d ∈ S v := by rw [← (gcdTest _ _).mp hd]; exact Ideal.mem_span_singleton_self _
  obtain ⟨c,hc⟩ := Finsupp.mem_ideal_span_range_iff_exists_finsupp.mp dm
  have h : ∑ i ∈ c.support, c i * v i = d := hc
  refine ⟨c.support,c,?_,h,coefficients hd dz _ _ id h⟩
  by_contra he
  rw [Finset.not_nonempty_iff_eq_empty.mp he,Finset.sum_empty] at h
  exact dz h.symm

theorem zeroCoefficients : IsDomain ℤ ∧ IsPrincipalIdealRing ℤ ∧ (1:ℤ) ≠ 0 ∧ G (fun _ : Unit => (0:ℤ)) 0 ∧
    (2:ℤ)*0 = 0 ∧ ¬ Relative (fun _ : Unit => (2:ℤ)) := by
  exact ⟨inferInstance,inferInstance,one_ne_zero,⟨fun _ => dvd_zero _,fun _ _ => dvd_zero _⟩,mul_zero _,
    fun h => (fun u => (by decide : ¬ (2:ℤ) ∣ 1) u.dvd : ¬ IsUnit (2:ℤ)) (h 2 (fun _ => dvd_refl _))⟩

theorem primeQuotient (P : Ideal R) [P.IsPrime] :
    IsDomain (R ⧸ P) ∧ IsPrincipalIdealRing (R ⧸ P) ∧
    (P = ⊥ → Nonempty ((R ⧸ P) ≃+* R)) ∧ (P ≠ ⊥ → IsField (R ⧸ P)) := by
  have nz : (1 : R ⧸ P) ≠ 0 := by
    intro h
    have e : Ideal.Quotient.mk P 1 = 0 := (map_one _).trans h
    exact (show P.IsPrime from inferInstance).ne_top ((Ideal.eq_top_iff_one _).mpr
      (Ideal.Quotient.eq_zero_iff_mem.mp e))
  let : Nontrivial (R ⧸ P) := ⟨1,0,nz⟩
  let : NoZeroDivisors (R ⧸ P) := by
    constructor
    intro x y h
    obtain ⟨r,rfl⟩ := Ideal.Quotient.mk_surjective x
    obtain ⟨s,rfl⟩ := Ideal.Quotient.mk_surjective y
    rw [← map_mul,Ideal.Quotient.eq_zero_iff_mem] at h
    rw [Ideal.Quotient.eq_zero_iff_mem,Ideal.Quotient.eq_zero_iff_mem]
    exact (show P.IsPrime from inferInstance).mem_or_mem h
  refine ⟨NoZeroDivisors.to_isDomain _,⟨?_⟩,fun e => ⟨(Ideal.quotEquivOfEq e).trans (RingEquiv.quotientBot R)⟩,?_⟩
  · intro I
    let f := Ideal.Quotient.mk P
    obtain ⟨a,ha⟩ := Submodule.IsPrincipal.principal (I.comap f)
    have h : I.comap f = J a := ha
    have e := Ideal.map_comap_of_surjective f Ideal.Quotient.mk_surjective I
    rw [h,J,Ideal.map_span,Set.image_singleton] at e
    exact ⟨f a,e.symm⟩
  · intro hn
    let : P.IsMaximal := by
      let p := Submodule.IsPrincipal.generator P
      have ep : J p = P := Ideal.span_singleton_generator P
      have hp := (Arche.PrincipalTests.primeTest p).mpr
        ⟨fun h => hn (ep.symm.trans h), by rw [show Arche.PrincipalTests.J p = P from ep]; infer_instance⟩
      have hi := (Arche.PrincipalTests.pid p).mp hp
      obtain ⟨_,nt,hm⟩ := (Arche.PrincipalTests.principalMax p).mp hi
      refine Ideal.isMaximal_def.mpr ⟨fun h => nt (ep.trans h), ?_⟩
      intro K gt
      by_contra ht
      have ek := Ideal.span_singleton_generator K
      have eq := hm _ (ep.le.trans (gt.le.trans ek.ge)) (fun h => ht (ek.symm.trans h))
      exact gt.ne (ep.symm.trans (eq.trans ek))
    let := Ideal.Quotient.field P
    exact Field.toIsField _

open Polynomial in
theorem polynomial {F : Type*} [Field F] (I : Ideal F[X]) (p : F[X]) :
    G (fun x : I => (x : F[X])) p ↔ J p = I := by
  have e : Set.range (fun x : I => (x : F[X])) = (I : Set F[X]) := by ext; simp
  rw [gcdTest,S,e,Ideal.span_eq]

theorem linearSolutions {a b n x₀ y₀ : ℤ} (ha : a ≠ 0) (_hb : b ≠ 0)
    (h : a*x₀ + b*y₀ = n) (x y : ℤ) :
    let g : ℤ := a.gcd b
    a*x+b*y = n ↔ ∃ k : ℤ, x=x₀+k*(b/g) ∧ y=y₀-k*(a/g) := by
  intro g
  let A := a/g
  let B := b/g
  have gn : g ≠ 0 := by
    have hg := Int.gcd_pos_of_ne_zero_left b ha
    dsimp [g]; omega
  have ea : g*A=a := Int.mul_ediv_cancel' (Int.gcd_dvd_left a b)
  have eb : g*B=b := Int.mul_ediv_cancel' (Int.gcd_dvd_right a b)
  have an : A ≠ 0 := fun e => ha (by rw [← ea,e,mul_zero])
  have cop : IsCoprime A B := by
    refine ⟨a.gcdA b,a.gcdB b,mul_left_cancel₀ gn ?_⟩
    rw [mul_one,mul_add,mul_left_comm g _ A,mul_left_comm g _ B,ea,eb,
      mul_comm _ a,mul_comm _ b]
    exact (Int.gcd_eq_gcd_ab a b).symm
  constructor
  · intro hn
    have hom : A*(x₀-x) = B* -(y₀-y) := by
      apply mul_left_cancel₀ gn
      rw [← mul_assoc,← mul_assoc,ea,eb]
      linear_combination h - hn
    have div : A ∣ y₀-y := by
      obtain ⟨u,v,e⟩ := cop
      refine ⟨u*(y₀-y)-v*(x₀-x),?_⟩
      linear_combination v * hom - (y₀-y) * e
    obtain ⟨k,hk⟩ := div
    have hx : x₀-x = -(B*k) := by
      apply mul_left_cancel₀ an
      rw [hom,hk]
      ring
    exact ⟨k,by change x = x₀+k*B; linear_combination -hx,
      by change y = y₀-k*A; linear_combination -hk⟩
  · rintro ⟨k,rfl,rfl⟩
    change a*(x₀+k*B)+b*(y₀-k*A)=n
    rw [← h,← ea,← eb]
    ring

theorem solvable (a b n : ℤ) :
    (∃ x y : ℤ, a*x+b*y = n) ↔ (a.gcd b : ℤ) ∣ n := by
  constructor
  · rintro ⟨x,y,rfl⟩
    exact dvd_add (dvd_mul_of_dvd_left (Int.gcd_dvd_left a b) _)
      (dvd_mul_of_dvd_left (Int.gcd_dvd_right a b) _)
  · rintro ⟨k,rfl⟩
    refine ⟨a.gcdA b*k,a.gcdB b*k,?_⟩
    rw [Int.gcd_eq_gcd_ab]; ring

section Maximal
variable {A : Type*} [CommRing A]

def Counter (M : Ideal A) := ¬ M.IsPrincipal ∧ ∀ I : Ideal A, M < I → I.IsPrincipal

theorem maximalCounter (h : ∃ I : Ideal A, ¬ I.IsPrincipal) : ∃ M : Ideal A, Counter M := by
  classical
  have bound : ∀ c ⊆ Ideal.nonPrincipals A, IsChain (· ≤ ·) c →
      ∃ U ∈ Ideal.nonPrincipals A, ∀ I ∈ c, I ≤ U := by
    intro c hc chain
    by_cases ne : c.Nonempty
    · refine ⟨sSup c,?_,fun _ hi => le_sSup hi⟩
      intro hp
      obtain ⟨x,hx⟩ := hp.principal
      have ex : sSup c = J x := hx
      have xm : x ∈ sSup c := by rw [ex]; exact Ideal.mem_span_singleton_self _
      obtain ⟨I,hi,xi⟩ := (Submodule.mem_sSup_of_directed ne chain.directedOn).mp xm
      have e : I = J x := le_antisymm ((le_sSup hi).trans ex.le)
        ((Ideal.span_singleton_le_iff_mem I).mpr xi)
      exact hc hi ⟨x,e⟩
    · obtain ⟨I,hi⟩ := h
      exact ⟨I,hi,fun K hk => (ne ⟨K,hk⟩).elim⟩
  obtain ⟨M,hm⟩ := zorn_le₀ _ bound
  exact ⟨M,hm.1,fun I hi => by by_contra hn; exact hi.not_ge (hm.2 hn hi.le)⟩

def factorsInto (M : Ideal A) (a : A) : Ideal A where
  carrier := {r | r*a ∈ M}
  zero_mem' := by simp
  add_mem' := by
    intro r s hr hs
    change (r+s)*a ∈ M
    rw [add_mul]
    exact M.add_mem hr hs
  smul_mem' := by
    intro r s hs
    change r*s*a ∈ M
    rw [mul_assoc]
    exact M.mul_mem_left _ hs

theorem larger {M : Ideal A} (hm : Counter M) {a b : A} (ha : a ∉ M) (hb : b ∉ M)
    (hab : a*b ∈ M) :
    M < M ⊔ J a ∧ (M ⊔ J a).IsPrincipal ∧
    (∀ x, x ∈ factorsInto M a ↔ x*a ∈ M) ∧ M < factorsInto M a ∧
    (factorsInto M a).IsPrincipal := by
  have h : M < M ⊔ J a := lt_of_le_not_ge le_sup_left fun e =>
    ha ((Ideal.span_singleton_le_iff_mem _).mp (le_sup_right.trans e))
  have j : M < factorsInto M a := by
    apply lt_of_le_not_ge
    · intro x hx
      exact M.mul_mem_right _ hx
    · intro e
      exact hb (e (show b ∈ factorsInto M a from by change b*a ∈ M; rwa [mul_comm]))
  exact ⟨h,hm.2 _ h,fun _ => Iff.rfl,j,hm.2 _ j⟩

theorem productInside (M : Ideal A) (a u j : A)
    (hu : M ⊔ J a = J u) (hj : factorsInto M a = J j) :
    (M ⊔ J a) * factorsInto M a = J (u*j) ∧ (M ⊔ J a) * factorsInto M a ≤ M := by
  have e : (M ⊔ J a) * factorsInto M a = J (u*j) := by
    rw [hu,hj]
    apply le_antisymm
    · refine Ideal.mul_le.mpr ?_
      intro x hx y hy
      obtain ⟨r,rfl⟩ := Ideal.mem_span_singleton.mp hx
      obtain ⟨s,rfl⟩ := Ideal.mem_span_singleton.mp hy
      exact Ideal.mem_span_singleton.mpr ⟨r*s,by ring⟩
    · exact (Ideal.span_singleton_le_iff_mem _).mpr
        (Ideal.mul_mem_mul (Ideal.mem_span_singleton_self _) (Ideal.mem_span_singleton_self _))
  refine ⟨e,?_⟩
  have hum : u ∈ M ⊔ J a := by rw [hu]; exact Ideal.mem_span_singleton_self _
  obtain ⟨m,hm,y,hy,hu'⟩ := Submodule.mem_sup.mp hum
  obtain ⟨d,rfl⟩ := Ideal.mem_span_singleton.mp hy
  have hja : j*a ∈ M := by
    change j ∈ factorsInto M a
    rw [hj]; exact Ideal.mem_span_singleton_self _
  rw [e]
  intro x hx
  obtain ⟨r,rfl⟩ := Ideal.mem_span_singleton.mp hx
  rw [← hu',show (m+a*d)*j*r = r*j*m + r*d*(j*a) by ring]
  exact M.add_mem (M.mul_mem_left _ hm) (M.mul_mem_left _ hja)

theorem productReverse (M : Ideal A) (a u : A) (hu : M ⊔ J a = J u) :
    M ≤ (M ⊔ J a) * factorsInto M a := by
  have ha : a ∈ M ⊔ J a := (le_sup_right : J a ≤ M ⊔ J a) (Ideal.mem_span_singleton_self _)
  rw [hu] at ha ⊢
  obtain ⟨s,rfl⟩ := Ideal.mem_span_singleton.mp ha
  intro m hm
  obtain ⟨r,hr⟩ := Ideal.mem_span_singleton.mp ((show M ≤ J u by rw [← hu]; exact le_sup_left) hm)
  have hj : r ∈ factorsInto M (u*s) := by
    change r*(u*s) ∈ M
    rw [show r*(u*s) = s*(u*r) by ring,← hr]
    exact M.mul_mem_left _ hm
  rw [hr]
  exact Ideal.mul_mem_mul (Ideal.mem_span_singleton_self _) hj

theorem primeCriterion (hyp : ∀ I : Ideal A, I.IsPrime → I.IsPrincipal) :
    IsPrincipalIdealRing A := by
  classical
  constructor
  intro I
  by_contra hn
  obtain ⟨M,hm⟩ := maximalCounter ⟨I,hn⟩
  have top : M ≠ ⊤ := by
    intro e
    exact hm.1 ⟨1,show M = J 1 by rw [e]; exact (Ideal.span_singleton_eq_top.mpr isUnit_one).symm⟩
  apply hm.1
  apply hyp
  refine ⟨top,?_⟩
  intro a b hab
  by_contra! h
  obtain ⟨_,p,_,_,q⟩ := larger hm h.1 h.2 hab
  obtain ⟨u,hu⟩ := p.principal
  obtain ⟨j,hj⟩ := q.principal
  obtain ⟨e,inside⟩ := productInside M a u j hu hj
  exact hm.1 ⟨u*j,(le_antisymm (productReverse M a u hu) inside).trans e⟩

end Maximal

abbrev PairZ := ℤ × ℤ
def axis (I : Ideal PairZ) (e : PairZ) : Ideal ℤ where
  carrier := {x | ((x,x) : PairZ)*e ∈ I}
  zero_mem' := by change (0:PairZ)*e ∈ I; simp
  add_mem' := by
    intro x y hx hy
    change ((x,x)+(y,y))*e ∈ I
    rw [add_mul]
    exact I.add_mem hx hy
  smul_mem' := by
    intro x y hy
    change ((x,x)*(y,y))*e ∈ I
    rw [mul_assoc]
    exact I.mul_mem_left _ hy

theorem pairGenerator (I : Ideal PairZ) : ∃ n m : ℤ, I = J (n,m) := by
  obtain ⟨n,hn⟩ := Submodule.IsPrincipal.principal (axis I (1,0))
  obtain ⟨m,hm⟩ := Submodule.IsPrincipal.principal (axis I (0,1))
  have e : axis I (1,0) = Ideal.span {n} := hn
  have f : axis I (0,1) = Ideal.span {m} := hm
  have left (x : ℤ) : (x,0) ∈ I ↔ n ∣ x := by
    rw [← Ideal.mem_span_singleton,← e]
    change _ ↔ ((x,x)*(1,0) : PairZ) ∈ I
    simp [Prod.mk_mul_mk]
  have right (y : ℤ) : (0,y) ∈ I ↔ m ∣ y := by
    rw [← Ideal.mem_span_singleton,← f]
    change _ ↔ ((y,y)*(0,1) : PairZ) ∈ I
    simp [Prod.mk_mul_mk]
  refine ⟨n,m,le_antisymm ?_ ((Ideal.span_singleton_le_iff_mem I).mpr ?_)⟩
  · rintro ⟨x,y⟩ h
    obtain ⟨a,ha⟩ := (left x).mp (by simpa [Prod.mk_mul_mk] using I.mul_mem_left (1,0) h)
    obtain ⟨b,hb⟩ := (right y).mp (by simpa [Prod.mk_mul_mk] using I.mul_mem_left (0,1) h)
    exact Ideal.mem_span_singleton.mpr ⟨(a,b),Prod.ext ha hb⟩
  · simpa [Prod.mk_add_mk] using I.add_mem ((left n).mpr (dvd_refl _)) ((right m).mpr (dvd_refl _))

theorem pairRing : (∀ I : Ideal PairZ, ∃ n m : ℤ, I = J (n,m)) ∧
    ((1,0) : PairZ) ≠ 0 ∧ ((0,1) : PairZ) ≠ 0 ∧
    ((1,0) : PairZ)*(0,1) = 0 ∧ ¬ IsDomain PairZ := by
  have a : ((1,0) : PairZ) ≠ 0 := by decide
  have b : ((0,1) : PairZ) ≠ 0 := by decide
  have e : ((1,0) : PairZ)*(0,1) = 0 := by decide
  exact ⟨pairGenerator,a,b,e,fun h => mul_ne_zero a b e⟩

omit [IsDomain R] [IsPrincipalIdealRing R] in
theorem productContradiction (M : Ideal R) (a u j : R)
    (hu : M ⊔ J a = J u) (hj : factorsInto M a = J j) :
    M ≤ (M ⊔ J a) * factorsInto M a ∧ M = (M ⊔ J a) * factorsInto M a ∧
    M = J (u*j) ∧ M.IsPrincipal := by
  obtain ⟨e,inside⟩ := productInside M a u j hu hj
  have rev := productReverse M a u hu
  have eq := le_antisymm rev inside
  exact ⟨rev,eq,eq.trans e,⟨u*j,eq.trans e⟩⟩

theorem allSolutions (a b n : ℤ) (ha : a ≠ 0) (hb : b ≠ 0) :
    let g : ℤ := a.gcd b
    ((∃ x y : ℤ, a*x+b*y = n) ↔ g ∣ n) ∧
    ∀ x₀ y₀, a*x₀ + b*y₀ = n → ∀ x y, a*x+b*y = n ↔
      ∃ k : ℤ, x=x₀+k*(b/g) ∧ y=y₀-k*(a/g) :=
  ⟨solvable a b n,fun _ _ h => linearSolutions ha hb h⟩

omit [IsDomain R] in
theorem existsBounds (v : ι → R) :
    ((∃ d, G v d) ∧ ∃ m, L v m) ∧
    ∀ a b : R, (∃ d, G (fun t : Bool => if t then a else b) d) ∧
      ∃ m, L (fun t : Bool => if t then a else b) m :=
  ⟨extrema v,fun _ _ => extrema _⟩

theorem domainCriterion {A : Type*} [CommRing A] [IsDomain A]
    (h : ∀ I : Ideal A, I.IsPrime → I.IsPrincipal) :
    IsDomain A ∧ IsPrincipalIdealRing A :=
  ⟨inferInstance,primeCriterion h⟩

theorem finish {A : Type*} [CommRing A] [IsDomain A]
    (M : Ideal A) (a u j : A)
    (hu : M ⊔ J a = J u) (hj : factorsInto M a = J j) :
    (M ≤ (M ⊔ J a) * factorsInto M a ∧ M = (M ⊔ J a) * factorsInto M a ∧
     M = J (u*j) ∧ M.IsPrincipal) ∧
    ((∀ I : Ideal A, I.IsPrime → I.IsPrincipal) → IsDomain A ∧ IsPrincipalIdealRing A) :=
  ⟨productContradiction M a u j hu hj,domainCriterion⟩
end Arche.PrincipalFamilies
