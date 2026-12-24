import Mathlib.Tactic.FinCases
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Algebra.Polynomial.Degree.SmallDegree
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Algebra.Polynomial.Eval.Coeff
import Mathlib.Algebra.Field.ZMod
import Mathlib.Basic.Complex.Basic
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! Coset operations, concrete quotient rings and failures of proposed quotient laws. -/
open Polynomial
namespace Arche.QuotientRings
noncomputable section

section
variable {R : Type*} [Ring R] (I : Ideal R) [I.IsTwoSided]
omit [I.IsTwoSided] in
theorem cosets :
    Equivalence (fun a b : R => a-b ∈ I) ∧
    ∀ a x : R, x-a ∈ I ↔ ∃ i ∈ I, x = a+i := by
  constructor
  · exact ⟨fun a => by simp, fun {a b} h => by simpa using I.neg_mem h,
      fun {a b c} h k => by simpa using I.add_mem h k⟩
  intro a x
  constructor
  · exact fun h => ⟨x-a,h,by abel⟩
  · rintro ⟨i,hi,rfl⟩
    simpa using hi


theorem congruence {a b c d : R} (h : a - b ∈ I) (k : c - d ∈ I) :
    (a + c) - (b + d) ∈ I ∧ -a - -b ∈ I ∧ a * c - b * d ∈ I := by
  constructor
  · rw [show a+c-(b+d) = (a-b)+(c-d) by abel]
    exact I.add_mem h k
  constructor
  · rw [show -a - -b = -(a-b) by abel]
    exact I.neg_mem h
  · rw [show a*c-b*d = (a-b)*c+b*(c-d) by noncomm_ring]
    exact I.add_mem (I.mul_mem_right c h) (I.mul_mem_left b k)

open Ideal.Quotient in
theorem classes :
    Equivalence (fun a b : R => a-b ∈ I) ∧
    (∀ a x : R, x-a ∈ I ↔ ∃ i ∈ I, x = a+i) ∧
    (∀ a b c d : R, a-b ∈ I → c-d ∈ I →
      (a+c)-(b+d) ∈ I ∧ -a - -b ∈ I ∧ a*c-b*d ∈ I) ∧
    (∀ a : R, mk I (-a) = -mk I a) ∧
    (∀ a b : R, mk I a = mk I b ↔ a - b ∈ I) ∧
    (∀ a b : R, mk I (a+b) = mk I a + mk I b ∧ mk I (a*b) = mk I a * mk I b) ∧
    mk I 1 = 1 ∧ Function.Surjective (mk I) ∧ RingHom.ker (mk I) = I ∧
    (∀ x y z : R ⧸ I, (x+y)+z = x+(y+z) ∧ x+y = y+x ∧ x+0=x ∧ -x+x=0 ∧
      (x*y)*z=x*(y*z) ∧ x*1=x ∧ 1*x=x ∧ x*(y+z)=x*y+x*z ∧ (x+y)*z=x*z+y*z) := by
  refine ⟨(cosets I).1,(cosets I).2,fun _ _ _ _ h k => congruence I h k,
    fun a => map_neg _ a,fun _ _ => Ideal.Quotient.eq, fun _ _ => ⟨map_add _ _ _, map_mul _ _ _⟩,
    map_one _, mk_surjective, ?_, ?_⟩
  · ext a
    exact eq_zero_iff_mem
  intro x y z
  obtain ⟨a,rfl⟩ := mk_surjective x
  obtain ⟨b,rfl⟩ := mk_surjective y
  obtain ⟨c,rfl⟩ := mk_surjective z
  simp only [← map_one (mk I), ← map_zero (mk I), ← map_add, ← map_mul, ← map_neg,
    add_assoc, add_zero, neg_add_cancel, mul_assoc,
    mul_one, one_mul, mul_add, add_mul, and_self]
  exact ⟨trivial,congrArg (mk I) (add_comm a b),trivial⟩

open Ideal.Quotient in
theorem over (J : Ideal R) [J.IsTwoSided] (h : I ≤ J) :
    ∃ K : Ideal (R ⧸ I), K.IsTwoSided ∧ (K : Set (R ⧸ I)) = mk I '' (J : Set R) ∧
      ∀ a, mk I a ∈ K ↔ a ∈ J := by
  let S := mk I '' (J : Set R)
  have sub : ∀ {x y}, x ∈ S → y ∈ S → x-y ∈ S := by
    rintro _ _ ⟨a,ha,rfl⟩ ⟨b,hb,rfl⟩
    exact ⟨a-b,J.sub_mem ha hb,map_sub _ _ _⟩
  have zero : 0 ∈ S := ⟨0,J.zero_mem,map_zero _⟩
  let K : Ideal (R ⧸ I) := {
    carrier := S
    zero_mem' := zero
    add_mem' := fun {x y} hx hy => by simpa using sub hx (sub zero hy)
    smul_mem' := by
      rintro r _ ⟨a,ha,rfl⟩
      obtain ⟨b,rfl⟩ := mk_surjective r
      exact ⟨b*a,J.mul_mem_left b ha,map_mul _ _ _⟩ }
  refine ⟨K, ?_, rfl, fun a => ⟨?_, fun ha => ⟨a,ha,rfl⟩⟩⟩
  · constructor
    intro x y hx
    obtain ⟨a,ha,rfl⟩ := show x ∈ S from hx
    obtain ⟨b,rfl⟩ := mk_surjective y
    exact ⟨a*b,J.mul_mem_right b ha,map_mul _ _ _⟩
  · rintro ⟨b,hb,e⟩
    simpa using J.add_mem (h (Ideal.Quotient.eq.mp e.symm)) hb
end

theorem identify {R S : Type*} [CommRing R] [CommRing S] (I : Ideal R) (f : R →+* S)
    (ker : ∀ a, f a = 0 ↔ a ∈ I) (surj : Function.Surjective f) :
    ∃ e : R ⧸ I ≃+* S, ∀ a, e (Ideal.Quotient.mk I a) = f a := by
  let g := Ideal.Quotient.lift I f fun a ha => (ker a).mpr ha
  have inj : Function.Injective g := by
    intro x y
    obtain ⟨a,rfl⟩ := Ideal.Quotient.mk_surjective x
    obtain ⟨b,rfl⟩ := Ideal.Quotient.mk_surjective y
    change f a = f b → _
    intro h
    exact Ideal.Quotient.eq.mpr ((ker _).mp (by rw [map_sub,h,sub_self]))
  have onto : Function.Surjective g := by
    intro y
    obtain ⟨a,rfl⟩ := surj y
    exact ⟨Ideal.Quotient.mk I a,rfl⟩
  exact ⟨RingEquiv.ofBijective g ⟨inj,onto⟩,fun _ => rfl⟩

theorem residues (n : ℕ) [NeZero n] :
    ∃ e : ℤ ⧸ Ideal.span {(n : ℤ)} ≃+* ZMod n, ∀ a : ℤ,
      e (Ideal.Quotient.mk _ a) = (a : ZMod n) ∧
      ((e (Ideal.Quotient.mk _ a)).val : ℤ) = a % n := by
  let I := Ideal.span {(n : ℤ)}
  let π := Ideal.Quotient.mk I
  have same (a b : ℤ) : π a = π b ↔ (a : ZMod n) = b := by
    rw [eq_comm (a := π a),Ideal.Quotient.eq,Ideal.mem_span_singleton,
      ZMod.intCast_eq_intCast_iff_dvd_sub]
  let rep (x : ℤ ⧸ I) := (Ideal.Quotient.mk_surjective x).choose
  let g (x : ℤ ⧸ I) : ZMod n := rep x
  have value (a : ℤ) : g (π a) = a :=
    (same _ _).mp (Ideal.Quotient.mk_surjective (π a)).choose_spec
  let σ : ℤ ⧸ I →+* ZMod n := {
    toFun := g
    map_zero' := by rw [← map_zero π,value,Int.cast_zero]
    map_one' := by rw [← map_one π,value,Int.cast_one]
    map_add' := by
      intro x y
      obtain ⟨a,rfl⟩ := Ideal.Quotient.mk_surjective x
      obtain ⟨b,rfl⟩ := Ideal.Quotient.mk_surjective y
      change g (π a + π b) = g (π a) + g (π b)
      rw [← map_add,value,value,value,Int.cast_add]
    map_mul' := by
      intro x y
      obtain ⟨a,rfl⟩ := Ideal.Quotient.mk_surjective x
      obtain ⟨b,rfl⟩ := Ideal.Quotient.mk_surjective y
      change g (π a * π b) = g (π a) * g (π b)
      rw [← map_mul,value,value,value,Int.cast_mul] }
  have bij : Function.Bijective σ := by
    constructor
    · intro x y
      obtain ⟨a,rfl⟩ := Ideal.Quotient.mk_surjective x
      obtain ⟨b,rfl⟩ := Ideal.Quotient.mk_surjective y
      change g (π a) = g (π b) → π a = π b
      rw [value,value,same]
      exact id
    intro r
    refine ⟨π r.val,?_⟩
    change g (π r.val) = r
    rw [value,Int.cast_natCast,ZMod.natCast_zmod_val]
  refine ⟨RingEquiv.ofBijective σ bij, fun a => ⟨value a,?_⟩⟩
  change ((g (π a)).val : ℤ) = a % n
  rw [value,ZMod.val_intCast]

section
variable {R : Type*} [CommRing R] [Nontrivial R]

def linear (u : R × R) := C u.1 * X + C u.2

theorem normal (q : R[X]) (hm : q.Monic) (hd : q.degree = 2) :
    Function.Bijective (fun u : R × R => Ideal.Quotient.mk (Ideal.span {q}) (linear u)) := by
  have small (u : R × R) : (linear u).degree < q.degree := by
    rw [hd]
    apply lt_of_le_of_lt (degree_add_le _ _)
    apply max_lt
    · apply lt_of_le_of_lt (degree_mul_le _ _)
      exact lt_of_le_of_lt (add_le_add_left degree_C_le _) (by rw [degree_X]; norm_num)
    · exact lt_of_le_of_lt degree_C_le (by norm_num)
  constructor
  · intro u v e
    have h := (modByMonic_eq_zero_iff_dvd hm).mpr
      (Ideal.mem_span_singleton.mp (Ideal.Quotient.eq.mp e))
    rw [sub_modByMonic, (modByMonic_eq_self_iff hm).mpr (small u),
      (modByMonic_eq_self_iff hm).mpr (small v), sub_eq_zero] at h
    exact Prod.ext (by simpa [linear,coeff_C_mul_X] using congrArg (fun p : R[X] => p.coeff 1) h)
      (by simpa [linear,coeff_C_mul_X] using congrArg (fun p : R[X] => p.coeff 0) h)
  intro x
  obtain ⟨p,rfl⟩ := Ideal.Quotient.mk_surjective x
  have h : (p %ₘ q).natDegree ≤ 1 := by
    by_cases hz : p %ₘ q = 0
    · simp [hz]
    have d := degree_modByMonic_lt p hm
    rw [hd] at d
    exact Nat.le_of_lt_succ ((natDegree_lt_iff_degree_lt hz).mpr (by simpa using d))
  obtain ⟨a,b,e⟩ := exists_eq_X_add_C_of_natDegree_le_one h
  refine ⟨(a,b),Ideal.Quotient.eq.mpr (Ideal.mem_span_singleton.mpr ?_)⟩
  simpa only [linear,e] using dvd_modByMonic_sub p q

theorem cyclo (R : Type*) [CommRing R] [Nontrivial R] :
    Function.Bijective (fun u : R × R =>
      Ideal.Quotient.mk (Ideal.span {X^2+(X+1)}) (linear u)) := by
  have h : (X + 1 : R[X]).degree < ↑(2 : ℕ) := by
    simpa using (degree_X_add_C (1 : R)).trans_lt (by norm_num : (1 : WithBot ℕ) < ↑(2 : ℕ))
  exact normal _ (monic_X_pow_add h)
    ((degree_add_eq_left_of_degree_lt (by rw [degree_X_pow]; exact h)).trans (by simp))
end

theorem integers : Function.Bijective (fun u : ℤ × ℤ =>
    Ideal.Quotient.mk (Ideal.span {X^2+(X+1)}) (linear u)) := cyclo ℤ

theorem four :
    Function.Bijective (fun u : ZMod 2 × ZMod 2 =>
      Ideal.Quotient.mk (Ideal.span {X^2+(X+1)}) (linear u)) ∧
    ∀ a : ZMod 2, a = 0 ∨ a = 1 := ⟨cyclo _,by decide⟩

theorem complex :
    ∃ e : ℝ[X] ⧸ Ideal.span {X^2+1} ≃+* ℂ, ∀ a b : ℝ,
      e (Ideal.Quotient.mk _ (linear (a,b))) = a * Complex.I + b := by
  let q : ℝ[X] := X^2+1
  let J := Ideal.span {q}
  let π := Ideal.Quotient.mk J
  have rep := normal q (by simpa [q] using (monic_X_pow_add_C (1 : ℝ) (by decide : 2 ≠ 0)))
    (by unfold q; rw [degree_add_eq_left_of_degree_lt,degree_X_pow]; simp; simp)
  have reduced (a b c d : ℝ) :
      π (linear (a,b)) * π (linear (c,d)) = π (linear (a*d+b*c,b*d-a*c)) := by
    rw [← map_mul]
    apply Ideal.Quotient.eq.mpr
    apply Ideal.mem_span_singleton.mpr
    exact ⟨C a * C c,by simp only [linear,q,map_add,map_sub,map_mul]; ring⟩
  let g : ℂ →+* ℝ[X] ⧸ J := {
    toFun := fun z => π (linear (z.im,z.re))
    map_zero' := by simp [linear]
    map_one' := by simp [linear]
    map_add' := by
      intro z w
      rw [← map_add]
      apply congrArg π
      simp only [linear,Complex.add_im,Complex.add_re,map_add]
      ring
    map_mul' := by
      intro z w
      rw [reduced,Complex.mul_re,Complex.mul_im,add_comm]
  }
  have bij : Function.Bijective g := by
    constructor
    · intro z w h
      have e : (z.im,z.re) = (w.im,w.re) := rep.1 h
      exact Complex.ext (congrArg Prod.snd e) (congrArg Prod.fst e)
    · intro y
      obtain ⟨⟨a,b⟩,e⟩ := rep.2 y
      exact ⟨⟨b,a⟩,e⟩
  refine ⟨(RingEquiv.ofBijective g bij).symm,fun a b => ?_⟩
  apply (RingEquiv.ofBijective g bij).injective
  rw [RingEquiv.apply_symm_apply]
  change π (linear (a,b)) = π (linear ((a * Complex.I + b).im,(a * Complex.I + b).re))
  simp

-- The relation in each strictly positive degree is independent of the constant.
theorem positiveTerm (k : ℕ) (q r : ℤ) (n : ℕ) :
    Ideal.Quotient.mk (Ideal.span {C (k : ℤ)*X}) (C (k*q+r)*X^(n+1)) =
    Ideal.Quotient.mk (Ideal.span {C (k : ℤ)*X}) (C r*X^(n+1)) := by
  refine Ideal.Quotient.eq.mpr (Ideal.mem_span_singleton.mpr ⟨C q*X^n,?_⟩)
  rw [map_add,map_mul,pow_succ]
  ring

def pair (k : ℕ) : ℤ[X] →+* ℤ × (ZMod k)[X] :=
  constantCoeff.prod (mapRingHom (Int.castRingHom (ZMod k)))

theorem pairs (k : ℕ) [NeZero k] :
    (∀ c f, (c,f) ∈ (pair k).range ↔ f.coeff 0 = (c : ZMod k)) ∧
    ∃ e : ℤ[X] ⧸ Ideal.span {C (k : ℤ)*X} ≃+* (pair k).range, ∀ p,
      ↑(e (Ideal.Quotient.mk _ p)) = pair k p := by
  let φ := Int.castRingHom (ZMod k)
  constructor
  · intro c f
    constructor
    · rintro ⟨p,h⟩
      change (p.coeff 0,p.map φ) = (c,f) at h
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj h
      exact coeff_map φ 0
    intro h
    obtain ⟨p,rfl⟩ := Polynomial.map_surjective φ ZMod.intCast_surjective f
    refine ⟨p - C (p.coeff 0) + C c, ?_⟩
    change (constantCoeff _,Polynomial.map φ _) = _
    rw [coeff_map] at h
    simp only [map_sub,map_add,constantCoeff_apply,Polynomial.map_sub,Polynomial.map_add,map_C,h]
    simp
  have ker : ∀ p, (pair k).rangeRestrict p = 0 ↔
      p ∈ Ideal.span {C (k : ℤ)*X} := by
    intro p
    rw [Ideal.mem_span_singleton,Subtype.ext_iff]
    change (p.coeff 0,p.map φ) = (0,0) ↔ _
    rw [Prod.mk.injEq]
    constructor
    · rintro ⟨hc,hm⟩
      obtain ⟨t,rfl⟩ := X_dvd_iff.mpr hc
      rw [Polynomial.map_mul,map_X] at hm
      have ht : t.map φ = 0 := by
        ext n
        simpa using congrArg (fun p : (ZMod k)[X] => p.coeff (n+1)) hm
      have hd : C (k : ℤ) ∣ t := by
        apply (C_dvd_iff_dvd_coeff _ _).mpr
        intro n
        apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
        change φ _ = 0
        rw [← coeff_map, ht,coeff_zero]
      obtain ⟨s,rfl⟩ := hd
      exact ⟨s,by ring⟩
    · rintro ⟨s,rfl⟩
      constructor
      · exact X_dvd_iff.mp ⟨C (k : ℤ)*s,by ring⟩
      · simp [φ]
  obtain ⟨e,he⟩ := identify _ _ ker (pair k).rangeRestrict_surjective
  exact ⟨e,fun p => congrArg Subtype.val (he p)⟩

theorem constantSurvives (k : ℕ) [NeZero k] :
    Ideal.Quotient.mk (Ideal.span {C (k : ℤ)*X}) (C (k : ℤ)) ≠ 0 ∧
    (C (k : ℤ)).map (Int.castRingHom (ZMod k)) = 0 := by
  constructor
  · intro h
    obtain ⟨p,hp⟩ := Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp h)
    have hc := congrArg (constantCoeff : ℤ[X] →+* ℤ) hp
    simp [NeZero.ne k] at hc
  simp

theorem kOne :
    ∃ e : ℤ[X] ⧸ Ideal.span {C (1 : ℤ)*X} ≃+* ℤ, ∀ p,
      e (Ideal.Quotient.mk _ p) = constantCoeff p := by
  apply identify (Ideal.span {C (1 : ℤ)*X}) (constantCoeff : ℤ[X] →+* ℤ)
  · intro p
    rw [Ideal.mem_span_singleton,map_one,one_mul,X_dvd_iff]
    rfl
  exact fun n => ⟨C n,by simp⟩

def Rep (x : ℚ) (a : ZMod 2) : Prop :=
  ∃ m d : ℤ, Odd d ∧ x*d = m ∧ (m : ZMod 2) = a

theorem unique {x : ℚ} {a b} (ha : Rep x a) (hb : Rep x b) : a = b := by
  obtain ⟨m,d,hd,hm,rfl⟩ := ha
  obtain ⟨n,e,he,hn,rfl⟩ := hb
  have eq : m * e = n * d := by
    have q : (m : ℚ) * e = n * (d : ℚ) := by rw [← hm,← hn]; ring
    exact_mod_cast q
  have h := congrArg (fun z : ℤ => (z : ZMod 2)) eq
  simpa only [Int.cast_mul,ZMod.intCast_eq_one_iff_odd.mpr hd,
    ZMod.intCast_eq_one_iff_odd.mpr he,mul_one] using h

theorem repInt (n : ℤ) : Rep n n :=
  ⟨n,1,odd_one,by simp,rfl⟩

theorem repAdd {x y : ℚ} {a b} (ha : Rep x a) (hb : Rep y b) : Rep (x+y) (a+b) := by
  obtain ⟨m,d,hd,hm,rfl⟩ := ha
  obtain ⟨n,e,he,hn,rfl⟩ := hb
  refine ⟨m*e+n*d,d*e,hd.mul he,?_,?_⟩
  · push_cast
    rw [← hm,← hn]
    ring
  simp [ZMod.intCast_eq_one_iff_odd.mpr hd,ZMod.intCast_eq_one_iff_odd.mpr he]

theorem repMul {x y : ℚ} {a b} (ha : Rep x a) (hb : Rep y b) : Rep (x*y) (a*b) := by
  obtain ⟨m,d,hd,hm,rfl⟩ := ha
  obtain ⟨n,e,he,hn,rfl⟩ := hb
  refine ⟨m*n,d*e,hd.mul he,?_,Int.cast_mul _ _⟩
  push_cast
  rw [← hm,← hn]
  ring

def oddDen : Subring ℚ where
  carrier := {x | ∃ a, Rep x a}
  one_mem' := ⟨1,by simpa using repInt 1⟩
  zero_mem' := ⟨0,by simpa using repInt 0⟩
  add_mem' := by rintro x y ⟨a,h⟩ ⟨b,k⟩; exact ⟨_,repAdd h k⟩
  mul_mem' := by rintro x y ⟨a,h⟩ ⟨b,k⟩; exact ⟨_,repMul h k⟩
  neg_mem' := by
    rintro x ⟨_,m,d,hd,hm,_⟩
    exact ⟨_, -m,d,hd,by rw [neg_mul,hm,Int.cast_neg],rfl⟩

theorem reprExists (x : oddDen) : ∃ a, Rep x a := x.property

def parity : oddDen →+* ZMod 2 where
  toFun x := (reprExists x).choose
  map_zero' := unique (reprExists 0).choose_spec (by simpa using repInt 0)
  map_one' := unique (reprExists 1).choose_spec (by simpa using repInt 1)
  map_add' x y := unique (reprExists _).choose_spec
    (repAdd (reprExists x).choose_spec (reprExists y).choose_spec)
  map_mul' x y := unique (reprExists _).choose_spec
    (repMul (reprExists x).choose_spec (reprExists y).choose_spec)

def evenNum (x : ℚ) := ∃ m d : ℤ, Odd d ∧ x*d = m ∧ Even m

theorem fractions :
    (∀ x : ℚ, x ∈ oddDen ↔ ∃ m d : ℤ, Odd d ∧ x*d = m) ∧
    (∀ x : oddDen, x ∈ RingHom.ker parity ↔ evenNum x) ∧
    ∃ e : oddDen ⧸ RingHom.ker parity ≃+* ZMod 2,
      ∀ x : oddDen, ∀ a, Rep x a → e (Ideal.Quotient.mk _ x) = a := by
  refine ⟨fun x => ⟨?_,?_⟩,fun x => ⟨?_,?_⟩,?_⟩
  · rintro ⟨_,m,d,h,e,_⟩
    exact ⟨m,d,h,e⟩
  · rintro ⟨m,d,h,e⟩
    exact ⟨_,m,d,h,e,rfl⟩
  · intro h
    have e : Rep x (parity x) := (reprExists x).choose_spec
    rw [show parity x = 0 from h] at e
    obtain ⟨m,d,h',f,g⟩ := e
    exact ⟨m,d,h',f,ZMod.intCast_eq_zero_iff_even.mp g⟩
  · rintro ⟨m,d,h,e,he⟩
    exact unique (reprExists x).choose_spec ⟨m,d,h,e,ZMod.intCast_eq_zero_iff_even.mpr he⟩
  · obtain ⟨e,he⟩ := identify (RingHom.ker parity) parity (fun _ => Iff.rfl)
      (by
        intro a
        rcases four.2 a with rfl | rfl
        · exact ⟨0,map_zero _⟩
        · exact ⟨1,map_one _⟩)
    exact ⟨e,fun x _ h => (he x).trans (unique (reprExists x).choose_spec h)⟩

theorem notRationalIdeal : evenNum 2 ∧ ¬evenNum ((1/2)*2) := by
  refine ⟨⟨2,1,odd_one,by norm_num,by decide⟩,?_⟩
  norm_num
  rintro ⟨m,d,hd,h,hm⟩
  have e : d = m := by simpa using h
  exact (Int.not_even_iff_odd.mpr hd) (e.symm ▸ hm)

theorem noIso (k : ℕ) [NeZero k] :
    ¬Nonempty (ℤ[X] ⧸ Ideal.span {C (k : ℤ)*X} ≃+* (ZMod k)[X]) := by
  rintro ⟨e⟩
  apply (constantSurvives k).1
  apply e.injective
  simp


abbrev Mat := Matrix (Fin 2) (Fin 2) ℤ

def column : Ideal Mat where
  carrier := {A | ∀ i, A i 0 = 0}
  zero_mem' := fun _ => rfl
  add_mem' := by
    intro x y hx hy i
    rw [Matrix.add_apply,hx i,hy i,zero_add]
  smul_mem' := by
    intro x y hy i
    change (x * y) i 0 = 0
    simp [Matrix.mul_apply,show ∀ j, y j 0 = 0 from hy]

theorem columnFailure :
    let Q : Mat := !![0,0;0,1]
    let N : Mat := !![0,0;1,0]
    Q - 0 ∈ column ∧ Q * N - 0 * N ∉ column := by
  dsimp
  rw [zero_mul,sub_zero,sub_zero]
  constructor
  · intro i
    fin_cases i <;> rfl
  intro h
  have bad : ((!![0,0;0,1] : Mat) * (!![0,0;1,0] : Mat)) 1 0 = 0 := h 1
  norm_num [Matrix.mul_apply,Fin.sum_univ_two] at bad

end
end Arche.QuotientRings
