import Arche.Lessons.Rings.FractionContent
import Arche.Lessons.Rings.PrimitiveProducts
import Mathlib.Algebra.Polynomial.Lifts
import Mathlib.RingTheory.Localization.NumDen
import Mathlib.RingTheory.Polynomial.GaussLemma
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import Mathlib.RingTheory.Polynomial.Content
import Mathlib.RingTheory.Int.Basic
import Mathlib.Algebra.EuclideanDomain.Int
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Ring

namespace Arche.GaussTransfer
open UniqueFactorizationMonoid Polynomial
variable {R K : Type*} [CommRing R] [IsDomain R] [Field K] [Algebra R K] [IsFractionRing R K]
local notation "j" => algebraMap R K

/-- The properties used in the transfer proofs, instantiated by supplied below. The last condition is constant divisibility. -/
structure ContentData (R K : Type*) [CommRing R] [Field K] [Algebra R K] where
  c : K[X] → Set K
  existsC : ∀ f, (c f).Nonempty
  zero : c 0 = {0}
  extract : ∀ f, f ≠ 0 → ∀ a, a ∈ c f ↔
    ∃ g : R[X], f = C a * g.map (algebraMap R K) ∧ g.IsPrimitive
  units : ∀ f a, a ∈ c f → ∀ b, b ∈ c f ↔ ∃ u : Rˣ, b = a * algebraMap R K u
  membership : ∀ f, (∀ i, ∃ a : R, algebraMap R K a = f.coeff i) ↔
    ∀ a ∈ c f, ∃ r : R, algebraMap R K r = a
  primitive : ∀ f : R[X], 1 ∈ c (f.map (algebraMap R K)) ↔ f.IsPrimitive
  divides : ∀ r : R, ∀ f : R[X], C r ∣ f ↔
    ∀ a ∈ c (f.map (algebraMap R K)), ∃ b : R, a = algebraMap R K r * algebraMap R K b

variable [UniqueFactorizationMonoid R]
variable (D : ContentData R K)

open Arche.PrimitiveProducts in
omit [IsFractionRing R K] in
theorem multiplicative (f g : K[X]) :
    D.c (f*g) = {z | ∃ a ∈ D.c f, ∃ b ∈ D.c g, z = a*b} := by
  ext z
  change z ∈ D.c (f*g) ↔ ∃ a ∈ D.c f, ∃ b ∈ D.c g, z = a*b
  obtain ⟨a,ha⟩ := D.existsC f
  obtain ⟨b,hb⟩ := D.existsC g
  by_cases hf : f = 0
  · subst f
    simp [D.zero,Set.nonempty_def.mp (D.existsC g)]
  by_cases hg : g = 0
  · subst g
    simp [D.zero]
    exact fun _ => ⟨a,ha⟩
  have combine (u : K) (hu : u ∈ D.c f) (w : K) (hw : w ∈ D.c g) :
      u*w ∈ D.c (f*g) := by
    obtain ⟨p,hp,ip⟩ := (D.extract f hf u).mp hu
    obtain ⟨q,hq,iq⟩ := (D.extract g hg w).mp hw
    apply (D.extract _ (mul_ne_zero hf hg) _).mpr
    refine ⟨p*q,?_,primitive_iff_isPrimitive.mp (gauss_ufd R p q
      (primitive_iff_isPrimitive.mpr ip) (primitive_iff_isPrimitive.mpr iq))⟩
    rw [hp,hq,Polynomial.map_mul,map_mul]
    ring
  constructor
  · intro h
    obtain ⟨u,hu⟩ := (D.units _ _ (combine a ha b hb) z).mp h
    exact ⟨a,ha,b*j u,(D.units _ _ hb _).mpr ⟨u,rfl⟩,hu.trans (mul_assoc _ _ _)⟩
  · rintro ⟨u,hu,w,hw,rfl⟩
    exact combine u hu w hw

omit [UniqueFactorizationMonoid R] [IsDomain R] [IsFractionRing R K] in
theorem coefficients (f : R[X]) (a : K) (h : a ∈ D.c (f.map j)) : ∃ r : R, j r = a :=
  (D.membership _).mp (fun i => ⟨f.coeff i,(Polynomial.coeff_map _ _).symm⟩) a h

omit [IsFractionRing R K] in
include D in
theorem descent {f g : R[X]} {h : K[X]} (hg : g.IsPrimitive) (he : f.map j = g.map j * h) :
    ∃ q : R[X], q.map j = h := by
  apply (mem_lifts h).mp
  apply (lifts_iff_coeff_lifts h).mpr
  apply (D.membership h).mpr
  intro b hb
  apply coefficients D f
  rw [he,multiplicative D]
  exact ⟨1,(D.primitive g).mpr hg,b,hb,(one_mul b).symm⟩

theorem shift {f : R[X]} {g h : K[X]} (hf : f ≠ 0) (he : f.map j = g*h)
    {a : K} (ha : a ∈ D.c g) :
    ∃ p q : R[X], f = p*q ∧ p.IsPrimitive ∧ g = C a * p.map j ∧
      q.map j = C a * h ∧ p.natDegree = g.natDegree ∧ q.natDegree = h.natDegree := by
  have inj := IsFractionRing.injective R K
  have nz : g*h ≠ 0 := by
    rw [← he]
    exact fun h0 => hf (Polynomial.map_injective j inj (h0.trans (Polynomial.map_zero j).symm))
  obtain ⟨p,hp,ip⟩ := (D.extract g (left_ne_zero_of_mul nz) _).mp ha
  have hn : a ≠ 0 := by
    rintro rfl
    simp [hp] at nz
  have split : f.map j = p.map j * (C a * h) := by rw [he,hp]; ring
  obtain ⟨q,hq⟩ := descent D ip split
  refine ⟨p,q,Polynomial.map_injective j inj ?_,ip,hp,hq,?_,?_⟩
  · rw [Polynomial.map_mul,hq,split]
  · rw [hp,natDegree_C_mul hn,natDegree_map_eq_of_injective inj]
  · rw [← natDegree_map_eq_of_injective inj q,hq,natDegree_C_mul hn]

def SmallSplit {A : Type*} [Ring A] (p : A[X]) : Prop :=
  ∃ g h : A[X], p = g*h ∧ g.natDegree < p.natDegree ∧ h.natDegree < p.natDegree

omit [UniqueFactorizationMonoid R] in
theorem smaller {f g h : R[X]} (hd : 0 < f.natDegree) (e : f = g*h) :
    (g.natDegree < f.natDegree ∧ h.natDegree < f.natDegree) ↔
      (0 < g.natDegree ∧ 0 < h.natDegree) := by
  have hn := natDegree_pos_iff_degree_pos.mp hd
  have nz : g*h ≠ 0 := e ▸ ne_zero_of_degree_gt hn
  have eq := congrArg natDegree e
  rw [natDegree_mul (left_ne_zero_of_mul nz) (right_ne_zero_of_mul nz)] at eq
  omega

omit [UniqueFactorizationMonoid R] in
theorem baseIff {f : R[X]} (hd : 0 < f.natDegree) :
    Irreducible f ↔ f.IsPrimitive ∧ ¬ SmallSplit f := by
  constructor
  · intro hi
    constructor
    · intro r hr
      obtain ⟨g,hg⟩ := hr
      rcases hi.isUnit_or_isUnit hg with hu|hu
      · exact isUnit_C.mp hu
      obtain ⟨s,_,rfl⟩ := Polynomial.isUnit_iff.mp hu
      rw [hg,← map_mul,natDegree_C] at hd
      omega
    · rintro ⟨g,h,e,dg,dh⟩
      have ⟨p,q⟩ := (smaller hd e).mp ⟨dg,dh⟩
      rcases hi.isUnit_or_isUnit e with hu|hu
      · rw [natDegree_eq_zero_of_isUnit hu] at p
        omega
      · rw [natDegree_eq_zero_of_isUnit hu] at q
        omega
  · rintro ⟨hp,hs⟩
    refine ⟨fun h => (Nat.ne_of_gt hd) (natDegree_eq_zero_of_isUnit h),?_⟩
    intro g h e
    by_cases dg : g.natDegree = 0
    · left
      rw [eq_C_of_natDegree_eq_zero dg] at e ⊢
      exact isUnit_C.mpr (hp _ ⟨_,e⟩)
    by_cases dh : h.natDegree = 0
    · right
      rw [eq_C_of_natDegree_eq_zero dh] at e ⊢
      exact isUnit_C.mpr (hp _ ⟨_,e.trans (mul_comm _ _)⟩)
    exact (hs ⟨g,h,e,(smaller hd e).mpr ⟨Nat.pos_of_ne_zero dg,Nat.pos_of_ne_zero dh⟩⟩).elim

theorem fieldIff {f : K[X]} (hd : 0 < f.natDegree) :
    Irreducible f ↔ ¬ SmallSplit f := by
  rw [baseIff hd,Polynomial.isPrimitive_iff_ne_zero,and_iff_right (ne_zero_of_natDegree_gt hd)]

include D in
theorem fractionIff {f : R[X]} (hd : 0 < f.natDegree) :
    Irreducible (f.map j) ↔ ¬ SmallSplit f := by
  have inj := IsFractionRing.injective R K
  rw [fieldIff (by rwa [natDegree_map_eq_of_injective inj] : 0 < (f.map j).natDegree)]
  apply not_congr
  constructor
  · rintro ⟨g,h,he,dg,dh⟩
    obtain ⟨a,ha⟩ := D.existsC g
    obtain ⟨p,q,e,_,_,_,dp,dq⟩ := shift D (ne_zero_of_natDegree_gt hd) he ha
    rw [natDegree_map_eq_of_injective inj] at dg dh
    exact ⟨p,q,e,dp.trans_lt dg,dq.trans_lt dh⟩
  · rintro ⟨g,h,he,dg,dh⟩
    refine ⟨g.map j,h.map j,by rw [he,Polynomial.map_mul],?_,?_⟩
    · rwa [natDegree_map_eq_of_injective inj,natDegree_map_eq_of_injective inj]
    · rwa [natDegree_map_eq_of_injective inj,natDegree_map_eq_of_injective inj]

include D in
theorem criterion {f : R[X]} (hd : 0 < f.natDegree) :
    Irreducible f ↔ f.IsPrimitive ∧ Irreducible (f.map j) := by
  rw [baseIff hd,fractionIff D hd]

theorem integer (d : ContentData ℤ ℚ) (f : ℤ[X]) (hd : 0 < f.natDegree) (hp : f.IsPrimitive) :
    Irreducible f ↔ Irreducible (f.map (algebraMap ℤ ℚ)) := by
  rw [criterion d hd,and_iff_right hp]

omit [UniqueFactorizationMonoid R] in
theorem primeConstant {r : R} (h : Prime r) :
    Prime (C r) ∧ Irreducible (C r) ∧ IsUnit ((C r).map j) ∧ ¬ Irreducible ((C r).map j) := by
  have hu : IsUnit ((C r).map j) := by
    rw [map_C,isUnit_C,isUnit_iff_ne_zero]
    exact fun e => h.ne_zero (IsFractionRing.injective R K (e.trans (map_zero j).symm))
  exact ⟨prime_C_iff.mpr h,(prime_C_iff.mpr h).irreducible,hu,fun hi => hi.not_isUnit hu⟩

def Factors (f : R[X]) : Prop :=
  ∃ s : Multiset R[X], (∀ p ∈ s, Irreducible p) ∧ Associated s.prod f

omit [UniqueFactorizationMonoid R] [IsDomain R] in
theorem combine {f g : R[X]} (x : Factors f) (y : Factors g) : Factors (f*g) := by
  obtain ⟨s,hs,es⟩ := x
  obtain ⟨t,ht,et⟩ := y
  refine ⟨s+t,fun p h => ?_,by rw [Multiset.prod_add]; obtain ⟨u,hu⟩ := es; obtain ⟨w,hw⟩ := et; exact ⟨u*w,by rw [← hu,← hw,Units.val_mul]; ring⟩⟩
  exact (Multiset.mem_add.mp h).elim (hs p) (ht p)

theorem constants {a : R} (ha : a ≠ 0) : Factors (C a) := by
  obtain ⟨s,hs,es⟩ := exists_prime_factors a ha
  refine ⟨s.map (C : R →+* R[X]),?_,?_⟩
  · intro p hp
    obtain ⟨x,hx,rfl⟩ := Multiset.mem_map.mp hp
    exact (prime_C_iff.mpr (hs x hx)).irreducible
  · rw [← map_multiset_prod]
    exact es.map C.toMonoidHom

include D in
theorem factorization (f : R[X]) (hf : f ≠ 0) : Factors f := by
  induction hdeg : f.natDegree using Nat.strong_induction_on generalizing f with
  | ind n ih =>
    by_cases hn : f.natDegree = 0
    · have h := eq_C_of_natDegree_eq_zero hn
      rw [h] at hf ⊢
      exact constants (C_ne_zero.mp hf)
    have inj := IsFractionRing.injective R K
    have nz : f.map j ≠ 0 :=
      fun h => hf (Polynomial.map_injective j inj (h.trans (Polynomial.map_zero j).symm))
    obtain ⟨a,ha⟩ := D.existsC (f.map j)
    obtain ⟨r,rfl⟩ := coefficients D f a ha
    obtain ⟨p,hp,ip⟩ := (D.extract _ nz _).mp ha
    have e : f = C r * p := Polynomial.map_injective j inj
      (by rw [Polynomial.map_mul,map_C,hp])
    have hr : r ≠ 0 := by
      intro h
      rw [h,map_zero,zero_mul] at e
      exact hf e
    have d : p.natDegree = n := by rw [← hdeg,e,natDegree_C_mul hr]
    rw [e]
    apply combine (constants hr)
    by_cases h : Irreducible p
    · exact ⟨{p},by simpa,by simp⟩
    have pos : 0 < p.natDegree := by omega
    obtain ⟨a,b,eq,h1,h2⟩ := not_not.mp fun hp => h ((baseIff pos).mpr ⟨ip,hp⟩)
    rw [eq]
    exact combine (ih _ (h1.trans_eq d) a (left_ne_zero_of_mul (eq ▸ ip.ne_zero)) rfl)
      (ih _ (h2.trans_eq d) b (right_ne_zero_of_mul (eq ▸ ip.ne_zero)) rfl)

include D in
theorem constantPrime {r : R} (hi : Irreducible (C r)) : Prime (C r) := by
  have ir : Irreducible r := by
    refine ⟨fun h => hi.not_isUnit (isUnit_C.mpr h),?_⟩
    intro a b e
    exact (hi.isUnit_or_isUnit (show C r = C a * C b by rw [e,map_mul])).imp
      isUnit_C.mp isUnit_C.mp
  refine ⟨hi.ne_zero,hi.not_isUnit,?_⟩
  intro f g hd
  rw [D.divides] at hd ⊢
  rw [D.divides]
  rw [Polynomial.map_mul,multiplicative D] at hd
  by_cases h : ∀ a ∈ D.c (f.map j), ∃ b : R, a = j r * j b
  · exact Or.inl h
  right
  push Not at h
  obtain ⟨a,ha,neg⟩ := h
  intro b hb
  obtain ⟨x,rfl⟩ := coefficients D f _ ha
  obtain ⟨y,rfl⟩ := coefficients D g _ hb
  obtain ⟨w,hw⟩ := hd _ ⟨_,ha,_,hb,rfl⟩
  have div : r ∣ x*y := ⟨w,IsFractionRing.injective R K (by rw [map_mul,map_mul,hw])⟩
  rcases ir.prime.dvd_or_dvd div with ⟨t,e⟩|⟨t,e⟩
  · exact (neg t (by rw [e,map_mul])).elim
  · exact ⟨t,by rw [e,map_mul]⟩

include D in
theorem allPrime {p : R[X]} (hi : Irreducible p) : Prime p := by
  by_cases d : p.natDegree = 0
  · rw [eq_C_of_natDegree_eq_zero d] at hi ⊢
    exact constantPrime D hi
  obtain ⟨hp,hir⟩ := (criterion D (Nat.pos_of_ne_zero d)).mp hi
  have lift (f : R[X]) (h : p.map j ∣ f.map j) : p ∣ f := by
    obtain ⟨u,hu⟩ := h
    obtain ⟨a,rfl⟩ := descent D hp hu
    exact ⟨a,Polynomial.map_injective j (IsFractionRing.injective R K)
      (by rw [Polynomial.map_mul,hu])⟩
  refine ⟨hi.ne_zero,hi.not_isUnit,?_⟩
  intro f g hd
  have h := Polynomial.map_dvd j hd
  rw [Polynomial.map_mul] at h
  exact (hir.prime.dvd_or_dvd h).imp (lift f) (lift g)

include D in
theorem inheritance : UniqueFactorizationMonoid R[X] := by
  apply UniqueFactorizationMonoid.of_exists_prime_factors
  intro f hf
  obtain ⟨s,hs,he⟩ := factorization D f hf
  exact ⟨s,fun p hp => allPrime D (hs p hp),he⟩

include D in
theorem lowest {f g p q : R[X]} (_hg : g ≠ 0) (_hq : q ≠ 0)
    (hfg : IsRelPrime f g) (hpq : IsRelPrime p q) (e : f*q = g*p) :
    Associated f p ∧ Associated g q := by
  let _ : UniqueFactorizationMonoid R[X] := inheritance D
  have fp : f ∣ p := hfg.dvd_of_dvd_mul_left (by rw [← e]; exact dvd_mul_right _ _)
  have pf : p ∣ f := hpq.dvd_of_dvd_mul_right (by rw [e]; exact dvd_mul_left _ _)
  have gq : g ∣ q := hfg.symm.dvd_of_dvd_mul_left (by rw [e]; exact dvd_mul_right _ _)
  have qg : q ∣ g := hpq.symm.dvd_of_dvd_mul_right (by rw [← e]; exact dvd_mul_left _ _)
  exact ⟨associated_of_dvd_dvd fp pf,associated_of_dvd_dvd gq qg⟩

theorem weak :
    UniqueFactorizationMonoid ℤ ∧
    let f := C (2 : ℤ) * X
    let g := C (2 : ℤ)
    let p : ℤ[X] := X
    let q : ℤ[X] := 1
    g ≠ 0 ∧ q ≠ 0 ∧ f*q = g*p ∧
    (∀ d : ℤ[X], d ∣ f → d ∣ g → d.natDegree = 0) ∧
    (∀ d : ℤ[X], d ∣ p → d ∣ q → d.natDegree = 0) ∧
    ¬ Associated f p ∧ ¬ Associated g q := by
  refine ⟨inferInstance,?_⟩
  intro f g p q
  have ng : g ≠ 0 := C_ne_zero.mpr (by decide)
  have nq : q ≠ 0 := one_ne_zero
  have nu : ¬ IsUnit g := by rw [show g = C (2 : ℤ) from rfl,isUnit_C,Int.isUnit_iff]; decide
  refine ⟨ng,nq,mul_one _,?_,?_,?_,?_⟩
  · intro d _ hd
    exact Nat.eq_zero_of_le_zero ((natDegree_le_of_dvd hd ng).trans_eq (natDegree_C _))
  · intro d _ hd
    exact natDegree_eq_zero_of_isUnit (isUnit_of_dvd_one hd)
  · intro h
    obtain ⟨a,ha⟩ := dvd_trans (show C (2 : ℤ) ∣ f from dvd_mul_right _ _) h.dvd
    have he := congrArg (fun r : ℤ[X] => r.coeff 1) ha
    change (X : ℤ[X]).coeff 1 = _ at he
    rw [coeff_X_one,coeff_C_mul] at he
    omega
  · intro h
    exact nu (isUnit_of_dvd_one h.dvd)

noncomputable def line (n : ℤ) := X + C n

theorem primitiveLine (n : ℤ) : (line n).IsPrimitive := by
  intro r hr
  have he := (C_dvd_iff_dvd_coeff _ _).mp hr 1
  rw [line,coeff_add,coeff_X_one,coeff_C,ite_eq_right (by decide),add_zero] at he
  exact isUnit_of_dvd_one he

noncomputable def L (n : ℤ) := (line n).map (algebraMap ℤ ℚ)
noncomputable def G : ℚ[X] := C (1/2 : ℚ) * L 1
noncomputable def H : ℚ[X] := C (2 : ℚ) * L 3

theorem sample (d : ContentData ℤ ℚ) :
    G*H = X^2 + C 4 * X + C 3 ∧
    (1/2 : ℚ) ∈ d.c G ∧ (2 : ℚ) ∈ d.c H ∧ (1 : ℚ) ∈ d.c (G*H) ∧
    C (2 : ℚ) * G = L 1 ∧ C (1/2 : ℚ) * H = L 3 ∧
    (line 1) * (line 3) = X^2 + C 4 * X + C 3 ∧
    G.natDegree = 1 ∧ H.natDegree = 1 ∧
    (line 1).natDegree = 1 ∧ (line 3).natDegree = 1 := by
  have a : L 1 = X+1 := by simp [L,line]
  have b : L 3 = X+C (3 : ℚ) := by simp [L,line,map_ofNat]
  have dg : G.natDegree = 1 := by
    rw [G,natDegree_C_mul (by norm_num : (1/2:ℚ) ≠ 0),a]
    simp
  have dh : H.natDegree = 1 := by
    rw [H,natDegree_C_mul (by norm_num : (2:ℚ) ≠ 0),b]
    simp
  have hg : (1/2 : ℚ) ∈ d.c G :=
    (d.extract G (ne_zero_of_natDegree_gt (show 0 < G.natDegree by omega)) _).mpr ⟨_,rfl,primitiveLine 1⟩
  have hh : (2 : ℚ) ∈ d.c H :=
    (d.extract H (ne_zero_of_natDegree_gt (show 0 < H.natDegree by omega)) _).mpr ⟨_,rfl,primitiveLine 3⟩
  have u : C (2 : ℚ) * G = L 1 := by
    rw [G,← mul_assoc,← map_mul]; norm_num
  have w : C (1/2 : ℚ) * H = L 3 := by
    rw [H,← mul_assoc,← map_mul]; norm_num
  refine ⟨?_,hg,hh,?_,u,w,?_,dg,dh,?_,?_⟩
  · rw [H,mul_left_comm,← mul_assoc,u,a,b]
    norm_num [map_ofNat]
    ring
  · rw [multiplicative d]
    exact ⟨_,hg,_,hh,by norm_num⟩
  · unfold line
    norm_num [map_ofNat]
    ring
  · exact natDegree_X_add_C _
  · exact natDegree_X_add_C _

omit [IsFractionRing R K] in
theorem gauss (f g : K[X]) :
    D.c (f*g) = {z | ∃ a ∈ D.c f, ∃ b ∈ D.c g, z = a*b} ∧
    (1 ∈ D.c f → 1 ∈ D.c g → 1 ∈ D.c (f*g)) := by
  refine ⟨multiplicative D f g,fun hf hg => ?_⟩
  rw [multiplicative D]
  exact ⟨1,hf,1,hg,(one_mul _).symm⟩

theorem linePrime (d : ContentData ℤ ℚ) (n : ℤ) : Prime (line n) := by
  apply allPrime d
  have hn : (line n).natDegree = 1 := natDegree_X_add_C _
  apply (baseIff (by rw [hn]; decide : 0 < (line n).natDegree)).mpr
  refine ⟨primitiveLine n,?_⟩
  rintro ⟨g,h,e,dg,dh⟩
  have nz : g*h ≠ 0 := e ▸ (primitiveLine n).ne_zero
  have eq := congrArg natDegree e
  rw [natDegree_mul (left_ne_zero_of_mul nz) (right_ne_zero_of_mul nz)] at eq
  omega

theorem worked (d : ContentData ℤ ℚ) :
    G*H = X^2 + C 4 * X + C 3 ∧
    (1/2 : ℚ) ∈ d.c G ∧ (2 : ℚ) ∈ d.c H ∧ (1 : ℚ) ∈ d.c (G*H) ∧
    C (2 : ℚ) * G = L 1 ∧ C (1/2 : ℚ) * H = L 3 ∧
    (line 1) * (line 3) = X^2 + C 4 * X + C 3 ∧
    G.natDegree = 1 ∧ H.natDegree = 1 ∧
    (line 1).natDegree = 1 ∧ (line 3).natDegree = 1 ∧
    Prime (line 1) ∧ Prime (line 3) := by
  obtain ⟨a,b,c,e,f,g,h,i,k,l,m⟩ := sample d
  exact ⟨a,b,c,e,f,g,h,i,k,l,m,linePrime d 1,linePrime d 3⟩

section
open Arche.FractionContent
variable (R K : Type*) [CommRing R] [IsDomain R] [Field K] [Algebra R K] [IsFractionRing R K]
variable [UniqueFactorizationMonoid R] [NormalizationMonoid R] [DecidableEq R]

/-- The relative content of a polynomial over the fraction field. -/
noncomputable def supplied : ContentData R K where
  c := contents R
  existsC := existsContent R
  zero := contentZero R
  extract := extract
  units := fun _ _ h _ => scalingClass R h
  membership := fun f => (membership R f).1
  primitive := primitiveOver
  divides := divides
end

namespace Full

theorem gauss [NormalizationMonoid R] [DecidableEq R] (f g : K[X]) :
    (supplied R K).c (f*g) = {z | ∃ a ∈ (supplied R K).c f, ∃ b ∈ (supplied R K).c g, z = a*b} ∧
    (1 ∈ (supplied R K).c f → 1 ∈ (supplied R K).c g → 1 ∈ (supplied R K).c (f*g)) := by
  exact GaussTransfer.gauss (supplied R K) f g

theorem descent {f g : R[X]} {h : K[X]} (hg : g.IsPrimitive) (he : f.map j = g.map j * h) :
    ∃ q : R[X], q.map j = h := by
  classical
  let _ : StrongNormalizationMonoid R := UniqueFactorizationMonoid.strongNormalizationMonoid
  exact GaussTransfer.descent (supplied R K) hg he

theorem shift [NormalizationMonoid R] [DecidableEq R] {f : R[X]} {g h : K[X]} (hf : f ≠ 0) (he : f.map j = g*h)
    {a : K} (ha : a ∈ (supplied R K).c g) :
    ∃ p q : R[X], f = p*q ∧ p.IsPrimitive ∧ g = C a * p.map j ∧
      q.map j = C a * h ∧ p.natDegree = g.natDegree ∧ q.natDegree = h.natDegree := by
  exact GaussTransfer.shift (supplied R K) hf he ha

theorem fractionIff {f : R[X]} (hd : 0 < f.natDegree) :
    Irreducible (f.map j) ↔ ¬ SmallSplit f := by
  classical
  let _ : StrongNormalizationMonoid R := UniqueFactorizationMonoid.strongNormalizationMonoid
  exact GaussTransfer.fractionIff (supplied R K) hd

theorem criterion {f : R[X]} (hd : 0 < f.natDegree) :
    Irreducible f ↔ f.IsPrimitive ∧ Irreducible (f.map j) := by
  classical
  let _ : StrongNormalizationMonoid R := UniqueFactorizationMonoid.strongNormalizationMonoid
  exact GaussTransfer.criterion (supplied R K) hd

theorem integer (f : ℤ[X]) (hd : 0 < f.natDegree) (hp : f.IsPrimitive) :
    Irreducible f ↔ Irreducible (f.map (algebraMap ℤ ℚ)) := by
  classical
  exact GaussTransfer.integer (supplied ℤ ℚ) f hd hp

theorem factorization (f : R[X]) (hf : f ≠ 0) : Factors f := by
  classical
  let _ : StrongNormalizationMonoid R := UniqueFactorizationMonoid.strongNormalizationMonoid
  exact GaussTransfer.factorization (supplied R (FractionRing R)) f hf

theorem allPrime {p : R[X]} (hi : Irreducible p) : Prime p := by
  classical
  let _ : StrongNormalizationMonoid R := UniqueFactorizationMonoid.strongNormalizationMonoid
  exact GaussTransfer.allPrime (supplied R (FractionRing R)) hi

theorem inheritance : UniqueFactorizationMonoid R[X] := by
  classical
  let _ : StrongNormalizationMonoid R := UniqueFactorizationMonoid.strongNormalizationMonoid
  exact GaussTransfer.inheritance (supplied R (FractionRing R))

theorem lowest {f g p q : R[X]} (_hg : g ≠ 0) (_hq : q ≠ 0)
    (hfg : IsRelPrime f g) (hpq : IsRelPrime p q) (e : f*q = g*p) :
    Associated f p ∧ Associated g q := by
  classical
  let _ : StrongNormalizationMonoid R := UniqueFactorizationMonoid.strongNormalizationMonoid
  exact GaussTransfer.lowest (supplied R (FractionRing R)) _hg _hq hfg hpq e

theorem worked :
    G*H = X^2 + C 4 * X + C 3 ∧
    (1/2 : ℚ) ∈ (supplied ℤ ℚ).c G ∧ (2 : ℚ) ∈ (supplied ℤ ℚ).c H ∧ (1 : ℚ) ∈ (supplied ℤ ℚ).c (G*H) ∧
    C (2 : ℚ) * G = L 1 ∧ C (1/2 : ℚ) * H = L 3 ∧
    (line 1) * (line 3) = X^2 + C 4 * X + C 3 ∧
    G.natDegree = 1 ∧ H.natDegree = 1 ∧
    (line 1).natDegree = 1 ∧ (line 3).natDegree = 1 ∧
    Prime (line 1) ∧ Prime (line 3) := by
  classical
  exact GaussTransfer.worked (supplied ℤ ℚ)

end Full
end Arche.GaussTransfer
