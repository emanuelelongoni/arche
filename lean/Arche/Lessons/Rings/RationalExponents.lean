import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Algebra.MonoidAlgebra.NoZeroDivisors
import Mathlib.Algebra.MonoidAlgebra.MapDomain
import Mathlib.Data.NNRat.Defs
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Algebra.GCDMonoid.Finset
import Mathlib.Tactic.ComputeDegree
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

namespace Arche.RationalExponents
noncomputable section
open Polynomial
abbrev S := AddMonoidAlgebra ℂ ℚ≥0

def scale (q : ℚ≥0) : ℕ →+ ℚ≥0 where
  toFun n := n*q
  map_zero' := by simp
  map_add' := by intros; simp [add_mul]

def sub (q : ℚ≥0) : ℂ[X] →+* S :=
  AddMonoidAlgebra.mapDomainRingHom ℂ (scale q)

def const (a : ℂ) : S := AddMonoidAlgebra.single 0 a
def v (q : ℚ≥0) : S := AddMonoidAlgebra.single q 1

theorem subMono (q : ℚ≥0) (n : ℕ) (r : ℂ) :
    sub q (monomial n r) = AddMonoidAlgebra.single (n*q) r := by
  change AddMonoidAlgebra.mapDomain (scale q) (AddMonoidAlgebra.single n r) = _
  rw [AddMonoidAlgebra.mapDomain_single]
  rfl

theorem subC (q : ℚ≥0) (r : ℂ) : sub q (C r) = const r := by
  change AddMonoidAlgebra.mapDomain (scale q) (AddMonoidAlgebra.single 0 r) = _
  rw [AddMonoidAlgebra.mapDomain_single,map_zero]
  rfl

theorem subX (q : ℚ≥0) : sub q X = v q := by
  change AddMonoidAlgebra.mapDomain (scale q) (AddMonoidAlgebra.single 1 1) = _
  rw [AddMonoidAlgebra.mapDomain_single]
  change AddMonoidAlgebra.single ((1:ℕ)*q) 1 = _
  simp [v]

theorem inj {q : ℚ≥0} (hq : q ≠ 0) : Function.Injective (sub q) := by
  have h : Function.Injective (scale q) := fun _ _ e => Nat.cast_injective (mul_right_cancel₀ hq e)
  exact AddMonoidAlgebra.mapDomain_injective (R:=ℂ) h

theorem clearDen (f : S) (n : ℕ) (hn : n ≠ 0)
    (div : ∀ q ∈ f.coeff.support, q.den ∣ n) : ∃ p, sub (n:ℚ≥0)⁻¹ p = f := by
  apply RingHom.mem_range.mp
  rw [← AddMonoidAlgebra.sum_coeff_single f, Finsupp.sum]
  apply Subring.sum_mem
  intro q hq
  obtain ⟨k,hk⟩ := div q hq
  refine ⟨monomial (k*q.num) (f.coeff q),?_⟩
  rw [subMono]
  have e : ((k*q.num:ℕ):ℚ≥0)*(n:ℚ≥0)⁻¹ = q := by
    rw [← div_eq_mul_inv,div_eq_iff (by exact_mod_cast hn : (n:ℚ≥0) ≠ 0),hk]
    push_cast
    rw [← mul_assoc,NNRat.mul_den_eq_num,mul_comm]
  rw [e]

theorem common (f g : S) : ∃ q : ℚ≥0, q ≠ 0 ∧ ∃ p t, sub q p = f ∧ sub q t = g := by
  let s := f.coeff.support ∪ g.coeff.support
  let n := s.lcm NNRat.den
  have hn : n ≠ 0 := Finset.lcm_ne_zero_iff.mpr fun q _ => q.den_pos.ne'
  obtain ⟨p,hp⟩ := clearDen f n hn (fun q h => Finset.dvd_lcm (Finset.mem_union_left _ h))
  obtain ⟨t,ht⟩ := clearDen g n hn (fun q h => Finset.dvd_lcm (Finset.mem_union_right _ h))
  exact ⟨_,inv_ne_zero (by exact_mod_cast hn : (n:ℚ≥0) ≠ 0),p,t,hp,ht⟩

theorem productZero (f g : S) (h : f*g = 0) : f = 0 ∨ g = 0 := by
  obtain ⟨q,hq,p,t,rfl,rfl⟩ := common f g
  have e : p*t = 0 := inj hq (by rw [map_mul,map_zero,h])
  rcases mul_eq_zero.mp e with rfl|rfl <;> simp

theorem units (f : S) : IsUnit f ↔ ∃ a : ℂ, a ≠ 0 ∧ f = const a := by
  constructor
  · intro h
    obtain ⟨g,hg⟩ := h.exists_right_inv
    obtain ⟨q,hq,p,t,rfl,rfl⟩ := common f g
    have e : p*t = 1 := inj hq (by rw [map_mul,map_one,hg])
    obtain ⟨a,ha,rfl⟩ := Polynomial.isUnit_iff.mp (isUnit_of_mul_isUnit_left (e ▸ isUnit_one : IsUnit (p*t)))
    exact ⟨a,ha.ne_zero,subC q a⟩
  · rintro ⟨a,ha,rfl⟩
    rw [← subC 1]
    exact (isUnit_C.mpr ha.isUnit).map _

theorem nonunit {q : ℚ≥0} (hq : q ≠ 0) {p : ℂ[X]} (hp : 0 < p.natDegree) :
    ¬ IsUnit (sub q p) := by
  intro u
  obtain ⟨c,_,e⟩ := (units _).mp u
  rw [← subC q] at e
  rw [inj hq e,natDegree_C] at hp
  exact lt_irrefl _ hp

theorem linear {q : ℚ≥0} (hq : q ≠ 0) (z : ℂ) : ¬ IsUnit (v q - const z) := by
  rw [← subX q,← subC q,← map_sub]
  exact nonunit hq (by simp)

theorem splitRoot (q : ℚ≥0) (hq : q ≠ 0) (z : ℂ) (t : S) :
    ∃ a b : S, ¬ IsUnit a ∧ ¬ IsUnit b ∧ (v q - const z)*t = a*b := by
  obtain ⟨w,hw⟩ := IsAlgClosed.exists_pow_nat_eq z (show 0 < 2 by decide)
  have hn : q/2 ≠ 0 := div_ne_zero hq (by norm_num)
  refine ⟨v (q/2) - const w, (v (q/2) - const (-w))*t,linear hn _,
    fun h => linear hn _ (isUnit_of_mul_isUnit_left h),?_⟩
  have ha : v (q/2)^2 = v q := by rw [pow_two,v,v,AddMonoidAlgebra.single_mul_single,add_halves,one_mul]
  have hb : (const w)^2 = const z := by
    rw [← subC 1,← subC 1,← map_pow,← map_pow,hw]
  have hc : const (-w) = -const w := by rw [← subC 1,← subC 1,map_neg,map_neg]
  rw [hc,← ha,← hb]
  ring

theorem noIrreducible (f : S) : ¬ Irreducible f := by
  intro h
  obtain ⟨q,hq,p,_,rfl,_⟩ := common f f
  have hp : 0 < p.natDegree := by
    by_contra! hd
    have e := eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero hd)
    by_cases hz : p.coeff 0 = 0
    · rw [hz,map_zero] at e
      exact h.ne_zero (by rw [e,map_zero])
    exact h.not_isUnit ((units _).mpr ⟨_,hz,(congrArg (sub q) e).trans (subC q _)⟩)
  obtain ⟨z,hz⟩ := Complex.exists_root (natDegree_pos_iff_degree_pos.mp hp)
  obtain ⟨t,ht⟩ := dvd_iff_isRoot.mpr hz
  obtain ⟨a,b,ha,hb,e⟩ := splitRoot q hq z (sub q t)
  exact (h.isUnit_or_isUnit (show sub q p = a*b by rw [ht,map_mul,map_sub,subX,subC,e])).elim ha hb

theorem monomialSplit (a : ℂ) (q : ℚ≥0) (hq : q ≠ 0) :
    let b := v (q/2)
    AddMonoidAlgebra.single q a = const a*b*b ∧ ¬ IsUnit (const a*b) ∧ ¬ IsUnit b := by
  intro b
  have hn : ¬ IsUnit b := by
    have e : b = sub (q/2) X := (subX _).symm
    rw [e]
    exact nonunit (div_ne_zero hq (by norm_num)) (by simp)
  refine ⟨?_,fun h => hn (isUnit_of_mul_isUnit_right h),hn⟩
  simp [b,v,const,AddMonoidAlgebra.single_mul_single,add_halves]

def quartic : ℂ[X] := 1+2*X^3+3*X^4

theorem warmup :
    let f : S := 1+2*v (1/2)+3*v (2/3)
    sub (1/6) quartic = f ∧ quartic.natDegree = 4 ∧
    ∃ z : ℂ, ∃ t : ℂ[X], quartic = (X-C z)*t ∧ t.natDegree = 3 ∧
      f = (v (1/6)-const z)*sub (1/6) t ∧
      ¬ IsUnit (v (1/6)-const z) ∧ ¬ IsUnit (sub (1/6) t) := by
  intro f
  have conv : sub (1/6) quartic = f := by
    have h3 : v (1/6)^3 = v (1/2) := by
      rw [v,v,AddMonoidAlgebra.single_pow,one_pow,nsmul_eq_mul]
      norm_num
    have h4 : v (1/6)^4 = v (2/3) := by
      rw [v,v,AddMonoidAlgebra.single_pow,one_pow,nsmul_eq_mul]
      norm_num
    simp only [quartic,map_add,map_one,map_mul,map_ofNat,map_pow,subX,h3,h4,f]
  have deg : quartic.natDegree = 4 := by unfold quartic; compute_degree!
  obtain ⟨z,hz⟩ := Complex.exists_root (natDegree_pos_iff_degree_pos.mp (by omega : 0 < quartic.natDegree))
  obtain ⟨t,ht⟩ := dvd_iff_isRoot.mpr hz
  have tn : t ≠ 0 := by intro h; simp [h,ht] at deg
  have td : t.natDegree = 3 := by
    rw [ht,natDegree_mul (X_sub_C_ne_zero _) tn,natDegree_X_sub_C] at deg
    omega
  refine ⟨conv,deg,z,t,ht,td,?_,linear (by norm_num) _,nonunit (by norm_num) (by omega)⟩
  rw [← conv,ht,map_mul,map_sub,subX,subC]

theorem noPrime (f : S) : ¬ Prime f := fun h => noIrreducible f h.irreducible

theorem clearing :
    (∀ n : ℕ, n ≠ 0 → Function.Injective (sub (n:ℚ≥0)⁻¹)) ∧
    (∀ f g : S, ∃ n : ℕ, n ≠ 0 ∧ ∃ p t, sub (n:ℚ≥0)⁻¹ p = f ∧ sub (n:ℚ≥0)⁻¹ t = g) ∧
    IsDomain S ∧ (∀ f g : S, f*g=0 → f=0 ∨ g=0) ∧
    ∀ f : S, IsUnit f ↔ ∃ a : ℂ, a ≠ 0 ∧ f = const a := by
  refine ⟨fun n hn => inj (inv_ne_zero (by exact_mod_cast hn)),?_,inferInstance,productZero,units⟩
  intro f g
  let s := f.coeff.support ∪ g.coeff.support
  let n := s.lcm NNRat.den
  have hn : n ≠ 0 := Finset.lcm_ne_zero_iff.mpr fun q _ => q.den_pos.ne'
  obtain ⟨p,hp⟩ := clearDen f n hn (fun q h => Finset.dvd_lcm (Finset.mem_union_left _ h))
  obtain ⟨t,ht⟩ := clearDen g n hn (fun q h => Finset.dvd_lcm (Finset.mem_union_right _ h))
  exact ⟨n,hn,p,t,hp,ht⟩

theorem splitting (f : S) :
    ¬ Irreducible f ∧ ¬ Prime f ∧
    (f ≠ 0 → ¬ IsUnit f → ∃ a b : S, ¬ IsUnit a ∧ ¬ IsUnit b ∧ f=a*b) ∧
    ∀ (a : ℂ) (q : ℚ≥0), q ≠ 0 →
      AddMonoidAlgebra.single q a = const a*v (q/2)*v (q/2) ∧
      ¬ IsUnit (const a*v (q/2)) ∧ ¬ IsUnit (v (q/2)) := by
  classical
  refine ⟨noIrreducible f,noPrime f,?_,monomialSplit⟩
  intro _ hu
  by_contra h
  apply noIrreducible f
  refine ⟨hu,fun a b e => ?_⟩
  by_contra! h'
  exact h ⟨a,b,h'.1,h'.2,e⟩

/-- A common denominator gives a polynomial gcd with a Bézout identity.
The identity tests divisors even if they introduce new denominators. -/
theorem rationalGcd :
    IsDomain S ∧
    (∀ f g : S, ∃ d : S, d ∣ f ∧ d ∣ g ∧
      (∃ a b : S, d = f*a + g*b) ∧ (∀ t : S, t ∣ f → t ∣ g → t ∣ d)) ∧
    (∀ f : S, Irreducible f ↔ Prime f) ∧
    (∃ x : S, x ≠ 0 ∧ ¬ IsUnit x ∧
      ¬ ∃ s : Multiset S, (∀ a ∈ s, Irreducible a) ∧ s.prod = x) ∧
    (v (1/2) = v (1/6) * v (1/3) ∧ v (1/3) ∣ v (1/2) ∧
      ∀ t : S, t ∣ v (1/2) → t ∣ v (1/3) → t ∣ v (1/3)) := by
  classical
  refine ⟨clearing.2.2.1, ?_, fun f => iff_of_false (noIrreducible f) (noPrime f), ?_, ?_⟩
  · intro f g
    obtain ⟨n, _, p, q, rfl, rfl⟩ := clearing.2.1 f g
    let σ := sub (n:ℚ≥0)⁻¹
    have e := congrArg σ (EuclideanDomain.gcd_eq_gcd_ab p q)
    rw [map_add, map_mul, map_mul] at e
    refine ⟨σ (EuclideanDomain.gcd p q), map_dvd σ (EuclideanDomain.gcd_dvd_left p q),
      map_dvd σ (EuclideanDomain.gcd_dvd_right p q), ⟨_, _, e⟩, ?_⟩
    intro t ht hu
    rw [e]
    exact dvd_add (dvd_mul_of_dvd_left ht _) (dvd_mul_of_dvd_left hu _)
  · have hn : ¬ IsUnit (sub 1 X) := nonunit one_ne_zero (by simp)
    refine ⟨sub 1 X, ?_, hn, ?_⟩
    · intro h
      exact X_ne_zero (inj one_ne_zero (h.trans (map_zero (sub 1)).symm))
    · rintro ⟨s, hs, he⟩
      have hz : s = 0 := Multiset.eq_zero_of_forall_notMem fun a ha =>
        noIrreducible a (hs a ha)
      rw [hz, Multiset.prod_zero] at he
      exact hn (he ▸ isUnit_one)
  · have e : v (1/2) = v (1/6) * v (1/3) := by
      simp only [v, AddMonoidAlgebra.single_mul_single, one_mul]
      norm_num
    exact ⟨e, ⟨v (1/6), e.trans (mul_comm _ _)⟩, fun _ _ h => h⟩

end
end Arche.RationalExponents
