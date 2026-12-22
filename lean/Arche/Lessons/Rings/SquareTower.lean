import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Algebra.Polynomial.RingDivision

namespace Arche.SquareTower
open Filter
noncomputable section
variable (F : Type*) [Field F]
abbrev P := MvPolynomial ℕ F
def rel (i : ℕ) : P F := MvPolynomial.X i - MvPolynomial.X (i+1) ^ 2
def J : Ideal (P F) := Ideal.span (Set.range (rel F))
abbrev Q := P F ⧸ J F
def q := Ideal.Quotient.mkₐ F (J F)
def x (i : ℕ) : Q F := q F (MvPolynomial.X i)
def stage (n : ℕ) : P F →ₐ[F] Polynomial F :=
  MvPolynomial.aeval (fun i : ℕ => Polynomial.X ^ (2 ^ (n-i) : ℕ))

theorem square (i : ℕ) : x F i = x F (i+1)^2 := by
  apply sub_eq_zero.mp
  unfold x
  rw [← map_pow, ← map_sub]
  exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_range_self i))

theorem down (i n : ℕ) (h : i ≤ n) : x F i = x F n ^ (2 ^ (n-i) : ℕ) := by
  induction n, h using Nat.le_induction with
  | base => simp
  | succ n h ih =>
    rw [ih, square F n, ← pow_mul, Nat.succ_sub h, pow_succ']

theorem vanish (p : P F) (hp : p ∈ J F) :
    ∀ᶠ n in atTop, stage F n p = 0 := by
  induction hp using Submodule.span_induction with
  | mem r hr =>
    obtain ⟨i,rfl⟩ := hr
    filter_upwards [eventually_ge_atTop (i+1)] with n hn
    have e : n-i = n-(i+1)+1 := by omega
    simp only [rel, map_sub, map_pow, stage, MvPolynomial.aeval_X]
    rw [e, pow_succ, pow_mul, sub_self]
  | zero => exact Eventually.of_forall fun _ => map_zero _
  | add a b _ _ ha hb =>
    filter_upwards [ha,hb] with n ea eb
    rw [map_add,ea,eb,add_zero]
  | smul a b _ h =>
    filter_upwards [h] with n e
    rw [smul_eq_mul,map_mul,e,mul_zero]

theorem recover (p : P F) :
    ∀ᶠ n in atTop, Polynomial.aeval (x F n) (stage F n p) = q F p := by
  induction p using MvPolynomial.induction_on with
  | C a =>
    exact Eventually.of_forall fun n => by
      change Polynomial.aeval _ (stage F n (algebraMap F (P F) a)) =
        q F (algebraMap F (P F) a)
      rw [AlgHom.commutes, AlgHom.commutes, AlgHom.commutes]
  | add a b ha hb =>
    filter_upwards [ha,hb] with n ea eb
    rw [map_add,map_add,ea,eb,map_add]
  | mul_X a i ha =>
    filter_upwards [ha,eventually_ge_atTop i] with n ea hi
    rw [map_mul,map_mul,ea,map_mul]
    congr 1
    simp only [stage, MvPolynomial.aeval_X, map_pow, Polynomial.aeval_X]
    exact (down F i n hi).symm

theorem equal {p r : P F} (h : q F p = q F r) :
    ∀ᶠ n in atTop, stage F n p = stage F n r := by
  have v := vanish F (p-r) ((Ideal.Quotient.mk_eq_mk_iff_sub_mem p r).mp h)
  simpa only [map_sub, sub_eq_zero] using v

theorem onto : Function.Surjective (q F) := Ideal.Quotient.mk_surjective

theorem nonzero (i : ℕ) : x F i ≠ 0 := by
  intro h
  obtain ⟨n,e⟩ := (equal F (h.trans (map_zero (q F)).symm)).exists
  rw [map_zero] at e
  simp only [stage,MvPolynomial.aeval_X] at e
  exact pow_ne_zero _ Polynomial.X_ne_zero e

theorem domain : IsDomain (Q F) := by
  refine (isDomain_iff_noZeroDivisors_and_nontrivial _).mpr ⟨⟨?_⟩,⟨_,_,nonzero F 0⟩⟩
  intro a b h
  obtain ⟨p,rfl⟩ := onto F a
  obtain ⟨r,rfl⟩ := onto F b
  rw [← map_mul] at h
  obtain ⟨n,e,hp,hr⟩ := ((equal F (h.trans (map_zero (q F)).symm)).and
    ((recover F p).and (recover F r))).exists
  rw [map_mul,map_zero] at e
  rcases mul_eq_zero.mp e with ep | er
  · left; rw [← hp,ep,map_zero]
  · right; rw [← hr,er,map_zero]

theorem nonunit (i : ℕ) : ¬ IsUnit (x F i) := by
  intro h
  obtain ⟨a,ha⟩ := isUnit_iff_exists_inv.mp h
  obtain ⟨p,rfl⟩ := onto F a
  unfold x at ha
  rw [← map_mul] at ha
  obtain ⟨n,e⟩ := ((equal F (ha.trans (map_one (q F)).symm)).and
    (eventually_ge_atTop i)).exists
  have h1 := e.1
  simp only [map_mul,map_one,stage,MvPolynomial.aeval_X] at h1
  have hd : (Polynomial.X : Polynomial F) ∣ 1 :=
    dvd_trans (dvd_pow_self _ (by exact pow_ne_zero _ (by decide : (2:ℕ) ≠ 0)))
      (show Polynomial.X ^ (2 ^ (n-i) : ℕ) ∣ (1 : Polynomial F) from ⟨_,h1.symm⟩)
  exact Polynomial.prime_X.not_isUnit (isUnit_of_dvd_one hd)

theorem split (a : Q F) (ha : a ∣ x F 0) (hu : ¬ IsUnit a) :
    ∃ b c : Q F, a = b*c ∧ ¬ IsUnit b ∧ ¬ IsUnit c := by
  obtain ⟨b,hb⟩ := ha
  obtain ⟨p,rfl⟩ := onto F a
  obtain ⟨r,rfl⟩ := onto F b
  unfold x at hb
  rw [← map_mul] at hb
  obtain ⟨n,e,hp⟩ := ((equal F hb).and (recover F p)).exists
  rw [map_mul] at e
  simp only [stage, MvPolynomial.aeval_X, Nat.sub_zero] at e
  have hdiv : stage F n p ∣ Polynomial.X ^ (2 ^ n : ℕ) := ⟨_,e⟩
  obtain ⟨k,_,hk⟩ := (dvd_prime_pow Polynomial.prime_X _).mp hdiv
  have assoc := hk.map (Polynomial.aeval (x F n))
  rw [hp, Polynomial.aeval_X_pow] at assoc
  obtain ⟨u,eu⟩ := assoc.symm
  cases k with
  | zero =>
    rw [pow_zero,one_mul] at eu
    exact (hu (eu ▸ u.isUnit)).elim
  | succ k =>
    rw [square F n, pow_succ, pow_two] at eu
    refine ⟨x F (n+1), x F (n+1) * ((x F (n+1)*x F (n+1))^k * ↑u), ?_,
      nonunit F _, ?_⟩
    · rw [← eu]; ac_rfl
    · exact fun h => nonunit F _ (isUnit_of_dvd_unit (dvd_mul_right _ _) h)

theorem noAtom : ¬ ∃ a : Q F, Irreducible a ∧ a ∣ x F 0 := by
  rintro ⟨a,ha,h⟩
  obtain ⟨b,c,e,hb,hc⟩ := split F a h ha.not_isUnit
  exact (ha.isUnit_or_isUnit e).elim hb hc

theorem tower : IsDomain (Q F) ∧ x F 0 ≠ 0 ∧ ¬ IsUnit (x F 0) ∧
    (∀ a : Q F, a ∣ x F 0 → ¬ IsUnit a →
      ∃ b c : Q F, a = b*c ∧ ¬ IsUnit b ∧ ¬ IsUnit c) ∧
    ¬ ∃ l : List (Q F), (∀ a ∈ l, Irreducible a) ∧ Associated l.prod (x F 0) := by
  refine ⟨domain F, nonzero F 0, nonunit F 0, split F, ?_⟩
  rintro ⟨_ | ⟨a,l⟩,h,he⟩
  · exact nonunit F 0 (he.isUnit_iff.mp (by simp))
  · exact noAtom F ⟨a,h a (by simp),dvd_trans (by simp) he.dvd⟩
end
end Arche.SquareTower
