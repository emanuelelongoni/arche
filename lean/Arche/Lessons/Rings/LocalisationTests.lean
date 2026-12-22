import Arche.Lessons.Rings.LocalisationClasses
import Arche.Lessons.Rings.RingMapTests

namespace Arche.Rings.LocalisationTests

open Arche.Rings.LocalisationClasses
open Localization (mk)
variable {R : Type*} [CommRing R] (M : Submonoid R)

def zeroDivisor (x : R) : Prop := x ≠ 0 ∧ ∃ y : R, y ≠ 0 ∧ x*y = 0

def natural : R →+* Localization M where
  toFun x := mk x 1
  map_zero' := (zeroNeg 0 (1:M)).1
  map_one' := (identity (1:M)).1
  map_add' a b := by rw [sum]; simp
  map_mul' a b := by rw [Localization.mk_mul,one_mul]

theorem killed (a : R) : natural M a = 0 ↔ ∃ s ∈ M, s * a = 0 := by
  change mk a (1:M) = 0 ↔ _
  rw [← (zeroNeg 0 (1:M)).1,test]
  simp only [Submonoid.coe_one,mul_one,sub_zero]
  exact ⟨fun ⟨s,h⟩ => ⟨s,s.property,h⟩,fun ⟨s,hs,h⟩ => ⟨⟨s,hs⟩,h⟩⟩

theorem criterion :
    Function.Injective (natural M) ↔
      Subsingleton R ∨ ((0 : R) ∉ M ∧ ∀ s ∈ M, ¬zeroDivisor s) := by
  rw [Arche.RingMapTests.injective]
  constructor
  · intro hker
    rcases subsingleton_or_nontrivial R with h | h
    · exact Or.inl h
    have only (a s : R) (hs : s ∈ M) (ha : s*a = 0) : a = 0 := by
      have ha' : a ∈ {x | natural M x = 0} := (killed M a).mpr ⟨s,hs,ha⟩
      rw [hker] at ha'
      exact ha'
    refine Or.inr ⟨fun h0 => one_ne_zero (only 1 0 h0 (zero_mul 1)),?_⟩
    rintro s hs ⟨_,a,ha,hsa⟩
    exact ha (only a s hs hsa)
  · intro h
    ext a
    change natural M a = 0 ↔ a = 0
    refine ⟨fun ha => ?_,fun e => e.symm ▸ map_zero _⟩
    rcases h with h | ⟨hz,hd⟩
    · exact h.elim a 0
    obtain ⟨s,hs,h⟩ := (killed M a).mp ha
    by_contra hn
    exact hd s hs ⟨fun he => hz (he ▸ hs),a,hn,h⟩

theorem canonical :
    (∀ a, natural M a = mk a 1) ∧ (∀ a b, natural M (a-b) = natural M a - natural M b) ∧
    (∀ a, a ∈ RingHom.ker (natural M) ↔ ∃ s ∈ M, s*a = 0) ∧
    (Function.Injective (natural M) ↔
      Subsingleton R ∨ ((0:R) ∉ M ∧ ∀ s ∈ M, ¬zeroDivisor s)) :=
  ⟨fun _ => rfl,map_sub _,killed M,criterion M⟩

def extreme : Submonoid ℤ where
  carrier := {x | x = 0 ∨ x = 1}
  one_mem' := Or.inr rfl
  mul_mem' := by
    rintro a b (rfl|rfl) h
    · exact Or.inl (zero_mul _)
    · rwa [one_mul]

theorem counterexample : IsDomain ℤ ∧
    (∀ s : ℤ, s ∈ extreme ↔ s = 0 ∨ s = 1) ∧
    (∀ s ∈ extreme, ¬ zeroDivisor s) ∧
    Subsingleton (Localization extreme) ∧ ¬ Function.Injective (natural extreme) ∧
    ¬ IsDomain (Localization extreme) ∧
    mk (0:ℤ) (1:extreme) = mk 1 (1:extreme) ∧ (0:ℤ)*1 ≠ 1*1 := by
  have hz : (0:ℤ) ∈ extreme := Or.inl rfl
  have hc := (collapse extreme).mpr hz
  refine ⟨inferInstance,fun _ => Iff.rfl,?_,hc,fun inj => zero_ne_one (inj (hc.elim _ _)),?_,
    hc.elim _ _,by decide⟩
  · rintro s _ ⟨hs,t,ht,hst⟩
    exact mul_ne_zero hs ht hst
  · intro hd
    exact zero_ne_one (hc.elim 0 (1:Localization extreme))

theorem embeddingExercise : (
    (∀ a, natural M a = mk a 1) ∧ (∀ a b, natural M (a-b) = natural M a - natural M b) ∧
    (∀ a, a ∈ RingHom.ker (natural M) ↔ ∃ s ∈ M, s*a = 0) ∧
    (Function.Injective (natural M) ↔
      Subsingleton R ∨ ((0:R) ∉ M ∧ ∀ s ∈ M, ¬zeroDivisor s))) ∧
    ((∀ s ∈ extreme, ¬zeroDivisor s) ∧ ¬ Function.Injective (natural extreme)) :=
  ⟨canonical M, counterexample.2.2.1, counterexample.2.2.2.2.1⟩

variable [IsDomain R]

theorem simple (hz : (0 : R) ∉ M) (a b : R) (m n : M) :
    mk a m = mk b n ↔ a*n = b*m := by
  constructor
  · intro h
    obtain ⟨s,hs⟩ := test.mp h
    exact sub_eq_zero.mp ((mul_eq_zero.mp hs).resolve_left (fun e => hz (e ▸ s.property)))
  · exact direct

theorem domain (hz : (0 : R) ∉ M) :
    (∀ a b : R, ∀ m n : M, mk a m = mk b n ↔ a*n = b*m) ∧ IsDomain (Localization M) := by
  refine ⟨simple M hz,?_⟩
  have nt : Nontrivial (Localization M) := not_subsingleton_iff_nontrivial.mp (mt (collapse M).mp hz)
  have zeroTest (a : R) (m : M) : mk a m = 0 ↔ a = 0 := by
    rw [← (zeroNeg 0 (1:M)).1,simple M hz]
    simp
  have nd : NoZeroDivisors (Localization M) := by
    constructor
    intro x y he
    obtain ⟨a,m,rfl⟩ := names x
    obtain ⟨b,n,rfl⟩ := names y
    rwa [Localization.mk_mul,zeroTest,mul_eq_zero,← zeroTest a m,← zeroTest b n] at he
  exact NoZeroDivisors.to_isDomain _

theorem domainExercise : (IsDomain (Localization M) ↔ (0:R) ∉ M) ∧
    ((0:R) ∉ M → ∀ a b : R, ∀ m n : M, mk a m = mk b n ↔ a*n = b*m) ∧
    (¬ IsDomain (Localization extreme) ∧
      mk (0:ℤ) (1:extreme) = mk 1 (1:extreme) ∧ (0:ℤ)*1 ≠ 1*1) := by
  refine ⟨⟨?_,fun hz => (domain M hz).2⟩,simple M,counterexample.2.2.2.2.2⟩
  intro h hz
  exact zero_ne_one (((collapse M).mpr hz).elim 0 (1:Localization M))

open scoped nonZeroDivisors

theorem allDenominators (R : Type*) [CommRing R] [IsDomain R]
    (K : Type*) [Field K] [Algebra R K] [IsFractionRing R K] :
    (∀ m : R, m ∈ R⁰ ↔ m ≠ 0) ∧
    (∀ a b : R, ∀ m n : R⁰, mk a m = mk b n ↔ a*n = b*m) ∧
    (∀ x : Localization R⁰, x ≠ 0 → ∃ y, x*y = 1) ∧
    ∃ e : Localization R⁰ ≃+* K, ∀ (a : R) (m : R⁰),
      e (mk a m) = algebraMap R _ a / algebraMap R _ (m:R) := by
  have hz : (0:R) ∉ R⁰ := fun h => mem_nonZeroDivisors_iff_ne_zero.mp h rfl
  refine ⟨fun _ => mem_nonZeroDivisors_iff_ne_zero,simple _ hz,?_,
    ?_⟩
  · intro x hx
    obtain ⟨a,m,rfl⟩ := names x
    have ha : a ≠ 0 := by
      intro h
      exact hx (h ▸ (zeroNeg 0 m).1)
    let t : R⁰ := ⟨a,mem_nonZeroDivisors_iff_ne_zero.mpr ha⟩
    refine ⟨mk (m:R) t,?_⟩
    rw [Localization.mk_mul,← (identity (m*t)).1]
    apply direct
    simp [t,mul_comm]
  · let j := algebraMap R K
    have hj : Function.Injective j := IsFractionRing.injective R K
    let H : FractionRing R →+* K := IsFractionRing.lift hj
    have formula (a : R) (m : R⁰) : H (mk a m) = j a / j m := by
      rw [Localization.mk_eq_mk']
      exact IsFractionRing.lift_mk' hj _ _
    have inj : Function.Injective H := by
      intro x y he
      obtain ⟨a,m,rfl⟩ := names x
      obtain ⟨b,n,rfl⟩ := names y
      rw [formula,formula,div_eq_div_iff
        ((map_ne_zero_iff j hj).mpr (mem_nonZeroDivisors_iff_ne_zero.mp m.property))
        ((map_ne_zero_iff j hj).mpr (mem_nonZeroDivisors_iff_ne_zero.mp n.property)),
        ← map_mul,← map_mul] at he
      exact (simple _ hz _ _ _ _).mpr (hj he)
    have onto : Function.Surjective H := by
      intro x
      obtain ⟨a,b,hb,hx⟩ := IsFractionRing.div_surjective R x
      exact ⟨mk a ⟨b,hb⟩,(formula a ⟨b,hb⟩).trans hx⟩
    exact ⟨RingEquiv.ofBijective H ⟨inj,onto⟩,formula⟩

end Arche.Rings.LocalisationTests
