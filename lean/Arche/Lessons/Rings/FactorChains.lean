import Mathlib.Algebra.EuclideanDomain.Int
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Polynomial.RingDivision
import Mathlib.RingTheory.UniqueFactorizationDomain.GCDMonoid
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.RingTheory.PrincipalIdealDomain
import Mathlib.RingTheory.UniqueFactorizationDomain.NormalizedFactors
import Mathlib.RingTheory.UniqueFactorizationDomain.Basic
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.RingTheory.Polynomial.Basic

namespace Arche.FactorChains
variable {R : Type*} [CommRing R]
def HasFactors (x : R) : Prop :=
  ∃ f : Multiset R, (∀ b ∈ f, Irreducible b) ∧ Associated f.prod x

theorem unitFactors {x : R} (h : IsUnit x) : HasFactors x :=
  ⟨0,by simp, by rw [Multiset.prod_zero]; exact (associated_one_iff_isUnit.mpr h).symm⟩

theorem combine {x y : R} (h : HasFactors x) (g : HasFactors y) :
    HasFactors (x*y) := by
  obtain ⟨s,hs,es⟩ := h
  obtain ⟨t,ht,et⟩ := g
  refine ⟨s+t,?_,by rw [Multiset.prod_add]; exact es.mul_mul et⟩
  intro b hb
  exact (Multiset.mem_add.mp hb).elim (hs b) (ht b)

theorem stop [IsPrincipalIdealRing R] (I : ℕ → Ideal R) (h : Monotone I) :
    ∃ n, ∀ m ≥ n, I m = I n := by
  let U := ⨆ n, I n
  obtain ⟨a,ha⟩ := (IsPrincipalIdealRing.principal U).principal
  have e : U = Ideal.span {a} := ha
  have hu : a ∈ U := e.symm ▸ Ideal.subset_span (Set.mem_singleton _)
  obtain ⟨n,hn⟩ := (Submodule.mem_iSup_of_directed I (fun i j => ⟨max i j,h (le_max_left _ _),h (le_max_right _ _)⟩)).mp hu
  refine ⟨n,fun m hm => le_antisymm ((le_iSup I m).trans ?_) (h hm)⟩
  change U ≤ I n
  rw [e]
  exact Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hn)

variable [IsDomain R]
theorem stableAssociates [IsPrincipalIdealRing R] (a : ℕ → R) (h : ∀ i, a (i+1) ∣ a i) :
    ∃ n, ∀ m ≥ n, Associated (a m) (a n) := by
  have hm : Monotone (fun i => Ideal.span ({a i} : Set R)) :=
    monotone_nat_of_le_succ fun i => Ideal.span_singleton_le_span_singleton.mpr (h i)
  obtain ⟨n,hn⟩ := stop _ hm
  exact ⟨n,fun m hmn => Ideal.span_singleton_eq_span_singleton.mp (hn m hmn)⟩

theorem noStrict [IsPrincipalIdealRing R] (a : ℕ → R) (h : ∀ i, a (i+1) ∣ a i) :
    ¬ ∀ i, ¬ a i ∣ a (i+1) := by
  obtain ⟨n,hn⟩ := stableAssociates a h
  exact fun strict => strict n (hn (n+1) (Nat.le_succ n)).symm.dvd

theorem elements [IsPrincipalIdealRing R] (a : ℕ → R) (h : ∀ i, a (i+1) ∣ a i) :
    (∃ n, ∀ m ≥ n, Associated (a m) (a n)) ∧ (¬ ∀ i, ¬ a i ∣ a (i+1)) :=
  ⟨stableAssociates a h, noStrict a h⟩

theorem descent {a : R} (ha : a ≠ 0) (bad : ¬ HasFactors a) :
    ∃ b : R, b ≠ 0 ∧ ¬ HasFactors b ∧ b ∣ a ∧ ¬ a ∣ b := by
  have h : ¬ Irreducible a := fun e => bad
    ⟨{a}, by simpa, by simp⟩
  have r : ¬ ∀ b c, a = b*c → IsUnit b ∨ IsUnit c :=
    fun e => h ⟨fun u => bad (unitFactors u),fun {b c} => e b c⟩
  push Not at r
  obtain ⟨b,c,rfl,hb,hc⟩ := r
  have strict (u v : R) (hn : u ≠ 0) (hv : ¬ IsUnit v) : ¬ u*v ∣ u := by
    rintro ⟨w,hw⟩
    exact hv (isUnit_of_dvd_one ⟨w,mul_left_cancel₀ hn (by rw [← mul_assoc,← hw,mul_one])⟩)
  by_cases f : HasFactors b
  · refine ⟨c,right_ne_zero_of_mul ha,fun g => bad (combine f g),dvd_mul_left _ _,?_⟩
    rw [mul_comm]; exact strict c b (right_ne_zero_of_mul ha) hb
  · exact ⟨b,left_ne_zero_of_mul ha,f,dvd_mul_right _ _,strict b c (left_ne_zero_of_mul ha) hc⟩

theorem existence [IsPrincipalIdealRing R] (a : R) (ha : a ≠ 0) : HasFactors a := by
  by_contra h
  let B := {b : R // b ≠ 0 ∧ ¬ HasFactors b}
  have step (b : B) : ∃ c : B, c.val ∣ b.val ∧ ¬ b.val ∣ c.val := by
    obtain ⟨c,hc,g,l,r⟩ := descent b.property.1 b.property.2
    exact ⟨⟨c,hc,g⟩,l,r⟩
  choose next hn using step
  let seq : ℕ → B := Nat.rec ⟨a,ha,h⟩ (fun _ b => next b)
  obtain ⟨n,e⟩ := stableAssociates (fun i => (seq i).val) fun i => (hn (seq i)).1
  exact (hn (seq n)).2 (e (n+1) (Nat.le_succ n)).symm.dvd

theorem unique (fd : ∀ a : R, a ≠ 0 → HasFactors a)
    (ip : ∀ p : R, Irreducible p → Prime p) : UniqueFactorizationMonoid R := by
  apply UniqueFactorizationMonoid.of_exists_prime_factors
  intro a ha
  obtain ⟨s,h,e⟩ := fd a ha
  exact ⟨s,fun p hp => ip _ (h p hp),e⟩

def FD (A : Type*) [CommRing A] := ∀ a : A, a ≠ 0 → HasFactors a
def IP (A : Type*) [CommRing A] := ∀ p : A, Irreducible p → Prime p

theorem graph (A : Type*) [CommRing A] [IsDomain A] :
    (UniqueFactorizationMonoid A ↔ FD A ∧ IsGCDMonoid A) ∧
    (UniqueFactorizationMonoid A ↔ FD A ∧ IP A) := by
  have f (h : UniqueFactorizationMonoid A) : FD A := by
    intro a ha
    obtain ⟨s,g,e⟩ := UniqueFactorizationMonoid.iff_exists_prime_factors.mp h a ha
    exact ⟨s,fun p hp => (g p hp).irreducible,e⟩
  refine ⟨⟨fun h => ⟨f h,by let := h; infer_instance⟩,?_⟩,
    ⟨fun h => ⟨f h,fun p hp => h.irreducible_iff_prime.mp hp⟩,fun h => unique h.1 h.2⟩⟩
  rintro ⟨fd,gcd⟩
  let := gcd
  exact unique fd fun _ hp => hp.prime

theorem pid (A : Type*) [CommRing A] [IsDomain A] [IsPrincipalIdealRing A] :
    UniqueFactorizationMonoid A :=
  (graph A).1.mpr ⟨existence,by
    refine isGCDMonoid_iff_exists_gcd.mpr ⟨inferInstance,?_⟩
    intro a b
    obtain ⟨c,hc⟩ := (IsPrincipalIdealRing.principal (Ideal.span ({a,b} : Set A))).principal
    have e : Ideal.span ({a,b} : Set A) = Ideal.span {c} := hc
    refine ⟨c,fun d => ?_⟩
    have t : d ∣ c ↔ Ideal.span {c} ≤ Ideal.span {d} := Ideal.span_singleton_le_span_singleton.symm
    rw [t, ← e, Ideal.span_le]
    simp [Set.insert_subset_iff, Ideal.mem_span_singleton]⟩

theorem examples (K : Type*) [Field K] :
    UniqueFactorizationMonoid (Polynomial K) ∧ UniqueFactorizationMonoid (PowerSeries K) :=
  ⟨pid _,pid _⟩

open UniqueFactorizationMonoid

theorem principal [UniqueFactorizationMonoid R] (a : ℕ → R)
    (h : Monotone fun n => Ideal.span ({a n} : Set R)) :
    ∃ n, ∀ m ≥ n, Ideal.span ({a m} : Set R) = Ideal.span ({a n} : Set R) := by
  classical
  by_cases zero : ∀ i, a i = 0
  · exact ⟨0,fun m _ => by rw [zero m,zero 0]⟩
  push Not at zero
  let _ : StrongNormalizationMonoid R := UniqueFactorizationMonoid.strongNormalizationMonoid
  let len (i : ℕ) := (normalizedFactors (a i)).card
  have ex : ∃ k, ∃ i, a i ≠ 0 ∧ len i = k := by
    obtain ⟨i,hi⟩ := zero
    exact ⟨_,i,hi,rfl⟩
  obtain ⟨i,hi,he⟩ := Nat.find_spec ex
  refine ⟨i,fun j hij => ?_⟩
  obtain ⟨c,hc⟩ := Ideal.span_singleton_le_span_singleton.mp (h hij)
  have hn : a j * c ≠ 0 := hc ▸ hi
  have hj : a j ≠ 0 := left_ne_zero_of_mul hn
  have hm : len i ≤ len j := by rw [he]; exact Nat.find_min' ex ⟨j,hj,rfl⟩
  have eq : len i = len j + (normalizedFactors c).card := by
    unfold len
    rw [hc,normalizedFactors_mul hj (right_ne_zero_of_mul hn),Multiset.card_add]
  have hu : IsUnit c := (normalizedFactors_eq_zero_iff (right_ne_zero_of_mul hn)).mp
    (Multiset.card_eq_zero.mp (by omega))
  rw [hc,Ideal.span_singleton_eq_span_singleton]
  exact associated_mul_unit_right _ _ hu
end Arche.FactorChains

open Polynomial in
theorem Arche.FactorChains.gap :
    UniqueFactorizationMonoid (Polynomial ℤ) ∧ Irreducible (X : Polynomial ℤ) ∧
    Ideal.span ({X} : Set (Polynomial ℤ)) < Ideal.span ({2,X} : Set (Polynomial ℤ)) ∧
    Ideal.span ({2,X} : Set (Polynomial ℤ)) < ⊤ := by
  let f := (Int.castRingHom (ZMod 2)).comp (evalRingHom (0 : ℤ))
  have hk : Ideal.span ({2,X} : Set (Polynomial ℤ)) ≤ RingHom.ker f := by
    apply Ideal.span_le.mpr
    intro a ha
    rcases ha with rfl | ha
    · change f 2 = 0
      rw [map_ofNat]; decide
    · have h : a = X := ha
      rw [h]
      change f X = 0
      simp [f]
  refine ⟨inferInstance,Monic.irreducible_of_degree_eq_one degree_X monic_X,lt_of_le_not_ge (Ideal.span_mono (by simp)) ?_,
    lt_of_le_not_ge le_top ?_⟩
  · intro h
    have d := Ideal.mem_span_singleton.mp (h (Ideal.subset_span (by simp : (2 : Polynomial ℤ) ∈ ({2,X} : Set (Polynomial ℤ)))))
    have z := X_dvd_iff.mp d
    simp at z
  · intro h
    have e : f 1 = 0 := hk (h trivial)
    rw [map_one] at e
    exact one_ne_zero e
