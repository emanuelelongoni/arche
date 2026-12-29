import Arche.Lessons.Astra.NtDedekindZetaSmallGapsAlgebra1.Shared
import Arche.Lessons.Next.N1Circle.Carlitz

/-! Step 8. Identify the class groups, then apply both directions of Carlitz's theorem. -/

noncomputable section
namespace Arche.Lessons.Astra.NtDedekindZetaSmallGapsAlgebra1.Lengths

open Set Metric Filter Topology
open NumberField Module Ideal IsDedekindDomain
open Arche.Lessons.DedekindZeta
open Shared Arche.Lessons.Next.N1Circle.Carlitz
open scoped Classical nonZeroDivisors ComplexConjugate
set_option maxHeartbeats 800000


variable {K : Type*} [Field K] [NumberField K]

/-- The equivalence on either side is equality up to scaling by two nonzero elements. -/
lemma cls_eq (I J : Ideals K) :
    cls I.val = cls J.val ↔ ClassGroup.mk0 I = ClassGroup.mk0 J := by
  rw [cls_eq_iff (nonZeroDivisors.coe_ne_zero I) (nonZeroDivisors.coe_ne_zero J),
    ClassGroup.mk0_eq_mk0_iff]
  simp only [exists_prop]

def equiv (K : Type*) [Field K] [NumberField K] : Cl K ≃ Classes (𝓞 K) := by
  choose rep hr using (ClassGroup.mk0_surjective (R := 𝓞 K))
  refine Equiv.ofBijective (fun c => cls (rep c).val) ⟨?_, ?_⟩
  · intro c d h
    simpa only [hr] using (cls_eq _ _).mp h
  · intro g
    obtain ⟨I, hi, rfl⟩ := cls_surjective g
    let J : Ideals K := ⟨I, mem_nonZeroDivisors_of_ne_zero hi⟩
    exact ⟨ClassGroup.mk0 J, (cls_eq _ J).mpr (hr _)⟩

lemma number : ENat.card (Classes (𝓞 K)) = (classNumber K : ℕ∞) := by
  rw [← ENat.card_congr (equiv K), ENat.card_eq_coe_fintype_card]
  rfl

/-- Count irreducible factors, allowing a leading unit. -/
def EqualLengths (K : Type*) [Field K] [NumberField K] : Prop :=
  ∀ x : 𝓞 K, x ≠ 0 → ¬IsUnit x → ∀ s t : Multiset (𝓞 K),
    (∀ y ∈ s, Irreducible y) → (∀ y ∈ t, Irreducible y) →
    Associated s.prod x → Associated t.prod x → s.card = t.card

omit [NumberField K] in
lemma empty_of_unit {s : Multiset (𝓞 K)} (hs : ∀ a ∈ s, Irreducible a)
    (hu : IsUnit s.prod) : s = 0 := by
  by_contra hn
  obtain ⟨a,ha⟩ := Multiset.exists_mem_of_ne_zero hn
  exact (hs a ha).not_isUnit (isUnit_of_dvd_unit (Multiset.dvd_prod ha) hu)

lemma primes_in_classes (h : ∀ c : Cl K, (good c).Infinite) (g : Classes (𝓞 K)) :
    ∃ P : Ideal (𝓞 K), P.IsPrime ∧ P ≠ ⊥ ∧ cls P = g := by
  obtain ⟨I,hI,rfl⟩ := cls_surjective g
  let J : Ideals K := ⟨I, mem_nonZeroDivisors_of_ne_zero hI⟩
  obtain ⟨P,hP⟩ := (h (ClassGroup.mk0 J)).nonempty
  exact ⟨P.asIdeal, P.isPrime, P.ne_bot, (cls_eq (Euler.toIdeal P) J).mpr hP.1⟩

theorem lengths (h : ∀ c : Cl K, (good c).Infinite) :
    classNumber K ≤ 2 ↔ EqualLengths K := by
  obtain ⟨_,pos,neg⟩ := carlitz (𝓞 K)
  rw [number] at pos neg
  constructor
  · intro hh _ _ _ s t hs ht hx hy
    exact pos (by exact_mod_cast hh) s t hs ht (hx.trans hy.symm)
  · intro he
    by_contra! hh
    obtain ⟨s,t,hs,ht,hp,hn⟩ := neg (by exact_mod_cast hh) (primes_in_classes h)
    have hne : s.prod ≠ 0 := Multiset.prod_ne_zero (fun hz => (hs _ hz).ne_zero rfl)
    have hnu : ¬IsUnit s.prod := by
      intro hu
      exact hn (by rw [empty_of_unit hs hu, empty_of_unit ht (hp ▸ hu)])
    exact hn (he s.prod hne hnu s t hs ht (Associated.refl _)
      (hp ▸ Associated.refl _))

end Arche.Lessons.Astra.NtDedekindZetaSmallGapsAlgebra1.Lengths
