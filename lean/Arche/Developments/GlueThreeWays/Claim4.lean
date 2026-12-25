import Arche.Lessons.Next.N1Shape.Cover
import Arche.Lessons.Next.N1Shape.Glue

set_option autoImplicit false

namespace Arche.Developments.GlueThreeWays.Claim4

/-!
Certificate for the claim `m4` of `dev.ring.spec.glue.three-ways`, in the section "Infinitely many
pieces". It is deduced from the theorem for finitely many fractions, the certificate of
`ring.spec.glue`, as in the reading.
-/

open Arche.Lessons.Next.N1Shape

universe u

variable {R : Type u} [CommRing R] {I : Type*}

/-- `s i` and `s j` have the same image in the ring of fractions with the powers of `f i * f j` as
denominators. The two maps are the only ring maps that respect the maps from `R`. -/
def Agree (f : I → R) (s : ∀ i, Localization.Away (f i)) : Prop :=
  ∀ i j, IsLocalization.Away.awayToAwayRight (P := Localization.Away (f i * f j)) (f i) (f j) (s i) =
    IsLocalization.Away.awayToAwayLeft (P := Localization.Away (f i * f j)) (f j) (f i) (s j)

/-- The theorem for a finite part `J` of the family in which a combination is equal to `1`. -/
theorem finite_part (f : I → R) (s : ∀ i, Localization.Away (f i)) (hs : Agree f s) (J : Finset I)
    (c : I → R) (hc : ∑ i ∈ J, c i * f i = 1) :
    ∃! t : R, ∀ i ∈ J, algebraMap R (Localization.Away (f i)) t = s i := by
  let e := J.equivFin.symm
  have sum : ∑ k, c (e k) * f (e k) = 1 := by
    rw [← hc, ← Finset.sum_coe_sort J, ← Equiv.sum_comp e]
  obtain ⟨t, ht, hu⟩ := Glue.glue.1 R J.card (fun k => f (e k))
    (Cover.covers_of_sum _ Finset.univ (fun k => c (e k)) sum) (fun k => s (e k))
    fun k l => hs (e k) (e l)
  refine ⟨t, fun i hi => ?_, fun y hy => hu y fun k => hy _ (e k).2⟩
  have h := ht (e.symm ⟨i, hi⟩)
  rw [Equiv.apply_symm_apply] at h
  exact h

/-- The claim `m4`, for every commutative ring and every family, finite or infinite. -/
theorem certificate (R : Type u) [CommRing R] (I : Type*) (f : I → R)
    (hf : ¬ ∃ P : Ideal R, P.IsPrime ∧ ∀ i, f i ∈ P) (s : ∀ i, Localization.Away (f i))
    (hs : Agree f s) :
    ∃! t : R, ∀ i, algebraMap R (Localization.Away (f i)) t = s i := by
  classical
  obtain ⟨J, c, hc⟩ := Cover.sum_of_covers f ((Cover.covers_iff f).2 fun P => by
    by_contra h
    push Not at h
    exact hf ⟨P.asIdeal, P.isPrime, h⟩)
  obtain ⟨t, ht, hu⟩ := finite_part f s hs J c hc
  refine ⟨t, fun j => ?_, fun y hy => hu y fun i _ => hy i⟩
  -- the same for `J` and one more index `j`: the element must be `t` again
  obtain ⟨t', ht', -⟩ := finite_part f s hs (insert j J) (fun i => if i ∈ J then c i else 0) (by
    rw [← hc]
    refine (Finset.sum_subset (Finset.subset_insert j J) fun i _ hi => ?_).symm.trans
      (Finset.sum_congr rfl fun i hi => ?_)
    · rw [ite_eq_right hi, zero_mul]
    · rw [ite_eq_left hi])
  rw [← hu t' fun i hi => ht' i (Finset.mem_insert_of_mem hi)]
  exact ht' j (Finset.mem_insert_self j J)

end Arche.Developments.GlueThreeWays.Claim4
