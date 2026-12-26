import Mathlib.RingTheory.Ideal.Maximal

namespace Arche.Lessons.Astra.ClaimsDevRingGcdPrimeCriterionWorstException1.Avoid

variable {R : Type*} [CommRing R]

def Avoids (S : Submonoid R) (M : Ideal R) := Disjoint (M : Set R) (S : Set R)

theorem separation (S : Submonoid R) (I : Ideal R) (hI : Avoids S I) :
    (∃ M : Ideal R, Maximal (fun J => I ≤ J ∧ Avoids S J) M) ∧
    ∀ M : Ideal R, Maximal (fun J => I ≤ J ∧ Avoids S J) M →
      M.IsPrime ∧ ∀ H K : Ideal R, M < H → M < K →
        ∃ s ∈ S, ∃ t ∈ S, s ∈ H ∧ t ∈ K ∧ s*t ∈ S ∧ s*t ∈ H ∧ s*t ∈ K ∧ s*t ∉ M := by
  constructor
  · have ⟨M, hIM, hM⟩ := zorn_le_nonempty₀ {J : Ideal R | Avoids S J}
      (fun c hc chain J hJ => ?_) I hI
    · exact ⟨M, ⟨hIM, hM.1⟩, fun _ h le => hM.2 h.2 le⟩
    · letI : Nonempty c := ⟨⟨J, hJ⟩⟩
      refine ⟨sSup c, Set.disjoint_left.mpr fun x hx => ?_, fun _ => le_sSup⟩
      obtain ⟨p,hp⟩ := (Submodule.mem_iSup_of_directed _ chain.directed).mp (sSup_eq_iSup' c ▸ hx)
      exact Set.disjoint_left.mp (hc p.property) hp
  · intro M h
    have hits (H : Ideal R) (lt : M < H) : ¬ Disjoint (H : Set R) (S : Set R) :=
      fun dis => h.not_prop_of_gt lt ⟨h.1.1.trans lt.le,dis⟩
    refine ⟨Ideal.isPrime_of_maximally_disjoint M S h.1.2 hits, ?_⟩
    intro H K hH hK
    obtain ⟨s,hs,us⟩ := Set.not_disjoint_iff.mp (hits H hH)
    obtain ⟨t,ht,ut⟩ := Set.not_disjoint_iff.mp (hits K hK)
    have st := S.mul_mem us ut
    exact ⟨s,us,t,ut,hs,ht,st,H.mul_mem_right t hs,K.mul_mem_left s ht,
      fun hm => Set.disjoint_left.mp h.1.2 hm st⟩

end Arche.Lessons.Astra.ClaimsDevRingGcdPrimeCriterionWorstException1.Avoid
