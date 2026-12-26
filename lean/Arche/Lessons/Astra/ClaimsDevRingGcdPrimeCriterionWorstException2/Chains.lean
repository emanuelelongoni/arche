import Mathlib

open Filter Topology Set
namespace Arche.Lessons.Astra.ClaimsDevRingGcdPrimeCriterionWorstException2.Chains

private def e (n : ℕ) : ℕ → ℤ := fun i => if i < n then 1 else 0
private def I (n : ℕ) := Ideal.span {e n}

private lemma monoI : Monotone I := by
  intro m n h
  apply (Ideal.span_singleton_le_iff_mem _).mpr
  apply Ideal.mem_span_singleton.mpr
  refine ⟨e m, ?_⟩
  ext i
  by_cases hi : i < m
  · simp [e, hi, hi.trans_le h]
  · simp [e,hi]

theorem survives :
    (∀ (R : Type*) [CommRing R] (C : Set (Ideal R)), C.Nonempty → IsChain (· ≤ ·) C →
      (∀ x, x ∈ sSup C ↔ ∃ J ∈ C, x ∈ J) ∧
      ((∀ J ∈ C, (5:R) ∉ J) → (5:R) ∉ sSup C) ∧
      ((∀ J ∈ C, J ≠ ⊤) → sSup C ≠ ⊤) ∧
      (∀ a : R, (∀ J ∈ C, a ∈ J) → a ∈ sSup C)) ∧
    (∃ C : Set (Ideal (ℕ → ℤ)), C.Nonempty ∧ IsChain (· ≤ ·) C ∧
      (∀ J ∈ C, J.IsPrincipal) ∧ ¬ (sSup C).IsPrincipal) := by
  constructor
  · intro R _ C hc h
    have mem (x : R) : x ∈ sSup C ↔ ∃ J ∈ C, x ∈ J :=
      Submodule.mem_sSup_of_directed hc h.directedOn
    refine ⟨mem, ?_, ?_, ?_⟩
    · intro h5 hm
      obtain ⟨J,hJ,hj⟩ := (mem 5).mp hm
      exact h5 J hJ hj
    · intro ht he
      obtain ⟨J,hJ,hj⟩ := (mem 1).mp (by simp [he])
      exact ht J hJ ((Ideal.eq_top_iff_one J).mpr hj)
    · intro a ha
      obtain ⟨J,hJ⟩ := hc
      exact (mem a).mpr ⟨J,hJ,ha J hJ⟩
  · refine ⟨Set.range I, Set.range_nonempty _, monoI.isChain_range, ?_, ?_⟩
    · rintro _ ⟨n,rfl⟩
      exact ⟨e n,rfl⟩
    · rintro ⟨g,hg⟩
      change sSup (Set.range I) = Ideal.span {g} at hg
      have hm : g ∈ sSup (Set.range I) := by rw [hg]; exact Ideal.mem_span_singleton_self g
      obtain ⟨_,⟨n,rfl⟩,hn⟩ := (Submodule.mem_sSup_of_directed
        (Set.range_nonempty I) monoI.isChain_range.directedOn).mp hm
      have hle : sSup (Set.range I) ≤ I n := by
        rw [hg]; exact (Ideal.span_singleton_le_iff_mem _).mpr hn
      have hmem : e (n+1) ∈ I n :=
        (le_sSup (Set.mem_range_self (f := I) (n+1)) |>.trans hle)
          (Ideal.mem_span_singleton_self _)
      obtain ⟨z,hz⟩ := Ideal.mem_span_singleton.mp hmem
      have := congrFun hz n
      simp [e] at this

end Arche.Lessons.Astra.ClaimsDevRingGcdPrimeCriterionWorstException2.Chains
