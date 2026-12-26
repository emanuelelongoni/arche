import Arche.Lessons.Next.N1Circle.Carlitz

namespace Arche.Lessons.Astra.ClaimsDevRingFactorsCarlitzBlackBeads1.Lengths

open Ideal UniqueFactorizationMonoid Arche.Lessons.Next.N1Circle.Carlitz

variable {R : Type*} [CommRing R] [IsDedekindDomain R]

open Classical in
/-- Count prime ideals with multiplicity. A unit in front of the factorisation is allowed. -/
theorem m2 (a : R) (ha : ¬ IsUnit a) (T : Multiset (Ideal R))
    (hT : ∀ P ∈ T, Prime P) (h : span {a} = T.prod) :
    (Irreducible a ↔ ∀ U ≤ T, U ≠ 0 → U ≠ T → ¬ ∃ b : R, U.prod = span {b}) ∧
    (ENat.card (Classes R) ≤ 2 → ∀ s : Multiset R, (∀ x ∈ s, Irreducible x) →
      Associated s.prod a →
      Even (T.filter fun P => cls P ≠ 1).card ∧
      s.card = (T.filter fun P => cls P = 1).card + (T.filter fun P => cls P ≠ 1).card / 2) := by
  have h0 : T ≠ 0 := by
    rintro rfl
    exact ha (span_singleton_eq_top.mp (by simpa [one_eq_top] using h))
  constructor
  · rw [step2 hT h0 h]
    refine forall_congr' fun U => forall_congr' fun hU => ?_
    have hu : U.prod ≠ 0 := prod_ne_zero' (fun P hP => hT P (Multiset.mem_of_le hU hP))
    simp only [Ne, cls_eq_one_iff hu]
  intro hG s hs he
  -- Extract the bound used in Carlitz.step3 to keep the actual length.
  have hB (x : R) (hx : Irreducible x) : otherCount (span {x}) ≤ 2 := by
    classical
    rcases irreducible_shape hx with ⟨-, h5⟩ | ⟨-, h5, h6, h7⟩
    · omega
    · have hx0 : span {x} ≠ (0 : Ideal R) := by simpa using hx.ne_zero
      obtain ⟨U, hU, hU2⟩ := exists_part h6
      obtain ⟨P, Q, rfl⟩ := Multiset.card_eq_two.1 hU2
      have hP : P ∈ normalizedFactors (span {x}) := Multiset.mem_of_le hU (by simp)
      have hQ : Q ∈ normalizedFactors (span {x}) := Multiset.mem_of_le hU (by simp)
      have : ({P, Q} : Multiset (Ideal R)) = normalizedFactors (span {x}) := by
        by_contra hne
        refine (step2 (fun P hP => mem_prime hP) ?_ (prod_normalizedFactors_eq_self hx0).symm).1 hx
          _ hU (by simp) hne ?_
        · rintro h0; simp [h0] at hP
        · rw [Multiset.insert_eq_cons, Multiset.prod_cons, Multiset.prod_singleton,
            cls_mul (mem_prime hP).ne_zero (mem_prime hQ).ne_zero]
          exact mul_eq_one_of_card hG (h7 P hP) (h7 Q hQ)
      rw [h5, ← this, hU2]
  obtain ⟨k, h1, h2, h3⟩ := count 2 hB s hs
  unfold principalCount at h1
  unfold otherCount at h2 h3
  rw [span_singleton_eq_span_singleton.2 he, h, normalizedFactors_prod_of_prime hT] at h1 h2 h3
  exact ⟨⟨k, by omega⟩, by omega⟩

end Arche.Lessons.Astra.ClaimsDevRingFactorsCarlitzBlackBeads1.Lengths
