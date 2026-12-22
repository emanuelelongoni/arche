import Arche.Lessons.Rings.Splitting

namespace Arche.RingSplitting

variable {R : Type*} [Ring R] {I J : Ideal R} [I.IsTwoSided] [J.IsTwoSided]

theorem annihilatorTests (s : Split I J) (r : R) :
    (r ∈ J ↔ ∀ i ∈ I, r * i = 0) ∧ (r ∈ J ↔ ∀ i ∈ I, i * r = 0) := by
  -- Step 1. Both mixed products lie in the zero intersection.
  have products (hr : r ∈ J) (i : R) (hi : i ∈ I) := mixed s hi hr
  obtain ⟨e, he, f, hf, u⟩ := s.1 1
  refine ⟨⟨fun hr i hi => (products hr i hi).2, ?_⟩,
          ⟨fun hr i hi => (products hr i hi).1, ?_⟩⟩
  · -- Step 2. Multiply by the identity on the right.
    intro h
    have eq : r = r * f := calc
      r = r * (e + f) := by rw [u, mul_one]
      _ = r * e + r * f := mul_add _ _ _
      _ = r * f := by rw [h e he, zero_add]
    rw [eq]
    exact J.mul_mem_left r hf
  · -- Step 3. Multiply by the same identity on the left.
    intro h
    have eq : r = f * r := calc
      r = (e + f) * r := by rw [u, one_mul]
      _ = e * r + f * r := add_mul _ _ _
      _ = f * r := by rw [h e he, zero_add]
    rw [eq]
    exact J.mul_mem_right r hf

-- Step 4. Both complements have the same membership test against I.
theorem complementUnique (s : Split I J) {J' : Ideal R} [J'.IsTwoSided]
    (s' : Split I J') : J' = J := by
  ext r
  exact (annihilatorTests s' r).1.trans (annihilatorTests s r).1.symm

-- Step 5. Every element of a proposed complement kills 2, leaving 1 even.
theorem twoNoComplement : ¬ ∃ J : Ideal ℤ, Split (Ideal.span {2}) J := by
  rintro ⟨J, s⟩
  have vanish (r : ℤ) (hr : r ∈ J) : r = 0 := by
    have h : r * 2 = 0 := (mixed s (Ideal.subset_span (Set.mem_singleton 2)) hr).2
    exact (mul_eq_zero.mp h).resolve_right (by decide)
  obtain ⟨x, hx, y, hy, eq⟩ := s.1 1
  rw [vanish y hy, add_zero] at eq
  rw [eq, Ideal.mem_span_singleton] at hx
  exact (by decide : ¬ (2 : ℤ) ∣ 1) hx

/-- All conclusions of ring.split.complement-unique, including the independent example. -/
theorem complementUniqueCertificate :
    (∀ (I J : Ideal R) [I.IsTwoSided] [J.IsTwoSided], Split I J →
      (∀ r : R, (r ∈ J ↔ ∀ i ∈ I, r * i = 0) ∧ (r ∈ J ↔ ∀ i ∈ I, i * r = 0)) ∧
      (∀ J' : Ideal R, J'.IsTwoSided → Split I J' → J' = J)) ∧
    (¬ ∃ J : Ideal ℤ, Split (Ideal.span {2}) J) := by
  refine ⟨?_, twoNoComplement⟩
  intro I J _ _ s
  refine ⟨annihilatorTests s, ?_⟩
  intro J' _ s'
  exact complementUnique s s'

#print axioms annihilatorTests
#print axioms complementUnique
#print axioms twoNoComplement
#print axioms complementUniqueCertificate

end Arche.RingSplitting
