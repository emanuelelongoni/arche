import Mathlib.RingTheory.PrincipalIdealDomain
import Mathlib.Tactic

/-!
# One is a combination

In a principal ideal domain the irreducible elements are the prime elements, by way of an equation
`p x + a y = 1`.
-/

namespace Arche.Lessons.Next.N1Circle.Combination

variable {R : Type*} [CommRing R]

/-- The set of all `p x + a y` is an ideal. -/
def combinations (p a : R) : Ideal R where
  carrier := {z | ∃ x y, z = p * x + a * y}
  add_mem' := by
    rintro _ _ ⟨x, y, rfl⟩ ⟨x', y', rfl⟩
    exact ⟨x + x', y + y', by ring⟩
  zero_mem' := ⟨0, 0, by ring⟩
  smul_mem' := by
    rintro c _ ⟨x, y, rfl⟩
    exact ⟨c * x, c * y, by rw [smul_eq_mul]; ring⟩

/-- Step 2. If `p` is irreducible and does not divide `a`, then `1 = p x + a y`. -/
theorem one_eq [IsPrincipalIdealRing R] {p a : R} (hp : Irreducible p) (ha : ¬ p ∣ a) :
    ∃ x y, p * x + a * y = 1 := by
  obtain ⟨d, hd⟩ := (IsPrincipalIdealRing.principal (combinations p a)).principal
  have mem (z : R) : (∃ x y, z = p * x + a * y) ↔ d ∣ z := by
    rw [← Ideal.mem_span_singleton]
    exact (SetLike.ext_iff.mp hd z :)
  obtain ⟨e, he⟩ := (mem p).mp ⟨1, 0, by ring⟩
  have hda : d ∣ a := (mem a).mp ⟨0, 1, by ring⟩
  have hu : IsUnit d := by
    refine (hp.isUnit_or_isUnit he).resolve_right fun hu => ha ?_
    -- if `e` were a unit, `d` would be a multiple of `p`
    obtain ⟨e', h'⟩ := hu.exists_right_inv
    have hpd : p ∣ d := ⟨e', by rw [he, mul_assoc, h', mul_one]⟩
    exact hpd.trans hda
  obtain ⟨x, y, h⟩ := (mem 1).mpr (isUnit_iff_dvd_one.mp hu)
  exact ⟨x, y, h.symm⟩

/-- Step 3. If `p` is irreducible and divides `a b` but not `a`, then it divides `b`. -/
theorem dvd_right [IsPrincipalIdealRing R] {p a b : R} (hp : Irreducible p) (hab : p ∣ a * b)
    (ha : ¬ p ∣ a) : p ∣ b := by
  obtain ⟨x, y, h⟩ := one_eq hp ha
  have e : b = p * (b * x) + a * b * y := by linear_combination -b * h
  rw [e]
  exact dvd_add (dvd_mul_right _ _) (hab.mul_right y)

/-- **`ring.factors.pid-prime.proof-combination`**: in a principal ideal domain an element is prime
if and only if it is irreducible. -/
theorem prime_iff_irreducible (R : Type*) [CommRing R] [IsDomain R] [IsPrincipalIdealRing R]
    (a : R) : Prime a ↔ Irreducible a :=
  -- Step 1 holds in every integral domain
  ⟨fun h => h.irreducible, fun h => ⟨h.ne_zero, h.not_isUnit, fun b c hbc => by
    by_cases hb : a ∣ b
    · exact Or.inl hb
    · exact Or.inr (dvd_right h hbc hb)⟩⟩

end Arche.Lessons.Next.N1Circle.Combination
