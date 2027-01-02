import Arche.Lessons.Astra.ClaimsDevRingFactoringCapelliMinusFour1.Shared
import Mathlib.FieldTheory.KummerPolynomial

set_option autoImplicit false

namespace Arche.Lessons.Astra.ClaimsDevRingFactoringCapelliMinusFour1.Tower

open Polynomial IntermediateField Arche.Lessons.Next.N1Factoring.Capelli

/-- A root in any extension gives the power basis in its own generated field.
The tower argument then rules out factors of degree below q m. -/
theorem tower {K L : Type*} [Field K] [Field L] [Algebra K L] {q m : ℕ} {a : K} {b : L}
    (hq : Irreducible (X^q - C a : K[X])) (hb : b^q = algebraMap K L a)
    (hm : Irreducible (X^m - C (AdjoinSimple.gen K b) : K⟮b⟯[X])) :
    Irreducible (X^(q*m) - C a : K[X]) := by
  have pq := Nat.pos_of_ne_zero (ne_zero_of_irreducible_X_pow_sub_C hq)
  have pm := Nat.pos_of_ne_zero (ne_zero_of_irreducible_X_pow_sub_C hm)
  obtain ⟨eq,B,powers⟩ := Shared.root_basis pq.ne' hq hb
  exact lift_irreducible pq pm B powers eq hm

/-- The two cubic steps for 2, using the odd norm argument for the second. -/
theorem nine : Irreducible (X^9 - C (2 : ℚ)) := by
  have cond : Conditions (2 : ℚ) (3*3) := by
    refine ⟨?_, fun h => absurd h (by decide)⟩
    rintro q hq _ ⟨v,hv⟩
    exact hq.not_dvd_one (dvd_exponent (m := 1) (by rwa [pow_one] : (2:ℚ)^1 = v^q))
  have : Fact (Irreducible (X^3 - C (2 : ℚ))) :=
    ⟨prime_exponent (by decide) (cond.1 3 (by decide) (by decide))⟩
  obtain ⟨hb,B,powers⟩ := quotient_basis (a := (2 : ℚ)) (q := 3) (by decide)
  have inh := odd_step (by decide) B powers hb cond
  exact lift_irreducible (by decide) (n' := 3) (by decide) B powers hb
    (prime_exponent (by decide) (inh.1 3 (by decide) dvd_rfl))

theorem certificate {K L : Type*} [Field K] [Field L] [Algebra K L] :
    Irreducible (X^9 - C (2 : ℚ)) ∧
    ∀ (q m : ℕ) (a : K) (b : L), Irreducible (X^q - C a : K[X]) →
      b^q = algebraMap K L a →
      Irreducible (X^m - C (AdjoinSimple.gen K b) : K⟮b⟯[X]) →
      Irreducible (X^(q*m) - C a : K[X]) :=
  ⟨nine, fun _ _ _ _ => tower⟩

end Arche.Lessons.Astra.ClaimsDevRingFactoringCapelliMinusFour1.Tower
