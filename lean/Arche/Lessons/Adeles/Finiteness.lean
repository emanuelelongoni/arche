import Mathlib.Tactic
import Arche.Lessons.Adeles.Ideles
import Arche.Lessons.Adeles.SUnits

/-! The finite class number and the `S`-units (`nt.adeles.finiteness.proof`). The compact set `E`
with `J¹ = Kˣ E` comes from the certificate of `nt.adeles.ideles.proof`. Step 1 is in
`ClassNumber.lean`, and steps 2 to 5 are in `SUnits.lean`. -/

open IsDedekindDomain NumberField
open Arche.Lessons.Adeles.Shared
namespace Arche.Lessons.Adeles.Finiteness

variable (K : Type*) [Field K] [NumberField K]

/-- nt.adeles.finiteness.proof. (a) The group of the fractional ideals modulo the principal ones
is finite. (b) The roots of unity form a finite cyclic group. A finite set `S` of places that
contains all infinite ones consists of these and of a finite set `T` of finite places; the
`S`-units are the numbers with `|x|_v = 1` at all finite places outside of `T`, and `r = |S| - 1`. -/
theorem finiteness :
    Finite ((FractionalIdeal (nonZeroDivisors (𝓞 K)) K)ˣ ⧸ (toPrincipalIdeal (𝓞 K) K).range) ∧
    (Finite (CommGroup.torsion Kˣ) ∧ IsCyclic (CommGroup.torsion Kˣ)) ∧
    ∀ T : Finset (FinPlace K),
      ∃ b : Fin (Fintype.card (InfinitePlace K) + T.card - 1) → Kˣ,
        (∀ i, ∀ v ∉ T, ‖((b i : K) : v.adicCompletion K)‖ = 1) ∧
        ∀ u : Kˣ, (∀ v ∉ T, ‖((u : K) : v.adicCompletion K)‖ = 1) →
          ∃! zk : Kˣ × (Fin (Fintype.card (InfinitePlace K) + T.card - 1) → ℤ),
            zk.1 ∈ CommGroup.torsion Kˣ ∧ u = zk.1 * ∏ i, b i ^ zk.2 i := by
  obtain ⟨E, hE, E1, hJ⟩ := (Ideles.ideles (K := K)).2.1
  exact ⟨ClassNumber.class_finite hE hJ, SUnits.roots_finite_cyclic,
    fun T => SUnits.sunit_theorem hE E1 hJ T⟩

end Arche.Lessons.Adeles.Finiteness
