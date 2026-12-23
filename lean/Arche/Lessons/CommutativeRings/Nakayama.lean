import Mathlib

namespace Arche.Lessons.CommutativeRings.Nakayama

universe v
open Submodule
variable {R : Type*} [CommRing R] {I : Ideal R}
variable {M : Type v} [AddCommGroup M] [Module R M]

private lemma detZero (rad : I ≤ Ring.jacobson R) [Module.Finite R M]
    (h : I • (⊤ : Submodule R M) = ⊤) : Subsingleton M := by
  obtain ⟨r, hr, kill⟩ := exists_sub_one_mem_and_smul_eq_zero_of_fg_of_le_smul
    I ⊤ Module.Finite.fg_top h.ge
  have unit := Ideal.isUnit_of_sub_one_mem_jacobson r (rad hr)
  have zero (x : M) : x = 0 := by
    exact (mem_bot R).mp ((⊥ : Submodule R M).smul_mem_iff_of_isUnit unit |>.mp
      ((mem_bot R).mpr (kill x trivial)))
  exact ⟨fun x y => (zero x).trans (zero y).symm⟩

private lemma fewestZero (rad : I ≤ Ring.jacobson R) [Module.Finite R M]
    (h : I • (⊤ : Submodule R M) = ⊤) : Subsingleton M := by
  classical
  obtain ⟨s, hs⟩ := Module.Finite.fg_top (R := R) (M := M)
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    by_cases empty : s = ∅
    · have eq : (⊥ : Submodule R M) = ⊤ := by simpa [empty] using hs
      have zero (x : M) : x = 0 := (mem_bot R).mp (eq.symm ▸ (mem_top : x ∈ (⊤ : Submodule R M)))
      exact ⟨fun x y => (zero x).trans (zero y).symm⟩
    obtain ⟨x, hx⟩ := Finset.ne_empty_iff_nonempty.mp empty
    let N := span R (↑(s.erase x) : Set M)
    have gen : R ∙ x ⊔ N = ⊤ := by
      rw [← span_insert]
      simpa only [← Finset.coe_insert, Finset.insert_erase hx] using hs
    have mem : x ∈ I • (R ∙ x) ⊔ I • N := by
      rw [← Submodule.smul_sup, gen, h]
      trivial
    obtain ⟨u, hu, v, hv, e⟩ := mem_sup.mp mem
    obtain ⟨a, ha, rfl⟩ := mem_smul_span_singleton.mp hu
    have unit : IsUnit (1 - a) := Ideal.isUnit_of_sub_one_mem_jacobson _ (rad
      (by rw [show 1 - a - 1 = -a by ring]; exact I.neg_mem ha))
    have reduced : x ∈ N := by
      apply (N.smul_mem_iff_of_isUnit unit).mp
      rw [sub_smul, one_smul, show x - a • x = v from sub_eq_iff_eq_add'.mpr e.symm]
      exact Submodule.smul_le_right hv
    apply ih _ (Finset.erase_ssubset hx)
    rwa [sup_eq_right.mpr ((span_singleton_le_iff_mem _ _).mpr reduced)] at gen

private lemma quotientStep
    (zero : ∀ {V : Type v} [AddCommGroup V] [Module R V] [Module.Finite R V],
      I • (⊤ : Submodule R V) = ⊤ → Subsingleton V)
    [Module.Finite R M] (N : Submodule R M) (h : N ⊔ I • ⊤ = ⊤) : N = ⊤ := by
  have full := (map_mkQ_eq_top N _).mpr h
  rw [map_smul'', Submodule.map_top, LinearMap.range_eq_top.mpr N.mkQ_surjective] at full
  have hz := zero full
  exact Submodule.Quotient.subsingleton_iff.mp hz

/-- ring.comm.nakayama.proof-by-a-determinant -/
theorem determinant (rad : I ≤ Ring.jacobson R) [Module.Finite R M] :
    (I • (⊤ : Submodule R M) = ⊤ → Subsingleton M) ∧
    ∀ N : Submodule R M, N ⊔ I • ⊤ = ⊤ → N = ⊤ :=
  ⟨detZero rad, quotientStep (fun h => detZero rad h)⟩

/-- ring.comm.nakayama.proof-by-fewest-generators -/
theorem fewest (rad : I ≤ Ring.jacobson R) [Module.Finite R M] :
    (I • (⊤ : Submodule R M) = ⊤ → Subsingleton M) ∧
    ∀ N : Submodule R M, N ⊔ I • ⊤ = ⊤ → N = ⊤ :=
  ⟨fewestZero rad, quotientStep (fun h => fewestZero rad h)⟩

end Arche.Lessons.CommutativeRings.Nakayama
