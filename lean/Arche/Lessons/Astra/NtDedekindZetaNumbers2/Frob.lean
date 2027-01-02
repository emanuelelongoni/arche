import Arche.Lessons.Astra.NtDedekindZetaNumbers2.Shared
import Arche.Lessons.Frobenius.Element

namespace Arche.Lessons.Astra.NtDedekindZetaNumbers2.Frob
noncomputable section
open _root_.MeasureTheory Set Filter Topology Function Metric
open scoped Real ENNReal
open Arche.Lessons.Astra.NtDedekindZetaNumbers2.Shared
open NumberField Module Polynomial Ideal IsDedekindDomain
open scoped Classical IntermediateField
open Arche.Lessons.Frobenius

variable {L : Type*} [Field L] [NumberField L] [IsGalois ℚ L]
    {p : ℕ} [Fact p.Prime]

/-- At an unramified prime, count ideals using g·e·f and the order
of Frobenius. This uses exactly the notion of splitting in Bauer's theorem. -/
theorem splits_iff (Q : Ideal (𝓞 L)) [Q.IsPrime] (hQ : (p : 𝓞 L) ∈ Q)
    (u : Q.inertia Gal(L/ℚ) = ⊥) {σ : Gal(L/ℚ)} (v : IsArithFrobAt ℤ σ Q) :
    splitsIn L p ↔ σ = 1 := by
  have E := Element.efg Q hQ
  rw [← Element.card_inertia Q hQ,u,Subgroup.card_bot,one_mul,
      ← ((Element.partA Q hQ u).2 σ v).1] at E
  rw [splitsIn,← orderOf_eq_one_iff]
  constructor
  · intro h
    rw [h] at E
    exact Nat.eq_of_mul_eq_mul_left finrank_pos (E.trans (Nat.mul_one _).symm)
  · intro h; rwa [h,mul_one] at E

theorem split_factorization (Q : Ideal (𝓞 L)) [Q.IsPrime] (hQ : (p : 𝓞 L) ∈ Q)
    (u : Q.inertia Gal(L/ℚ) = ⊥) :
    splitsIn L p ↔ ∃ T : Finset (Ideal (𝓞 L)), T.card = finrank ℚ L ∧
        (∀ P ∈ T, P.IsPrime) ∧ Ideal.span {(p : 𝓞 L)} = ∏ P ∈ T, P := by
  obtain ⟨σ,v,_⟩ := (Element.partA Q hQ u).1
  exact (splits_iff Q hQ u v).trans (Element.partD Q hQ u v).symm

/-- A prime which splits completely has trivial inertia at every prime above it. -/
theorem unramified (Q : Ideal (𝓞 L)) [Q.IsPrime] (hQ : (p : 𝓞 L) ∈ Q)
    (h : splitsIn L p) : Q.inertia Gal(L/ℚ) = ⊥ := by
  have E := Element.efg Q hQ
  rw [splitsIn] at h
  rw [h] at E
  have t := Nat.eq_of_mul_eq_mul_left finrank_pos (E.trans (Nat.mul_one _).symm)
  apply Subgroup.eq_bot_of_card_eq
  rw [Element.card_inertia Q hQ]
  exact Nat.eq_one_of_mul_eq_one_right t

variable {K : Type*} [Field K] [NumberField K] [IsGalois ℚ K] [Algebra K L]

theorem below (h : splitsIn L p) : splitsIn K p := by
  obtain ⟨Q,_,hQ⟩ := Element.exists_prime L p
  have u := unramified Q hQ h
  obtain ⟨σ,v,_⟩ := (Element.partA Q hQ u).1
  have a := (splits_iff Q hQ u v).mp h
  obtain ⟨m,w⟩ := Element.restrict (K := K) Q hQ v
  apply (splits_iff _ m (Element.unramified_below Q hQ u) w).mpr
  rw [a]
  exact map_one (AlgEquiv.restrictNormalHom K)
end
end Arche.Lessons.Astra.NtDedekindZetaNumbers2.Frob
