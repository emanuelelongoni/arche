import Mathlib.Algebra.Polynomial.SpecificDegree
import Mathlib.Tactic

set_option autoImplicit false

namespace Arche.Developments.WhichPairs.Claim2

open Polynomial

/-!
Certificate for the claim `m2` of `dev.ring.factoring.quartic.which-pairs`, stated in
the section "No root, no factor?".
-/

/-- `f` is a product of two polynomials of positive degree with coefficients in `K`. -/
def SplitsOver {K : Type*} [Field K] (f : K[X]) : Prop :=
  ∃ g h : K[X], 0 < g.natDegree ∧ 0 < h.natDegree ∧ f = g * h

/-- Over a field, irreducible means: of positive degree and not a product of two polynomials of
positive degree. -/
theorem irreducible_iff_not_splitsOver {K : Type*} [Field K] (f : K[X]) :
    Irreducible f ↔ 0 < f.natDegree ∧ ¬ SplitsOver f := by
  constructor
  · intro hf
    refine ⟨hf.natDegree_pos, ?_⟩
    rintro ⟨g, h, hg, hh, rfl⟩
    rcases hf.isUnit_or_isUnit rfl with hu | hu
    · exact hg.ne' (natDegree_eq_zero_of_isUnit hu)
    · exact hh.ne' (natDegree_eq_zero_of_isUnit hu)
  · rintro ⟨hd, hn⟩
    have h0 : f ≠ 0 := by
      rintro rfl
      simp at hd
    refine ⟨fun hu => hd.ne' (natDegree_eq_zero_of_isUnit hu), ?_⟩
    intro g h hgh
    have hg0 : g ≠ 0 := by
      rintro rfl
      exact h0 (by rw [hgh, zero_mul])
    have hh0 : h ≠ 0 := by
      rintro rfl
      exact h0 (by rw [hgh, mul_zero])
    by_contra hu
    rw [not_or] at hu
    refine hn ⟨g, h, ?_, ?_, hgh⟩
    · by_contra hc
      exact hu.1 (isUnit_iff_degree_eq_zero.2
        (by rw [degree_eq_natDegree hg0, Nat.eq_zero_of_not_pos hc]; rfl))
    · by_contra hc
      exact hu.2 (isUnit_iff_degree_eq_zero.2
        (by rw [degree_eq_natDegree hh0, Nat.eq_zero_of_not_pos hc]; rfl))

/-- The claim `m2`. Over every field, a polynomial of degree `2` or `3` is irreducible exactly if it
has no root in the field. Irreducible means: of positive degree and not a product of two polynomials
of positive degree. To have a root is the same as to have a factor of degree `1`. -/
theorem certificate (K : Type*) [Field K] :
    (∀ f : K[X], f.natDegree = 2 ∨ f.natDegree = 3 →
      (Irreducible f ↔ ∀ x : K, f.eval x ≠ 0)) ∧
    (∀ f : K[X], Irreducible f ↔ 0 < f.natDegree ∧ ¬ SplitsOver f) ∧
    ∀ f : K[X], (∃ x : K, f.eval x = 0) ↔ ∃ g : K[X], g.natDegree = 1 ∧ g ∣ f := by
  refine ⟨fun f hf => ?_, irreducible_iff_not_splitsOver, fun f => ⟨?_, ?_⟩⟩
  · have h0 : f ≠ 0 := by
      rintro rfl
      simp at hf
    rw [irreducible_iff_roots_eq_zero_of_degree_le_three (by omega) (by omega),
      Multiset.eq_zero_iff_forall_notMem]
    simp [h0]
  · rintro ⟨x, hx⟩
    exact ⟨X - C x, natDegree_X_sub_C x, dvd_iff_isRoot.2 hx⟩
  · rintro ⟨g, hg, hd⟩
    have hg' : g.degree = 1 := by
      rw [degree_eq_natDegree (by rintro rfl; simp at hg), hg]
      rfl
    obtain ⟨x, hx⟩ := exists_root_of_degree_eq_one hg'
    exact ⟨x, hx.dvd hd⟩

end Arche.Developments.WhichPairs.Claim2
