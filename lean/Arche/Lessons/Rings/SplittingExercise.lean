import Arche.Lessons.Rings.Splitting

namespace Arche.Lessons.Rings.SplittingExercise
open Arche.RingSplitting Arche.ZeroDivisors

/-- x.ring.split.roman.solution, out, back, test, repair and necessity. -/
theorem roman_exercise (R : Type*) [Ring R] :
    (∀ (I J : Ideal R) [I.IsTwoSided] [J.IsTwoSided], Split I J →
      ∃ e f : R, e + f = 1 ∧ e * e = e ∧ f * f = f ∧ e * f = 0 ∧ f * e = 0 ∧
        I = part e ∧ J = part f ∧ Identity I e ∧ Identity J f ∧ Central e ∧ Central f ∧
        (e = 0 ↔ I = ⊥) ∧ (f = 0 ↔ J = ⊥) ∧ (e ≠ 0 ∧ f ≠ 0 ↔ I ≠ ⊥ ∧ J ≠ ⊥)) ∧
    (Split (⊥ : Ideal ℤ) ⊤ ∧
    ¬ ∃ e f : ℤ, e ≠ 0 ∧ f ≠ 0 ∧ e * e = e ∧ f * f = f ∧
      e * f = 0 ∧ f * e = 0 ∧ (⊥ : Ideal ℤ) = part e ∧ ⊤ = part f) ∧
    (∀ e f : R, Pair e f → Split (part e) (part f)) ∧
    (P ≠ 0 ∧ Q ≠ 0 ∧ N ≠ 0 ∧ Pair P Q ∧
    P * N = 0 ∧ N * P = N ∧ Q * N = N ∧ N * Q = 0 ∧ P * N ≠ N * P ∧
    Split (part P) (part Q) ∧ Q ∈ part Q ∧ Q * N ∉ part Q ∧
    ¬ (part Q).IsTwoSided ∧
    coords P Q Q * coords P Q N = 0 ∧ coords P Q (Q*N) ≠ 0 ∧
    coords P Q (Q*N) ≠ coords P Q Q * coords P Q N) ∧
    (∀ e f : R, Pair e f →
      ((part e).IsTwoSided ∧ (part f).IsTwoSided ↔ Central e) ∧
      (Central e → Identity (part e) e ∧ Identity (part f) f ∧
        ∃ φ : R ≃+* part e × part f, (∀ r, φ r = coords e f r) ∧
          (∀ v, φ.symm v = v.1.val + v.2.val) ∧ (φ 1).1.val = e ∧ (φ 1).2.val = f)) ∧
    (∀ e f : R, Pair e f →
      ((∀ r s, coords e f (r*s) = coords e f r * coords e f s) ↔ Central e)) := by
  have out (I J : Ideal R) [I.IsTwoSided] [J.IsTwoSided] (s : Split I J) :=
    splitOne I J s
  have integer := zeroWitness
  have back (e f : R) (h : Pair e f) := additive h
  have test := matrixFailure
  have repair (e f : R) (h : Pair e f) :
      ((part e).IsTwoSided ∧ (part f).IsTwoSided ↔ Central e) ∧
      (Central e → Identity (part e) e ∧ Identity (part f) f ∧
        ∃ φ : R ≃+* part e × part f, (∀ r, φ r = coords e f r) ∧
          (∀ v, φ.symm v = v.1.val + v.2.val) ∧ (φ 1).1.val = e ∧ (φ 1).2.val = f) := by
    refine ⟨criterion h, fun ce => ?_⟩
    have hf : f = 1 - e := eq_sub_iff_add_eq.mpr ((add_comm f e).trans h.sum)
    subst f
    exact (ringProduct h.ee ce).2.2.2.2
  have necessity (e f : R) (h : Pair e f) := separateIff h
  refine ⟨?_, integer, back, test, repair, necessity⟩
  intro I J _ _ s
  obtain ⟨e, f, u, ee, ff, ef, fe, i, j, ie, jf, ce, cf, ze, zf⟩ := out I J s
  exact ⟨e, f, u, ee, ff, ef, fe, i, j, ie, jf, ce, cf, ze, zf, and_congr ze.not zf.not⟩

end Arche.Lessons.Rings.SplittingExercise
