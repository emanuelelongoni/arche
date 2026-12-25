import Arche.Lessons.First.W1Sentences.Quantifiers
import Mathlib.Topology.MetricSpace.Pseudo.Defs

set_option autoImplicit false

namespace Arche.Developments.AlwaysAwake.Claim4

open Arche.Lessons.First.W1Sentences Syntax

/-!
Certificate for the claim `m4` of `dev.logic.sentences.quantifiers.always-awake`, stated in the section
"How to say no".

The laws are stated twice: for the formulas and structures of the certificate of
`logic.sentences.quantifiers`, from which these parts are taken, and for statements about the elements
of any type.
-/

universe u v w

/-- The claim `m4`. -/
theorem certificate :
    -- the two laws, the rule for a row of quantifiers (`true` stands for `∀`, `false` for `∃`), and the
    -- quantifiers with a condition `ψ`, for formulas in a structure
    (∀ (L : Language.{u, v}) (M : Type w) (_ : Nonempty M) (S : Str L M) (a : ℕ → M) (φ : Formula L),
      (∀ x, ((Formula.all x φ).not.Holds S a ↔ (Formula.ex x φ.not).Holds S a) ∧
        ((Formula.ex x φ).not.Holds S a ↔ (Formula.all x φ.not).Holds S a)) ∧
      (∀ l : List (Bool × ℕ), (Quantifiers.prefixed l φ).not.Holds S a ↔
        (Quantifiers.prefixed (l.map fun q => (!q.1, q.2)) φ.not).Holds S a) ∧
      ∀ (x : ℕ) (ψ : Formula L),
        ((Formula.all x (ψ.imp φ)).not.Holds S a ↔ (Formula.ex x (ψ.and φ.not)).Holds S a) ∧
        ((Formula.ex x (ψ.and φ)).not.Holds S a ↔ (Formula.all x (ψ.imp φ.not)).Holds S a)) ∧
    -- the same for statements about the elements of a type
    (∀ (X : Type u) (P C : X → Prop),
      ((¬ ∀ x, P x) ↔ ∃ x, ¬ P x) ∧ ((¬ ∃ x, P x) ↔ ∀ x, ¬ P x) ∧
      ((¬ ∀ x, C x → P x) ↔ ∃ x, C x ∧ ¬ P x) ∧ ((¬ ∃ x, C x ∧ P x) ↔ ∀ x, C x → ¬ P x)) ∧
    -- the sentence of the table, in the two steps of the text
    (∀ (X : Type u) (Y : Type v) (W : X → Y → Prop),
      ((¬ ∀ y, ∃ x, W x y) ↔ ∃ y, ¬ ∃ x, W x y) ∧
      ((∃ y, ¬ ∃ x, W x y) ↔ ∃ y, ∀ x, ¬ W x y)) ∧
    -- "bounded"
    (∀ f : ℝ → ℝ, (¬ ∃ b, ∀ x, |f x| ≤ b) ↔ ∀ b, ∃ x, |f x| > b) ∧
    -- "for every `ε > 0`"
    (∀ P : ℝ → Prop, (¬ ∀ ε > 0, P ε) ↔ ∃ ε > 0, ¬ P ε) ∧
    -- the definition of "continuous at `a`" is the usual one, and its denial
    (∀ (f : ℝ → ℝ) (a : ℝ),
      (ContinuousAt f a ↔ ∀ ε > 0, ∃ δ > 0, ∀ x, |x - a| < δ → |f x - f a| < ε) ∧
      ((¬ ∀ ε > 0, ∃ δ > 0, ∀ x, |x - a| < δ → |f x - f a| < ε) ↔
        ∃ ε > 0, ∀ δ > 0, ∃ x, |x - a| < δ ∧ |f x - f a| ≥ ε)) ∧
    -- "if `A` then `B`"
    ∀ A B : Prop, ¬ (A → B) ↔ A ∧ ¬ B := by
  refine ⟨fun L M _ S a φ => ?_, fun X P C => ⟨not_forall, not_exists, ?_, ?_⟩,
    fun X Y W => ⟨not_forall, exists_congr fun y => not_exists⟩, fun f => ?_, fun P => ?_,
    fun f a => ⟨?_, ?_⟩, fun A B => Classical.not_imp⟩
  · have h := Quantifiers.quantifiers S a φ
    exact ⟨h.1, h.2.2.2.1, h.2.2.2.2.2⟩
  · simp only [not_forall, exists_prop]
  · simp only [not_exists, not_and]
  · simp only [not_exists, not_forall, not_le, gt_iff_lt]
  · simp only [not_forall, exists_prop]
  · simp only [Metric.continuousAt_iff, Real.dist_eq]
  · simp only [not_forall, not_exists, not_and, not_lt, exists_prop, ge_iff_le, gt_iff_lt]

end Arche.Developments.AlwaysAwake.Claim4
