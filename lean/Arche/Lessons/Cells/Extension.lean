import Arche.Lessons.Cells.Skeleton
import Arche.Lessons.Cells.Reattach

/-! The four parts of `top.cells.extension`. The skeleton `X^n` is `C.sk (n + 1)`, a subcomplex `A` is
a closed set of cells with the union `A.carrier`, and `C.cell x` is the open cell that contains `x`. -/

set_option autoImplicit false

namespace Arche.Lessons.Cells.Extension
open Topology ContinuousMap
open Arche.Lessons.Cells.Complex
open scoped unitInterval
universe u v

/-- top.cells.extension.proof. Parts (a) to (d). -/
theorem certificate :
    -- (a) a compact set meets finitely many open cells and lies in a skeleton
    (∀ (X : Type u) [TopologicalSpace X] (C : CW.{u, v} X) (K : Set X), IsCompact K →
      (C.cell '' K).Finite ∧ ∃ n, K ⊆ C.sk (n + 1)) ∧
    -- (b) homotopies extend from a subcomplex
    (∀ (X Y : Type u) [TopologicalSpace X] [TopologicalSpace Y] (C : CW.{u, v} X) (A : C.Sub)
      (f : C(X, Y)) (h : C(A.carrier × I, Y)), (∀ a, h (a, 0) = f a.1) →
      ∃ H : C(X × I, Y), (∀ x, H (x, 0) = f x) ∧ ∀ (a : A.carrier) t, H (a.1, t) = h (a, t)) ∧
    -- (c) a complex of dimension at most `n` can be moved into the `n`-skeleton
    (∀ (X P : Type u) [TopologicalSpace X] [TopologicalSpace P] (C : CW.{u, v} X) (B : CW.{u, v} P)
      (Q : B.Sub) (n : ℕ), (∀ c : (Σ n, B.Cell n), c.1 ≤ n) → ∀ g : C(P, X),
      (∀ q ∈ Q.carrier, g q ∈ C.sk (n + 1)) →
      ∃ g₁ : C(P, X), g.HomotopicRel g₁ Q.carrier ∧ ∀ p, g₁ p ∈ C.sk (n + 1)) ∧
    -- (d) homotopic attaching maps
    (∀ (Y : Type u) [TopologicalSpace Y] (n : ℕ) (φ ψ : C(S n, Y)), φ.Homotopic ψ →
      ∃ e : Reattach.Att φ ≃ₕ Reattach.Att ψ, ∀ y, e (Reattach.base φ y) = Reattach.base ψ y) ∧
    -- (d) a homotopy equivalence of the bases
    (∀ (Y Y' : Type u) [TopologicalSpace Y] [TopologicalSpace Y'] (n : ℕ) (φ : C(S n, Y))
      (w : Y ≃ₕ Y'), ∃ e : Reattach.Att φ ≃ₕ Reattach.Att (w.toFun.comp φ),
      ∀ y, e (Reattach.base φ y) = Reattach.base _ (w y)) :=
  ⟨fun _ _ C _ hK => ⟨Skeleton.compact_cells C hK, Skeleton.compact_skeleton C hK⟩,
    fun _ _ _ _ C A f h h0 => Skeleton.homotopy_extends C A f h h0,
    fun _ _ _ _ C B Q _ dim g hg => Skeleton.into_skeleton B Q dim C g hg,
    fun _ _ _ _ _ h => Reattach.homotopic_attaching h,
    fun _ _ _ _ _ φ w => Reattach.equivalence_extends w φ⟩

end Arche.Lessons.Cells.Extension
