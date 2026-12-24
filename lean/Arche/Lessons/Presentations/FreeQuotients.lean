import Arche.Lessons.Presentations.Maltsev
import Arche.Lessons.Trees.BaumslagSolitar

namespace Arche.Lessons.Presentations.FreeQuotients
open Matrix
open Arche.Lessons.Trees.BaumslagSolitar (BS a t relation nonHopfian)

/-- The cited theorem `grp.free.hopfian`: a finitely generated group whose elements are separated by
finite quotients has no surjective endomorphism with a kernel. A homomorphism to a finite group `Q`
is one of finitely many, so it factors through `φ`. -/
theorem hopfian.{v, w} {G : Type w} [Group G] (fg : Group.FG G)
    (sep : ∀ g : G, g ≠ 1 → ∃ (Q : Type v) (_ : Group Q) (_ : Finite Q) (p : G →* Q), p g ≠ 1)
    (φ : G →* G) (sur : Function.Surjective φ) : Function.Injective φ := by
  rw [injective_iff_map_eq_one]
  intro x hx
  by_contra ne
  obtain ⟨Q, _, _, p, hp⟩ := sep x ne
  obtain ⟨S, hS⟩ := Group.isMulFG_iff.mp fg
  have : Finite (G →* Q) := by
    refine Finite.of_injective (β := S → Q) (fun q s => q s) fun q r h => ?_
    exact MonoidHom.eq_of_eqOn_dense hS fun s hs => congrFun h ⟨s, hs⟩
  have inj : Function.Injective fun q : G →* Q => q.comp φ := fun q r h =>
    (MonoidHom.cancel_right sur).mp h
  obtain ⟨q, hq⟩ := Finite.surjective_of_injective inj p
  apply hp
  rw [← hq]
  simp [hx]

/-- Step 1. A surjective endomorphism of a finitely generated group of matrices is injective. -/
theorem injective {n : ℕ} {K : Type*} [Field K] (G : Subgroup (GL (Fin n) K)) (fg : G.FG)
    (φ : G →* G) (sur : Function.Surjective φ) : Function.Injective φ :=
  hopfian fg (Maltsev.malcev G fg) φ sur

/-- Step 2. The group with the generators `a`, `b` and the relation `b a² b⁻¹ = a³` is not isomorphic
to a group of matrices over a field. In the imported certificate `b` has the name `t`. -/
theorem notLinear (n : ℕ) (K : Type*) [Field K] (H : Subgroup (GL (Fin n) K)) :
    IsEmpty (BS ≃* H) := by
  refine ⟨fun e => ?_⟩
  obtain ⟨f, -, -, sur, ninj⟩ := nonHopfian
  have fgB : Group.FG BS := Group.isMulFG_iff_finite.mpr
    ⟨_, Set.finite_range _, PresentedGroup.closure_range_of _⟩
  have fgH : H.FG := IsMulFG.of_surjective e e.surjective
  have := injective H fgH ((e.toMonoidHom.comp f).comp e.symm.toMonoidHom)
    ((e.surjective.comp sur).comp e.symm.surjective)
  apply ninj
  intro x y h
  have h' := @this (e x) (e y) (by simp [h])
  exact e.injective h'

/-- x.grp.presentations.free-quotients.solution. -/
theorem solution (n : ℕ) (K : Type*) [Field K] :
    (∀ G : Subgroup (GL (Fin n) K), G.FG → ∀ φ : G →* G,
      Function.Surjective φ → Function.Injective φ) ∧
    ∀ H : Subgroup (GL (Fin n) K), IsEmpty (BS ≃* H) :=
  ⟨injective, notLinear n K⟩

end Arche.Lessons.Presentations.FreeQuotients
