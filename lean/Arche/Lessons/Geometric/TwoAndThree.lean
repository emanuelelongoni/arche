import Mathlib
import Arche.Lessons.Trees.BaumslagSolitar
import Arche.Lessons.Trees.Higman

namespace Arche.Lessons.Geometric.TwoAndThree

def RF (G : Type) [Group G] := ∀ g : G, g ≠ 1 →
  ∃ (Q : Type) (_ : Group Q) (_ : Finite Q) (p : G →* Q), p g ≠ 1

-- The finite-generator Hopfian argument specialised to the presentation.
lemma hopf {I : Type} [Finite I] {r : Set (FreeGroup I)}
    (h : RF (PresentedGroup r)) (f : PresentedGroup r →* PresentedGroup r)
    (hf : Function.Surjective f) : Function.Injective f := by
  intro x y he
  by_contra hn
  obtain ⟨Q, gQ, hQ, p, hp⟩ := h (x*y⁻¹) (mt mul_inv_eq_one.mp hn)
  let T := PresentedGroup r →* Q
  have : Finite T := Finite.of_injective (fun q : T => fun i : I => q (PresentedGroup.of i))
    (fun _ _ e => PresentedGroup.ext (congrFun e))
  have hi : Function.Injective (fun q : T => q.comp f) := by
    intro a b hab
    apply DFunLike.ext
    intro z
    obtain ⟨w,rfl⟩ := hf z
    exact DFunLike.congr_fun hab w
  obtain ⟨q,rfl⟩ := Finite.injective_iff_surjective.mp hi p
  apply hp
  simp [he]

open Trees Trees.BaumslagSolitar
/-- grp.geometric.false-residually-finite.witness, both finite presentations. -/
theorem witnesses : R.Finite ∧ ¬ RF BS ∧
    (Higman.rels (id : Fin 4 → Fin 4) (· + 1)).Finite ∧ ¬ RF Higman.Hig := by
  obtain ⟨f,_,_,hs,hn⟩ := nonHopfian
  refine ⟨Set.finite_singleton _, fun h => hn (hopf h f hs), Set.finite_range _, ?_⟩
  intro h
  have := Higman.infiniteHig
  obtain ⟨u,hu⟩ := exists_ne (1 : Higman.Hig)
  obtain ⟨Q,gQ,hQ,p,hp⟩ := h u hu
  exact hp (by rw [Higman.trivialImage p]; rfl)
end Arche.Lessons.Geometric.TwoAndThree
