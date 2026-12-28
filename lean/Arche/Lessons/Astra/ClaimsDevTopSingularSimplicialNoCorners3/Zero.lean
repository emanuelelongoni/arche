import Arche.Lessons.Singular.Homotopy

namespace Arche.Lessons.Astra.ClaimsDevTopSingularSimplicialNoCorners3.Zero

open Arche.Lessons.Singular
open Chains Pairs

theorem vanish {X : Type} [TopologicalSpace X] (x : X)
    (h : (ContinuousMap.id X).Homotopic (ContinuousMap.const X x))
    (n : ℕ) (hn : 0 < n) : Subsingleton (HAbs ℤ X n) := by
  have empty : (within ℤ (∅ : Set X)).S n = ⊥ := by
    change Finsupp.supported ℤ ℤ {σ : C(Δ n, X) | ∀ t, σ t ∈ (∅ : Set X)} = ⊥
    have e : {σ : C(Δ n, X) | ∀ t, σ t ∈ (∅ : Set X)} = ∅ :=
      Set.eq_empty_of_forall_notMem fun _ hs => hs (corner ⟨0, hn⟩)
    rw [e, Finsupp.supported_empty]
  have red := Homotopy.partC (R := ℤ) x h (n+1)
  suffices ∀ y : HAbs ℤ X n, y = 0 from ⟨fun a b => (this a).trans (this b).symm⟩
  intro y
  obtain ⟨z, hz, rfl⟩ := rep y
  have hr : z ∈ Z (all (Sing ℤ X)) (Pairs.none _) (n+1) := by
    refine ⟨hz.1, ?_⟩
    have hd : (Sing ℤ X).d n z ∈ (within ℤ (∅ : Set X)).S n := hz.2
    rw [empty] at hd
    exact hd
  have hb := (cls_zero hr).mp (red.elim _ 0)
  obtain ⟨a, ha, b, hbb, he⟩ := mem_B.mp hb
  exact (cls_zero hz).mpr (mem_B.mpr ⟨a, ha, b, none_le _ _ hbb, he⟩)

end Arche.Lessons.Astra.ClaimsDevTopSingularSimplicialNoCorners3.Zero
