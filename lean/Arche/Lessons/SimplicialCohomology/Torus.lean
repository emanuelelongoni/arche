import Arche.Lessons.SimplicialCohomology.BouquetHomology

/-! The torus with seven vertices and the bouquet of a sphere and two circles have the same
homology, but another product of the cohomology. -/
noncomputable section
namespace Arche.Lessons.SimplicialCohomology.Torus
open Arche.Lessons.Simplicial Shared CupFormula TorusProducts TorusHomology BouquetHomology

/-- Two complexes with the groups of Step 1 have isomorphic homology in every degree. -/
lemma sameGroups {V W : Type} [Finite V] [DecidableEq V] [Finite W] [DecidableEq W]
    {K : Chains.Complex V} {L : Chains.Complex W} (h : Groups K) (g : Groups L) :
    ∀ n, Nonempty ((chains ℤ K).H n ≃ₗ[ℤ] (chains ℤ L).H n)
  | 0 => ⟨h.zero.some.trans g.zero.some.symm⟩
  | 1 => ⟨h.one.some.trans g.one.some.symm⟩
  | 2 => ⟨h.two.some.trans g.two.some.symm⟩
  | n+3 => by
    have := h.high n
    have := g.high n
    exact ⟨0, 0, fun _ => Subsingleton.elim _ _, fun _ => Subsingleton.elim _ _⟩

/-- top.cohomology.torus.proof. The complexes `torus` and `bouquet` have the same integral
homology. Their products differ, whatever directions of the edges are used, and no bijective
additive maps in degrees 1 and 2 carry one product to the other. -/
theorem torus_bouquet :
    (∀ n, Nonempty (Chains.H ℤ torus false (n+1) ≃ₗ[ℤ] Chains.H ℤ bouquet false (n+1))) ∧
    (∃ x y : (chains ℚ torus).HC 1, ∀ o : Directions torus,
      prod o (show 1 + 1 = 2 from rfl) x y ≠ 0) ∧
    (∀ (o : Directions bouquet) (x y : (chains ℚ bouquet).HC 1),
      prod o (show 1 + 1 = 2 from rfl) x y = 0) ∧
    ∀ (o : Directions torus) (o' : Directions bouquet),
      ¬ ∃ φ : ∀ n, (chains ℚ torus).HC n ≃+ (chains ℚ bouquet).HC n,
        ∀ x y : (chains ℚ torus).HC 1, φ 2 (prod o (show 1 + 1 = 2 from rfl) x y) =
          prod o' (show 1 + 1 = 2 from rfl) (φ 1 x) (φ 1 y) := by
  have a : ∀ o : Directions torus, prod o (show 1 + 1 = 2 from rfl)
      (Cx.ccl (f ℚ)) (Cx.ccl (g ℚ)) ≠ 0 := product_torus (by norm_num)
  refine ⟨fun n => ?_, ⟨_, _, a⟩, product_bouquet ℚ, fun o o' ⟨φ, h⟩ => a o ?_⟩
  · obtain ⟨e⟩ := sameGroups torus_groups bouquet_groups n
    exact ⟨(bridge ℤ torus n).trans (e.trans (bridge ℤ bouquet n).symm)⟩
  · apply (φ 2).injective
    rw [h, product_bouquet, map_zero]
end Arche.Lessons.SimplicialCohomology.Torus
