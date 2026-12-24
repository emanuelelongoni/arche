import Mathlib

namespace Arche.Lessons.CommutativeRings.NoetherianModules

open Submodule
variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M] [IsNoetherianRing R]

private lemma subfinite (U : Submodule R M) (hu : U.FG) :
    ∀ N : Submodule R M, N ≤ U → N.FG := by
  classical
  induction U, hu using fg_sup_span_induction with
  | bot =>
    intro N h
    rw [eq_bot_iff.mpr h]
    exact fg_bot
  | sup V x _ ih =>
    intro N hn
    let f : R →ₗ[R] M := LinearMap.toSpanSingleton R M x
    let I : Ideal R := (N ⊔ V).comap f
    obtain ⟨s, fs, hs⟩ := fg_def.mp I.fg_of_isNoetherianRing
    have lifts (r : s) : ∃ y ∈ N, f r.val - y ∈ V := by
      have hr : f r.val ∈ N ⊔ V := (show r.val ∈ I by
        rw [← hs]
        exact subset_span r.property)
      obtain ⟨y, hy, z, hz, e⟩ := mem_sup.mp hr
      exact ⟨y, hy, by rw [← e, add_sub_cancel_left]; exact hz⟩
    choose y hy diff using lifts
    let Y := span R (Set.range y)
    have sub : Y ≤ N := span_le.mpr (by rintro _ ⟨r, rfl⟩; exact hy r)
    -- The same coefficients on the lifts give a representative modulo V.
    have comb : I ≤ (Y ⊔ V).comap f := by
      rw [← hs]
      apply span_le.mpr
      intro r hr
      exact mem_sup.mpr ⟨y ⟨r, hr⟩, subset_span (Set.mem_range_self _), _,
        diff ⟨r, hr⟩, by abel⟩
    have eq : N = Y ⊔ (N ⊓ V) := by
      refine le_antisymm ?_ (sup_le sub inf_le_left)
      intro w hw
      obtain ⟨m, hm, z, hz, e⟩ := mem_sup.mp (hn hw)
      obtain ⟨r, rfl⟩ := mem_span_singleton.mp hz
      have form : m + f r = w := e
      have hr : r ∈ I := mem_sup.mpr ⟨w, hw, -m, V.neg_mem hm,
        by rw [← form]; abel⟩
      obtain ⟨t, ht, v, hv, he⟩ := mem_sup.mp (show f r ∈ Y ⊔ V from comb hr)
      have rem : w - t ∈ V := by
        rw [← form, ← he, show m + (t + v) - t = m + v by abel]
        exact V.add_mem hm hv
      exact mem_sup.mpr ⟨t, ht, w - t, ⟨N.sub_mem hw (sub ht), rem⟩,
        by abel⟩
    have inter := ih (N ⊓ V) inf_le_right
    have : Finite s := fs
    rw [eq]
    exact (fg_span (Set.finite_range y)).sup inter

/-- ring.comm.noetherian-modules.proof -/
theorem finiteAndStable [Module.Finite R M] :
    (∀ N : Submodule R M, N.FG) ∧
    ∀ c : ℕ →o Submodule R M, ∃ n, ∀ m ≥ n, c n = c m := by
  have fg (N : Submodule R M) := subfinite ⊤ Module.Finite.fg_top N le_top
  refine ⟨fg, fun c => ?_⟩
  obtain ⟨n, e⟩ := (fg (⨆ i, c i)).stabilizes_of_iSup_eq c rfl
  exact ⟨n, fun m hm => le_antisymm (c.monotone hm) ((le_iSup c m).trans e.le)⟩

end Arche.Lessons.CommutativeRings.NoetherianModules
