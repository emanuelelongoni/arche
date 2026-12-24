import Mathlib

namespace Arche.Lessons.CommutativeRings.ArtinRees

open PolynomialModule Ideal.Filtration
variable {R M : Type*} [CommRing R] [IsNoetherianRing R]
  [AddCommGroup M] [Module R M] [Module.Finite R M]

set_option backward.isDefEq.respectTransparency.types false in
omit [IsNoetherianRing R] [Module.Finite R M] in
private theorem bounded (I : Ideal R) (F : I.Filtration M) (fg : F.submodule.FG) :
    ∃ c : ℕ, F.submodule = Submodule.span (reesAlgebra I)
      (⋃ i ≤ c, single R i '' (F.N i : Set M)) := by
  classical
  -- Taking a bound instead of a maximum includes the zero module.
  have h : ∃ c : ℕ, F.submodule = Submodule.span (reesAlgebra I)
      (⋃ i ≤ c, single R i '' (F.N i : Set M)) := by
    refine fg.stabilizes_of_iSup_eq
      ⟨fun n => Submodule.span _ (⋃ i ≤ n, single R i '' (F.N i : Set M)), ?_⟩ ?_
    · intro n m e
      rw [Submodule.span_le, Set.iUnion₂_subset_iff]
      intro i hi
      refine Set.Subset.trans ?_ Submodule.subset_span
      exact Set.subset_iUnion₂ (s := fun i _ => single R i '' (F.N i : Set M)) i (hi.trans e)
    · dsimp
      rw [← Submodule.span_iUnion, ← F.submodule_span_single]
      simp [Set.biUnion_le_eq_iUnion]
  exact h

omit [IsNoetherianRing R] [Module.Finite R M] in
private theorem compareTerms (I : Ideal R) (F : I.Filtration M) (c : ℕ)
    (hc : F.submodule = Submodule.span (reesAlgebra I)
      (⋃ i ≤ c, single R i '' (F.N i : Set M))) (n : ℕ) (hn : c ≤ n) :
    F.N n = I ^ (n-c) • F.N c := by
  apply le_antisymm
  · intro x hx
    have mem : single R n x ∈ F.submodule := by
      rw [← F.submodule_span_single]
      exact Submodule.subset_span (Set.mem_iUnion.mpr ⟨n,x,hx,rfl⟩)
    rw [hc] at mem
    obtain ⟨l, hl⟩ := (Finsupp.mem_span_iff_linearCombination _ _ _).mp mem
    replace hl := congrArg (fun f : PolynomialModule R M => f.coeff n) hl
    rw [coeff_single, Finsupp.single_apply, ite_eq_left rfl] at hl
    rw [← hl, Finsupp.linearCombination_apply, coeff_finsuppSum, Finsupp.sum_apply]
    apply Submodule.sum_mem _ _
    rintro ⟨_, _, ⟨d, rfl⟩, _, ⟨hd, rfl⟩, y, hy, rfl⟩ _
    dsimp only [Subtype.coe_mk]
    rw [Subalgebra.smul_def, smul_single_apply, ite_eq_left (hd.trans hn)]
    have shift := F.pow_smul_le_pow_smul (c-d) d (n-c)
    rw [show c-d + (n-c) = n-d by omega, Nat.sub_add_cancel hd] at shift
    exact shift (Submodule.smul_mem_smul ((l _).property (n-d)) hy)
  · simpa [Nat.sub_add_cancel hn] using F.pow_smul_le (n-c) c

/-- ring.comm.artin-rees.proof. Use the Rees module of the intersection filtration. -/
theorem certificate (I : Ideal R) (N : Submodule R M) :
    ∃ c : ℕ, ∀ n ≥ c, I ^ n • ⊤ ⊓ N = I ^ (n-c) • (I ^ c • ⊤ ⊓ N) := by
  have generated := reesAlgebra.fg (IsNoetherian.noetherian I)
  have : Algebra.FiniteType R (reesAlgebra I) := ⟨(reesAlgebra I).fg_top.mpr generated⟩
  have : IsNoetherianRing (reesAlgebra I) := Algebra.FiniteType.isNoetherianRing R _
  let G := I.stableFiltration (⊤ : Submodule R M)
  let F := G ⊓ I.trivialFiltration N
  -- For M* the degree bound is zero, so generators of M suffice.
  have constants : G.submodule = Submodule.span (reesAlgebra I)
      (single R 0 '' (G.N 0 : Set M)) := by
    have e := (G.submodule_eq_span_le_iff_stable_ge 0).mpr (by
      intro n _
      change I • (I ^ n • (⊤ : Submodule R M)) = I ^ (n+1) • ⊤
      rw [pow_succ', mul_smul])
    simpa using e
  have gfg : G.submodule.FG := by
    obtain ⟨s,hs⟩ := IsNoetherian.noetherian (G.N 0)
    classical
    rw [constants]
    refine ⟨s.image (lsingle R 0), ?_⟩
    rw [Finset.coe_image, ← Submodule.span_span_of_tower R, ← Submodule.map_span, hs]
    rfl
  have noeth := isNoetherian_of_fg_of_noetherian _ gfg
  rw [isNoetherian_submodule] at noeth
  have le : F ≤ G := inf_le_left
  have fg : F.submodule.FG := noeth _ (OrderHomClass.mono (submoduleInfHom M I) le)
  obtain ⟨c, hc⟩ := bounded I F fg
  exact ⟨c, compareTerms I F c hc⟩

end Arche.Lessons.CommutativeRings.ArtinRees
