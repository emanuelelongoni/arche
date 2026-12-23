import Arche.Lessons.RiemannSurfaces.MonodromyCycles

/-!
Certificate of `geo.riemann-surfaces.monodromy.proof`: the ramified maps to the sphere with given
ramification values correspond to the lists of permutations with the product `1` that generate a
transitive group.
-/

namespace Arche.Lessons.RiemannSurfaces.Monodromy
noncomputable section
open Set Arche.Lessons.RiemannSurfaces.Shared Arche.Lessons.RiemannSurfaces.Iso
  MonodromyPlace MonodromyStandard MonodromyAction MonodromyRestrict MonodromyLists MonodromyCycles
  RiemannHurwitzTriangles
open scoped Manifold ContDiff
universe u v

/-- geo.riemann-surfaces.monodromy.proof, all parts. Let `s 0, …, s k` be different points of the
sphere, `d ≥ 1`, and `b` a point of the complement `B`. `Ramified (range s) d f` says that `f` is
holomorphic of degree `d` and that `f p` is one of the points `s i` if the ramification index at `p`
is greater than `1`.

Step 1: there are loops `γ 0, …, γ k` at `b`, where `γ i` is conjugate to a small loop around `s i`,
with the product `1`, and all but the last generate the fundamental group of `B` freely.

Step 2, for all such loops: (a) each map `f` has a list `σ`, which describes how the loops permute
the numbered fibre over `b`; the lists of `f` have the product `1`, generate a transitive group and
are exactly the conjugates of one of them; (b) each such list belongs to a map from a compact Riemann
surface; (c) two maps are isomorphic exactly if their lists are conjugate by one permutation.

Step 3: the points over `s i` correspond to the cycles of `σ i`, the ramification indices are the
lengths of the cycles, `X` can be divided into triangles, and for each division
`χ(X) = 2 d - ∑ i, (d - c(σ i))`, where `c` is the number of cycles (with the fixed points). -/
theorem monodromy {k d : ℕ} (hd : 1 ≤ d) {s : Fin (k + 1) → OnePoint ℂ} (hs : Function.Injective s)
    (b : ↥(range s)ᶜ) :
    (∃ γ, Standard s b γ) ∧ ∀ γ, Standard s b γ →
      (∀ (X : Type u) [TopologicalSpace X] [T2Space X] [ConnectedSpace X] [CompactSpace X]
        [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) ω X] (f : X → OnePoint ℂ), Ramified (range s) d f →
        (∃ σ : Fin (k + 1) → Equiv.Perm (Fin d), Describes γ f σ) ∧
        ∀ σ : Fin (k + 1) → Equiv.Perm (Fin d), Describes γ f σ →
          ((List.ofFn σ).prod = 1 ∧ ∀ x y, ∃ g ∈ Subgroup.closure (range σ), g x = y) ∧
          (∀ τ : Fin (k + 1) → Equiv.Perm (Fin d),
            Describes γ f τ ↔ ∃ t : Equiv.Perm (Fin d), ∀ i, τ i = t * σ i * t⁻¹) ∧
          (∀ i, ∃ B : Cycles (σ i) ≃ ↥(f ⁻¹' {s i}),
            ∀ x, ram f (B ⟦x⟧).1 = {y | (σ i).SameCycle x y}.ncard) ∧
          Nonempty (Triangulation X) ∧ ∀ 𝒯 : Triangulation X,
            𝒯.χ = 2 * d - ∑ i, ((d : ℤ) - Nat.card (Cycles (σ i)))) ∧
      (∀ σ : Fin (k + 1) → Equiv.Perm (Fin d), (List.ofFn σ).prod = 1 →
        (∀ x y, ∃ g ∈ Subgroup.closure (range σ), g x = y) →
        ∃ (X : Type) (_ : TopologicalSpace X) (_ : ChartedSpace ℂ X) (_ : IsManifold 𝓘(ℂ) ω X)
          (_ : T2Space X) (_ : ConnectedSpace X) (_ : CompactSpace X) (f : X → OnePoint ℂ),
          Ramified (range s) d f ∧ Describes γ f σ) ∧
      ∀ (X : Type u) (X' : Type v) [TopologicalSpace X] [T2Space X] [ConnectedSpace X]
        [CompactSpace X] [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) ω X] [TopologicalSpace X'] [T2Space X']
        [ConnectedSpace X'] [CompactSpace X'] [ChartedSpace ℂ X'] [IsManifold 𝓘(ℂ) ω X']
        (f : X → OnePoint ℂ) (f' : X' → OnePoint ℂ), Ramified (range s) d f →
        Ramified (range s) d f' → ∀ σ σ' : Fin (k + 1) → Equiv.Perm (Fin d),
        Describes γ f σ → Describes γ f' σ' →
          ((∃ φ : X → X', IsIso φ ∧ f = f' ∘ φ) ↔
            ∃ t : Equiv.Perm (Fin d), ∀ i, σ' i = t * σ i * t⁻¹) := by
  refine ⟨exists_standard hs b, fun γ hγ => ⟨?_, ?_, ?_⟩⟩
  · intro X _ _ _ _ _ _ f hf
    refine ⟨exists_describes hf, fun σ h => ?_⟩
    have a := h.admissible hγ hf
    exact ⟨⟨a.prod, a.transitive⟩, fun τ => ⟨h.conj, fun ⟨t, ht⟩ => h.renumber t ht⟩,
      lengths hγ hf h, euler hs hγ hf h⟩
  · exact fun σ h1 h2 => realised hd hγ ⟨h1, h2⟩
  · intro X X' _ _ _ _ _ _ _ _ _ _ _ _ f f' hf hf' σ σ' h h'
    constructor
    · rintro ⟨φ, iso, e⟩
      let Φ : X ≃ₜ X' := ⟨Equiv.ofBijective φ iso.2, iso.1.continuous, (inverse iso).1.continuous⟩
      exact h.conj (h'.pull hf Φ e.symm)
    · rintro ⟨t, ht⟩
      obtain ⟨φ, h1, -, e⟩ := isomorphic hd hγ hf hf' (h.renumber t ht) h'
      exact ⟨φ, ⟨h1, φ.bijective⟩, e.symm⟩

end
end Arche.Lessons.RiemannSurfaces.Monodromy
