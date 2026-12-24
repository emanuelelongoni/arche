import Arche.Lessons.InfiniteGalois.Layers
import Mathlib.Topology.Algebra.Group.Quotient
import Mathlib.Topology.Algebra.OpenSubgroup
namespace Arche.Lessons.InfiniteGalois.Shared
open IntermediateField Polynomial
variable {K L : Type*} [Field K] [Field L] [Algebra K L]

/-- A union of Galois extensions is Galois. -/
theorem galoisUnion (h : ∀ x : L, ∃ E : IntermediateField K L, x ∈ E ∧ IsGalois K E) :
    IsGalois K L := by
  rw [Layers.definition]
  intro x
  obtain ⟨E, hx, _⟩ := h x
  let y : E := ⟨x, hx⟩
  have eq : minpoly K x = minpoly K y := minpoly.algebraMap_eq (algebraMap E L).injective y
  rw [eq]
  refine ⟨((IsGalois.integral K y).map E.val).isAlgebraic, IsGalois.separable K y, ?_⟩
  have := (IsGalois.splits K y).map (algebraMap E L)
  rwa [Polynomial.map_map, ← IsScalarTower.algebraMap_eq] at this

/-- Homomorphisms on layers that agree on common elements define one homomorphism on `L`, when any
two elements lie in one layer. -/
theorem glueHom {ι : Type*} (E : ι → IntermediateField K L)
    (two : ∀ x y : L, ∃ i, x ∈ E i ∧ y ∈ E i) (f : ∀ i, E i →ₐ[K] L)
    (comp : ∀ i j x (hi : x ∈ E i) (hj : x ∈ E j), f i ⟨x, hi⟩ = f j ⟨x, hj⟩) :
    ∃ σ : L →ₐ[K] L, ∀ i (x : E i), σ x = f i x := by
  have one (x : L) : ∃ i, x ∈ E i := (two x x).imp fun _ h => h.1
  choose i hi using one
  have val (j : ι) (x : L) (hj : x ∈ E j) : f (i x) ⟨x, hi x⟩ = f j ⟨x, hj⟩ := comp _ _ _ _ _
  refine ⟨{ toFun := fun x => f (i x) ⟨x, hi x⟩
            map_one' := map_one (f (i 1))
            map_zero' := map_zero (f (i 0))
            map_mul' := fun x y => ?_
            map_add' := fun x y => ?_
            commutes' := fun k => (f _).commutes k }, fun j x => val j x x.2⟩
  · obtain ⟨j, hx, hy⟩ := two x y
    rw [val j x hx, val j y hy, val j _ (mul_mem hx hy)]
    exact map_mul (f j) ⟨x, hx⟩ ⟨y, hy⟩
  · obtain ⟨j, hx, hy⟩ := two x y
    rw [val j x hx, val j y hy, val j _ (add_mem hx hy)]
    exact map_add (f j) ⟨x, hx⟩ ⟨y, hy⟩

/-- Compatible automorphisms of the layers define one automorphism of `L`; the inverse comes from
the family of the inverses. -/
theorem glue {ι : Type*} (E : ι → IntermediateField K L)
    (two : ∀ x y : L, ∃ i, x ∈ E i ∧ y ∈ E i) (s : ∀ i, E i ≃ₐ[K] E i)
    (comp : ∀ i j x (hi : x ∈ E i) (hj : x ∈ E j), (s i ⟨x, hi⟩ : L) = s j ⟨x, hj⟩)
    (comp' : ∀ i j x (hi : x ∈ E i) (hj : x ∈ E j),
      ((s i).symm ⟨x, hi⟩ : L) = (s j).symm ⟨x, hj⟩) :
    ∃ σ : L ≃ₐ[K] L, ∀ i (x : E i), σ x = s i x := by
  obtain ⟨σ, hσ⟩ := glueHom E two (fun i => (E i).val.comp (s i).toAlgHom) comp
  obtain ⟨τ, hτ⟩ := glueHom E two (fun i => (E i).val.comp (s i).symm.toAlgHom) comp'
  refine ⟨AlgEquiv.ofAlgHom σ τ (AlgHom.ext fun x => ?_) (AlgHom.ext fun x => ?_), hσ⟩ <;>
    obtain ⟨i, hx, -⟩ := two x x
  · have h : τ x = (s i).symm ⟨x, hx⟩ := hτ i ⟨x, hx⟩
    have h' : σ ((s i).symm ⟨x, hx⟩ : E i) = s i ((s i).symm ⟨x, hx⟩) := hσ i _
    rw [AlgEquiv.apply_symm_apply] at h'
    exact (congrArg σ h).trans h'
  · have h : σ x = s i ⟨x, hx⟩ := hσ i ⟨x, hx⟩
    have h' : τ (s i ⟨x, hx⟩ : E i) = (s i).symm (s i ⟨x, hx⟩) := hτ i _
    rw [AlgEquiv.symm_apply_apply] at h'
    exact (congrArg τ h).trans h'

/-- The cosets of an open subgroup are open and disjoint and cover the group, so in a compact group
there are finitely many. -/
theorem finiteCosets {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] (U : Subgroup G) (hU : IsOpen (U : Set G)) : Finite (G ⧸ U) := by
  let C (q : G ⧸ U) : Set G := {g | (g : G ⧸ U) = q}
  have op (q : G ⧸ U) : IsOpen (C q) := by
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
    have : C (g : G ⧸ U) = (fun x => g⁻¹ * x) ⁻¹' U := by
      ext x
      exact eq_comm.trans QuotientGroup.eq
    rw [this]
    exact hU.preimage (continuous_const_mul _)
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover C op fun g _ => Set.mem_iUnion.mpr ⟨g, rfl⟩
  refine Set.finite_univ_iff.mp (t.finite_toSet.subset fun q _ => ?_)
  obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
  obtain ⟨q, hq, e⟩ := Set.mem_iUnion₂.mp (ht (Set.mem_univ g))
  exact (show (g : G ⧸ U) = q from e) ▸ hq

end Arche.Lessons.InfiniteGalois.Shared
