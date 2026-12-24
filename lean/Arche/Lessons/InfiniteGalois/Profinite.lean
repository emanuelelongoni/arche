import Arche.Lessons.InfiniteGalois.Krull
import Arche.Lessons.InfiniteGalois.Shared
import Mathlib.Topology.Algebra.ContinuousMonoidHom
namespace Arche.Lessons.InfiniteGalois.Profinite
open IntermediateField Topology Pointwise
variable (K L : Type*) [Field K] [Field L] [Algebra K L]

/-- The set `𝓔` of the intermediate fields that are finite and Galois over `K`. -/
abbrev Layer := {E : IntermediateField K L // FiniteDimensional K E ∧ IsGalois K E}

variable {K L}
instance (E : Layer K L) : FiniteDimensional K E.1 := E.2.1
instance (E : Layer K L) : IsGalois K E.1 := E.2.2

/-- The topology of a layer is discrete: one can take `E = L` in the definition. -/
theorem discrete (E : Layer K L) : DiscreteTopology (E.1 ≃ₐ[K] E.1) :=
  discreteTopology_iff_isOpen_singleton.mpr fun σ => by
    have h := Krull.coset_open (⊤ : IntermediateField K E.1) σ
    convert h
    ext τ
    rw [Krull.mem_coset]
    exact ⟨fun h x _ => by rw [Set.mem_singleton_iff.mp h], fun h => AlgEquiv.ext fun x => h x trivial⟩

variable (K L) in
/-- The limit: the group of all compatible families, a subspace of the product. -/
def Limit : Subgroup (∀ E : Layer K L, E.1 ≃ₐ[K] E.1) where
  carrier := {s | ∀ (E E' : Layer K L) (h : E.1 ≤ E'.1) (x : E.1), (s E' (inclusion h x) : L) = s E x}
  one_mem' _ _ _ _ := rfl
  mul_mem' {s t} hs ht E E' h x := by
    have e : t E' (inclusion h x) = inclusion h (t E x) := Subtype.ext (ht E E' h x)
    change (s E' (t E' (inclusion h x)) : L) = s E (t E x)
    rw [e]
    exact hs E E' h _
  inv_mem' {s} hs E E' h x := by
    have e : s E' (inclusion h ((s E).symm x)) = inclusion h x :=
      Subtype.ext ((hs E E' h _).trans (congrArg Subtype.val ((s E).apply_symm_apply x)))
    change ((s E').symm (inclusion h x) : L) = (s E).symm x
    rw [← e, AlgEquiv.symm_apply_apply]
    rfl

section
variable [IsGalois K L]

/-- Any two layers lie in a third one. -/
theorem third (E E' : Layer K L) : ∃ D : Layer K L, E.1 ≤ D.1 ∧ E'.1 ≤ D.1 := by
  obtain ⟨D, h, r⟩ := Krull.enlarge (E.1 ⊔ E'.1)
  exact ⟨⟨D, r⟩, le_sup_left.trans h, le_sup_right.trans h⟩

/-- Any two elements lie in one layer. -/
theorem two (x y : L) : ∃ E : Layer K L, x ∈ E.1 ∧ y ∈ E.1 := by
  obtain ⟨E, h, r⟩ := Layers.finiteLayer (K := K) ({x, y} : Set L) (Set.toFinite _)
  exact ⟨⟨E, r⟩, h (by simp), h (by simp)⟩

variable (K L) in
omit [IsGalois K L] in
/-- Step 1. The map `σ ↦ (σ|_E)` into the limit. -/
def toLimit : (L ≃ₐ[K] L) →* Limit K L where
  toFun σ := ⟨fun E => Layers.res E.1 σ, fun _ _ _ _ => rfl⟩
  map_one' := Subtype.ext (funext fun E => map_one (Layers.res E.1))
  map_mul' σ τ := Subtype.ext (funext fun E => map_mul (Layers.res E.1) σ τ)

omit [IsGalois K L] in
theorem toLimit_eq (σ τ : L ≃ₐ[K] L) (E : Layer K L) :
    ((toLimit K L) τ).1 E = ((toLimit K L) σ).1 E ↔ ∀ x ∈ E.1, τ x = σ x :=
  ⟨fun h x hx => congrArg Subtype.val (DFunLike.congr_fun h (⟨x, hx⟩ : E.1)),
    fun h => AlgEquiv.ext fun x => Subtype.ext (h x x.2)⟩

theorem injective : Function.Injective ((toLimit K L)) := fun σ τ h => by
  ext1 x
  obtain ⟨E, hx, -⟩ := two (K := K) x x
  exact (toLimit_eq τ σ E).mp (by rw [h]) x hx

/-- In a compatible family two layers give the same value to a common element. -/
theorem agree (s : Limit K L) (E E' : Layer K L) (x : L) (hx : x ∈ E.1) (hx' : x ∈ E'.1) :
    (s.1 E ⟨x, hx⟩ : L) = s.1 E' ⟨x, hx'⟩ := by
  obtain ⟨D, h, h'⟩ := third E E'
  exact (s.2 E D h ⟨x, hx⟩).symm.trans (s.2 E' D h' ⟨x, hx'⟩)

/-- Step 1. A compatible family is glued to one automorphism. -/
theorem surjective : Function.Surjective ((toLimit K L)) := fun s => by
  obtain ⟨σ, h⟩ := Shared.glue (fun E : Layer K L => E.1) two s.1 (agree s) (agree s⁻¹)
  exact ⟨σ, Subtype.ext (funext fun E => AlgEquiv.ext fun x => Subtype.ext (h E x))⟩

/-- Step 2. Finitely many conditions follow from one, for a larger layer. -/
theorem nhds_limit (s : Limit K L) (A : Set (Limit K L)) :
    A ∈ 𝓝 s ↔ ∃ E : Layer K L, {t : Limit K L | t.1 E = s.1 E} ⊆ A := by
  classical
  rw [mem_nhds_subtype]
  constructor
  · rintro ⟨B, hB, sub⟩
    rw [nhds_pi, Filter.mem_pi] at hB
    obtain ⟨I, fin, V, hV, hI⟩ := hB
    have big : ∀ I : Set (Layer K L), I.Finite → ∃ D : Layer K L, ∀ E ∈ I, E.1 ≤ D.1 := by
      intro I fin
      induction I, fin using Set.Finite.induction_on with
      | empty => exact ⟨(two (K := K) (0 : L) 0).choose, by simp⟩
      | insert _ _ ih =>
        obtain ⟨D, hD⟩ := ih
        rename_i E _ _ _
        obtain ⟨D', h, h'⟩ := third E D
        refine ⟨D', fun F hF => ?_⟩
        rcases hF with rfl | hF
        · exact h
        · exact (hD F hF).trans h'
    obtain ⟨D, hD⟩ := big I fin
    refine ⟨D, fun t ht => sub (hI fun E hE => ?_)⟩
    have : t.1 E = s.1 E := AlgEquiv.ext fun x => Subtype.ext (by
      rw [← t.2 E D (hD E hE), ← s.2 E D (hD E hE), show t.1 D = s.1 D from ht])
    rw [this]
    exact mem_of_mem_nhds (hV E)
  · rintro ⟨E, h⟩
    have := discrete E
    exact ⟨(fun f => f E) ⁻¹' {s.1 E}, (continuous_apply E).continuousAt.preimage_mem_nhds
      (by rw [nhds_discrete]; exact Filter.mem_pure.mpr rfl), h⟩

/-- Step 2. The bases at `σ` and at its image are the same. -/
theorem nhds_iff (σ : L ≃ₐ[K] L) (A : Set (Limit K L)) :
    A ∈ 𝓝 ((toLimit K L) σ) ↔ (toLimit K L) ⁻¹' A ∈ 𝓝 σ := by
  rw [nhds_limit, Krull.mem_nhds]
  constructor
  · rintro ⟨E, h⟩
    exact ⟨E.1, E.2.1, E.2.2, fun τ hτ => h ((toLimit_eq σ τ E).mpr ((Krull.mem_coset _ _ _).mp hτ))⟩
  · rintro ⟨E, fin, gal, h⟩
    refine ⟨⟨E, fin, gal⟩, fun t ht => ?_⟩
    obtain ⟨τ, rfl⟩ := surjective t
    exact h ((Krull.mem_coset _ _ _).mpr ((toLimit_eq σ τ ⟨E, fin, gal⟩).mp ht))

/-- Steps 1 and 2. The isomorphism of topological groups. -/
noncomputable def iso : (L ≃ₐ[K] L) ≃ₜ* Limit K L :=
  { MulEquiv.ofBijective (toLimit K L) ⟨injective, surjective⟩ with
    continuous_toFun := continuous_iff_continuousAt.mpr fun σ A hA => (nhds_iff σ A).mp hA
    continuous_invFun := continuous_iff_continuousAt.mpr fun t A hA => by
      obtain ⟨σ, rfl⟩ := surjective t
      let e := MulEquiv.ofBijective ((toLimit K L)) ⟨injective, surjective⟩
      have back (τ) : e.symm ((toLimit K L) τ) = τ := e.symm_apply_apply τ
      change A ∈ 𝓝 (e.symm ((toLimit K L) σ)) at hA
      rw [back] at hA
      refine Filter.mem_map.mpr ((nhds_iff σ _).mpr (Filter.mem_of_superset hA fun τ hτ => ?_))
      change e.symm ((toLimit K L) τ) ∈ A
      rwa [back] }

omit [IsGalois K L] in
/-- Step 3. The limit is closed in the product. -/
theorem limit_closed : IsClosed (Limit K L : Set (∀ E : Layer K L, E.1 ≃ₐ[K] E.1)) := by
  have eq : (Limit K L : Set (∀ E : Layer K L, E.1 ≃ₐ[K] E.1)) =
      ⋂ (E : Layer K L) (E' : Layer K L) (h : E.1 ≤ E'.1),
        {s | ∀ x : E.1, (s E' (inclusion h x) : L) = s E x} := by
    ext s
    simp only [Set.mem_iInter]
    rfl
  rw [eq]
  refine isClosed_iInter fun E => isClosed_iInter fun E' => isClosed_iInter fun h => ?_
  have := discrete E
  have := discrete E'
  -- a condition on two coordinates
  have cl : IsClosed {p : (E'.1 ≃ₐ[K] E'.1) × (E.1 ≃ₐ[K] E.1) |
    ∀ x : E.1, (p.1 (inclusion h x) : L) = p.2 x} := isClosed_discrete _
  exact cl.preimage (f := fun s : ∀ E : Layer K L, E.1 ≃ₐ[K] E.1 => (s E', s E))
    ((continuous_apply E').prodMk (continuous_apply E))

/-- Step 3. `G` is compact, by Tychonoff's theorem for the product of the finite groups. -/
theorem compact : CompactSpace (L ≃ₐ[K] L) := by
  have fin (E : Layer K L) : CompactSpace (E.1 ≃ₐ[K] E.1) := Finite.compactSpace
  have : CompactSpace (∀ E : Layer K L, E.1 ≃ₐ[K] E.1) := @Pi.compactSpace _ _ _ fin
  have : CompactSpace (Limit K L) := isCompact_iff_compactSpace.mp limit_closed.isCompact
  exact (iso (K := K) (L := L)).symm.toHomeomorph.compactSpace

omit [IsGalois K L] in
/-- Step 3. The sets `σ Gal(L/E)` are open and closed: the complement is a union of others. -/
theorem coset_clopen (E : Layer K L) (σ : L ≃ₐ[K] L) :
    IsClopen (σ • (E.1.fixingSubgroup : Set (L ≃ₐ[K] L))) := by
  refine ⟨?_, Krull.coset_open E.1 σ⟩
  have : (σ • (E.1.fixingSubgroup : Set (L ≃ₐ[K] L)))ᶜ =
      ⋃ τ ∈ (σ • (E.1.fixingSubgroup : Set (L ≃ₐ[K] L)))ᶜ,
        τ • (E.1.fixingSubgroup : Set (L ≃ₐ[K] L)) := by
    ext ρ
    rw [Set.mem_iUnion₂]
    refine ⟨fun h => ⟨ρ, h, (Krull.mem_coset _ _ _).mpr fun _ _ => rfl⟩, ?_⟩
    rintro ⟨τ, hτ, h⟩ h'
    exact hτ ((Krull.mem_coset _ _ _).mpr fun x hx =>
      ((Krull.mem_coset _ _ _).mp h x hx).symm.trans ((Krull.mem_coset _ _ _).mp h' x hx))
  rw [← isOpen_compl_iff, this]
  exact isOpen_biUnion fun τ _ => Krull.coset_open E.1 τ

end

/-- Step 4, for every compact topological group. -/
theorem open_iff {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
    (U : Subgroup G) : IsOpen (U : Set G) ↔ IsClosed (U : Set G) ∧ U.FiniteIndex := by
  -- `U` is the complement of the union of the other cosets
  have compl : (U : Set G)ᶜ = ⋃ q ∈ {q : G ⧸ U | q ≠ (1 : G)}, {g : G | (g : G ⧸ U) = q} := by
    ext g
    simp only [Set.mem_compl_iff, SetLike.mem_coe, Set.mem_iUnion₂]
    have : (g : G ⧸ U) = (1 : G) ↔ g ∈ U := by
      rw [eq_comm, QuotientGroup.eq, inv_one, one_mul]
    exact ⟨fun h => ⟨g, mt this.mp h, rfl⟩, by rintro ⟨q, hq, rfl⟩; exact mt this.mpr hq⟩
  have coset (q : G ⧸ U) : ∃ g : G, {x : G | (x : G ⧸ U) = q} = (fun x => g⁻¹ * x) ⁻¹' U := by
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
    exact ⟨g, Set.ext fun x => eq_comm.trans QuotientGroup.eq⟩
  constructor
  · intro h
    have := Shared.finiteCosets U h
    refine ⟨?_, Subgroup.finiteIndex_of_finite_quotient⟩
    rw [← isOpen_compl_iff, compl]
    refine isOpen_biUnion fun q _ => ?_
    obtain ⟨g, e⟩ := coset q
    rw [e]
    exact h.preimage (continuous_const_mul _)
  · rintro ⟨h, fin⟩
    rw [← isClosed_compl_iff, compl]
    refine (Set.toFinite _).isClosed_biUnion fun q _ => ?_
    obtain ⟨g, e⟩ := coset q
    rw [e]
    exact h.preimage (continuous_const_mul _)

/-- fld.infinite-galois.profinite.proof. -/
theorem profinite [IsGalois K L] :
    (∃ e : (L ≃ₐ[K] L) ≃ₜ* Limit K L, ∀ σ (E : Layer K L) x, ((e σ).1 E x : L) = σ x) ∧
    (CompactSpace (L ≃ₐ[K] L) ∧
      ∀ σ : L ≃ₐ[K] L, ∀ s ∈ 𝓝 σ, ∃ V ∈ 𝓝 σ, V ⊆ s ∧ IsClopen V) ∧
    (∀ U : Subgroup (L ≃ₐ[K] L), IsOpen (U : Set (L ≃ₐ[K] L)) ↔
      IsClosed (U : Set (L ≃ₐ[K] L)) ∧ U.FiniteIndex) := by
  have := compact (K := K) (L := L)
  have := Krull.topologicalGroup (K := K) (L := L)
  refine ⟨⟨iso, fun _ _ _ => rfl⟩, ⟨compact, fun σ s hs => ?_⟩, open_iff⟩
  obtain ⟨E, fin, gal, h⟩ := (Krull.mem_nhds σ s).mp hs
  exact ⟨_, (Krull.mem_nhds σ _).mpr ⟨E, fin, gal, subset_rfl⟩, h, coset_clopen ⟨E, fin, gal⟩ σ⟩

end Arche.Lessons.InfiniteGalois.Profinite
