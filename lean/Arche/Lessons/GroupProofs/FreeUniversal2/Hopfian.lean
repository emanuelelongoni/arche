import Arche.Lessons.GroupProofs.FreeUniversal2.ResiduallyFinite
import Mathlib.GroupTheory.Finiteness

set_option autoImplicit false

namespace Arche.Lessons.GroupProofs.FreeUniversal2.Hopfian

open Arche.Lessons.GroupProofs.FreeUniversal2.ResiduallyFinite (IsResiduallyFinite
  free_residuallyFinite)

variable {G : Type*} [Group G]

/-- There are finitely many homomorphisms from a finitely generated group to a finite one. -/
theorem finite_homs [Group.FG G] (P : Type*) [Group P] [Finite P] : Finite (G →* P) := by
  obtain ⟨S, hS⟩ := Group.isMulFG_iff.mp ‹Group.FG G›
  refine Finite.of_injective (fun (f : G →* P) (s : S) => f s) fun f f' h => ?_
  exact MonoidHom.eq_of_eqOn_dense hS fun s hs => congrFun h ⟨s, hs⟩

/-- A finitely generated group has only finitely many subgroups of index `k ≥ 1`: a numbering of
the cosets of `L` gives a homomorphism to `S_k`, and `L` is the stabiliser of the number of the
coset `L`. -/
theorem finite_subgroups_of_index [Group.FG G] (k : ℕ) (hk : k ≠ 0) :
    Finite {L : Subgroup G // L.index = k} := by
  have := finite_homs (G := G) (Equiv.Perm (Fin k))
  have hnum (L : {L : Subgroup G // L.index = k}) : Nonempty (G ⧸ L.1 ≃ Fin k) := by
    have : L.1.FiniteIndex := ⟨by rw [L.2]; exact hk⟩
    exact ⟨Finite.equivFinOfCardEq L.2⟩
  let β := fun L => (hnum L).some
  refine Finite.of_injective (β := (G →* Equiv.Perm (Fin k)) × Fin k)
    (fun L => (((β L).permCongrHom.toMonoidHom).comp (MulAction.toPermHom G (G ⧸ L.1)),
      β L ((1 : G) : G ⧸ L.1))) fun L L' h => ?_
  have hmem (L : {L : Subgroup G // L.index = k}) (g : G) : g ∈ L.1 ↔
      (((β L).permCongrHom.toMonoidHom).comp (MulAction.toPermHom G (G ⧸ L.1))) g
        (β L ((1 : G) : G ⧸ L.1)) = β L ((1 : G) : G ⧸ L.1) := by
    change _ ↔ β L (g • (β L).symm (β L ((1 : G) : G ⧸ L.1))) = _
    rw [Equiv.symm_apply_apply, (β L).apply_eq_iff_eq, MulAction.Quotient.smul_coe, smul_eq_mul,
      mul_one, eq_comm, QuotientGroup.eq, inv_one, one_mul]
  refine Subtype.ext (Subgroup.ext fun g => ?_)
  have h1 := congrArg Prod.fst h
  have h2 := congrArg Prod.snd h
  dsimp only at h1 h2
  rw [hmem L, hmem L', h1, h2]

/-- The preimage of a subgroup under a surjective endomorphism has the same index: the rule
`g f⁻¹(L) ↦ f(g) L` is a bijection of the coset sets. -/
theorem index_preimage {f : G →* G} (hf : Function.Surjective f) (L : Subgroup G) :
    (L.comap f).index = L.index := by
  refine Nat.card_congr (Equiv.ofBijective
    (Quotient.map' f fun a b h => ?_ : G ⧸ L.comap f → G ⧸ L) ⟨?_, ?_⟩)
  · rw [QuotientGroup.leftRel_apply] at h ⊢
    simpa using h
  · rintro ⟨a⟩ ⟨b⟩ h
    have h' : ((f a : G) : G ⧸ L) = (f b : G) := h
    rw [QuotientGroup.eq] at h'
    exact QuotientGroup.eq.mpr (by simpa using h')
  · rintro ⟨b⟩
    obtain ⟨a, rfl⟩ := hf b
    exact ⟨(a : G ⧸ L.comap f), rfl⟩

/-- Every surjective endomorphism of a finitely generated residually finite group is injective. -/
theorem injective_of_surjective [Group.FG G] (hG : IsResiduallyFinite G) {f : G →* G}
    (hf : Function.Surjective f) : Function.Injective f := by
  rw [injective_iff_map_eq_one]
  intro g hg
  by_contra hg1
  obtain ⟨N, hN, hfin, hgN⟩ := hG g hg1
  have hk : N.index ≠ 0 := Subgroup.finiteIndex_of_finite_quotient.index_ne_zero
  have := finite_subgroups_of_index (G := G) N.index hk
  -- taking preimages permutes the subgroups of index `[G : N]`
  let Φ : {L : Subgroup G // L.index = N.index} → {L : Subgroup G // L.index = N.index} :=
    fun L => ⟨L.1.comap f, (index_preimage hf L.1).trans L.2⟩
  have hinj : Function.Injective Φ := fun L L' h =>
    Subtype.ext (Subgroup.comap_injective hf (congrArg Subtype.val h))
  obtain ⟨L, hL⟩ := Finite.surjective_of_injective hinj ⟨N, rfl⟩
  -- so `N` is a preimage and contains the kernel
  have hNL : L.1.comap f = N := congrArg Subtype.val hL
  refine hgN ((QuotientGroup.eq_one_iff g).mpr ?_)
  rw [← hNL, Subgroup.mem_comap, hg]
  exact L.1.one_mem

/-- `grp.free.hopfian.proof-permute-the-subgroups-of-each-index`. First part: a surjective
endomorphism of a finitely generated residually finite group is bijective. Second part: this holds
for a group with a free basis of `n` elements. Third part: in such a group every generating list
of `n` elements is a free basis. -/
theorem hopfian :
    (∀ (G : Type*) [Group G] [Group.FG G], IsResiduallyFinite G →
      ∀ f : G →* G, Function.Surjective f → Function.Bijective f) ∧
    ∀ (n : ℕ) (F : Type*) [Group F], FreeGroupBasis (Fin n) F →
      (∀ f : F →* F, Function.Surjective f → Function.Bijective f) ∧
      ∀ a : Fin n → F, Subgroup.closure (Set.range a) = ⊤ →
        ∃ b : FreeGroupBasis (Fin n) F, ∀ i, b i = a i := by
  refine ⟨fun G _ _ hG f hf => ⟨injective_of_surjective hG hf, hf⟩, fun n F _ b => ?_⟩
  have : IsFreeGroup F := b.isFreeGroup
  have : Group.FG F := Group.fg_of_surjective (f := b.repr.symm.toMonoidHom) b.repr.symm.surjective
  have hF (f : F →* F) (hf : Function.Surjective f) : Function.Bijective f :=
    ⟨injective_of_surjective (free_residuallyFinite F) hf, hf⟩
  refine ⟨hF, fun a ha => ?_⟩
  -- the endomorphism that sends the given basis to the list `a`
  have hfb (i : Fin n) : b.lift a (b i) = a i := by simp
  have hsurj : Function.Surjective (b.lift a) := by
    rw [← MonoidHom.range_eq_top, eq_top_iff, ← ha, Subgroup.closure_le]
    rintro _ ⟨i, rfl⟩
    exact ⟨b i, hfb i⟩
  exact ⟨b.map (MulEquiv.ofBijective _ (hF _ hsurj)), fun i => hfb i⟩

end Arche.Lessons.GroupProofs.FreeUniversal2.Hopfian
