import Arche.Lessons.Next.N3Layers.Shared
import Arche.Lessons.First.W7Embeddings.Count
import Arche.Lessons.Galois.Primitive

/-!
# A primitive element, by the images under the embeddings

Certifies `fld.galois.primitive.proof-by-places`.
-/

namespace Arche.Lessons.Next.N3Layers.ByPlaces

open Polynomial IntermediateField Module Arche.Lessons.First.W7Embeddings.SharedCount

section Steps
variable {K L Ω : Type*} [Field K] [Field L] [Field Ω] [Algebra K L] [Algebra K Ω]

/-- The subspace `V_{στ}` of the elements that `σ` and `τ` send to the same place. -/
def V (σ τ : L →ₐ[K] Ω) : Submodule K L := LinearMap.ker (σ.toLinearMap - τ.toLinearMap)

theorem mem_V {σ τ : L →ₐ[K] Ω} {a : L} : a ∈ V σ τ ↔ σ a = τ a := by
  simp [V, sub_eq_zero]

/-- It is not `L` if `σ ≠ τ`. -/
theorem V_ne_top {σ τ : L →ₐ[K] Ω} (h : σ ≠ τ) : V σ τ ≠ ⊤ := fun e =>
  h (AlgHom.ext fun _ => mem_V.mp (e ▸ Submodule.mem_top))

/-- If two embeddings agree at `γ`, they agree on `K(γ)`. So `γ` does not generate `L`. -/
theorem fails {σ τ : L →ₐ[K] Ω} (h : σ ≠ τ) {γ : L} (hγ : γ ∈ V σ τ) : K⟮γ⟯ ≠ ⊤ := by
  intro e
  have le : K⟮γ⟯ ≤ AlgHom.fieldRange (AlgHom.id K L) ⊓
      { (AlgHom.equalizer σ τ) with
        inv_mem' := fun x (hx : σ x = τ x) => show σ x⁻¹ = τ x⁻¹ by rw [map_inv₀, map_inv₀, hx] } :=
    adjoin_simple_le_iff.mpr ⟨⟨γ, rfl⟩, mem_V.mp hγ⟩
  exact h (AlgHom.ext fun x => (le (e ▸ mem_top (x := x))).2)

variable [FiniteDimensional K L]

/-- There are `n = [L : K]` embeddings, by the cited count. -/
theorem places (S : Set L) (gen : adjoin K S = ⊤) (sep : ∀ x ∈ S, IsSeparable K x)
    (hs : ∀ x ∈ S, ((minpoly K x).map (algebraMap K Ω)).Splits) :
    Nat.card (L →ₐ[K] Ω) = finrank K L := by
  obtain ⟨t, sub, ht⟩ := Galois.Primitive.finiteGenerators K L S gen
  rw [← Nat.card_congr (First.W7Embeddings.SharedCount.Ext.algHom (K := K) (L := L) (Ω := Ω))]
  have mem (i) : (t.equivFin.symm i : L) ∈ S := sub (t.equivFin.symm i).2
  refine First.W7Embeddings.Count.step3 (algebraMap K Ω) (fun i => (t.equivFin.symm i : L)) ?_
    (fun i => hs _ (mem i))
    fun i => sepElt_iff.mpr ⟨(IsIntegral.of_finite K _).isAlgebraic, sep _ (mem i)⟩
  rw [← ht]
  congr 1
  ext x
  constructor
  · rintro ⟨i, rfl⟩
    exact (t.equivFin.symm i).2
  · intro hx
    exact ⟨t.equivFin ⟨x, hx⟩, by simp⟩

/-- An element with `n` different images has at least the degree `n`, so it generates `L`. -/
theorem enough (hn : Nat.card (L →ₐ[K] Ω) = finrank K L) {γ : L}
    (h : ∀ σ τ : L →ₐ[K] Ω, σ ≠ τ → γ ∉ V σ τ) : K⟮γ⟯ = ⊤ := by
  classical
  have fin : Finite (L →ₐ[K] Ω) := Nat.finite_of_card_ne_zero (by rw [hn]; exact finrank_pos.ne')
  have := Fintype.ofFinite (L →ₐ[K] Ω)
  have hγ : IsIntegral K γ := IsIntegral.of_finite K γ
  have inj : Function.Injective fun σ : L →ₐ[K] Ω => σ γ := fun σ τ e =>
    by_contra fun ne => h σ τ ne (mem_V.mpr e)
  -- the images are roots of the minimal polynomial
  have sub : Finset.univ.image (fun σ : L →ₐ[K] Ω => σ γ) ⊆
      ((minpoly K γ).map (algebraMap K Ω)).roots.toFinset := by
    intro x hx
    obtain ⟨σ, -, rfl⟩ := Finset.mem_image.mp hx
    rw [Multiset.mem_toFinset, mem_roots (Polynomial.map_ne_zero (minpoly.ne_zero hγ)), IsRoot,
      eval_map_algebraMap, aeval_algHom_apply, minpoly.aeval, map_zero]
  have le : finrank K L ≤ (minpoly K γ).natDegree := by
    calc finrank K L = (Finset.univ.image fun σ : L →ₐ[K] Ω => σ γ).card := by
          rw [Finset.card_image_of_injective _ inj, Finset.card_univ, ← Nat.card_eq_fintype_card, hn]
      _ ≤ _ := Finset.card_le_card sub
      _ ≤ _ := Multiset.toFinset_card_le _
      _ ≤ _ := card_roots' _
      _ = _ := natDegree_map _
  refine eq_of_le_of_finrank_le le_top ?_
  rwa [finrank_top', adjoin.finrank hγ]

/-- Step 2. Over an infinite field some `γ` lies outside all `V_{στ}`. -/
theorem step2 [Infinite K] (hn : Nat.card (L →ₐ[K] Ω) = finrank K L) : ∃ γ : L, K⟮γ⟯ = ⊤ := by
  have fin : Finite (L →ₐ[K] Ω) := Nat.finite_of_card_ne_zero (by rw [hn]; exact finrank_pos.ne')
  obtain ⟨γ, hγ⟩ := Shared.avoid
    (fun p : {p : (L →ₐ[K] Ω) × (L →ₐ[K] Ω) // p.1 ≠ p.2} => V p.1.1 p.1.2) fun p => V_ne_top p.2
  exact ⟨γ, enough hn fun σ τ h => hγ ⟨(σ, τ), h⟩⟩

/-- The remark: the elements that do not generate `L` form the union of at most `n(n-1)/2` proper
subspaces, one for each pair of embeddings. -/
theorem exceptions (hn : Nat.card (L →ₐ[K] Ω) = finrank K L) :
    ∃ s : Finset (Submodule K L), 2 * s.card ≤ finrank K L * (finrank K L - 1) ∧
      (∀ U ∈ s, U ≠ ⊤ ∧ ∃ σ τ : L →ₐ[K] Ω, σ ≠ τ ∧ ∀ a, a ∈ U ↔ σ a = τ a) ∧
      ∀ γ : L, K⟮γ⟯ ≠ ⊤ ↔ ∃ U ∈ s, γ ∈ U := by
  classical
  have fin : Finite (L →ₐ[K] Ω) := Nat.finite_of_card_ne_zero (by rw [hn]; exact finrank_pos.ne')
  let e : (L →ₐ[K] Ω) ≃ Fin (finrank K L) := (Finite.equivFin _).trans (finCongr hn)
  let ord := Finset.univ.filter fun p : Fin (finrank K L) × Fin (finrank K L) => p.1 < p.2
  have card : ord.card ≤ (finrank K L).choose 2 := by
    have h2 : ((Finset.univ : Finset (Fin (finrank K L))).powersetCard 2).card =
        (finrank K L).choose 2 := by
      rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
    rw [← h2]
    refine Finset.card_le_card_of_injOn (fun p => {p.1, p.2}) ?_ ?_
    · intro p hp
      have hp : p.1 < p.2 := (Finset.mem_filter.mp hp).2
      simp [Finset.mem_powersetCard, Finset.card_pair hp.ne]
    · intro p hp q hq h
      have hp : p.1 < p.2 := (Finset.mem_filter.mp hp).2
      have hq : q.1 < q.2 := (Finset.mem_filter.mp hq).2
      have h : ({p.1, p.2} : Finset (Fin (finrank K L))) = {q.1, q.2} := h
      have h1 : p.1 ∈ ({q.1, q.2} : Finset (Fin (finrank K L))) := h ▸ by simp
      have h2 : p.2 ∈ ({q.1, q.2} : Finset (Fin (finrank K L))) := h ▸ by simp
      simp only [Finset.mem_insert, Finset.mem_singleton] at h1 h2
      refine Prod.ext ?_ ?_ <;> omega
  refine ⟨ord.image fun p => V (e.symm p.1) (e.symm p.2), ?_, ?_, fun γ => ⟨fun h => ?_, ?_⟩⟩
  · have h1 := (Finset.card_image_le (s := ord) (f := fun p => V (e.symm p.1) (e.symm p.2))).trans card
    rw [Nat.choose_two_right] at h1
    have := Nat.div_mul_le_self (finrank K L * (finrank K L - 1)) 2
    omega
  · intro U hU
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hU
    have ne : e.symm p.1 ≠ e.symm p.2 := e.symm.injective.ne (Finset.mem_filter.mp hp).2.ne
    exact ⟨V_ne_top ne, _, _, ne, fun a => mem_V⟩
  · by_contra! hno
    refine h (enough hn fun σ τ ne hγ => ?_)
    rcases lt_or_gt_of_ne (e.injective.ne ne) with lt | lt
    · exact hno _ (Finset.mem_image_of_mem _ (Finset.mem_filter.mpr
        ⟨Finset.mem_univ (e σ, e τ), lt⟩)) (by simpa using hγ)
    · refine hno _ (Finset.mem_image_of_mem _ (Finset.mem_filter.mpr
        ⟨Finset.mem_univ (e τ, e σ), lt⟩)) ?_
      simpa using mem_V.mpr (mem_V.mp hγ).symm
  · rintro ⟨U, hU, hγ⟩
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hU
    exact fails (e.symm.injective.ne (Finset.mem_filter.mp hp).2.ne) hγ

end Steps

/-- `fld.galois.primitive.proof-by-places`. A finite extension generated by separable elements has
the form `K(γ)`. Then the remark: if the minimal polynomials of the generators split over `Ω`, the
elements that fail are those that two embeddings into `Ω` send to the same place, and they form the
union of at most `n(n-1)/2` proper subspaces, where `n = [L : K]`. -/
theorem primitive {K L : Type*} [Field K] [Field L] [Algebra K L] [FiniteDimensional K L]
    (S : Set L) (gen : adjoin K S = ⊤) (sep : ∀ x ∈ S, IsSeparable K x) :
    (∃ γ : L, K⟮γ⟯ = ⊤) ∧
    ∀ (Ω : Type*) [Field Ω] [Algebra K Ω],
      (∀ x ∈ S, ((minpoly K x).map (algebraMap K Ω)).Splits) →
      Nat.card (L →ₐ[K] Ω) = finrank K L ∧
      ∃ s : Finset (Submodule K L), 2 * s.card ≤ finrank K L * (finrank K L - 1) ∧
        (∀ U ∈ s, U ≠ ⊤ ∧ ∃ σ τ : L →ₐ[K] Ω, σ ≠ τ ∧ ∀ a, a ∈ U ↔ σ a = τ a) ∧
        ∀ γ : L, K⟮γ⟯ ≠ ⊤ ↔ ∃ U ∈ s, γ ∈ U := by
  refine ⟨?_, fun Ω _ _ hs => ⟨places S gen sep hs, exceptions (places S gen sep hs)⟩⟩
  rcases finite_or_infinite K with hK | hK
  · exact Shared.finite_case K L
  · exact step2 (Ω := AlgebraicClosure K) (places S gen sep fun x _ => IsAlgClosed.splits _)

end Arche.Lessons.Next.N3Layers.ByPlaces
