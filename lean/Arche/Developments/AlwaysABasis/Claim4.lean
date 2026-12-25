import Mathlib.LinearAlgebra.LinearIndependent.Lemmas

set_option autoImplicit false

namespace Arche.Developments.AlwaysABasis.Claim4

open Submodule

/-!
Certificate for the claim `m4` of `dev.lin.bases.existence.always-a-basis`, stated in the section
"What a basis gives at once".
-/

variable (K : Type*) {V : Type*} [Field K] [AddCommGroup V] [Module K V]

/-- The set `J` of vectors is a basis of the subspace `W`: it is independent and its span is `W`.
For `W = ⊤` it is a basis of the whole space. -/
def IsBasisOf (J : Set V) (W : Submodule K V) : Prop :=
  LinearIndepOn K id J ∧ span K J = W

/-- `V` is the direct sum of `W` and `C`: every vector is `w + c` with `w` in `W` and `c` in `C`,
for exactly one pair `(w, c)`. -/
def IsDirectSum (W C : Submodule K V) : Prop :=
  ∀ v : V, ∃! p : W × C, (p.1 : V) + p.2 = v

/-- Complements in the sense of Mathlib give a direct sum in the sense of the page. -/
theorem isDirectSum_of_isCompl {W C : Submodule K V} (h : IsCompl W C) : IsDirectSum K W C := by
  intro v
  obtain ⟨w, hw, c, hc, hv⟩ := mem_sup.1 (h.sup_eq_top ▸ mem_top : v ∈ W ⊔ C)
  refine ⟨(⟨w, hw⟩, ⟨c, hc⟩), hv, ?_⟩
  rintro ⟨⟨w', hw'⟩, ⟨c', hc'⟩⟩ hv'
  have hv'' : w' + c' = v := hv'
  have he : w' - w = c - c' := by
    rw [sub_eq_sub_iff_add_eq_add, hv'', add_comm c w, hv]
  have h0 : w' - w = 0 :=
    disjoint_def.1 h.disjoint _ (W.sub_mem hw' hw) (he ▸ C.sub_mem hc hc')
  have h1 : c - c' = 0 := he ▸ h0
  simp only [Prod.mk.injEq, Subtype.mk.injEq]
  exact ⟨sub_eq_zero.1 h0, (sub_eq_zero.1 h1).symm⟩

/-- The span of `B` without `J` is a complement of `W`. -/
theorem isCompl {W : Submodule K V} {J B : Set V} (hJ : IsBasisOf K J W)
    (hB : IsBasisOf K B ⊤) (hJB : J ⊆ B) : IsCompl W (span K (B \ J)) := by
  have hu : J ∪ B \ J = B := Set.union_sdiff_cancel hJB
  rw [← hJ.2]
  refine ⟨disjoint_span_of_linearIndepOn_id_union Set.disjoint_sdiff_right (hu.symm ▸ hB.1), ?_⟩
  rw [codisjoint_iff, ← span_union, hu, hB.2]

/-- The claim `m4`. -/
theorem certificate :
    -- the span of `B` without `J` is a complement of `W`, and `V` is the direct sum
    (∀ (W : Submodule K V) (J B : Set V), IsBasisOf K J W → IsBasisOf K B ⊤ → J ⊆ B →
      IsCompl W (span K (B \ J)) ∧ IsDirectSum K W (span K (B \ J))) ∧
    -- for every subspace there are such sets `J` and `B`
    (∀ W : Submodule K V, ∃ J B : Set V, IsBasisOf K J W ∧ IsBasisOf K B ⊤ ∧ J ⊆ B) ∧
    -- so every subspace has a complement
    (∀ W : Submodule K V, ∃ C : Submodule K V, IsCompl W C ∧ IsDirectSum K W C) := by
  have h1 : ∀ (W : Submodule K V) (J B : Set V), IsBasisOf K J W → IsBasisOf K B ⊤ → J ⊆ B →
      IsCompl W (span K (B \ J)) ∧ IsDirectSum K W (span K (B \ J)) := fun W J B hJ hB hJB =>
    ⟨isCompl K hJ hB hJB, isDirectSum_of_isCompl K (isCompl K hJ hB hJB)⟩
  have h2 : ∀ W : Submodule K V,
      ∃ J B : Set V, IsBasisOf K J W ∧ IsBasisOf K B ⊤ ∧ J ⊆ B := by
    intro W
    obtain ⟨J, hJW, -, hWJ, hJ⟩ := exists_linearIndepOn_id_extension
      (linearIndepOn_empty K (id : V → V)) (Set.empty_subset (W : Set V))
    obtain ⟨B, -, hJB, hB, hBi⟩ := exists_linearIndepOn_id_extension hJ (Set.subset_univ J)
    exact ⟨J, B, ⟨hJ, le_antisymm (span_le.2 hJW) hWJ⟩,
      ⟨hBi, eq_top_iff.2 fun v _ => hB (Set.mem_univ v)⟩, hJB⟩
  refine ⟨h1, h2, fun W => ?_⟩
  obtain ⟨J, B, hJ, hB, hJB⟩ := h2 W
  exact ⟨_, h1 W J B hJ hB hJB⟩

end Arche.Developments.AlwaysABasis.Claim4
