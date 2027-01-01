import Arche.Lessons.First.G1Affine.Meet

set_option autoImplicit false

namespace Arche.Lessons.Astra.ClaimsDevGeoAffineMeetWhenFlatsMeet1.Table

open Module Submodule Arche.Lessons.First.G1Affine.Meet

variable (K V : Type*) [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]

/-- Choose k shared directions inside U and e-k more in a complement. -/
private theorem directions {d e k : ℕ} (hd : d ≤ finrank K V) (hk : k ≤ min d e)
    (room : d + e ≤ finrank K V + k) :
    ∃ U W : Submodule K V, finrank K U = d ∧ finrank K W = e ∧ finrank K ↥(U ⊓ W) = k := by
  have sub : ∀ (W : Submodule K V) (j : ℕ), j ≤ finrank K W → ∃ X ≤ W, finrank K X = j := by
    intro W j hj
    obtain ⟨f, hf⟩ := exists_linearIndependent_of_le_finrank hj
    refine ⟨(span K (Set.range f)).map W.subtype, map_subtype_le _ _, ?_⟩
    rw [finrank_map_subtype_eq, finrank_span_eq_card hf, Fintype.card_fin]
  obtain ⟨U, _, hu⟩ := sub ⊤ d (by rw [finrank_top]; omega)
  obtain ⟨A, ha, hka⟩ := sub U k (by omega)
  obtain ⟨C, hc⟩ := U.exists_isCompl
  have hcd := finrank_add_eq_of_isCompl hc
  obtain ⟨B, hb, heb⟩ := sub C (e-k) (by omega)
  have h₁ := finrank_sum A B
  have h₂ := finrank_sum U B
  have h₃ := finrank_sum U (A ⊔ B)
  rw [(hc.disjoint.mono ha hb).eq_bot, finrank_bot] at h₁
  rw [(hc.disjoint.mono_right hb).eq_bot, finrank_bot] at h₂
  rw [← sup_assoc, sup_eq_left.mpr ha] at h₃
  exact ⟨U, A ⊔ B, hu, by omega, by omega⟩

/-- Both rows of the flat table. Natural subtraction takes the maximum
of zero and the signed difference. -/
theorem certificate (X : Type*) [AddTorsor V X] (n d e k : ℕ)
    (hn : finrank K V = n) (hd : d ≤ n) (_he : e ≤ n) :
    ((∃ (P Q : X) (U W : Submodule K V), finrank K U = d ∧ finrank K W = e ∧
      finrank K ↥(U ⊓ W) = k ∧ (flat P U ∩ flat Q W).Nonempty) ↔
      d + e - n ≤ k ∧ k ≤ min d e) ∧
    ((∃ (P Q : X) (U W : Submodule K V), finrank K U = d ∧ finrank K W = e ∧
      finrank K ↥(U ⊓ W) = k ∧ ¬ (flat P U ∩ flat Q W).Nonempty) ↔
      d + e + 1 - n ≤ k ∧ k ≤ min d e) := by
  obtain ⟨P⟩ := (inferInstance : Nonempty X)
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · rintro ⟨R, Q, U, W, hu, hw, hk, hm⟩
    have hj := finrank_join_of_meet hm
    have hl := Submodule.finrank_le (joinDir R Q U W)
    have h₁ := Submodule.finrank_mono (inf_le_left : U ⊓ W ≤ U)
    have h₂ := Submodule.finrank_mono (inf_le_right : U ⊓ W ≤ W)
    omega
  · intro h
    obtain ⟨U, W, hu, hw, hk⟩ := directions K V (d := d) (e := e) (k := k)
      (by omega) h.2 (by omega)
    exact ⟨P, P, U, W, hu, hw, hk, P, self_mem_flat P U, self_mem_flat P W⟩
  · rintro ⟨R, Q, U, W, hu, hw, hk, hm⟩
    have hj := finrank_join_of_not_meet hm
    have hl := Submodule.finrank_le (joinDir R Q U W)
    have h₁ := Submodule.finrank_mono (inf_le_left : U ⊓ W ≤ U)
    have h₂ := Submodule.finrank_mono (inf_le_right : U ⊓ W ≤ W)
    omega
  · intro h
    obtain ⟨U, W, hu, hw, hk⟩ := directions K V (d := d) (e := e) (k := k)
      (by omega) h.2 (by omega)
    have hs := finrank_sum U W
    have hne : U ⊔ W ≠ ⊤ := by
      intro ht
      rw [ht, finrank_top] at hs
      omega
    obtain ⟨x, hx⟩ : ∃ x : V, x ∉ U ⊔ W := by
      by_contra! hmem
      exact hne (top_unique (fun x _ => hmem x))
    refine ⟨P, x +ᵥ P, U, W, hu, hw, hk, ?_⟩
    rwa [common_point_iff, vadd_vsub]

end Arche.Lessons.Astra.ClaimsDevGeoAffineMeetWhenFlatsMeet1.Table
