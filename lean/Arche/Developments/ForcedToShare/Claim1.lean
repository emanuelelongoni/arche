import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dimension.Constructions

set_option autoImplicit false

namespace Arche.Developments.ForcedToShare.Claim1

open Module Submodule

/-!
Certificate for the claim `m1` of `dev.lin.dimension.meeting.forced-to-share`, stated in the opening
and in the section "Adding pairs". Dimensions are `Module.finrank`, the intersection is `⊓`.
-/

/-- The linear map `(x, y) ↦ (x, y, 0, 0)`. -/
def first (K : Type*) [Field K] : K × K →ₗ[K] (Fin 4 → K) where
  toFun p := ![p.1, p.2, 0, 0]
  map_add' p q := by ext i; fin_cases i <;> simp
  map_smul' c p := by ext i; fin_cases i <;> simp

/-- The linear map `(z, w) ↦ (0, 0, z, w)`. -/
def last (K : Type*) [Field K] : K × K →ₗ[K] (Fin 4 → K) where
  toFun p := ![0, 0, p.1, p.2]
  map_add' p q := by ext i; fin_cases i <;> simp
  map_smul' c p := by ext i; fin_cases i <;> simp

theorem first_injective (K : Type*) [Field K] : Function.Injective (first K) := by
  intro p q h
  exact Prod.ext (congrFun h 0) (congrFun h 1)

theorem last_injective (K : Type*) [Field K] : Function.Injective (last K) := by
  intro p q h
  exact Prod.ext (congrFun h 2) (congrFun h 3)

/-- In dimension 10 there are two subspaces of dimension 7 whose intersection has dimension 4. -/
theorem four_occurs {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    (hV : finrank K V = 10) :
    ∃ U W : Submodule K V, finrank K U = 7 ∧ finrank K W = 7 ∧
      finrank K (U ⊓ W : Submodule K V) = 4 := by
  have : FiniteDimensional K V := FiniteDimensional.of_finrank_pos (by omega)
  let b : Basis (Fin 10) K V := finBasisOfFinrankEq K V hV
  have key : ∀ g : Fin 7 → Fin 10, Function.Injective g →
      finrank K (span K (Set.range (b ∘ g))) = 7 := fun g hg => by
    simpa using finrank_span_eq_card (b.linearIndependent.comp g hg)
  let g : Fin 7 → Fin 10 := fun i => ⟨i, by omega⟩
  let h : Fin 7 → Fin 10 := fun i => ⟨i + 3, by omega⟩
  have h1 := key g (fun i j e => by simpa [g, Fin.ext_iff] using e)
  have h2 := key h (fun i j e => by simpa [h, Fin.ext_iff] using e)
  refine ⟨_, _, h1, h2, ?_⟩
  have hsup : span K (Set.range (b ∘ g)) ⊔ span K (Set.range (b ∘ h)) = ⊤ := by
    rw [← span_union, eq_top_iff, ← b.span_eq, span_le]
    rintro _ ⟨i, rfl⟩
    apply subset_span
    by_cases hi : (i : ℕ) < 7
    · exact Or.inl ⟨⟨i, hi⟩, rfl⟩
    · refine Or.inr ⟨⟨i - 3, by omega⟩, ?_⟩
      have : h ⟨i - 3, by omega⟩ = i := Fin.ext (by simp only [h]; omega)
      simp [this]
  have := finrank_sup_add_finrank_inf_eq (span K (Set.range (b ∘ g)))
    (span K (Set.range (b ∘ h)))
  rw [hsup, finrank_top] at this
  omega

/-- The claim `m1`. -/
theorem certificate (K : Type*) [Field K] :
    -- all `(x, y, 0, 0)` and all `(0, 0, z, w)`: dimension 2 each, and only 0 in common
    (∃ U W : Submodule K (Fin 4 → K),
      (∀ v, v ∈ U ↔ ∃ x y : K, v = ![x, y, 0, 0]) ∧
      (∀ v, v ∈ W ↔ ∃ z w : K, v = ![0, 0, z, w]) ∧
      finrank K U = 2 ∧ finrank K W = 2 ∧ U ⊓ W = ⊥) ∧
    -- two different planes through 0 in `K^3` meet in a line
    (∀ U W : Submodule K (Fin 3 → K), finrank K U = 2 → finrank K W = 2 → U ≠ W →
      finrank K (U ⊓ W : Submodule K (Fin 3 → K)) = 1) ∧
    -- two subspaces of dimension 7 in dimension 10: at least 4, and 4 occurs
    (∀ (V : Type*) [AddCommGroup V] [Module K V], finrank K V = 10 →
      (∀ U W : Submodule K V, finrank K U = 7 → finrank K W = 7 →
        4 ≤ finrank K (U ⊓ W : Submodule K V)) ∧
      ∃ U W : Submodule K V, finrank K U = 7 ∧ finrank K W = 7 ∧
        finrank K (U ⊓ W : Submodule K V) = 4) := by
  refine ⟨⟨LinearMap.range (first K), LinearMap.range (last K), ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · intro v
    exact ⟨fun ⟨p, hp⟩ => ⟨p.1, p.2, hp.symm⟩, fun ⟨x, y, h⟩ => ⟨(x, y), h.symm⟩⟩
  · intro v
    exact ⟨fun ⟨p, hp⟩ => ⟨p.1, p.2, hp.symm⟩, fun ⟨x, y, h⟩ => ⟨(x, y), h.symm⟩⟩
  · rw [LinearMap.finrank_range_of_inj (first_injective K)]; simp
  · rw [LinearMap.finrank_range_of_inj (last_injective K)]; simp
  · rw [eq_bot_iff]
    rintro v ⟨⟨p, hp⟩, ⟨q, hq⟩⟩
    rw [mem_bot]
    ext i
    fin_cases i
    · exact (congrFun hq 0).symm
    · exact (congrFun hq 1).symm
    · exact (congrFun hp 2).symm
    · exact (congrFun hp 3).symm
  · intro U W hU hW hne
    have h := finrank_sup_add_finrank_inf_eq U W
    have h3 : finrank K (U ⊔ W : Submodule K (Fin 3 → K)) ≤ 3 := by
      simpa using finrank_le (U ⊔ W)
    have hlt : finrank K U < finrank K (U ⊔ W : Submodule K (Fin 3 → K)) := by
      refine finrank_lt_finrank_of_lt (lt_of_le_of_ne le_sup_left fun e => hne ?_)
      have hle : W ≤ U := e ▸ le_sup_right
      exact (eq_of_le_of_finrank_eq hle (hW.trans hU.symm)).symm
    omega
  · intro V _ _ hV
    have : FiniteDimensional K V := FiniteDimensional.of_finrank_pos (by omega)
    refine ⟨fun U W hU hW => ?_, four_occurs hV⟩
    have h := finrank_sup_add_finrank_inf_eq U W
    have := finrank_le (U ⊔ W)
    omega

end Arche.Developments.ForcedToShare.Claim1
