import Arche.Lessons.Singular.Excision

namespace Arche.Lessons.Astra.ClaimsHomology1.Shared

open Arche.Lessons.Singular
open Pairs Chains Subdivision Arche.Lessons.Singular.Small
open Function
noncomputable section
variable {R : Type} [CommRing R] {X : Type} [TopologicalSpace X]
abbrev Chain (R X : Type) [TopologicalSpace X] (k : ℕ) := C(Δ k,X) →₀ R

/-- The index counts vertices, including the augmentation at zero. -/
def Fills {k : ℕ} (U : Set X) (z : Chain R X k) :=
  ∃ a ∈ (within R U).S (k+1), bd R X k a = z

theorem refineInside {𝒰 : Set (Set X)} {U : Set X}
    (h : ∀ x ∈ U, ∃ V ∈ 𝒰, x ∈ interior V) {k : ℕ}
    (c : Chain R X k) (hc : c ∈ (within R U).S k) :
    ∃ n, (sS R X k)^[n] c ∈ (small R 𝒰).S k := by
  let f := Chains.val U
  let cover := (fun V => f ⁻¹' V) '' 𝒰
  have hcover (x : U) : ∃ W ∈ cover, x ∈ interior W := by
    obtain ⟨V,hV,hx⟩ := h x x.property
    exact ⟨_,⟨V,hV,rfl⟩,preimage_interior_subset_interior_preimage f.continuous hx⟩
  obtain ⟨u,_,hu⟩ := val_onto k c hc
  change psh R f k u = c at hu
  obtain ⟨n,hn⟩ := Small.eventually hcover k u
  have com : Semiconj (psh R f k) (sS R U k) (sS R X k) :=
    fun x => (sS_psh f k x).symm
  refine ⟨n,?_⟩
  rw [← hu, ← com.iterate_right n u]
  refine supported_into (f := psh R f k) (fun σ hσ => ?_) _ hn
  rw [psh_single]
  apply Finsupp.single_mem_supported
  rcases hσ with hk|⟨_,⟨V,hV,rfl⟩,hs⟩
  · exact Or.inl hk
  · exact Or.inr ⟨V,hV,hs⟩

/-- Undo subdivision on the prescribed boundary by the chain homotopy. -/
theorem restore {𝒰 : Set (Set X)} {k : ℕ} (n : ℕ) (c : Chain R X (k+2))
    (hz : bd R X (k+1) c ∈ (small R 𝒰).S (k+1))
    (hn : (sS R X (k+2))^[n] c ∈ (small R 𝒰).S (k+2)) :
    ∃ u ∈ (small R 𝒰).S (k+2), bd R X (k+1) u = bd R X (k+1) c := by
  induction n generalizing c with
  | zero => exact ⟨c,hn,rfl⟩
  | succ n ih =>
    obtain ⟨u,hu,he⟩ := ih (sS R X (k+2) c)
      (by rw [sS_bd]; exact S_small 𝒰 _ _ hz) hn
    refine ⟨u + sT R X (k+1) (bd R X (k+1) c),
      Submodule.add_mem _ hu (T_small 𝒰 _ _ hz), ?_⟩
    have e := sT_bd k (bd R X (k+1) c)
    rw [bdd, map_zero, add_zero] at e
    rw [map_add, he, sS_bd, e, add_sub_cancel]

end
end Arche.Lessons.Astra.ClaimsHomology1.Shared
