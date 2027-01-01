import Mathlib

set_option autoImplicit false

open Set Filter

namespace Arche.Lessons.Astra.ClaimsDevGrpCrystalSeventeenFootprints1.Footprint

abbrev Motion := ℂ ≃ᵃⁱ[ℝ] ℂ

def copy (Γ : Subgroup Motion) (F : Set ℂ) (γ : Γ) : Set ℂ := (γ : Motion) '' F

def pattern (Γ : Subgroup Motion) (F : Set ℂ) : Set ℂ := ⋃ γ : Γ, copy Γ F γ

/-- Bounded translation parts give local finiteness of the copies of a bounded footprint. -/
private theorem locallyFinite_copies (Γ : Subgroup Motion) {F : Set ℂ} (compact : IsCompact F)
    (discrete : ∀ r : ℝ, {γ : Motion | γ ∈ Γ ∧ ‖γ 0‖ ≤ r}.Finite) :
    LocallyFinite (copy Γ F) := by
  obtain ⟨R, bound⟩ := isBounded_iff_forall_norm_le.mp compact.isBounded
  intro x
  refine ⟨Metric.ball x 1, Metric.ball_mem_nhds x zero_lt_one, ?_⟩
  refine ((discrete (R + (‖x‖ + 1))).preimage
    (f := fun γ : Γ => (γ : Motion)) Subtype.val_injective.injOn).subset ?_
  rintro γ ⟨z, ⟨y, hy, rfl⟩, hz⟩
  refine ⟨γ.2, ?_⟩
  change dist ((γ : Motion) y) x < 1 at hz
  calc
    ‖(γ : Motion) 0‖ = dist ((γ : Motion) 0) 0 := (dist_zero_right _).symm
    _ ≤ dist ((γ : Motion) 0) ((γ : Motion) y) + dist ((γ : Motion) y) 0 := dist_triangle _ _ _
    _ ≤ R + (dist ((γ : Motion) y) x + dist x 0) := by
      exact add_le_add (by simpa using bound y hy) (dist_triangle _ _ _)
    _ ≤ R + (‖x‖ + 1) := by rw [dist_zero_right]; linarith

/-- A preconnected subset of the union that meets a copy is contained in that copy. -/
private theorem inside_copy {ι : Type*} {pieces : ι → Set ℂ}
    (locallyFinite : LocallyFinite pieces) (closed : ∀ i, IsClosed (pieces i))
    (disjoint : Pairwise fun i j => Disjoint (pieces i) (pieces j))
    {S : Set ℂ} (connected : IsPreconnected S) (inside : S ⊆ ⋃ i, pieces i)
    (i : ι) (meets : (S ∩ pieces i).Nonempty) : S ⊆ pieces i := by
  let others := ⋃ j : {j : ι // j ≠ i}, pieces j
  have otherClosed : IsClosed others :=
    (locallyFinite.comp_injective (f := pieces) Subtype.val_injective).isClosed_iUnion
      (fun j => closed j)
  have covers : S ⊆ pieces i ∪ others := by
    intro x hx
    obtain ⟨j, hj⟩ := mem_iUnion.mp (inside hx)
    by_cases h : j = i
    · exact Or.inl (h ▸ hj)
    · exact Or.inr (mem_iUnion.mpr ⟨⟨j, h⟩, hj⟩)
  intro x hx
  by_contra outside
  have meetsOther : (S ∩ others).Nonempty :=
    ⟨x, hx, (covers hx).resolve_left outside⟩
  obtain ⟨z, _, zi, zo⟩ :=
    isPreconnected_closed_iff.mp connected _ _ (closed i) otherClosed covers meets meetsOther
  obtain ⟨j, zj⟩ := mem_iUnion.mp zo
  exact Set.disjoint_left.mp (disjoint j.2.symm) zi zj

/-- The asymmetric-footprint claim in the plane, with discreteness as in
`grp.crystal.group`. The two inclusions come from applying connectedness to
the isometry and to its inverse. -/
theorem certificate (Γ : Subgroup Motion) (F : Set ℂ)
    (discrete : ∀ r : ℝ, {γ : Motion | γ ∈ Γ ∧ ‖γ 0‖ ≤ r}.Finite)
    (compact : IsCompact F) (connected : IsConnected F)
    (rigid : ∀ γ : Motion, γ '' F = F → γ = 1)
    (separate : Pairwise fun γ δ : Γ => Disjoint (copy Γ F γ) (copy Γ F δ))
    (g : Motion) (preserves : g '' pattern Γ F = pattern Γ F) : g ∈ Γ := by
  have localCopies := locallyFinite_copies Γ compact discrete
  have closed (γ : Γ) : IsClosed (copy Γ F γ) := (compact.image (γ : Motion).continuous).isClosed
  have original : F ⊆ pattern Γ F := by
    intro x hx
    exact mem_iUnion.mpr ⟨1, ⟨x, hx, rfl⟩⟩
  obtain ⟨p, hp⟩ := connected.nonempty
  have imageInside : g '' F ⊆ pattern Γ F := preserves ▸ image_mono original
  obtain ⟨γ, hγ⟩ := mem_iUnion.mp (imageInside (mem_image_of_mem g hp))
  have forward : g '' F ⊆ copy Γ F γ := by
    exact inside_copy localCopies closed separate
      (connected.isPreconnected.image g g.continuous.continuousOn) imageInside γ
      ⟨g p, mem_image_of_mem g hp, hγ⟩
  have inversePreserves : g.symm '' pattern Γ F = pattern Γ F := by
    calc
      g.symm '' pattern Γ F = g.symm '' (g '' pattern Γ F) :=
        congrArg (fun s : Set ℂ => g.symm '' s) preserves.symm
      _ = pattern Γ F := by simp [image_image]
  have inverseInside : g.symm '' copy Γ F γ ⊆ pattern Γ F :=
    inversePreserves ▸ image_mono (subset_iUnion (copy Γ F) γ)
  have reverse : g.symm '' copy Γ F γ ⊆ F := by
    have conn := ((connected.image (γ : Motion) (γ : Motion).continuous.continuousOn).isPreconnected)
    have bounded := inside_copy localCopies closed separate
      (conn.image g.symm g.symm.continuous.continuousOn) inverseInside (1 : Γ)
      ⟨p, ⟨g p, hγ, g.symm_apply_apply p⟩, ⟨p, hp, rfl⟩⟩
    simpa [copy] using bounded
  have equal : g '' F = copy Γ F γ :=
    subset_antisymm forward fun y hy => ⟨g.symm y, reverse (mem_image_of_mem g.symm hy),
      g.apply_symm_apply y⟩
  have fixes : ((γ : Motion)⁻¹ * g) '' F = F := by
    change (fun z => (γ : Motion).symm (g z)) '' F = F
    calc
      _ = (γ : Motion).symm '' (g '' F) := (image_image _ _ _).symm
      _ = F := by rw [equal, copy, image_image]; simp
  have identity := rigid _ fixes
  have h : g = (γ : Motion) := by
    calc
      g = (γ : Motion) * ((γ : Motion)⁻¹ * g) := by simp
      _ = (γ : Motion) := by rw [identity, mul_one]
  exact h ▸ γ.2

end Arche.Lessons.Astra.ClaimsDevGrpCrystalSeventeenFootprints1.Footprint
