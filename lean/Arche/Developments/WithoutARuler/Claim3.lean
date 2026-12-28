import Arche.Lessons.First.G1Affine.Thales

set_option autoImplicit false

/-!
Certificate for the claim `m3` of `dev.geo.affine.thales.without-a-ruler`, stated in the section
"Sunlight forgets one direction" and in the pause after it. The theorem of Thales is that of
`geo.affine.thales.proof`.
-/

namespace Arche.Developments.WithoutARuler.Claim3

open Lessons.First.G1Affine.Thales (IsLine IsRatio part_a)

section
variable {K V X : Type*} [Field K] [AddCommGroup V] [Module K V] [AddTorsor V X]

/-- The flat `F` crosses the line `l` in the point `A`: this is their only common point. -/
def Crosses (F l : AffineSubspace K X) (A : X) : Prop := (F : Set X) ∩ l = {A}

theorem Crosses.left {F l : AffineSubspace K X} {A : X} (h : Crosses F l A) : A ∈ F :=
  (h.symm.subset rfl : A ∈ (F : Set X) ∩ l).1

theorem Crosses.right {F l : AffineSubspace K X} {A : X} (h : Crosses F l A) : A ∈ l :=
  (h.symm.subset rfl : A ∈ (F : Set X) ∩ l).2

/-- A line that crosses `F` in one point does not have a direction inside that of `F`. -/
theorem Crosses.not_le {F l : AffineSubspace K X} {A B : X} (h : Crosses F l A) (hB : B ∈ l)
    (hAB : A ≠ B) : ¬ l.direction ≤ F.direction := by
  intro hle
  have h1 : B ∈ F := (AffineSubspace.vsub_right_mem_direction_iff_mem h.left B).1
    (hle (AffineSubspace.vsub_mem_direction hB h.right))
  exact hAB (h.subset ⟨h1, hB⟩ : B = A).symm

/-- Three parallel flats across two lines, in every dimension. -/
theorem three_parallels {F₁ F₂ F₃ l l' : AffineSubspace K X} (h₂ : F₂.direction = F₁.direction)
    (h₃ : F₃.direction = F₁.direction) (hl : IsLine l) (hl' : IsLine l') {A B C A' B' C' : X}
    (hA : Crosses F₁ l A) (hB : Crosses F₂ l B) (hC : Crosses F₃ l C) (hA' : Crosses F₁ l' A')
    (hB' : Crosses F₂ l' B') (hC' : Crosses F₃ l' C') (hAB : A ≠ B) :
    A' ≠ B' ∧ (∃ t : K, C -ᵥ A = t • (B -ᵥ A : V)) ∧
      ∀ t : K, C -ᵥ A = t • (B -ᵥ A : V) → C' -ᵥ A' = t • (B' -ᵥ A' : V) := by
  obtain ⟨h, t, ht, ht'⟩ := part_a F₁.direction l l' hl hl' (hA.not_le hB.right hAB) hA.right
    hB.right hC.right hAB hA'.right hB'.right hC'.right
    (AffineSubspace.vsub_mem_direction hA'.left hA.left)
    (h₂ ▸ AffineSubspace.vsub_mem_direction hB'.left hB.left)
    (h₃ ▸ AffineSubspace.vsub_mem_direction hC'.left hC.left)
  refine ⟨h, ⟨t, ht.2⟩, fun r hr => ?_⟩
  rw [IsRatio.unique ⟨ht.1, hr⟩ ht]
  exact ht'.2

/-- A stick `u` along the rays has the shadow `0`. -/
theorem no_shadow {R G : Submodule K V} (hRG : R ⊓ G = ⊥) {u s : V} (hu : u ∈ R) (hs : s ∈ G)
    (h : s - u ∈ R) : s = 0 := by
  have h1 : s ∈ R ⊓ G := ⟨(R.sub_mem_iff_left hu).1 h, hs⟩
  rwa [hRG, Submodule.mem_bot] at h1

end

/-- The claim `m3`. -/
theorem certificate (K V X : Type*) [Field K] [AddCommGroup V] [Module K V] [AddTorsor V X] :
    -- three parallel lines of a plane, or three parallel planes of a space of dimension 3
    (∀ n : ℕ, Module.finrank K V = n + 1 → (n = 1 ∨ n = 2) →
      ∀ F₁ F₂ F₃ l l' : AffineSubspace K X, Module.finrank K F₁.direction = n →
      F₂.direction = F₁.direction → F₃.direction = F₁.direction → IsLine l → IsLine l' →
      ∀ A B C A' B' C' : X, Crosses F₁ l A → Crosses F₂ l B → Crosses F₃ l C →
      Crosses F₁ l' A' → Crosses F₂ l' B' → Crosses F₃ l' C' → A ≠ B →
      A' ≠ B' ∧ (∃ t : K, C -ᵥ A = t • (B -ᵥ A : V)) ∧
        ∀ t : K, C -ᵥ A = t • (B -ᵥ A : V) → C' -ᵥ A' = t • (B' -ᵥ A' : V)) ∧
    -- a stick with the foot `P` and the shift `u` along the rays `R`, on the ground `P + G`:
    (∀ R G : Submodule K V, R ⊓ G = ⊥ → ∀ u ∈ R,
      -- all its points `P + ru` have the same single shadow `P`
      (∀ (P S : X) (r : K), (S -ᵥ P ∈ G ∧ S -ᵥ (r • u +ᵥ P) ∈ R) ↔ S = P) ∧
      -- and for the shadows `s` of `u` and `s'` of any multiple `u'` one has `s' = ts` for every `t`
      ∀ (s s' : V) (t₀ : K), s ∈ G → s' ∈ G → s - u ∈ R → s' - t₀ • u ∈ R →
        s = 0 ∧ ∀ t : K, s' = t • s) := by
  refine ⟨fun n _ _ F₁ F₂ F₃ l l' _ h₂ h₃ hl hl' A B C A' B' C' hA hB hC hA' hB' hC' hAB =>
    three_parallels h₂ h₃ hl hl' hA hB hC hA' hB' hC' hAB, fun R G hRG u hu => ⟨?_, ?_⟩⟩
  · intro P S r
    constructor
    · rintro ⟨h1, h2⟩
      rw [vsub_vadd_eq_vsub_sub] at h2
      exact vsub_eq_zero_iff_eq.1 (no_shadow hRG (R.smul_mem r hu) h1 h2)
    · rintro rfl
      rw [vsub_vadd_eq_vsub_sub, vsub_self, zero_sub]
      exact ⟨G.zero_mem, R.neg_mem (R.smul_mem r hu)⟩
  · intro s s' t₀ hs hs' h h'
    have h1 := no_shadow hRG hu hs h
    refine ⟨h1, fun t => ?_⟩
    rw [no_shadow hRG (R.smul_mem t₀ hu) hs' h', h1, smul_zero]

end Arche.Developments.WithoutARuler.Claim3
