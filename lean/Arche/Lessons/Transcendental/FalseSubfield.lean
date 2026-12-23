import Arche.Lessons.Transcendental.Steinitz

/-!
# A proper subfield of `ℂ` that is isomorphic to `ℂ`
(`fld.transcendental.false-subfield.witness`)

`Steinitz.relClosure ℚ S` is the field of all complex numbers that are algebraic over `ℚ(S)`.
-/

set_option autoImplicit false

namespace Arche.Lessons.Transcendental.FalseSubfield

open IntermediateField Cardinal Arche.Lessons.Transcendental.Basis
  Arche.Lessons.Transcendental.Steinitz

universe u

/-- Step 3. In an infinite set there is a sequence `b₀, b₁, …` of distinct elements that starts
with a given one. The map `bₙ ↦ bₙ₊₁` that fixes all other elements is a bijection onto the
complement of `b₀`. -/
theorem shift {X : Type u} [Infinite X] (b₀ : X) :
    ∃ F : X → X, Function.Injective F ∧ Set.range F = {b₀}ᶜ := by
  obtain ⟨g, hg⟩ : ∃ g : ℕ → X, Function.Injective g ∧ ∀ n, g n ≠ b₀ := by
    have : Infinite ({b₀}ᶜ : Set X) := (Set.finite_singleton b₀).infinite_compl.to_subtype
    let g := Infinite.natEmbedding ({b₀}ᶜ : Set X)
    exact ⟨fun n => g n, Subtype.val_injective.comp g.injective, fun n => (g n).2⟩
  let b : ℕ → X := fun n => Nat.casesOn n b₀ g
  have hb : Function.Injective b := by
    rintro (_ | m) (_ | n) h
    · rfl
    · exact absurd h.symm (hg.2 n)
    · exact absurd h (hg.2 m)
    · rw [hg.1 h]
  let F : X → X := Function.extend b (fun n => b (n + 1)) id
  have h1 : ∀ n, F (b n) = b (n + 1) := fun n => hb.extend_apply _ _ n
  have h2 : ∀ x, (¬ ∃ n : ℕ, b n = x) → F x = x := fun x hx => Function.extend_apply' _ _ x hx
  refine ⟨F, fun x y h => ?_, Set.ext fun y => ⟨?_, fun hy => ?_⟩⟩
  · rcases em (∃ n : ℕ, b n = x) with hx | hx <;> rcases em (∃ n : ℕ, b n = y) with hy | hy
    · obtain ⟨m, rfl⟩ := hx
      obtain ⟨n, rfl⟩ := hy
      rw [h1, h1] at h
      rw [Nat.succ_injective (hb h)]
    · obtain ⟨m, rfl⟩ := hx
      rw [h1, h2 y hy] at h
      exact absurd ⟨m + 1, h⟩ hy
    · obtain ⟨n, rfl⟩ := hy
      rw [h1, h2 x hx] at h
      exact absurd ⟨n + 1, h.symm⟩ hx
    · rwa [h2 x hx, h2 y hy] at h
  · rintro ⟨x, rfl⟩
    rcases em (∃ n : ℕ, b n = x) with hx | hx
    · obtain ⟨n, rfl⟩ := hx
      rw [h1]
      exact hg.2 n
    · rw [h2 x hx]
      exact fun e => hx ⟨0, (Set.mem_singleton_iff.mp e).symm⟩
  · rcases em (∃ n : ℕ, b n = y) with h | h
    · obtain ⟨_ | n, rfl⟩ := h
      · exact absurd rfl hy
      · exact ⟨b n, h1 n⟩
    · exact ⟨y, h2 y h⟩

/-- `fld.transcendental.false-subfield.witness`, steps 1–3. Leave out one element `b₀` of a
transcendence basis `B` of `ℂ/ℚ`. The field `L` of all numbers that are algebraic over
`ℚ(B \ {b₀})` is algebraically closed with the transcendence basis `B \ {b₀}`, it does not
contain `b₀`, and it is isomorphic to `ℂ`. -/
theorem witness {B : Set ℂ} (hB : IsTranscendenceBasis ℚ ((↑) : B → ℂ)) {b₀ : ℂ} (hb : b₀ ∈ B) :
    let L := relClosure ℚ (B \ {b₀})
    IsAlgClosed L ∧
    IsTranscendenceBasis ℚ ((↑) : ↥((↑) ⁻¹' (B \ {b₀}) : Set L) → L) ∧
    b₀ ∉ L ∧ Nonempty (L ≃+* ℂ) := by
  intro L
  have hsub : B \ {b₀} ⊆ B := Set.sdiff_subset
  -- Step 1
  have hcl : IsAlgClosed L := relClosure_closed _
  have hLb : IsTranscendenceBasis ℚ ((↑) : ↥((↑) ⁻¹' (B \ {b₀}) : Set L) → L) :=
    relClosure_basis (hB.1.mono hsub)
  -- Step 2
  have hb₀ : b₀ ∉ L := fun h =>
    transcendental_rest hB.1 hsub hb (fun h => h.2 rfl) (mem_relClosure.mp h)
  refine ⟨hcl, hLb, hb₀, ?_⟩
  -- Step 3
  have : Uncountable ℂ := Complex.ofReal_injective.uncountable
  have : Infinite B := infinite_iff.mpr (card_basis hB ▸ aleph0_le_mk ℂ)
  obtain ⟨F, hFi, hFr⟩ := shift (⟨b₀, hb⟩ : B)
  have hF : ∀ b : B, (F b : ℂ) ∈ B \ {b₀} := fun b => ⟨(F b).2, fun e => by
    have : F b ∈ ({⟨b₀, hb⟩}ᶜ : Set B) := hFr ▸ Set.mem_range_self b
    exact this (Subtype.ext e)⟩
  let β : B → ↥((↑) ⁻¹' (B \ {b₀}) : Set L) := fun b =>
    ⟨⟨F b, mem_relClosure.mpr (isAlgebraic_mem (hF b))⟩, hF b⟩
  have hβ : Function.Bijective β := by
    refine ⟨fun x y h => hFi (Subtype.ext ?_), fun ⟨⟨c, hc⟩, hcB⟩ => ?_⟩
    · exact congrArg (fun z : ↥((↑) ⁻¹' (B \ {b₀}) : Set L) => ((z : L) : ℂ)) h
    · have : (⟨c, hcB.1⟩ : B) ∈ Set.range F := by
        rw [hFr]
        exact fun e => hcB.2 (congrArg Subtype.val (Set.mem_singleton_iff.mp e))
      obtain ⟨x, hx⟩ := this
      exact ⟨x, Subtype.ext (Subtype.ext (congrArg (fun z : B => (z : ℂ)) hx))⟩
  obtain ⟨τ, -⟩ := ClosedExtension.closed_extension hB hLb (RingEquiv.refl ℚ)
    (Equiv.ofBijective β hβ)
  exact ⟨τ.symm⟩

/-- `fld.transcendental.false-subfield.witness`. The claim that a subfield of `ℂ` which is
isomorphic to `ℂ` is all of `ℂ` is false. -/
theorem false_subfield : ¬ ∀ L : Subfield ℂ, Nonempty (L ≃+* ℂ) → L = ⊤ := by
  intro h
  have : Uncountable ℂ := Complex.ofReal_injective.uncountable
  obtain ⟨B, hB⟩ := exists_basis_univ ℚ ℂ
  have : Infinite B := infinite_iff.mpr (card_basis hB ▸ aleph0_le_mk ℂ)
  obtain ⟨b₀⟩ := (inferInstance : Nonempty B)
  obtain ⟨-, -, hb, he⟩ := witness hB b₀.2
  have := h (relClosure ℚ (B \ {(b₀ : ℂ)})).toSubfield he
  exact hb (show (b₀ : ℂ) ∈ (relClosure ℚ (B \ {(b₀ : ℂ)})).toSubfield from
    this ▸ Subfield.mem_top _)

end Arche.Lessons.Transcendental.FalseSubfield
