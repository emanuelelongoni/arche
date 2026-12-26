import Arche.Lessons.GroupProofs.ExtensionsCharacters1.CharacterValues
import Arche.Lessons.GroupProofs.ExtensionsCharacters2.Shared
import Arche.Lessons.Induction.Support
import Mathlib.GroupTheory.Subgroup.Simple

/-!
`grp.rows.normal-subgroups.proof`: the normal subgroups of a finite group are the intersections of the
sets `K χ` where an irreducible character `χ` takes the value `χ 1`.
-/

set_option autoImplicit false

noncomputable section
namespace Arche.Lessons.Next.N11Rows.NormalSubgroups
open Module Representation Finset
open Arche.Lessons.Induction.Support (Irr irr_mem)
open Arche.Lessons.GroupProofs
open ExtensionsCharacters2.Shared (perm perm_apply perm_single)

variable {G : Type*} [Group G]

/-- The set `K_χ = {g | χ(g) = χ(e)}`. -/
def K (χ : G → ℂ) : Set G := {g | χ g = χ 1}

section
variable [Finite G] {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]

/-- Step 1: `χ(g) = χ(e)` holds exactly if `ρ(g) = 1`. -/
lemma mem_K (ρ : Representation ℂ G V) (g : G) : g ∈ K ρ.character ↔ ρ g = 1 := by
  change ρ.character g = ρ.character 1 ↔ _
  rw [ρ.char_one]
  exact (ExtensionsCharacters1.CharacterValues.character_values ρ g).2.2.2.2

/-- Step 1: `K_χ` is the kernel of `ρ`. -/
lemma K_eq_ker (ρ : Representation ℂ G V) : K ρ.character = (MonoidHom.ker ρ : Set G) :=
  Set.ext fun g => mem_K ρ g
end

/-- Step 2: for a normal subgroup `N` the kernel of the action on `ℂ[G/N]` is `N`. -/
lemma perm_eq_one (N : Subgroup G) [N.Normal] (g : G) : perm ℂ G (G ⧸ N) g = 1 ↔ g ∈ N := by
  classical
  constructor
  · intro h
    -- `g` fixes the basis vector of the coset `N`, so `gN = N`
    have e := LinearMap.congr_fun h (Pi.single ((1 : G) : G ⧸ N) (1 : ℂ))
    rw [perm_single, one_apply_eq_self] at e
    have e' := congrFun e (g • ((1 : G) : G ⧸ N))
    rw [Pi.single_eq_same, Pi.single_apply] at e'
    have fix : g • ((1 : G) : G ⧸ N) = ((1 : G) : G ⧸ N) := by
      by_contra ne
      rw [ite_eq_right ne] at e'
      exact one_ne_zero e'
    rw [MulAction.Quotient.smul_coe, smul_eq_mul, mul_one, eq_comm, QuotientGroup.eq] at fix
    simpa using fix
  · intro hg
    refine LinearMap.ext fun a => funext fun x => ?_
    rw [perm_apply, one_apply_eq_self]
    obtain ⟨h, rfl⟩ := QuotientGroup.mk_surjective x
    -- `g⁻¹hN = hN` since `h⁻¹gh` lies in `N`
    congr 1
    change ((g⁻¹ * h : G) : G ⧸ N) = (h : G ⧸ N)
    rw [QuotientGroup.eq]
    have := (inferInstance : N.Normal).conj_mem _ hg h⁻¹
    simpa [mul_assoc] using this

variable [Finite G]

/-- Step 2: a normal subgroup is an intersection of kernels of irreducible characters. -/
lemma normal_eq (N : Subgroup G) [N.Normal] :
    ∃ (k : ℕ) (ψ : Fin k → G → ℂ), (∀ i, ψ i ∈ Irr ℂ G) ∧ (N : Set G) = ⋂ i, K (ψ i) := by
  have := Fintype.ofFinite (G ⧸ N)
  let ρ := perm ℂ G (G ⧸ N)
  obtain ⟨k, U, dec⟩ := ExtensionsCharacters1.CompleteReducibility.complete_reducibility
    (by exact_mod_cast Nat.card_pos.ne' : (Nat.card G : ℂ) ≠ 0) ρ
  refine ⟨k, fun i => (U i).toRepresentation.character, fun i => ?_, ?_⟩
  · have := dec.irreducible i
    exact irr_mem _
  ext g
  rw [SetLike.mem_coe, ← perm_eq_one N g, Set.mem_iInter]
  simp_rw [mem_K]
  -- an element acts as the identity exactly if it does so on each summand
  constructor
  · intro h i
    exact LinearMap.ext fun v => Subtype.ext (LinearMap.congr_fun h v.1)
  · intro h
    refine LinearMap.ext fun v => ?_
    have hv : v ∈ ⨆ i, (U i).toSubmodule := dec.internal.submodule_iSup_eq_top ▸ Submodule.mem_top
    induction hv using Submodule.iSup_induction' with
    | mem i x hx => exact congrArg Subtype.val (LinearMap.congr_fun (h i) ⟨x, hx⟩)
    | zero => simp
    | add x y _ _ hx hy => rw [map_add, map_add, hx, hy]

/-- Part (a). -/
lemma part_a (S : Set G) : (∃ N : Subgroup G, N.Normal ∧ (N : Set G) = S) ↔
    ∃ T ⊆ Irr ℂ G, S = ⋂ χ ∈ T, K χ := by
  constructor
  · rintro ⟨N, hN, rfl⟩
    obtain ⟨k, ψ, irr, h⟩ := normal_eq N
    exact ⟨Set.range ψ, by rintro _ ⟨i, rfl⟩; exact irr i, by rw [h, Set.biInter_range]⟩
  · rintro ⟨T, hT, rfl⟩
    -- intersections of normal subgroups are normal
    have ker (χ : T) : ∃ N : Subgroup G, N.Normal ∧ (N : Set G) = K χ.1 := by
      obtain ⟨n, ρ, _, h⟩ := hT χ.2
      exact ⟨MonoidHom.ker ρ, inferInstance, by rw [← h, K_eq_ker]⟩
    choose N normal hN using ker
    refine ⟨⨅ χ, N χ, Subgroup.normal_iInf_normal normal, ?_⟩
    rw [Subgroup.coe_iInf, Set.biInter_eq_iInter]
    exact Set.iInter_congr hN

/-- Step 3: an irreducible character with `K_χ = G` is the trivial character. -/
lemma trivial_of_full {χ : G → ℂ} (hχ : χ ∈ Irr ℂ G) (h : K χ = Set.univ) : χ = 1 := by
  obtain ⟨n, ρ, irr, rfl⟩ := hχ
  have one (g : G) : ρ g = 1 := (mem_K ρ g).mp (h ▸ Set.mem_univ g)
  have := ExtensionsCharacters2.Shared.nontrivial irr
  obtain ⟨v, hv⟩ := exists_ne (0 : Fin n → ℂ)
  -- every line is invariant, so the dimension is `1`
  have dim := (ExtensionsCharacters2.Shared.line irr v hv fun g => ⟨1, by rw [one]; simp⟩).2
  funext g
  have := h ▸ Set.mem_univ g
  change ρ.character g = ρ.character 1 at this
  rw [this, ρ.char_one, dim]
  simp

/-- Certifies `grp.rows.normal-subgroups.proof`. The trivial character is the function `1`; the
intersection over the empty set of characters is `G`. -/
theorem normalSubgroups (G : Type*) [Group G] [Finite G] :
    (∀ S : Set G, (∃ N : Subgroup G, N.Normal ∧ (N : Set G) = S) ↔
      ∃ T ⊆ Irr ℂ G, S = ⋂ χ ∈ T, K χ) ∧
    (Nontrivial G → (IsSimpleGroup G ↔ ∀ χ ∈ Irr ℂ G, χ ≠ 1 → K χ = {1})) := by
  refine ⟨part_a, fun nt => ⟨fun simple χ hχ ne => ?_, fun h => ?_⟩⟩
  · obtain ⟨N, normal, hN⟩ := (part_a (K χ)).mpr ⟨{χ}, by simpa using hχ, by simp⟩
    rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal N with e | e
    · rw [← hN, e, Subgroup.coe_bot]
    · exact absurd (trivial_of_full hχ (by rw [← hN, e, Subgroup.coe_top])) ne
  · refine { eq_bot_or_eq_top_of_normal := fun N normal => ?_ }
    obtain ⟨T, hT, eq⟩ := (part_a (N : Set G)).mp ⟨N, normal, rfl⟩
    by_cases all : ∀ χ ∈ T, χ = 1
    · -- only the set `G` occurs
      right
      rw [← Subgroup.coe_eq_univ, eq]
      refine Set.eq_univ_of_forall fun g => Set.mem_iInter₂.mpr fun χ hχ => ?_
      rw [all χ hχ]; rfl
    · -- the set `{e}` occurs
      left
      push Not at all
      obtain ⟨χ, hχ, ne⟩ := all
      rw [Subgroup.eq_bot_iff_forall]
      intro g hg
      have : g ∈ (N : Set G) := hg
      rw [eq] at this
      have := Set.mem_iInter₂.mp this χ hχ
      rwa [h χ (hT hχ) ne] at this

end Arche.Lessons.Next.N11Rows.NormalSubgroups
