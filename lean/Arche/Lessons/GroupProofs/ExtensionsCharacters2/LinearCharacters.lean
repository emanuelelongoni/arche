import Arche.Lessons.GroupProofs.ExtensionsCharacters1.CharacterProperties
import Arche.Lessons.GroupProofs.ExtensionsCharacters2.AbelianScalars
import Mathlib.GroupTheory.Abelianization.Finite
import Mathlib.GroupTheory.FiniteAbelian.Duality
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed

set_option autoImplicit false

noncomputable section
namespace Arche.Lessons.GroupProofs.ExtensionsCharacters2.LinearCharacters
open Module Representation
open Arche.Lessons.GroupProofs.ExtensionsCharacters1

/-- `χ` is a character of degree `1`: the character of a finite-dimensional representation, with `χ(1) = 1`. -/
def DegreeOne {G : Type*} [Group G] (χ : G → ℂ) : Prop :=
  ∃ (V : Type) (_ : AddCommGroup V) (_ : Module ℂ V) (_ : FiniteDimensional ℂ V)
    (ρ : Representation ℂ G V), ρ.character = χ ∧ χ 1 = 1

variable {G : Type*} [Group G]

lemma degree {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] (ρ : Representation ℂ G V) :
    ρ.character 1 = 1 ↔ finrank ℂ V = 1 := by
  rw [character, map_one, LinearMap.trace_one]
  exact_mod_cast Iff.rfl

/-- The representation on `ℂ` in which `g` is multiplication by `l(g)`. -/
def scalar (l : G →* ℂˣ) : Representation ℂ G ℂ where
  toFun g := (l g : ℂ) • LinearMap.id
  map_one' := by ext; simp
  map_mul' g h := by ext; simp [mul_comm]

lemma scalar_character (l : G →* ℂˣ) (g : G) : (scalar l).character g = l g := by
  change LinearMap.trace ℂ ℂ ((l g : ℂ) • LinearMap.id) = _
  rw [map_smul, LinearMap.trace_id]
  simp

/-- A one-dimensional representation is given by a homomorphism to `ℂˣ`, its character. -/
lemma given {V : Type*} [AddCommGroup V] [Module ℂ V] (h : finrank ℂ V = 1) (ρ : Representation ℂ G V) :
    ∃ l : G →* ℂˣ, ∀ g, ρ.character g = l g ∧ ∀ v, ρ g v = (l g : ℂ) • v := by
  have : FiniteDimensional ℂ V := .of_finrank_pos (h ▸ one_pos)
  have act (g : G) (v : V) : ρ g v = ρ.character g • v :=
    LinearMap.congr_fun (CharacterProperties.line ρ h g) v
  obtain ⟨v, hv⟩ := finrank_pos_iff_exists_ne_zero.mp (h ▸ one_pos : 0 < finrank ℂ V)
  let l : G →* ℂ :=
    { toFun := ρ.character
      map_one' := (degree ρ).mpr h
      map_mul' := fun g k => smul_left_injective ℂ hv (by
        change ρ.character (g * k) • v = (ρ.character g * ρ.character k) • v
        rw [← act, map_mul, mul_apply_eq_comp, act k, map_smul, act g, smul_smul, mul_comm]) }
  exact ⟨l.toHomUnits, fun g => ⟨rfl, act g⟩⟩

/-- Characters of degree `1` are the homomorphisms to `ℂˣ`. -/
lemma degreeOne_iff (χ : G → ℂ) : DegreeOne χ ↔ ∃ l : G →* ℂˣ, χ = fun g => (l g : ℂ) := by
  constructor
  · rintro ⟨V, _, _, _, ρ, rfl, h⟩
    obtain ⟨l, hl⟩ := given ((degree ρ).mp h) ρ
    exact ⟨l, funext fun g => (hl g).1⟩
  · rintro ⟨l, rfl⟩
    exact ⟨ℂ, _, _, inferInstance, scalar l, funext (scalar_character l), by simp⟩

/-- Two one-dimensional representations are isomorphic exactly when their characters agree: if both are
given by `l`, every linear bijection is an isomorphism. -/
lemma iso_iff {V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    (hV : finrank ℂ V = 1) (hW : finrank ℂ W = 1) (ρ : Representation ℂ G V) (σ : Representation ℂ G W) :
    Nonempty (ρ.Equiv σ) ↔ ρ.character = σ.character := by
  refine ⟨fun ⟨T⟩ => CharacterProperties.iso T, fun h => ?_⟩
  have : FiniteDimensional ℂ V := .of_finrank_pos (hV ▸ one_pos)
  have : FiniteDimensional ℂ W := .of_finrank_pos (hW ▸ one_pos)
  let T : V ≃ₗ[ℂ] W := LinearEquiv.ofFinrankEq V W (hV.trans hW.symm)
  refine ⟨.mk T fun g => LinearMap.ext fun v => ?_⟩
  change T (ρ g v) = σ g (T v)
  rw [CharacterProperties.line ρ hV, CharacterProperties.line σ hW, h]
  simp

/-- The number of homomorphisms to `ℂˣ`: they factor through the abelianisation. -/
lemma count [Finite G] : Nat.card {χ : G → ℂ // DegreeOne χ} = (commutator G).index := by
  let e : (G →* ℂˣ) ≃ {χ : G → ℂ // DegreeOne χ} :=
    Equiv.ofBijective (fun l => ⟨fun g => l g, (degreeOne_iff _).mpr ⟨l, rfl⟩⟩) <| by
      refine ⟨fun l m h => ?_, fun ⟨χ, h⟩ => ?_⟩
      · ext g; exact congrFun (congrArg Subtype.val h) g
      · obtain ⟨l, rfl⟩ := (degreeOne_iff χ).mp h
        exact ⟨l, rfl⟩
  rw [← Nat.card_congr e, Nat.card_congr (Group.Abelianization.lift (G := G) (A := ℂˣ)),
    CommGroup.card_monoidHom_of_hasEnoughRootsOfUnity (Group.Abelianization G) ℂ]
  rfl

/-- Certifies `grp.extensions.linear-characters.proof-factor-through-the-abelianisation`. The clauses are:
part 1 (degree one characters are the homomorphisms to `ℂˣ`; every one-dimensional representation acts by
its character and is irreducible; isomorphism), part 2 (the number, constancy on cosets), and the closing
sentence (divisibility, the criterion for abelian groups in both directions). -/
theorem linear_characters [Finite G] :
    ((∀ χ : G → ℂ, DegreeOne χ ↔ ∃ l : G →* ℂˣ, χ = fun g => (l g : ℂ)) ∧
      (∀ {V : Type*} [AddCommGroup V] [Module ℂ V] (ρ : Representation ℂ G V), finrank ℂ V = 1 →
        IsIrreducible ρ ∧ ∃ l : G →* ℂˣ, ∀ g, ρ.character g = l g ∧ ∀ v, ρ g v = (l g : ℂ) • v) ∧
      (∀ {V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
        (ρ : Representation ℂ G V) (σ : Representation ℂ G W), finrank ℂ V = 1 → finrank ℂ W = 1 →
          (Nonempty (ρ.Equiv σ) ↔ ρ.character = σ.character))) ∧
    (Nat.card {χ : G → ℂ // DegreeOne χ} = (commutator G).index ∧
      ∀ χ : G → ℂ, DegreeOne χ → ∀ g, ∀ x ∈ commutator G, χ (g * x) = χ g) ∧
    ((commutator G).index ∣ Nat.card G ∧
      ((∀ g h : G, g * h = h * g) → ∀ {V : Type*} [AddCommGroup V] [Module ℂ V]
        (ρ : Representation ℂ G V), IsIrreducible ρ → ρ.character 1 = 1) ∧
      ((∀ (d : ℕ) (τ : Representation ℂ G (Fin d → ℂ)), IsIrreducible τ → τ.character 1 = 1) →
        ∀ g h : G, g * h = h * g)) := by
  refine ⟨⟨degreeOne_iff, fun ρ h => ⟨Shared.irreducible_of_line h ρ, given h ρ⟩,
      fun ρ σ hV hW => iso_iff hV hW ρ σ⟩, ⟨count, fun χ h g x hx => ?_⟩, Subgroup.index_dvd_card _,
    fun comm _ _ _ ρ irr => ?_, fun all => ?_⟩
  · obtain ⟨l, rfl⟩ := (degreeOne_iff χ).mp h
    have : l x = 1 := Group.Abelianization.commutator_le_ker l hx
    change ((l (g * x) : ℂˣ) : ℂ) = l g
    rw [map_mul, this, mul_one]
  · have := (Shared.finite_dimensional irr).1
    exact (degree ρ).mpr (AbelianScalars.part_one comm ρ irr).2
  · exact AbelianScalars.part_two fun d τ hτ => by simpa using (degree τ).mp (all d τ hτ)

end Arche.Lessons.GroupProofs.ExtensionsCharacters2.LinearCharacters
