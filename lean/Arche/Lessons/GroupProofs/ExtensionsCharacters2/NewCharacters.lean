import Mathlib.RepresentationTheory.Character
import Mathlib.RepresentationTheory.Irreducible
import Mathlib.Analysis.Complex.Basic

set_option autoImplicit false

noncomputable section
namespace Arche.Lessons.GroupProofs.ExtensionsCharacters2.NewCharacters
open Representation

variable {G V : Type*} [Group G] [AddCommGroup V] [Module ℂ V]

/-- `U` is an invariant subspace. -/
def Invariant {H : Type*} [Group H] (ρ : Representation ℂ H V) (U : Submodule ℂ V) : Prop :=
  ∀ g, ∀ u ∈ U, ρ g u ∈ U

/-- Representations on one space with the same invariant subspaces are irreducible together. -/
lemma irreducible_iff {H K : Type*} [Group H] [Group K] (ρ : Representation ℂ H V)
    (σ : Representation ℂ K V) (same : ∀ U, Invariant ρ U ↔ Invariant σ U) :
    IsIrreducible ρ ↔ IsIrreducible σ := by
  let e : Subrepresentation ρ ≃o Subrepresentation σ :=
    { toFun := fun U => ⟨U.toSubmodule, fun g u hu =>
        (same U.toSubmodule).mp (fun g _ hu => U.apply_mem_toSubmodule g hu) g u hu⟩
      invFun := fun U => ⟨U.toSubmodule, fun g u hu =>
        (same U.toSubmodule).mpr (fun g _ hu => U.apply_mem_toSubmodule g hu) g u hu⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_rel_iff' := Iff.rfl }
  exact e.isSimpleOrder_iff

/-- The representation `g ↦ l(g) ρ(g)`. -/
def twist (l : G →* ℂˣ) (ρ : Representation ℂ G V) : Representation ℂ G V where
  toFun g := (l g : ℂ) • ρ g
  map_one' := by simp
  map_mul' g h := by
    rw [map_mul, map_mul, Units.val_mul, smul_mul_smul_comm]

/-- Certifies `grp.extensions.new-characters-from-old.proof-the-operators-are-the-same-up-to-scalars`. Part 1
is about the composite of `ρ` with the quotient map, part 2 about `twist l ρ`. -/
theorem new_characters :
    (∀ (N : Subgroup G) [N.Normal] (ρ : Representation ℂ (G ⧸ N) V),
      let σ : Representation ℂ G V := ρ.comp (QuotientGroup.mk' N)
      (∀ g : G, σ.character g = ρ.character (g : G ⧸ N)) ∧ N ≤ MonoidHom.ker σ ∧
      (∀ U, Invariant σ U ↔ Invariant ρ U) ∧ (IsIrreducible σ ↔ IsIrreducible ρ)) ∧
    (∀ (ρ : Representation ℂ G V) (l : G →* ℂˣ),
      (∀ g, twist l ρ g = (l g : ℂ) • ρ g) ∧
      (∀ g, (twist l ρ).character g = (l g : ℂ) * ρ.character g) ∧
      (∀ U, Invariant (twist l ρ) U ↔ Invariant ρ U) ∧
      (IsIrreducible (twist l ρ) ↔ IsIrreducible ρ)) := by
  refine ⟨fun N _ ρ => ?_, fun ρ l => ?_⟩
  · intro σ
    have same (U) : Invariant σ U ↔ Invariant ρ U := by
      refine ⟨fun h y u hu => ?_, fun h g u hu => h g u hu⟩
      obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective N y
      exact h g u hu
    refine ⟨fun g => rfl, fun x hx => ?_, same, irreducible_iff _ _ same⟩
    rw [MonoidHom.mem_ker]
    change ρ (x : G ⧸ N) = 1
    rw [(QuotientGroup.eq_one_iff x).mpr hx, map_one]
  · have same (U) : Invariant (twist l ρ) U ↔ Invariant ρ U := by
      refine ⟨fun h g u hu => ?_, fun h g u hu => U.smul_mem (l g : ℂ) (h g u hu)⟩
      have := U.smul_mem ((l g : ℂ)⁻¹) (h g u hu)
      change (l g : ℂ)⁻¹ • (l g : ℂ) • ρ g u ∈ U at this
      rwa [inv_smul_smul₀ (l g).ne_zero] at this
    refine ⟨fun g => rfl, fun g => ?_, same, irreducible_iff _ _ same⟩
    change LinearMap.trace ℂ V ((l g : ℂ) • ρ g) = _
    rw [map_smul, smul_eq_mul, character]

end Arche.Lessons.GroupProofs.ExtensionsCharacters2.NewCharacters
