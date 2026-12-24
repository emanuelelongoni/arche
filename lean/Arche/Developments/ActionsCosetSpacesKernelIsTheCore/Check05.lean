import Mathlib.GroupTheory.Perm.Cycle.Concrete
import Mathlib.GroupTheory.IndexNormal
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.Data.ZMod.Basic
namespace Arche.Developments.ActionsCosetSpacesKernelIsTheCore.Check05
open Equiv
set_option maxHeartbeats 4000000
set_option maxRecDepth 8000

variable {G : Type*} [Group G]
open MulAction
abbrev K (H : Subgroup G) := (toPermHom G (G ⧸ H)).ker

lemma fixes (H : Subgroup G) (g a : G) :
    g • (a : G ⧸ H) = (a : G ⧸ H) ↔ a⁻¹ * g * a ∈ H := by
  change ((↑(g*a) : G ⧸ H) = ↑a) ↔ _
  rw [eq_comm, QuotientGroup.eq, mul_assoc]

lemma allFix (H : Subgroup G) (g : G) :
    g ∈ K H ↔ ∀ a : G, g • (a : G ⧸ H) = (a : G ⧸ H) := by
  rw [MonoidHom.mem_ker, Equiv.Perm.ext_iff, QuotientGroup.forall_mk]
  rfl

abbrev C := Multiplicative (ZMod 3)
def c : C := Multiplicative.ofAdd 1

lemma single {A : Type*} [Group A] (x y : A) :
    y • (x : A ⧸ (⊥ : Subgroup A)) = ↑x ↔ y = 1 := by
  rw [fixes, Subgroup.mem_bot]
  constructor
  · intro h
    simpa [mul_assoc] using congrArg (fun w => x*w*x⁻¹) h
  · rintro rfl
    simp

theorem certificate (a g : G) :
    (fun h => a * h) '' ({1} : Set G) = {a} ∧
    (g • (a : G ⧸ (⊥ : Subgroup G)) = ↑a ↔ g = 1) ∧
    K (⊥ : Subgroup G) = ⊥ ∧ IsPretransitive G (G ⧸ (⊥ : Subgroup G)) ∧
    c ≠ 1 ∧ c⁻¹ ≠ c ∧ (∀ x : C, c*x = x*c) ∧
    c • (c : C ⧸ (⊥ : Subgroup C)) ≠ ↑c ∧ c ∉ K (⊥ : Subgroup C) ∧
    ({c} : Set C) ≠ Set.univ ∧ ({c} : Set C) ≠ {c,c⁻¹} ∧ ({c} : Set C) ≠ {1} ∧
    (stabilizer C (c : C ⧸ (⊥ : Subgroup C)) : Set C) ≠ Set.univ ∧
    (stabilizer C (c : C ⧸ (⊥ : Subgroup C)) : Set C) ≠ {1,c} ∧
    (K (⊥ : Subgroup C) : Set C) ≠ Set.univ ∧
    (K (⊥ : Subgroup C) : Set C) ≠ {y | ∀ x, y*x = x*y} := by
  have ne : c ≠ 1 := by decide
  have moves := mt (single c c).mp ne
  have out : c ∉ K (⊥ : Subgroup C) := fun h => moves ((allFix _ c).mp h c)
  have miss : c ∉ (stabilizer C (c : C ⧸ (⊥ : Subgroup C)) : Set C) := moves
  have inv : c⁻¹ ≠ c := by decide
  refine ⟨by simp, single a g, ?_, inferInstance, ne, inv, mul_comm c, moves,
    out, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact bot_unique fun x hx => (single a x).mp ((allFix _ x).mp hx a)
  · intro h
    exact ne.symm (show (1 : C) ∈ ({c} : Set C) by rw [h]; trivial)
  · intro h
    exact inv (show c⁻¹ ∈ ({c} : Set C) by rw [h]; simp)
  · simpa using ne
  · intro h
    exact miss (by rw [h]; trivial)
  · intro h
    exact miss (by rw [h]; simp)
  · intro h
    apply out
    change c ∈ (K (⊥ : Subgroup C) : Set C)
    rw [h]
    trivial
  · intro h
    apply out
    change c ∈ (K (⊥ : Subgroup C) : Set C)
    rw [h]
    exact mul_comm c
#print axioms certificate
end Arche.Developments.ActionsCosetSpacesKernelIsTheCore.Check05
