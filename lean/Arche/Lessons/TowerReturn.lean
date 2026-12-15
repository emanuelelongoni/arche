import Arche.Lessons.Frobenius
import Mathlib.FieldTheory.Galois.Basic

/-! M093. Which field did you see? The triple identities are order-theoretic.
Identification with Krull closure uses finite restrictions on the actual tower. -/

noncomputable section
namespace Arche.TowerReturn
open Arche.FiniteTowers Arche.Frobenius Arche.Residues
open IntermediateField
open scoped Topology

section Order
variable {P Q : Type*} [PartialOrder P] [PartialOrder Q]
  (f : P → Q) (g : Q → P) (test : ∀ x y, y ≤ f x ↔ x ≤ g y)
include test

theorem extensive (x : P) : x ≤ g (f x) := (test x _).mp le_rfl

theorem reverse : Antitone f :=
  fun x y h => (test x _).mpr (h.trans (extensive f g test y))

theorem triples (x : P) (y : Q) :
    f (g (f x)) = f x ∧ g (f (g y)) = g y := by
  have swap := fun y x => (test x y).symm
  exact ⟨le_antisymm (reverse f g test (extensive f g test x))
      (extensive g f swap (f x)),
    le_antisymm (reverse g f swap (extensive g f swap y))
      (extensive f g test (g y))⟩

theorem roundTrip :
    (∀ x, x ≤ g (f x)) ∧ Monotone (g ∘ f) ∧ (∀ x, g (f (g (f x))) = g (f x)) :=
  ⟨extensive f g test, fun _ _ h => reverse g f (fun y x => (test x y).symm)
    (reverse f g test h), fun x => congrArg g (triples f g test x (f x)).1⟩
end Order

section Tower
variable {F E : Type*} [Field F] [Field E] [Algebra F E]

theorem testFix (H : Subgroup Gal(E/F)) (L : IntermediateField F E) :
    L ≤ fixedField H ↔ H ≤ fixingSubgroup L := by
  constructor
  · intro h σ hσ
    exact (IntermediateField.mem_fixingSubgroup_iff _ _).mpr fun x hx =>
      (mem_fixedField_iff _ _).mp (h hx) σ hσ
  · intro h x hx
    exact (mem_fixedField_iff _ _).mpr fun σ hσ =>
      (IntermediateField.mem_fixingSubgroup_iff _ _).mp (h hσ) x hx

theorem returnField (H : Subgroup Gal(E/F)) :
    fixedField (fixedField H).fixingSubgroup = fixedField H :=
  (triples fixedField fixingSubgroup testFix H (fixedField H)).1

variable [Fintype F] {I : Type} {s : Degrees I} (T : Tower s F E)

/-- Restriction is a homomorphism because every stage is stable. -/
def restrictStage (d : ℕ) : Gal(E/F) →* Gal((K F E d)/F) where
  toFun σ :=
    { toFun := fun x => ⟨σ x, stable σ x.property⟩
      invFun := fun x => ⟨σ.symm x, stable σ.symm x.property⟩
      left_inv := fun x => Subtype.ext (σ.symm_apply_apply x)
      right_inv := fun x => Subtype.ext (σ.apply_symm_apply x)
      map_mul' := fun x y => Subtype.ext (map_mul σ x.val y.val)
      map_add' := fun x y => Subtype.ext (map_add σ x.val y.val)
      map_smul' := fun c x => Subtype.ext (map_smul σ c x.val) }
  map_one' := by ext; rfl
  map_mul' := by intros; ext; rfl

include T in
theorem finiteMatch (H : Subgroup Gal(E/F)) (σ : Gal(E/F))
    (hσ : σ ∈ (fixedField H).fixingSubgroup) (i : I) :
    ∃ τ ∈ H, ∀ x ∈ K F E (s.d i), τ x = σ x := by
  let L := K F E (s.d i)
  let r : Gal(E/F) →* Gal(L/F) := restrictStage _
  let : Finite L := T.finite i
  have mem : r σ ∈ H.map r := by
    rw [← fixingSubgroup_fixedField (H.map r), IntermediateField.mem_fixingSubgroup_iff]
    intro x hx
    have common : x.val ∈ fixedField H := by
      rw [mem_fixedField_iff]
      intro τ hτ
      exact congrArg Subtype.val ((mem_fixedField_iff _ _).mp hx (r τ)
        (Subgroup.mem_map.mpr ⟨τ, hτ, rfl⟩))
    exact Subtype.ext ((IntermediateField.mem_fixingSubgroup_iff _ _).mp hσ x.val common)
  obtain ⟨τ, hτ, eq⟩ := Subgroup.mem_map.mp mem
  exact ⟨τ, hτ, fun x hx =>
    congrArg (fun a : Gal(L/F) => (a ⟨x, hx⟩ : E)) eq⟩

include T in
theorem stageTest (H : Subgroup Gal(E/F)) (σ : Gal(E/F)) :
    σ ∈ closure (H : Set Gal(E/F)) ↔
      ∀ i, ∃ τ ∈ H, ∀ x ∈ K F E (s.d i), τ x = σ x := by
  rw [mem_closure_iff_nhds]
  constructor
  · intro h i
    let V := {τ : Gal(E/F) | ∀ x ∈ K F E (s.d i), τ x = σ x}
    obtain ⟨τ, ht, hm⟩ := h V ((T.krull σ V).mpr ⟨i, fun _ he => he⟩)
    exact ⟨τ, hm, ht⟩
  · intro h V hV
    obtain ⟨i, hi⟩ := (T.krull σ V).mp hV
    obtain ⟨τ, hm, ht⟩ := h i
    exact ⟨τ, hi τ ht, hm⟩

include T in
theorem identify (H : Subgroup Gal(E/F)) :
    ((fixedField H).fixingSubgroup : Set Gal(E/F)) = closure (H : Set Gal(E/F)) := by
  apply Set.ext
  intro σ
  rw [stageTest T]
  refine ⟨finiteMatch T H σ, fun h => ?_⟩
  apply (IntermediateField.mem_fixingSubgroup_iff _ _).mpr
  intro x hx
  obtain ⟨i, hi⟩ := T.cover x
  obtain ⟨τ, hτ, same⟩ := h i
  exact (same x hi).symm.trans ((mem_fixedField_iff _ _).mp hx τ hτ)

include T in
theorem recover (H : Subgroup Gal(E/F)) :
    (fixedField H).fixingSubgroup = H ↔ IsClosed (H : Set Gal(E/F)) := by
  rw [← closure_eq_iff_isClosed, ← identify T]
  exact SetLike.coe_injective.eq_iff.symm

include T in
theorem returnedClosed (H : Subgroup Gal(E/F)) :
    IsClosed ((fixedField H).fixingSubgroup : Set Gal(E/F)) := by
  rw [← recover T, returnField]

end Tower
end Arche.TowerReturn
