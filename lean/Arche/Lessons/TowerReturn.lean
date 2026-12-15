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

section Power
variable {F E : Type*} [Field F] [Fintype F] [Field E] [Algebra F E] [Algebra.IsAlgebraic F E]

def powerResult (F E : Type*) [Field F] [Fintype F] [Field E] [Algebra F E]
    [Algebra.IsAlgebraic F E] : Prop :=
  let H := Subgroup.zpowers (phi F E)
  fixedField H = ⊥ ∧ (fixedField H).fixingSubgroup = ⊤ ∧
    closure (H : Set Gal(E/F)) = Set.univ ∧ H ≠ ⊤ ∧ ¬ IsClosed (H : Set Gal(E/F))

theorem powers {I : Type} {s : Degrees I} (T : Tower s F E) (i : I) (hi : s.d i = 1)
    (out : ∃ σ : Gal(E/F), σ ∉ Subgroup.zpowers (phi F E)) : powerResult F E := by
  let H := Subgroup.zpowers (phi F E)
  have base : fixedField H = ⊥ := by
    apply SetLike.ext
    intro x
    rw [mem_fixedField_iff, mem_bot]
    exact (T.fixedField i hi x).1
  have allFix : (fixedField H).fixingSubgroup = ⊤ := by rw [base, fixingSubgroup_bot]
  have proper : H ≠ ⊤ := by
    obtain ⟨σ, hσ⟩ := out
    intro h
    exact hσ (show σ ∈ H from h.symm ▸ Subgroup.mem_top σ)
  exact ⟨base, allFix, by rw [← identify T H, allFix]; rfl, proper,
    fun hc => proper (((recover T H).mpr hc).symm.trans allFix)⟩

end Power

section Actual
variable (F Ω : Type*) [Field F] [Fintype F] [Field Ω] [Algebra F Ω] [IsAlgClosure F Ω]

theorem compareTowers :
    (∀ σ τ : Gal(Ω/F), σ = τ ↔ ∀ n : ℕ, 0 < n →
      ∀ x ∈ K F Ω n.factorial, σ x = τ x) ∧
    powerResult F Ω ∧ powerResult F (U F Ω) :=
  ⟨factorialTest F Ω, powers (full F Ω) ⟨1,by decide⟩ rfl (fullOutside F Ω),
    powers (binary F Ω) 0 rfl ⟨_, outside F Ω⟩⟩

theorem liftExists (b : Binary) : ∃ τ : Gal(Ω/F), forgetOdd ((full F Ω).record τ) = b := by
  obtain ⟨a, ha⟩ := onto F Ω b
  exact ⟨(full F Ω).glue a, by rw [Tower.record_glue, ha]⟩

variable (τ : Gal(Ω/F)) (b : Binary) (hb : ∀ n : ℕ, 3 * b.val n = 1)
  (ht : forgetOdd ((full F Ω).record τ) = b)

include hb ht in
theorem cubic :
    (∀ x ∈ U F Ω, (τ ^ 3) x = phi F Ω x) ∧
    (¬ ∀ x ∈ K F Ω 3, (τ ^ 3) x = phi F Ω x) ∧ ¬ K F Ω 3 ≤ U F Ω := by
  let T := full F Ω
  have agree : ∀ x ∈ U F Ω, (τ ^ 3) x = phi F Ω x := by
    intro x hx
    obtain ⟨n, hn⟩ := (memU F Ω x).mp hx
    apply (T.sameStage _ _ ⟨_, doubles.pos n⟩).mp _ x hn
    rw [T.triple, T.oneTurn]
    change 3 * (forgetOdd ((full F Ω).record τ)).val n = 1
    rw [ht]
    exact hb n
  have differ : ¬ ∀ x ∈ K F Ω 3, (τ ^ 3) x = phi F Ω x := by
    intro h
    have e := (T.sameStage _ _ ⟨3, by decide⟩).mpr h
    rw [T.triple, T.oneTurn] at e
    exact (by decide : ∀ a : ZMod 3, 3 * a ≠ 1) _ e
  exact ⟨agree, differ, fun h => differ fun x hx => agree x (h hx)⟩

def mixedDegree (n : ℕ) := 3 * 2 ^ n

theorem positive (n : ℕ) : 0 < mixedDegree n := Nat.mul_pos (by decide) (doubles.pos n)

theorem directed (i j : ℕ) :
    ∃ k, mixedDegree i ∣ mixedDegree k ∧ mixedDegree j ∣ mixedDegree k :=
  ⟨max i j, mul_dvd_mul_left _ (pow_dvd_pow _ (le_max_left i j)),
    mul_dvd_mul_left _ (pow_dvd_pow _ (le_max_right i j))⟩

def V : IntermediateField F Ω := (unionField F Ω mixedDegree positive directed).choose

theorem memV (x : Ω) : x ∈ V F Ω ↔ ∃ n : ℕ, x ∈ K F Ω (3 * 2 ^ n) :=
  (unionField F Ω mixedDegree positive directed).choose_spec x

theorem containsThree : K F Ω 3 ≤ V F Ω :=
  fun x hx => (memV F Ω x).mpr ⟨0, hx⟩

theorem scale (n a : ℕ) (h : 3 * (a : ZMod (2 ^ n)) = 1) :
    3 * (3 * (a : ZMod (3 * 2 ^ n))) = 3 := by
  have small : 3 * a ≡ 1 [MOD 2 ^ n] := by
    rw [← ZMod.natCast_eq_natCast_iff]
    simpa using h
  have big := Nat.ModEq.mul_left' 3 small
  rw [← ZMod.natCast_eq_natCast_iff] at big
  simpa using big

include hb ht in
theorem agreeMixed : ∀ x ∈ V F Ω, (τ ^ 9) x = (phi F Ω ^ 3) x := by
  intro x hx
  obtain ⟨n, hn⟩ := (memV F Ω x).mp hx
  let T := full F Ω
  let j : Modulus := ⟨mixedDegree n, positive n⟩
  let i : Modulus := ⟨_, doubles.pos n⟩
  have hj : allDegrees.rel i j := dvd_mul_left _ 3
  let a := ((full F Ω).record τ).val j
  have reduced : (a.val : ZMod (2 ^ n)) = b.val n := by
    rw [← ht]
    exact Tower.reduceAt ((full F Ω).record τ) hj
  have big := scale n a.val (by rw [reduced]; exact hb n)
  apply (T.sameStage _ _ j).mp _ x hn
  rw [show τ ^ 9 = (τ ^ 3) ^ 3 from pow_mul τ 3 3, T.triple, T.triple, T.triple, T.oneTurn]
  change 3 * (3 * a) = 3 * 1
  rw [mul_one]
  change 3 * (3 * (a.val : ZMod (allDegrees.d j))) = 3 at big
  let : NeZero (allDegrees.d j) := ⟨(positive n).ne'⟩
  rwa [ZMod.natCast_zmod_val] at big

theorem differentNine : ¬ ∀ x ∈ K F Ω 9, (τ ^ 9) x = (phi F Ω ^ 3) x := by
  intro h
  let T := full F Ω
  have e := (T.sameStage _ _ ⟨9, by decide⟩).mpr h
  rw [show τ ^ 9 = (τ ^ 3) ^ 3 from pow_mul τ 3 3, T.triple, T.triple, T.triple, T.oneTurn] at e
  exact (by decide : ∀ a : ZMod 9, 3 * (3 * a) ≠ 3 * 1) _ e

theorem excludesFrobenius : phi F Ω ∉ (V F Ω).fixingSubgroup := by
  intro h
  have e := ((full F Ω).powerTest ⟨3, by decide⟩ 1 0).mp (by
    intro x hx
    rw [pow_one, pow_zero, AlgEquiv.one_apply]
    exact (IntermediateField.mem_fixingSubgroup_iff _ _).mp h x (containsThree F Ω hx))
  exact (by decide : ((1 : ℕ) : ZMod 3) ≠ ((0 : ℕ) : ZMod 3)) e

theorem mixedClosed : IsClosed ((V F Ω).fixingSubgroup : Set Gal(Ω/F)) := by
  rw [← recover (full F Ω)]
  exact (triples fixedField fixingSubgroup testFix (V F Ω).fixingSubgroup (V F Ω)).2

include hb ht in
theorem mixed :
    K F Ω 3 ≤ V F Ω ∧ (∀ x ∈ V F Ω, (τ ^ 9) x = (phi F Ω ^ 3) x) ∧
    (¬ ∀ x ∈ K F Ω 9, (τ ^ 9) x = (phi F Ω ^ 3) x) ∧ ¬ K F Ω 9 ≤ V F Ω ∧
    (phi F Ω ^ 3)⁻¹ * τ ^ 9 ∈ (V F Ω).fixingSubgroup ∧
    (phi F Ω ^ 3)⁻¹ * τ ^ 9 ≠ 1 ∧ phi F Ω ∉ (V F Ω).fixingSubgroup ∧
    IsClosed ((V F Ω).fixingSubgroup : Set Gal(Ω/F)) := by
  have a := agreeMixed F Ω τ b hb ht
  have d := differentNine F Ω τ
  refine ⟨containsThree F Ω, a, d, fun h => d fun x hx => a x (h hx),
    ?_, ?_, excludesFrobenius F Ω, mixedClosed F Ω⟩
  · rw [IntermediateField.mem_fixingSubgroup_iff]
    intro x hx
    rw [AlgEquiv.mul_apply, a x hx, ← AlgEquiv.mul_apply, inv_mul_cancel, AlgEquiv.one_apply]
  · intro h
    apply d
    intro x _
    rw [← inv_mul_eq_one.mp h]

end Actual
end Arche.TowerReturn
