import Arche.Lessons.Topology.ClosedTest
import Mathlib.Topology.Constructions
import Mathlib.Tactic

/-!
# Quotient maps

Certifies `top.built.quotient-map.proof`. The quotient topology and quotient maps are defined
here as in `top.built.quotient`; Mathlib's `Topology.IsQuotientMap` is not used.
-/

namespace Arche.Lessons.First.W4Topology.Quotients

open Function Set
open scoped _root_.Topology
open Arche.Lessons.Topology.ClosedTest (pullComplement)

/-- Step 1: the sets `V` with `q ⁻¹' V` open form a topology. -/
@[reducible] def quotientTopology {X S : Type*} [TopologicalSpace X] (q : X → S) :
    TopologicalSpace S where
  IsOpen V := IsOpen (q ⁻¹' V)
  isOpen_univ := by
    rw [preimage_univ]
    exact isOpen_univ
  isOpen_inter V W hV hW := by
    rw [preimage_inter]
    exact hV.inter hW
  isOpen_sUnion F hF := by
    rw [preimage_sUnion]
    exact isOpen_biUnion hF

/-- A quotient map: a surjective function such that `V` is open if and only if its inverse
image is open. -/
def IsQuot {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] (q : X → Y) : Prop :=
  Surjective q ∧ ∀ V : Set Y, IsOpen V ↔ IsOpen (q ⁻¹' V)

section
variable {X Y Z S : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]

/-- The second description in `top.built.quotient`: `Y` carries the quotient topology of `q`. -/
lemma isQuot_iff {q : X → Y} :
    IsQuot q ↔ Surjective q ∧ ‹TopologicalSpace Y› = quotientTopology q := by
  refine and_congr_right fun _ => ⟨fun h => TopologicalSpace.ext (funext fun V => ?_), ?_⟩
  · exact propext (h V)
  · intro h V
    exact iff_of_eq (congrArg (fun t : TopologicalSpace Y => IsOpen[t] V) h)

/-- Step 1: `q` is continuous for the quotient topology. -/
lemma continuous_quotientTopology (q : X → S) : @Continuous X S _ (quotientTopology q) q :=
  (@continuous_def _ _ _ (quotientTopology q) _).2 fun _ hV => hV

/-- Step 1: the quotient topology is the finest one. -/
lemma quotientTopology_finest (q : X → S) (t : TopologicalSpace S)
    (h : @Continuous X S _ t q) (V : Set S) (hV : IsOpen[t] V) :
    IsOpen[quotientTopology q] V :=
  (@continuous_def _ _ _ t _).1 h V hV

lemma IsQuot.continuous {q : X → Y} (hq : IsQuot q) : Continuous q :=
  continuous_def.2 fun V hV => (hq.2 V).1 hV

/-- Step 2. -/
lemma continuous_iff {q : X → Y} (hq : IsQuot q) (g : Y → Z) :
    Continuous g ↔ Continuous (g ∘ q) := by
  have key : ∀ W : Set Z, IsOpen (g ⁻¹' W) ↔ IsOpen ((g ∘ q) ⁻¹' W) := fun W => hq.2 _
  rw [continuous_def, continuous_def]
  exact forall₂_congr fun W _ => key W

omit [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z] in
/-- Step 3: the value `g(y)` has to be `f(x)` for any `x` over `y`. -/
lemma existsUnique_factor {q : X → Y} (hq : Surjective q) (f : X → Z)
    (hf : ∀ x x', q x = q x' → f x = f x') : ∃! g : Y → Z, g ∘ q = f := by
  choose s hs using hq
  refine ⟨fun y => f (s y), funext fun x => hf _ _ (hs (q x)), fun g hg => funext fun y => ?_⟩
  rw [← hg]
  change g y = g (q (s y))
  rw [hs y]

/-- Step 3: the factor is continuous. -/
lemma factor_continuous {q : X → Y} (hq : IsQuot q) {f : X → Z} (hf : Continuous f)
    {g : Y → Z} (hg : g ∘ q = f) : Continuous g :=
  (continuous_iff hq g).2 (hg ▸ hf)

omit [TopologicalSpace X] [TopologicalSpace Z] in
/-- Step 4: the two equations for a surjective function. -/
lemma image_equations {f : X → Z} (hf : Surjective f) (V : Set Z) :
    V = f '' (f ⁻¹' V) ∧ Vᶜ = f '' (f ⁻¹' V)ᶜ := by
  have h : ∀ W : Set Z, W = f '' (f ⁻¹' W) := by
    intro W
    ext z
    constructor
    · intro hz
      obtain ⟨x, rfl⟩ := hf z
      exact ⟨x, hz, rfl⟩
    · rintro ⟨x, hx, rfl⟩
      exact hx
  refine ⟨h V, ?_⟩
  rw [← pullComplement]
  exact h Vᶜ

/-- Step 4, open maps. -/
lemma isQuot_of_open {f : X → Z} (hc : Continuous f) (hs : Surjective f) (ho : IsOpenMap f) :
    IsQuot f := by
  refine ⟨hs, fun V => ⟨fun hV => hV.preimage hc, fun hV => ?_⟩⟩
  rw [(image_equations hs V).1]
  exact ho _ hV

/-- Step 4, closed maps. -/
lemma isQuot_of_closed {f : X → Z} (hc : Continuous f) (hs : Surjective f)
    (ho : IsClosedMap f) : IsQuot f := by
  refine ⟨hs, fun V => ⟨fun hV => hV.preimage hc, fun hV => ?_⟩⟩
  have : IsClosed Vᶜ := by
    rw [(image_equations hs V).2]
    exact ho _ hV.isClosed_compl
  exact isClosed_compl_iff.1 this

/-- Step 5. -/
lemma isQuot_comp {q : X → Y} {r : Y → Z} (hq : IsQuot q) (hr : IsQuot r) :
    IsQuot (r ∘ q) := by
  constructor
  · intro z
    obtain ⟨y, rfl⟩ := hr.1 z
    obtain ⟨x, rfl⟩ := hq.1 y
    exact ⟨x, rfl⟩
  · intro V
    exact (hr.2 V).trans (hq.2 (r ⁻¹' V))

end

/-- Certifies `top.built.quotient-map.proof`: parts (a) to (e). -/
theorem quotient_map :
    (∀ (X S : Type*) [TopologicalSpace X] (q : X → S), Surjective q →
      ∃ t : TopologicalSpace S, (∀ V, IsOpen[t] V ↔ IsOpen (q ⁻¹' V)) ∧
        @Continuous X S _ t q ∧
        ∀ t' : TopologicalSpace S, @Continuous X S _ t' q → ∀ V, IsOpen[t'] V → IsOpen[t] V) ∧
    (∀ (X Y Z : Type*) [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
      (q : X → Y), IsQuot q →
      (∀ g : Y → Z, Continuous g ↔ Continuous (g ∘ q)) ∧
      ∀ f : X → Z, Continuous f → (∀ x x', q x = q x' → f x = f x') →
        (∃! g : Y → Z, g ∘ q = f) ∧ ∀ g : Y → Z, g ∘ q = f → Continuous g) ∧
    (∀ (X Z : Type*) [TopologicalSpace X] [TopologicalSpace Z] (f : X → Z),
      Continuous f → Surjective f → (IsOpenMap f ∨ IsClosedMap f) → IsQuot f) ∧
    (∀ (X Y Z : Type*) [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
      (q : X → Y) (r : Y → Z), IsQuot q → IsQuot r → IsQuot (r ∘ q)) :=
  ⟨fun _ _ _ q _ => ⟨quotientTopology q, fun _ => Iff.rfl, continuous_quotientTopology q,
      quotientTopology_finest q⟩,
    fun _ _ _ _ _ _ _ hq => ⟨continuous_iff hq, fun f hf h =>
      ⟨existsUnique_factor hq.1 f h, fun _ hg => factor_continuous hq hf hg⟩⟩,
    fun _ _ _ _ _ hc hs h => h.elim (isQuot_of_open hc hs) (isQuot_of_closed hc hs),
    fun _ _ _ _ _ _ _ _ hq hr => isQuot_comp hq hr⟩

end Arche.Lessons.First.W4Topology.Quotients
