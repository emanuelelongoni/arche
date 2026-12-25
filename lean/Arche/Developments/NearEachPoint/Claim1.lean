import Mathlib.Topology.Sets.Opens
import Mathlib.Topology.Order.Real
import Mathlib.Topology.Instances.Real.Lemmas

set_option autoImplicit false

namespace Arche.Developments.NearEachPoint.Claim1

open TopologicalSpace

/-!
Certificate for the claim `m1` of `dev.top.sheaves.sheaf.near-each-point`, stated in the section
"What one sees from near by".

`X` is any space and `Y` any set. A property `P` of functions on open sets says for each open `U`
and each function `f : U → Y` whether `f` has `P` on `U`.
-/

universe u v w

variable {X : Type u} [TopologicalSpace X] {Y : Type v}

/-- The restriction of `f : U → Y` to a smaller open set `V`. -/
def restrict {U V : Opens X} (h : V ≤ U) (f : U → Y) : V → Y := fun x => f ⟨x.1, h x.2⟩

/-- `P` passes to restrictions to smaller open sets. -/
def Passes (P : ∀ U : Opens X, (U → Y) → Prop) : Prop :=
  ∀ (U V : Opens X) (h : V ≤ U) (f : U → Y), P U f → P V (restrict h f)

/-- `f` has `P` near each point of `U`: each point has an open neighbourhood `V` in `U` such that
the restriction of `f` to `V` has `P`. -/
def Near (P : ∀ U : Opens X, (U → Y) → Prop) (U : Opens X) (f : U → Y) : Prop :=
  ∀ a ∈ U, ∃ (V : Opens X) (_ : a ∈ V) (h : V ≤ U), P V (restrict h f)

/-- Statement (1): a function that has `P` near each point of `U` has `P` on `U`. -/
def One (P : ∀ U : Opens X, (U → Y) → Prop) : Prop :=
  ∀ (U : Opens X) (f : U → Y), Near P U f → P U f

/-- Statement (2): if `U` is the union of the open sets `W i` and all restrictions of `f` to them
have `P`, then `f` has `P`. -/
def Two (P : ∀ U : Opens X, (U → Y) → Prop) : Prop :=
  ∀ (ι : Type w) (W : ι → Opens X) (U : Opens X) (hW : ∀ i, W i ≤ U), U = ⨆ i, W i →
    ∀ f : U → Y, (∀ i, P (W i) (restrict (hW i) f)) → P U f

/-- Statement (2) with pieces: functions `f i` on `W i` that have `P` and agree on the intersections
are the restrictions of exactly one function on the union, and this function has `P`. -/
def TwoPieces (P : ∀ U : Opens X, (U → Y) → Prop) : Prop :=
  ∀ (ι : Type w) (W : ι → Opens X) (U : Opens X) (hW : ∀ i, W i ≤ U), U = ⨆ i, W i →
    ∀ f : ∀ i, W i → Y, (∀ i, P (W i) (f i)) →
      (∀ (i j : ι) (x : X) (hi : x ∈ W i) (hj : x ∈ W j), f i ⟨x, hi⟩ = f j ⟨x, hj⟩) →
      ∃ g : U → Y, (∀ i, restrict (hW i) g = f i) ∧ P U g ∧
        ∀ g' : U → Y, (∀ i, restrict (hW i) g' = f i) → g' = g

/-- (1) implies (2), for families with any index set. -/
theorem One.two {P : ∀ U : Opens X, (U → Y) → Prop} (h1 : One P) : Two.{u, v, w} P := by
  intro ι W U hW hU f hf
  refine h1 U f fun a ha => ?_
  obtain ⟨i, hi⟩ := Opens.mem_iSup.1 (show a ∈ ⨆ i, W i from hU ▸ ha)
  exact ⟨W i, hi, hW i, hf i⟩

/-- (2) implies (1): the neighbourhoods cover `U`. -/
theorem Two.one {P : ∀ U : Opens X, (U → Y) → Prop} (h2 : Two.{u, v, u} P) : One P := by
  intro U f hf
  choose V ha hV hP using fun a : U => hf a.1 a.2
  exact h2 U V U hV (le_antisymm (fun x hx => Opens.mem_iSup.2 ⟨⟨x, hx⟩, ha _⟩) (iSup_le hV)) f hP

/-- The two forms of (2) say the same. -/
theorem two_iff_pieces (P : ∀ U : Opens X, (U → Y) → Prop) :
    Two.{u, v, w} P ↔ TwoPieces.{u, v, w} P := by
  constructor
  · intro h ι W U hW hU f hP hf
    have hc : ∀ x : U, ∃ i, x.1 ∈ W i := fun x =>
      Opens.mem_iSup.1 (show x.1 ∈ ⨆ i, W i from hU ▸ x.2)
    choose c hc using hc
    have hg : ∀ i, restrict (hW i) (fun x : U => f (c x) ⟨x.1, hc x⟩) = f i := fun i =>
      funext fun x => hf _ _ _ _ _
    refine ⟨fun x => f (c x) ⟨x.1, hc x⟩, hg, h ι W U hW hU _ fun i => ?_, fun g' h' => ?_⟩
    · rw [hg]
      exact hP i
    · funext x
      exact congrFun (h' (c x)) ⟨x.1, hc x⟩
  · intro h ι W U hW hU f hf
    obtain ⟨g, -, hP, hu⟩ := h ι W U hW hU (fun i => restrict (hW i) f) hf fun _ _ _ _ _ => rfl
    rw [hu f fun _ => rfl]
    exact hP

/-- `f` is bounded on `U`. -/
def Bounded (U : Opens X) (f : U → ℝ) : Prop := ∃ C, ∀ x, |f x| ≤ C

/-- The claim `m1`. -/
theorem certificate :
    -- for a property that passes to smaller open sets, (1) and both forms of (2) are equivalent
    (∀ P : ∀ U : Opens X, (U → Y) → Prop, Passes P →
      (One P ↔ Two.{u, v, u} P) ∧ (One P ↔ TwoPieces.{u, v, u} P) ∧
      -- and (1) gives (2) for families with an index set of any size
      (One P → Two.{u, v, w} P ∧ TwoPieces.{u, v, w} P)) ∧
    -- "`P` near each point" passes to smaller open sets and satisfies (1), hence (2)
    (∀ P : ∀ U : Opens X, (U → Y) → Prop, Passes P →
      Passes (Near P) ∧ One (Near P) ∧ Two.{u, v, w} (Near P)) ∧
    -- every continuous real function is bounded near each point
    (∀ (U : Opens X) (f : U → ℝ), Continuous f → Near Bounded U f) := by
  refine ⟨fun P _ => ⟨⟨One.two, Two.one⟩, ?_, fun h => ⟨h.two, (two_iff_pieces P).1 h.two⟩⟩,
    fun P hP => ?_, fun U f hf a ha => ?_⟩
  · rw [← two_iff_pieces]
    exact ⟨One.two, Two.one⟩
  · have h1 : One (Near P) := by
      intro U f hf a ha
      obtain ⟨V, haV, hV, h⟩ := hf a ha
      obtain ⟨V', haV', hV', h'⟩ := h a haV
      exact ⟨V', haV', hV'.trans hV, h'⟩
    refine ⟨fun U V hV f hf a ha => ?_, h1, h1.two⟩
    obtain ⟨W, haW, hW, h⟩ := hf a (hV ha)
    exact ⟨W ⊓ V, ⟨haW, ha⟩, inf_le_right, hP W (W ⊓ V) inf_le_left _ h⟩
  · have ho : IsOpen {x : U | |f x| < |f ⟨a, ha⟩| + 1} := isOpen_lt hf.abs continuous_const
    refine ⟨⟨Subtype.val '' {x : U | |f x| < |f ⟨a, ha⟩| + 1}, U.2.isOpenMap_subtypeVal _ ho⟩,
      ⟨⟨a, ha⟩, lt_add_one |f ⟨a, ha⟩|, rfl⟩, ?_, |f ⟨a, ha⟩| + 1, ?_⟩
    · rintro _ ⟨y, _, rfl⟩
      exact y.2
    · rintro ⟨_, y, hy, rfl⟩
      exact le_of_lt hy

end Arche.Developments.NearEachPoint.Claim1
