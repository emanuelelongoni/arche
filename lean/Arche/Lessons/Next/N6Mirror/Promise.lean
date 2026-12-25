import Arche.Lessons.TruthInStructures.BooleanUltrafilter
import Mathlib.Data.Set.Finite.Lattice

/-!
Maps between algebras of subsets that respect intersections, unions and complements of finitely many
sets, and need not come from a function: cat.mirror.false-finite-promise.witness.
-/

set_option autoImplicit false

namespace Arche.Lessons.Next.N6Mirror.Promise

open Arche.Lessons.TruthInStructures

universe u v

/-- The three rules for a map `h` from the subsets of `Y` to the subsets of `X`. -/
structure Respects {X : Type u} {Y : Type v} (h : Set Y → Set X) : Prop where
  inter : ∀ V W, h (V ∩ W) = h V ∩ h W
  union : ∀ V W, h (V ∪ W) = h V ∪ h W
  compl : ∀ V, h Vᶜ = (h V)ᶜ

/-- The properties of the family in step 1. -/
structure Family (F : Set (Set ℕ)) : Prop where
  cofinite : ∀ V : Set ℕ, Vᶜ.Finite → V ∈ F
  empty : ∅ ∉ F
  inter : ∀ {V W}, V ∈ F → W ∈ F → V ∩ W ∈ F
  larger : ∀ {V W}, V ∈ F → V ⊆ W → W ∈ F
  exactlyOne : ∀ V, (V ∈ F ∧ Vᶜ ∉ F) ∨ (Vᶜ ∈ F ∧ V ∉ F)

/-- Step 1. The sets with finite complement form a filter. An ultrafilter that contains it has all
the properties. -/
theorem family : ∃ F : Set (Set ℕ), Family F := by
  have filter : BooleanUltrafilter.Proper {V : Set ℕ | Vᶜ.Finite} := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · change (Set.univ : Set ℕ)ᶜ.Finite
      rw [Set.compl_univ]
      exact Set.finite_empty
    · change ¬ (∅ : Set ℕ)ᶜ.Finite
      rw [Set.compl_empty]
      exact Set.infinite_univ
    · intro V W hV hW
      change (V ∩ W)ᶜ.Finite
      rw [Set.compl_inter]
      exact hV.union hW
    · intro V W hV sub
      exact Set.Finite.subset hV (Set.compl_subset_compl.mpr sub)
  obtain ⟨F, contains, ultra⟩ := (BooleanUltrafilter.ultrafilter (Set ℕ)).1 _ filter
  refine ⟨F, fun V hV => contains hV, ultra.zero, ultra.meet, ultra.up, fun V => ?_⟩
  -- Two complementary sets cannot both be in `F`, because their intersection is empty.
  have notBoth : ¬ (V ∈ F ∧ Vᶜ ∈ F) := fun ⟨a, b⟩ => by
    have both := ultra.meet a b
    change V ∩ Vᶜ ∈ F at both
    rw [Set.inter_compl_self] at both
    exact ultra.zero both
  rcases ultra.either V with a | a
  · exact Or.inl ⟨a, fun b => notBoth ⟨a, b⟩⟩
  · exact Or.inr ⟨a, fun b => notBoth ⟨b, a⟩⟩

/-- The map of step 1: `h V` is the whole one-element set if `V ∈ F`, and empty otherwise. -/
def answer (F : Set (Set ℕ)) (V : Set ℕ) : Set Unit := {_x | V ∈ F}

theorem answer_eq (F : Set (Set ℕ)) (V : Set ℕ) :
    (V ∈ F → answer F V = Set.univ) ∧ (V ∉ F → answer F V = ∅) :=
  ⟨fun h => Set.eq_univ_of_forall fun _ => h, fun h => Set.eq_empty_of_forall_notMem fun _ => h⟩

/-- Step 2. Complements, then intersections, and unions from these two. -/
theorem respects {F : Set (Set ℕ)} (hF : Family F) : Respects (answer F) := by
  have compl (V : Set ℕ) : answer F Vᶜ = (answer F V)ᶜ := by
    ext x
    change Vᶜ ∈ F ↔ ¬ V ∈ F
    rcases hF.exactlyOne V with ⟨a, b⟩ | ⟨a, b⟩
    · exact ⟨fun c => (b c).elim, fun c => (c a).elim⟩
    · exact ⟨fun _ => b, fun _ => a⟩
  have inter (V W : Set ℕ) : answer F (V ∩ W) = answer F V ∩ answer F W := by
    ext x
    change V ∩ W ∈ F ↔ V ∈ F ∧ W ∈ F
    exact ⟨fun h => ⟨hF.larger h Set.inter_subset_left, hF.larger h Set.inter_subset_right⟩,
      fun h => hF.inter h.1 h.2⟩
  refine ⟨inter, fun V W => ?_, compl⟩
  have turned : V ∪ W = (Vᶜ ∩ Wᶜ)ᶜ := by rw [Set.compl_inter, compl_compl, compl_compl]
  rw [turned, compl, inter, compl, compl, Set.compl_inter, compl_compl, compl_compl]

/-- Step 3. If `u` sends the point to `n`, the set of all other numbers has an empty preimage. -/
theorem noFunction {F : Set (Set ℕ)} (hF : Family F) :
    ¬ ∃ u : Unit → ℕ, ∀ V, answer F V = u ⁻¹' V := by
  rintro ⟨u, hu⟩
  let n := u ()
  have preimage : u ⁻¹' {n}ᶜ = ∅ := Set.eq_empty_of_forall_notMem fun _ h => h rfl
  have large : ({n}ᶜ : Set ℕ) ∈ F := hF.cofinite _ (by
    rw [compl_compl]
    exact Set.finite_singleton n)
  have whole : answer F {n}ᶜ = Set.univ := (answer_eq F _).1 large
  rw [hu, preimage] at whole
  exact Set.empty_ne_univ whole

/-- The first remark. Every `{n}` has the value `∅`, their union is `ℕ`, and `ℕ` has the value
`X`. -/
theorem infiniteUnion {F : Set (Set ℕ)} (hF : Family F) :
    (∀ n : ℕ, answer F {n} = ∅) ∧ answer F Set.univ = Set.univ ∧
      answer F (⋃ n : ℕ, {n}) ≠ ⋃ n : ℕ, answer F {n} := by
  have points (n : ℕ) : answer F {n} = ∅ := by
    have large : ({n}ᶜ : Set ℕ) ∈ F := hF.cofinite _ (by
      rw [compl_compl]
      exact Set.finite_singleton n)
    refine (answer_eq F _).2 fun h => ?_
    rcases hF.exactlyOne {n} with ⟨_, b⟩ | ⟨_, b⟩
    · exact b large
    · exact b h
  have whole : answer F Set.univ = Set.univ :=
    (answer_eq F _).1 (hF.cofinite _ (by rw [Set.compl_univ]; exact Set.finite_empty))
  refine ⟨points, whole, ?_⟩
  rw [Set.iUnion_of_singleton, whole, Set.iUnion_congr points, Set.iUnion_empty]
  exact Set.empty_ne_univ.symm

/-- The temptation in the claim: for finite `Y` it is true. -/
theorem finiteCase {X : Type u} {Y : Type v} [Finite Y] (h : Set Y → Set X) (r : Respects h) :
    ∃ u : X → Y, ∀ V, h V = u ⁻¹' V := by
  have none : h ∅ = ∅ := by
    have e := r.inter ∅ ∅ᶜ
    rwa [r.compl, Set.inter_compl_self, Set.inter_compl_self] at e
  -- A finite set is a union of finitely many sets with one element.
  have point (x : X) (V : Set Y) (hV : V.Finite) : x ∈ h V → ∃ y ∈ V, x ∈ h {y} := by
    induction V, hV using Set.Finite.induction_on with
    | empty => rw [none]; exact fun f => f.elim
    | @insert y W _ _ ih =>
      rw [Set.insert_eq, r.union]
      rintro (a | a)
      · exact ⟨y, Or.inl rfl, a⟩
      · obtain ⟨z, hz, b⟩ := ih a
        exact ⟨z, Or.inr hz, b⟩
  have total (x : X) : ∃ y, x ∈ h {y} := by
    have all : x ∈ h Set.univ := by
      rw [← Set.compl_empty, r.compl, none, Set.compl_empty]
      trivial
    obtain ⟨y, _, hy⟩ := point x _ Set.finite_univ all
    exact ⟨y, hy⟩
  choose u hu using total
  refine ⟨u, fun V => Set.ext fun x => ⟨fun hx => ?_, fun hx => ?_⟩⟩
  · obtain ⟨y, hy, hxy⟩ := point x V V.toFinite hx
    have same : y = u x := by
      by_contra differ
      have both : x ∈ h ({y} ∩ {u x}) := by rw [r.inter]; exact ⟨hxy, hu x⟩
      have disjoint : ({y} ∩ {u x} : Set Y) = ∅ :=
        Set.singleton_inter_eq_empty.mpr differ
      rw [disjoint, none] at both
      exact both
    change u x ∈ V
    exact same ▸ hy
  · have sub : {u x} ∩ V = {u x} := Set.inter_eq_left.mpr (Set.singleton_subset_iff.mpr hx)
    have both : x ∈ h ({u x} ∩ V) := by rw [sub]; exact hu x
    rw [r.inter] at both
    exact both.2

/-- cat.mirror.false-finite-promise.witness: the family, the map, the failure of the claim, the
remark on the infinite union, and the finite case that makes the claim tempting. -/
theorem finitePromise :
    (∃ F : Set (Set ℕ), Family F ∧
      (∀ V, (V ∈ F → answer F V = Set.univ) ∧ (V ∉ F → answer F V = ∅)) ∧
      Respects (answer F) ∧ (¬ ∃ u : Unit → ℕ, ∀ V, answer F V = u ⁻¹' V) ∧
      (∀ n : ℕ, answer F {n} = ∅) ∧ answer F Set.univ = Set.univ ∧
      answer F (⋃ n : ℕ, {n}) ≠ ⋃ n : ℕ, answer F {n}) ∧
    (¬ ∀ (X Y : Type) (h : Set Y → Set X), Respects h → ∃ u : X → Y, ∀ V, h V = u ⁻¹' V) ∧
    (∀ (X : Type u) (Y : Type v) [Finite Y] (h : Set Y → Set X), Respects h →
      ∃ u : X → Y, ∀ V, h V = u ⁻¹' V) := by
  obtain ⟨F, hF⟩ := family
  exact ⟨⟨F, hF, answer_eq F, respects hF, noFunction hF, infiniteUnion hF⟩,
    fun claim => noFunction hF (claim _ _ _ (respects hF)), fun _ _ _ h r => finiteCase h r⟩

end Arche.Lessons.Next.N6Mirror.Promise
