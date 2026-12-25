import Arche.Lessons.First.W4Topology.ProductFailures

set_option autoImplicit false

/-!
Certificate for the claim `m2` of `dev.top.built.product-map.all-coordinates`, stated in the section
"Infinitely many" and its pause. `boxes t` are the sets `∏ U_i` with `U_i` open, and `U_i = X_i` for
all but finitely many `i`. The endless lists are the functions `ℕ+ → ℝ`: the entries have the numbers
`1, 2, 3, …`.
-/

namespace Arche.Developments.AllCoordinates.Claim2

open Set Topology
open Arche.Lessons.First.W4Topology.Bases (IsBase isUnion_of_forall base_criterion)
open Arche.Lessons.First.W4Topology.Products
open Arche.Lessons.First.W4Topology.ProductFailures (preimage_box)

universe u v w

variable {ι : Type u} {X : ι → Type v}

/-- An open set that contains `x` contains all points that agree with `x` at certain finitely many
places. -/
theorem free_places [t : ∀ i, TopologicalSpace (X i)] {V : Set (∀ i, X i)} (hV : IsOpen V)
    {x : ∀ i, X i} (hx : x ∈ V) :
    ∃ F : Set ι, F.Finite ∧ ∀ y : ∀ i, X i, (∀ i ∈ F, y i = x i) → y ∈ V := by
  obtain ⟨_, ⟨U, _, hfin, rfl⟩, hxU, hUV⟩ := isBase_boxes.2 V hV x hx
  refine ⟨_, hfin, fun y hy => hUV fun i => ?_⟩
  by_cases h : U i = univ
  · rw [h]
    trivial
  · rw [hy i h]
    exact hxU i

/-- An open set of lists that contains `x` contains the lists with any entry at all at some place
beyond a given one. -/
theorem far_out {V : Set (ℕ+ → ℝ)} (hV : IsOpen V) {x : ℕ+ → ℝ} (hx : x ∈ V) (K : ℕ+) :
    ∃ n > K, ∀ c, Function.update x n c ∈ V := by
  obtain ⟨F, hF, h⟩ := free_places hV hx
  obtain ⟨n, hn⟩ := (hF.union (finite_Iic K)).exists_notMem
  rw [mem_union, not_or] at hn
  exact ⟨n, not_le.1 hn.2, fun c => h _ fun i hi =>
    Function.update_of_ne (fun e : i = n => hn.1 (e ▸ hi)) _ _⟩

/-- The product topology is contained in every topology with continuous projections. -/
theorem least [t : ∀ i, TopologicalSpace (X i)] {τ : TopologicalSpace (∀ i, X i)}
    (hτ : ∀ i, Continuous[τ, t i] fun x : ∀ i, X i => x i) {V : Set (∀ i, X i)}
    (hV : IsOpen[Pi.topologicalSpace] V) : IsOpen[τ] V := by
  have h : τ ≤ Pi.topologicalSpace := le_iInf fun i => continuous_iff_le_induced.1 (hτ i)
  exact h V hV

/-- The lists with only positive entries. -/
def allPositive : Set (ℕ+ → ℝ) := {x | ∀ n, 0 < x n}

/-- The lists with some positive entry. -/
def somePositive : Set (ℕ+ → ℝ) := {x | ∃ n, 0 < x n}

theorem not_isOpen_allPositive : ¬ IsOpen allPositive := by
  intro h
  obtain ⟨n, _, hn⟩ := far_out h (x := fun _ => 1) (fun _ => one_pos) 1
  have : 0 < Function.update (fun _ : ℕ+ => (1 : ℝ)) n (-1) n := hn (-1) n
  rw [Function.update_self] at this
  linarith

theorem somePositive_eq : somePositive = ⋃ n : ℕ+, (fun x : ℕ+ → ℝ => x n) ⁻¹' Ioi 0 := by
  ext x
  simp [somePositive]

theorem isOpen_somePositive : IsOpen somePositive := by
  rw [somePositive_eq]
  exact isOpen_iUnion fun n => isOpen_Ioi.preimage (continuous_proj (X := fun _ : ℕ+ => ℝ) n)

/-- Certifies the claim. The boxes with finitely many restricted coordinates are a base of exactly
one topology, the product topology. Its projections are continuous, and it is contained in every
topology with this property. The formula for the inverse image of a product of sets. The set of lists
with only positive entries is not open, and the set of lists with some positive entry is open. -/
theorem certificate :
    (∀ (ι : Type u) (X : ι → Type v) [t : ∀ i, TopologicalSpace (X i)],
      (∀ T : TopologicalSpace (∀ i, X i), IsBase T (boxes t) ↔ T = Pi.topologicalSpace) ∧
      (∀ i, Continuous fun x : ∀ i, X i => x i) ∧
      ∀ τ : TopologicalSpace (∀ i, X i), (∀ i, Continuous[τ, t i] fun x : ∀ i, X i => x i) →
        ∀ V, IsOpen[Pi.topologicalSpace] V → IsOpen[τ] V) ∧
    (∀ (ι : Type u) (X : ι → Type v) (W : Type w) (f : W → ∀ i, X i) (U : ∀ i, Set (X i)),
      f ⁻¹' {x | ∀ i, x i ∈ U i} = ⋂ i, (fun a => f a i) ⁻¹' U i) ∧
    ¬ IsOpen allPositive ∧ IsOpen somePositive :=
  ⟨fun _ _ _ => ⟨fun _ => ⟨fun h => (base_criterion _).2.1 _ _ h isBase_boxes,
      fun h => h ▸ isBase_boxes⟩, continuous_proj, fun _ h _ hV => least h hV⟩,
    fun _ _ _ f U => preimage_box f U, not_isOpen_allPositive, isOpen_somePositive⟩

end Arche.Developments.AllCoordinates.Claim2
