import Mathlib.Topology.Connected.TotallyDisconnected
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.UnitInterval
import Arche.Lessons.First.W9Graphs.Space

set_option autoImplicit false

namespace Arche.Developments.EveryPoint.Claim2

open Arche.Lessons.First.W9Graphs.Space (Conn)

/-!
Certificate for the claim `m2` of `dev.comb.graphs.connected.every-point`, stated in the section "Why
the same word is used for spaces".

`Conn X`, from the certificate of `comb.walks.space`, is the definition of the reading: `X` is not
empty and is not the union of two disjoint non-empty open sets.
-/

/-- The definition of the reading is Mathlib's `ConnectedSpace`. -/
theorem conn_iff (X : Type*) [TopologicalSpace X] : Conn X ↔ ConnectedSpace X := by
  constructor
  · rintro ⟨hX, h⟩
    refine { toNonempty := hX, toPreconnectedSpace := preconnectedSpace_of_forall_constant ?_ }
    intro f hf x y
    by_contra ne
    refine h ⟨f ⁻¹' {f x}, f ⁻¹' {f x}ᶜ, (isOpen_discrete _).preimage hf,
      (isOpen_discrete _).preimage hf, ⟨x, rfl⟩, ⟨y, fun e => ne e.symm⟩, ?_, ?_⟩
    · exact Disjoint.preimage f disjoint_compl_right
    · rw [← Set.preimage_union, Set.union_compl_self, Set.preimage_univ]
  · intro hX
    refine ⟨inferInstance, ?_⟩
    rintro ⟨U, W, hU, hW, nU, nW, dis, all⟩
    obtain ⟨x, hx, hx'⟩ := nonempty_inter hU hW all nU nW
    exact Set.disjoint_left.mp dis hx hx'

/-- The claim `m2`. -/
theorem certificate :
    -- a space `X` that is not empty is connected if and only if every continuous map from it to a
    -- discrete space with two points is constant
    (∀ (X D : Type*) [TopologicalSpace X] [TopologicalSpace D] [DiscreteTopology D],
      Nonempty X → Nat.card D = 2 →
        (Conn X ↔ ∀ f : X → D, Continuous f → ∀ x y, f x = f y)) ∧
    -- every continuous map from the interval `[0, 1]` to the set `{0, 1}` of real numbers is constant
    (∀ f : unitInterval → ({0, 1} : Set ℝ), Continuous f → ∀ s t, f s = f t) := by
  constructor
  · intro X D _ _ _ hX hD
    rw [conn_iff]
    constructor
    · intro _ f hf x y
      exact hf.isConst_of_preconnectedSpace x y
    · intro h
      obtain ⟨c, d, ne, -⟩ := Nat.card_eq_two_iff.mp hD
      refine { toNonempty := hX, toPreconnectedSpace := preconnectedSpace_of_forall_constant ?_ }
      intro f hf x y
      have inj : Function.Injective fun b : Bool => if b then c else d := by
        intro a b
        cases a <;> cases b <;> simp [ne, ne.symm]
      have cont : Continuous fun x => if f x then c else d :=
        (continuous_of_discreteTopology (f := fun b : Bool => if b then c else d)).comp hf
      exact inj (h _ cont x y)
  · -- by the intermediate value theorem the value `1/2` would occur between `0` and `1`
    have key (f : unitInterval → ({0, 1} : Set ℝ)) (hf : Continuous f) (s t : unitInterval)
        (hs : (f s : ℝ) = 0) (ht : (f t : ℝ) = 1) : False := by
      have := intermediate_value_univ s t (continuous_subtypeVal.comp hf)
      obtain ⟨u, hu⟩ := this (show (1 / 2 : ℝ) ∈ _ by
        simp only [Function.comp, hs, ht, Set.mem_Icc]; norm_num)
      simp only [Function.comp] at hu
      rcases (f u).2 with h | h
      · rw [hu] at h; norm_num at h
      · rw [hu] at h; norm_num at h
    intro f hf s t
    apply Subtype.ext
    rcases (f s).2 with hs | hs <;> rcases (f t).2 with ht | ht
    · exact hs.trans ht.symm
    · exact (key f hf s t hs ht).elim
    · exact (key f hf t s ht hs).elim
    · exact hs.trans ht.symm

end Arche.Developments.EveryPoint.Claim2
