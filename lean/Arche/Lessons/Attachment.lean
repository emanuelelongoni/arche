import Arche.Lessons.TopologyTests

/-! Transport a reading from an attachment to a matching pair.
The comparison works for arbitrary spans and cospans, with no topology
needed on the boundary S or the common target T for this step. -/

namespace Arche.TopologyTests
open scoped Topology

variable {X D S A B T : Type*} [TopologicalSpace X] [TopologicalSpace D]
  [TopologicalSpace A] [TopologicalSpace B]

/-- First leave the quotient, then enter the subspace. -/
theorem carryReading (f : S → X) (i : S → D) (r : A → T) (s : B → T)
    (q : TopologicalSpace (Push f i)) (p : TopologicalSpace (Pull r s))
    (hx : Continuous[‹TopologicalSpace X›, q] (ix f i))
    (hd : Continuous[‹TopologicalSpace D›, q] (iy f i))
    (ha : Continuous[p, ‹TopologicalSpace A›] (px r s))
    (hb : Continuous[p, ‹TopologicalSpace B›] (py r s))
    (h : Push f i → Pull r s) (hh : Continuous[q, p] h) :
    Continuous[
      TopologicalSpace.coinduced (Quot.mk (Seam f i)) (inferInstance : TopologicalSpace (X ⊕ D)),
      TopologicalSpace.induced Subtype.val (inferInstance : TopologicalSpace (A × B))] h := by
  let quotient := TopologicalSpace.coinduced (Quot.mk (Seam f i))
    (inferInstance : TopologicalSpace (X ⊕ D))
  let subspace := TopologicalSpace.induced (@Subtype.val _ (fun x : A × B ↦ r x.1 = s x.2))
    (inferInstance : TopologicalSpace (A × B))
  have leave : Continuous[quotient, q] (@id (Push f i)) :=
    continuous_id_iff_le.mpr (finest f i q hx hd)
  have enter : Continuous[p, subspace] (@id (Pull r s)) :=
    continuous_id_iff_le.mpr (coarsest r s p ha hb)
  exact @Continuous.comp _ _ _ quotient p subspace (h ∘ id) id enter
    (@Continuous.comp _ _ _ quotient q p id h hh leave)

/-- Join two discrete pairs at zero, then encode one lamp in a matching pair.
Changing only the domain or only the range masks the failure. -/
theorem twoSwitches :
    Continuous[⊥, ⊤] (ix (plug Unit) (plug Unit)) ∧
    Continuous[⊥, ⊤] (iy (plug Unit) (plug Unit)) ∧
    Continuous[⊥, ⊤] (px readStar id) ∧ Continuous[⊥, ⊥] (py readStar id) ∧
    ∃ h : Corner Unit → Pull readStar id,
      (∀ u, h (ix (plug Unit) (plug Unit) u) = ⟨(if u then Fog.one else Fog.zero, ()), rfl⟩) ∧
      (∀ u, h (iy (plug Unit) (plug Unit) u) = ⟨(Fog.zero, ()), rfl⟩) ∧
      Continuous h ∧ Continuous[⊤, inferInstance] h ∧ Continuous[inferInstance, ⊥] h ∧
      ¬ Continuous[⊤, ⊥] h := by
  refine ⟨continuous_top, continuous_top, (recordLegs ⊥).1, (recordLegs ⊥).2, ?_⟩
  obtain ⟨_, opens, lamp⟩ := transfer Unit
  obtain ⟨v, ⟨_, vl, vr⟩, _⟩ := lamp
  let h : Corner Unit → Pull readStar id :=
    fun z ↦ ⟨(if v z then Fog.one else Fog.zero, ()), rfl⟩
  have hl (u : Bool) : h (ix (plug Unit) (plug Unit) u) =
      ⟨(if u then Fog.one else Fog.zero, ()), rfl⟩ := by
    have e : v (ix (plug Unit) (plug Unit) u) = u := congrFun vl u
    simp [h, e]
  have hr (u : Bool) : h (iy (plug Unit) (plug Unit) u) = ⟨(Fog.zero, ()), rfl⟩ := by
    have e : v (iy (plug Unit) (plug Unit) u) = false := congrFun vr u
    simp [h, e]
  refine ⟨h, hl, hr, continuous_def.mpr (fun _ _ ↦ opens _), ?_,
    continuous_def.mpr (fun _ _ ↦ opens _), ?_⟩
  · rw [recordTopology]
    exact continuous_top
  · let yes : Pull readStar id := ⟨(Fog.one, ()), rfl⟩
    have onLeft : h (left Unit) = yes := hl true
    have offRight : h (right Unit) ≠ yes := by
      change h (iy (plug Unit) (plug Unit) true) ≠ yes
      rw [hr true]
      intro e
      have impossible : Fog.zero = Fog.one := congrArg (px readStar id) e
      cases impossible
    exact @cannotSeparate _ _ ⊥ h (left Unit) (right Unit) {yes} trivial onLeft offRight

end Arche.TopologyTests
