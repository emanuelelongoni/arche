import Arche.Lessons.First.W4Topology.Preorders

set_option autoImplicit false

namespace Arche.Developments.ArrowsBetween.Claim2

/-!
Certificate for the claim `m2` of `dev.top.nearness.preorders.arrows-between-points`, stated in
"Continuous means monotone" and its margin note.

From `Arche.Lessons.First.W4Topology.Preorders`: `Spec t x y` says that every open set that contains
`x` contains `y` (in the text `x ≤ y`), `InterClosed t` that every intersection of open sets is open.
-/

open Set Topology Arche.Lessons.First.W4Topology.Preorders

/-- The sequence `s` converges to `x`: each open set around `x` contains all terms from some place
on. -/
def ConvergesTo {X : Type*} (t : TopologicalSpace X) (s : ℕ → X) (x : X) : Prop :=
  ∀ U : Set X, IsOpen[t] U → x ∈ U → ∃ N, ∀ n ≥ N, s n ∈ U

/-- This is convergence as Mathlib defines it. -/
theorem convergesTo_iff {X : Type*} (t : TopologicalSpace X) (s : ℕ → X) (x : X) :
    ConvergesTo t s x ↔ Filter.Tendsto s Filter.atTop (@nhds X t x) := by
  rw [@tendsto_nhds X t]
  simp only [ConvergesTo, Filter.mem_atTop_sets, mem_preimage]

theorem constant_iff {X : Type*} (t : TopologicalSpace X) (x y : X) :
    ConvergesTo t (fun _ => y) x ↔ Spec t x y :=
  ⟨fun h U hU hx => let ⟨N, hN⟩ := h U hU hx; hN N le_rfl, fun h U hU hx => ⟨0, fun _ _ => h U hU hx⟩⟩

/-- `U` goes down: it contains with each `y` all `x` with `r x y`. -/
def IsDown {X : Type*} (r : X → X → Prop) (U : Set X) : Prop :=
  ∀ x y, y ∈ U → r x y → x ∈ U

theorem isClosed_iff_isDown {X : Type*} {t : TopologicalSpace X} (ht : InterClosed t) (F : Set X) :
    IsClosed[t] F ↔ IsDown (Spec t) F := by
  rw [← @isOpen_compl_iff X F t, isOpen_iff_isUp ht]
  constructor
  · intro h x y hy hxy
    by_contra hx
    exact h x y hx hxy hy
  · intro h x y hx hxy hy
    exact hx (h x y hy hxy)

/-- The claim `m2`. -/
theorem certificate :
    -- a continuous map between any spaces is monotone
    (∀ (X Y : Type*) (t : TopologicalSpace X) (s : TopologicalSpace Y) (f : X → Y),
      Continuous[t, s] f → ∀ x y, Spec t x y → Spec s (f x) (f y)) ∧
    -- between finite spaces a monotone map is continuous
    (∀ (X Y : Type*) [Finite X] [Finite Y] (t : TopologicalSpace X) (s : TopologicalSpace Y)
      (f : X → Y), (∀ x y, Spec t x y → Spec s (f x) (f y)) → Continuous[t, s] f) ∧
    -- and so it is from a space with all intersections to any space
    (∀ (X Y : Type*) (t : TopologicalSpace X) (s : TopologicalSpace Y) (f : X → Y),
      InterClosed t → (∀ x y, Spec t x y → Spec s (f x) (f y)) → Continuous[t, s] f) ∧
    -- the sequence that always stays at `y`
    (∀ (X : Type*) (t : TopologicalSpace X) (x y : X),
      (ConvergesTo t (fun _ => y) x ↔ Spec t x y) ∧ (Spec t x y ↔ x ∈ @closure X t {y})) ∧
    -- in a finite space open sets go up and closed sets go down
    (∀ (X : Type*) [Finite X] (t : TopologicalSpace X) (U : Set X),
      (IsOpen[t] U ↔ IsUp (Spec t) U) ∧ (IsClosed[t] U ↔ IsDown (Spec t) U)) :=
  ⟨fun _ _ t s _ => monotone_of_continuous t s,
    fun _ _ _ _ t _ _ => continuous_of_monotone (interClosed_of_finite t),
    fun _ _ _ _ _ ht => continuous_of_monotone ht,
    fun _ t x y => ⟨constant_iff t x y, spec_iff_mem_closure t x y⟩,
    fun _ _ t U => ⟨isOpen_iff_isUp (interClosed_of_finite t) U,
      isClosed_iff_isDown (interClosed_of_finite t) U⟩⟩

end Arche.Developments.ArrowsBetween.Claim2
