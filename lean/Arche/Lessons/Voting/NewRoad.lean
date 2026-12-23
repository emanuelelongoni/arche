import Mathlib

namespace Arche.Lessons.Voting.NewRoad

-- Counts u, v, w refer to the upper, lower and connecting routes.
def upper (u w : ℕ) := u + w + 45
def lower (v w : ℕ) := 45 + (v + w)
def link (u v w : ℕ) := (u + w) + 0 + (v + w)

def oldStable (u v : ℕ) : Prop :=
  (0 < u → upper u 0 ≤ lower (v+1) 0) ∧
  (0 < v → lower v 0 ≤ upper (u+1) 0)

lemma before (u v : ℕ) (total : u + v = 40) :
    oldStable u v ↔ u = 20 ∧ v = 20 := by
  constructor
  · intro ⟨hu,hv⟩
    have left : u ≤ 20 := by
      by_contra! h
      specialize hu (by omega)
      unfold upper lower at hu
      omega
    have right : v ≤ 20 := by
      by_contra! h
      specialize hv (by omega)
      unfold upper lower at hv
      omega
    omega
  · rintro ⟨rfl,rfl⟩
    unfold oldStable upper lower; omega

-- Switching from an old route to the link preserves its shared narrow road.
def newStable (u v w : ℕ) : Prop :=
  (0 < u → upper u w ≤ lower (v+1) w ∧ upper u w ≤ link (u-1) v (w+1)) ∧
  (0 < v → lower v w ≤ upper (u+1) w ∧ lower v w ≤ link u (v-1) (w+1)) ∧
  (0 < w → link u v w ≤ upper (u+1) (w-1) ∧ link u v w ≤ lower (v+1) (w-1))

lemma afterOpening (u v w : ℕ) (total : u + v + w = 40) :
    newStable u v w ↔ u = 0 ∧ v = 0 ∧ w = 40 := by
  constructor
  · intro ⟨hu,hv,_⟩
    have noLower : v = 0 := by
      by_contra! h
      have better := (hv (by omega)).2
      unfold lower link at better
      omega
    have noUpper : u = 0 := by
      by_contra! h
      have better := (hu (by omega)).2
      unfold upper link at better
      omega
    omega
  · rintro ⟨rfl,rfl,rfl⟩
    unfold newStable upper lower link; omega

/-- x.comb.choices.new-road.solution: stable counts and travel times including deviations. -/
theorem travelTimes :
    (∀ u v, u + v = 40 → (oldStable u v ↔ u = 20 ∧ v = 20)) ∧
    upper 20 0 = 65 ∧ lower 20 0 = 65 ∧ upper 21 0 = 66 ∧ lower 21 0 = 66 ∧
    (∀ u v w, u + v + w = 40 → (newStable u v w ↔ u = 0 ∧ v = 0 ∧ w = 40)) ∧
    link 0 0 40 = 80 ∧ upper 1 39 = 85 ∧ lower 1 39 = 85 :=
  ⟨before,rfl,rfl,rfl,rfl,afterOpening,rfl,rfl,rfl⟩


end Arche.Lessons.Voting.NewRoad
