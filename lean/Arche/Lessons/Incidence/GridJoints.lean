import Mathlib
open Finset
namespace Arche.Lessons.Incidence.GridJoints
open scoped Classical
abbrev Point := Fin 3 → ℝ
-- Unique coordinates for an axis line: free coordinate and the other two values.
abbrev Axis := Fin 3 × ℝ × ℝ
def contains (l : Axis) (p : Point) :=
  p (l.1+1) = l.2.1 ∧ p (l.1+2) = l.2.2
noncomputable def direction (l : Axis) : Point := Pi.basisFun ℝ (Fin 3) l.1

def joint (L : Finset Axis) (p : Point) :=
  ∃ f : Fin 3 → Axis, (∀ i, f i ∈ L ∧ contains (f i) p) ∧
    LinearIndependent ℝ (fun i => direction (f i))

def attainable (n : ℕ) :=
  ∃ (L : Finset Axis) (P : Finset Point), L.card = n ∧
    (∀ p ∈ P, joint L p) ∧ ((n:ℝ)/3)^((3:ℝ)/2) ≤ P.card

lemma grid (m : ℕ) : attainable (3*m^2) := by
  let coord : Fin m → ℝ := fun i => (i.val:ℝ)+1
  have inj : Function.Injective coord := by
    intro i j h
    apply Fin.ext
    unfold coord at h
    exact_mod_cast add_right_cancel h
  let A := univ.image coord
  have ca : A.card = m := by simp [A, card_image_of_injective _ inj]
  let L : Finset Axis := univ ×ˢ (A ×ˢ A)
  let point : (Fin 3 → Fin m) → Point := fun v i => coord (v i)
  have ip : Function.Injective point := by
    intro u v h
    exact funext fun i => inj (congrFun h i)
  let P := univ.image point
  have cl : L.card = 3*m^2 := by simp [L, ca, sq]
  have cp : P.card = m^3 := by simp [P, card_image_of_injective _ ip]
  refine ⟨L,P,cl,?_,?_⟩
  · intro p hp
    obtain ⟨v,_,rfl⟩ := mem_image.mp hp
    refine ⟨fun i => (i, point v (i+1), point v (i+2)), ?_,
      (Pi.basisFun ℝ (Fin 3)).linearIndependent⟩
    intro i
    refine ⟨?_,rfl,rfl⟩
    simp [L, A, point]
  · rw [cp]
    push_cast
    rw [mul_div_cancel_left₀ _ (by norm_num : (3:ℝ) ≠ 0),
      Real.rpow_div_two_eq_sqrt _ (by positivity), Real.sqrt_sq (by positivity)]
    norm_cast

/-- x.comb.incidence.grid-joints.solution. The family has unbounded line counts. -/
theorem gridJoints : {n | attainable n}.Infinite := by
  intro h
  obtain ⟨b,hb⟩ := h.bddAbove
  have e : 3*(b+1)^2 ≤ b := hb (show 3*(b+1)^2 ∈ {n | attainable n} from grid _)
  nlinarith
end Arche.Lessons.Incidence.GridJoints
