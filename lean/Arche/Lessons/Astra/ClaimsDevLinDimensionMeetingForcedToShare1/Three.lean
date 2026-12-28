import Mathlib
namespace Arche.Lessons.Astra.ClaimsDevLinDimensionMeetingForcedToShare1.Three
open Module Submodule
noncomputable section
variable {K : Type*} [Field K]
abbrev Flat (K : Type*) [Field K] := Submodule K (Fin 3 → K)
def dim (U : Flat K) := finrank K U
def count (U V W : Flat K) : ℤ :=
  (dim U : ℤ) + dim V + dim W - dim (U ⊓ V) - dim (U ⊓ W) - dim (V ⊓ W) + dim (U ⊓ V ⊓ W)

def distinct (U V W : Flat K) := U ≠ V ∧ U ≠ W ∧ V ≠ W

lemma cap (U : Flat K) : dim U ≤ 3 := by
  simpa [finrank_pi, dim] using U.finrank_le

lemma mono {U V : Flat K} (h : U ≤ V) : dim U ≤ dim V :=
  finrank_mono h

lemma pair {U V : Flat K} (h : U ≠ V) (e : dim U = dim V) :
    dim U < dim (U ⊔ V) ∧ dim (U ⊔ V) + dim (U ⊓ V) = dim U + dim V := by
  refine ⟨finrank_lt_finrank_of_lt (lt_of_le_of_ne le_sup_left ?_),
    finrank_sup_add_finrank_inf_eq U V⟩
  intro eq
  have v : V ≤ U := eq.symm ▸ (show V ≤ U ⊔ V from le_sup_right)
  exact h (eq_of_le_of_finrank_eq v e.symm).symm

lemma repeated (U V W : Flat K) (h : ¬ distinct U V W) :
    count U V W = dim (U ⊔ V ⊔ W) := by
  have f (A B : Flat K) : dim (A ⊔ B) + dim (A ⊓ B) = dim A + dim B :=
    finrank_sup_add_finrank_inf_eq A B
  unfold distinct at h
  by_cases a : U = V
  · subst V
    simp only [count, inf_idem, sup_idem]
    have := f U W
    omega
  by_cases b : U = W
  · subst W
    simp only [count, inf_idem, inf_comm V U, inf_of_le_left inf_le_left,
      sup_of_le_left le_sup_left]
    have := f U V
    omega
  have e : V = W := by by_contra n; exact h ⟨a,b,n⟩
  subst W
  simp only [count, inf_idem, inf_of_le_left inf_le_right, sup_of_le_left le_sup_right]
  have := f U V
  omega

def coplanar (U V W : Flat K) := ∃ P : Flat K, dim P = 2 ∧ U ≤ P ∧ V ≤ P ∧ W ≤ P
def commonLine (U V W : Flat K) := ∃ L : Flat K, dim L = 1 ∧ L ≤ U ∧ L ≤ V ∧ L ≤ W

open scoped Classical in
theorem certificate (U V W : Flat K) :
    (dim U = 1 → dim V = 1 → dim W = 1 →
      if distinct U V W ∧ coplanar U V W then count U V W = 3 ∧ dim (U ⊔ V ⊔ W) = 2
      else count U V W = dim (U ⊔ V ⊔ W)) ∧
    (dim U = 2 → dim V = 2 → dim W = 2 →
      if distinct U V W ∧ commonLine U V W then count U V W = 4 ∧ dim (U ⊔ V ⊔ W) = 3
      else count U V W = dim (U ⊔ V ⊔ W)) := by
  by_cases d : distinct U V W
  · have c := cap (U ⊔ V ⊔ W)
    have m := mono (show U ⊔ V ≤ U ⊔ V ⊔ W from le_sup_left)
    have l := mono (show U ⊓ V ⊓ W ≤ U ⊓ V from inf_le_left)
    constructor <;> intro u v w
    all_goals
      have uv := pair d.1 (u.trans v.symm)
      have uw := pair d.2.1 (u.trans w.symm)
      have vw := pair d.2.2 (v.trans w.symm)
      unfold count
    · split
      · next h =>
          obtain ⟨P,hP,a,b,e⟩ := h.2
          have := mono (sup_le (sup_le a b) e)
          constructor <;> omega
      · next h =>
          have ne : dim (U ⊔ V ⊔ W) ≠ 2 := fun eq => h ⟨d,_,eq,
            le_sup_left.trans le_sup_left, le_sup_right.trans le_sup_left, le_sup_right⟩
          omega
    · have a := cap (U ⊔ V)
      have b := cap (U ⊔ W)
      have e := cap (V ⊔ W)
      split
      · next h =>
          obtain ⟨L,hL,i,j,k⟩ := h.2
          have := mono (le_inf (le_inf i j) k)
          constructor <;> omega
      · next h =>
          have ne : dim (U ⊓ V ⊓ W) ≠ 1 := fun eq => h ⟨d,_,eq,
            inf_le_left.trans inf_le_left, inf_le_left.trans inf_le_right, inf_le_right⟩
          omega
  · simp [d, repeated U V W d]

end
end Arche.Lessons.Astra.ClaimsDevLinDimensionMeetingForcedToShare1.Three
