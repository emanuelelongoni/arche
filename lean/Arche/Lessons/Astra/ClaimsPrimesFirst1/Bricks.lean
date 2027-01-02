import Mathlib
namespace Arche.Lessons.Astra.ClaimsPrimesFirst1.Bricks
open MeasureTheory Set Real Filter Topology
noncomputable section

def world (n : ℕ) := n = 1 ∨ 0 < n ∧ 2 ∣ n

def brick (n : ℕ) := world n ∧ n ≠ 1 ∧
    ¬ ∃ a b : ℕ, world a ∧ world b ∧ a < n ∧ b < n ∧ n = a*b

lemma classify (n : ℕ) : brick n ↔ 2 ∣ n ∧ ¬ 4 ∣ n := by
  constructor
  · rintro ⟨h,e,k⟩
    obtain ⟨hp,hd⟩ := h.resolve_left e
    refine ⟨hd, ?_⟩
    rintro ⟨m,rfl⟩
    exact k ⟨2,2*m,Or.inr ⟨by decide,dvd_refl _⟩,Or.inr ⟨by omega,dvd_mul_right _ _⟩,
      by omega, by omega, by ring⟩
  · rintro ⟨hd,he⟩
    refine ⟨Or.inr ⟨by omega,hd⟩,by omega,?_⟩
    rintro ⟨a,b,ha,hb,la,lb,rfl⟩
    rcases ha with rfl | ⟨_,ha⟩
    · simp at lb
    rcases hb with rfl | ⟨_,hb⟩
    · simp at la
    exact he (show 2*2 ∣ a*b from mul_dvd_mul ha hb)

theorem certificate :
    (∀ n, brick n ↔ 2 ∣ n ∧ ¬ 4 ∣ n) ∧
    brick 2 ∧ brick 30 ∧ brick 6 ∧ brick 10 ∧
    (60 : ℕ) = 2*30 ∧ (60 : ℕ) = 6*10 ∧
    ({2,30} : Multiset ℕ) ≠ {6,10} := by
  refine ⟨classify, ?_⟩
  simp only [classify]
  decide

end
end Arche.Lessons.Astra.ClaimsPrimesFirst1.Bricks
