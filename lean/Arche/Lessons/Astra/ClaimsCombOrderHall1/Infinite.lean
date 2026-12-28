import Mathlib

namespace Arche.Lessons.Astra.ClaimsCombOrderHall1.Infinite
noncomputable section

open Finset
def wishes (i : ℕ) : Set ℕ := if i = 0 then Set.Ioi 0 else {i}

def localPlan (S : Finset ℕ) (i : ℕ) := if i = 0 then S.sup id + 1 else i

theorem certificate :
    (wishes 0).Infinite ∧ (∀ i : ℕ, i ≠ 0 → wishes i = {i}) ∧
    (∀ S : Finset ℕ, Set.InjOn (localPlan S) S ∧ (∀ i ∈ S, localPlan S i ∈ wishes i) ∧
      ∃ T : Finset ℕ, T.card = S.card ∧ ∀ t ∈ T, ∃ i ∈ S, t ∈ wishes i) ∧
    ¬ ∃ f : ℕ → ℕ, Function.Injective f ∧ ∀ i, f i ∈ wishes i := by
  refine ⟨by simpa [wishes] using Set.Ioi_infinite (0 : ℕ),
    fun i hi => by simp [wishes,hi],?_,?_⟩
  · intro S
    have inj : Set.InjOn (localPlan S) S := by
      intro i hi j hj e
      have a : i ≤ S.sup id := le_sup (f := id) hi
      have b : j ≤ S.sup id := le_sup (f := id) hj
      unfold localPlan at e
      split_ifs at e <;> omega
    have ok (i : ℕ) : localPlan S i ∈ wishes i := by
      by_cases e : i = 0 <;> simp [wishes,localPlan,e]
    refine ⟨inj,fun i _ => ok i,S.image (localPlan S),card_image_of_injOn inj,?_⟩
    intro t ht
    obtain ⟨i,hi,rfl⟩ := mem_image.mp ht
    exact ⟨i,hi,ok i⟩
  rintro ⟨f,inj,ok⟩
  have hp : 0 < f 0 := by simpa [wishes] using ok 0
  have forced : f (f 0) = f 0 := by simpa [wishes,hp.ne'] using ok (f 0)
  exact hp.ne' (inj forced)

end
end Arche.Lessons.Astra.ClaimsCombOrderHall1.Infinite
