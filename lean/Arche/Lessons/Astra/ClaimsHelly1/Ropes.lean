import Arche.Lessons.Convex.Hull

set_option autoImplicit false
namespace Arche.Lessons.Astra.ClaimsHelly1.Ropes
noncomputable section

open Finset Module
variable {ι : Type*}

def Balance (d : ℕ) (s : Finset ι) (v : ι → EuclideanSpace ℝ (Fin d)) :=
  ∃ t ⊆ s, t.card ≤ d+1 ∧ ∃ w : ι → ℝ, (∀ i ∈ t, 0 ≤ w i) ∧
    (∑ i ∈ t, w i) = 1 ∧ (∃ i ∈ t, 0 < w i) ∧ ∑ i ∈ t, w i • v i = 0

lemma few (d : ℕ) (s : Finset ι) (hs : s.Nonempty)
    (v : ι → EuclideanSpace ℝ (Fin d)) (h : ∑ i ∈ s, v i = 0) : Balance d s v := by
  have pos : 0 < (s.card : ℝ) := by exact_mod_cast card_pos.mpr hs
  obtain ⟨t,sub,w,hw,e,ind⟩ := Arche.Lessons.Convex.Hull.cone
    (fun i => (v i,(1:ℝ))) s (fun _ => (s.card : ℝ)⁻¹) (fun _ _ => by positivity)
  have sum : ∑ i ∈ t, w i = 1 := by
    simpa [Prod.snd_sum, pos.ne'] using congrArg Prod.snd e
  refine ⟨t,sub,by simpa [finrank_prod] using ind.fintype_card_le_finrank,w,hw,sum,?_,?_⟩
  · by_contra! no
    linarith [sum_nonpos no]
  · simpa [Prod.fst_sum,← smul_sum,h] using congrArg Prod.fst e

theorem certificate (s : Finset ι) (hs : s.Nonempty) :
    (∀ v : ι → EuclideanSpace ℝ (Fin 2), ∑ i ∈ s, v i = 0 → Balance 2 s v) ∧
    (∀ v : ι → EuclideanSpace ℝ (Fin 3), ∑ i ∈ s, v i = 0 → Balance 3 s v) :=
  ⟨few 2 s hs,few 3 s hs⟩

end
end Arche.Lessons.Astra.ClaimsHelly1.Ropes
