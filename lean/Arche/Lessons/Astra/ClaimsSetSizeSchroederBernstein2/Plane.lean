import Mathlib

namespace Arche.Lessons.Astra.ClaimsSetSizeSchroederBernstein2.Plane
open Metric Set Cardinal
noncomputable section
open scoped Classical

def moving (z : ℂ) : Prop := ∃ n : ℕ, ‖z‖ = (1/2 : ℝ)^n

def h (z : ℂ) := if moving z then z / 2 else z

lemma next {z : ℂ} (hz : moving z) : moving (z/2) := by
  obtain ⟨n,hn⟩ := hz
  refine ⟨n+1, ?_⟩
  rw [norm_div,hn,pow_succ]
  norm_num
  ring

theorem plates : BijOn h (closedBall (0:ℂ) 1) (ball (0:ℂ) 1) := by
  constructor
  · intro z hz
    simp only [mem_closedBall, dist_zero_right] at hz
    rw [mem_ball,dist_zero_right,h]
    split
    · simp only [norm_div, Complex.norm_ofNat]
      linarith
    · exact lt_of_le_of_ne hz (fun he => by
        have : moving z := ⟨0,by simpa using he⟩
        contradiction)
  constructor
  · intro z _ w _ e
    unfold h at e
    split at e <;> split at e
    · exact (div_left_inj₀ (by norm_num : (2:ℂ) ≠ 0)).mp e
    · exact False.elim (by apply ‹¬ moving w›; rw [← e]; exact next ‹moving z›)
    · exact False.elim (by apply ‹¬ moving z›; rw [e]; exact next ‹moving w›)
    · exact e
  · intro z hz
    rw [mem_ball,dist_zero_right] at hz
    by_cases hm : moving z
    · obtain ⟨n,hn⟩ := hm
      cases n with
      | zero => simp [hn] at hz
      | succ n =>
        have hd : ‖z*2‖ = (1/2 : ℝ)^n := by
          rw [norm_mul,hn,pow_succ]
          norm_num
          ring
        refine ⟨z*2, ?_, ?_⟩
        · rw [mem_closedBall,dist_zero_right,hd]
          exact pow_le_one₀ (by norm_num) (by norm_num)
        · rw [h,ite_eq_left (show moving (z*2) from ⟨n,hd⟩)]
          ring
    · exact ⟨z, mem_closedBall.mpr (by simpa using hz.le), by simp [h,hm]⟩


theorem continuous : ¬ Nonempty (↥(closedBall (0:ℂ) 1) ≃ₜ ↥(ball (0:ℂ) 1)) := by
  rintro ⟨e⟩
  have : CompactSpace ↥(closedBall (0:ℂ) 1) :=
    isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  have hc := (isCompact_iff_compactSpace.mpr e.compactSpace).isClosed.closure_eq
  rw [closure_ball _ one_ne_zero] at hc
  have h1 : (1:ℂ) ∈ ball (0:ℂ) 1 := hc ▸ (show (1:ℂ) ∈ closedBall (0:ℂ) 1 by simp)
  simp at h1

theorem holes (C : Set ℂ) (hc : C.Countable) : #↥(Cᶜ) = #ℝ := by
  have hv : ∃ a : ℝ, a ∉ Complex.re '' C := by
    by_contra! h
    have he : Complex.re '' C = Set.univ := Set.eq_univ_of_forall h
    exact Set.not_countable_univ (α := ℝ) (he ▸ hc.image Complex.re)
  obtain ⟨a,ha⟩ := hv
  let v : ℝ → ↥(Cᶜ) := fun y => ⟨⟨a,y⟩, fun hm => ha ⟨_,hm,rfl⟩⟩
  have inj : Function.Injective v := fun _ _ e =>
    congrArg (fun z : ↥(Cᶜ) => z.val.im) e
  exact le_antisymm ((mk_set_le Cᶜ).trans (mk_complex.trans mk_real.symm).le)
    (mk_le_of_injective inj)

end
end Arche.Lessons.Astra.ClaimsSetSizeSchroederBernstein2.Plane
