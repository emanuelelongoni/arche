import Arche.Lessons.FourierPointwise.Shared

open Arche.Lessons.FourierPointwise.Shared Filter Topology Set

namespace Arche.Lessons.Astra.ClaimsDevAnaFourierSmoothSameWavesMoved1.Phases

lemma injective : InjOn (wave (-1)) (Ico (0:ℝ) 1) := by
  intro t ht p hp e
  have rep (r : ℝ) : wave (-1) r = (Circle.exp (-(2*Real.pi)*r) : ℂ) := by
    rw [wave,Circle.coe_exp]
    push_cast
    ring_nf
  have mem (r : ℝ) (hr : r ∈ Ico (0:ℝ) 1) : -(2*Real.pi)*r ∈ Ioc (-(2*Real.pi)) 0 := by
    constructor <;> nlinarith [Real.pi_pos,hr.1,hr.2]
  rw [rep,rep] at e
  have h := Circle.exp_injOn_Ioc (by simp) (mem t ht) (mem p hp) (Subtype.ext e)
  exact mul_left_cancel₀ (by exact neg_ne_zero.mpr (by positivity)) h

lemma vanish (s : Finset ℝ) (hs : ∀ t ∈ s, t ∈ Ico (0:ℝ) 1) (c : ℝ → ℂ)
    (lim : Tendsto (fun n : ℤ => ∑ t ∈ s, c t * wave (-n) t) atTop (𝓝 0)) :
    ∀ t ∈ s, c t = 0 := by
  classical
  induction s using Finset.induction_on generalizing c with
  | empty => simp
  | @insert p s hp ih =>
    let d := fun t => c t * (wave (-1) t - wave (-1) p)
    have h := (lim.comp (tendsto_atTop_add_const_right atTop (1:ℤ) tendsto_id)).sub
      (lim.const_mul (wave (-1) p))
    rw [mul_zero,sub_zero] at h
    have ld : Tendsto (fun n : ℤ => ∑ t ∈ s, d t * wave (-n) t) atTop (𝓝 0) := by
      refine h.congr fun n => ?_
      simp only [Function.comp_apply,id_eq,Finset.mul_sum,← Finset.sum_sub_distrib,
        neg_add,← wave_mul]
      rw [Finset.sum_insert hp,show c p * (wave (-n) p * wave (-1) p) - wave (-1) p * (c p * wave (-n) p) = 0 by ring,
        zero_add]
      refine Finset.sum_congr rfl fun t _ => ?_
      unfold d
      ring
    have sub (t) (ht : t ∈ s) := hs t (Finset.mem_insert_of_mem ht)
    have zero (t) (ht : t ∈ s) : c t = 0 := by
      have ne : wave (-1) t ≠ wave (-1) p := fun e =>
        hp ((injective (sub t ht) (hs p (Finset.mem_insert_self _ _)) e) ▸ ht)
      exact (mul_eq_zero.mp (ih sub d ld t ht)).resolve_right (sub_ne_zero.mpr ne)
    have single : Tendsto (fun n : ℤ => c p * wave (-n) p) atTop (𝓝 0) := by
      refine lim.congr fun n => ?_
      rw [Finset.sum_insert hp,Finset.sum_eq_zero (fun t ht => by rw [zero t ht,zero_mul]),add_zero]
    have norm : Tendsto (fun _ : ℤ => ‖c p‖) atTop (𝓝 0) := by
      simpa only [norm_mul,wave_norm,mul_one,norm_zero] using single.norm
    have cp : c p = 0 := norm_eq_zero.mp (tendsto_nhds_unique tendsto_const_nhds norm)
    intro t ht
    rcases Finset.mem_insert.mp ht with rfl|ht
    · exact cp
    · exact zero t ht

theorem phases (s : Finset ℝ) (hs : ∀ t ∈ s, t ∈ Ico (0:ℝ) 1) (c : ℝ → ℂ)
    (hc : ∃ t ∈ s, c t ≠ 0) :
    ¬ Tendsto (fun n : ℤ => ∑ t ∈ s, c t * wave (-n) t) atTop (𝓝 0) := by
  obtain ⟨t,ht,ne⟩ := hc
  exact fun lim => ne (vanish s hs c lim t ht)

theorem indexed (s : Finset ℕ) (u : ℕ → ℝ) (hu : ∀ i ∈ s, u i ∈ Ico (0:ℝ) 1)
    (hin : Set.InjOn u ↑s) (c : ℕ → ℂ) (hc : ∃ i ∈ s, c i ≠ 0) :
    ¬ Tendsto (fun n : ℤ => ∑ i ∈ s, c i * wave (-n) (u i)) atTop (𝓝 0) := by
  classical
  let d := fun t => c (Function.invFunOn u (↑s : Set ℕ) t)
  have he (i) (hi : i ∈ s) : d (u i) = c i := congrArg c (hin.leftInvOn_invFunOn hi)
  have hs : ∀ t ∈ s.image u, t ∈ Ico (0:ℝ) 1 := by
    intro t ht
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp ht
    exact hu i hi
  obtain ⟨i,hi,hne⟩ := hc
  intro lim
  apply phases (s.image u) hs d ⟨u i,Finset.mem_image_of_mem u hi,by rwa [he i hi]⟩
  refine lim.congr fun n => ?_
  rw [Finset.sum_image hin]
  exact Finset.sum_congr rfl fun j hj => by rw [he j hj]

end Arche.Lessons.Astra.ClaimsDevAnaFourierSmoothSameWavesMoved1.Phases
