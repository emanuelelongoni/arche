import Mathlib

/-! A set described by the norm is connected in real dimension at least 2. -/

namespace Arche.Lessons.SeveralComplex.Shared
open Metric Set

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

lemma radial_connected (hd : 1 < Module.rank ℝ E) {J : Set ℝ} (hJ : IsConnected J)
    (pos : J ⊆ Ioi 0) : IsConnected {z : E | ‖z‖ ∈ J} := by
  have im : (fun p : ℝ × E => p.1 • p.2) '' (J ×ˢ sphere (0 : E) 1) = {z : E | ‖z‖ ∈ J} := by
    ext z
    constructor
    · rintro ⟨⟨r, x⟩, ⟨hr, hx⟩, rfl⟩
      have h : ‖x‖ = 1 := by simpa [mem_sphere] using hx
      have hp : 0 < r := pos hr
      simpa [norm_smul, abs_of_pos hp, h] using hr
    · intro hz
      have hp : 0 < ‖z‖ := pos hz
      refine ⟨(‖z‖, ‖z‖⁻¹ • z), ⟨hz, ?_⟩, smul_inv_smul₀ hp.ne' z⟩
      simp [norm_smul, inv_mul_cancel₀ hp.ne']
  rw [← im]
  exact (hJ.prod (isConnected_sphere hd (0 : E) zero_le_one)).image _
    (continuous_fst.smul continuous_snd).continuousOn

lemma rank_pi {n : ℕ} (hn : 1 ≤ n) : 1 < Module.rank ℝ (Fin n → ℂ) := by
  apply Module.one_lt_rank_of_one_lt_finrank
  rw [← Module.finrank_mul_finrank ℝ ℂ (Fin n → ℂ), Complex.finrank_real_complex]
  simp; omega

end Arche.Lessons.SeveralComplex.Shared
