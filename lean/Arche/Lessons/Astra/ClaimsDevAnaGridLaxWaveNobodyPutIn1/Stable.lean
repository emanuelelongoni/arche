import Mathlib

namespace Arche.Lessons.Astra.ClaimsDevAnaGridLaxWaveNobodyPutIn1.Stable
open MeasureTheory Set Real
noncomputable section

open Filter Topology

def symbol (s : Finset ℤ) (a : ℤ → ℂ) (t : ℝ) :=
  ∑ m ∈ s, a m * Complex.exp (-Complex.I * m * t)

/-- Mean square stability in the equivalent form of ana.grid.waves-test (a):
each power has operator norm equal to the supremum over these modes. -/
def StableModes (T : ℝ) (h : ℝ → ℝ) (g : ℝ → ℂ) :=
  ∃ K : ℝ, ∀ᶠ k in 𝓝[>] (0:ℝ), ∀ n : ℕ, n*k ≤ T →
    ∀ j : ℤ, ‖g (j*h k)‖^n ≤ K

theorem certificate (s : Finset ℤ) (a : ℤ → ℂ) (T : ℝ) (ht : 0 < T)
    (h : ℝ → ℝ) (hp : ∀ k > 0, 0 < h k) (hz : Tendsto h (𝓝[>] 0) (𝓝 0)) :
    StableModes T h (symbol s a) ↔ ∀ t, ‖symbol s a t‖ ≤ 1 := by
  constructor
  · rintro ⟨K, b⟩ t
    let j (k : ℝ) := ⌊t / h k⌋
    have near : Tendsto (fun k => (j k : ℝ)*h k) (𝓝[>] 0) (𝓝 t) := by
      have lo := (tendsto_const_nhds (x := t)).sub hz
      rw [sub_zero] at lo
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' lo tendsto_const_nhds ?_ ?_
      · filter_upwards [self_mem_nhdsWithin] with k hk
        have u := (div_lt_iff₀ (hp k hk)).mp (Int.lt_floor_add_one (t/h k))
        unfold j
        linarith
      · filter_upwards [self_mem_nhdsWithin] with k hk
        exact (le_div_iff₀ (hp k hk)).mp (Int.floor_le _)
    have c : Continuous (symbol s a) := by unfold symbol; fun_prop
    by_contra! bad
    obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt K bad
    have small : ∀ᶠ k in 𝓝[>] (0:ℝ), (n:ℝ)*k < T :=
      (show Tendsto (fun k : ℝ => (n:ℝ)*k) (𝓝[>] 0) (𝓝 0) by
        simpa using (tendsto_id.mono_left (nhdsWithin_le_nhds : 𝓝[>] (0:ℝ) ≤ 𝓝 0)).const_mul (n:ℝ)).eventually (gt_mem_nhds ht)
    apply hn.not_ge
    apply le_of_tendsto (((c.tendsto t).comp near).norm.pow n)
    filter_upwards [b, small] with k bk sk
    exact bk n sk.le (j k)
  · intro b
    exact ⟨1, Eventually.of_forall fun k n _ j => pow_le_one₀ (norm_nonneg _) (b _)⟩

end
end Arche.Lessons.Astra.ClaimsDevAnaGridLaxWaveNobodyPutIn1.Stable
