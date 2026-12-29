import Mathlib

namespace Arche.Lessons.Astra.AnaGridComputation1.Lax
open Set Filter Topology
noncomputable section

variable {𝕜 X : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup X]
  [NormedSpace 𝕜 X] [CompleteSpace X]

def Stable (S : ℝ → X →L[𝕜] X) (T : ℝ) :=
  ∃ K : ℝ, ∃ δ : ℝ, 0 < δ ∧ ∀ k ∈ Ioc (0:ℝ) δ, ∀ n : ℕ, n*k ≤ T → ‖S k ^ n‖ ≤ K

def Converges (S E : ℝ → X →L[𝕜] X) (T : ℝ) (x : X) :=
  ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ k ∈ Ioc (0:ℝ) δ, ∀ n : ℕ, n*k ≤ T →
    ‖(S k ^ n) x - E (n*k) x‖ < ε

-- The necessary direction does not require consistency.
lemma failure (S E : ℝ → X →L[𝕜] X) (T : ℝ)
    (he : ∀ x, ContinuousOn (fun t => E t x) (Icc 0 T)) (hs : ¬ Stable S T) :
    ∃ x, ¬ Converges S E T x := by
  unfold Stable at hs
  push Not at hs
  have h (i : ℕ) := hs (i : ℝ) (1/(i+1)) (by positivity)
  choose k hk n hn hg using h
  let A (i : ℕ) := S (k i) ^ n i
  by_contra! hc
  have hb (x : X) : ∃ C, ∀ i, ‖A i x‖ ≤ C := by
    obtain ⟨M,hM⟩ := isCompact_Icc.bddAbove_image (he x).norm
    obtain ⟨δ,hδ,hx⟩ := hc x 1 zero_lt_one
    have ht : ∀ᶠ i : ℕ in atTop, 1/((i:ℝ)+1) < δ :=
      tendsto_one_div_add_atTop_nhds_zero_nat.eventually (gt_mem_nhds hδ)
    have ht' : ∀ᶠ i in atTop, ‖A i x‖ ≤ 1+M := by
      filter_upwards [ht] with i hi
      have h1 := hx (k i) ⟨(hk i).1, (hk i).2.trans hi.le⟩ (n i) (hn i)
      have h2 : ‖E (n i * k i) x‖ ≤ M := hM ⟨_,⟨mul_nonneg (Nat.cast_nonneg _) (hk i).1.le, hn i⟩,rfl⟩
      exact (norm_le_norm_sub_add _ _).trans (add_le_add h1.le h2)
    obtain ⟨C,hC⟩ := (isBoundedUnder_of_eventually_le ht').bddAbove_range
    exact ⟨C,fun i => hC (mem_range_self i)⟩
  obtain ⟨C,hC⟩ := banach_steinhaus (g := A) hb
  obtain ⟨i,hi⟩ := exists_nat_gt C
  exact hi.not_ge ((hg i).le.trans (hC i))

-- Families can be extended arbitrarily outside their given time intervals.
-- These are the uniform epsilon-delta versions of the limits in ana.grid.scheme.
def Consistent (S E : ℝ → X →L[𝕜] X) (T : ℝ) :=
  ∃ D : Set X, Dense D ∧ ∀ x ∈ D, ∀ ε : ℝ, 0 < ε →
    ∃ δ : ℝ, 0 < δ ∧ ∀ k ∈ Ioc (0:ℝ) δ, ∀ t ∈ Icc 0 (T-k),
      ‖S k (E t x) - E k (E t x)‖ ≤ k*ε

variable (S E : ℝ → X →L[𝕜] X) (T : ℝ)

def Law : Prop :=
  E 0 = 1 ∧ (∀ s t, 0 ≤ s → 0 ≤ t → s+t ≤ T → E (s+t) = E s * E t) ∧
    ∀ x, ContinuousOn (fun t => E t x) (Icc 0 T)

lemma bounded (he : Law E T) : ∃ M : ℝ, 0 < M ∧ ∀ t ∈ Icc 0 T, ‖E t‖ ≤ M := by
  have hb (x : X) : ∃ C, ∀ t : Icc 0 T, ‖E t x‖ ≤ C := by
    obtain ⟨M,hM⟩ := isCompact_Icc.bddAbove_image (he.2.2 x).norm
    exact ⟨M, fun t => hM ⟨t,t.property,rfl⟩⟩
  obtain ⟨C,hC⟩ := banach_steinhaus (g := fun t : Icc 0 T => E t) hb
  exact ⟨max 1 C, lt_max_of_lt_left zero_lt_one,
    fun t ht => (hC ⟨t,ht⟩).trans (le_max_right _ _)⟩

omit [CompleteSpace X] in
lemma propagate (he : Law E T) (x : X) {k K ε : ℝ} (hk : 0 < k)
    (hK : 0 < K) (hε : 0 < ε)
    (hs : ∀ n : ℕ, n*k ≤ T → ‖S k ^ n‖ ≤ K)
    (hx : ∀ t ∈ Icc 0 (T-k), ‖S k (E t x) - E k (E t x)‖ ≤ k*ε)
    (n : ℕ) (hn : n*k ≤ T) : ‖(S k ^ n) x - E (n*k) x‖ ≤ T*K*ε := by
  let F (j : ℕ) := (S k ^ (n-j)) (E (j*k) x)
  have ht : (S k ^ n) x - E (n*k) x = ∑ j ∈ Finset.range n, (F j - F (j+1)) := by
    rw [Finset.sum_range_sub']
    simp [F, he.1]
  have hj (j : ℕ) (h : j ∈ Finset.range n) : ‖F j - F (j+1)‖ ≤ K*(k*ε) := by
    have hlt := Finset.mem_range.mp h
    have hle (m : ℕ) (hm : m ≤ n) : (m:ℝ)*k ≤ T :=
      (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hm) hk.le).trans hn
    have htk : ((j+1 : ℕ):ℝ)*k = k + j*k := by push_cast; ring
    have hjk := hle (j+1) hlt
    rw [htk] at hjk
    have hj0 := mul_nonneg (Nat.cast_nonneg (α := ℝ) j) hk.le
    have eq : F j - F (j+1) =
        (S k ^ (n-(j+1))) (S k (E (j*k) x) - E k (E (j*k) x)) := by
      unfold F
      rw [htk, he.2.1 k _ hk.le hj0 hjk, show n-j = n-(j+1)+1 by omega,
        pow_succ, map_sub]
      rfl
    rw [eq]
    exact ((S k ^ (n-(j+1))).le_opNorm _).trans (mul_le_mul
      (hs _ (hle _ (Nat.sub_le _ _))) (hx _ ⟨hj0, by linarith⟩)
      (norm_nonneg _) hK.le)
  rw [ht]
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum hj).trans ?_)
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  calc
    _ = n*k*K*ε := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hn hK.le) hε.le

lemma sufficient (hT : 0 < T) (he : Law E T) (hc : Consistent S E T)
    (hs : Stable S T) (x : X) : Converges S E T x := by
  obtain ⟨M,hM,hE⟩ := bounded E T he
  obtain ⟨C,δ,hδ,hS⟩ := hs
  let K := max 1 C
  have hK : 0 < K := lt_max_of_lt_left zero_lt_one
  obtain ⟨D,hD,hc⟩ := hc
  intro ε hε
  let η := ε / (K+M+1)
  have hη : 0 < η := by unfold η; positivity
  obtain ⟨y,hy,hxy⟩ := Metric.mem_closure_iff.mp (hD x) η hη
  rw [dist_eq_norm] at hxy
  obtain ⟨d,hd,hd'⟩ := hc y hy (η/(T*K)) (by positivity)
  refine ⟨min δ d,lt_min hδ hd,?_⟩
  intro k hk n hn
  have hs' (m : ℕ) (hm : m*k ≤ T) : ‖S k ^ m‖ ≤ K :=
    (hS k ⟨hk.1, hk.2.trans (min_le_left _ _)⟩ m hm).trans (le_max_right _ _)
  have hgood := propagate S E T he y hk.1 hK (by positivity : 0 < η/(T*K))
    hs' (hd' k ⟨hk.1,hk.2.trans (min_le_right _ _)⟩) n hn
  rw [mul_div_cancel₀ _ (by positivity : T*K ≠ 0)] at hgood
  have hm := hE (n*k) ⟨mul_nonneg (Nat.cast_nonneg _) hk.1.le, hn⟩
  have hleft := ((S k ^ n).le_opNorm (x-y)).trans_lt
    (mul_lt_mul_of_le_of_lt_of_nonneg_of_pos (hs' n hn) hxy (norm_nonneg _) hK)
  have hright := ((E (n*k)).le_opNorm (x-y)).trans_lt
    (mul_lt_mul_of_le_of_lt_of_nonneg_of_pos hm hxy (norm_nonneg _) hM)
  have eq : (S k ^ n) x - E (n*k) x =
      (S k ^ n) (x-y) + ((S k ^ n) y - E (n*k) y) - E (n*k) (x-y) := by
    simp only [map_sub]
    abel
  rw [eq]
  refine (norm_sub_le _ _).trans_lt ?_
  refine (add_lt_add_of_le_of_lt (norm_add_le _ _) hright).trans_le ?_
  have hu : (K+M+1)*η = ε := mul_div_cancel₀ _ (by positivity)
  linarith

theorem certificate (hT : 0 < T) (he : Law E T) :
    (Consistent S E T → ((∀ x, Converges S E T x) ↔ Stable S T)) ∧
    ((∀ x, Converges S E T x) → Stable S T) := by
  have necessary (h : ∀ x, Converges S E T x) : Stable S T := by
    by_contra hs
    obtain ⟨x,hx⟩ := failure S E T he.2.2 hs
    exact hx (h x)
  exact ⟨fun hc => ⟨necessary, sufficient S E T hT he hc⟩, necessary⟩

end
end Arche.Lessons.Astra.AnaGridComputation1.Lax
