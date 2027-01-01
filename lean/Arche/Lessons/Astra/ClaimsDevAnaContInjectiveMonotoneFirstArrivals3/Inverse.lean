import Arche.Lessons.Astra.ClaimsDevAnaContInjectiveMonotoneFirstArrivals3.Shared

namespace Arche.Lessons.Astra.ClaimsDevAnaContInjectiveMonotoneFirstArrivals3.Inverse
open Shared Set Filter Topology

variable {n : ℕ} {c : ℝ} {p r : Fin (n+1) → ℝ}

lemma expand (hr : ∀ i, 0 ≤ r i) {x y : ℝ} (h : x ≤ y) :
    c * (y - x) ≤ T c p r y - T c p r x := by
  have he : (∑ i, if p i < x then r i else 0) ≤ ∑ i, if p i < y then r i else 0 := by
    apply Finset.sum_le_sum
    intro i _
    split_ifs with h₁ h₂ h₂
    · exact le_rfl
    · exact (h₂ (h₁.trans_le h)).elim
    · exact hr i
    · exact le_rfl
  unfold T
  linarith

lemma strict (hc : 0 < c) (hr : ∀ i, 0 ≤ r i) : StrictMono (T c p r) := by
  intro x y h
  exact sub_pos.mp ((mul_pos hc (sub_pos.mpr h)).trans_le (expand hr h.le))

lemma undo (hc : 0 < c) (hr : ∀ i, 0 ≤ r i) {x : ℝ} (hx : x ∈ Icc 0 (p (Fin.last n))) :
    s c p r (T c p r x) = x := by
  have hx' : x ∈ places c p r (T c p r x) := ⟨hx, le_rfl⟩
  exact le_antisymm (csSup_le ⟨x, hx'⟩ fun _ hy =>
    (strict hc hr).le_iff_le.mp hy.2) (le_csSup ⟨_, fun _ h => h.1.2⟩ hx')

variable (hc : 0 < c) (hp : StrictMono p) (hz : p 0 = 0) (hr : ∀ i, 0 ≤ r i)
    (left : ∀ x, Tendsto (T c p r) (𝓝[<] x) (𝓝 (T c p r x)))
include hc hp hz hr left

/-- Left continuity ensures that the supremum is attained, even at a rest. -/
lemma greatest {t : ℝ} (ht : 0 ≤ t) : IsGreatest (places c p r t) (s c p r t) := by
  have hp0 (i) : 0 ≤ p i := hz.ge.trans (hp.monotone (Fin.zero_le i))
  have h0 : (0 : ℝ) ∈ places c p r t := by
    refine ⟨⟨le_rfl, hp0 _⟩, ?_⟩
    simpa [T, fun i => (hp0 i).not_gt] using ht
  have hb : ∀ ⦃x⦄, x ∈ places c p r t → x ≤ p (Fin.last n) := fun _ h => h.1.2
  have hu : ∀ ⦃x⦄, x ∈ places c p r t → x ≤ s c p r t :=
    fun _ h => le_csSup ⟨_, hb⟩ h
  refine ⟨⟨⟨hu h0, csSup_le ⟨_, h0⟩ hb⟩, ?_⟩, hu⟩
  apply le_of_tendsto (left _)
  filter_upwards [self_mem_nhdsWithin] with x hx
  obtain ⟨y, hy, hxy⟩ := exists_lt_of_lt_csSup ⟨_, h0⟩ (show x < s c p r t from hx)
  exact ((strict hc hr) hxy).le.trans hy.2

private lemma speed {t u : ℝ} (ht : 0 ≤ t) (h : t ≤ u) :
    0 ≤ s c p r u - s c p r t ∧ c * (s c p r u - s c p r t) ≤ u - t := by
  have h₁ := greatest hc hp hz hr left ht
  have h₂ := greatest hc hp hz hr left (ht.trans h)
  refine ⟨sub_nonneg.mpr (h₂.2 ⟨h₁.1.1, h₁.1.2.trans h⟩), ?_⟩
  by_contra! hfast
  let y := s c p r u - (u - t) / c
  have hy : s c p r t < y := by
    exact lt_sub_comm.mpr ((div_lt_iff₀' hc).mpr hfast)
  have hy' : y ≤ s c p r u := sub_le_self _ (div_nonneg (sub_nonneg.mpr h) hc.le)
  apply hy.not_ge
  apply h₁.2
  refine ⟨⟨h₁.1.1.1.trans hy.le, hy'.trans h₂.1.1.2⟩, ?_⟩
  have he := expand (p := p) (c := c) hr hy'
  rw [show s c p r u - y = (u - t) / c by unfold y; ring, mul_div_cancel₀ _ hc.ne'] at he
  linarith [h₂.1.2]

lemma cont_s : ContinuousOn (s c p r) (Ici 0) := by
  intro t ht
  apply Metric.continuousWithinAt_iff.mpr
  intro ε hε
  refine ⟨c * ε, mul_pos hc hε, ?_⟩
  intro u hu h
  rw [Real.dist_eq] at h ⊢
  apply lt_of_mul_lt_mul_left _ hc.le
  rcases le_total t u with htu | hut
  · have hs := speed hc hp hz hr left ht htu
    rw [abs_of_nonneg hs.1]
    exact hs.2.trans_lt ((le_abs_self _).trans_lt h)
  · have hs := speed hc hp hz hr left hu hut
    rw [abs_sub_comm, abs_of_nonneg hs.1]
    exact hs.2.trans_lt ((le_abs_self _).trans_lt (by rwa [abs_sub_comm]))

end Arche.Lessons.Astra.ClaimsDevAnaContInjectiveMonotoneFirstArrivals3.Inverse
