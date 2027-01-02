import Arche.Lessons.Astra.ClaimsDevAnaContInjectiveMonotoneFirstArrivals3.Shared

namespace Arche.Lessons.Astra.ClaimsDevAnaContInjectiveMonotoneFirstArrivals3.Gaps
open Shared Set Filter Topology
variable {n : ℕ} (c : ℝ) (p r : Fin (n+1) → ℝ)

theorem atPost (hp : StrictMono p) (i : Fin (n+1)) :
    jump p r (p i) = r i := by
  simp [jump, hp.injective.eq_iff]

theorem finish (hp : StrictMono p) :
    stop c p r = T c p r (p (Fin.last n)) + jump p r (p (Fin.last n)) := by
  unfold stop T jump
  rw [add_assoc, ← Finset.sum_add_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rcases (hp.monotone (Fin.le_last i)).lt_or_eq with h|h
  · simp [h, h.ne]
  · simp [h]

theorem upper (hp : StrictMono p)
    (right : ∀ x, Tendsto (T c p r) (𝓝[>] x) (𝓝 (T c p r x + jump p r x)))
    {t : ℝ} (ht : t ≤ stop c p r) {x : ℝ} (hx : IsGreatest (places c p r t) x) :
    t ≤ T c p r x + jump p r x := by
  rcases hx.1.1.2.eq_or_lt with he|hl
  · rw [he]
    exact ht.trans_eq (finish c p r hp)
  · apply ge_of_tendsto (right x)
    filter_upwards [Ioc_mem_nhdsGT hl] with y hy
    by_contra! h
    exact hy.1.not_ge (hx.2 (show y ∈ places c p r t from
      ⟨⟨hx.1.1.1.trans hy.1.le, hy.2⟩, h.le⟩))

theorem exactTime (hc : 0 < c) (hp : StrictMono p)
    (right : ∀ x, Tendsto (T c p r) (𝓝[>] x) (𝓝 (T c p r x + jump p r x)))
    (expand : ∀ {x y : ℝ}, x ≤ y → c*(y-x) ≤ T c p r y - T c p r x)
    {t : ℝ} (ht : t ≤ stop c p r) {x : ℝ} (hx : IsGreatest (places c p r t) x) :
    T c p r x = t ↔ ∀ i, t ∉ Ioc (T c p r (p i)) (T c p r (p i) + r i) := by
  constructor
  · intro eq i hi
    have h : p i < x := by
      by_contra! he
      linarith [hi.1, expand he, mul_nonneg hc.le (sub_nonneg.mpr he)]
    have b : T c p r (p i) + jump p r (p i) - c*p i ≤ T c p r x - c*x := by
      apply le_of_tendsto ((right (p i)).sub
        ((tendsto_const_nhds (x := c)).mul
          (show Tendsto (fun u => u) (𝓝[>] (p i)) (𝓝 (p i)) from nhdsWithin_le_nhds)))
      filter_upwards [Ioc_mem_nhdsGT h] with y hy
      change T c p r y - c*y ≤ _
      linarith [expand hy.2]
    rw [atPost p r hp] at b
    linarith [hi.2, mul_lt_mul_of_pos_left h hc]
  · intro outside
    have b := upper c p r hp right ht hx
    by_contra ne
    have lt := lt_of_le_of_ne hx.1.2 ne
    by_cases h : ∃ i, p i = x
    · obtain ⟨i,rfl⟩ := h
      rw [atPost p r hp] at b
      exact outside i ⟨lt,b⟩
    · push Not at h
      simp [jump,h] at b
      exact lt.not_ge b

end Arche.Lessons.Astra.ClaimsDevAnaContInjectiveMonotoneFirstArrivals3.Gaps
