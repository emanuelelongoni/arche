import Mathlib

namespace Arche.Lessons.Astra.ClaimsExchange1.Corner
open Filter Topology

/-- The thresholds for going down and across are independent. -/
def Joint (t : ℕ → ℕ → ℝ) (L : ℝ) :=
  ∀ ε > 0, ∃ M N, ∀ m ≥ M, ∀ n ≥ N, dist (t m n) L < ε

variable {t : ℕ → ℕ → ℝ} {r s : ℕ → ℝ} {L : ℝ}

lemma Joint.transpose (h : Joint t L) : Joint (Function.swap t) L := by
  intro ε hε
  obtain ⟨M,N,e⟩ := h ε hε
  exact ⟨N,M,fun n hn m hm => e m hm n hn⟩

lemma forward (rows : ∀ m, Tendsto (t m) atTop (𝓝 (r m)))
    (cols : TendstoUniformly t s atTop) : ∃ L, Joint t L := by
  have eq (ε : ℝ) (hε : 0 < ε) :
      ∃ M, ∀ m ≥ M, ∀ n, dist (s n) (t m n) < ε :=
    eventually_atTop.mp (Metric.tendstoUniformly_iff.mp cols ε hε)
  have c : CauchySeq r := by
    apply Metric.cauchySeq_iff.mpr
    intro ε hε
    obtain ⟨M,hM⟩ := eq (ε/3) (by positivity)
    refine ⟨M,fun m hm j hj => lt_of_le_of_lt ?_ (show ε/3 + ε/3 < ε by linarith)⟩
    apply le_of_tendsto ((rows m).dist (rows j))
    apply Eventually.of_forall
    intro n
    exact (dist_triangle _ (s n) _).trans
      (add_le_add ((dist_comm _ _).trans_le (hM m hm n).le) (hM j hj n).le)
  obtain ⟨L,hL⟩ := cauchySeq_tendsto_of_complete c
  refine ⟨L,fun ε hε => ?_⟩
  obtain ⟨M,hM⟩ := eq (ε/4) (by positivity)
  obtain ⟨K,hK⟩ := Metric.tendsto_atTop.mp hL (ε/4) (by positivity)
  let j := max M K
  obtain ⟨N,hN⟩ := Metric.tendsto_atTop.mp (rows j) (ε/4) (by positivity)
  refine ⟨M,N,fun m hm n hn => ?_⟩
  have a := hM m hm n
  rw [dist_comm] at a
  linarith [hM j (le_max_left _ _) n,hK j (le_max_right _ _),hN n hn,
    dist_triangle (t m n) (s n) L,dist_triangle (s n) (t j n) L,
    dist_triangle (t j n) (r j) L]

lemma backward (cols : ∀ n, Tendsto (fun m => t m n) atTop (𝓝 (s n)))
    (h : Joint t L) : TendstoUniformly t s atTop ∧ Tendsto s atTop (𝓝 L) := by
  have lim : Tendsto s atTop (𝓝 L) := by
    apply Metric.tendsto_atTop.mpr
    intro ε hε
    obtain ⟨M,N,hN⟩ := h (ε/2) (by positivity)
    refine ⟨N,fun n hn => lt_of_le_of_lt ?_ (half_lt_self hε)⟩
    apply le_of_tendsto ((cols n).dist (tendsto_const_nhds (x := L)))
    filter_upwards [eventually_ge_atTop M] with m hm using (hN m hm n hn).le
  refine ⟨Metric.tendstoUniformly_iff.mpr ?_,lim⟩
  intro ε hε
  obtain ⟨M,N,hN⟩ := h (ε/2) (by positivity)
  obtain ⟨K,hK⟩ := Metric.tendsto_atTop.mp lim (ε/2) (by positivity)
  have early : ∀ᶠ m in atTop, ∀ n ∈ Finset.range (max N K), dist (s n) (t m n) < ε := by
    apply (eventually_all_finset _).mpr
    intro n _
    simpa only [dist_comm (s n)] using Metric.tendsto_nhds.mp (cols n) ε hε
  filter_upwards [early,eventually_ge_atTop M] with m em hm
  intro n
  rcases lt_or_ge n (max N K) with hn|hn
  · exact em n (Finset.mem_range.mpr hn)
  · obtain ⟨hn,hk⟩ := max_le_iff.mp hn
    have b := hN m hm n hn
    rw [dist_comm] at b
    linarith [hK n hk,dist_triangle (s n) L (t m n)]

theorem certificate (t : ℕ → ℕ → ℝ) (r s : ℕ → ℝ)
    (rows : ∀ m, Tendsto (t m) atTop (𝓝 (r m)))
    (cols : ∀ n, Tendsto (fun m => t m n) atTop (𝓝 (s n))) :
    (TendstoUniformly t s atTop ↔ ∃ L, Joint t L) ∧
    (TendstoUniformly (Function.swap t) r atTop ↔ ∃ L, Joint t L) ∧
    (∀ L, Joint t L → Tendsto r atTop (𝓝 L) ∧ Tendsto s atTop (𝓝 L)) := by
  refine ⟨⟨forward rows,fun ⟨_,h⟩ => (backward cols h).1⟩,⟨?_,?_⟩,?_⟩
  · intro u
    obtain ⟨L,h⟩ := forward (t := Function.swap t) cols u
    exact ⟨L,h.transpose⟩
  · exact fun ⟨_,h⟩ => (backward (t := Function.swap t) rows h.transpose).1
  · exact fun _ h => ⟨(backward (t := Function.swap t) rows h.transpose).2,
      (backward cols h).2⟩

end Arche.Lessons.Astra.ClaimsExchange1.Corner
