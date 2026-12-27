import Mathlib

namespace Arche.Lessons.Astra.ClaimsDevAnaLineEquivalentFormsSixPromises1.Thirds
open Filter Set Topology

noncomputable def seq (n : ℕ) : ℝ :=
  if Odd n then 1/3 + 1/(3*(n:ℝ)) else 2/3 - 1/(3*(n:ℝ))

private lemma not_third (m a k : ℕ) (hk : ¬ 3 ∣ k) :
    (a:ℝ) / 2^m ≠ (k:ℝ) / 3 := by
  intro eq
  have h : a * 3 = k * 2^m := by
    exact_mod_cast (div_eq_div_iff (by positivity) (by norm_num)).mp eq
  have pr : Nat.Prime 3 := by decide
  have d : 3 ∣ k * 2^m := h ▸ dvd_mul_left 3 a
  exact absurd (pr.dvd_of_dvd_pow ((pr.dvd_mul.mp d).resolve_left hk)) (by decide)

theorem thirds (u v : ℝ)
    (dy : ∃ m a b : ℕ, u = a / (2:ℝ)^m ∧ v = b / (2:ℝ)^m) :
    (∃ᶠ n : ℕ in atTop, seq n ∈ Icc u v) ↔ (1/3:ℝ) ∈ Icc u v ∨ (2/3:ℝ) ∈ Icc u v := by
  have h0 : Tendsto (fun n : ℕ => 1 / (3*(n:ℝ))) atTop (𝓝 0) := by
    simpa [div_mul_eq_div_div, div_eq_mul_inv, mul_comm] using tendsto_one_div_atTop_nhds_zero_nat.const_mul (1/3:ℝ)
  have h1 : Tendsto (fun n : ℕ => 1/3 + 1 / (3*(n:ℝ))) atTop (𝓝 (1/3:ℝ)) := by
    simpa using h0.const_add (1/3:ℝ)
  have h2 : Tendsto (fun n : ℕ => 2/3 - 1 / (3*(n:ℝ))) atTop (𝓝 (2/3:ℝ)) := by
    simpa using h0.const_sub (2/3:ℝ)
  constructor
  · contrapose!
    rintro ⟨ha,hb⟩
    have e1 := h1.eventually (isClosed_Icc.isOpen_compl.eventually_mem ha)
    have e2 := h2.eventually (isClosed_Icc.isOpen_compl.eventually_mem hb)
    filter_upwards [e1,e2] with n hn hm
    unfold seq
    split <;> assumption
  obtain ⟨m,a,b,ua,vb⟩ := dy
  have interior (k : ℕ) (hk : ¬ 3 ∣ k) (h : (k:ℝ)/3 ∈ Icc u v) :
      (k:ℝ)/3 ∈ Ioo u v := by
    exact ⟨h.1.lt_of_ne (ua ▸ not_third m a k hk), h.2.lt_of_ne (vb ▸ not_third m b k hk).symm⟩
  rw [frequently_atTop]
  rintro (ha|hb) N
  · have hi : (1/3:ℝ) ∈ Ioo u v := by simpa using interior 1 (by decide) (by simpa using ha)
    obtain ⟨M,hM⟩ := eventually_atTop.1 (h1.eventually (Icc_mem_nhds hi.1 hi.2))
    refine ⟨2*(N+M)+1, by omega, ?_⟩
    rw [seq, ite_eq_left (show Odd (2*(N+M)+1) from ⟨N+M,rfl⟩)]
    exact hM _ (by omega)
  · have hi : (2/3:ℝ) ∈ Ioo u v := by simpa using interior 2 (by decide) (by simpa using hb)
    obtain ⟨M,hM⟩ := eventually_atTop.1 (h2.eventually (Icc_mem_nhds hi.1 hi.2))
    refine ⟨2*(N+M), by omega, ?_⟩
    rw [seq, ite_eq_right (show ¬ Odd (2*(N+M)) by rintro ⟨k,hk⟩; omega)]
    exact hM _ (by omega)

end Arche.Lessons.Astra.ClaimsDevAnaLineEquivalentFormsSixPromises1.Thirds
