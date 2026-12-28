import Mathlib

open Set Filter MeasureTheory

namespace Arche.Lessons.Astra.ClaimsDevAnaMeasureEgorovStayDry1.Fractions

/-- Excluding the null set of numbers with approximation exponent above two rules out unbounded denominators.
The countable exceptional set also discards all exact equalities. -/
lemma bound : ∀ᵐ x : ℝ, ∃ N : ℕ, ∀ q ≥ N, ∀ p : ℤ,
    ¬ |x - p / (q:ℝ)| < 1 / (q:ℝ)^3 := by
  let r := fun u : ℤ × ℕ => (u.1:ℝ) / u.2
  have a : ∀ᵐ x : ℝ, x ∉ range r := (countable_range r).ae_notMem _
  filter_upwards [ae_not_liouvilleWith,a] with x hx hr
  have e : ¬ ∃ᶠ q : ℕ in atTop, ∃ p : ℤ, |x - p / (q:ℝ)| < 1 / (q:ℝ)^3 := by
    intro h
    apply hx 3 (by norm_num)
    refine ⟨1,h.mono ?_⟩
    rintro q ⟨p,hp⟩
    refine ⟨p,fun e => hr ⟨(p,q),e.symm⟩,?_⟩
    simpa using hp
  simpa only [not_frequently,eventually_atTop,not_exists] using e

theorem certificate : ∀ᵐ x : ℝ,
    {u : ℤ × ℕ | 0 < u.2 ∧ |x - u.1 / (u.2:ℝ)| < 1 / (u.2:ℝ)^3}.Finite := by
  filter_upwards [bound] with x hx
  obtain ⟨N,hN⟩ := hx
  let B (q : ℕ) := Icc ⌊(x-1)*q⌋ ⌈(x+1)*q⌉ ×ˢ ({q} : Set ℕ)
  have fin : (⋃ q ∈ Iio N, B q).Finite :=
    (finite_Iio N).biUnion (fun q _ => (finite_Icc _ _).prod (finite_singleton _))
  refine fin.subset ?_
  rintro ⟨p,q⟩ ⟨hq,h⟩
  change 0 < q at hq
  change |x - p / (q:ℝ)| < 1 / (q:ℝ)^3 at h
  have lt : q < N := lt_of_not_ge (fun hn => hN q hn p h)
  refine mem_biUnion lt ?_
  have q1 : (1:ℝ) ≤ q := by exact_mod_cast hq
  have qp : (0:ℝ) < q := by positivity
  have e := abs_lt.mp (h.trans_le (one_div_le_one_div_of_le zero_lt_one
    (one_le_pow₀ q1 (n := 3)) |>.trans_eq (show (1:ℝ)/1 = 1 by norm_num)))
  have a := (lt_div_iff₀ qp).mp (show x-1 < p / (q:ℝ) by linarith)
  have b := (div_lt_iff₀ qp).mp (show p / (q:ℝ) < x+1 by linarith)
  exact ⟨⟨Int.floor_le_floor a.le |>.trans (by simp), by
    simpa using Int.ceil_le_ceil b.le⟩,rfl⟩

end Arche.Lessons.Astra.ClaimsDevAnaMeasureEgorovStayDry1.Fractions
