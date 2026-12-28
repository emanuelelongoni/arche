import Mathlib

namespace Arche.Lessons.Astra.ClaimsIrrational1.Polygon

open Real Finset

variable {E : Type*} [AddCommGroup E] [Module ℝ E]
    {ι : Type*} [Fintype ι] {e : ι → E}

lemma rational_ratio (he : LinearIndependent ℝ e)
    (x : E) (hx : x ≠ 0) (t : ℝ) (h : x ∈ Submodule.span ℤ (Set.range e))
    (ht : (2*t) • x ∈ Submodule.span ℤ (Set.range e)) :
    ∃ q : ℚ, t = q := by
  obtain ⟨a, ha⟩ := (Submodule.mem_span_range_iff_exists_fun ℤ).mp h
  obtain ⟨b, hb⟩ := (Submodule.mem_span_range_iff_exists_fun ℤ).mp ht
  have nz : ∃ i, a i ≠ 0 := by
    by_contra! no
    exact hx (by simpa [no] using ha.symm)
  obtain ⟨i, hi⟩ := nz
  have hlin : ∑ j, (2*t*(a j : ℝ) - (b j : ℝ)) • e j = 0 := by
    simp only [sub_smul, ← smul_smul, Int.cast_smul_eq_zsmul, sum_sub_distrib, ← smul_sum]
    rw [ha, hb, smul_smul, sub_self]
  have coeff := Fintype.linearIndependent_iff.mp he _ hlin i
  refine ⟨(b i : ℚ) / (2 * a i), ?_⟩
  have hn : (a i : ℝ) ≠ 0 := by exact_mod_cast hi
  push_cast
  rw [eq_div_iff (mul_ne_zero two_ne_zero hn)]
  linarith

lemma angle_case {n : ℕ} (hn : 3 ≤ n) (q : ∃ r : ℚ, cos (2*π/n) = r) :
    n = 3 ∨ n = 4 ∨ n = 6 := by
  have hn' : (3:ℚ) ≤ n := by exact_mod_cast hn
  have p : (0:ℚ) < n := by linarith
  have b : (2/(n:ℚ)) ∈ Set.Icc (0:ℚ) 1 :=
    ⟨by positivity, (div_le_iff₀ p).mpr (by linarith)⟩
  have e : ((2/(n:ℚ) : ℚ) : ℝ)*π = 2*π/n := by push_cast; ring
  have eq := niven_angle_div_pi_eq (r := 2/(n:ℚ)) (by rw [e]; exact q) b
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, div_eq_iff p.ne'] at eq
  have h : (n:ℚ) = 3 ∨ (n:ℚ) = 4 ∨ (n:ℚ) = 6 := by rcases eq with h|h|h|h|h <;> grind
  exact_mod_cast h

/-- A standard parametrization of a regular polygon uses perpendicular equal-length
    radius vectors u and v. In fact their affine images work as well. -/
noncomputable def point (c u v : E) (θ : ℝ) (i : ℕ) :=
  c + cos (i * θ) • u + sin (i * θ) • v

lemma pair (c u v : E) (θ : ℝ) (i : ℕ) :
    point c u v θ (i+2) + point c u v θ i =
      (2:ℝ) • c + (2*cos θ) • (point c u v θ (i+1) - c) := by
  have hc : cos (((i+2:ℕ):ℝ)*θ) + cos (i*θ) = 2*cos θ*cos (((i+1:ℕ):ℝ)*θ) := by
    push_cast
    rw [show ((i:ℝ)+2)*θ = (i*θ+θ)+θ by ring, show ((i:ℝ)+1)*θ = i*θ+θ by ring]
    rw [cos_add (i*θ+θ), cos_add, sin_add]
    linear_combination -cos (i*θ) * Real.sin_sq_add_cos_sq θ
  have hs : sin (((i+2:ℕ):ℝ)*θ) + sin (i*θ) = 2*cos θ*sin (((i+1:ℕ):ℝ)*θ) := by
    push_cast
    rw [show ((i:ℝ)+2)*θ = (i*θ+θ)+θ by ring, show ((i:ℝ)+1)*θ = i*θ+θ by ring]
    rw [sin_add (i*θ+θ), cos_add, sin_add]
    linear_combination -sin (i*θ) * Real.sin_sq_add_cos_sq θ
  unfold point
  rw [show cos (((i+2:ℕ):ℝ)*θ) = _ from eq_sub_of_add_eq hc,
    show sin (((i+2:ℕ):ℝ)*θ) = _ from eq_sub_of_add_eq hs]
  module

theorem certificate (n : ℕ) (hn : 3 ≤ n) (he : LinearIndependent ℝ e)
    (origin c u v : E)
    (distinct : Set.InjOn (point c u v (2*π/n)) (Set.Iio n))
    (h : ∀ i < n, point c u v (2*π/n) i - origin ∈ Submodule.span ℤ (Set.range e)) :
    n = 3 ∨ n = 4 ∨ n = 6 := by
  by_cases h3 : n = 3
  · exact Or.inl h3
  let θ := 2*π/n
  let P := point c u v θ
  let L := Submodule.span ℤ (Set.range e)
  have dif (i j : ℕ) (hi : i < n) (hj : j < n) : P i - P j ∈ L := by
    simpa only [sub_sub_sub_cancel_right] using L.sub_mem (h i hi) (h j hj)
  apply angle_case hn
  apply rational_ratio he (P 2 - P 1) (sub_ne_zero.mpr (fun eq =>
    (by decide : (2:ℕ) ≠ 1) (distinct (show 2 < n by omega) (show 1 < n by omega) eq)))
    _ (dif 2 1 (by omega) (by omega))
  have eq : (2*cos θ) • (P 2 - P 1) = (P 3 - P 2) + (P 1 - P 0) := by
    have p1 : P 3 + P 1 = (2:ℝ) • c + (2*cos θ) • (P 2 - c) := pair c u v θ 1
    have p0 : P 2 + P 0 = (2:ℝ) • c + (2*cos θ) • (P 1 - c) := pair c u v θ 0
    calc
      _ = ((2:ℝ) • c + (2*cos θ) • (P 2 - c)) -
          ((2:ℝ) • c + (2*cos θ) • (P 1 - c)) := by module
      _ = _ := by rw [← p1, ← p0]; abel
  rw [eq]
  exact L.add_mem (dif 3 2 (by omega) (by omega)) (dif 1 0 (by omega) (by omega))

end Arche.Lessons.Astra.ClaimsIrrational1.Polygon
