import Arche.Lessons.Astra.AnaGridComputation1.Aliasing

namespace Arche.Lessons.Astra.AnaGridComputation2.Tail
open Arche.Lessons.Astra.AnaGridComputation1.Aliasing
open scoped Real
noncomputable section

/-- At most one low frequency receives a given alias. -/
private lemma one {n : ℕ} {a b i : ℤ} (ha : a ∈ band n) (hb : b ∈ band n)
    (u : (N n:ℤ) ∣ i - a) (v : (N n:ℤ) ∣ i - b) : a = b := by
  have h : (N n:ℤ) ∣ a - b := by
    rw [show a - b = (i - b) - (i - a) by ring]
    exact dvd_sub v u
  apply sub_eq_zero.mp
  apply Int.eq_zero_of_dvd_of_natAbs_lt_natAbs h
  simp only [band, Finset.mem_Icc, N] at *
  omega

private def extra (n : ℕ) (f : ℝ → ℂ) (j i : ℤ) :=
  if i ≠ j ∧ (N n:ℤ) ∣ i-j then coeff f i else 0

/-- Remove the central term of the alias series, and index the rest by the
original frequencies so that distinct rows have disjoint support. -/
private lemma row (n : ℕ) {f : ℝ → ℂ} (h : expansion f) (j : ℤ) :
    HasSum (extra n f j) (gamma n f j - coeff f j) := by
  let g (m : ℤ) := j + m * N n
  have hn : (N n:ℤ) ≠ 0 := by exact_mod_cast (npos n).ne'
  have inj : Function.Injective g := fun a b e => mul_right_cancel₀ hn (add_left_cancel e)
  have zero : ∀ i ∉ Set.range g, extra n f j i = 0 := by
    intro i hi
    unfold extra
    apply ite_eq_right
    rintro ⟨_,m,e⟩
    exact hi ⟨m, by unfold g; linarith⟩
  apply (inj.hasSum_iff zero).mp
  refine ((aliases n h j).sub (hasSum_ite_eq (0:ℤ) (coeff f j))).congr_fun ?_
  intro m
  by_cases hm : m = 0
  · simp [extra, g, hm]
  simp [extra, g, hm, (npos n).ne']

theorem bound (n : ℕ) (f : ℝ → ℂ) (hf : Continuous f) (hp : Function.Periodic f (2*π))
    (hc : Summable (fun j => ‖coeff f j‖)) (w : ℤ → ℂ) (hw : ∀ j, ‖w j‖ ≤ 1) :
    ‖(∑' j, coeff f j * w j) - ∑ j ∈ band n, gamma n f j * w j‖ ≤
      2 * ∑' j : ℤ, if (n:ℤ) < |j| then ‖coeff f j‖ else 0 := by
  let t (i : ℤ) := if (n:ℤ) < |i| then ‖coeff f i‖ else 0
  have ht : Summable t := by
    apply Summable.of_nonneg_of_le _ _ hc
    · intro i; unfold t; split <;> simp
    · intro i; unfold t; split <;> simp
  have small (i j : ℤ) : ‖coeff f i * w j‖ ≤ ‖coeff f i‖ := by
    rw [norm_mul]
    exact mul_le_of_le_one_right (norm_nonneg _) (hw j)
  let a (i : ℤ) := coeff f i * w i
  have sa : Summable a := Summable.of_norm_bounded hc (fun i => small i i)
  have low : HasSum (fun i => if i ∈ band n then a i else 0) (∑ i ∈ band n, a i) := by
    convert hasSum_sum_of_ne_finset_zero (s := band n) (f := fun i =>
      if i ∈ band n then a i else 0) (fun i hi => by simp [hi]) using 1
    exact Finset.sum_congr rfl fun i hi => by simp [hi]
    infer_instance
  rw [two_mul]
  apply le_trans (norm_sub_le_norm_sub_add_norm_sub _ (∑ i ∈ band n, a i) _)
  apply add_le_add
  · apply (sa.hasSum.sub low).norm_le_of_bounded ht.hasSum
    intro i
    have mem : i ∈ band n ↔ |i| ≤ (n:ℤ) := Finset.mem_Icc.trans abs_le.symm
    by_cases h : (n:ℤ) < |i|
    · simpa [a, t, mem, h, h.not_ge] using small i i
    simp [t, mem, h, le_of_not_gt h]
  · rw [norm_sub_rev, ← Finset.sum_sub_distrib]
    have rows := hasSum_sum (s := band n) (fun j _ =>
      ((row n (series f hf hp hc) j).mul_right (w j)))
    simp only [sub_mul] at rows
    apply rows.norm_le_of_bounded ht.hasSum
    intro i
    by_cases h : ∃ j ∈ band n, (N n:ℤ) ∣ i-j
    · obtain ⟨j,hj,hij⟩ := h
      rw [Finset.sum_eq_single_of_mem j hj]
      · by_cases eq : i = j
        · simp [extra, eq, t]; split <;> simp
        have big : (n:ℤ) < |i| := by
          by_contra! hle
          exact eq (one (Finset.mem_Icc.mpr (abs_le.mp hle)) hj (by simp) hij)
        simpa [extra, hij, eq, t, big] using small i j
      · intro k hk hkj
        have miss : ¬ (N n:ℤ) ∣ i-k := fun e => hkj (one hk hj e hij)
        simp [extra, miss]
    · push Not at h
      rw [Finset.sum_eq_zero (fun j hj => by simp [extra, h j hj])]
      simp [t]; split <;> simp

end
end Arche.Lessons.Astra.AnaGridComputation2.Tail
