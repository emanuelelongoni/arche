import Arche.Lessons.Astra.TopSurgeryFourDimensions1.Shared

namespace Arche.Lessons.Astra.TopSurgeryFourDimensions1.Rims
noncomputable section

open Set Metric Filter Function Module
open scoped ContDiff Topology Manifold
open Arche.Lessons.Astra.TopSurgeryFourDimensions1 Arche.Lessons.Astra.TopSurgeryFourDimensions1.Shared
variable {n : ℕ}

variable (i : Rim n) (q : Plane)

@[simp] lemma axes_pos : 0 < (axes i).1 ∧ 0 < (axes i).2 := by
  cases i <;> simp [axes]
  positivity

lemma sign_ne : sign i ≠ 0 := by cases i <;> norm_num [sign]
lemma radii : 0 < rimRad i ∧ 0 < coreRad i ∧ 0 < gap i (coreRad i) (rimRad i) := by
  cases i <;> norm_num [rimRad,coreRad,gap,sign]
lemma gap_zero {r t : ℝ} : gap i r t = 0 ↔ r = t := by simp [gap,sign_ne,sub_eq_zero]
lemma add_gap (a b c : ℝ) : gap i a b + gap i b c = gap i a c := by unfold gap; ring

@[fun_prop] lemma coords_smooth : ContDiff ℝ ∞ (coords i) := by unfold coords; fun_prop
@[fun_prop] lemma coords_cont : Continuous (coords i) := (coords_smooth i).continuous
@[fun_prop] lemma point_cont : Continuous (point i) := by unfold point; fun_prop
@[fun_prop] lemma rho_cont : Continuous (rho i) := (coords_cont i).norm
@[fun_prop] lemma flat_cont : Continuous (flat i) := by unfold flat gap; fun_prop
@[fun_prop] lemma core_cont : Continuous (coreGap i) := by unfold coreGap gap; fun_prop
@[fun_prop] lemma quartic_smooth : ContDiff ℝ ∞ (quartic i) := by
  unfold quartic fourth gap
  fun_prop
@[fun_prop] lemma quartic_cont : Continuous (quartic i) := (quartic_smooth i).continuous

@[simp] lemma point_coords : point i (coords i q) = q := by
  have ⟨h,k⟩ := axes_pos i
  ext <;> simp [point,coords,mul_div_cancel₀ _ h.ne',mul_div_cancel₀ _ k.ne']
@[simp] lemma coords_point (z : Plane) : coords i (point i z) = z := by
  have ⟨h,k⟩ := axes_pos i
  ext <;> simp [point,coords,h.ne',k.ne']

lemma rho_none :
    rho (none : Rim n) q = max (|q.1-(n:ℝ)/2|/((n:ℝ)/2+1)) (|q.2-1/2|/(3/2)) := by
  simp [rho,coords,Prod.norm_def,Real.norm_eq_abs,Shared.center,axes,
    abs_of_pos (show (0:ℝ)<(n:ℝ)/2+1 by positivity)]

lemma rho_some (j : Fin n) :
    rho (some j) q = max |q.1-((j.val:ℝ)+1/2)| |q.2-1/2| := by
  simp [rho,coords,Prod.norm_def,Real.norm_eq_abs,Shared.center,axes]

lemma core_out {r : ℝ} (_p : 0 < r) :
    rho (none : Rim n) q ≤ r ↔
      |q.1-(n:ℝ)/2| ≤ r*((n:ℝ)/2+1) ∧ |q.2-1/2| ≤ r*(3/2) := by
  rw [rho_none,max_le_iff,div_le_iff₀ (by positivity),div_le_iff₀ (by norm_num : (0:ℝ)<3/2)]

lemma outside (n : ℕ) :
    0 ≤ coreGap (none : Rim n) q ↔
      -1 ≤ q.1 ∧ q.1 ≤ (n:ℝ)+1 ∧ -1 ≤ q.2 ∧ q.2 ≤ 2 := by
  simp only [coreGap,gap,sign,coreRad,neg_one_mul,neg_nonneg,sub_nonpos]
  rw [core_out q (by norm_num),abs_le,abs_le]
  constructor
  · rintro ⟨⟨_,_⟩,_,_⟩
    exact ⟨by linarith, by linarith, by linarith, by linarith⟩
  · rintro ⟨_,_,_,_⟩
    exact ⟨⟨by linarith,by linarith⟩,by linarith,by linarith⟩

lemma core_inside (j : Fin n) :
    0 ≤ coreGap (some j) q ↔
      1/6 ≤ |q.1-((j.val:ℝ)+1/2)| ∨ 1/6 ≤ |q.2-1/2| := by
  simp [coreGap,gap,sign,coreRad,rho_some,le_max_iff]

lemma near_hole {j : Fin n} (h : coreGap (some j) q ≤ 0) :
    (j.val:ℝ)+1/3 ≤ q.1 ∧ q.1 ≤ (j.val:ℝ)+2/3 ∧ 1/3 ≤ q.2 ∧ q.2 ≤ 2/3 := by
  simp only [coreGap,gap,sign,coreRad,one_mul,sub_nonpos,rho_some,max_le_iff,abs_le] at h
  obtain ⟨⟨_,_⟩,_,_⟩ := h
  exact ⟨by linarith,by linarith,by linarith,by linarith⟩

lemma miss_outer {j : Fin n} (h : coreGap (some j) q ≤ 0) :
    0 < coreGap (none : Rim n) q := by
  obtain ⟨a,b,c,d⟩ := near_hole q h
  have hj : (j.val:ℝ) < n := by exact_mod_cast j.isLt
  have h0 : (0:ℝ) ≤ j.val := by positivity
  simp only [coreGap,gap,sign,coreRad,neg_one_mul,neg_pos,sub_neg,rho_none,max_lt_iff]
  rw [div_lt_iff₀ (by positivity),div_lt_iff₀ (by norm_num : (0:ℝ)<3/2),abs_lt,abs_lt]
  exact ⟨⟨by linarith,by linarith⟩,by linarith,by linarith⟩

/-- Two distinct rings cannot even touch. -/
lemma separated {i j : Rim n} (ne : i ≠ j) (h : coreGap i q ≤ 0) : 0 < coreGap j q := by
  cases i with
  | none =>
    cases j with
    | none => exact (ne rfl).elim
    | some j => exact lt_of_not_ge fun z => (miss_outer q z).not_ge h
  | some i =>
    cases j with
    | none => exact miss_outer q h
    | some j =>
      by_contra! hj
      obtain ⟨a,b,_,_⟩ := near_hole q h
      obtain ⟨c,d,_,_⟩ := near_hole q hj
      have m : i.val ≠ j.val := fun e => ne (by rw [Fin.ext e])
      rcases lt_or_gt_of_ne m with lt|lt
      · have : (i.val:ℝ)+1 ≤ j.val := by exact_mod_cast Nat.succ_le_of_lt lt
        linarith
      · have : (j.val:ℝ)+1 ≤ i.val := by exact_mod_cast Nat.succ_le_of_lt lt
        linarith

lemma flat_pos (h : 0 ≤ coreGap i q) : 0 < flat i q := by
  rw [flat,← add_gap i _ (coreRad i)]
  exact add_pos_of_nonneg_of_pos h (radii i).2.2

lemma fourth_bounds (z : Plane) : ‖z‖^4 ≤ fourth z ∧ fourth z ≤ 2*‖z‖^4 := by
  have h (x : ℝ) : |x|^4 = x^4 := (Even.pow_abs (by decide : Even 4) _)
  rw [Prod.norm_def,Real.norm_eq_abs,Real.norm_eq_abs,fourth]
  rcases le_total |z.1| |z.2| with l|l
  · have t := pow_le_pow_left₀ (abs_nonneg _) l 4
    rw [max_eq_right l,h]; rw [h,h] at t
    constructor <;> nlinarith [sq_nonneg (z.1^2)]
  · have t := pow_le_pow_left₀ (abs_nonneg _) l 4
    rw [max_eq_left l,h]; rw [h,h] at t
    constructor <;> nlinarith [sq_nonneg (z.2^2)]

lemma round_outer (h : 0 ≤ coreGap (none : Rim n) q) :
    14 ≤ quartic (none : Rim n) q := by
  let z := coords (none : Rim n) q
  have m : ‖z‖ ≤ 1 := by simpa [coreGap,gap,sign,coreRad,rho,z] using h
  have l := pow_le_pow_left₀ (norm_nonneg z) m 4
  change 14 ≤ -1 * (fourth z - 2^4)
  linarith [(fourth_bounds z).2]

lemma quartic_bound (h : 0 ≤ coreGap i q) : gamma ≤ quartic i q := by
  cases i with
  | none => exact le_trans (by norm_num [gamma]) (round_outer q h)
  | some j =>
    have l : 1/6 ≤ ‖coords (some j) q‖ := by simpa [coreGap,gap,sign,coreRad,rho] using h
    have m := (pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1/6) l 4).trans
      (fourth_bounds (coords (some j) q)).1
    simpa [quartic,gap,rimRad,sign,gamma] using sub_le_sub m (le_refl ((1/8:ℝ)^4))

end
end Arche.Lessons.Astra.TopSurgeryFourDimensions1.Rims
