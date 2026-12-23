import Arche.Lessons.CircleInversion.Descartes

/-! geo.inversion.descartes.example: the packing with the curvatures -1, 2, 2, 3. -/

noncomputable section
namespace Arche.Lessons.CircleInversion.DescartesExample

open Complex OnePoint Shared Touching Descartes

/-- The unit circle with its outside as interior, and the three small circles. -/
def v : Fin 4 → E := ![(-1, 0, 1), (2, 1, 0), (2, -1, 0), (3, 2 * I, 1)]

/-! ### The vectors belong to the four circles -/

lemma v0 : v 0 = -vec 0 1 := by apply E_ext <;> simp [v, vec]
lemma v1 : v 1 = vec (1 / 2) (1 / 2) := by
  apply E_ext <;> simp [v, vec]
  norm_num
lemma v2 : v 2 = vec (-1 / 2) (1 / 2) := by
  apply E_ext <;> simp [v, vec, normSq_apply] <;> norm_num
lemma v3 : v 3 = vec (2 / 3 * I) (1 / 3) := by
  apply E_ext <;> simp [v, vec, normSq_apply] <;> norm_num

/-- A circle inside the unit circle touches it if `|a| + s = 1`. -/
lemma inner (a : ℂ) {s : ℝ} (hs : 0 < s) (hs1 : s < 1) (h : ‖a‖ + s = 1) :
    Touch (K (-vec 0 1)) (K (vec a s)) ∧ Disjoint (D (-vec 0 1)) (D (vec a s)) := by
  rw [touch_iff (oriented_neg (vec_oriented 0 one_ne_zero)) (vec_oriented a hs.ne')]
  · rw [form_neg_left, form_vec 0 a one_ne_zero hs.ne', zero_sub, norm_neg,
      show ‖a‖ = 1 - s by linarith]
    field_simp; ring
  · have : 1 < 1 / s := by rw [lt_div_iff₀ hs]; linarith
    simp only [vec, Prod.fst_neg]; linarith

/-- Two circles outside each other touch if the distance of the centres is the sum of the radii. -/
lemma outer (a b : ℂ) {s t : ℝ} (hs : 0 < s) (ht : 0 < t) (h : ‖a - b‖ = s + t) :
    Touch (K (vec a s)) (K (vec b t)) ∧ Disjoint (D (vec a s)) (D (vec b t)) := by
  rw [touch_iff (vec_oriented a hs.ne') (vec_oriented b ht.ne') (by simp only [vec]; positivity),
    form_vec a b hs.ne' ht.ne', h]
  field_simp; ring

lemma sqrt_dist (z : ℂ) (h : z.re ^ 2 + z.im ^ 2 = 1 / 4 + 4 / 9) : ‖z‖ = 1 / 2 + 1 / 3 := by
  rw [← pow_left_inj₀ (norm_nonneg _) (by norm_num) two_ne_zero, ← normSq_eq_norm_sq, normSq_apply]
  linarith

lemma config : Config v := by
  have t01 : Touch (K (v 0)) (K (v 1)) ∧ Disjoint (D (v 0)) (D (v 1)) := by
    rw [v0, v1]; exact inner _ (by norm_num) (by norm_num) (by norm_num)
  have t02 : Touch (K (v 0)) (K (v 2)) ∧ Disjoint (D (v 0)) (D (v 2)) := by
    rw [v0, v2]; exact inner _ (by norm_num) (by norm_num) (by norm_num)
  have t03 : Touch (K (v 0)) (K (v 3)) ∧ Disjoint (D (v 0)) (D (v 3)) := by
    rw [v0, v3]; exact inner _ (by norm_num) (by norm_num) (by norm_num)
  have t12 : Touch (K (v 1)) (K (v 2)) ∧ Disjoint (D (v 1)) (D (v 2)) := by
    rw [v1, v2]; exact outer _ _ (by norm_num) (by norm_num) (by norm_num)
  have t13 : Touch (K (v 1)) (K (v 3)) ∧ Disjoint (D (v 1)) (D (v 3)) := by
    rw [v1, v3]
    exact outer _ _ (by norm_num) (by norm_num) (sqrt_dist _ (by simp; norm_num))
  have t23 : Touch (K (v 2)) (K (v 3)) ∧ Disjoint (D (v 2)) (D (v 3)) := by
    rw [v2, v3]
    exact outer _ _ (by norm_num) (by norm_num) (sqrt_dist _ (by simp; norm_num))
  have all : ∀ i j : Fin 4, i < j → Touch (K (v i)) (K (v j)) ∧ Disjoint (D (v i)) (D (v j)) := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> first | assumption | exact absurd hij (by decide)
  refine ⟨fun i => ?_, fun i j hij => ?_, fun i j hij => ?_⟩
  · fin_cases i
    · change Oriented (v 0); rw [v0]; exact oriented_neg (vec_oriented _ one_ne_zero)
    · change Oriented (v 1); rw [v1]; exact vec_oriented _ (by norm_num)
    · change Oriented (v 2); rw [v2]; exact vec_oriented _ (by norm_num)
    · change Oriented (v 3); rw [v3]; exact vec_oriented _ (by norm_num)
  · rcases lt_or_gt_of_ne hij with h | h
    · exact (all i j h).1
    · exact touch_symm (all j i h).1
  · rcases lt_or_gt_of_ne hij with h | h
    · exact (all i j h).2
    · exact (all j i h).2.symm

/-- The outside of the unit circle together with `∞`. -/
lemma outside (z : Plane) : z ∈ D (v 0) ↔ z = ∞ ∨ ∃ x : ℂ, z = x ∧ 1 < ‖x‖ := by
  rw [v0, mem_D_neg]
  induction z using OnePoint.rec with
  | infty => rw [form_p_infty]; simp [vec]; norm_num
  | coe x =>
    rw [form_vec_p 0 x one_ne_zero, sub_zero, div_lt_iff₀ (by norm_num), zero_mul, sub_neg,
      pow_lt_pow_iff_left₀ zero_le_one (norm_nonneg _) two_ne_zero]
    simp [OnePoint.coe_ne_infty]

lemma ex0 : exchange 0 v 0 = (15, 4 * I, 1) := by
  rw [exchange, Function.update_self, sum_others, Fin.sum_univ_four]
  apply E_ext <;> simp [v] <;> norm_num
lemma ex1 : (exchange 1 v 1).1 = 6 := by
  rw [exchange, Function.update_self, sum_others, Fin.sum_univ_four]; simp [v]; norm_num
lemma ex2 : (exchange 2 v 2).1 = 6 := by
  rw [exchange, Function.update_self, sum_others, Fin.sum_univ_four]; simp [v]; norm_num
lemma ex3 : exchange 3 v 3 = (3, -2 * I, 1) := by
  rw [exchange, Function.update_self, sum_others, Fin.sum_univ_four]
  apply E_ext <;> simp [v] <;> norm_num

/-- geo.inversion.descartes.example. -/
theorem packing :
    -- the object
    (K (v 0) = circle 0 1 ∧ K (v 1) = circle (1 / 2) (1 / 2) ∧ K (v 2) = circle (-1 / 2) (1 / 2) ∧
      K (v 3) = circle (2 / 3 * I) (1 / 3) ∧
      (∀ z, z ∈ D (v 0) ↔ z = ∞ ∨ ∃ x : ℂ, z = x ∧ 1 < ‖x‖) ∧
      (∀ x : ℂ, (x : Plane) ∈ D (v 1) ↔ ‖x - 1 / 2‖ < 1 / 2) ∧
      (∀ x : ℂ, (x : Plane) ∈ D (v 2) ↔ ‖x - -1 / 2‖ < 1 / 2) ∧
      ∀ x : ℂ, (x : Plane) ∈ D (v 3) ↔ ‖x - 2 / 3 * I‖ < 1 / 3) ∧
    -- the points of contact and the hypothesis of Descartes' theorem
    (((0 : ℂ) : Plane) ∈ K (v 1) ∩ K (v 2) ∧ ((1 : ℂ) : Plane) ∈ K (v 0) ∩ K (v 1) ∧
      ((-1 : ℂ) : Plane) ∈ K (v 0) ∩ K (v 2) ∧ (I : Plane) ∈ K (v 0) ∩ K (v 3)) ∧
    Config v ∧
    (((v 0).1 + (v 1).1 + (v 2).1 + (v 3).1) ^ 2 = 36 ∧
      2 * ((v 0).1 ^ 2 + (v 1).1 ^ 2 + (v 2).1 ^ 2 + (v 3).1 ^ 2) = 36) ∧
    -- the exchanges
    (exchange 3 v 3 = (3, -2 * I, 1) ∧
      ∀ x : ℂ, (x : Plane) ∈ K (exchange 3 v 3) ↔ ((starRingEnd ℂ x : ℂ) : Plane) ∈ K (v 3)) ∧
    ((exchange 1 v 1).1 = 6 ∧ (exchange 2 v 2).1 = 6) ∧
    ((exchange 0 v 0).1 = 15 ∧ K (exchange 0 v 0) = circle (4 / 15 * I) (1 / 15) ∧
      Config (exchange 0 v)) ∧
    ∀ u, Reach v u → ∀ j, ∃ m : ℤ, (u j).1 = m := by
  have k0 : K (v 0) = circle 0 1 := by rw [v0, K_neg, K_vec _ one_pos]
  have k1 : K (v 1) = circle (1 / 2) (1 / 2) := by rw [v1, K_vec _ (by norm_num)]
  have k2 : K (v 2) = circle (-1 / 2) (1 / 2) := by rw [v2, K_vec _ (by norm_num)]
  have k3 : K (v 3) = circle (2 / 3 * I) (1 / 3) := by rw [v3, K_vec _ (by norm_num)]
  refine ⟨⟨k0, k1, k2, k3, outside, fun x => ?_, fun x => ?_, fun x => ?_⟩, ?_, config, ?_,
    ⟨ex3, fun x => ?_⟩, ⟨ex1, ex2⟩, ⟨by rw [ex0], ?_, config_exchange config 0⟩, ?_⟩
  · rw [v1, mem_D_vec_coe _ _ (by norm_num)]
  · rw [v2, mem_D_vec_coe _ _ (by norm_num)]
  · rw [v3, mem_D_vec_coe _ _ (by norm_num)]
  · rw [k0, k1, k2, k3]
    simp only [Set.mem_inter_iff, mem_circle_coe]
    refine ⟨⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩,
      by simp, ?_⟩
    rw [show I - 2 / 3 * I = (1 / 3 : ℝ) * I by push_cast; ring]
    simp
  · simp [v]; norm_num
  · rw [ex3, mem_K, mem_K, form_p_coe, form_p_coe]
    simp [v]
  · have : exchange 0 v 0 = vec (4 / 15 * I) (1 / 15) := by
      rw [ex0]; apply E_ext <;> simp [vec, normSq_apply] <;> norm_num
    rw [this, K_vec _ (by norm_num)]
  · refine (descartes config).2.2.2.2 fun j => ?_
    fin_cases j
    · exact ⟨-1, by simp [v]⟩
    · exact ⟨2, by simp [v]⟩
    · exact ⟨2, by simp [v]⟩
    · exact ⟨3, by simp [v]⟩

end Arche.Lessons.CircleInversion.DescartesExample
end
