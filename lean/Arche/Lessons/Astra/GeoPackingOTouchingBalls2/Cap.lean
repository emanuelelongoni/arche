import Mathlib

open scoped RealInnerProductSpace
open Finset
namespace Arche.Lessons.Astra.GeoPackingOTouchingBalls2.Cap

abbrev V := EuclideanSpace ℝ (Fin 3)
variable {N : ℕ} (x : Fin N → V) (hx : ∀ i, ‖x i‖ = 1)
  (hs : ∀ i j, i ≠ j → ⟪x i, x j⟫ ≤ 1/2)
  (p : V) (hp : ‖p‖ = 1) (s : Finset (Fin N))
  (ha : ∀ i ∈ s, 70711/100000 < ⟪p,x i⟫)

include hp hs ha in
theorem count : s.card ≤ 3 := by
  let v : ↥s → V := fun i => x i - (70711/100000 : ℝ) • p
  have li : LinearIndependent ℝ v := by
    refine LinearMap.BilinForm.linearIndependent_of_pairwise_le_zero (innerₗ V) ?_ (innerₗ V p) v ?_ ?_
    · intro u hu
      change 0 < ⟪u,u⟫
      rw [real_inner_self_eq_norm_sq]
      exact sq_pos_of_pos (norm_pos_iff.mpr hu)
    · intro i
      simp only [innerₗ_apply_apply,v,inner_sub_right,real_inner_smul_right,
        real_inner_self_eq_norm_sq,hp]
      linarith [ha i i.property]
    · intro i j hij
      simp only [innerₗ_apply_apply, v, inner_sub_left, inner_sub_right,
        real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq]
      rw [real_inner_comm p (x i), norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0:ℝ)<70711/100000), hp]
      linarith [ha i i.property, ha j j.property, hs i j (fun h => hij (Subtype.ext h))]
  simpa [V] using li.fintype_card_le_finrank

include hx hs in
lemma weight (c : Fin N → ℝ) (hc : ∀ i ∈ s, 0 ≤ c i) :
    ‖∑ i ∈ s, c i • x i‖^2 ≤
      ((∑ i ∈ s, c i ^ 2) + (∑ i ∈ s, c i)^2)/2 := by
  rw [← real_inner_self_eq_norm_sq, sum_inner, sq (∑ i ∈ s, c i), sum_mul,
    ← sum_add_distrib, Finset.sum_div]
  refine sum_le_sum fun i hi => ?_
  rw [inner_sum, mul_sum, ← sum_ite_eq_of_mem s i (fun j => c j ^ 2) hi,
    ← sum_add_distrib, Finset.sum_div]
  refine sum_le_sum fun j hj => ?_
  rw [real_inner_smul_left, real_inner_smul_right]
  by_cases e : i = j
  · subst j
    simp only [real_inner_self_eq_norm_sq, hx, ↓reduceIte]
    exact le_of_eq (by ring)
  · simp [e]
    nlinarith only [mul_le_mul_of_nonneg_left (hs i j e) (mul_nonneg (hc i hi) (hc j hj))]

include hp hx hs ha in
theorem estimates :
    let S := ∑ i ∈ s, ⟪p,x i⟫
    let T := ∑ i ∈ s, ⟪p,x i⟫^2
    let m : ℝ := s.card
    m*(7071/10000) ≤ S ∧ S^2 ≤ m*(m+1)/2 ∧
    T ≤ 1/2 + S^2/(m+1) ∧
    T ≤ (S-(m-1)*(7071/10000))^2 + (m-1)*(7071/10000)^2 := by
  intro S T m
  have hm : 0 ≤ m := Nat.cast_nonneg _
  have low : m*(7071/10000) ≤ S := by
    simpa [m, S] using (sum_le_sum (s := s) (f := fun _ => (7071/10000 : ℝ))
      (g := fun i => ⟪p,x i⟫) fun i hi => by linarith [ha i hi])
  have hi : S^2 ≤ m*(m+1)/2 := by
    have h := weight x hx hs s (fun _ => 1) (by simp)
    simp only [one_smul, one_pow, sum_const, nsmul_eq_mul, mul_one] at h
    have h' := real_inner_le_norm p (∑ i ∈ s, x i)
    rw [hp, one_mul, inner_sum] at h'
    have h'' := pow_le_pow_left₀ (by change 0 ≤ S; exact le_trans (by positivity) low) h' 2
    exact h''.trans (h.trans (by unfold m; exact le_of_eq (by ring)))
  refine ⟨low, hi, ?_, ?_⟩
  · let r := S/(m+1)
    have er : r*(m+1) = S := div_mul_cancel₀ _ (by positivity)
    have hr : r ≤ 70711/100000 := by
      unfold r
      rw [div_le_iff₀ (by positivity)]
      nlinarith [sq_nonneg m]
    let c := fun i => ⟪p,x i⟫ - r
    have hw := weight x hx hs s c (fun i h => sub_nonneg.mpr (hr.trans (ha i h).le))
    have sc : ∑ i ∈ s, c i = r := by
      simp only [c, sum_sub_distrib, sum_const, nsmul_eq_mul]
      change S - m*r = r
      linarith
    have sc2 : ∑ i ∈ s, c i ^ 2 = T - 2*r*S + m*r^2 := by
      simp only [c, sub_sq, sum_add_distrib, sum_sub_distrib, sum_const, nsmul_eq_mul,
        ← sum_mul, ← mul_sum, T, S, m]
      ring
    rw [sc, sc2] at hw
    have h := real_inner_le_norm p (∑ i ∈ s, c i • x i)
    rw [hp, one_mul, inner_sum] at h
    have he : ∑ i ∈ s, ⟪p,c i • x i⟫ = T-r*S := by
      simp only [real_inner_smul_right,c,sub_mul,sum_sub_distrib,← mul_sum, sq,T,S]
    rw [he] at h
    rw [sq S, mul_div_assoc]
    change T ≤ 1/2 + S*r
    nlinarith [sq_nonneg (‖∑ i ∈ s, c i • x i‖ - 1/2), congrArg (· * r) er]
  · let t : ℝ := 7071/10000
    let d := fun i => ⟪p,x i⟫ - t
    have hd : ∀ i ∈ s, 0 ≤ d i := by
      intro i hi
      unfold d t
      linarith [ha i hi]
    have h : ∑ i ∈ s, d i ^ 2 ≤ (∑ i ∈ s, d i)^2 := by
      rw [sq (∑ i ∈ s, d i), sum_mul]
      exact sum_le_sum fun i hi => by
        rw [sq]
        exact mul_le_mul_of_nonneg_left (single_le_sum hd hi) (hd i hi)
    simp only [d,sub_sq,sum_sub_distrib,sum_add_distrib,sum_const,nsmul_eq_mul,
      ← sum_mul,← mul_sum] at h
    unfold T S m
    unfold t at h
    linarith

end Arche.Lessons.Astra.GeoPackingOTouchingBalls2.Cap
