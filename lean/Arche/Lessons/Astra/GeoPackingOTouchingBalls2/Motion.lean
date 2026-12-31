import Mathlib

set_option autoImplicit false

namespace Arche.Lessons.Astra.GeoPackingOTouchingBalls2.Motion

open scoped RealInnerProductSpace
open Topology Filter

abbrev V := EuclideanSpace ℝ (Fin 3)

/-- A finite set of possible inner products near a given unit vector would force
the motion towards a second unit vector to have locally constant inner product.
For distinct vectors this is possible only for antipodes. -/
lemma antipode (u v : V) (hu : ‖u‖ = 1) (hv : ‖v‖ = 1)
    (hlt : ⟪u,v⟫ < 1 / 2) (S : Set ℝ) (hf : S.Finite)
    (he : ∀ᶠ r : ℝ in 𝓝 0, ⟪NormedSpace.normalize (u + r • v), v⟫ ∈ S) :
    v = -u := by
  let a := ⟪u,v⟫
  let f (r : ℝ) := ⟪NormedSpace.normalize (u + r • v), v⟫
  have hc : ContinuousAt f 0 := by
    unfold f NormedSpace.normalize
    fun_prop (disch := simp [hu])
  have h0 : f 0 = a := by simp [f, a, NormedSpace.normalize, hu]
  have hl : ∀ᶠ r in 𝓝 0, f r = a := by
    have hmem : f 0 ∈ (S \ {a})ᶜ := by simp [h0]
    filter_upwards [he, hc ((hf.sdiff (t := {a})).isClosed.isOpen_compl.mem_nhds hmem)] with r hr hs
    by_contra hn
    exact hs ⟨hr, hn⟩
  have ha : a^2 = 1 := by
    by_contra hne
    apply (infinite_of_mem_nhds 0 hl)
    apply (Set.finite_singleton (-2*a)).insert 0 |>.subset
    intro r hr
    change f r = a at hr
    have e : ‖u + r • v‖ * a = a + r := by
      nth_rw 1 [← hr]
      unfold f
      rw [← real_inner_smul_left, NormedSpace.norm_smul_normalize,
        inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq, hv]
      simp [a]
    have es := congrArg (fun z : ℝ => z^2) e
    rw [mul_pow, norm_add_sq_real, hu, real_inner_smul_right, norm_smul, hv,
      Real.norm_eq_abs, mul_one, sq_abs] at es
    change (1^2 + 2 * (r*a) + r^2) * a^2 = (a+r)^2 at es
    have ez : (a^2 - 1) * (r * (2*a + r)) = 0 := by linear_combination es
    rcases mul_eq_zero.mp ((mul_eq_zero.mp ez).resolve_left (sub_ne_zero.mpr hne)) with h | h
    · exact Or.inl h
    · exact Or.inr (show r = -2*a by linarith)
  change a < 1 / 2 at hlt
  have hm : a = -1 := by nlinarith
  have hz : ‖u + v‖^2 = 0 := by rw [norm_add_sq_real, hu, hv, show ⟪u,v⟫ = -1 from hm]; norm_num
  exact eq_neg_of_add_eq_zero_right (norm_eq_zero.mp (sq_eq_zero_iff.mp hz))

theorem certificate (x : Fin 12 → V) (hx : ∀ i, ‖x i‖ = 1)
    (hs : ∀ i j, i ≠ j → ⟪x i, x j⟫ < 1/2) :
    Set.Infinite {t : ℝ | ∃ y : Fin 12 → V, (∀ i, ‖y i‖ = 1) ∧
      (∀ i j, i ≠ j → ⟪y i, y j⟫ < 1/2) ∧ ∃ i j, i ≠ j ∧ ⟪y i, y j⟫ = t} := by
  intro hf
  have anti (m : Fin 12) (hm : 0 ≠ m) : x m = -x 0 := by
    apply antipode _ _ (hx 0) (hx m) (hs 0 m hm) _ hf
    let y (r : ℝ) (i : Fin 12) :=
      if i = 0 then NormedSpace.normalize (x 0 + r • x m) else x i
    have yc (i : Fin 12) : ContinuousAt (fun r => y r i) 0 := by
      by_cases hi : i = 0
      · simp only [y, hi, ite_true, NormedSpace.normalize]
        fun_prop (disch := simp [hx])
      · simp [y, hi]; exact continuousAt_const
    have yz (i : Fin 12) : y 0 i = x i := by
      by_cases hi : i = 0 <;> simp [y, hi, NormedSpace.normalize, hx]
    have sep : ∀ᶠ r in 𝓝 0, ∀ i j, i ≠ j → ⟪y r i, y r j⟫ < 1 / 2 := by
      refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
      by_cases hij : i = j
      · simp [hij]
      · simp only [Ne, hij, not_false_eq_true, forall_const]
        exact ((yc i).inner (yc j)).eventually (gt_mem_nhds (by simpa [yz] using hs i j hij))
    have nz : ∀ᶠ r : ℝ in 𝓝 0, x 0 + r • x m ≠ 0 := by
      have hc : ContinuousAt (fun r : ℝ => x 0 + r • x m) 0 := by fun_prop
      exact hc.eventually_ne (by simp; exact norm_ne_zero_iff.mp (by simp [hx]))
    filter_upwards [sep, nz] with r hr hn
    refine ⟨y r, ?_, hr, 0, m, hm, ?_⟩
    · intro i
      by_cases hi : i = 0 <;> simp [y, hi, hx, hn]
    · simp [y, hm.symm]
  have h := hs 1 2 (by decide)
  rw [show x 1 = x 2 from (anti 1 (by decide)).trans (anti 2 (by decide)).symm,
    real_inner_self_eq_norm_sq, hx] at h
  norm_num at h

end Arche.Lessons.Astra.GeoPackingOTouchingBalls2.Motion
