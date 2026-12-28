import Arche.Developments.OneFuture.Basic

set_option autoImplicit false

namespace Arche.Developments.OneFuture.Claim6

/-!
Certificate for the claim `m6` of `dev.ana.contract.picard.one-future`, stated in
the section "If the law is not so tame".
-/

open Set Filter Topology Function

/-- A solution on `[0,1]` would satisfy `x(t)(1 - t) = 1` for all `t`, also for `t = 1`. For the
difference `w = x(t)(1 - t) - 1` obeys `w' = x(t) w` with `w(0) = 0`. -/
theorem no_film (x : ℝ → ℝ) (hx : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt x (x t ^ 2) (Icc 0 1) t)
    (h0 : x 0 = 1) : False := by
  have cx : ContinuousOn x (Icc 0 1) := fun t ht => (hx t ht).continuousWithinAt
  obtain ⟨R, hR⟩ := isCompact_Icc.exists_bound_of_continuousOn cx
  have key := Arche.Lessons.Contractions.Gronwall.dependence (D := univ)
    (F := fun z : ℝ × ℝ => x z.1 * z.2) (L := R) (a := 0) (b := 1) (t := 1)
    (x := fun t => x t * (1 - t) - 1) (y := fun _ => 0)
    ((cx.comp continuousOn_fst fun _ hz => (mem_prod.1 hz).1).mul continuousOn_snd)
    (fun s hs p _ q _ => by
      simp only [← mul_sub, norm_mul]
      exact mul_le_mul_of_nonneg_right (hR s hs) (norm_nonneg _))
    (mapsTo_univ _ _) (mapsTo_univ _ _)
    (fun s hs => by
      convert ((hx s hs).mul (((hasDerivAt_id' s).const_sub 1).hasDerivWithinAt)).sub_const 1
        using 1
      ring)
    (fun s _ => by simpa using (hasDerivAt_const s (0 : ℝ)).hasDerivWithinAt)
    (right_mem_Icc.2 zero_le_one)
  norm_num [h0] at key

/-- Every film of `x' = x²` that begins at `1` is `1/(1 - t)`, as long as it lasts. -/
theorem true_film {T : ℝ} {x : ℝ → ℝ} (h0 : x 0 = 1)
    (h : ∀ t ∈ Icc 0 T, HasDerivWithinAt x (x t ^ 2) (Icc 0 T) t) :
    ∀ t ∈ Icc 0 T, t < 1 ∧ x t = 1 / (1 - t) := by
  have cont : ContinuousOn x (Icc 0 T) := fun t ht => (h t ht).continuousWithinAt
  have mono : MonotoneOn x (Icc 0 T) :=
    monotoneOn_of_hasDerivWithinAt_nonneg (f' := fun t => x t ^ 2) (convex_Icc 0 T) cont
      (fun t ht => (h t (interior_subset ht)).mono interior_subset) (fun t _ => sq_nonneg _)
  intro t ht
  have pos : ∀ s ∈ Icc 0 T, 0 < x s := fun s hs => by
    have := mono ⟨le_rfl, hs.1.trans hs.2⟩ hs hs.1
    linarith
  have c := constant_of_has_deriv_right_zero (f := fun s => (x s)⁻¹ + s) (a := 0) (b := T)
    ((cont.inv₀ fun s hs => (pos s hs).ne').add continuousOn_id)
    (fun s hs => by
      have hs' := Ico_subset_Icc_self hs
      have h1 := ((h s hs').mono_of_mem_nhdsWithin (Icc_mem_nhdsGE_of_mem hs)).inv (pos s hs').ne'
      have h2 := h1.add (hasDerivWithinAt_id s (Ici s))
      have h3 : x s ^ 2 ≠ 0 := (pow_pos (pos s hs') 2).ne'
      refine h2.congr_deriv ?_
      simp only [neg_div, div_self h3, neg_add_cancel]) t ht
  simp only [h0, inv_one, add_zero] at c
  have p := inv_pos.mpr (pos t ht)
  refine ⟨by linarith, ?_⟩
  rw [one_div, ← inv_inv (x t)]
  congr 1
  linarith

/-- The claim `m6`. -/
theorem certificate :
    -- in proportion between `-R` and `R`
    (∀ R p q : ℝ, |p| ≤ R → |q| ≤ R →
      |p ^ 2 - q ^ 2| = |p + q| * |p - q| ∧ |p + q| * |p - q| ≤ 2 * R * |p - q|) ∧
    -- and no `L` for all numbers
    (¬ ∃ L : ℝ, ∀ p q : ℝ, |p ^ 2 - q ^ 2| ≤ L * |p - q|) ∧
    -- the film `1/(1 - t)` before the time `1`
    (∀ t : ℝ, t < 1 → HasDerivAt (fun t : ℝ => 1 / (1 - t)) ((1 / (1 - t)) ^ 2) t) ∧
    (1 / (1 - 0) : ℝ) = 1 ∧
    (∀ M : ℝ, ∃ t : ℝ, 0 ≤ t ∧ t < 1 ∧ M < 1 / (1 - t)) ∧
    -- up to each earlier time there is no other true film from `1`: a true film from `1` for the time
    -- from `0` to `T` is `1/(1 - t)`, and `T < 1`
    (∀ (T : ℝ) (x : ℝ → ℝ), 0 ≤ T → x 0 = 1 →
      (∀ t ∈ Icc 0 T, HasDerivWithinAt x (x t ^ 2) (Icc 0 T) t) →
        T < 1 ∧ ∀ t ∈ Icc 0 T, x t = 1 / (1 - t)) ∧
    -- no true film from `1` reaches the time `1`
    ¬ ∃ x : ℝ → ℝ, (∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt x (x t ^ 2) (Icc 0 1) t) ∧ x 0 = 1 := by
  refine ⟨fun R p q hp hq => ⟨by rw [← abs_mul]; ring_nf, ?_⟩, ?_, fun t ht => ?_, by norm_num,
    fun M => ⟨1 - 1 / (|M| + 1), ?_, ?_, ?_⟩,
    fun T x hT h0 h => ⟨(true_film h0 h T ⟨hT, le_rfl⟩).1, fun t ht => (true_film h0 h t ht).2⟩,
    fun ⟨x, hx, h0⟩ => no_film x hx h0⟩
  · exact mul_le_mul_of_nonneg_right ((abs_add_le p q).trans (by linarith)) (abs_nonneg _)
  · rintro ⟨L, H⟩
    have h := H (|L| + 1) 0
    rw [sub_zero, zero_pow two_ne_zero, sub_zero, abs_pow, abs_of_pos (by positivity : 0 < |L| + 1),
      sq] at h
    linarith [le_of_mul_le_mul_right h (by positivity), le_abs_self L]
  · have h : (1 - t) ≠ 0 := by linarith
    convert ((hasDerivAt_id' t).const_sub 1).fun_inv h using 1
    · funext s; rw [one_div]
    · rw [one_div, inv_pow]; simp [div_eq_mul_inv]
  · rw [sub_nonneg, div_le_one (by positivity)]; linarith [abs_nonneg M]
  · linarith [show 0 < 1 / (|M| + 1) by positivity]
  · rw [sub_sub_cancel, one_div_one_div]; linarith [le_abs_self M]

end Arche.Developments.OneFuture.Claim6
