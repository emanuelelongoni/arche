import Mathlib

open Filter Topology Function Set

namespace Arche.Lessons.Contractions.Power

variable {X : Type*} [MetricSpace X] [Nonempty X]

/-- ana.contract.power.proof -/
theorem power [CompleteSpace X] (T : X → X) (n : ℕ) (_hn : 1 ≤ n)
    (q : ℝ) (hq : 0 ≤ q) (hl : q < 1)
    (h : ∀ x y, dist (T^[n] x) (T^[n] y) ≤ q * dist x y) :
    ∃! p, T p = p := by
  have hc : ContractingWith ⟨q,hq⟩ (T^[n]) :=
    ⟨hl,lipschitzWith_iff_dist_le_mul.mpr h⟩
  let p := hc.fixedPoint (T^[n])
  have hp : T^[n] p = p := hc.fixedPoint_isFixedPt
  have ht : T^[n] (T p) = T p := by
    rw [← iterate_succ_apply,iterate_succ_apply',hp]
  refine ⟨p,hc.fixedPoint_unique ht,fun y hy => hc.fixedPoint_unique ?_⟩
  exact IsFixedPt.iterate hy n

/-- ana.contract.compact-weak.proof -/
theorem compactWeak [CompactSpace X] (T : X → X)
    (h : ∀ x y, x ≠ y → dist (T x) (T y) < dist x y) :
    ∃! p, T p = p := by
  let f := fun x => dist x (T x)
  have lip : LipschitzWith 2 f := by
    apply lipschitzWith_iff_dist_le_mul.mpr
    intro x y
    by_cases he : x = y
    · simp [he]
    rw [Real.dist_eq]
    norm_num
    have a := dist_triangle4 x y (T y) (T x)
    have b := dist_triangle4 y x (T x) (T y)
    rw [dist_comm (T y)] at a
    rw [dist_comm y x] at b
    unfold f
    exact abs_le.mpr ⟨by linarith [h x y he],by linarith [h x y he]⟩
  obtain ⟨p,_,hp⟩ := isCompact_univ.exists_isMinOn univ_nonempty lip.continuous.continuousOn
  have fixed : T p = p := by
    by_contra ne
    exact (h p (T p) (Ne.symm ne)).not_ge (hp (mem_univ (T p)))
  refine ⟨p,fixed,fun y hy => ?_⟩
  by_contra ne
  exact (lt_irrefl (dist y p)) (by simpa only [fixed,hy] using h y p ne)

noncomputable def F (x : ℝ) := Real.sqrt (1+x^2)

private lemma derivative (x : ℝ) :
    HasDerivAt F (x / F x) x ∧ |x| < F x := by
  have pos : 0 < 1+x^2 := by positivity
  have hs := Real.sq_sqrt pos.le
  have lt : |x| < F x := by
    unfold F
    nlinarith [sq_abs x,Real.sqrt_nonneg (1+x^2)]
  refine ⟨?_,lt⟩
  have hd := (((hasDerivAt_id' x).pow 2).const_add (1 : ℝ)).sqrt pos.ne'
  unfold F
  convert hd using 1
  norm_num
  ring

/-- ana.contract.false-weak.witness -/
theorem weak :
    (∀ x y, x ≠ y → |F x - F y| < |x-y|) ∧ (∀ x, x < F x) ∧
    (∀ q : ℝ, q < 1 → ∃ x, q < |deriv F x|) ∧
    ¬ ∃ q : ℝ, q < 1 ∧ ∀ x y, |F x - F y| ≤ q * |x-y| := by
  have strict (x y : ℝ) (hne : x ≠ y) : |F x - F y| < |x-y| := by
    wlog hl : y < x generalizing x y
    · rw [abs_sub_comm,abs_sub_comm x]
      exact this y x hne.symm (lt_of_le_of_ne (le_of_not_gt hl) hne)
    obtain ⟨c,_,hc⟩ := exists_hasDerivAt_eq_slope F (fun t => t / F t) hl
      (fun z _ => (derivative z).1.continuousAt.continuousWithinAt)
      (fun z _ => (derivative z).1)
    have pos := (abs_nonneg c).trans_lt (derivative c).2
    rw [← (eq_div_iff (sub_ne_zero.mpr hne)).mp hc,abs_mul,abs_div,abs_of_pos pos]
    exact mul_lt_of_lt_one_left (abs_pos.mpr (sub_ne_zero.mpr hne))
      ((div_lt_one pos).mpr (derivative c).2)
  have above (x : ℝ) := (le_abs_self x).trans_lt (derivative x).2
  have large (q : ℝ) (hq : q < 1) : ∃ x : ℝ, 0 < x ∧ q*(x+1) < x := by
    let x := 1/(1-q)
    have hp : 0 < 1-q := by linarith
    have h : x*(1-q) = 1 := div_mul_cancel₀ _ hp.ne'
    exact ⟨x,by unfold x; positivity,by nlinarith⟩
  refine ⟨strict,above,?_,?_⟩
  · intro q hq
    obtain ⟨x,hx,h⟩ := large q hq
    have pos := hx.trans (above x)
    have le : F x ≤ x+1 := by
      unfold F
      nlinarith [Real.sq_sqrt (show 0 ≤ 1+x^2 by positivity)]
    refine ⟨x,?_⟩
    rw [(derivative x).1.deriv,abs_div,abs_of_pos pos,abs_of_pos hx,lt_div_iff₀ pos]
    rcases le_total q 0 with he|he
    · exact (mul_nonpos_of_nonpos_of_nonneg he pos.le).trans_lt hx
    · exact (mul_le_mul_of_nonneg_left le he).trans_lt h
  · rintro ⟨q,hq,h⟩
    obtain ⟨x,hx,hb⟩ := large q hq
    have a := h (x+1) 0
    rw [sub_zero,abs_of_pos (by linarith : 0 < x+1)] at a
    have hz : F 0 = 1 := by simp [F]
    linarith [le_abs_self (F (x+1)-F 0),above (x+1)]
