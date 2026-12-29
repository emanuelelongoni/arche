import Mathlib

namespace Arche.Lessons.Astra.ClaimsDevAnaEndsGreenTwoPlaces2.Solutions
open Set

private lemma constant {b : ℝ} (hb : 0 < b) {f : ℝ → ℝ}
    (hd : ∀ t ∈ Icc 0 b, HasDerivWithinAt f 0 (Icc 0 b) t) {s : ℝ} (hs : s ∈ Icc 0 b) :
    f s = f 0 := by
  apply (convex_Icc (0:ℝ) b).is_const_of_fderivWithin_eq_zero
    (fun z hz => (hd z hz).differentiableWithinAt) _ hs (left_mem_Icc.mpr hb.le)
  intro z hz
  rw [(hd z hz).hasFDerivWithinAt.fderivWithin (uniqueDiffOn_Icc hb z hz)]
  simp

/-- Differentiating the flux determinant eliminates q. -/
theorem no_solving {q u v U V : ℝ → ℝ}
    (du : ∀ x ∈ Icc 0 3, HasDerivWithinAt u (U x) (Icc 0 3) x)
    (dv : ∀ x ∈ Icc 0 3, HasDerivWithinAt v (V x) (Icc 0 3) x)
    (dU : ∀ x ∈ Icc 0 3, HasDerivWithinAt (fun t => (1 + t) * U t) (q x * u x) (Icc 0 3) x)
    (dV : ∀ x ∈ Icc 0 3, HasDerivWithinAt (fun t => (1 + t) * V t) (q x * v x) (Icc 0 3) x)
    (u₀ : u 0 = 1) (U₀ : U 0 = 0) (v₀ : v 0 = 0) (V₀ : V 0 = 1) :
    (∀ x ∈ Icc (0:ℝ) 3, (1+x) * (u x * V x - U x * v x) = 1 ∧
        u x * V x - U x * v x = 1 / (1+x)) ∧
    u 1 * V 1 - U 1 * v 1 = 1/2 ∧ u 3 * V 3 - U 3 * v 3 = 1/4 := by
  let W (x : ℝ) := u x * ((1+x) * V x) - ((1+x) * U x) * v x
  have dW (x : ℝ) (hx : x ∈ Icc 0 3) : HasDerivWithinAt W 0 (Icc 0 3) x := by
    convert ((du x hx).mul (dV x hx)).sub ((dU x hx).mul (dv x hx)) using 1
    ring
  have values (x : ℝ) (hx : x ∈ Icc 0 3) :
      (1+x) * (u x * V x - U x * v x) = 1 ∧ u x * V x - U x * v x = 1/(1+x) := by
    have e : (1+x) * (u x * V x - U x * v x) = 1 := by
      calc
        _ = W x := by unfold W; ring
        _ = W 0 := constant (by norm_num) dW hx
        _ = 1 := by simp [W, u₀, U₀, v₀, V₀]
    exact ⟨e, (eq_div_iff (by linarith [hx.1] : 1 + x ≠ 0)).2 (by rwa [mul_comm])⟩
  exact ⟨values, by convert (values 1 (by norm_num)).2 using 1; norm_num,
    by convert (values 3 (by norm_num)).2 using 1; norm_num⟩

def Solution (f u : ℝ → ℝ) : Prop :=
  u 0 = 0 ∧ u 1 = 0 ∧ ∃ U : ℝ → ℝ, (∀ x ∈ Icc 0 1,
    HasDerivWithinAt u (U x) (Icc 0 1) x) ∧
    ∀ x ∈ Icc 0 1, HasDerivWithinAt U (-f x) (Icc 0 1) x

lemma unique {f u v : ℝ → ℝ} (h : Solution f u) (k : Solution f v) :
    EqOn u v (Icc 0 1) := by
  obtain ⟨u₀,u₁,U,du,dU⟩ := h
  obtain ⟨v₀,v₁,V,dv,dV⟩ := k
  have d (x : ℝ) (hx : x ∈ Icc 0 1) :
      HasDerivWithinAt (fun t => U t - V t) 0 (Icc 0 1) x := by
    simpa using! (dU x hx).sub (dV x hx)
  let m := U 0 - V 0
  have lin (x : ℝ) (hx : x ∈ Icc 0 1) :
      HasDerivWithinAt (fun t => u t - v t - m*t) 0 (Icc 0 1) x := by
    have e : U x - V x = m := constant zero_lt_one d hx
    convert ((du x hx).sub (dv x hx)).sub
      (((hasDerivAt_id' x).const_mul m).hasDerivWithinAt) using 1
    rw [e, mul_one, sub_self]
  have hm : m = 0 := by
    simpa [u₁, v₁, u₀, v₀] using constant zero_lt_one lin (right_mem_Icc.mpr zero_le_one)
  intro x hx
  simpa [hm, u₀, v₀, sub_eq_zero] using constant zero_lt_one lin hx

def Answer (f u : ℝ → ℝ) (y : ℝ) : Prop :=
  Solution f u ∧ ∀ v, Solution f v → EqOn v u (Icc 0 1) ∧ v (1/2) = y

lemma answer {f u : ℝ → ℝ} {y : ℝ} (h : Solution f u) (e : u (1/2) = y) : Answer f u y :=
  ⟨h, fun _ hv => ⟨unique hv h, (unique hv h (by norm_num : (1:ℝ)/2 ∈ Icc 0 1)).trans e⟩⟩

lemma affine (a b : ℝ) : Solution (fun x => a + b*x)
    (fun x => a * (x*(1-x)/2) + b * ((x-x^3)/6)) := by
  refine ⟨by norm_num, by norm_num, fun x => a * ((1-2*x)/2) + b * ((1-3*x^2)/6), ?_, ?_⟩
  · intro x _
    have d := hasDerivAt_id' x
    apply HasDerivAt.hasDerivWithinAt
    convert (((d.mul (d.const_sub 1)).div_const 2).const_mul a).add
      (((d.sub (d.pow 3)).div_const 6).const_mul b) using 1
    ring
  · intro x _
    have d := hasDerivAt_id' x
    apply HasDerivAt.hasDerivWithinAt
    convert ((((d.const_mul 2).const_sub 1).div_const 2).const_mul a).add
      (((((d.pow 2).const_mul 3).const_sub 1).div_const 6).const_mul b) using 1
    ring

theorem middle_of_the_string :
    Answer (fun _ => 1) (fun x => x*(1-x)/2) (1/8) ∧
    Answer (fun x => x) (fun x => (x-x^3)/6) (1/16) ∧
    Answer (fun x => 1-2*x) (fun x => x*(1-x)/2 - 2*((x-x^3)/6)) 0 := by
  refine ⟨answer ?_ (by norm_num), answer ?_ (by norm_num), answer ?_ (by norm_num)⟩
  · simpa using affine 1 0
  · simpa using affine 0 1
  · simpa [sub_eq_add_neg] using affine 1 (-2)

end Arche.Lessons.Astra.ClaimsDevAnaEndsGreenTwoPlaces2.Solutions
