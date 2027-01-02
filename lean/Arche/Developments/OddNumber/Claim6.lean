import Arche.Drills.Items.OddNumber

set_option autoImplicit false

namespace Arche.Developments.OddNumber.Claim6

/-!
Certificate for the claim `m6` of `dev.ring.circle.gcd.odd-number`, the problem "Back with the opposite
sign".
-/

open Arche.Lessons.Next.N1Circle Arche.Lessons.Next.N1Circle.Degree
open Arche.Drills.Items.ThreeWays Arche.Drills.Items.OddNumber

noncomputable section

/-- The functions `cos (kt/2)` and `sin (kt/2)` with odd `k ≥ 1`. -/
def Gen : Set (ℝ → ℝ) :=
  {φ | ∃ k : ℕ, Odd k ∧ ((φ = fun t => Real.cos (k * t / 2)) ∨ φ = fun t => Real.sin (k * t / 2))}

/-- The set `H` of the finite sums of terms `a cos (kt/2) + b sin (kt/2)` with real `a`, `b` and odd
`k ≥ 1`. -/
def H : Submodule ℝ (ℝ → ℝ) := Submodule.span ℝ Gen

/-- The function `sin (t/2) sin ((t - π/2)/2) sin ((t - π)/2)`. -/
def three (t : ℝ) : ℝ :=
  Real.sin (t / 2) * Real.sin ((t - Real.pi / 2) / 2) * Real.sin ((t - Real.pi) / 2)

theorem turn {f : ℝ → ℝ} (hf : f ∈ H) (t : ℝ) : f (t + 2 * Real.pi) = -f t := by
  induction hf using Submodule.span_induction with
  | mem φ h =>
    obtain ⟨k, ⟨m, rfl⟩, h⟩ := h
    have e : ((2 * m + 1 : ℕ) : ℝ) * (t + 2 * Real.pi) / 2 =
        ((2 * m + 1 : ℕ) : ℝ) * t / 2 + Real.pi + m * (2 * Real.pi) := by push_cast; ring
    rcases h with rfl | rfl
    · simp only
      rw [e, Real.cos_add_nat_mul_two_pi, Real.cos_add_pi]
    · simp only
      rw [e, Real.sin_add_nat_mul_two_pi, Real.sin_add_pi]
  | zero => simp
  | add φ ψ _ _ h1 h2 => rw [Pi.add_apply, Pi.add_apply, h1, h2]; ring
  | smul r φ _ h => simp [h]

theorem continuous_of_mem {f : ℝ → ℝ} (hf : f ∈ H) : Continuous f := by
  induction hf using Submodule.span_induction with
  | mem φ h =>
    obtain ⟨k, -, rfl | rfl⟩ := h <;> fun_prop
  | zero => exact continuous_const
  | add φ ψ _ _ h1 h2 => exact h1.add h2
  | smul r φ _ h => exact h.const_smul r

/-- The product of two of the generators, by the formulas for `2 cos x cos y` and its companions. -/
theorem gen_mul {φ ψ : ℝ → ℝ} (h1 : φ ∈ Gen) (h2 : ψ ∈ Gen) : φ * ψ ∈ fn.range := by
  obtain ⟨k, ⟨a, rfl⟩, h1⟩ := h1
  obtain ⟨l, ⟨b, rfl⟩, h2⟩ := h2
  have x (t : ℝ) : ((a - b : ℤ) : ℝ) * t =
      ((2 * a + 1 : ℕ) : ℝ) * t / 2 - ((2 * b + 1 : ℕ) : ℝ) * t / 2 := by push_cast; ring
  have y (t : ℝ) : ((a + b + 1 : ℤ) : ℝ) * t =
      ((2 * a + 1 : ℕ) : ℝ) * t / 2 + ((2 * b + 1 : ℕ) : ℝ) * t / 2 := by push_cast; ring
  rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl
  · refine ⟨(1 / 2 : ℝ) • (cos (a - b) + cos (a + b + 1)), funext fun t => ?_⟩
    change fn _ t = _
    simp only [map_smul, map_add, Pi.smul_apply, Pi.add_apply, Pi.mul_apply, isRing.2.1, x, y,
      Real.cos_sub, Real.cos_add, smul_eq_mul]
    ring
  · refine ⟨(1 / 2 : ℝ) • (sin (a + b + 1) - sin (a - b)), funext fun t => ?_⟩
    change fn _ t = _
    simp only [map_smul, map_sub, Pi.smul_apply, Pi.sub_apply, Pi.mul_apply, isRing.2.2.1, x, y,
      Real.sin_sub, Real.sin_add, smul_eq_mul]
    ring
  · refine ⟨(1 / 2 : ℝ) • (sin (a + b + 1) + sin (a - b)), funext fun t => ?_⟩
    change fn _ t = _
    simp only [map_smul, map_add, Pi.smul_apply, Pi.add_apply, Pi.mul_apply, isRing.2.2.1, x, y,
      Real.sin_sub, Real.sin_add, smul_eq_mul]
    ring
  · refine ⟨(1 / 2 : ℝ) • (cos (a - b) - cos (a + b + 1)), funext fun t => ?_⟩
    change fn _ t = _
    simp only [map_smul, map_sub, Pi.smul_apply, Pi.sub_apply, Pi.mul_apply, isRing.2.1, x, y,
      Real.cos_sub, Real.cos_add, smul_eq_mul]
    ring

theorem mul_mem {f g : ℝ → ℝ} (hf : f ∈ H) (hg : g ∈ H) : f * g ∈ fn.range := by
  induction hf using Submodule.span_induction with
  | mem φ h =>
    induction hg using Submodule.span_induction with
    | mem ψ h' => exact gen_mul h h'
    | zero => rw [mul_zero]; exact zero_mem _
    | add ψ χ _ _ h1 h2 => rw [mul_add]; exact add_mem h1 h2
    | smul r ψ _ h1 => rw [mul_smul_comm]; exact Subalgebra.smul_mem _ h1 r
  | zero => rw [zero_mul]; exact zero_mem _
  | add φ ψ _ _ h1 h2 => rw [add_mul]; exact add_mem h1 h2
  | smul r φ _ h => rw [smul_mul_assoc]; exact Subalgebra.smul_mem _ h r

theorem exists_zero {f : ℝ → ℝ} (hf : f ∈ H) : ∃ t ∈ Set.Ico 0 (2 * Real.pi), f t = 0 := by
  have h1 : f (2 * Real.pi) = -f 0 := by simpa using turn hf 0
  have h2 : (0 : ℝ) ∈ Set.uIcc (f 0) (f (2 * Real.pi)) := by
    rw [h1, Set.mem_uIcc]
    rcases le_total (f 0) 0 with h | h
    · exact Or.inl ⟨h, by linarith⟩
    · exact Or.inr ⟨by linarith, h⟩
  obtain ⟨t, ht, h3⟩ := intermediate_value_uIcc (continuous_of_mem hf).continuousOn h2
  rw [Set.uIcc_of_le Real.two_pi_pos.le] at ht
  rcases ht.2.lt_or_eq with h | h
  · exact ⟨t, ⟨ht.1, h⟩, h3⟩
  · refine ⟨0, mem_zero, ?_⟩
    rw [h, h1] at h3
    linarith

theorem sin_half : (fun t : ℝ => Real.sin (t / 2)) ∈ H :=
  Submodule.subset_span ⟨1, odd_one, Or.inr (by simp)⟩

/-- `f(t) sin (t/2)` is an element of `T` other than `0`. -/
theorem times_sin {f : ℝ → ℝ} (hf : f ∈ H) (h0 : f ≠ 0) :
    ∃ g : Trig, g ≠ 0 ∧ ∀ t, fn g t = f t * Real.sin (t / 2) := by
  obtain ⟨g, hg⟩ := mul_mem hf sin_half
  obtain ⟨p, hp⟩ := mul_mem hf hf
  obtain ⟨q, hq⟩ := mul_mem sin_half sin_half
  have hp' (t : ℝ) : fn p t = f t * f t := congrFun hp t
  have hq' (t : ℝ) : fn q t = Real.sin (t / 2) * Real.sin (t / 2) := congrFun hq t
  have hg' (t : ℝ) : fn g t = f t * Real.sin (t / 2) := congrFun hg t
  refine ⟨g, fun e => ?_, hg'⟩
  have hp0 : p ≠ 0 := by
    rintro rfl
    refine h0 (funext fun t => ?_)
    have := hp' t
    simpa using this.symm
  have hq0 : q ≠ 0 := by
    rintro rfl
    have := hq' Real.pi
    simp at this
  refine mul_ne_zero hp0 hq0 (isRing.1 (funext fun t => ?_))
  have h1 := hg' t
  rw [e] at h1
  rw [map_mul, Pi.mul_apply, hp', hq']
  simp only [map_zero, Pi.zero_apply] at h1 ⊢
  linear_combination -(f t * Real.sin (t / 2)) * h1

theorem three_eq (t : ℝ) : three t = Real.sqrt 2 / 2 * (Real.sin (t / 2) * Real.cos (t / 2) *
    (Real.cos (t / 2) - Real.sin (t / 2))) := by
  rw [three, show (t - Real.pi / 2) / 2 = t / 2 - Real.pi / 4 by ring,
    show (t - Real.pi) / 2 = t / 2 - Real.pi / 2 by ring, Real.sin_sub, Real.sin_sub_pi_div_two,
    Real.cos_pi_div_four, Real.sin_pi_div_four]
  ring

theorem three_mem : three ∈ H := by
  have c1 : (fun t : ℝ => Real.cos ((1 : ℕ) * t / 2)) ∈ H :=
    Submodule.subset_span ⟨1, odd_one, Or.inl rfl⟩
  have s1 : (fun t : ℝ => Real.sin ((1 : ℕ) * t / 2)) ∈ H :=
    Submodule.subset_span ⟨1, odd_one, Or.inr rfl⟩
  have c3 : (fun t : ℝ => Real.cos ((3 : ℕ) * t / 2)) ∈ H :=
    Submodule.subset_span ⟨3, by decide, Or.inl rfl⟩
  have s3 : (fun t : ℝ => Real.sin ((3 : ℕ) * t / 2)) ∈ H :=
    Submodule.subset_span ⟨3, by decide, Or.inr rfl⟩
  have h := H.smul_mem (-(Real.sqrt 2 / 8)) (H.sub_mem (H.sub_mem (H.sub_mem c1 c3) s3) s1)
  convert h using 1
  ext t
  have e1 : ((1 : ℕ) : ℝ) * t / 2 = t / 2 := by push_cast; ring
  have e3 : ((3 : ℕ) : ℝ) * t / 2 = 3 * (t / 2) := by push_cast; ring
  simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul, e1, e3]
  rw [three_eq, Real.cos_three_mul, Real.sin_three_mul]
  have h1 := Real.sin_sq_add_cos_sq (t / 2)
  linear_combination -(Real.sqrt 2 / 2) * (Real.cos (t / 2) - Real.sin (t / 2)) * h1

theorem sin_zero {t c : ℝ} (ht : t ∈ Set.Ico 0 (2 * Real.pi)) (hc : c ∈ Set.Ico 0 (2 * Real.pi)) :
    Real.sin ((t - c) / 2) = 0 ↔ t = c := by
  rw [Real.sin_eq_zero_iff_of_lt_of_lt (by linarith [ht.1, hc.2]) (by linarith [ht.2, hc.1])]
  constructor <;> intro h <;> linarith

/-- `T = Trig` is the ring of the functions that are generated by the real constants, `cos` and `sin`
(`IsRing`), and `H` is the set of the finite sums of terms `a cos (kt/2) + b sin (kt/2)` with odd
`k ≥ 1`. Every `f` in `H` has `f(t + 2π) = -f(t)`, the product of two functions in `H` lies in `T`, and
every `f` in `H` is `0` somewhere in `[0, 2π)`. For `f ≠ 0` in `H` the function `f(t) sin (t/2)` is an
element of `T` other than `0`, the list of its zeros on the circle, each as often as it occurs, has an even
number of members, and if one zero at `t = 0` is taken away, an odd number is left. The function
`h = sin (t/2) sin ((t - π/2)/2) sin ((t - π)/2)` lies in `H`, and its zeros in `[0, 2π)` are `0`, `π/2`
and `π`. Moreover `sin t cos t = -4 h(t) sin ((t - 3π/2)/2)` and
`sin t (cos t + sin t - 1) = 4√2 h(t) sin (t/2)`. -/
theorem certificate :
    IsRing ∧
    (∀ f ∈ H, ∀ t, f (t + 2 * Real.pi) = -f t) ∧
    (∀ f ∈ H, ∀ g ∈ H, ∃ p : Trig, ∀ t, fn p t = f t * g t) ∧
    (∀ f ∈ H, ∃ t ∈ Set.Ico 0 (2 * Real.pi), f t = 0) ∧
    (∀ f ∈ H, f ≠ 0 → ∃ g : Trig, g ≠ 0 ∧ (∀ t, fn g t = f t * Real.sin (t / 2)) ∧
      ∃ S, RealZeros g S ∧ Even S.card ∧ 0 ∈ S ∧ Odd (S.erase 0).card) ∧
    three ∈ H ∧
    (∀ t ∈ Set.Ico 0 (2 * Real.pi), three t = 0 ↔ t = 0 ∨ t = Real.pi / 2 ∨ t = Real.pi) ∧
    (∀ t, Real.sin t * Real.cos t = -4 * (three t * Real.sin ((t - 3 * Real.pi / 2) / 2))) ∧
    ∀ t, Real.sin t * (Real.cos t + Real.sin t - 1) =
      4 * Real.sqrt 2 * (three t * Real.sin (t / 2)) := by
  have r2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  have dbl (t : ℝ) : Real.sin t = 2 * Real.sin (t / 2) * Real.cos (t / 2) ∧
      Real.cos t = 2 * Real.cos (t / 2) ^ 2 - 1 := by
    rw [← Real.sin_two_mul, ← Real.cos_two_mul, mul_div_cancel₀ t two_ne_zero]
    exact ⟨rfl, rfl⟩
  refine ⟨isRing, fun f hf => turn hf, fun f hf g hg => ?_, fun f => exists_zero, fun f hf h0 => ?_,
    three_mem, fun t ht => ?_, fun t => ?_, fun t => ?_⟩
  · obtain ⟨p, hp⟩ := mul_mem hf hg
    exact ⟨p, congrFun hp⟩
  · obtain ⟨g, hg, e⟩ := times_sin hf h0
    choose! θ hθ using fun (a : ℂ) (ha : ‖a‖ = 1) => exists_pt ha
    have hS : ∀ t ∈ (circ (zeros g)).map θ, t ∈ Set.Ico 0 (2 * Real.pi) := fun t ht => by
      obtain ⟨a, ha, rfl⟩ := Multiset.mem_map.mp ht
      exact (hθ a (mem_circ.mp ha).2).1
    have hz : RealZeros g ((circ (zeros g)).map θ) := by
      rw [realZeros_iff hg hS, Multiset.map_map]
      conv_lhs => rw [← Multiset.map_id (circ (zeros g))]
      exact Multiset.map_congr rfl fun a ha => (hθ a (mem_circ.mp ha).2).2.symm
    have he := even_card hz
    have hm : (0 : ℝ) ∈ (circ (zeros g)).map θ := by
      have h1 : pt 0 ∈ circ (zeros g) := by
        refine (mem_circ_zeros hg 0).mpr ?_
        rw [← fn_apply, e]
        simp
      have h2 := hθ (pt 0) (norm_pt 0)
      rw [← pt_inj h2.1 mem_zero h2.2]
      exact Multiset.mem_map_of_mem θ h1
    refine ⟨g, hg, e, _, hz, he, hm, ?_⟩
    have h1 := Multiset.card_erase_add_one hm
    rw [← h1, Nat.even_add_one, Nat.not_even_iff_odd] at he
    exact he
  · have h1 := sin_zero ht mem_zero
    rw [sub_zero] at h1
    rw [three, mul_eq_zero, mul_eq_zero, h1, sin_zero ht mem_half, sin_zero ht mem_pi, or_assoc]
  · have h1 : Real.sin ((t - 3 * Real.pi / 2) / 2) =
        -(Real.sqrt 2 / 2) * (Real.sin (t / 2) + Real.cos (t / 2)) := by
      rw [show (t - 3 * Real.pi / 2) / 2 = t / 2 - Real.pi / 4 - Real.pi / 2 by ring,
        Real.sin_sub_pi_div_two, Real.cos_sub, Real.cos_pi_div_four, Real.sin_pi_div_four]
      ring
    rw [h1, three_eq, (dbl t).1, (dbl t).2]
    have h2 := Real.sin_sq_add_cos_sq (t / 2)
    set s := Real.sin (t / 2)
    set c := Real.cos (t / 2)
    linear_combination (-(s * c * (c - s) * (s + c))) * r2 + 2 * s * c * h2
  · rw [three_eq, (dbl t).1, (dbl t).2]
    have h2 := Real.sin_sq_add_cos_sq (t / 2)
    set s := Real.sin (t / 2)
    set c := Real.cos (t / 2)
    linear_combination (-2 * (s * c * (c - s) * s)) * r2 + 4 * s * c * h2

end

end Arche.Developments.OddNumber.Claim6
