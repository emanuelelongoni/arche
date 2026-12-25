import Arche.Developments.FourCorners.Basic
import Arche.Lessons.First.W5Linearise.Symmetric

set_option autoImplicit false

/-!
Certificate for the claim `m5` of `dev.ana.linearise.symmetric.four-corners`, stated in the section
"A test for prescribed slopes".

`form p q` is the linear map that takes the step `(h, k)` to `p h + q k`.
-/

namespace Arche.Developments.FourCorners.Claim5

open Basic Arche.Lessons.First.W5Linearise

/-- The round disc about `c` with the radius `r`. -/
def disc (c : ℝ × ℝ) (r : ℝ) : Set (ℝ × ℝ) := {z | (z.1 - c.1) ^ 2 + (z.2 - c.2) ^ 2 < r ^ 2}

theorem isOpen_disc (c : ℝ × ℝ) (r : ℝ) : IsOpen (disc c r) :=
  isOpen_lt (by fun_prop) continuous_const

/-- The partial derivatives of a function with the derivative `p h + q k` are `p` and `q`. -/
theorem partials {f : ℝ × ℝ → ℝ} {p q : ℝ} {z : ℝ × ℝ} (h : HasFDerivAt f (form p q) z) :
    HasDerivAt (fun s => f (s, z.2)) p z.1 ∧ HasDerivAt (fun s => f (z.1, s)) q z.2 := by
  have l1 : HasDerivAt (fun s : ℝ => (s, z.2)) ((1, 0) : ℝ × ℝ) z.1 :=
    (hasDerivAt_id' z.1).prodMk (hasDerivAt_const z.1 z.2)
  have l2 : HasDerivAt (fun s : ℝ => (z.1, s)) ((0, 1) : ℝ × ℝ) z.2 :=
    (hasDerivAt_const z.2 z.1).prodMk (hasDerivAt_id' z.2)
  exact ⟨(HasFDerivAt.comp_hasDerivAt z.1 (f := fun s : ℝ => (s, z.2)) h l1).congr_deriv
      (by simp [form_apply]),
    (HasFDerivAt.comp_hasDerivAt z.2 (f := fun s : ℝ => (z.1, s)) h l2).congr_deriv
      (by simp [form_apply])⟩

/-- The test. -/
theorem test {U : Set (ℝ × ℝ)} (hU : IsOpen U) {p q px py qx qy f : ℝ × ℝ → ℝ}
    (hpx : ∀ z ∈ U, HasDerivAt (fun s => p (s, z.2)) (px z) z.1)
    (hpy : ∀ z ∈ U, HasDerivAt (fun s => p (z.1, s)) (py z) z.2)
    (hqx : ∀ z ∈ U, HasDerivAt (fun s => q (s, z.2)) (qx z) z.1)
    (hqy : ∀ z ∈ U, HasDerivAt (fun s => q (z.1, s)) (qy z) z.2)
    (cpx : ContinuousOn px U) (cpy : ContinuousOn py U) (cqx : ContinuousOn qx U)
    (cqy : ContinuousOn qy U) (hf : ∀ z ∈ U, HasFDerivAt f (form (p z) (q z)) z) {z : ℝ × ℝ}
    (hz : z ∈ U) : py z = qx z := by
  have dp := hasFDerivAt_of_partials hU hpx hpy cpx cpy hz
  have dq := hasFDerivAt_of_partials hU hqx hqy cqx cqy hz
  -- so `g = p h + q k` is differentiable at `z`
  have dg := (dp.smul_const (ContinuousLinearMap.fst ℝ ℝ ℝ)).add
    (dq.smul_const (ContinuousLinearMap.snd ℝ ℝ ℝ))
  -- and its derivative is symmetric
  simpa [form_apply] using (Symmetric.symmetric hU hz hf dg).1 (0, 1) (1, 0)

/-- The claim `m5`. -/
theorem certificate :
    -- the test on an open set, for `p` and `q` with continuous partial derivatives
    (∀ (U : Set (ℝ × ℝ)) (p q px py qx qy f : ℝ × ℝ → ℝ), IsOpen U →
      (∀ z ∈ U, HasDerivAt (fun s => p (s, z.2)) (px z) z.1) →
      (∀ z ∈ U, HasDerivAt (fun s => p (z.1, s)) (py z) z.2) →
      (∀ z ∈ U, HasDerivAt (fun s => q (s, z.2)) (qx z) z.1) →
      (∀ z ∈ U, HasDerivAt (fun s => q (z.1, s)) (qy z) z.2) →
      ContinuousOn px U → ContinuousOn py U → ContinuousOn qx U → ContinuousOn qy U →
      (∀ z ∈ U, HasFDerivAt f (form (p z) (q z)) z) →
      ∀ z ∈ U,
        -- `p` and `q` are the partial derivatives of `f`
        HasDerivAt (fun s => f (s, z.2)) (p z) z.1 ∧ HasDerivAt (fun s => f (z.1, s)) (q z) z.2 ∧
        py z = qx z) ∧
    -- for `p = -y` and `q = x` the two numbers are `-1` and `1`
    (∀ z : ℝ × ℝ, HasDerivAt (fun s : ℝ => -s) (-1) z.2 ∧ HasDerivAt (fun s : ℝ => s) 1 z.1) ∧
    -- so `-y h + x k` is on no disc the derivative of a function
    (∀ (c : ℝ × ℝ) (r : ℝ), 0 < r →
      ¬ ∃ f : ℝ × ℝ → ℝ, ∀ z ∈ disc c r, HasFDerivAt f (form (-z.2) z.1) z) := by
  refine ⟨fun U p q px py qx qy f hU h1 h2 h3 h4 c1 c2 c3 c4 hf z hz =>
    ⟨(partials (hf z hz)).1, (partials (hf z hz)).2, test hU h1 h2 h3 h4 c1 c2 c3 c4 hf hz⟩,
    fun z => ⟨hasDerivAt_neg z.2, hasDerivAt_id' z.1⟩, ?_⟩
  rintro c r hr ⟨f, hf⟩
  have hc : c ∈ disc c r := by
    change (c.1 - c.1) ^ 2 + (c.2 - c.2) ^ 2 < r ^ 2
    simpa using pow_pos hr 2
  have := test (isOpen_disc c r) (p := fun z => -z.2) (q := fun z => z.1) (px := fun _ => 0)
    (py := fun _ => -1) (qx := fun _ => 1) (qy := fun _ => 0)
    (fun z _ => hasDerivAt_const z.1 (-z.2)) (fun z _ => hasDerivAt_neg z.2)
    (fun z _ => hasDerivAt_id' z.1) (fun z _ => hasDerivAt_const z.2 z.1)
    continuousOn_const continuousOn_const continuousOn_const continuousOn_const hf hc
  norm_num at this

end Arche.Developments.FourCorners.Claim5
