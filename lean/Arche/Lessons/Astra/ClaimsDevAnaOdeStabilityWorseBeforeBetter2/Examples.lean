import Mathlib
namespace Arche.Lessons.Astra.ClaimsDevAnaOdeStabilityWorseBeforeBetter2.Examples
open Real Topology Filter Set

def Q (x y : ℝ) := x^2 + 10*x*y + 51*y^2
def sq (x y : ℝ) := x^2+y^2

def solves (f g : ℝ → ℝ → ℝ) (x y : ℝ → ℝ) : Prop :=
  ∀ t ∈ Ici (0:ℝ), HasDerivWithinAt x (f (x t) (y t)) (Ici 0) t ∧
    HasDerivWithinAt y (g (x t) (y t)) (Ici 0) t

def Claim : Prop :=
  (∀ x y, x ≠ 0 ∨ y ≠ 0 → 0 < sq x y ∧ 0 < Q x y) ∧
  (∀ x y, solves (fun _ b => -b) (fun a _ => a) x y →
    ∀ t ≥ 0, sq (x t) (y t) = sq (x 0) (y 0)) ∧
  (∃ x y, solves (fun _ b => -b) (fun a _ => a) x y ∧
    ¬ Tendsto (fun t => sq (x t) (y t)) atTop (𝓝 0)) ∧
  (∀ x y, solves (fun a b => -a+10*b) (fun _ b => -b) x y →
    AntitoneOn (fun t => Q (x t) (y t)) (Ici 0)) ∧
  (∃ x y, solves (fun a b => -a+10*b) (fun _ b => -b) x y ∧
    sq (x 0) (y 0) < sq (x 1) (y 1))

lemma falls (f d : ℝ → ℝ) (h : ∀ t ∈ Ici (0:ℝ), HasDerivWithinAt f (d t) (Ici 0) t)
    (hd : ∀ t, d t ≤ 0) : AntitoneOn f (Ici 0) := by
  have df : DifferentiableOn ℝ f (Ici 0) := fun t ht => (h t ht).differentiableWithinAt
  apply antitoneOn_of_deriv_nonpos (convex_Ici _) df.continuousOn (df.mono interior_subset)
  intro t ht
  rw [((h t (interior_subset ht)).hasDerivAt (mem_interior_iff_mem_nhds.mp ht)).deriv]
  exact hd t

theorem examples : Claim := by
  refine ⟨?_,?_,⟨cos,sin,?_,?_⟩,?_,⟨fun t => 10*t*exp (-t),fun t => exp (-t),?_,?_⟩⟩
  · intro x y h
    unfold sq Q
    rcases h with hx|hy
    · constructor <;> nlinarith [sq_pos_of_ne_zero hx,sq_nonneg (x+10*y),sq_nonneg y]
    · constructor <;> nlinarith [sq_pos_of_ne_zero hy,sq_nonneg (x+5*y),sq_nonneg x]
  · intro x y h t ht
    let f := fun s => sq (x s) (y s)
    have e : ∀ s ∈ Ici (0:ℝ), HasDerivWithinAt f 0 (Ici 0) s := by
      intro s hs
      obtain ⟨a,b⟩ := h s hs
      unfold f sq
      convert (a.pow 2).add (b.pow 2) using 1
      ring
    have u := falls f (fun _ => 0) e (fun _ => le_rfl)
    have v := falls (-f) (fun _ => -0) (fun s hs => (e s hs).neg) (by simp)
    exact le_antisymm (u ((show (0:ℝ) ∈ Ici 0 by simp)) ht ht) (neg_le_neg_iff.mp (v (show (0:ℝ) ∈ Ici 0 by simp) ht ht))
  · exact fun t _ => ⟨(hasDerivAt_cos t).hasDerivWithinAt,(hasDerivAt_sin t).hasDerivWithinAt⟩
  · intro h
    simp only [sq,cos_sq_add_sin_sq] at h
    exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds h)
  · intro x y h
    apply falls _ (fun t => -2*sq (x t) (y t))
    · intro t ht
      obtain ⟨a,b⟩ := h t ht
      unfold Q sq
      convert ((a.pow 2).add ((a.const_mul 10).mul b)).add ((b.pow 2).const_mul 51) using 1
      ring
    · intro t; unfold sq; nlinarith [sq_nonneg (x t),sq_nonneg (y t)]
  · intro t _
    have e := (hasDerivAt_id' t).neg.exp
    constructor
    · apply HasDerivAt.hasDerivWithinAt
      convert ((hasDerivAt_id' t).const_mul 10).mul e using 1
      simp only [Pi.neg_apply]
      ring
    · simpa using e.hasDerivWithinAt (s := Ici 0)
  · simp only [sq,neg_zero,exp_zero,mul_zero,mul_one,zero_pow (by decide : 2 ≠ 0),
      zero_add,one_pow,exp_neg]
    have h : (1:ℝ)/3 < (exp 1)⁻¹ := by
      rw [one_div]
      exact (inv_lt_inv₀ (by norm_num) (exp_pos _)).mpr (by linarith [exp_one_lt_d9])
    nlinarith [sq_nonneg ((exp 1)⁻¹)]

end Arche.Lessons.Astra.ClaimsDevAnaOdeStabilityWorseBeforeBetter2.Examples
