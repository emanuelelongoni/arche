import Mathlib
open Real Set
namespace Arche.Lessons.Astra.ClaimsDevAnaOdeConstantCoefficientsTheLostSolution2.Push

def Sol (g y v : ℝ → ℝ) : Prop :=
  ∀ t ∈ Ici (0:ℝ), HasDerivWithinAt y (v t) (Ici 0) t ∧
    HasDerivWithinAt v (g t - 4*y t) (Ici 0) t

def Bounded (y : ℝ → ℝ) := ∃ B : ℝ, ∀ t ≥ 0, |y t| ≤ B

lemma compare {g y v z w : ℝ → ℝ} (hy : Sol g y v) (hz : Sol g z w) :
    Bounded y ↔ Bounded z := by
  let E (s : ℝ) := (v s - w s)^2 + 4*(y s - z s)^2
  have hd (s : ℝ) (hs : s ∈ Ici (0:ℝ)) : HasDerivWithinAt E 0 (Ici 0) s := by
    have d := (((hy s hs).2.sub (hz s hs).2).pow 2).add
      ((((hy s hs).1.sub (hz s hs).1).pow 2).const_mul 4)
    convert d using 1
    norm_num
    ring
  have bound (s : ℝ) (hs : 0 ≤ s) : |y s - z s| ≤ Real.sqrt (E 0) := by
    have he : E s = E 0 := (convex_Ici (0:ℝ)).is_const_of_fderivWithin_eq_zero
      (𝕜 := ℝ) (fun t ht => (hd t ht).differentiableWithinAt)
      (fun t ht => by
        rw [(hd t ht).hasFDerivWithinAt.fderivWithin (uniqueDiffOn_Ici _ t ht)]
        simp) hs le_rfl
    apply Real.le_sqrt_of_sq_le
    rw [sq_abs,← he]
    unfold E
    nlinarith [sq_nonneg (v s - w s)]
  constructor
  · rintro ⟨B,hB⟩
    refine ⟨B+Real.sqrt (E 0),fun t ht => ?_⟩
    rw [abs_le]
    have a := abs_le.mp (hB t ht)
    have b := abs_le.mp (bound t ht)
    constructor <;> linarith
  · rintro ⟨B,hB⟩
    refine ⟨B+Real.sqrt (E 0),fun t ht => ?_⟩
    rw [abs_le]
    have a := abs_le.mp (hB t ht)
    have b := abs_le.mp (bound t ht)
    constructor <;> linarith

lemma cosSol : Sol Real.cos (fun t => cos t / 3) (fun t => -sin t / 3) := by
  intro t _
  refine ⟨((hasDerivAt_cos t).div_const _).hasDerivWithinAt,?_⟩
  convert ((hasDerivAt_sin t).neg.div_const 3).hasDerivWithinAt using 1
  ring

lemma constSol : Sol (fun _ => 1) (fun _ => 1/4) (fun _ => 0) := by
  intro t _
  norm_num
  exact ⟨(hasDerivAt_const _ _).hasDerivWithinAt,(hasDerivAt_const _ _).hasDerivWithinAt⟩

lemma sinSol : Sol (fun t => sin (2*t)) (fun t => -(t*cos (2*t))/4)
    (fun t => -(cos (2*t) + t*(-sin (2*t)*2))/4) := by
  intro t _
  have d := hasDerivAt_id' t
  have dc := (d.const_mul 2).cos
  have ds := (d.const_mul 2).sin
  constructor
  · convert ((d.fun_mul dc).neg.div_const 4).hasDerivWithinAt using 1
    simp
  · convert ((dc.fun_add (d.fun_mul (ds.neg.mul_const 2))).neg.div_const 4).hasDerivWithinAt using 1
    ring

lemma sqSol : Sol (fun t => cos t ^ 2) (fun t => 1/8+t*sin (2*t)/8)
    (fun t => (sin (2*t) + t*(cos (2*t)*2))/8) := by
  intro t _
  have d := hasDerivAt_id' t
  have dc := (d.const_mul 2).cos
  have ds := (d.const_mul 2).sin
  constructor
  · convert (((d.fun_mul ds).div_const 8).const_add (1/8)).hasDerivWithinAt using 1
    simp
  · convert ((ds.fun_add (d.fun_mul (dc.mul_const 2))).div_const 8).hasDerivWithinAt using 1
    rw [cos_two_mul]
    ring
