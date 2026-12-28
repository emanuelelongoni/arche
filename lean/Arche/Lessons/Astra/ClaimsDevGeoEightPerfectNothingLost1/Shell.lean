import Arche.Lessons.Astra.ClaimsDevGeoEightPerfectNothingLost1.Mean
import Arche.Lessons.ModularForms.E8
import Arche.Lessons.Astra.ClaimsDevGeoEightPerfectNothingLost1.Poisson
import Arche.Lessons.Astra.ClaimsDevGeoEightPerfectNothingLost1.Sign

set_option autoImplicit false
namespace Arche.Lessons.Astra.ClaimsDevGeoEightPerfectNothingLost1.Shell
noncomputable section

open Shared Matrix Filter Topology
open Arche.Lessons.ModularForms.E8 (e8)
open Arche.Lessons.ModularForms.Poisson (r y)
open Arche.Lessons.ModularForms.ThetaInversion
open scoped FourierTransform RealInnerProductSpace
abbrev I := Fin 8
abbrev Z := I → ℤ

structure Perfect (f : E 8 → ℝ) (C : ℝ) : Prop where
  cont : Continuous f
  radial : Radial f
  decay : Decay C (lift f)
  decayFT : Decay C (𝓕 (lift f))
  outside : ∀ x, Real.sqrt 2 ≤ ‖x‖ → f x ≤ 0
  realFT : ∀ y, (𝓕 (lift f) y).im = 0
  nonneg : ∀ y, 0 ≤ (𝓕 (lift f) y).re
  pos : 0 < (𝓕 (lift f) 0).re
  eq : f 0 = (𝓕 (lift f) 0).re

private lemma vanish {u v : Z → ℂ} (hu : Summable u) (hv : Summable v)
    (e : ∑' i, u i = ∑' i, v i) (zero : (u 0).re = (v 0).re)
    (neg : ∀ i, i ≠ 0 → (u i).re ≤ 0) (pos : ∀ i, 0 ≤ (v i).re)
    (i : Z) (hi : i ≠ 0) : (u i).re = 0 ∧ (v i).re = 0 := by
  have hs : Summable (fun j => (v j - u j).re) := Complex.reCLM.summable (hv.sub hu)
  have nonneg (j : Z) : 0 ≤ (v j - u j).re := by
    rw [Complex.sub_re]
    by_cases h : j = 0
    · simp [h, zero]
    exact sub_nonneg.mpr ((neg j h).trans (pos j))
  have b := hs.le_tsum i (fun j _ => nonneg j)
  rw [← Complex.re_tsum (hv.sub hu), hv.tsum_sub hu, e, sub_self, Complex.zero_re,
    Complex.sub_re] at b
  constructor <;> linarith [neg i hi, pos i]

private lemma sq (v : I → ℝ) :
    ‖(WithLp.toLp 2 v : E 8)‖^2 = v ⬝ᵥ v := by
  simp [PiLp.norm_sq_eq_of_L2, dotProduct, sq_abs, ← pow_two]

private lemma short {A : Matrix I I ℝ} (h : EvenUnimodular A) (i : Z) (hi : i ≠ 0) :
    Real.sqrt 2 ≤ ‖(WithLp.toLp 2 (A *ᵥ r i) : E 8)‖ := by
  have det : IsUnit A.det := isUnit_iff_ne_zero.mpr (by intro e; simpa [e] using h.det)
  have ne : A *ᵥ r i ≠ 0 := by
    intro e
    have hh := mulVec_injective_of_isUnit (show IsUnit A by rwa [isUnit_iff_isUnit_det])
      (e.trans (mulVec_zero A).symm)
    apply hi
    ext j
    simpa [r] using congrFun hh j
  obtain ⟨k, hk⟩ := h.even (A *ᵥ r i) ⟨i, rfl⟩
  have hp := norm_pos_iff.mpr (show (WithLp.toLp 2 (A *ᵥ r i) : E 8) ≠ 0 by simpa using ne)
  have eq := (sq _).trans hk
  have kp : (0 : ℝ) < k := by nlinarith
  have one : (1 : ℝ) ≤ k := by
    have : 0 < k := by exact_mod_cast kp
    exact_mod_cast (show 1 ≤ k by omega)
  exact Real.sqrt_le_iff.mpr ⟨hp.le, by linarith⟩

private lemma repr {A : Matrix I I ℝ} (h : EvenUnimodular A) (m : ℕ) (hm : 1 ≤ m) :
    ∃ i j : Z, i ≠ 0 ∧ j ≠ 0 ∧
      ‖(WithLp.toLp 2 (A *ᵥ r i) : E 8)‖^2 = 2 * (m : ℝ) ∧
      ‖(WithLp.toLp 2 (y A j) : E 8)‖^2 = 2 * (m : ℝ) := by
  have count := e8.2.2.1 A h m hm
  have pos : 0 < Arche.Lessons.ModularForms.ThetaLattices.number (lattice A) m := by
    rw [count]
    exact Nat.mul_pos (by decide) (ArithmeticFunction.sigma_pos 3 m (by omega))
  obtain ⟨x, hx, ex⟩ := Set.nonempty_of_ncard_ne_zero pos.ne'
  have xd : x ∈ dual (lattice A) := by rw [selfDual A h.det h.int]; exact hx
  obtain ⟨j,hj⟩ := (dual_coords A x).mp xd
  obtain ⟨i,hi⟩ := hx
  change A *ᵥ r i = x at hi
  have det : IsUnit Aᵀ.det := by
    rw [det_transpose, isUnit_iff_ne_zero]
    intro e
    simpa [e] using h.det
  have ey : y A j = x := by
    change Aᵀ⁻¹ *ᵥ (castZ ∘ j) = x
    rw [hj, mulVec_mulVec, nonsing_inv_mul _ det, one_mulVec]
  have xn : x ≠ 0 := by
    intro e
    rw [e, zero_dotProduct] at ex
    have mp : (1:ℝ) ≤ m := by exact_mod_cast hm
    linarith
  have zz : r (0 : Z) = 0 := by ext; simp [r]
  refine ⟨i, j, ?_, ?_, by rw [sq, hi, ex], by rw [sq, ey, ex]⟩
  · intro e
    apply xn
    rw [← hi, e]
    simp [zz]
  · intro e
    apply xn
    rw [← ey, e]
    simp [y, zz]
variable {f : E 8 → ℝ} {C : ℝ}

lemma zeroes (h : Perfect f C) (m : ℕ) (hm : 1 ≤ m)
    (x : E 8) (hx : ‖x‖^2 = 2 * (m : ℝ)) :
    f x = 0 ∧ 𝓕 (lift f) x = 0 := by
  obtain ⟨A, -, hd⟩ := e8.1
  obtain ⟨i,j,hi,hj,ei,ej⟩ := repr hd m hm
  obtain ⟨hu,hv,he⟩ := Poisson.formula hd.det (Complex.continuous_ofReal.comp h.cont)
    h.decay h.decayFT
  have zz : r (0 : Z) = 0 := by ext; simp [r]
  have z := vanish hu hv he (by simp [y, zz, h.eq]; rfl)
    (fun k hk => h.outside _ (short hd k hk)) (fun k => h.nonneg _)
  constructor
  · rw [h.radial x _ ((sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (hx.trans ei.symm))]
    exact (z i hi).1
  · rw [Mean.radial f h.radial x _ ((sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (hx.trans ej.symm))]
    exact Complex.ext (z j hj).2 (h.realFT _)
theorem certificate (h : Perfect f C) (m : ℕ) (hm : 1 ≤ m) :
    (∀ x : E 8, ‖x‖^2 = 2 * (m : ℝ) → f x = 0 ∧ 𝓕 (lift f) x = 0) ∧
    ∀ e : E 8, ‖e‖ = 1 → ∀ d : ℝ,
      (2 ≤ m → HasDerivAt (fun s : ℝ => f (s • e)) d (Real.sqrt (2*m)) → d = 0) ∧
      (HasDerivAt (fun s : ℝ => (𝓕 (lift f) (s • e)).re) d (Real.sqrt (2*m)) → d = 0) := by
  refine ⟨zeroes h m hm, fun e he d => ?_⟩
  have z := zeroes h m hm (Real.sqrt (2*m) • e) (by
    rw [norm_smul, he, mul_one, Real.norm_eq_abs, sq_abs, Real.sq_sqrt (by positivity)])
  constructor
  · intro hm2 hd
    apply IsLocalMax.hasDerivAt_eq_zero _ hd
    have lt : Real.sqrt 2 < Real.sqrt (2*m) := by
      have : (2 : ℝ) ≤ m := by exact_mod_cast hm2
      exact Real.sqrt_lt_sqrt (by norm_num) (by linarith)
    filter_upwards [Ioi_mem_nhds lt] with s hs
    rw [z.1]
    apply h.outside
    rw [norm_smul, he, mul_one, Real.norm_eq_abs]
    exact (le_of_lt hs).trans (le_abs_self _)
  · intro hd
    apply IsLocalMin.hasDerivAt_eq_zero _ hd
    filter_upwards with s
    rw [z.2, Complex.zero_re]
    exact h.nonneg _

theorem slopes (h : Perfect f C) (e : E 8) (he : ‖e‖ = 1) (m m' : ℝ)
    (df : HasDerivAt (fun s : ℝ => f (s • e)) m (Real.sqrt 2))
    (dt : HasDerivAt (fun s : ℝ => (𝓕 (lift f) (s • e)).re) m' (Real.sqrt 2)) :
    let a := fun x => (f x + (𝓕 (lift f) x).re) / 2
    let b := fun x => (f x - (𝓕 (lift f) x).re) / 2
    m' = 0 ∧ HasDerivAt (fun s : ℝ => a (s • e)) (m / 2) (Real.sqrt 2) ∧
    HasDerivAt (fun s : ℝ => b (s • e)) (m / 2) (Real.sqrt 2) ∧ a ≠ 0 ∧ b ≠ 0 := by
  intro a b
  have zero := ((certificate h 1 le_rfl).2 e he m').2 (by simpa using dt)
  have pos : 0 < f 0 := h.eq.symm ▸ h.pos
  refine ⟨zero, ?_, ?_, ?_, ?_⟩
  · simpa only [zero, add_zero, a, Pi.add_apply] using (df.add dt).div_const 2
  · simpa only [zero, sub_zero, b, Pi.sub_apply] using (df.sub dt).div_const 2
  · intro eq
    have := congrFun eq 0
    simp only [a, Pi.zero_apply] at this
    linarith [h.pos]
  · intro eq
    apply Sign.not_self f h.cont pos h.outside h.nonneg
    funext x
    have := congrFun eq x
    simp only [b, Pi.zero_apply] at this
    exact Complex.ext (by simp only [lift, Complex.ofReal_re]; linarith) (h.realFT x)

end
end Arche.Lessons.Astra.ClaimsDevGeoEightPerfectNothingLost1.Shell
