import Arche.Lessons.SumsOfSquares.Minkowski

noncomputable section
open Finset
namespace Arche.Lessons.Astra.ClaimsMeasure1.Disc
set_option autoImplicit false

open MeasureTheory Matrix Set Real
open Arche.Lessons.SumsOfSquares.Minkowski

abbrev Plane := EuclideanSpace ℝ (Fin 2)
def disc (p : ℕ) := Metric.ball (0 : Plane) (√(3/2*p))

lemma area (p : ℕ) (hp : 0 < p) :
    ENNReal.ofReal (p : ℝ) * 2^2 < volume (disc p) := by
  have pp : (0:ℝ) < p := by exact_mod_cast hp
  unfold disc
  rw [EuclideanSpace.volume_ball, Fintype.card_fin,
    ← ENNReal.ofReal_pow (by positivity), Real.sq_sqrt (by positivity),
    Real.sq_sqrt Real.pi_pos.le, ← ENNReal.ofReal_mul (by positivity)]
  norm_num
  have big : ENNReal.ofReal ((p:ℝ)*4) < ENNReal.ofReal (3/2*p*Real.pi) :=
    (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr (by nlinarith [Real.pi_gt_three])
  rw [ENNReal.ofReal_mul (by positivity : 0 ≤ (3/2:ℝ)*p), ENNReal.ofReal_mul (by positivity : 0 ≤ (3/2:ℝ))] at big
  simpa using big

/-- Apply the lattice theorem with basis (1,u),(0,p) to the disc itself. -/
theorem point (p : ℕ) (hp : 0 < p) (u : ℤ) (hu : (p:ℤ) ∣ u^2+1) :
    ∃ x y : ℤ, (x,y) ≠ (0,0) ∧ (p:ℤ) ∣ y-u*x ∧
      !₂[(x:ℝ),(y:ℝ)] ∈ disc p ∧ x^2+y^2 = (p:ℤ) := by
  let M : Matrix (Fin 2) (Fin 2) ℝ := !![1,0;u,p]
  have det : M.det = p := by simp [M,det_fin_two]
  have pp : (0:ℝ) < p := by exact_mod_cast hp
  let T := (WithLp.linearEquiv 2 ℝ (Fin 2 → ℝ)).symm
  have meas := PiLp.volume_preserving_toLp (Fin 2)
  have he : volume (T ⁻¹' disc p) = volume (disc p) :=
    meas.measure_preimage measurableSet_ball.nullMeasurableSet
  have neg : ∀ x ∈ T ⁻¹' disc p, -x ∈ T ⁻¹' disc p := by
    intro x hx
    simpa [Set.mem_preimage, disc, Metric.mem_ball, dist_zero_right] using hx
  obtain ⟨z,hz,hD⟩ := minkowski (by decide : 1 ≤ 2) M (by rw [det]; positivity)
    (T ⁻¹' disc p) (meas.measurable measurableSet_ball) neg
    ((convex_ball _ _).linear_preimage T.toLinearMap)
    (by rw [he,det,abs_of_pos pp]; exact area p hp)
  let x := z 0
  let y := u*x+(p:ℤ)*z 1
  let v : Plane := !₂[(x:ℝ),(y:ℝ)]
  have ev : T (M *ᵥ fun i => (z i : ℝ)) = v := by
    ext i
    fin_cases i <;> simp [M,T,v,x,y,Fin.sum_univ_two,dotProduct]
  have mem : v ∈ disc p := ev ▸ (show T (M *ᵥ fun i => (z i : ℝ)) ∈ disc p from hD)
  have ne : v ≠ 0 := ev ▸ T.map_ne_zero_iff.mpr hz
  have pos := norm_pos_iff.mpr ne
  have lt : ‖v‖ < √(3/2*p) := by simpa [disc,Metric.mem_ball] using mem
  have eq : ‖v‖^2 = (x:ℝ)^2 + (y:ℝ)^2 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp [Real.norm_eq_abs,v,Fin.sum_univ_two]
  have bound : 0 < x^2+y^2 ∧ x^2+y^2 < 2*(p:ℤ) := by
    have H : 0 < (x:ℝ)^2+(y:ℝ)^2 ∧ (x:ℝ)^2+(y:ℝ)^2 < 2*p := by
      rw [← eq]
      exact ⟨sq_pos_of_pos pos, lt_trans ((Real.lt_sqrt pos.le).mp lt) (by linarith)⟩
    exact_mod_cast H
  have hy : (p:ℤ) ∣ y-u*x := ⟨z 1, by unfold y; ring⟩
  have dv : (p:ℤ) ∣ x^2+y^2 := by
    rw [show x^2+y^2 = (u^2+1)*x^2 + (y-u*x)*(y+u*x) by ring]
    exact dvd_add (dvd_mul_of_dvd_left hu _) (dvd_mul_of_dvd_left hy _)
  refine ⟨x,y,?_,hy,mem,?_⟩
  · intro h
    simp only [Prod.mk.injEq] at h
    simp [h.1,h.2] at bound
  obtain ⟨q,hq⟩ := dv
  rw [hq] at bound
  have qp : (0:ℤ) < p := by omega
  have qp' : 0 < q := pos_of_mul_pos_right bound.1 qp.le
  have qlt : q < 2 := lt_of_mul_lt_mul_left (by linarith [bound.2] : (p:ℤ)*q < p*2) qp.le
  rw [hq,show q=1 by omega,mul_one]

theorem certificate (p : ℕ) (hp : p.Prime) (h : p%4 = 1) :
    (∃ u : ℤ, (p:ℤ) ∣ u^2+1) ∧
    ENNReal.ofReal (p : ℝ) * 2^2 < volume (disc p) ∧
    ∀ u : ℤ, (p:ℤ) ∣ u^2+1 →
      ∃ x y : ℤ, (x,y) ≠ (0,0) ∧ (p:ℤ) ∣ y-u*x ∧
        !₂[(x:ℝ),(y:ℝ)] ∈ disc p ∧ x^2+y^2 = (p:ℤ) := by
  refine ⟨?_, area p hp.pos, point p hp.pos⟩
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨u,hu⟩ := (ZMod.exists_sq_eq_neg_one_iff (p := p)).mpr (by omega)
  refine ⟨u.val, ?_⟩
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
  simp [sq,← hu]

end Arche.Lessons.Astra.ClaimsMeasure1.Disc
