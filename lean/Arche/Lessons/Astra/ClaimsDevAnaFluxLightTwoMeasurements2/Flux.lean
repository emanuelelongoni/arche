import Mathlib

namespace Arche.Lessons.Astra.ClaimsDevAnaFluxLightTwoMeasurements2.Flux

open Real MeasureTheory

abbrev V := ℝ × ℝ × ℝ
abbrev Field := ℝ → ℝ → ℝ → ℝ → V

/-- All four variables, in order t, x, y, z. -/
def Smooth (F : Field) : Prop :=
  ContDiff ℝ 1 (fun p : ℝ × V => F p.1 p.2.1 p.2.2.1 p.2.2.2)

noncomputable def divF (F : Field) (t x y z : ℝ) : ℝ :=
  deriv (fun u => (F t u y z).1) x + deriv (fun u => (F t x u z).2.1) y +
    deriv (fun u => (F t x y u).2.2) z

noncomputable def curl (F : Field) (t x y z : ℝ) : V :=
  (deriv (fun u => (F t x u z).2.2) y - deriv (fun u => (F t x y u).2.1) z,
   deriv (fun u => (F t x y u).1) z - deriv (fun u => (F t u y z).2.2) x,
   deriv (fun u => (F t u y z).2.1) x - deriv (fun u => (F t x u z).1) y)

noncomputable def dt (F : Field) (t x y z : ℝ) : V :=
  deriv (fun u => F u x y z) t

def Vacuum (ε μ : ℝ) (E B : Field) : Prop :=
  Smooth E ∧ Smooth B ∧ ∀ t x y z : ℝ,
    divF E t x y z = 0 ∧ divF B t x y z = 0 ∧
    curl E t x y z = -dt B t x y z ∧ curl B t x y z = (ε * μ) • dt E t x y z

/-- Work on the fixed unit circle in the xy plane, parametrized counterclockwise. -/
noncomputable def work (F : Field) (t : ℝ) : ℝ :=
  ∫ u in (0:ℝ)..2 * π, (F t (cos u) (sin u) 0).1 * deriv cos u +
    (F t (cos u) (sin u) 0).2.1 * deriv sin u

private def twisted (a : ℝ) : Field := fun t x y _ => (-y, x, a*t)

private lemma smooth (a : ℝ) : Smooth (twisted a) := by
  unfold Smooth twisted
  fun_prop

private lemma time (a t x y z : ℝ) : dt (twisted a) t x y z = (0,0,a) := by
  have ha := (hasDerivAt_id' t).const_mul a
  simpa [dt, twisted, one_mul] using
    ((hasDerivAt_const t (-y)).prodMk ((hasDerivAt_const t x).prodMk ha)).deriv

private lemma around (a t : ℝ) : work (twisted a) t = 2 * π := by
  simp [work, twisted, Real.deriv_sin, Real.deriv_cos, ← sq, Real.sin_sq_add_cos_sq]

/-- Apply the two integral laws on any fixed closed ball, then exhibit a
smooth vacuum solution for which both works are nonzero on the same circle. -/
theorem certificate (ε μ : ℝ) (hε : 0 < ε) (hμ : 0 < μ) :
    (∀ (K : Set V) (ρ : V → ℝ) (ΦE ΦB : ℝ),
      MeasurableSet K → (∀ p ∈ K, ρ p = 0) → ΦE = (1/ε) * ∫ p in K, ρ p → ΦB = 0 → ΦE = 0 ∧ ΦB = 0) ∧
    (∃ E B : Field, Vacuum ε μ E B ∧ ∀ t, work E t ≠ 0 ∧ work B t ≠ 0) := by
  constructor
  · intro K ρ ΦE ΦB hK hρ hE hB
    have hz : ∫ p in K, ρ p = 0 := by
      rw [setIntegral_congr_fun hK (g := fun _ => 0) hρ]
      simp
    exact ⟨by rw [hE, hz, mul_zero], hB⟩
  · refine ⟨twisted (2/(ε*μ)), twisted (-2), ⟨smooth _, smooth _, ?_⟩, ?_⟩
    · intro t x y z
      rw [time, time]
      simp [divF, curl, twisted, Prod.ext_iff]
      field_simp
      norm_num
    · intro t
      rw [around, around]
      exact ⟨by positivity, by positivity⟩

end Arche.Lessons.Astra.ClaimsDevAnaFluxLightTwoMeasurements2.Flux
