import Arche.Lessons.Quaternions.RotationReflections

open Quaternion Arche.Lessons.Quaternions.RotationReflections

namespace Arche.Lessons.Astra.ClaimsDevAnaSphereOneFactorHalfAGlobe2.Rules

noncomputable section

abbrev Sphere := {x : ℍ // Axis x}
abbrev Signal := C(Sphere, ℂ)

def X : Signal := ⟨fun v => (v.val.imI : ℂ),
  Complex.continuous_ofReal.comp (Quaternion.continuous_imI.comp continuous_subtypeVal)⟩
def Y : Signal := ⟨fun v => (v.val.imJ : ℂ),
  Complex.continuous_ofReal.comp (Quaternion.continuous_imJ.comp continuous_subtypeVal)⟩
def Z : Signal := ⟨fun v => (v.val.imK : ℂ),
  Complex.continuous_ofReal.comp (Quaternion.continuous_imK.comp continuous_subtypeVal)⟩

def turnPoints (q : U) : C(Sphere, Sphere) where
  toFun v := ⟨act q.val v.val, mapsAxis q.property v.property⟩
  continuous_toFun := by
    have mul₁ : Continuous (fun v : Sphere => q.val * v.val) :=
      continuous_const.mul continuous_subtypeVal
    have mul₂ : Continuous (fun v : Sphere => act q.val v.val) :=
      mul₁.mul continuous_const
    exact mul₂.subtype_mk _

def TurnEquivariant (T : Signal →ₗ[ℂ] Signal) : Prop :=
  ∀ (q : U) (f : Signal), T (f.comp (turnPoints q)) = (T f).comp (turnPoints q)

def east : Sphere := ⟨I, rfl, by rw [unitSq, normSq_def']; norm_num [I]⟩
def north : Sphere := ⟨K, rfl, by rw [unitSq, normSq_def']; norm_num [K]⟩
def aboveY : Sphere := ⟨J, rfl, by rw [unitSq, normSq_def']; norm_num [J]⟩

private def xHalf : U := ⟨I, east.property.2⟩

private theorem flipZ : Z.comp (turnPoints xHalf) = -Z := by
  ext v
  change ((act I v.val).imK : ℂ) = -(v.val.imK : ℂ)
  norm_num [act, I, Quaternion.imK_mul, Quaternion.imJ_mul, Quaternion.imI_mul,
    Quaternion.re_mul]

theorem new_order : ¬ ∃ T : Signal →ₗ[ℂ] Signal, TurnEquivariant T ∧ T (Z ^ 2) = Z := by
  rintro ⟨T, eqv, h⟩
  have invariant : (Z ^ 2).comp (turnPoints xHalf) = Z ^ 2 := by
    ext v
    have e := congrArg (fun f : Signal => f v) flipZ
    change (Z (turnPoints xHalf v)) ^ 2 = (Z v) ^ 2
    change Z (turnPoints xHalf v) = -(Z v) at e
    rw [e, neg_sq]
  have e := eqv xHalf (Z ^ 2)
  rw [invariant, h, flipZ] at e
  have ep := congrArg (fun f : Signal => f north) e
  change (north.val.imK : ℂ) = -(north.val.imK : ℂ) at ep
  norm_num [north, K] at ep

private def yQuarter : U :=
  ⟨turn J (-Real.pi / 4), turnUnit aboveY.property _⟩

private theorem zToX : Z.comp (turnPoints yQuarter) = X := by
  ext v
  change ((act (turn J (-Real.pi / 4)) v.val).imK : ℂ) = (v.val.imI : ℂ)
  have he := identify (turn J (-Real.pi / 4)) J (2 * (-Real.pi / 4)) aboveY.property
    (plane aboveY.property (-Real.pi / 4)) ⟨v.val, v.property.1⟩
  change act (turn J (-Real.pi / 4)) v.val =
    rotate J (2 * (-Real.pi / 4)) ⟨v.val, v.property.1⟩ at he
  rw [he, show 2 * (-Real.pi / 4) = -(Real.pi / 2) by ring]
  norm_num [rotate, J, Quaternion.imK_mul, Quaternion.re_mul, v.property.1]

private def zEighth : U :=
  ⟨turn K (Real.pi / 8), turnUnit north.property _⟩

private theorem xyToSquares :
    (X * Y).comp (turnPoints zEighth) = (1 / 2 : ℂ) • (X ^ 2 - Y ^ 2) := by
  ext v
  let w := act (turn K (Real.pi / 8)) v.val
  change (w.imI : ℂ) * (w.imJ : ℂ) = (1 / 2 : ℂ) * ((v.val.imI : ℂ) ^ 2 - (v.val.imJ : ℂ) ^ 2)
  have he := identify (turn K (Real.pi / 8)) K (2 * (Real.pi / 8)) north.property
    (plane north.property (Real.pi / 8)) ⟨v.val, v.property.1⟩
  change w = rotate K (2 * (Real.pi / 8)) ⟨v.val, v.property.1⟩ at he
  rw [he, show 2 * (Real.pi / 8) = Real.pi / 4 by ring]
  have sq : (Real.sqrt 2 : ℂ) ^ 2 = 2 := by
    exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  simp [rotate, K, Real.cos_pi_div_four, Real.sin_pi_div_four, v.property.1]
  ring_nf
  linear_combination (v.val.imI ^ 2 - v.val.imJ ^ 2 : ℂ) / 4 * sq

def testSignal : Signal :=
  (3 : ℂ) • (1 : Signal) + (4 : ℂ) • X + (6 : ℂ) • (X ^ 2 - Y ^ 2)

theorem two_tests (T : Signal →ₗ[ℂ] Signal) (eqv : TurnEquivariant T)
    (h1 : T 1 = 1) (hz : T Z = (1 / 2 : ℂ) • Z) (hxy : T (X * Y) = (1 / 3 : ℂ) • (X * Y)) :
    T testSignal east = 7 ∧ T testSignal aboveY = 1 := by
  have hx : T X = (1 / 2 : ℂ) • X := by
    have he := eqv yQuarter Z
    rw [zToX, hz] at he
    rw [he, ← zToX]
    ext v
    rfl
  have hdiff : T (X ^ 2 - Y ^ 2) = (1 / 3 : ℂ) • (X ^ 2 - Y ^ 2) := by
    have he := eqv zEighth (X * Y)
    rw [xyToSquares, map_smul, hxy] at he
    apply ContinuousMap.ext
    intro v
    have e₁ := congrArg (fun f : Signal => f v) he
    have e₂ := congrArg (fun f : Signal => f v) xyToSquares
    change (1 / 2 : ℂ) * T (X ^ 2 - Y ^ 2) v =
      (1 / 3 : ℂ) * (X * Y) (turnPoints zEighth v) at e₁
    change (X * Y) (turnPoints zEighth v) =
      (1 / 2 : ℂ) * (X ^ 2 - Y ^ 2) v at e₂
    change T (X ^ 2 - Y ^ 2) v = (1 / 3 : ℂ) * (X ^ 2 - Y ^ 2) v
    rw [e₂] at e₁
    linear_combination 2 * e₁
  rw [testSignal, map_add, map_add, map_smul, map_smul, map_smul, h1, hx, hdiff]
  norm_num [X, Y, east, aboveY, I, J]

end

end Arche.Lessons.Astra.ClaimsDevAnaSphereOneFactorHalfAGlobe2.Rules
