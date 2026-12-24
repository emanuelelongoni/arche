import Arche.Lessons.Fibrations.HopfSections
import Arche.Lessons.Loops.Sphere
import TauCeti.Topology.Homotopy.Cube.Sphere

/-! Facts on the spheres of quaternions that the atoms take as known: they are the usual spheres
of dimension three and two, the first is simply connected, a sphere is a cube with its border
pinched to a point, and the loop that runs once through a circle. -/

namespace Arche.Lessons.Fibrations.Spheres
open Set Topology HopfSections Quaternion
open Arche.Lessons.Quaternions.Hopf
open scoped unitInterval
noncomputable section

/-- The standard sphere of dimension `n`. -/
abbrev Std (n : ℕ) := Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1

/-- The unit quaternions are the standard sphere of dimension three. -/
def std3 : S3 ≃ₜ Std 3 :=
  linearIsometryEquivTuple.toHomeomorph.subtype fun q => by
    rw [mem_sphere_zero_iff_norm, mem_sphere_zero_iff_norm]
    exact (linearIsometryEquivTuple.norm_map q).symm ▸ Iff.rfl

lemma sum3 (f : Fin (2 + 1) → ℝ) : ∑ i, f i = f 0 + f 1 + f 2 := Fin.sum_univ_three f

/-- The pure unit quaternions are the standard sphere of dimension two. -/
def std2 : S2 ≃ₜ Std 2 where
  toFun x := ⟨WithLp.toLp 2 ![(x : ℍ).imI, (x : ℍ).imJ, (x : ℍ).imK], by
    have h := (unitSq x).1 x.2.2
    rw [normSq_def', x.2.1] at h
    rw [mem_sphere_zero_iff_norm, EuclideanSpace.norm_eq, Real.sqrt_eq_one]
    simp only [Real.norm_eq_abs, sq_abs, sum3]
    simpa using h⟩
  invFun y := ⟨⟨0, y.1 0, y.1 1, y.1 2⟩, rfl, by
    have h := mem_sphere_zero_iff_norm.1 y.2
    rw [EuclideanSpace.norm_eq, Real.sqrt_eq_one] at h
    simp only [Real.norm_eq_abs, sq_abs, sum3] at h
    rw [unitSq, normSq_def']
    simpa using h⟩
  left_inv x := Subtype.ext (by ext <;> simp [x.2.1])
  right_inv y := Subtype.ext (by ext i; fin_cases i <;> rfl)
  continuous_toFun := by
    refine Continuous.subtype_mk ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)) _
    fin_cases i
    · exact continuous_imI.comp continuous_subtypeVal
    · exact continuous_imJ.comp continuous_subtypeVal
    · exact continuous_imK.comp continuous_subtypeVal
  continuous_invFun := by
    refine Continuous.subtype_mk ?_ _
    have c (i : Fin 3) : Continuous fun y : Std 2 => y.1 i :=
      (PiLp.continuous_apply 2 _ i).comp continuous_subtypeVal
    have t : Continuous fun y : Std 2 => WithLp.toLp 2 ![0, y.1 0, y.1 1, y.1 2] := by
      refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
      fin_cases i
      · exact continuous_const
      · exact c 0
      · exact c 1
      · exact c 2
    exact linearIsometryEquivTuple.symm.continuous.comp t

/-- top.loops.sphere for the unit quaternions. -/
instance simply3 : SimplyConnectedSpace S3 :=
  have := Loops.Sphere.sphereSimply (n := 4) (by norm_num)
  std3.toHomotopyEquiv.simplyConnectedSpace

/-- The cube of dimension `k ≥ 1` with its border pinched to the point `b` is a sphere. -/
theorem pinch {k : ℕ} [NeZero k] {X : Type*} [TopologicalSpace X] (e : X ≃ₜ Std k) (b : X) :
    ∃ c : C(Fin k → I, X), IsClosedMap c ∧ Function.Surjective c ∧
      (∀ x, c x = b ↔ x ∈ Cube.boundary (Fin k)) ∧
      ∀ x y, c x = c y → x = y ∨ c x = b ∧ c y = b := by
  let c₀ := TauCeti.sphereCollapse k (e b)
  let c : C(Fin k → I, X) := ⟨fun x => e.symm (c₀ x), e.symm.continuous.comp c₀.continuous⟩
  have hb (x) : c x = b ↔ x ∈ Cube.boundary (Fin k) := by
    rw [← TauCeti.sphereCollapse_eq_basepoint_iff k (e b) x]
    exact e.symm_apply_eq
  refine ⟨c, e.symm.isClosedMap.comp c₀.continuous.isClosedMap,
    e.symm.surjective.comp (TauCeti.sphereCollapse_surjective k _), hb, fun x y h => ?_⟩
  rw [hb, hb]
  exact TauCeti.eq_or_mem_boundary_of_sphereCollapse_eq k (e b) (e.symm.injective h)

/-- The circle as the real numbers modulo one. -/
abbrev A := AddCircle (1 : ℝ)

instance : Fact ((0 : ℝ) < 1) := ⟨one_pos⟩

/-- The angle in full turns, as a coordinate of the circle in the quaternions. -/
def angle : A ≃ₜ S1 := (AddCircle.homeomorphCircle one_ne_zero).trans circleHomeo

lemma angle_coe (t : ℝ) : ((angle t : S1) : ℍ) = turn Quaternions.Hopf.I (2 * Real.pi * t) := by
  change ((circleHomeo (AddCircle.homeomorphCircle one_ne_zero (t : A)) : S1) : ℍ) = _
  rw [AddCircle.homeomorphCircle_apply, AddCircle.toCircle_apply_mk, div_one]
  change ((Circle.exp _ : Circle) : ℂ).re • (1 : ℍ) + ((Circle.exp _ : Circle) : ℂ).im • _ = _
  rw [Circle.coe_exp, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im, turn]

/-- The loop that runs once through the circle. -/
def once : Path (0 : A) 0 := AddCircle.zsmulLoop 1 0 1

/-- top.coverings.examples (1): the group of the circle is infinite cyclic, and the loop that
runs once through it is a generator. -/
theorem once_generates (g : FundamentalGroup A 0) : ∃ k : ℤ, g = .of (.mk once) ^ k := by
  let φ := AddCircle.windingNumberIso (p := 1) (0 : A)
  have h : φ (.of (.mk once)) = Multiplicative.ofAdd 1 := by
    exact Multiplicative.toAdd.injective (AddCircle.windingNumber_zsmulLoop (p := 1) 0 1)
  refine ⟨(φ g).toAdd, φ.injective ?_⟩
  rw [map_zpow, h]
  exact Multiplicative.toAdd.injective (by rw [toAdd_zpow]; simp)

theorem once_infinite (k : ℤ) (h : (.of (.mk once) : FundamentalGroup A 0) ^ k = 1) : k = 0 := by
  let φ := AddCircle.windingNumberIso (p := 1) (0 : A)
  have h' : φ (.of (.mk once)) = Multiplicative.ofAdd 1 :=
    Multiplicative.toAdd.injective (AddCircle.windingNumber_zsmulLoop (p := 1) 0 1)
  have := congrArg φ h
  rw [map_zpow, h', map_one φ] at this
  have k := congrArg Multiplicative.toAdd this
  rw [toAdd_zpow] at k
  simpa using k

end
end Arche.Lessons.Fibrations.Spheres
