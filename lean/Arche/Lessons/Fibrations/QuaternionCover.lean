import Arche.Lessons.Fibrations.Frames
import Arche.Lessons.Fibrations.Spheres
import Arche.Lessons.Coverings.Examples
import Arche.Lessons.Quaternions.RotationComputation

/-! The covering `S³ → SO(3)` with two sheets, for Step 2 of top.fibrations.rotation-groups.proof:
the matrix of the rotation `v ↦ q v q̄` of the pure quaternions (geo.quaternions.rotation). -/

namespace Arche.Lessons.Fibrations.QuaternionCover
open Set Topology Shared Matrix Quaternion Frames HopfSections Spheres
open Arche.Lessons.Quaternions.Hopf hiding I
open scoped unitInterval
noncomputable section

local notation "𝐢" => Quaternions.Hopf.I

/-- The matrix of `v ↦ q v q̄` in the basis `i, j, k`. -/
def rotMat (q : ℍ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![q.re ^ 2 + q.imI ^ 2 - q.imJ ^ 2 - q.imK ^ 2, 2 * (q.imI * q.imJ - q.re * q.imK),
      2 * (q.imI * q.imK + q.re * q.imJ);
    2 * (q.imI * q.imJ + q.re * q.imK), q.re ^ 2 - q.imI ^ 2 + q.imJ ^ 2 - q.imK ^ 2,
      2 * (q.imJ * q.imK - q.re * q.imI);
    2 * (q.imI * q.imK - q.re * q.imJ), 2 * (q.imJ * q.imK + q.re * q.imI),
      q.re ^ 2 - q.imI ^ 2 - q.imJ ^ 2 + q.imK ^ 2]

/-- The pure quaternion with given coordinates. -/
def pure (v : Fin 3 → ℝ) : ℍ := ⟨0, v 0, v 1, v 2⟩

lemma pure_surjective {v : ℍ} (h : v.re = 0) : pure ![v.imI, v.imJ, v.imK] = v := by
  ext <;> simp [pure, h]

lemma pure_injective : Function.Injective pure := fun v w h => by
  have h1 := congrArg QuaternionAlgebra.imI h
  have h2 := congrArg QuaternionAlgebra.imJ h
  have h3 := congrArg QuaternionAlgebra.imK h
  funext i
  fin_cases i
  · exact h1
  · exact h2
  · exact h3

/-- `rotMat q` is the matrix of `v ↦ q v q̄`. -/
lemma act_pure (q : ℍ) (v : Fin 3 → ℝ) : act q (pure v) = pure (rotMat q *ᵥ v) := by
  ext <;> simp [act, pure, rotMat, Matrix.mulVec, dotProduct, Fin.sum_univ_three] <;> ring

lemma rotMat_mul (p q : ℍ) : rotMat (p * q) = rotMat p * rotMat q := by
  refine Matrix.ext_of_mulVec_single fun i => pure_injective ?_
  rw [← mulVec_mulVec, ← act_pure, ← act_pure, ← act_pure, compose]

lemma rotMat_mem {q : ℍ} (h : ‖q‖ = 1) : rotMat q ∈ G ℝ 3 := by
  have h := (unitSq q).1 h
  rw [normSq_def'] at h
  refine mem_specialUnitaryGroup_iff.2 ⟨mem_unitaryGroup_iff.2 ?_, ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp only [rotMat, Matrix.mul_apply, Fin.sum_univ_three, Matrix.star_apply] <;> simp <;>
      first
      | ring1
      | linear_combination (q.re ^ 2 + q.imI ^ 2 + q.imJ ^ 2 + q.imK ^ 2 + 1) * h
  · simp only [rotMat, det_fin_three]
    simp
    linear_combination ((q.re ^ 2 + q.imI ^ 2 + q.imJ ^ 2 + q.imK ^ 2) ^ 2 +
      (q.re ^ 2 + q.imI ^ 2 + q.imJ ^ 2 + q.imK ^ 2) + 1) * h

/-- The map `S³ → SO(3)`. -/
def rho (q : S3) : G ℝ 3 := ⟨rotMat q, rotMat_mem (norm_S3 q)⟩

lemma rho_continuous : Continuous rho := by
  refine Continuous.subtype_mk (continuous_matrix fun i j => ?_) _
  have a := continuous_re.comp (continuous_subtypeVal (p := (· ∈ Metric.sphere (0 : ℍ) 1)))
  have b := continuous_imI.comp (continuous_subtypeVal (p := (· ∈ Metric.sphere (0 : ℍ) 1)))
  have c := continuous_imJ.comp (continuous_subtypeVal (p := (· ∈ Metric.sphere (0 : ℍ) 1)))
  have d := continuous_imK.comp (continuous_subtypeVal (p := (· ∈ Metric.sphere (0 : ℍ) 1)))
  fin_cases i <;> fin_cases j <;> simp [rotMat] <;> fun_prop

/-- Two quaternions give the same rotation exactly if they are equal up to the sign. -/
lemma rho_eq {p q : S3} : rho p = rho q ↔ p = q ∨ p = -q := by
  rw [Subtype.ext_iff (a1 := p) (a2 := q), Subtype.ext_iff (a1 := p) (a2 := -q)]
  change _ ↔ (p : ℍ) = q ∨ (p : ℍ) = -(q : ℍ)
  rw [← Quaternions.RotationComputation.signs (norm_S3 p) (norm_S3 q)]
  constructor
  · intro h v hv
    have h : rotMat p = rotMat q := congrArg Subtype.val h
    rw [← pure_surjective hv]
    exact (act_pure _ _).trans ((congrArg (fun M => pure (M *ᵥ _)) h).trans (act_pure _ _).symm)
  · intro h
    refine Subtype.ext (Matrix.ext_of_mulVec_single fun i => pure_injective ?_)
    exact (act_pure _ _).symm.trans ((h _ rfl).trans (act_pure _ _))

/-- The rotation of the plane by the angle `θ`. -/
def rot (θ : ℝ) : G ℝ 2 := ⟨!![Real.cos θ, -Real.sin θ; Real.sin θ, Real.cos θ], by
  have h := Real.sin_sq_add_cos_sq θ
  refine mem_specialUnitaryGroup_iff.2 ⟨mem_unitaryGroup_iff.2 ?_, ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.star_apply] <;> simp <;>
      first
      | ring1
      | linear_combination h
  · simp only [det_fin_two]
    simp
    linear_combination h⟩

/-- The quaternion `cos t + i sin t` of length one. -/
def turnS (t : ℝ) : S3 := ⟨turn 𝐢 t, mem_sphere_zero_iff_norm.2 (turnUnit axisI t)⟩

/-- `cos(θ/2) + i sin(θ/2)` gives the rotation about the first axis by the angle `θ`. -/
lemma rho_turn (θ : ℝ) : rho (turnS (θ / 2)) = emb (rot θ) := by
  have hs : Real.sin θ = 2 * Real.sin (θ / 2) * Real.cos (θ / 2) := by
    rw [← Real.sin_two_mul]; ring_nf
  have hc : Real.cos θ = Real.cos (θ / 2) ^ 2 - Real.sin (θ / 2) ^ 2 := by
    rw [← Real.cos_two_mul']; ring_nf
  have h := Real.sin_sq_add_cos_sq (θ / 2)
  refine Subtype.ext ?_
  have e : (emb (rot θ)).1 =
      !![1, 0, 0; 0, Real.cos θ, -Real.sin θ; 0, Real.sin θ, Real.cos θ] := by
    ext i j
    fin_cases i <;> fin_cases j <;> rfl
  rw [e, hs, hc]
  change rotMat (turn 𝐢 (θ / 2)) = _
  ext i j
  fin_cases i <;> fin_cases j <;> simp [rotMat, turn, Quaternions.Hopf.I] <;> linarith

/-- A matrix in `SO(2)` is a rotation by an angle. -/
lemma rot_surjective (C : G ℝ 2) : ∃ θ, rot θ = C := by
  have h := Matrix.mem_specialOrthogonalGroup_fin_two_iff.1 C.2
  obtain ⟨θ, hc, hs⟩ := circle (x := C.1 0 0) (y := -C.1 0 1) (by rw [neg_sq]; exact h.2.2)
  refine ⟨θ, Subtype.ext ?_⟩
  ext i j
  fin_cases i <;> fin_cases j
  · exact hc
  · change -Real.sin θ = _
    rw [hs, neg_neg]
    rfl
  · change Real.sin θ = _
    rw [hs, h.2.1, neg_neg]
    rfl
  · exact hc.trans h.1

/-- Each matrix in `SO(3)` comes from a quaternion: first move `e₁` to its first column, then turn
about this axis. -/
lemma rho_surjective : Function.Surjective rho := by
  intro A
  have hu : Axis (pure (first A : Frames.E ℝ 3)) := ⟨rfl, by
    have h := mem_sphere_zero_iff_norm.1 (first A).2
    rw [EuclideanSpace.norm_eq, Real.sqrt_eq_one, Fin.sum_univ_three] at h
    simp only [Real.norm_eq_abs, sq_abs] at h
    rw [unitSq, normSq_def']
    simpa [pure] using h⟩
  obtain ⟨q, hq, hqu⟩ := moveI hu
  let q' : S3 := ⟨q, mem_sphere_zero_iff_norm.2 hq⟩
  have hf : first (rho q') = first A := by
    have hI : 𝐢 = pure (Pi.single 0 1) := by ext <;> simp [Quaternions.Hopf.I, pure]
    rw [hI, act_pure] at hqu
    refine Subtype.ext (PiLp.ext fun i => (?_ : rotMat q i 0 = _))
    rw [← pure_injective hqu, mulVec_single_one]
    rfl
  have hB : first ((rho q')⁻¹ * A) = first 1 := by
    refine Subtype.ext (PiLp.ext fun i => ?_)
    rw [first_mul, ← hf, ← first_mul, inv_mul_cancel]
  obtain ⟨θ, hθ⟩ := rot_surjective (stab.symm ⟨_, hB⟩)
  have h1 : emb (rot θ) = (rho q')⁻¹ * A := by
    rw [hθ]
    exact congrArg Subtype.val (stab.apply_symm_apply ⟨_, hB⟩)
  have h2 : ‖q * turn 𝐢 (θ / 2)‖ = 1 := by rw [norm_mul, hq, turnUnit axisI, one_mul]
  refine ⟨⟨q * turn 𝐢 (θ / 2), mem_sphere_zero_iff_norm.2 h2⟩, ?_⟩
  have h3 : rho ⟨q * turn 𝐢 (θ / 2), mem_sphere_zero_iff_norm.2 h2⟩ = rho q' * rho (turnS (θ / 2)) :=
    Subtype.ext (rotMat_mul _ _)
  rw [h3, rho_turn, h1, mul_inv_cancel_left]

open Coverings.Examples Coverings.Examples.Sphere in
/-- The covering, on the standard sphere of dimension three. -/
theorem quotientCovering : IsQuotientCoveringMap (fun x : S 4 => rho (std3.symm x)) ℤˣ := by
  have c : Continuous fun x : S 4 => rho (std3.symm x) := rho_continuous.comp std3.symm.continuous
  have neg (x : S 4) : std3.symm (-x) = -std3.symm x :=
    Subtype.ext (map_neg Quaternion.linearIsometryEquivTuple.symm (x : EuclideanSpace ℝ (Fin 4)))
  refine { toIsQuotientMap := c.isClosedMap.isQuotientMap c
              (rho_surjective.comp std3.symm.surjective)
           toContinuousConstSMul := signCont _
           apply_eq_iff_mem_orbit := ?_
           disjoint := ?_ }
  · intro x y
    rw [rho_eq, ← neg, std3.symm.injective.eq_iff, std3.symm.injective.eq_iff]
    constructor
    · rintro (h | h)
      · exact ⟨1, (one_smul _ _).trans h.symm⟩
      · exact ⟨-1, by change (-1 : ℤˣ) • y = x; rw [Coverings.Examples.sign_apply, h]; simp⟩
    · rintro ⟨u, rfl⟩
      change u • y = y ∨ u • y = -y
      rw [Coverings.Examples.sign_apply]
      split <;> simp
  · intro x
    obtain ⟨U, V, ou, ov, hx, hn, dis⟩ := t2_separation (ne_neg_of_mem_unit_sphere ℝ x)
    refine ⟨U ∩ (fun z => -z) ⁻¹' V, (ou.inter (ov.preimage (by fun_prop))).mem_nhds ⟨hx, hn⟩, ?_⟩
    rintro u ⟨_, ⟨z, hz, rfl⟩, hu⟩
    by_contra ne
    exact disjoint_left.1 dis hu.1 (by
      change u • z ∈ V
      rw [Coverings.Examples.sign_apply, ite_eq_right ne]
      exact hz.2)

/-- `S³ → SO(3)` is a covering. -/
theorem covering : IsCoveringMap rho := by
  have := (IsCoveringMap.comp_homeomorph_iff std3).2 quotientCovering.isCoveringMap
  refine cast (congrArg _ (funext fun q => ?_)) this
  exact congrArg rho (std3.symm_apply_apply q)

/-- `π₁(SO(3))` has two elements. -/
theorem card_three (A : G ℝ 3) : Nat.card (FundamentalGroup (G ℝ 3) A) = 2 := by
  obtain ⟨x, hx⟩ := quotientCovering.surjective A
  have : SimplyConnectedSpace (Coverings.Examples.Sphere.S 4) := Loops.Sphere.sphereSimply (by norm_num)
  have two : Nat.card ℤˣ = 2 := by rw [Nat.card_eq_fintype_card]; decide
  exact (Nat.card_congr (quotientCovering.fundamentalGroupEquiv ⟨x, hx⟩).toEquiv).trans
    ((Nat.card_congr MulOpposite.opEquiv.symm).trans two)

end
end Arche.Lessons.Fibrations.QuaternionCover
