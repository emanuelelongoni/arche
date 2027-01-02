import Arche.Lessons.Crystals.Rotations

/-!
Two rotations of the plane `ℂ` about different centres. The commutator is a shift, a rotation that is
no half turn carries this shift to a second direction, and so a discrete group that contains both is
crystallographic.
-/

noncomputable section

namespace Arche.Lessons.Next.N11Centres.TwoCentres

open Arche.Lessons.Crystals Bieberbach PlaneGroups Rotations Module

/-- The rotation `x ↦ a (x - p) + p` about `p`, where `a` is a number of absolute value `1`. It is
the linear rotation, conjugated by the shift by `p`. -/
def rotAt (a : Circle) (p : ℂ) : Motion := tr p * mot (rotation a) * (tr p)⁻¹

lemma rotAt_apply (a : Circle) (p z : ℂ) : rotAt a p z = a * (z - p) + p := by
  have h : (tr p : Motion)⁻¹ = tr (-p) := by
    rw [inv_eq_iff_mul_eq_one]; ext; simp
  rw [rotAt, h]
  change p + (a : ℂ) * (-p + z) = _
  ring

@[simp] lemma lin_rotAt (a : Circle) (p : ℂ) : lin (rotAt a p) = rotation a := by
  simp [rotAt]

lemma rotAt_one (p : ℂ) : rotAt 1 p = 1 := by
  ext z; rw [rotAt_apply]; simp

/-- A rotation has the order of its linear part. -/
lemma orderOf_rotAt (a : Circle) (p : ℂ) : orderOf (rotAt a p) = orderOf (a : ℂ) := by
  let f : Circle →* Motion :=
    { toFun := fun c => rotAt c p
      map_one' := rotAt_one p
      map_mul' := fun c d => by
        ext z
        rw [AffineIsometryEquiv.coe_mul, Function.comp_apply, rotAt_apply, rotAt_apply, rotAt_apply,
          Circle.coe_mul]
        ring }
  have hf : Function.Injective f := fun c d h => by
    have := congrArg lin (show rotAt c p = rotAt d p from h)
    rw [lin_rotAt, lin_rotAt] at this
    exact rotation_injective this
  have h1 : orderOf (rotAt a p) = orderOf a := orderOf_injective f hf a
  rw [h1]
  exact (orderOf_injective Circle.coeHom Circle.coe_injective a).symm

/-- Step 1: `gh = τ_v hg` with `v = (1 - A)(1 - B)(p - q)`. -/
lemma commute_up_to_shift (a b : Circle) (p q : ℂ) :
    rotAt a p * rotAt b q = tr ((1 - a) * (1 - b) * (p - q)) * (rotAt b q * rotAt a p) := by
  ext z
  simp only [AffineIsometryEquiv.coe_mul, Function.comp_apply, rotAt_apply, tr_apply]
  ring

lemma commutator_shift (a b : Circle) (p q : ℂ) :
    rotAt a p * rotAt b q * (rotAt a p)⁻¹ * (rotAt b q)⁻¹
      = tr ((1 - a) * (1 - b) * (p - q)) := by
  rw [commute_up_to_shift]; group

lemma shift_ne {a b : Circle} {p q : ℂ} (ha : a ≠ 1) (hb : b ≠ 1) (hpq : p ≠ q) :
    (1 - a) * (1 - b) * (p - q) ≠ (0 : ℂ) := by
  refine mul_ne_zero (mul_ne_zero ?_ ?_) (sub_ne_zero.2 hpq)
  · exact sub_ne_zero.2 fun h => ha (Circle.ext h.symm)
  · exact sub_ne_zero.2 fun h => hb (Circle.ext h.symm)

/-- Step 2: `v` and `Av` are linearly independent if `A ≠ 1, -1`, because they have the same
length. -/
lemma independent {a : Circle} (h1 : (a : ℂ) ≠ 1) (h2 : (a : ℂ) ≠ -1) {v : ℂ} (hv : v ≠ 0) :
    LinearIndependent ℝ ![v, a * v] := by
  rw [LinearIndependent.pair_iff' hv]
  intro r hr
  rw [Complex.real_smul] at hr
  have h3 : (r : ℂ) = a := mul_right_cancel₀ hv hr
  have h4 : |r| = 1 := by
    have := congrArg norm h3
    rwa [Complex.norm_real, Circle.norm_coe, Real.norm_eq_abs] at this
  rcases (abs_eq zero_le_one).1 h4 with rfl | rfl
  · exact h1 (by rw [← h3]; simp)
  · exact h2 (by rw [← h3]; simp)

lemma D_ne {v w : ℂ} (h : LinearIndependent ℝ ![v, w]) : D v w ≠ 0 := by
  intro hD
  unfold D at hD
  have key := LinearIndependent.pair_iff.1 h
  have h1 := key w.re (-v.re) (by
    apply Complex.ext
    · simp; ring
    · simp; linarith)
  have h2 := key w.im (-v.im) (by
    apply Complex.ext
    · simp; linarith
    · simp; ring)
  have hv : v = 0 := Complex.ext (by simpa using h1.2) (by simpa using h2.2)
  have := key 1 0 (by simp [hv])
  exact one_ne_zero this.1

/-- Step 3: a discrete group with shifts by two independent vectors is crystallographic. -/
lemma crystallographic_of_shifts {Γ : Subgroup Motion}
    (hd : ∀ r : ℝ, {γ | γ ∈ Γ ∧ ‖γ 0‖ ≤ r}.Finite) {v w : ℂ} (hi : LinearIndependent ℝ ![v, w])
    (hv : tr v ∈ Γ) (hw : tr w ∈ Γ) : IsCrystallographic Γ := by
  refine ⟨hd, ‖v‖ + ‖w‖, fun x => ?_⟩
  obtain ⟨k, hk⟩ := lc_cover (D_ne hi) x
  refine ⟨tr (lc v w k), ?_, by simpa using hk⟩
  have := add_mem (zsmul_mem (show v ∈ lattice Γ from hv) k.1)
    (zsmul_mem (show w ∈ lattice Γ from hw) k.2)
  rw [← mem_lattice]
  simpa [lc_apply] using this

/-- A rotation other than `1` in a crystallographic group has the order 2, 3, 4 or 6. -/
lemma order_of_rotation {Γ : Subgroup Motion} (hΓ : IsCrystallographic Γ) {c : Circle} {r : ℂ}
    (hk : rotAt c r ∈ Γ) (h1 : rotAt c r ≠ 1) :
    orderOf (rotAt c r) = 2 ∨ orderOf (rotAt c r) = 3 ∨ orderOf (rotAt c r) = 4 ∨
      orderOf (rotAt c r) = 6 := by
  obtain ⟨b, hb⟩ := lattice_basis hΓ
  have h := Arche.Lessons.Reflections.Crystal.byShortest b c (Circle.norm_coe _) (by
    intro z hz
    rw [SetLike.mem_coe, ← hb] at hz ⊢
    have := pointGroup_maps (Γ := Γ) ⟨_, hk, rfl⟩ hz
    rwa [lin_rotAt] at this)
  rw [← orderOf_rotAt c r] at h
  exact h.resolve_left fun h => h1 (orderOf_eq_one_iff.1 h)

/-- grp.centres.two-centres.proof. Let `Γ` be a group of motions of the plane `ℂ` that contains a
rotation `g ≠ 1` about `p` and a rotation `h ≠ 1` about `q ≠ p`.
(a) `g h g⁻¹ h⁻¹` is the shift by a vector `v ≠ 0`.
(b) If `g` is no half turn, `Γ` contains shifts by two linearly independent vectors.
(c) If moreover `Γ` is discrete, it is crystallographic, and every rotation `≠ 1` in `Γ`, about any
point, has the order 2, 3, 4 or 6. -/
theorem twoCentres (Γ : Subgroup Motion) (a b : Circle) (p q : ℂ) (hpq : p ≠ q)
    (hg : rotAt a p ∈ Γ) (hh : rotAt b q ∈ Γ) (hg1 : rotAt a p ≠ 1) (hh1 : rotAt b q ≠ 1) :
    (∃ v : ℂ, v ≠ 0 ∧ rotAt a p * rotAt b q * (rotAt a p)⁻¹ * (rotAt b q)⁻¹ = tr v) ∧
    ((a : ℂ) ≠ -1 → ∃ v w : ℂ, LinearIndependent ℝ ![v, w] ∧ tr v ∈ Γ ∧ tr w ∈ Γ) ∧
    ((a : ℂ) ≠ -1 → (∀ r : ℝ, {γ | γ ∈ Γ ∧ ‖γ 0‖ ≤ r}.Finite) →
      IsCrystallographic Γ ∧ ∀ (c : Circle) (r : ℂ), rotAt c r ∈ Γ → rotAt c r ≠ 1 →
        orderOf (rotAt c r) = 2 ∨ orderOf (rotAt c r) = 3 ∨ orderOf (rotAt c r) = 4 ∨
          orderOf (rotAt c r) = 6) := by
  have ha : a ≠ 1 := by rintro rfl; exact hg1 (rotAt_one p)
  have hb : b ≠ 1 := by rintro rfl; exact hh1 (rotAt_one q)
  have hv := shift_ne ha hb hpq
  have hc := commutator_shift a b p q
  set v : ℂ := (1 - a) * (1 - b) * (p - q)
  have hvΓ : tr v ∈ Γ := by
    rw [← hc]
    exact Γ.mul_mem (Γ.mul_mem (Γ.mul_mem hg hh) (Γ.inv_mem hg)) (Γ.inv_mem hh)
  have hwΓ : tr (a * v) ∈ Γ := by
    have h := conj_tr (rotAt a p) v
    rw [lin_rotAt, rotation_apply] at h
    rw [← h]
    exact Γ.mul_mem (Γ.mul_mem hg hvΓ) (Γ.inv_mem hg)
  have ha' : (a : ℂ) ≠ 1 := fun h => ha (Circle.ext h)
  refine ⟨⟨v, hv, hc⟩, fun h2 => ⟨v, a * v, independent ha' h2 hv, hvΓ, hwΓ⟩, fun h2 hd => ?_⟩
  have hcr := crystallographic_of_shifts hd (independent ha' h2 hv) hvΓ hwΓ
  exact ⟨hcr, fun c r hk hk1 => order_of_rotation hcr hk hk1⟩

end Arche.Lessons.Next.N11Centres.TwoCentres
