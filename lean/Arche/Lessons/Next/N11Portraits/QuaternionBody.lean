import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Normed.Affine.MazurUlam
import Mathlib.GroupTheory.SpecificGroups.Quaternion
import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.Tactic

/-!
# The quaternion group needs four dimensions

`grp.portrait.quaternion-four-dimensions.proof`. The quaternion group is Mathlib's
`QuaternionGroup 2`. In it `a 2` stands for `-I`, `a 1` for `A`, `xa 0` for `B` and `xa 3` for
`C = AB`; `matrixModel` proves that these are the eight complex matrices of `grp.zoo.q8`.
-/

namespace Arche.Lessons.Next.N11Portraits.QuaternionBody

open QuaternionGroup Matrix
open scoped InnerProductSpace

local notation "Q8" => QuaternionGroup 2
local notation "𝔼" m => EuclideanSpace ℝ (Fin m)

/-! ### Eight elements that are multiplied by the rules of `Q₈` -/

section Rules

variable {R : Type*} [Ring R]

/-- The places of the eight elements `±1, ±x, ±y, ±xy`. -/
def place (x y : R) : Q8 → R
  | a i => (![1, x, -1, -x] : Fin 4 → R) i
  | xa i => (![y, -(x * y), -y, x * y] : Fin 4 → R) i

/-- If `x² = y² = -1` and `yx = -xy`, then `±1, ±x, ±y, ±xy` are multiplied by the same rules as
`±I, ±A, ±B, ±C`. -/
def rules (x y : R) (hx : x * x = -1) (hy : y * y = -1) (hyx : y * x = -(x * y)) : Q8 →* R where
  toFun := place x y
  map_one' := rfl
  map_mul' := by
    have h1 : x * (x * y) = -y := by rw [← mul_assoc, hx, neg_one_mul]
    have h2 : y * (x * y) = x := by rw [← mul_assoc, hyx, neg_mul, mul_assoc, hy]; simp
    have h3 : (x * y) * x = y := by rw [mul_assoc, hyx, mul_neg, h1, neg_neg]
    have h4 : (x * y) * y = -x := by rw [mul_assoc, hy]; simp
    have h5 : (x * y) * (x * y) = -1 := by rw [mul_assoc, h2, hx]
    rintro (i | i) (j | j) <;> change Fin 4 at i j <;> fin_cases i <;> fin_cases j <;>
      -- the product on the left is read from the table of `Q₈`
      first
      | change (1 : R) = _ | change x = _ | change -1 = _ | change -x = _
      | change y = _ | change -(x * y) = _ | change -y = _ | change x * y = _
    all_goals simp [place, hx, hy, hyx, h1, h2, h3, h4, h5]

/-- A property of all elements of `Q₈` is checked on eight of them. -/
theorem eight {P : Q8 → Prop} (h0 : P (a 0)) (h1 : P (a 1)) (h2 : P (a 2)) (h3 : P (a 3))
    (k0 : P (xa 0)) (k1 : P (xa 1)) (k2 : P (xa 2)) (k3 : P (xa 3)) : ∀ g, P g := by
  rintro (i | i) <;> change Fin 4 at i <;> fin_cases i <;> assumption

end Rules

/-- The group `Q₈` of `grp.zoo.q8` is `QuaternionGroup 2`: with the matrices `A`, `B`, `C` given
there, an injective homomorphism carries `a 0, a 1, a 2, a 3` to `I, A, -I, -A` and
`xa 0, xa 1, xa 2, xa 3` to `B, -C, -B, C`. -/
theorem matrixModel :
    let A : Matrix (Fin 2) (Fin 2) ℂ := !![Complex.I, 0; 0, -Complex.I]
    let B : Matrix (Fin 2) (Fin 2) ℂ := !![0, 1; -1, 0]
    let C : Matrix (Fin 2) (Fin 2) ℂ := !![0, Complex.I; Complex.I, 0]
    ∃ φ : Q8 →* Matrix (Fin 2) (Fin 2) ℂ, Function.Injective φ ∧
      (φ (a 0) = 1 ∧ φ (a 1) = A ∧ φ (a 2) = -1 ∧ φ (a 3) = -A) ∧
      (φ (xa 0) = B ∧ φ (xa 1) = -C ∧ φ (xa 2) = -B ∧ φ (xa 3) = C) ∧
      Set.range φ = {1, -1, A, -A, B, -B, C, -C} := by
  intro A B C
  have hA : A * A = -1 := by ext i j; fin_cases i <;> fin_cases j <;> simp [A]
  have hB : B * B = -1 := by ext i j; fin_cases i <;> fin_cases j <;> simp [B]
  have hC : A * B = C := by ext i j; fin_cases i <;> fin_cases j <;> simp [A, B, C]
  have hBA : B * A = -(A * B) := by ext i j; fin_cases i <;> fin_cases j <;> simp [A, B]
  have v0 : rules A B hA hB hBA (a 0) = 1 := rfl
  have v1 : rules A B hA hB hBA (a 1) = A := rfl
  have v2 : rules A B hA hB hBA (a 2) = -1 := rfl
  have v3 : rules A B hA hB hBA (a 3) = -A := rfl
  have w0 : rules A B hA hB hBA (xa 0) = B := rfl
  have w1 : rules A B hA hB hBA (xa 1) = -C := by rw [← hC]; rfl
  have w2 : rules A B hA hB hBA (xa 2) = -B := rfl
  have w3 : rules A B hA hB hBA (xa 3) = C := by rw [← hC]; rfl
  refine ⟨rules A B hA hB hBA, ?_, ⟨v0, v1, v2, v3⟩, ⟨w0, w1, w2, w3⟩, ?_⟩
  · rw [injective_iff_map_eq_one]
    refine eight (fun _ => rfl) ?_ ?_ ?_ ?_ ?_ ?_ ?_
    all_goals
      intro h
      exfalso
      simp only [v1, v2, v3, w0, w1, w2, w3] at h
      have h00 := congrFun (congrFun h 0) 0
      norm_num [A, B, C, Complex.ext_iff] at h00
  · ext M
    constructor
    · rintro ⟨g, rfl⟩
      revert g
      refine eight ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> simp [v0, v1, v2, v3, w0, w1, w2, w3, -a_zero]
    · rintro (h | h | h | h | h | h | h | h) <;> rw [h]
      exacts [⟨_, v0⟩, ⟨_, v2⟩, ⟨_, v1⟩, ⟨_, v3⟩, ⟨_, w0⟩, ⟨_, w2⟩, ⟨_, w3⟩, ⟨_, w1⟩]

/-! ### Step 1: a common fixed point -/

/-- An isometry has the form `v ↦ Mv + w`, so it respects the average of eight points. -/
theorem average {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (f : E ≃ᵢ E) (p : Q8 → E) :
    f ((8 : ℝ)⁻¹ • ∑ g, p g) = (8 : ℝ)⁻¹ • ∑ g, f (p g) := by
  have form : ∀ v, f v = f.toRealLinearIsometryEquiv v + f 0 := fun v => by
    rw [IsometryEquiv.toRealLinearIsometryEquiv_apply, sub_add_cancel]
  have count : Fintype.card Q8 = 8 := QuaternionGroup.card
  rw [form, Finset.sum_congr rfl fun g _ => form (p g), Finset.sum_add_distrib, map_smul, map_sum,
    smul_add, Finset.sum_const, Finset.card_univ, count, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul]
  norm_num

/-- The average of the eight images of one point is fixed by the whole group. -/
theorem commonFixedPoint {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (ρ : Q8 →* (E ≃ᵢ E)) : ∃ c : E, ∀ h, ρ h c = c := by
  refine ⟨(8 : ℝ)⁻¹ • ∑ g, ρ g 0, fun h => ?_⟩
  rw [average]
  congr 1
  refine Fintype.sum_equiv (Equiv.mulLeft h) _ _ fun g => ?_
  rw [Equiv.coe_mulLeft, map_mul]
  rfl

/-- With the common fixed point as origin all eight isometries are orthogonal maps. -/
theorem orthogonalMaps {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (ρ : Q8 →* (E ≃ᵢ E)) (hρ : Function.Injective ρ) :
    ∃ σ : Q8 →* (E ≃ₗᵢ[ℝ] E), Function.Injective σ := by
  obtain ⟨c, hc⟩ := commonFixedPoint ρ
  let t : E ≃ᵢ E := IsometryEquiv.addRight c
  let f (g : Q8) : E ≃ᵢ E := (t.trans (ρ g)).trans t.symm
  have hf (g v) : f g v = ρ g (v + c) - c := by simp [f, t, sub_eq_add_neg]
  have f0 (g) : f g 0 = 0 := by rw [hf, zero_add, hc, sub_self]
  let σ (g : Q8) : E ≃ₗᵢ[ℝ] E := (f g).toRealLinearIsometryEquivOfMapZero (f0 g)
  have hσ (g v) : σ g v = ρ g (v + c) - c := hf g v
  refine ⟨MonoidHom.mk' σ fun g h => ?_, fun g h e => hρ ?_⟩
  · ext v
    change σ (g * h) v = σ g (σ h v)
    rw [hσ, hσ, hσ, sub_add_cancel, map_mul]
    rfl
  · ext v
    have e' : σ g (v - c) = σ h (v - c) := congrArg (fun s : E ≃ₗᵢ[ℝ] E => s (v - c)) e
    rwa [hσ, hσ, sub_add_cancel, sub_left_inj] at e'

/-- Step 1 as the prose states it: a group of isometries of `ℝ^m` isomorphic to `Q₈` gives an
injective homomorphism from `Q₈` to the group of orthogonal `m × m` matrices. -/
theorem orthogonalMatrices {m : ℕ} (H : Subgroup ((𝔼 m) ≃ᵢ (𝔼 m))) (e : H ≃* Q8) :
    ∃ μ : Q8 →* orthogonalGroup (Fin m) ℝ, Function.Injective μ := by
  obtain ⟨σ, hσ⟩ := orthogonalMaps (H.subtype.comp e.symm.toMonoidHom)
    (H.subtype_injective.comp e.symm.injective)
  let b := EuclideanSpace.basisFun (Fin m) ℝ
  let μ (g : Q8) : orthogonalGroup (Fin m) ℝ :=
    ⟨LinearMap.toMatrix b.toBasis b.toBasis (σ g).toLinearEquiv.toLinearMap,
      (σ g).toMatrix_mem_unitaryGroup b b⟩
  refine ⟨MonoidHom.mk' μ fun g h => Subtype.ext ?_, fun g h e => hσ ?_⟩
  · change LinearMap.toMatrix _ _ _ = LinearMap.toMatrix _ _ _ * LinearMap.toMatrix _ _ _
    rw [← LinearMap.toMatrix_comp, map_mul]
    rfl
  · have e' := (LinearMap.toMatrix b.toBasis b.toBasis).injective (congrArg Subtype.val e)
    ext1 v
    exact LinearMap.congr_fun e' v

/-! ### Steps 2 and 3, for orthogonal matrices acting on `ℝ^m` -/

section Matrices

variable {m : ℕ} (μ : Q8 →* orthogonalGroup (Fin m) ℝ)

/-- The matrix that belongs to `g`, applied to `v`. -/
def act (g : Q8) (v : Fin m → ℝ) : Fin m → ℝ := (μ g).1 *ᵥ v

theorem act_mul (g h : Q8) (v : Fin m → ℝ) : act μ (g * h) v = act μ g (act μ h v) := by
  simp [act, mulVec_mulVec]

theorem act_one (v : Fin m → ℝ) : act μ 1 v = v := by simp [act]

theorem act_neg (g : Q8) (v : Fin m → ℝ) : act μ g (-v) = -act μ g v := mulVec_neg _ _

/-- An orthogonal matrix keeps the inner product. -/
theorem act_dot (g : Q8) (v w : Fin m → ℝ) : act μ g v ⬝ᵥ act μ g w = v ⬝ᵥ w := by
  have h : (μ g).1ᵀ * (μ g).1 = 1 := UnitaryGroup.star_mul_self (μ g)
  rw [act, act, dotProduct_mulVec, vecMul_mulVec, h, vecMul_one]

/-- Step 2. There is a unit vector `v` with `zv = -v`. -/
theorem reversedVector (hμ : Function.Injective μ) :
    ∃ v : Fin m → ℝ, v ⬝ᵥ v = 1 ∧ act μ (a 2) v = -v := by
  -- `z` is not the identity matrix, so `zu ≠ u` for some `u`
  obtain ⟨u, hu⟩ : ∃ u, act μ (a 2) u ≠ u := by
    by_contra! h
    have hz : μ (a 2) = μ 1 := by
      apply Subtype.ext
      rw [map_one]
      exact ext_of_mulVec_single fun i => (h _).trans (one_mulVec _).symm
    exact absurd (hμ hz) (by decide)
  -- `z² = 1`, so `z` reverses `u - zu`
  let w := u - act μ (a 2) u
  have hw : act μ (a 2) w = -w := by
    have hzz : act μ (a 2) (act μ (a 2) u) = u := by
      rw [← act_mul, show (a 2 * a 2 : Q8) = 1 by decide, act_one]
    have hsub : act μ (a 2) w = act μ (a 2) u - act μ (a 2) (act μ (a 2) u) := mulVec_sub _ _ _
    rw [hsub, hzz, neg_sub]
  have w0 : w ≠ 0 := fun h => hu (sub_eq_zero.mp h).symm
  have pos : 0 < w ⬝ᵥ w := lt_of_le_of_ne (Finset.sum_nonneg fun i _ => mul_self_nonneg (w i))
    fun h => w0 (dotProduct_self_eq_zero.mp h.symm)
  -- divide by the length
  refine ⟨(√(w ⬝ᵥ w))⁻¹ • w, ?_, ?_⟩
  · rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, ← mul_assoc, ← mul_inv,
      Real.mul_self_sqrt pos.le, inv_mul_cancel₀ pos.ne']
  · have := mulVec_smul (μ (a 2)).1 (√(w ⬝ᵥ w))⁻¹ w
    rw [act, this, ← smul_neg]
    exact congrArg _ hw

/-- `z` commutes with every matrix of the group, so it reverses the images of `v`. -/
theorem reversed {v : Fin m → ℝ} (hv : act μ (a 2) v = -v) (g : Q8) :
    act μ (a 2) (act μ g v) = -act μ g v := by
  have h : ∀ g : Q8, a 2 * g = g * a 2 := by decide
  rw [← act_mul, h, act_mul, hv, act_neg]

/-- If `c² = z` and `z` reverses `w`, then `w` is perpendicular to `cw`. -/
theorem perpendicular {w : Fin m → ℝ} (hw : act μ (a 2) w = -w) {c : Q8} (hc : c * c = a 2) :
    w ⬝ᵥ act μ c w = 0 := by
  have h := act_dot μ c w (act μ c w)
  rw [← act_mul, hc, hw, dotProduct_neg, dotProduct_comm] at h
  linarith

/-- Step 3. The vectors `v, av, bv, abv` are perpendicular unit vectors, so `m ≥ 4`. -/
theorem fourRightAngles {v : Fin m → ℝ} (unit : v ⬝ᵥ v = 1) (hv : act μ (a 2) v = -v) :
    4 ≤ m := by
  have hab : (a 1 * xa 0 : Q8) = xa 3 := by decide
  have ha : (a 1 * a 1 : Q8) = a 2 := by decide
  have hb : (xa 0 * xa 0 : Q8) = a 2 := by decide
  have hc : (xa 3 * xa 3 : Q8) = a 2 := by decide
  have hba : (xa 0 * a 1 : Q8) = a 2 * xa 3 := by decide
  -- `w = v` and `c = a, b, ab`
  have p01 : v ⬝ᵥ act μ (a 1) v = 0 := perpendicular μ hv ha
  have p02 : v ⬝ᵥ act μ (xa 0) v = 0 := perpendicular μ hv hb
  have p03 : v ⬝ᵥ act μ (xa 3) v = 0 := perpendicular μ hv hc
  -- `w = bv` and `c = a`
  have p23 : act μ (xa 0) v ⬝ᵥ act μ (xa 3) v = 0 := by
    have h := perpendicular μ (reversed μ hv (xa 0)) ha
    rwa [← act_mul, hab] at h
  -- `w = av` and `c = b`, where `bav = zabv = -abv`
  have p13 : act μ (a 1) v ⬝ᵥ act μ (xa 3) v = 0 := by
    have h := perpendicular μ (reversed μ hv (a 1)) hb
    rwa [← act_mul, hba, act_mul, reversed μ hv, dotProduct_neg, neg_eq_zero] at h
  -- `⟨av, bv⟩ = ⟨a²v, abv⟩ = -⟨v, abv⟩`
  have p12 : act μ (a 1) v ⬝ᵥ act μ (xa 0) v = 0 := by
    rw [← act_dot μ (a 1), ← act_mul, ← act_mul, ha, hab, hv, neg_dotProduct, p03, neg_zero]
  have n (g : Q8) : act μ g v ⬝ᵥ act μ g v = 1 := (act_dot μ g v v).trans unit
  -- four perpendicular unit vectors are linearly independent
  let F : Fin 4 → 𝔼 m := fun i =>
    WithLp.toLp 2 (![v, act μ (a 1) v, act μ (xa 0) v, act μ (xa 3) v] i)
  have orth : Orthonormal ℝ F := by
    rw [orthonormal_iff_ite]
    intro i j
    rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
    fin_cases i <;> fin_cases j <;>
      simp [F, unit, n, p01, p02, p03, p12, p13, p23, dotProduct_comm _ v,
        dotProduct_comm (act μ (xa 0) v) (act μ (a 1) v),
        dotProduct_comm (act μ (xa 3) v) (act μ (a 1) v),
        dotProduct_comm (act μ (xa 3) v) (act μ (xa 0) v)]
  simpa using orth.linearIndependent.fintype_card_le_finrank

end Matrices

/-- Part (a) of `grp.portrait.quaternion-four-dimensions`. -/
theorem noIsometriesInThree (m : ℕ) (hm : m ≤ 3) (H : Subgroup ((𝔼 m) ≃ᵢ (𝔼 m))) :
    ¬ Nonempty (H ≃* Q8) := by
  rintro ⟨e⟩
  obtain ⟨μ, hμ⟩ := orthogonalMatrices H e
  obtain ⟨v, unit, hv⟩ := reversedVector μ hμ
  have := fourRightAngles μ unit hv
  omega

/-! ### Step 4: four dimensions -/

/-- `a` carries `e₁, e₂, e₃, e₄` to `e₂, -e₁, e₄, -e₃`. -/
def α : Matrix (Fin 4) (Fin 4) ℝ := !![0, -1, 0, 0; 1, 0, 0, 0; 0, 0, 0, -1; 0, 0, 1, 0]

/-- `b` carries `e₁, e₂, e₃, e₄` to `e₃, -e₄, -e₁, e₂`. -/
def β : Matrix (Fin 4) (Fin 4) ℝ := !![0, 0, -1, 0; 0, 0, 0, 1; 1, 0, 0, 0; 0, -1, 0, 0]

/-- The unit vectors; `e 0` is the first one. -/
abbrev e (i : Fin 4) : Fin 4 → ℝ := Pi.single i 1

theorem images :
    (α *ᵥ e 0 = e 1 ∧ α *ᵥ e 1 = -e 0 ∧ α *ᵥ e 2 = e 3 ∧ α *ᵥ e 3 = -e 2) ∧
    (β *ᵥ e 0 = e 2 ∧ β *ᵥ e 1 = -e 3 ∧ β *ᵥ e 2 = -e 0 ∧ β *ᵥ e 3 = e 1) := by
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_⟩ <;> ext i <;> fin_cases i <;> simp [α, β]

/-- The three relations, checked on the four unit vectors. -/
theorem relations : α * α = -1 ∧ β * β = -1 ∧ β * α = -(α * β) := by
  obtain ⟨⟨a0, a1, a2, a3⟩, b0, b1, b2, b3⟩ := images
  refine ⟨?_, ?_, ?_⟩ <;> refine ext_of_mulVec_single fun i => ?_ <;> fin_cases i <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, ← mulVec_mulVec, neg_mulVec, one_mulVec,
      a0, a1, a2, a3, b0, b1, b2, b3, mulVec_neg, neg_neg]

/-- The eight matrices `±1, ±a, ±b, ±ab`, multiplied by the rules of `Q₈`. -/
noncomputable def τ : Q8 →* Matrix (Fin 4) (Fin 4) ℝ :=
  rules α β relations.1 relations.2.1 relations.2.2

/-- Where the eight matrices carry `e₁`. -/
theorem firstVector :
    (τ (a 0) *ᵥ e 0 = e 0 ∧ τ (a 1) *ᵥ e 0 = e 1 ∧ τ (a 2) *ᵥ e 0 = -e 0 ∧ τ (a 3) *ᵥ e 0 = -e 1) ∧
    (τ (xa 0) *ᵥ e 0 = e 2 ∧ τ (xa 1) *ᵥ e 0 = -e 3 ∧ τ (xa 2) *ᵥ e 0 = -e 2 ∧
      τ (xa 3) *ᵥ e 0 = e 3) := by
  obtain ⟨⟨a0, a1, a2, a3⟩, b0, b1, b2, b3⟩ := images
  have ab : (α * β) *ᵥ e 0 = e 3 := by rw [← mulVec_mulVec, b0, a2]
  refine ⟨⟨one_mulVec _, a0, ?_, ?_⟩, b0, ?_, ?_, ab⟩
  · exact (neg_mulVec _ _).trans (congrArg _ (one_mulVec _))
  · exact (neg_mulVec _ _).trans (congrArg _ a0)
  · exact (neg_mulVec _ _).trans (congrArg _ ab)
  · exact (neg_mulVec _ _).trans (congrArg _ b0)

/-- The eight vectors `±e₁, ±e₂, ±e₃, ±e₄`. -/
def signedUnitVectors : Set (Fin 4 → ℝ) := {e 0, -e 0, e 1, -e 1, e 2, -e 2, e 3, -e 3}

/-- The eight images of `e₁` are different, so the eight matrices are different. -/
theorem differentImages : Function.Injective fun g : Q8 => τ g *ᵥ e 0 := by
  obtain ⟨⟨a0, a1, a2, a3⟩, b0, b1, b2, b3⟩ := firstVector
  -- the number `w₁ + 2w₂ + 3w₃ + 4w₄` tells the eight images apart
  let k (w : Fin 4 → ℝ) : ℝ := w 0 + 2 * w 1 + 3 * w 2 + 4 * w 3
  intro g h hgh
  have hk : k (τ g *ᵥ e 0) = k (τ h *ᵥ e 0) := congrArg k hgh
  clear hgh
  revert g h
  refine eight ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> refine eight ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
    first
    | exact fun _ => rfl
    | (intro hk
       exfalso
       simp only [a0, a1, a2, a3, b0, b1, b2, b3] at hk
       norm_num [k, e, Pi.single_apply] at hk)

/-- The matrices of `τ` are orthogonal. -/
theorem orthogonal (g : Q8) : τ g ∈ orthogonalGroup (Fin 4) ℝ := by
  have hα : α ∈ orthogonalGroup (Fin 4) ℝ := by
    have h : star α = -α := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [α, star_apply]
    rw [mem_unitaryGroup_iff, h, mul_neg, relations.1, neg_neg]
  have hβ : β ∈ orthogonalGroup (Fin 4) ℝ := by
    have h : star β = -β := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [β, star_apply]
    rw [mem_unitaryGroup_iff, h, mul_neg, relations.2.1, neg_neg]
  have hA : τ (a 1) ∈ orthogonalGroup (Fin 4) ℝ := hα
  have hB : τ (xa 0) ∈ orthogonalGroup (Fin 4) ℝ := hβ
  -- `a` and `b` generate the group
  have gen : ∀ g : Q8, ∃ i j : Fin 4, g = a 1 ^ (i : ℕ) * xa 0 ^ (j : ℕ) := by decide
  obtain ⟨i, j, rfl⟩ := gen g
  rw [map_mul, map_pow, map_pow]
  exact mul_mem (pow_mem hA _) (pow_mem hB _)

/-- Part (b) of `grp.portrait.quaternion-four-dimensions`: a group of orthogonal `4 × 4` matrices
that is isomorphic to `Q₈`, whose eight elements carry `e₁` to the eight vectors
`±e₁, ±e₂, ±e₃, ±e₄`, each once. -/
theorem fourDimensions : ∃ G : Subgroup (orthogonalGroup (Fin 4) ℝ), Nonempty (G ≃* Q8) ∧
    Nat.card G = 8 ∧ signedUnitVectors.ncard = 8 ∧
    Set.BijOn (fun M : orthogonalGroup (Fin 4) ℝ => M.1 *ᵥ e 0) G signedUnitVectors := by
  let ν : Q8 →* orthogonalGroup (Fin 4) ℝ := τ.codRestrict _ orthogonal
  have inj : Function.Injective ν := fun g h hgh =>
    differentImages (congrArg (fun M : orthogonalGroup (Fin 4) ℝ => M.1 *ᵥ e 0) hgh)
  have iso : ν.range ≃* Q8 := (MonoidHom.ofInjective inj).symm
  have card : Nat.card ν.range = 8 := by
    rw [Nat.card_congr iso.toEquiv, Nat.card_eq_fintype_card]; exact QuaternionGroup.card
  obtain ⟨⟨a0, a1, a2, a3⟩, b0, b1, b2, b3⟩ := firstVector
  have bij : Set.BijOn (fun M : orthogonalGroup (Fin 4) ℝ => M.1 *ᵥ e 0) ν.range
      signedUnitVectors := by
    refine ⟨?_, ?_, ?_⟩
    · rintro _ ⟨g, rfl⟩
      change τ g *ᵥ e 0 ∈ signedUnitVectors
      revert g
      refine eight ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
        simp only [a0, a1, a2, a3, b0, b1, b2, b3, signedUnitVectors, Set.mem_insert_iff,
          Set.mem_singleton_iff, true_or, or_true]
    · rintro _ ⟨g, rfl⟩ _ ⟨h, rfl⟩ hgh
      exact congrArg ν (differentImages hgh)
    · rintro w (h | h | h | h | h | h | h | h) <;> rw [h]
      exacts [⟨_, ⟨_, rfl⟩, a0⟩, ⟨_, ⟨_, rfl⟩, a2⟩, ⟨_, ⟨_, rfl⟩, a1⟩, ⟨_, ⟨_, rfl⟩, a3⟩,
        ⟨_, ⟨_, rfl⟩, b0⟩, ⟨_, ⟨_, rfl⟩, b2⟩, ⟨_, ⟨_, rfl⟩, b3⟩, ⟨_, ⟨_, rfl⟩, b1⟩]
  refine ⟨ν.range, ⟨iso⟩, card, ?_, bij⟩
  rw [← bij.image_eq, bij.injOn.ncard_image]
  exact card

/-- `grp.portrait.quaternion-four-dimensions.proof`: parts (a) and (b). -/
theorem quaternionFourDimensions :
    (∀ m ≤ 3, ∀ H : Subgroup ((𝔼 m) ≃ᵢ (𝔼 m)), ¬ Nonempty (H ≃* Q8)) ∧
    ∃ G : Subgroup (orthogonalGroup (Fin 4) ℝ), Nonempty (G ≃* Q8) ∧
      Nat.card G = 8 ∧ signedUnitVectors.ncard = 8 ∧
      Set.BijOn (fun M : orthogonalGroup (Fin 4) ℝ => M.1 *ᵥ e 0) G signedUnitVectors :=
  ⟨noIsometriesInThree, fourDimensions⟩

end Arche.Lessons.Next.N11Portraits.QuaternionBody
