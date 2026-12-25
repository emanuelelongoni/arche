import Arche.Lessons.Exterior.Adjugate
import Arche.Lessons.Exterior.Product
import Arche.Lessons.First.L2Volume.Scaling

/-! Volumes with invertible values at bases, orientations, and maps between two spaces. -/

open Module
namespace Arche.Lessons.First.L2Volume.Units
open Scaling

universe u v w
variable {R : Type u} [CommRing R] {n : ℕ} {V : Type v} [AddCommGroup V] [Module R V]

/-! ### lin.volume.units -/

/-- Step 1: the matrices of a change of basis undo each other, so the volume of a basis is
invertible. -/
theorem isUnit_of_basis (b c : Basis (Fin n) R V) : IsUnit (omega b c) := by
  have product : b.toMatrix c * c.toMatrix b = 1 := b.toMatrix_mul_toMatrix_flip c
  have dets := congrArg Matrix.det product
  rw [Exterior.Product.uniqueness, Matrix.det_one] at dets
  rw [omega_apply]
  exact IsUnit.of_mul_eq_one _ dets

/-- Step 2: vectors with an invertible volume form a basis, by the adjugate matrix. -/
theorem basis_of_isUnit (b : Basis (Fin n) R V) (v : Fin n → V) (h : IsUnit (omega b v)) :
    ∃ c : Basis (Fin n) R V, ⇑c = v := by
  cases n with
  | zero => exact ⟨b, funext fun i => i.elim0⟩
  | succ n =>
    rw [omega_apply] at h
    obtain ⟨d, hd⟩ := h
    let X := b.toMatrix v
    let Y := (↑d⁻¹ : R) • X.adjugate
    obtain ⟨-, right, left, -⟩ := Exterior.Adjugate.identities X 0
    have cancel : (↑d⁻¹ : R) * X.det = 1 := by rw [← hd]; exact d.inv_mul
    have XY : X * Y = 1 := by rw [Matrix.mul_smul, right, smul_smul, cancel, one_smul]
    have YX : Y * X = 1 := by rw [Matrix.smul_mul, left, smul_smul, cancel, one_smul]
    have express (j) : v j = ∑ i, X i j • b i := (b.sum_repr (v j)).symm
    have back (j) : b j = ∑ i, Y i j • v i := by
      simp only [express, Finset.smul_sum, smul_smul]
      rw [Finset.sum_comm]
      simp only [← Finset.sum_smul]
      have entry (k) : ∑ i, Y i j * X k i = (1 : Matrix _ _ R) k j := by
        rw [← XY, Matrix.mul_apply]
        exact Finset.sum_congr rfl fun i _ => mul_comm _ _
      simp [entry, Matrix.one_apply]
    have independent : LinearIndependent R v := by
      rw [Fintype.linearIndependent_iff]
      intro c hc
      have column : X.mulVec c = 0 := by
        funext i
        have hi := congrArg (fun x => b.repr x i) hc
        simpa [X, Matrix.mulVec, dotProduct, Basis.toMatrix_apply, mul_comm] using hi
      have zero : c = 0 := by
        rw [← Matrix.one_mulVec c, ← YX, ← Matrix.mulVec_mulVec, column, Matrix.mulVec_zero]
      exact congrFun zero
    have spans : ⊤ ≤ Submodule.span R (Set.range v) := by
      rw [← b.span_eq, Submodule.span_le]
      rintro _ ⟨j, rfl⟩
      rw [back j]
      exact Submodule.sum_mem _ fun i _ =>
        Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
    exact ⟨Basis.mk independent spans, Basis.coe_mk independent spans⟩

/-- The volumes of part (b): they take invertible values at all bases. -/
def Sees (f : V [⋀^Fin n]→ₗ[R] R) : Prop := ∀ c : Basis (Fin n) R V, IsUnit (f c)

/-- Step 3: an invertible value at one basis makes the factor `u` in `f = u ω` invertible. -/
theorem factor_of_isUnit (b c : Basis (Fin n) R V) (f : V [⋀^Fin n]→ₗ[R] R)
    (h : IsUnit (f c)) : IsUnit (f b) := by
  have e : f c = f b * omega b c :=
    congrArg (fun g : V [⋀^Fin n]→ₗ[R] R => g c) (multiple b f)
  rw [e] at h
  exact isUnit_of_mul_isUnit_left h

/-- Step 3, conversely: `u ω` has invertible values at all bases. -/
theorem sees_smul (b : Basis (Fin n) R V) (d : Rˣ) : Sees ((d : R) • omega b) :=
  fun c => d.isUnit.mul (isUnit_of_basis b c)

theorem sees_iff (b : Basis (Fin n) R V) (f : V [⋀^Fin n]→ₗ[R] R) :
    Sees f ↔ ∃ d : Rˣ, f = (d : R) • omega b := by
  constructor
  · intro h
    exact ⟨(h b).unit, multiple b f⟩
  · rintro ⟨d, rfl⟩
    exact sees_smul b d

/-- Step 3: two such volumes differ by exactly one factor, and it is invertible. -/
theorem carries (b : Basis (Fin n) R V) {f g : V [⋀^Fin n]→ₗ[R] R} (hf : Sees f) (hg : Sees g) :
    ∃ d : Rˣ, g = (d : R) • f ∧ ∀ r : R, g = r • f → r = d := by
  obtain ⟨s, rfl⟩ := (sees_iff b f).mp hf
  obtain ⟨t, rfl⟩ := (sees_iff b g).mp hg
  refine ⟨t * s⁻¹, ?_, fun r hr => ?_⟩
  · rw [smul_smul, ← Units.val_mul, inv_mul_cancel_right]
  · have h := congrArg (fun k : V [⋀^Fin n]→ₗ[R] R => k b) hr
    simp only [_root_.smul_apply, omega_basis, smul_eq_mul, mul_one] at h
    rw [Units.val_mul, h, Units.mul_inv_cancel_right]

/-- Step 4: the coordinates of `w` in `b` form the product `X Z`. -/
theorem omega_change (b c d : Basis (Fin n) R V) :
    omega b d = omega b c * (c.toMatrix d).det := by
  rw [omega_apply, omega_apply, ← Exterior.Product.uniqueness, b.toMatrix_mul_toMatrix c]

/-- Step 4: a factor `u` cancels in the quotient. -/
theorem quotient (b c d : Basis (Fin n) R V) {f : V [⋀^Fin n]→ₗ[R] R} (hf : Sees f) :
    f d * ((hf c).unit⁻¹ : Rˣ) = (c.toMatrix d).det := by
  obtain ⟨s, hs⟩ := (sees_iff b f).mp hf
  have value : f d = f c * (c.toMatrix d).det := by
    rw [hs, _root_.smul_apply, _root_.smul_apply, omega_change b c d, smul_eq_mul, smul_eq_mul,
      mul_assoc]
  rw [value, mul_right_comm, IsUnit.mul_val_inv, one_mul]

section Orientation
variable {W : Type v} [AddCommGroup W] [Module ℝ W]

/-- Two bases have the same orientation if the quotient in (c) is positive. -/
def SameOrientation (c d : Basis (Fin n) ℝ W) : Prop := 0 < (c.toMatrix d).det

theorem value_ne_zero (b c : Basis (Fin n) ℝ W) : omega b c ≠ 0 := (isUnit_of_basis b c).ne_zero

/-- Step 5: the orientation is the same exactly when the values under `ω` have the same sign. -/
theorem same_iff (b c d : Basis (Fin n) ℝ W) :
    SameOrientation c d ↔ (0 < omega b c ↔ 0 < omega b d) := by
  have hc := value_ne_zero b c
  have hd := value_ne_zero b d
  have e := omega_change b c d
  unfold SameOrientation
  rcases lt_or_gt_of_ne hc with h | h
  · have flip : 0 < omega b c * (c.toMatrix d).det ↔ (c.toMatrix d).det < 0 :=
      ⟨fun p => not_le.mp fun q => p.not_ge (mul_nonpos_of_nonpos_of_nonneg h.le q),
        mul_pos_of_neg_of_neg h⟩
    rw [e, flip]
    rw [e] at hd
    have hz := right_ne_zero_of_mul hd
    constructor
    · intro p; exact ⟨fun q => absurd q h.not_gt, fun q => absurd q p.not_gt⟩
    · intro p
      exact lt_of_le_of_ne (not_lt.mp fun q => h.not_gt (p.mpr q)) hz.symm
  · rw [e, mul_pos_iff_of_pos_left h]
    exact ⟨fun p => ⟨fun _ => p, fun _ => h⟩, fun p => p.mp h⟩

theorem same_equivalence (b : Basis (Fin n) ℝ W) :
    Equivalence (SameOrientation : Basis (Fin n) ℝ W → Basis (Fin n) ℝ W → Prop) where
  refl c := (same_iff b c c).mpr Iff.rfl
  symm h := (same_iff b _ _).mpr ((same_iff b _ _).mp h).symm
  trans h k := (same_iff b _ _).mpr (((same_iff b _ _).mp h).trans ((same_iff b _ _).mp k))

/-- Step 5: the basis `-b₁, b₂, …, bₙ` has the value `-1`. -/
theorem exists_flipped (hn : 1 ≤ n) (b : Basis (Fin n) ℝ W) :
    ∃ c : Basis (Fin n) ℝ W, ⇑c = Function.update b ⟨0, hn⟩ (-b ⟨0, hn⟩) ∧ omega b c = -1 := by
  have value : omega b (Function.update b ⟨0, hn⟩ (-b ⟨0, hn⟩)) = -1 := by
    rw [AlternatingMap.map_update_neg, Function.update_eq_self, omega_basis]
  obtain ⟨c, hc⟩ := basis_of_isUnit b _ (by rw [value]; exact isUnit_one.neg)
  exact ⟨c, hc, by rw [hc, value]⟩

theorem two_classes (hn : 1 ≤ n) (b : Basis (Fin n) ℝ W) :
    Nat.card (Quotient ⟨SameOrientation, same_equivalence b⟩) = 2 := by
  let s : Setoid (Basis (Fin n) ℝ W) := ⟨SameOrientation, same_equivalence b⟩
  change Nat.card (Quotient s) = 2
  obtain ⟨c, -, hc⟩ := exists_flipped hn b
  have pos : 0 < omega b b := by rw [omega_basis]; exact one_pos
  have neg : ¬ 0 < omega b c := by rw [hc]; norm_num
  refine Nat.card_eq_two_iff.mpr ⟨Quotient.mk s b, Quotient.mk s c, ?_, ?_⟩
  · intro h
    exact neg (((same_iff b b c).mp (Quotient.exact h)).mp pos)
  · refine Set.eq_univ_of_forall fun q => ?_
    induction q using Quotient.inductionOn with
    | h d =>
      by_cases hd : 0 < omega b d
      · exact Or.inl (Quotient.sound ((same_iff b d b).mpr ⟨fun _ => pos, fun _ => hd⟩))
      · exact Or.inr (Quotient.sound ((same_iff b d c).mpr
          ⟨fun h => absurd h hd, fun h => absurd h neg⟩))

end Orientation

/-- lin.volume.units.proof. The four parts (a), (b), (c), (d) in this order; `ω` is any volume with
the value `1` at `b`, and (d) is about an arbitrary real space with a basis of `n ≥ 1` vectors. -/
theorem units (b : Basis (Fin n) R V) (ω : V [⋀^Fin n]→ₗ[R] R) (hω : ω b = 1) :
    (∀ v : Fin n → V, (∃ c : Basis (Fin n) R V, ⇑c = v) ↔ IsUnit (ω v)) ∧
    ((∀ f : V [⋀^Fin n]→ₗ[R] R, (∃ c : Basis (Fin n) R V, IsUnit (f c)) → Sees f) ∧
      (∀ f : V [⋀^Fin n]→ₗ[R] R, Sees f ↔ ∃ d : Rˣ, f = (d : R) • ω) ∧
      (∀ f g : V [⋀^Fin n]→ₗ[R] R, Sees f → Sees g →
        ∃ d : Rˣ, g = (d : R) • f ∧ ∀ r : R, g = r • f → r = d)) ∧
    (∀ (c d : Basis (Fin n) R V) (f : V [⋀^Fin n]→ₗ[R] R) (hf : Sees f),
      f d * ((hf c).unit⁻¹ : Rˣ) = (c.toMatrix d).det) ∧
    (∀ (W : Type v) [AddCommGroup W] [Module ℝ W] (m : ℕ), 1 ≤ m → Basis (Fin m) ℝ W →
      (∀ (f : W [⋀^Fin m]→ₗ[ℝ] ℝ), Sees f → ∀ c d : Basis (Fin m) ℝ W,
        (SameOrientation c d ↔ 0 < f d / f c)) ∧
      ∃ e : Equivalence (SameOrientation : Basis (Fin m) ℝ W → Basis (Fin m) ℝ W → Prop),
        Nat.card (Quotient ⟨SameOrientation, e⟩) = 2) := by
  have same : ω = omega b := by
    have h := multiple b ω
    rwa [hω, one_smul] at h
  subst same
  refine ⟨fun v => ⟨?_, basis_of_isUnit b v⟩, ⟨?_, sees_iff b, fun f g => carries b⟩,
    fun c d f hf => quotient b c d hf, ?_⟩
  · rintro ⟨c, rfl⟩
    exact isUnit_of_basis b c
  · rintro f ⟨c, hc⟩
    exact (sees_iff b f).mpr ⟨(factor_of_isUnit b c f hc).unit, multiple b f⟩
  · intro W _ _ m hm a
    refine ⟨fun f hf c d => ?_, same_equivalence a, two_classes hm a⟩
    have h := quotient a c d hf
    rw [Units.val_inv_eq_inv_val, IsUnit.unit_spec, ← div_eq_mul_inv] at h
    rw [h, SameOrientation]

/-! ### lin.volume.false-two-spaces -/

section TwoSpaces
variable {K : Type u} [Field K] {E : Type v} [AddCommGroup E] [Module K E]
  {F : Type w} [AddCommGroup F] [Module K F]

/-- Other bases multiply the determinant by an invertible number. -/
theorem change_bases (T : E →ₗ[K] F) (b b' : Basis (Fin n) K E) (c c' : Basis (Fin n) K F) :
    ∃ d : Kˣ, (LinearMap.toMatrix b' c' T).det = d * (LinearMap.toMatrix b c T).det := by
  have hb := isUnit_of_basis b b'
  have hc := isUnit_of_basis c' c
  rw [omega_apply] at hb hc
  refine ⟨hc.unit * hb.unit, ?_⟩
  rw [← basis_toMatrix_mul_linearMap_toMatrix_mul_basis_toMatrix b' b c' c T,
    Exterior.Product.uniqueness, Exterior.Product.uniqueness, Units.val_mul, IsUnit.unit_spec,
    IsUnit.unit_spec, mul_right_comm]

/-- With a volume chosen on each side there is exactly one factor. -/
theorem relative_factor (T : E →ₗ[K] F) (b : Basis (Fin n) K E) (f : E [⋀^Fin n]→ₗ[K] K)
    (g : F [⋀^Fin n]→ₗ[K] K) (hf : f ≠ 0) :
    ∃! δ : K, ∀ v : Fin n → E, g (fun i => T (v i)) = δ * f v := by
  have fb : f b ≠ 0 := fun h => hf (by rw [multiple b f, h, zero_smul])
  refine ⟨g (fun i => T (b i)) / f b, fun v => ?_, fun δ h => ?_⟩
  · have hg : g (fun i => T (v i)) = g (fun i => T (b i)) * omega b v :=
      congrArg (fun k : E [⋀^Fin n]→ₗ[K] K => k v) (multiple b (g.compLinearMap T))
    have hv : f v = f b * omega b v :=
      congrArg (fun k : E [⋀^Fin n]→ₗ[K] K => k v) (multiple b f)
    rw [hg, hv, ← mul_assoc, div_mul_cancel₀ _ fb]
  · exact (eq_div_iff fb).mpr (h b).symm

end TwoSpaces

/-- The bases `1` and `2` of `ℚ`, and the two matrices of the identity map. -/
theorem rulers : ∃ one two : Basis (Fin 1) ℚ ℚ, one 0 = 1 ∧ two 0 = 2 ∧
    LinearMap.toMatrix one one (LinearMap.id : ℚ →ₗ[ℚ] ℚ) = !![1] ∧
    LinearMap.toMatrix one two (LinearMap.id : ℚ →ₗ[ℚ] ℚ) = !![1 / 2] := by
  let one : Basis (Fin 1) ℚ ℚ := Basis.singleton (Fin 1) ℚ
  let two : Basis (Fin 1) ℚ ℚ :=
    one.isUnitSMul (w := fun _ => (2 : ℚ)) fun _ => IsUnit.mk0 _ two_ne_zero
  have h1 : one 0 = 1 := Basis.singleton_apply _ _ _
  have h2 : two 0 = 2 := by
    rw [Basis.isUnitSMul_apply, h1, smul_eq_mul, mul_one]
  refine ⟨one, two, h1, h2, ?_, ?_⟩
  · ext i j
    fin_cases i; fin_cases j
    simp [LinearMap.toMatrix_apply]
  · have half : one 0 = (1 / 2 : ℚ) • two 0 := by rw [h1, h2]; norm_num
    ext i j
    fin_cases i; fin_cases j
    change LinearMap.toMatrix one two LinearMap.id 0 0 = 1 / 2
    rw [LinearMap.toMatrix_apply, LinearMap.id_apply, half, map_smul, Basis.repr_self]
    simp

/-- lin.volume.false-two-spaces.witness. The two matrices and their determinants, the negation of
the claim, and then the statements under "Where the argument breaks" and "What is true". -/
theorem falseTwoSpaces :
    (∃ one two : Basis (Fin 1) ℚ ℚ, one 0 = 1 ∧ two 0 = 2 ∧
      LinearMap.toMatrix one one (LinearMap.id : ℚ →ₗ[ℚ] ℚ) = !![1] ∧
      LinearMap.toMatrix one two (LinearMap.id : ℚ →ₗ[ℚ] ℚ) = !![1 / 2] ∧
      (LinearMap.toMatrix one one (LinearMap.id : ℚ →ₗ[ℚ] ℚ)).det = 1 ∧
      (LinearMap.toMatrix one two (LinearMap.id : ℚ →ₗ[ℚ] ℚ)).det = 1 / 2) ∧
    (¬ ∀ (K V W : Type) [Field K] [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
      (n : ℕ) (T : V →ₗ[K] W) (b b' : Basis (Fin n) K V) (c c' : Basis (Fin n) K W),
      (LinearMap.toMatrix b c T).det = (LinearMap.toMatrix b' c' T).det) ∧
    (∀ (K : Type u) (V : Type v) (W : Type w) [Field K] [AddCommGroup V] [Module K V]
      [AddCommGroup W] [Module K W] (n : ℕ) (T : V →ₗ[K] W) (b b' : Basis (Fin n) K V)
      (c c' : Basis (Fin n) K W),
      (∀ S : V →ₗ[K] V, (LinearMap.toMatrix b b S).det = (LinearMap.toMatrix b' b' S).det) ∧
      (∃ d : Kˣ, (LinearMap.toMatrix b' c' T).det = d * (LinearMap.toMatrix b c T).det) ∧
      ((LinearMap.toMatrix b' c' T).det = 0 ↔ (LinearMap.toMatrix b c T).det = 0) ∧
      (∀ (f : V [⋀^Fin n]→ₗ[K] K) (g : W [⋀^Fin n]→ₗ[K] K), f ≠ 0 → g ≠ 0 →
        ∃! δ : K, ∀ v : Fin n → V, g (fun i => T (v i)) = δ * f v)) ∧
    (∃ f g : ℚ [⋀^Fin 1]→ₗ[ℚ] ℚ, f ≠ 0 ∧ g ≠ 0 ∧
      (∀ v, f (fun i => (LinearMap.id : ℚ →ₗ[ℚ] ℚ) (v i)) = 1 * f v) ∧
      (∀ v, g (fun i => (LinearMap.id : ℚ →ₗ[ℚ] ℚ) (v i)) = 2 * f v) ∧
      (∀ v, f (fun i => (LinearMap.id : ℚ →ₗ[ℚ] ℚ) (v i)) = 1 / 2 * g v)) := by
  obtain ⟨one, two, h1, h2, m1, m2⟩ := rulers
  have d1 : (LinearMap.toMatrix one one (LinearMap.id : ℚ →ₗ[ℚ] ℚ)).det = 1 := by
    rw [m1, Matrix.det_fin_one]; rfl
  have d2 : (LinearMap.toMatrix one two (LinearMap.id : ℚ →ₗ[ℚ] ℚ)).det = 1 / 2 := by
    rw [m2, Matrix.det_fin_one]; rfl
  refine ⟨⟨one, two, h1, h2, m1, m2, d1, d2⟩, fun claim => ?_, ?_, ?_⟩
  · have h := claim ℚ ℚ ℚ 1 LinearMap.id one one one two
    rw [d1, d2] at h
    norm_num at h
  · intro K V W _ _ _ _ _ n T b b' c c'
    obtain ⟨d, hd⟩ := change_bases T b b' c c'
    refine ⟨fun S => ?_, ⟨d, hd⟩, ?_, fun f g hf _ => relative_factor T b f g hf⟩
    · rw [scales_matrix (scales_omega b S) b, scales_matrix (scales_omega b S) b']
    · rw [hd, Units.mul_right_eq_zero]
  · have value : omega one one = 1 := omega_basis one
    have nonzero : omega one ≠ 0 := fun h => by
      rw [h] at value
      exact zero_ne_one value
    refine ⟨omega one, (2 : ℚ) • omega one, nonzero, smul_ne_zero two_ne_zero nonzero,
      fun v => (one_mul _).symm, fun v => rfl, fun v => ?_⟩
    change omega one v = 1 / 2 * (2 * omega one v)
    ring

end Arche.Lessons.First.L2Volume.Units
