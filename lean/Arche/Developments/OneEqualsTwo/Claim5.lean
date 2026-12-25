import Arche.Developments.OneEqualsTwo.Claim7

set_option autoImplicit false

namespace Arche.Developments.OneEqualsTwo.Claim5

/-!
Certificate for the claim `m5` of `dev.alg.laws.rank.one-equals-two`, "A strange example, made on
purpose?". A ring has a `1`, and its product need not be commutative. `R` and `R² = R × R` are left
modules by multiplication from the left, and right modules (`Rᵐᵒᵖ`) by multiplication from the right.
-/

/-- Two elements `a`, `b` that unpack and two elements `c`, `d` that pack. -/
def Packing {R : Type*} [Ring R] (a b c d : R) : Prop :=
  a * c = 1 ∧ b * d = 1 ∧ a * d = 0 ∧ b * c = 0 ∧ c * a + d * b = 1

/-- With such elements `x ↦ (xc, xd)` is an isomorphism of left modules, and `(p, q) ↦ pa + qb` is its
inverse. -/
def left {R : Type*} [Ring R] {a b c d : R} (h : Packing a b c d) : R ≃ₗ[R] R × R where
  toFun x := (x * c, x * d)
  map_add' x y := by simp only [add_mul, Prod.mk_add_mk]
  map_smul' s x := by simp only [smul_eq_mul, mul_assoc, Prod.smul_mk, RingHom.id_apply]
  invFun p := p.1 * a + p.2 * b
  left_inv x := by simp only [mul_assoc, ← mul_add, h.2.2.2.2, mul_one]
  right_inv p := by
    obtain ⟨h1, h2, h3, h4, -⟩ := h
    simp only [add_mul, mul_assoc, h1, h2, h3, h4, mul_one, mul_zero, add_zero, zero_add]

/-- With the same elements `x ↦ (ax, bx)` is an isomorphism of right modules, and
`(p, q) ↦ cp + dq` is its inverse. -/
def right {R : Type*} [Ring R] {a b c d : R} (h : Packing a b c d) : R ≃ₗ[Rᵐᵒᵖ] R × R where
  toFun x := (a * x, b * x)
  map_add' x y := by simp only [mul_add, Prod.mk_add_mk]
  map_smul' s x := by
    simp only [MulOpposite.smul_eq_mul_unop, mul_assoc, Prod.smul_mk, RingHom.id_apply]
  invFun p := c * p.1 + d * p.2
  left_inv x := by simp only [← mul_assoc, ← add_mul, h.2.2.2.2, one_mul]
  right_inv p := by
    obtain ⟨h1, h2, h3, h4, -⟩ := h
    simp only [mul_add, ← mul_assoc, h1, h2, h3, h4, one_mul, zero_mul, add_zero, zero_add]

/-- Every isomorphism of left modules gives such elements: `(c, d)` is the image of `1`, and `a`, `b`
are the elements that go to `(1, 0)` and `(0, 1)`. -/
theorem of_left {R : Type*} [Ring R] (e : R ≃ₗ[R] R × R) :
    Packing (e.symm (1, 0)) (e.symm (0, 1)) (e 1).1 (e 1).2 := by
  have he (x : R) : e x = (x * (e 1).1, x * (e 1).2) := by
    conv_lhs => rw [← mul_one x, ← smul_eq_mul, map_smul]
    rfl
  have ha := (he (e.symm (1, 0))).symm.trans (e.apply_symm_apply _)
  have hb := (he (e.symm (0, 1))).symm.trans (e.apply_symm_apply _)
  rw [Prod.mk.injEq] at ha hb
  refine ⟨ha.1, hb.2, ha.2, hb.1, e.injective ?_⟩
  rw [← smul_eq_mul, ← smul_eq_mul, map_add, map_smul, map_smul, e.apply_symm_apply,
    e.apply_symm_apply]
  ext <;> simp

/-- The same for right modules, with `(a, b)` as the image of `1`. -/
theorem of_right {R : Type*} [Ring R] (e : R ≃ₗ[Rᵐᵒᵖ] R × R) :
    Packing (e 1).1 (e 1).2 (e.symm (1, 0)) (e.symm (0, 1)) := by
  have he (x : R) : e x = ((e 1).1 * x, (e 1).2 * x) := by
    conv_lhs => rw [← one_mul x, ← op_smul_eq_mul, map_smul]
    rfl
  have ha := (he (e.symm (1, 0))).symm.trans (e.apply_symm_apply _)
  have hb := (he (e.symm (0, 1))).symm.trans (e.apply_symm_apply _)
  rw [Prod.mk.injEq] at ha hb
  refine ⟨ha.1, hb.2, hb.1, ha.2, e.injective ?_⟩
  rw [← op_smul_eq_mul, ← op_smul_eq_mul, map_add, map_smul, map_smul,
    e.apply_symm_apply, e.apply_symm_apply]
  ext <;> simp

/-- In the ring of the linear maps from the space of real sequences to itself, the maps `l` and `r`
unpack, and `v ↦ m(v, 0)` and `w ↦ m(0, w)` pack. -/
theorem sequences : ∃ a b c d : Module.End ℝ (ℕ → ℝ), Packing a b c d := by
  refine ⟨Claim7.l, Claim7.r, Claim7.pack.toLinearMap ∘ₗ LinearMap.inl ℝ _ _,
    Claim7.pack.toLinearMap ∘ₗ LinearMap.inr ℝ _ _, LinearMap.ext fun v => Claim7.l_m v 0,
    LinearMap.ext fun w => Claim7.r_m 0 w, LinearMap.ext fun w => Claim7.l_m 0 w,
    LinearMap.ext fun v => Claim7.r_m v 0, LinearMap.ext fun v => ?_⟩
  change Claim7.pack (Claim7.l v, 0) + Claim7.pack (0, Claim7.r v) = v
  rw [← map_add, Prod.mk_add_mk, add_zero, zero_add]
  exact Claim7.m_l_r v

/-- The claim `m5`. -/
theorem certificate :
    -- there is a ring with `1 ≠ 0` for which `R` and `R²` are isomorphic as left modules, and also as
    -- right modules
    (∃ (R : Type) (_ : Ring R), (1 : R) ≠ 0 ∧ Nonempty (R ≃ₗ[R] R × R) ∧
      Nonempty (R ≃ₗ[Rᵐᵒᵖ] R × R)) ∧
    -- for any ring they are isomorphic as left modules exactly when there are `a`, `b`, `c`, `d` with
    -- `ac = 1`, `bd = 1`, `ad = 0`, `bc = 0` and `ca + db = 1`
    (∀ (R : Type*) [Ring R], Nonempty (R ≃ₗ[R] R × R) ↔
      ∃ a b c d : R, a * c = 1 ∧ b * d = 1 ∧ a * d = 0 ∧ b * c = 0 ∧ c * a + d * b = 1) ∧
    -- and as right modules exactly under the same condition
    ∀ (R : Type*) [Ring R], Nonempty (R ≃ₗ[Rᵐᵒᵖ] R × R) ↔
      ∃ a b c d : R, a * c = 1 ∧ b * d = 1 ∧ a * d = 0 ∧ b * c = 0 ∧ c * a + d * b = 1 := by
  refine ⟨?_, fun R _ => ⟨fun ⟨e⟩ => ⟨_, _, _, _, of_left e⟩, fun ⟨_, _, _, _, h⟩ => ⟨left h⟩⟩,
    fun R _ => ⟨fun ⟨e⟩ => ⟨_, _, _, _, of_right e⟩, fun ⟨_, _, _, _, h⟩ => ⟨right h⟩⟩⟩
  obtain ⟨a, b, c, d, h⟩ := sequences
  exact ⟨Module.End ℝ (ℕ → ℝ), inferInstance, one_ne_zero, ⟨left h⟩, ⟨right h⟩⟩

end Arche.Developments.OneEqualsTwo.Claim5
