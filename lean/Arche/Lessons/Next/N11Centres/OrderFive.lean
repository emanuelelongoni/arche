import Arche.Lessons.Linear.FiniteOrderIntegerMatrices

/-!
# An integer matrix of order five needs size four
-/

namespace Arche.Lessons.Next.N11Centres.OrderFive

open Matrix Module Arche.Lessons.Linear.FiniteOrderIntegerMatrices

/-! ### Part (a) -/

/-- The integer vectors with five coordinates whose sum is zero. -/
def L : Submodule ℤ (Fin 5 → ℤ) where
  carrier := {x | x 0 + x 1 + x 2 + x 3 + x 4 = 0}
  zero_mem' := by simp
  add_mem' := by
    intro x y hx hy
    simp only [Set.mem_ofPred_eq, Pi.add_apply] at *
    linarith
  smul_mem' := by
    intro a x hx
    simp only [Set.mem_ofPred_eq, Pi.smul_apply, smul_eq_mul] at *
    linear_combination a * hx

lemma mem_L {x : Fin 5 → ℤ} : x ∈ L ↔ x 0 + x 1 + x 2 + x 3 + x 4 = 0 := Iff.rfl

/-- `c (x₁, …, x₅) = (x₅, x₁, x₂, x₃, x₄)`. -/
def c : L →ₗ[ℤ] L where
  toFun x := ⟨![x.1 4, x.1 0, x.1 1, x.1 2, x.1 3], by
    have h := mem_L.1 x.2
    rw [mem_L]
    change x.1 4 + x.1 0 + x.1 1 + x.1 2 + x.1 3 = 0
    linarith⟩
  map_add' x y := by
    apply Subtype.ext; funext i; fin_cases i <;> rfl
  map_smul' a x := by
    apply Subtype.ext; funext i; fin_cases i <;> rfl

/-- The coordinates of a vector of `L` in the basis are its partial sums. -/
def coords : L ≃ₗ[ℤ] (Fin 4 → ℤ) where
  toFun x := ![x.1 0, x.1 0 + x.1 1, x.1 0 + x.1 1 + x.1 2, x.1 0 + x.1 1 + x.1 2 + x.1 3]
  invFun a := ⟨![a 0, a 1 - a 0, a 2 - a 1, a 3 - a 2, -a 3], by
    rw [mem_L]
    change a 0 + (a 1 - a 0) + (a 2 - a 1) + (a 3 - a 2) + -a 3 = 0
    ring⟩
  map_add' x y := by
    funext i; fin_cases i <;> simp <;> ring
  map_smul' a x := by
    funext i; fin_cases i <;> simp <;> ring
  left_inv x := by
    have h := mem_L.1 x.2
    apply Subtype.ext; funext i; fin_cases i <;> simp
    linarith
  right_inv a := by
    funext i; fin_cases i <;> simp

/-- The basis `b₁, b₂, b₃, b₄` of `L`. -/
noncomputable def b : Basis (Fin 4) ℤ L := Basis.ofEquivFun coords

/-- `bᵢ = eᵢ - eᵢ₊₁`. -/
lemma b_apply (i : Fin 4) :
    (b i : Fin 5 → ℤ) = Pi.single i.castSucc 1 - Pi.single i.succ 1 := by
  rw [b, Basis.coe_ofEquivFun]
  funext j
  fin_cases i <;> fin_cases j <;> simp [coords, Fin.ext_iff]

/-- The matrix of the solution. -/
def C : Matrix (Fin 4) (Fin 4) ℤ := !![0,0,0,-1; 1,0,0,-1; 0,1,0,-1; 0,0,1,-1]

/-- `c b₁ = b₂`, `c b₂ = b₃`, `c b₃ = b₄`. -/
lemma c_b : c (b 0) = b 1 ∧ c (b 1) = b 2 ∧ c (b 2) = b 3 := by
  refine ⟨?_, ?_, ?_⟩ <;> apply Subtype.ext <;> funext j <;>
    simp only [c, LinearMap.coe_mk, AddHom.coe_mk, b_apply] <;>
    fin_cases j <;> simp [Fin.ext_iff]

/-- `c b₄ = e₅ - e₁ = -(b₁ + b₂ + b₃ + b₄)`. -/
lemma c_b_last : c (b 3) = -(b 0 + b 1 + b 2 + b 3) := by
  apply Subtype.ext
  funext j
  simp only [c, LinearMap.coe_mk, AddHom.coe_mk, Submodule.coe_neg, Submodule.coe_add, b_apply]
  fin_cases j <;> simp [Fin.ext_iff]

lemma matrix_c : LinearMap.toMatrix b b c = C := by
  ext i j
  rw [LinearMap.toMatrix_apply]
  obtain ⟨h0, h1, h2⟩ := c_b
  fin_cases j
  · change b.repr (c (b 0)) i = _
    rw [h0, Basis.repr_self]; fin_cases i <;> simp [C]
  · change b.repr (c (b 1)) i = _
    rw [h1, Basis.repr_self]; fin_cases i <;> simp [C]
  · change b.repr (c (b 2)) i = _
    rw [h2, Basis.repr_self]; fin_cases i <;> simp [C]
  · change b.repr (c (b 3)) i = _
    rw [c_b_last]
    simp only [map_neg, map_add, Basis.repr_self]
    fin_cases i <;> simp [C]

/-- `c⁵ = 1` and `c ≠ 1` on `L`. -/
lemma order_c : orderOf (c : Module.End ℤ L) = 5 := by
  have : Fact (Nat.Prime 5) := ⟨by norm_num⟩
  apply orderOf_eq_prime
  · ext x i
    simp only [pow_succ, pow_zero, one_mul, mul_apply_eq_comp, one_apply_eq_self]
    fin_cases i <;> rfl
  · intro h
    have e := congrArg (fun f : Module.End ℤ L => (f (b 0)).1 0) h
    simp [c, b_apply, Fin.ext_iff] at e

lemma order_C : orderOf C = 5 := by
  rw [← matrix_c]
  exact (MulEquiv.orderOf_eq (LinearMap.toMatrixAlgEquiv b).toMulEquiv c).trans order_c

/-! ### Part (b) -/

/-- The orders of `GL_m(𝔽₃)` for `m = 1, 2, 3` are `2`, `48` and `11232`. -/
lemma values : (∏ i : Fin 1, (3 ^ 1 - 3 ^ i.val)) = 2 ∧ (∏ i : Fin 2, (3 ^ 2 - 3 ^ i.val)) = 48 ∧
    (∏ i : Fin 3, (3 ^ 3 - 3 ^ i.val)) = 11232 := by
  refine ⟨?_, ?_, ?_⟩ <;> simp [Fin.prod_univ_succ]

/-- None of them is divisible by `5`. -/
lemma orders {m : ℕ} (hm : m ≤ 3) : ¬ 5 ∣ ∏ i : Fin m, (3 ^ m - 3 ^ i.val) := by
  obtain ⟨h1, h2, h3⟩ := values
  interval_cases m
  · simp
  · rw [h1]; norm_num
  · rw [h2]; norm_num
  · rw [h3]; norm_num

lemma none {m : ℕ} (hm : m ≤ 3) (M : Matrix (Fin m) (Fin m) ℤ) : orderOf M ≠ 5 := by
  intro h
  -- the powers of `M` form a finite group of invertible matrices
  have h5 : M ^ 5 = 1 := h ▸ pow_orderOf_eq_one M
  let g : GL (Fin m) ℤ := Units.ofPowEqOne M 5 h5 (by norm_num)
  have hg : orderOf g = 5 := by rw [← orderOf_units]; exact h
  have hc : Nat.card (Subgroup.zpowers g) = 5 := (Nat.card_zpowers g).trans hg
  have : Finite (Subgroup.zpowers g) := Nat.finite_of_card_ne_zero (by omega)
  -- calculation modulo three is injective on it
  obtain ⟨inj, -, -, size⟩ :=
    finiteOrderIntegerMatrices.2.2.2.2.1 (Subgroup.zpowers g) 3 Nat.prime_three (by decide)
  have ho : orderOf (reduce 3 g) = 5 := by
    have := orderOf_injective _ inj ⟨g, Subgroup.mem_zpowers g⟩
    rw [← Subgroup.orderOf_coe] at this
    exact this.trans hg
  -- Lagrange
  have d : orderOf (reduce 3 g) ∣ Nat.card (GL (Fin m) (ZMod 3)) := orderOf_dvd_natCard _
  rw [ho, size] at d
  exact orders hm d

/-- `x.grp.centres.order-five.solution`. The vectors `bᵢ = eᵢ - eᵢ₊₁` form a basis `b` of `L`, the
matrix of `c` in it is `C`, with the trace `-1` and the order `5`, and for `m ≤ 3` no integer matrix
of size `m` has the order `5`. -/
theorem solution :
    ((∀ i : Fin 4, (b i : Fin 5 → ℤ) = Pi.single i.castSucc 1 - Pi.single i.succ 1) ∧
      LinearMap.toMatrix b b c = !![0,0,0,-1; 1,0,0,-1; 0,1,0,-1; 0,0,1,-1] ∧
      LinearMap.trace ℤ L c = -1 ∧ orderOf (c : Module.End ℤ L) = 5 ∧ orderOf C = 5) ∧
    ∀ m ≤ 3, ∀ M : Matrix (Fin m) (Fin m) ℤ, orderOf M ≠ 5 := by
  refine ⟨⟨b_apply, matrix_c, ?_, order_c, order_C⟩, fun m hm M => none hm M⟩
  rw [LinearMap.trace_eq_matrix_trace ℤ b, matrix_c]
  simp [C, Matrix.trace, Fin.sum_univ_succ]

end Arche.Lessons.Next.N11Centres.OrderFive
