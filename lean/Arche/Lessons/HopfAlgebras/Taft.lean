import Arche.Lessons.HopfAlgebras.TaftAlgebra
import Mathlib.RingTheory.HopfAlgebra.Basic
import Mathlib.RingTheory.TensorProduct.Maps

/-! # The Hopf algebra of Taft

Steps 3 to 5 of ring.hopf.taft.proof. -/

namespace Arche.Lessons.HopfAlgebras.Taft

open TensorProduct Coalgebra TaftAlgebra

variable {k : Type*} [Field k] {q : k} {n : ℕ}

/-! ## Step 3: the bialgebra -/

section Comul
variable (q n)
/-- `G = g ⊗ g`. -/
noncomputable def GG : Taft q n ⊗[k] Taft q n := g q n ⊗ₜ g q n
/-- `X = x ⊗ 1 + g ⊗ x`. -/
noncomputable def XX : Taft q n ⊗[k] Taft q n := x q n ⊗ₜ 1 + g q n ⊗ₜ x q n
end Comul

lemma GG_pow : GG q n ^ n = 1 := by
  rw [GG, Algebra.TensorProduct.tmul_pow, g_pow, Algebra.TensorProduct.one_def]

/-- `XG = xg ⊗ g + g² ⊗ xg = q GX`. -/
lemma XX_mul_GG : XX q n * GG q n = q • (GG q n * XX q n) := by
  simp only [XX, GG, add_mul, mul_add, Algebra.TensorProduct.tmul_mul_tmul, x_mul_g, one_mul,
    mul_one, smul_add, TensorProduct.smul_tmul', TensorProduct.tmul_smul]

/-- `X^n = 0`, by the second step for `a = x ⊗ 1` and `b = g ⊗ x`. -/
lemma XX_pow (hn : 2 ≤ n) (hq : orderOf q = n) : XX q n ^ n = 0 := by
  have hab : (x q n ⊗ₜ[k] (1 : Taft q n)) * (g q n ⊗ₜ[k] x q n)
      = q • ((g q n ⊗ₜ[k] x q n) * (x q n ⊗ₜ[k] (1 : Taft q n))) := by
    simp only [Algebra.TensorProduct.tmul_mul_tmul, x_mul_g, one_mul, mul_one,
      TensorProduct.smul_tmul']
  rw [XX, add_pow_order q hn hq hab, Algebra.TensorProduct.tmul_pow,
    Algebra.TensorProduct.tmul_pow, x_pow, TensorProduct.zero_tmul, TensorProduct.tmul_zero,
    add_zero]

/-- `Δ : T → T ⊗ T`. -/
noncomputable def Δ (hn : 2 ≤ n) (hq : orderOf q = n) : Taft q n →ₐ[k] Taft q n ⊗[k] Taft q n :=
  lift (GG q n) (XX q n) GG_pow (XX_pow hn hq) XX_mul_GG

/-- `ε : T → k`. -/
def ε (hn : 2 ≤ n) : Taft q n →ₐ[k] k :=
  lift 1 0 (one_pow n) (zero_pow (by omega)) (by simp)

lemma Δ_g (hn : 2 ≤ n) (hq : orderOf q = n) : Δ hn hq (g q n) = g q n ⊗ₜ g q n := by
  simp [Δ, GG]
lemma Δ_x (hn : 2 ≤ n) (hq : orderOf q = n) :
    Δ hn hq (x q n) = x q n ⊗ₜ 1 + g q n ⊗ₜ x q n := by simp [Δ, XX]
lemma ε_g (hn : 2 ≤ n) : ε hn (g q n) = 1 := by simp [ε]
lemma ε_x (hn : 2 ≤ n) : ε hn (x q n) = 0 := by simp [ε]

/-- `T` is a bialgebra. The rules for a coalgebra are checked for `g` and `x`. -/
noncomputable abbrev bialgebra (hn : 2 ≤ n) (hq : orderOf q = n) : Bialgebra k (Taft q n) :=
  Bialgebra.ofAlgHom (Δ hn hq) (ε hn)
    (by
      apply hom_ext
      · simp [Δ, GG]
      · simp [Δ, GG, XX, TensorProduct.add_tmul, TensorProduct.tmul_add,
          Algebra.TensorProduct.one_def, add_assoc])
    (by apply hom_ext <;> simp [Δ, ε, GG, XX])
    (by apply hom_ext <;> simp [Δ, ε, GG, XX])

/-! ## Step 4: the antipode -/

/-- `g⁻¹ = g^(n-1)`. -/
def gi (q : k) (n : ℕ) : Taft q n := g q n ^ (n - 1)

lemma gi_mul (hn : 2 ≤ n) : gi q n * g q n = 1 := by
  rw [gi, ← pow_succ, show n - 1 + 1 = n by omega, g_pow]

lemma mul_gi (hn : 2 ≤ n) : g q n * gi q n = 1 := by
  rw [gi, ← pow_succ', show n - 1 + 1 = n by omega, g_pow]

lemma gi_pow : gi q n ^ n = 1 := by rw [gi, ← pow_mul, mul_comm, pow_mul, g_pow, one_pow]

/-- `x g⁻¹ = q⁻¹ g⁻¹ x`, in the form `g⁻¹ x = q x g⁻¹`. -/
lemma gi_mul_x (hn : 2 ≤ n) : gi q n * x q n = q • (x q n * gi q n) := by
  calc gi q n * x q n = gi q n * (x q n * g q n) * gi q n := by
        rw [mul_assoc, mul_assoc, mul_gi hn, mul_one]
    _ = q • (x q n * gi q n) := by
        rw [x_mul_g, mul_smul_comm, ← mul_assoc, gi_mul hn, one_mul, smul_mul_assoc]

/-- `x' = -g⁻¹x`. -/
def xi (q : k) (n : ℕ) : Taft q n := -(gi q n * x q n)

/-- `g'x' = q x'g'`. -/
lemma gi_mul_xi (hn : 2 ≤ n) : gi q n * xi q n = q • (xi q n * gi q n) := by
  rw [xi, mul_neg, neg_mul, smul_neg, mul_assoc (gi q n) (x q n), ← mul_smul_comm, ← gi_mul_x hn]

/-- `x'^n` is a multiple of `g^{-n} x^n = 0`. -/
lemma xi_pow (hn : 2 ≤ n) (hq0 : q ≠ 0) : xi q n ^ n = 0 := by
  have h : x q n * gi q n = q⁻¹ • (gi q n * x q n) := by
    rw [gi_mul_x hn, smul_smul, inv_mul_cancel₀ hq0, one_smul]
  have h2 : ∀ m : ℕ, ∃ r : k, (gi q n * x q n) ^ m = r • (gi q n ^ m * x q n ^ m) := by
    intro m
    induction m with
    | zero => exact ⟨1, by simp⟩
    | succ m ih =>
      obtain ⟨r, hr⟩ := ih
      refine ⟨r * q⁻¹ ^ m, ?_⟩
      rw [pow_succ, hr, smul_mul_assoc, mul_assoc, ← mul_assoc (x q n ^ m),
        pow_mul_swap q⁻¹ h, smul_mul_assoc, mul_smul_comm, smul_smul, mul_assoc (gi q n),
        ← pow_succ, ← mul_assoc, ← pow_succ]
  obtain ⟨r, hr⟩ := h2 n
  rw [xi, neg_pow, hr, x_pow, mul_zero, smul_zero, mul_zero]

lemma q_ne_zero (hn : 2 ≤ n) (hq : orderOf q = n) : q ≠ 0 := by
  rintro rfl
  have h := pow_orderOf_eq_one (0 : k)
  rw [hq, zero_pow (by omega)] at h
  exact zero_ne_one h

/-- The homomorphism from `T` to the opposite algebra. -/
def Sop (hn : 2 ≤ n) (hq : orderOf q = n) : Taft q n →ₐ[k] (Taft q n)ᵐᵒᵖ :=
  lift (MulOpposite.op (gi q n)) (MulOpposite.op (xi q n))
    (by rw [← MulOpposite.op_pow, gi_pow, MulOpposite.op_one])
    (by rw [← MulOpposite.op_pow, xi_pow hn (q_ne_zero hn hq), MulOpposite.op_zero])
    (by rw [← MulOpposite.op_mul, ← MulOpposite.op_mul, ← MulOpposite.op_smul, gi_mul_xi hn])

/-- The linear map `S`. -/
def S (hn : 2 ≤ n) (hq : orderOf q = n) : Taft q n →ₗ[k] Taft q n :=
  (MulOpposite.opLinearEquiv k).symm.toLinearMap ∘ₗ (Sop hn hq).toLinearMap

variable (hn : 2 ≤ n) (hq : orderOf q = n)

lemma S_mul (a b : Taft q n) : S hn hq (a * b) = S hn hq b * S hn hq a := by simp [S]
lemma S_one : S hn hq 1 = 1 := by simp [S]
lemma S_g : S hn hq (g q n) = gi q n := by simp [S, Sop]
lemma S_x : S hn hq (x q n) = xi q n := by simp [S, Sop]
lemma S_scalar (r : k) : S hn hq (algebraMap k _ r) = algebraMap k _ r := by
  rw [Algebra.algebraMap_eq_smul_one, map_smul, S_one]

/-- If `∑ S(h₁)h₂ = r` for the tensor `u`, then `∑ S(b₁)S(h₁)h₂b₂ = r ∑ S(b₁)b₂`. -/
lemma left_step (u v : Taft q n ⊗[k] Taft q n) (r : k)
    (hu : LinearMap.mul' k _ ((S hn hq).rTensor _ u) = algebraMap k _ r) :
    LinearMap.mul' k _ ((S hn hq).rTensor _ (u * v))
      = r • LinearMap.mul' k _ ((S hn hq).rTensor _ v) := by
  induction v with
  | add v w hv hw => simp only [mul_add, map_add, smul_add, hv, hw]
  | tmul b b' =>
    have h : LinearMap.mul' k _ ((S hn hq).rTensor _ (u * (b ⊗ₜ b')))
        = S hn hq b * LinearMap.mul' k _ ((S hn hq).rTensor _ u) * b' := by
      clear hu
      induction u with
      | add v w hv hw => simp only [add_mul, mul_add, map_add, hv, hw]
      | tmul a a' => simp [S_mul, mul_assoc]
    rw [h, hu, ← Algebra.commutes, mul_assoc, ← Algebra.smul_def]
    simp

/-- The same for `∑ a₁b₁S(b₂)S(a₂)`. -/
lemma right_step (u v : Taft q n ⊗[k] Taft q n) (r : k)
    (hv : LinearMap.mul' k _ ((S hn hq).lTensor _ v) = algebraMap k _ r) :
    LinearMap.mul' k _ ((S hn hq).lTensor _ (u * v))
      = r • LinearMap.mul' k _ ((S hn hq).lTensor _ u) := by
  induction u with
  | add v w hv hw => simp only [add_mul, map_add, smul_add, hv, hw]
  | tmul a a' =>
    have h : LinearMap.mul' k _ ((S hn hq).lTensor _ ((a ⊗ₜ a') * v))
        = a * LinearMap.mul' k _ ((S hn hq).lTensor _ v) * S hn hq a' := by
      clear hv
      induction v with
      | add v w hv hw => simp only [add_mul, mul_add, map_add, hv, hw]
      | tmul b b' => simp [S_mul, mul_assoc]
    rw [h, hv, ← Algebra.commutes, mul_assoc, ← Algebra.smul_def]
    simp

/-- `∑ S(h₁)h₂ = ε(h)1`. The elements with this property form a subalgebra with `g` and `x`. -/
lemma left_rule (h : Taft q n) :
    LinearMap.mul' k _ ((S hn hq).rTensor _ (Δ hn hq h)) = algebraMap k _ (ε hn h) := by
  induction h using induction with
  | scalar r =>
    rw [AlgHom.commutes, AlgHom.commutes, Algebra.TensorProduct.algebraMap_apply]
    simp [S_scalar]
  | hg => simp [Δ, ε, GG, S_g, gi_mul hn]
  | hx => simp [Δ, ε, XX, S_g, S_x, xi]
  | add a b ha hb => simp only [map_add, ha, hb]
  | mul a b ha hb =>
    rw [map_mul, left_step hn hq _ _ _ ha, hb, map_mul, map_mul, Algebra.smul_def]

/-- `∑ h₁S(h₂) = ε(h)1`. -/
lemma right_rule (h : Taft q n) :
    LinearMap.mul' k _ ((S hn hq).lTensor _ (Δ hn hq h)) = algebraMap k _ (ε hn h) := by
  induction h using induction with
  | scalar r =>
    rw [AlgHom.commutes, AlgHom.commutes, Algebra.TensorProduct.algebraMap_apply]
    simp [S_one]
  | hg => simp [Δ, ε, GG, S_g, mul_gi hn]
  | hx => simp [Δ, ε, XX, S_one, S_x, xi, ← mul_assoc, mul_gi hn]
  | add a b ha hb => simp only [map_add, ha, hb]
  | mul a b ha hb =>
    rw [map_mul, right_step hn hq _ _ _ hb, ha, map_mul, map_mul, Algebra.smul_def,
      Algebra.commutes]

/-- The Hopf algebra `T`. -/
noncomputable abbrev hopf : HopfAlgebra k (Taft q n) :=
  { bialgebra hn hq with
    antipode := S hn hq
    mul_antipode_rTensor_comul := LinearMap.ext (left_rule hn hq)
    mul_antipode_lTensor_comul := LinearMap.ext (right_rule hn hq) }

/-! ## Step 5: the square of the antipode -/

/-- `S²` as a homomorphism of algebras. -/
def SS : Taft q n →ₐ[k] Taft q n :=
  AlgHom.ofLinearMap (S hn hq ∘ₗ S hn hq) (by simp [S_one]) (fun a b => by simp [S_mul])

/-- `h ↦ g⁻¹hg`. -/
def conjg : Taft q n →ₐ[k] Taft q n :=
  AlgHom.ofLinearMap (LinearMap.mulLeft k (gi q n) ∘ₗ LinearMap.mulRight k (g q n))
    (by simp [gi_mul hn]) (fun a b => by
      simp only [LinearMap.comp_apply, LinearMap.mulLeft_apply, LinearMap.mulRight_apply]
      calc gi q n * (a * b * g q n) = gi q n * a * 1 * b * g q n := by simp [mul_assoc]
        _ = _ := by rw [← mul_gi hn]; simp only [mul_assoc])

lemma S_gi : S hn hq (gi q n) = g q n := by
  calc S hn hq (gi q n) = S hn hq (gi q n) * (gi q n * g q n) := by rw [gi_mul hn, mul_one]
    _ = S hn hq (g q n * gi q n) * g q n := by rw [S_mul, S_g, mul_assoc]
    _ = g q n := by rw [mul_gi hn, S_one, one_mul]

lemma conj_x (hn : 2 ≤ n) : gi q n * x q n * g q n = q • x q n := by
  rw [mul_assoc, x_mul_g, mul_smul_comm, ← mul_assoc, gi_mul hn, one_mul]

/-- `S²(x) = -S(x)S(g⁻¹) = g⁻¹xg = qx`. -/
lemma S_S_x : S hn hq (S hn hq (x q n)) = q • x q n := by
  rw [S_x, xi, map_neg, S_mul, S_gi, S_x, xi, neg_mul, neg_neg, conj_x hn]

/-- `S²(h) = g⁻¹hg`. -/
lemma S_S (h : Taft q n) : S hn hq (S hn hq h) = gi q n * h * g q n := by
  have e : SS hn hq = conjg hn := by
    apply hom_ext
    · change S hn hq (S hn hq (g q n)) = gi q n * (g q n * g q n)
      rw [S_g, S_gi, ← mul_assoc, gi_mul hn, one_mul]
    · change S hn hq (S hn hq (x q n)) = gi q n * (x q n * g q n)
      rw [S_S_x, ← mul_assoc, conj_x hn]
  rw [mul_assoc]
  exact congrArg (fun φ : Taft q n →ₐ[k] Taft q n => φ h) e

lemma SS_pow_g (m : ℕ) : (SS hn hq ^ m) (g q n) = g q n := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [pow_succ', AlgHom.mul_apply, ih]
    change S hn hq (S hn hq (g q n)) = _
    rw [S_g, S_gi]

/-- `S^{2m}(x) = q^m x`. -/
lemma SS_pow_x (m : ℕ) : (SS hn hq ^ m) (x q n) = q ^ m • x q n := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ', AlgHom.mul_apply, ih, map_smul]
    change q ^ m • S hn hq (S hn hq (x q n)) = _
    rw [S_S_x, smul_smul, pow_succ]

lemma S_pow_even (m : ℕ) (h : Taft q n) :
    ((S hn hq : Module.End k (Taft q n)) ^ (2 * m)) h = (SS hn hq ^ m) h := by
  induction m generalizing h with
  | zero => rfl
  | succ m ih =>
    rw [show 2 * (m + 1) = 2 * m + 2 by ring, pow_add, mul_apply_eq_comp, ih, pow_succ (SS hn hq),
      AlgHom.mul_apply, pow_two, mul_apply_eq_comp]
    rfl

/-- The coordinates for the basis `g^i x^j`. -/
noncomputable def coord (i j : ℕ) (hi : i < n) (hj : j < n) : Taft q n →ₗ[k] k :=
  (basis q hn (by rw [← hq, pow_orderOf_eq_one])).coord (⟨i, hi⟩, ⟨j, hj⟩)

lemma coord_monomial {i j i' j' : ℕ} (hi : i < n) (hj : j < n) (hi' : i' < n) (hj' : j' < n) :
    coord hn hq i j hi hj (g q n ^ i' * x q n ^ j') = if i' = i ∧ j' = j then 1 else 0 := by
  rw [coord, ← basis_apply q hn (by rw [← hq, pow_orderOf_eq_one]) (⟨i', hi'⟩, ⟨j', hj'⟩),
    Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_apply]
  congr 1
  simp only [Prod.mk.injEq, Fin.mk.injEq, eq_iff_iff]
  constructor <;> rintro ⟨rfl, rfl⟩ <;> exact ⟨rfl, rfl⟩

lemma x_ne_zero (hn : 2 ≤ n) (hq : orderOf q = n) : x q n ≠ 0 := by
  intro h
  have := coord_monomial hn hq (i := 0) (j := 1) (i' := 0) (j' := 1) (by omega) (by omega)
    (by omega) (by omega)
  simp [h] at this

/-- `S^{2m} = id` if and only if `n` divides `m`. -/
lemma SS_pow_eq_one (m : ℕ) : SS hn hq ^ m = 1 ↔ n ∣ m := by
  constructor
  · intro h
    have h1 := SS_pow_x hn hq m
    rw [h, AlgHom.one_apply] at h1
    rw [← hq, orderOf_dvd_iff_pow_eq_one]
    have h2 : (q ^ m - 1) • x q n = 0 := by rw [sub_smul, one_smul, ← h1, sub_self]
    exact sub_eq_zero.1 ((smul_eq_zero.1 h2).resolve_right (x_ne_zero hn hq))
  · rintro ⟨r, rfl⟩
    apply hom_ext
    · rw [SS_pow_g, AlgHom.one_apply]
    · rw [SS_pow_x, pow_mul, ← hq, pow_orderOf_eq_one, one_pow, one_smul, AlgHom.one_apply]

/-- An odd power of `S` is not the identity: `S^{2m+1}(x) = -q^m g⁻¹x`. -/
lemma S_pow_odd (m : ℕ) : (S hn hq : Module.End k (Taft q n)) ^ (2 * m + 1) ≠ 1 := by
  intro h
  have h1 := LinearMap.congr_fun h (x q n)
  rw [pow_succ', mul_apply_eq_comp, S_pow_even, SS_pow_x, map_smul, S_x, xi, gi,
    one_apply_eq_self] at h1
  have h2 := congrArg (coord hn hq 0 1 (by omega) (by omega)) h1
  have e1 := coord_monomial hn hq (i := 0) (j := 1) (i' := n - 1) (j' := 1) (by omega) (by omega)
    (by omega) (by omega)
  have e2 := coord_monomial hn hq (i := 0) (j := 1) (i' := 0) (j' := 1) (by omega) (by omega)
    (by omega) (by omega)
  rw [pow_one, ite_eq_right (by omega)] at e1
  simp only [pow_zero, pow_one, one_mul, and_self, ite_true] at e2
  rw [map_smul, map_neg, e1, e2] at h2
  simp at h2

/-- The order of `S` is `2n`. -/
lemma orderOf_S : orderOf (S hn hq : Module.End k (Taft q n)) = 2 * n := by
  have key : ∀ m : ℕ, (S hn hq : Module.End k (Taft q n)) ^ m = 1 ↔ 2 * n ∣ m := by
    intro m
    obtain ⟨r, rfl | rfl⟩ := Nat.even_or_odd' m
    · rw [Nat.mul_dvd_mul_iff_left (by omega), ← SS_pow_eq_one hn hq]
      constructor
      · intro h; refine AlgHom.ext fun a => ?_; rw [← S_pow_even, h]; rfl
      · intro h; refine LinearMap.ext fun a => ?_; rw [S_pow_even, h]; rfl
    · refine iff_of_false (S_pow_odd hn hq r) fun h => ?_
      have := (Dvd.intro n rfl : 2 ∣ 2 * n).trans h
      omega
  exact Nat.dvd_antisymm (orderOf_dvd_of_pow_eq_one ((key _).2 dvd_rfl))
    ((key _).1 (pow_orderOf_eq_one _))

/-- `T` is not commutative, since `q ≠ 1`. -/
lemma not_comm (hn : 2 ≤ n) (hq : orderOf q = n) : ¬ ∀ a b : Taft q n, a * b = b * a := by
  intro h
  have h1 := h (x q n) (g q n)
  rw [x_mul_g] at h1
  have e := coord_monomial hn hq (i := 1) (j := 1) (i' := 1) (j' := 1) (by omega) (by omega)
    (by omega) (by omega)
  have h2 := congrArg (coord hn hq 1 1 (by omega) (by omega)) h1
  simp only [pow_one, and_self, ite_true] at e
  rw [map_smul, e, smul_eq_mul, mul_one] at h2
  rw [h2, orderOf_one] at hq
  omega

/-- `T` is not cocommutative: the coordinate of `x` in the first place takes `Δ(x)` to `1` and
the exchanged tensor to `g`. -/
lemma not_cocomm : ¬ ∀ h : Taft q n, TensorProduct.comm k _ _ (Δ hn hq h) = Δ hn hq h := by
  intro h
  have h1 := h (x q n)
  have e1 := coord_monomial hn hq (i := 0) (j := 1) (i' := 0) (j' := 1) (by omega) (by omega)
    (by omega) (by omega)
  have e2 := coord_monomial hn hq (i := 0) (j := 1) (i' := 0) (j' := 0) (by omega) (by omega)
    (by omega) (by omega)
  have e3 := coord_monomial hn hq (i := 0) (j := 1) (i' := 1) (j' := 0) (by omega) (by omega)
    (by omega) (by omega)
  have e4 := coord_monomial hn hq (i := 0) (j := 0) (i' := 1) (j' := 0) (by omega) (by omega)
    (by omega) (by omega)
  have e5 := coord_monomial hn hq (i := 0) (j := 0) (i' := 0) (j' := 0) (by omega) (by omega)
    (by omega) (by omega)
  simp at e1 e2 e3 e4 e5
  have h2 := congrArg (fun t => coord hn hq 0 0 (by omega) (by omega) (TensorProduct.lid k _
    ((coord hn hq 0 1 (by omega) (by omega)).rTensor _ t))) h1
  simp [Δ, XX, e1, e2, e3, e4, e5] at h2

/-- **ring.hopf.taft.proof.** Let `q ∈ k` have the order `n ≥ 2`, and let `T` be the algebra with
the generators `g`, `x` and the relations `g^n = 1`, `x^n = 0`, `xg = q gx`.
(a) The `g^i x^j` with `0 ≤ i, j < n` form a basis, so `dim T = n²`.
(b) `T` is a Hopf algebra with the given values, and there `g⁻¹ = g^(n-1)`.
(c) `S²(h) = g⁻¹hg`, and `S` has the order `2n`.
It is neither commutative nor cocommutative. -/
theorem taft {k : Type*} [Field k] (q : k) (n : ℕ) (hn : 2 ≤ n) (hq : orderOf q = n) :
    ((∃ b : Module.Basis (Fin n × Fin n) k (Taft q n),
        ∀ p, b p = g q n ^ (p.1 : ℕ) * x q n ^ (p.2 : ℕ)) ∧
      Module.finrank k (Taft q n) = n ^ 2) ∧
    letI : HopfAlgebra k (Taft q n) := hopf hn hq
    (hopf hn hq).toAlgebra = instAlgebraTaft q n ∧
      ∃ gi : Taft q n, gi * g q n = 1 ∧ g q n * gi = 1 ∧
        (comul (R := k) (g q n) = g q n ⊗ₜ[k] g q n ∧
          comul (R := k) (x q n) = x q n ⊗ₜ[k] 1 + g q n ⊗ₜ[k] x q n ∧
          counit (R := k) (g q n) = 1 ∧ counit (R := k) (x q n) = 0 ∧
          HopfAlgebra.antipode k (g q n) = gi ∧ HopfAlgebra.antipode k (x q n) = -(gi * x q n)) ∧
        ((∀ h : Taft q n, HopfAlgebra.antipode k (HopfAlgebra.antipode k h) = gi * h * g q n) ∧
          orderOf (G := Module.End k (Taft q n)) (HopfAlgebra.antipode k) = 2 * n) ∧
        (¬ ∀ a b : Taft q n, a * b = b * a) ∧
        ¬ ∀ h : Taft q n, TensorProduct.comm k _ _ (comul (R := k) h) = comul h := by
  have hq1 : q ^ n = 1 := by rw [← hq, pow_orderOf_eq_one]
  refine ⟨⟨⟨basis q hn hq1, basis_apply q hn hq1⟩, ?_⟩, rfl, gi q n, gi_mul hn,
    mul_gi hn, ⟨Δ_g hn hq, Δ_x hn hq, ε_g (q := q) hn, ε_x (q := q) hn, S_g hn hq, S_x hn hq⟩,
    ⟨S_S hn hq, orderOf_S hn hq⟩, not_comm hn hq, not_cocomm hn hq⟩
  rw [Module.finrank_eq_card_basis (basis q hn hq1)]
  simp [pow_two]

end Arche.Lessons.HopfAlgebras.Taft
