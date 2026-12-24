import Arche.Lessons.MissingAlgebra.Descent.LargerField
import TauCeti.Algebra.CrossedProduct.Cyclic
import Mathlib.RingTheory.Norm.Transitivity

/-! Cyclic algebras: presentation, norms, and the passage to a larger cyclic field. -/

open scoped TensorProduct
open Module TauCeti TauCeti.CrossedProduct

namespace Arche.Lessons.MissingAlgebra.Descent.CyclicAlgebra

set_option autoImplicit false

universe u
variable {K L : Type u} [Field K] [Field L] [Algebra K L] [FiniteDimensional K L]
variable {g : L ≃ₐ[K] L} (hg : ∀ σ, σ ∈ Subgroup.zpowers g)

theorem ord_pos : 0 < orderOf g := orderOf_pos g

include hg in
theorem exists_idx (σ : L ≃ₐ[K] L) : ∃ i, i < orderOf g ∧ g ^ i = σ := by
  classical
  have h := (isOfFinOrder_of_finite g).mem_zpowers_iff_mem_range_orderOf.1 (hg σ)
  obtain ⟨i, hi, h⟩ := Finset.mem_image.1 h
  exact ⟨i, Finset.mem_range.1 hi, h⟩

/-- The exponent `i < n` with `σ = gⁱ`. -/
noncomputable def idx (σ : L ≃ₐ[K] L) : ℕ := (exists_idx hg σ).choose
theorem idx_lt (σ : L ≃ₐ[K] L) : idx hg σ < orderOf g := (exists_idx hg σ).choose_spec.1
theorem pow_idx (σ : L ≃ₐ[K] L) : g ^ idx hg σ = σ := (exists_idx hg σ).choose_spec.2
theorem idx_eq {σ : L ≃ₐ[K] L} {i : ℕ} (hi : i < orderOf g) (h : g ^ i = σ) : idx hg σ = i :=
  pow_injOn_Iio_orderOf (idx_lt hg σ) hi ((pow_idx hg σ).trans h.symm)

section Lift
variable {R : Type*} [Ring R] [Algebra K R] (f : L →ₐ[K] R) (T : R) (hT : ∀ x, T * f x = f (g x) * T)

omit [FiniteDimensional K L] in
include hT in
theorem pow_mul_f (i : ℕ) (x : L) : T ^ i * f x = f ((g ^ i) x) * T ^ i := by
  induction i generalizing x with
  | zero => simp
  | succ i ih => rw [pow_succ, mul_assoc, hT, ← mul_assoc, ih, mul_assoc, ← pow_succ]; rfl

/-- A field `L` and an element `T` with `Tx = g(x)T` and `Tⁿ = b` give a homomorphism of `(L, g, b)`. -/
noncomputable def lift (b : Kˣ) (hb : T ^ orderOf g = algebraMap K R b) :
    CrossedProduct (TwoCocycle.cyclic hg b) →ₐ[K] R :=
  CrossedProduct.lift ⟨(f, fun σ => T ^ idx hg σ), fun σ x => by
      have := pow_mul_f f T hT (idx hg σ) x
      rwa [pow_idx] at this, fun σ τ => by
      have h := TwoCocycle.cyclic_toFun_pow hg b (idx_lt hg σ) (idx_lt hg τ)
      rw [pow_idx, pow_idx] at h
      change T ^ _ * T ^ _ = f _ * T ^ _
      rw [h, ← pow_add]
      split_ifs with hc
      · have h1 : idx hg (σ * τ) = idx hg σ + idx hg τ - orderOf g := by
          have := idx_lt hg σ
          have := idx_lt hg τ
          refine idx_eq hg (by omega) ?_
          have h2 : g ^ (idx hg σ + idx hg τ - orderOf g) * g ^ orderOf g = σ * τ := by
            rw [← pow_add, Nat.sub_add_cancel hc, pow_add, pow_idx, pow_idx]
          rwa [pow_orderOf_eq_one, mul_one] at h2
        have h3 : f ((Units.map (algebraMap K L : K →* L) b : Lˣ) : L) = algebraMap K R b := f.commutes _
        rw [h1, h3, ← hb, ← pow_add, Nat.add_sub_cancel' hc]
      · have h1 : idx hg (σ * τ) = idx hg σ + idx hg τ :=
          idx_eq hg (not_le.1 hc) (by rw [pow_add, pow_idx, pow_idx])
        rw [h1, Units.val_one, map_one, one_mul], by
      have h := TwoCocycle.cyclic_toFun_pow hg b (ord_pos (g := g)) (ord_pos (g := g))
      rw [ite_eq_right (by have := ord_pos (g := g); omega), pow_zero] at h
      change T ^ _ = f _
      rw [h, idx_eq hg (ord_pos (g := g)) (pow_zero g), pow_zero, Units.val_one, map_one]⟩

end Lift

/-- The algebra contains an element `u` with `ux = g(x)u` and `uⁿ = b`. -/
theorem exists_u (b : Kˣ) : ∃ u : CrossedProduct (TwoCocycle.cyclic hg b),
    (∀ x, u * inc _ x = inc _ (g x) * u) ∧ u ^ orderOf g = algebraMap K _ (b : K) := by
  by_cases h : 1 < orderOf g
  · exact ⟨basis _ g, fun x => basis_mul_inc g x, basis_pow_eq_algebraMap
      (fun i j hi hj => TwoCocycle.cyclic_toFun_pow hg b hi hj) h (pow_orderOf_eq_one g)⟩
  · have h1 : orderOf g = 1 := by have := ord_pos (g := g); omega
    refine ⟨algebraMap K _ (b : K), fun x => ?_, by rw [h1, pow_one]⟩
    have h2 : g x = x := DFunLike.congr_fun (orderOf_eq_one_iff.1 h1) x
    rw [h2]
    exact Algebra.commutes _ _

variable [IsGalois K L]

include hg in
theorem orderOf_eq : orderOf g = finrank K L := by
  rw [← IsGalois.card_aut_eq_finrank]
  exact orderOf_eq_card_of_forall_mem_zpowers hg

/-- Two crossed products of `L` are isomorphic if there is a homomorphism. -/
theorem class_eq_of_hom {c d : TwoCocycle K L} (f : CrossedProduct d →ₐ[K] CrossedProduct c) :
    BrauerGroup.crossedProductClass d = BrauerGroup.crossedProductClass c := by
  have hi : Function.Injective f.toLinearMap := f.toRingHom.injective
  have hd : finrank K (CrossedProduct d) = finrank K (CrossedProduct c) := by
    rw [finrank_eq_finrank_sq, finrank_eq_finrank_sq]
  let e := AlgEquiv.ofBijective f ⟨hi, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hd).1 hi⟩
  rw [BrauerGroup.crossedProductClass_def, BrauerGroup.crossedProductClass_def]
  exact BrauerGroup.mk_eq_mk_of_algEquiv e

/-- `ring.simple-algebras.cyclic` (a): every crossed product of a cyclic extension is a cyclic algebra. -/
theorem exists_cyclic (c : TwoCocycle K L) : ∃ b : Kˣ,
    BrauerGroup.crossedProductClass c = BrauerGroup.crossedProductClass (TwoCocycle.cyclic hg b) := by
  let T := basis c g
  have hT : ∀ x, T * inc c x = inc c (g x) * T := fun x => basis_mul_inc g x
  -- the powers of `T` are the elements `u_σ` up to factors in `Lˣ`
  have hy : ∀ i : ℕ, ∃ y : Lˣ, basis c (g ^ i) = inc c y * T ^ i := fun i => by
    induction i with
    | zero => exact ⟨c.toFun 1 1, by rw [pow_zero, pow_zero, mul_one, basis_one]⟩
    | succ i ih =>
      obtain ⟨y, hy⟩ := ih
      refine ⟨(c.toFun (g ^ i) g)⁻¹ * y, ?_⟩
      have h1 := basis_mul_basis (c := c) (g ^ i) g
      rw [hy, ← pow_succ] at h1
      rw [Units.val_mul, map_mul, mul_assoc, pow_succ T, ← mul_assoc (inc c y), h1, ← mul_assoc, ← map_mul,
        Units.inv_mul, map_one, one_mul]
  -- so `Tⁿ` is central
  have hcen : T ^ orderOf g ∈ Subalgebra.center K (CrossedProduct c) := by
    rw [Subalgebra.mem_center_iff]
    have hx : ∀ x, T ^ orderOf g * inc c x = inc c x * T ^ orderOf g := fun x => by
      rw [pow_mul_f (inc c) T hT, pow_orderOf_eq_one]; rfl
    intro z
    induction z using CrossedProduct.induction_on with
    | zero => simp
    | add a b ha hb => rw [mul_add, add_mul, ha, hb]
    | smul_basis σ x =>
      obtain ⟨y, hy⟩ := hy (idx hg σ)
      rw [pow_idx] at hy
      rw [smul_def, hy, ← mul_assoc, ← map_mul, mul_assoc, ← pow_add, add_comm, pow_add, ← mul_assoc,
        ← hx, mul_assoc]
  rw [Algebra.IsCentral.center_eq_bot, Algebra.mem_bot] at hcen
  obtain ⟨b, hb⟩ := hcen
  have hb0 : b ≠ 0 := by
    rintro rfl
    have h1 := (isUnit_basis c g).pow (orderOf g)
    rw [map_zero] at hb
    rw [show basis c g ^ orderOf g = 0 from hb.symm] at h1
    exact not_isUnit_zero h1
  exact ⟨Units.mk0 b hb0, (class_eq_of_hom (lift hg (inc c) T hT (Units.mk0 b hb0) hb.symm)).symm⟩

omit [IsGalois K L] in
include hg in
/-- The product over the group. -/
theorem prod_group (F : (L ≃ₐ[K] L) → L) : ∏ i ∈ Finset.range (orderOf g), F (g ^ i) = ∏ σ, F σ :=
  Finset.prod_bij (fun i _ => g ^ i) (fun _ _ => Finset.mem_univ _)
    (fun _ hi _ hj h => pow_injOn_Iio_orderOf (Finset.mem_range.1 hi) (Finset.mem_range.1 hj) h)
    (fun σ _ => ⟨idx hg σ, Finset.mem_range.2 (idx_lt hg σ), pow_idx hg σ⟩) fun _ _ => rfl

/-- `ring.simple-algebras.cyclic` (b): the class is trivial if and only if `b` is a norm. -/
theorem class_eq_one_iff (b : Kˣ) :
    BrauerGroup.crossedProductClass (TwoCocycle.cyclic hg b) = 1 ↔ ∃ y : L, Algebra.norm K y = b := by
  rw [BrauerGroup.crossedProductClass_eq_one_iff]
  constructor
  · intro h
    by_cases h1 : orderOf g = 1
    · exact ⟨algebraMap K L b, by rw [Algebra.norm_algebraMap, ← orderOf_eq hg, h1, pow_one]⟩
    obtain ⟨β, hβ⟩ := TwoCocycle.cohomologous_iff.1 h
    refine ⟨β g, (algebraMap K L).injective ?_⟩
    rw [Algebra.norm_eq_prod_automorphisms, ← prod_group hg fun σ => σ (β g : L)]
    obtain ⟨n, hn⟩ : ∃ n, orderOf g = n + 1 := ⟨orderOf g - 1, by have := ord_pos (g := g); omega⟩
    -- multiply the values `c(gⁱ, g)`
    have h1 : ∀ i, i < orderOf g → ((TwoCocycle.cyclic hg b).toFun (g ^ i) g : L) * β (g ^ (i + 1)) =
        (g ^ i) (β g) * β (g ^ i) := fun i _ => by
      rw [hβ, TwoCocycle.toFun_one, Units.val_one, one_mul, ← pow_succ, mul_right_comm,
        Units.inv_mul_cancel_right]
    have h2 : ∀ m, m ≤ n → (∏ i ∈ Finset.range m, (g ^ i) (β g : L)) * β 1 = β (g ^ m) := fun m hm => by
      induction m with
      | zero => simp
      | succ m ih =>
        have h3 := h1 m (by omega)
        have h4 := TwoCocycle.cyclic_toFun_pow hg b (i := m) (j := 1) (by omega) (by omega)
        rw [pow_one, ite_eq_right (by omega)] at h4
        rw [h4, Units.val_one, one_mul] at h3
        rw [Finset.prod_range_succ, mul_right_comm, ih (by omega), h3, mul_comm]
    have h5 := h1 n (by omega)
    rw [← hn, pow_orderOf_eq_one] at h5
    have h6 : ((TwoCocycle.cyclic hg b).toFun (g ^ n) g : L) = algebraMap K L b := by
      have h4 := TwoCocycle.cyclic_toFun_pow hg b (i := n) (j := 1) (by omega) (by omega)
      rw [pow_one, ite_eq_left (by omega)] at h4
      rw [h4]; rfl
    rw [h6] at h5
    refine mul_right_cancel₀ (β 1).ne_zero ?_
    rw [h5, hn, Finset.prod_range_succ, mul_right_comm, h2 n le_rfl, mul_comm]
  · rintro ⟨y, hy⟩
    let f : L →ₐ[K] Module.End K L := Algebra.lmul K L
    let T : Module.End K L := f y * g.toLinearMap
    have hT : ∀ x, T * f x = f (g x) * T := fun x => LinearMap.ext fun z => by
      change y * g (x * z) = g x * (y * g z)
      rw [map_mul]; ring
    have hpow : ∀ i x, (T ^ i) x = (∏ j ∈ Finset.range i, (g ^ j) y) * (g ^ i) x := fun i x => by
      induction i generalizing x with
      | zero => simp
      | succ i ih =>
        rw [pow_succ, Finset.prod_range_succ]
        change (T ^ i) (y * g x) = _
        rw [ih, map_mul, mul_assoc]; rfl
    refine TwoCocycle.one_cohomologous_of_algHom_end _ (lift hg f T hT b (LinearMap.ext fun x => ?_)) rfl
    rw [hpow, prod_group hg fun σ => σ y, ← Algebra.norm_eq_prod_automorphisms, hy, pow_orderOf_eq_one]
    exact (Algebra.smul_def _ _).symm

/-! ### The larger field -/

variable {L' : Type u} [Field L'] [Algebra K L'] [Algebra L L'] [IsScalarTower K L L']
  [FiniteDimensional K L'] [IsGalois K L']

open LargerField in
/-- Step 5: `(L', g', bᵐ)` has the class of `(L, g, b)` if `g'` restricts to `g`. -/
theorem class_up {g' : L' ≃ₐ[K] L'} (hg' : ∀ σ, σ ∈ Subgroup.zpowers g') (hr : g'.restrictNormal L = g)
    {m : ℕ} (hm : orderOf g' = orderOf g * m) (b : Kˣ) :
    BrauerGroup.crossedProductClass (TwoCocycle.cyclic hg' (b ^ m)) =
      BrauerGroup.crossedProductClass (TwoCocycle.cyclic hg b) := by
  obtain ⟨u, hu, hun⟩ := exists_u hg b
  let c := TwoCocycle.cyclic hg b
  have hr' : ∀ l, g' (algebraMap L L' l) = algebraMap L L' (g l) := fun l => by
    rw [← AlgEquiv.restrictNormal_commutes]; exact congrArg _ (DFunLike.congr_fun hr l)
  -- `U(x ⊗ y) = g'(x) ⊗ uy`
  let T : B L' c := endo c (AddMonoidHom.mulLeft u) (g' : L' →+ L')
    (fun l a x => by
      change (u * l • a) ⊗ₜ[L] g' x = (u * a) ⊗ₜ g' (l • x)
      rw [smul_def, ← mul_assoc, hu, mul_assoc, ← smul_def, TensorProduct.smul_tmul, Algebra.smul_def,
        Algebra.smul_def, map_mul, hr'])
    fun a b => (mul_assoc _ _ _).symm
  have hT : ∀ (a : CrossedProduct c) x, T (a ⊗ₜ x) = (u * a) ⊗ₜ g' x := fun _ _ => rfl
  have hpow : ∀ (i : ℕ) (a : CrossedProduct c) x, (T ^ i) (a ⊗ₜ x) = (u ^ i * a) ⊗ₜ (g' ^ i) x := fun i a x => by
    induction i generalizing a x with
    | zero => simp
    | succ i ih =>
      rw [pow_succ, mul_apply_eq_comp, hT, ih, ← mul_assoc, ← pow_succ]; rfl
  refine class_of_hom c _ (lift hg' (Y c) T (fun y => B_ext c fun a x => ?_) (b ^ m) (B_ext c fun a x => ?_))
  · rw [mul_apply_eq_comp, mul_apply_eq_comp, Y_tmul, hT, hT, Y_tmul, map_mul]
  · rw [hpow, pow_orderOf_eq_one, hm, pow_mul, hun, ← map_pow]
    change (algebraMap K (CrossedProduct c) _ * a) ⊗ₜ[L] x = _
    rw [← Algebra.smul_def]; rfl

end Arche.Lessons.MissingAlgebra.Descent.CyclicAlgebra
