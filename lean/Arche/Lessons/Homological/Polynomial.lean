import Arche.Lessons.Homological.Dimension
import Arche.Lessons.Homological.Koszul

/-! # One more variable, one more step -/

noncomputable section

namespace Arche.Lessons.Homological.Polynomial

open Function TensorProduct _root_.Polynomial SharedA Lifting Dimension
open Arche.Lessons.ExactSequences.LongExact (homology boundaries)

universe u v

/-! ### Step 1. An exact sequence -/

section Sequence
variable {R : Type u} [CommRing R] {M : Type*} [AddCommGroup M] [Module R M] [Module R[X] M]
  [IsScalarTower R R[X] M]

variable (R M) in
/-- The multiplication by `x`, as an `R`-linear map. -/
def mulX : M →ₗ[R] M where
  toFun m := (X : R[X]) • m
  map_add' := smul_add _
  map_smul' r m := smul_comm (X : R[X]) r m

variable (R M) in
/-- `θ(s ⊗ m) = sx ⊗ m - s ⊗ xm`. -/
def θ : R[X] ⊗[R] M →ₗ[R[X]] R[X] ⊗[R] M :=
  (X : R[X]) • LinearMap.id - (mulX R M).baseChange R[X]

variable (R M) in
/-- `μ(s ⊗ m) = sm`. -/
def μ : R[X] ⊗[R] M →ₗ[R[X]] M := LinearMap.liftBaseChange R[X] (LinearMap.id : M →ₗ[R] M)

lemma θ_tmul (s : R[X]) (m : M) :
    θ R M (s ⊗ₜ m) = (s * X) ⊗ₜ m - s ⊗ₜ[R] ((X : R[X]) • m) := by
  simp [θ, mulX, smul_tmul', mul_comm]

lemma μ_tmul (s : R[X]) (m : M) : μ R M (s ⊗ₜ m) = s • m := by
  simp [μ]

variable (R M) in
/-- The coefficient of `x^i` in `∑ x^i ⊗ m_i`. -/
def coeffAt (i : ℕ) : R[X] ⊗[R] M →ₗ[R] M :=
  (FunLike.evalLinearMap R (ℕ →₀ M) i).comp
    (TensorProduct.equivFinsuppOfBasisLeft (Polynomial.basisMonomials R)).toLinearMap

omit [Module R[X] M] [IsScalarTower R R[X] M] in
lemma coeffAt_tmul (i : ℕ) (s : R[X]) (m : M) : coeffAt R M i (s ⊗ₜ m) = s.coeff i • m := by
  simp [coeffAt]
  rfl

omit [Module R[X] M] [IsScalarTower R R[X] M] in
lemma eq_zero_of_coeffAt (z : R[X] ⊗[R] M) (h : ∀ i, coeffAt R M i z = 0) : z = 0 := by
  refine (TensorProduct.equivFinsuppOfBasisLeft (Polynomial.basisMonomials R)).injective ?_
  rw [map_zero]
  exact Finsupp.ext h

/-- The coefficient of `x^{i+1}` in `θ(u)` is `m_i - x m_{i+1}`. -/
lemma coeffAt_θ (i : ℕ) (z : R[X] ⊗[R] M) :
    coeffAt R M (i + 1) (θ R M z) = coeffAt R M i z - (X : R[X]) • coeffAt R M (i + 1) z := by
  induction z using TensorProduct.inductionOn with
  | tmul s m =>
    rw [θ_tmul, map_sub, coeffAt_tmul, coeffAt_tmul, coeffAt_tmul, coeffAt_tmul, coeff_mul_X,
      smul_comm]
  | add a b ha hb => rw [map_add, map_add, ha, hb, map_add, map_add, smul_add]; abel

theorem θ_injective : Injective (θ R M) := by
  rw [injective_iff_map_eq_zero]
  intro z hz
  by_contra hne
  -- the last degree `d` with `m_d ≠ 0`
  let f := TensorProduct.equivFinsuppOfBasisLeft (Polynomial.basisMonomials R) z
  have hf : f ≠ 0 := fun h => hne ((LinearEquiv.map_eq_zero_iff _).mp h)
  have hs : f.support.Nonempty := Finsupp.support_nonempty_iff.mpr hf
  let d := f.support.max' hs
  have hd : coeffAt R M d z ≠ 0 := Finsupp.mem_support_iff.mp (f.support.max'_mem hs)
  have hd' : coeffAt R M (d + 1) z = 0 := by
    by_contra h
    exact absurd (f.support.le_max' (d + 1) (Finsupp.mem_support_iff.mpr h))
      (Nat.not_succ_le_self d)
  have := coeffAt_θ d z
  rw [hz, hd', smul_zero, sub_zero, map_zero] at this
  exact hd this.symm

lemma μ_θ (z : R[X] ⊗[R] M) : μ R M (θ R M z) = 0 := by
  induction z using TensorProduct.inductionOn with
  | tmul s m => rw [θ_tmul, map_sub, μ_tmul, μ_tmul, mul_smul, sub_self]
  | add a b ha hb => rw [map_add, map_add, ha, hb, add_zero]

/-- Modulo the image of `θ` each `u` is congruent to `1 ⊗ μ(u)`. -/
lemma congruent (z : R[X] ⊗[R] M) :
    z - (1 : R[X]) ⊗ₜ[R] μ R M z ∈ LinearMap.range (θ R M) := by
  have power : ∀ i (m : M), ((X : R[X]) ^ i) ⊗ₜ[R] m - (1 : R[X]) ⊗ₜ[R] ((X : R[X]) ^ i • m) ∈
      LinearMap.range (θ R M) := by
    intro i
    induction i with
    | zero => intro m; simp
    | succ i ih =>
      intro m
      have h1 : θ R M (((X : R[X]) ^ i) ⊗ₜ m) ∈ LinearMap.range (θ R M) := ⟨_, rfl⟩
      have := Submodule.add_mem _ h1 (ih ((X : R[X]) • m))
      rw [θ_tmul, sub_add_sub_cancel, ← pow_succ, smul_smul, ← pow_succ] at this
      exact this
  induction z using TensorProduct.inductionOn with
  | add a b ha hb =>
    rw [map_add, tmul_add, add_sub_add_comm]
    exact Submodule.add_mem _ ha hb
  | tmul s m =>
    rw [μ_tmul]
    induction s using Polynomial.induction_on' with
    | add p q hp hq =>
      rw [add_tmul, add_smul, tmul_add, add_sub_add_comm]
      exact Submodule.add_mem _ hp hq
    | monomial i a =>
      have e : monomial i a = a • (X : R[X]) ^ i := by rw [smul_X_eq_monomial]
      rw [e, smul_tmul, smul_assoc, ← smul_comm]
      exact power i (a • m)

/-- Step 1. `0 → S ⊗ M → S ⊗ M → M → 0` is exact. -/
theorem sequence : Injective (θ R M) ∧ Exact (θ R M) (μ R M) ∧ Surjective (μ R M) := by
  refine ⟨θ_injective, fun z => ⟨fun h => ?_, fun ⟨y, hy⟩ => hy ▸ μ_θ y⟩,
    fun m => ⟨1 ⊗ₜ m, by rw [μ_tmul, one_smul]⟩⟩
  have := congruent z
  rwa [h, tmul_zero, sub_zero] at this

end Sequence

/-! ### Step 2. The inequality -/

/-- `S ⊗ P → S ⊗ M` is a projective resolution over `S`, as `S` is free over `R`. -/
def tensorResolution {R : Type u} [CommRing R] {M : Type (max u v)} [AddCommGroup M] [Module R M]
    (P : Resolution.{u, max u v, max u v} R M) :
    Resolution.{u, max u v, max u v} R[X] (R[X] ⊗[R] M) where
  X n := R[X] ⊗[R] P.X n
  d n := (P.d n).baseChange R[X]
  ε := P.ε.baseChange R[X]
  surj := LinearMap.lTensor_surjective R[X] P.surj
  exact₀ := Module.Flat.lTensor_exact R[X] P.exact₀
  exact n := Module.Flat.lTensor_exact R[X] (P.exact n)

theorem tensor_length {R : Type u} [CommRing R] {M : Type (max u v)} [AddCommGroup M] [Module R M]
    {n : ℕ} (h : HasLength.{u, v} R M n) : HasLength.{u, v} R[X] (R[X] ⊗[R] M) n := by
  obtain ⟨P, hP⟩ := h
  refine ⟨tensorResolution.{u, v} P, fun i hi => ?_⟩
  have := hP i hi
  change Subsingleton (R[X] ⊗[R] P.X i)
  infer_instance

/-- Step 2. `pd_S M ≤ pd_R M + 1`. -/
theorem inequality (R : Type u) [CommRing R] (M : Type (max u v)) [AddCommGroup M] [Module R M]
    [Module R[X] M] [IsScalarTower R R[X] M] : pd.{u, v} R[X] M ≤ pd.{u, v} R M + 1 := by
  by_cases top : pd.{u, v} R M = ⊤
  · rw [top]; exact le_top
  obtain ⟨d, hd⟩ := ENat.ne_top_iff_exists.mp top
  have h : pd.{u, v} R[X] (R[X] ⊗[R] M) ≤ d :=
    (pd_le_iff _ d).mpr (tensor_length ((pd_le_iff M d).mp hd.symm.le))
  obtain ⟨i, e, s⟩ := sequence (R := R) (M := M)
  refine hd ▸ (pd_le.{u, v} i e s).trans (max_le (h.trans le_self_add) (add_le_add h le_rfl))

/-! ### Step 3. Fields -/

section Transport
variable {A B : Type u} [CommRing A] [CommRing B]

/-- A resolution over `A` is one over an isomorphic ring `B`. -/
theorem transport (e : A ≃+* B) (M : Type (max u v)) [AddCommGroup M] [Module B M] (n : ℕ)
    (h : letI := Module.compHom M (e : A →+* B); HasLength.{u, v} A M n) :
    HasLength.{u, v} B M n := by
  let _ := Module.compHom M (e : A →+* B)
  obtain ⟨P, hP⟩ := h
  let _ : ∀ i, Module B (P.X i) := fun i => Module.compHom (P.X i) (e.symm : B →+* A)
  have act (i) (b : B) (x : P.X i) : b • x = e.symm b • x := rfl
  have actM (a : A) (m : M) : a • m = e a • m := rfl
  have : ∀ i, Module.Projective B (P.X i) := fun i => by
    have := RingHomInvPair.of_ringEquiv e
    have := RingHomInvPair.of_ringEquiv e.symm
    exact Module.Projective.of_equiv (σ := (e : A →+* B)) (σ' := (e.symm : B →+* A))
      { toFun := id, invFun := id, left_inv := fun _ => rfl, right_inv := fun _ => rfl
        map_add' := fun _ _ => rfl
        map_smul' := fun a (x : P.X i) => by
          change a • x = e.symm (e a) • x
          rw [e.symm_apply_apply] }
  exact ⟨⟨P.X, fun i => ⟨⟨P.d i, map_add _⟩, fun b x => map_smul (P.d i) (e.symm b) x⟩,
    ⟨⟨P.ε, map_add _⟩, fun b x => by
      change P.ε (e.symm b • x) = b • P.ε x
      rw [map_smul, actM, e.apply_symm_apply]⟩, P.surj, P.exact₀, P.exact⟩, hP⟩

end Transport

/-- Over a field every module is free, so its projective dimension is `0`. -/
theorem field_length (k : Type u) [Field k] (M : Type (max u v)) [AddCommGroup M] [Module k M] :
    HasLength.{u, v} k M 0 :=
  ⟨Resolution.self M, Resolution.self_length M⟩

/-- Adding the variables one after the other gives at most `n`. -/
theorem variables_length (k : Type u) [Field k] : ∀ (n : ℕ) (M : Type (max u v)) [AddCommGroup M]
    [Module (MvPolynomial (Fin n) k) M], HasLength.{u, v} (MvPolynomial (Fin n) k) M n := by
  intro n
  induction n with
  | zero =>
    intro M _ _
    let e : k ≃+* MvPolynomial (Fin 0) k :=
      (MvPolynomial.isEmptyRingEquiv k (Fin 0)).symm
    exact transport.{u, v} e M 0
      (@field_length.{u, v} k _ M _ (Module.compHom M (e : k →+* MvPolynomial (Fin 0) k)))
  | succ n ih =>
    intro M _ _
    let e : (MvPolynomial (Fin n) k)[X] ≃+* MvPolynomial (Fin (n + 1)) k :=
      (MvPolynomial.finSuccEquiv k n).symm.toRingEquiv
    let _ : Module (MvPolynomial (Fin n) k)[X] M := Module.compHom M (e : (MvPolynomial (Fin n) k)[X] →+* MvPolynomial (Fin (n + 1)) k)
    let _ : Module (MvPolynomial (Fin n) k) M :=
      Module.compHom M (C : _ →+* (MvPolynomial (Fin n) k)[X])
    have : IsScalarTower (MvPolynomial (Fin n) k) (MvPolynomial (Fin n) k)[X] M :=
      ⟨fun a p m => by
        change (a • p) • m = C a • p • m
        rw [smul_smul, smul_eq_C_mul]⟩
    refine transport.{u, v} e M (n + 1) ((pd_le_iff _ _).mp ?_)
    refine (inequality.{u, v} (MvPolynomial (Fin n) k) M).trans ?_
    push_cast
    exact add_le_add ((pd_le_iff _ _).mpr (ih M)) le_rfl

section Residue
variable (k : Type u) [Field k] (n : ℕ)

/-- The ring `S = k[x₁, …, xₙ]`. -/
abbrev S := MvPolynomial (Fin n) k

/-- The residue field `S/(x₁, …, xₙ)`. -/
abbrev Residue := S k n ⧸ Ideal.span (Set.range (MvPolynomial.X : Fin n → S k n))

/-- The Koszul resolution of the residue field. -/
def koszul : Resolution.{u, u, u} (S k n) (Residue k n) where
  X p := Koszul.K n p (S k n)
  d p := Koszul.boundary (R := S k n) MvPolynomial.X p (S k n)
  ε := (Koszul.residue_augmentation k n).choose
  surj := (Koszul.residue_augmentation k n).choose_spec.1
  exact₀ := (Koszul.residue_augmentation k n).choose_spec.2
  exact := Koszul.regular_exact _ Koszul.variables_regular

theorem koszul_length : (koszul k n).LengthLE n := Koszul.K_subsingleton (S k n)

/-- The elements `±x_i` act as `0` on `k`, so all maps in `Hom(K, k)` are `0`. -/
theorem hom_zero (p : ℕ) (φ : Koszul.K n p (S k n) →ₗ[S k n] Residue k n) :
    φ ∘ₗ Koszul.boundary (R := S k n) MvPolynomial.X p (S k n) = 0 := by
  refine LinearMap.ext fun c => ?_
  let g : Fin n → Koszul.K n p (S k n) := fun i J => if hi : i ∈ J.1 then 0 else
    Koszul.sign (S k n) i J.1 • c ⟨insert i J.1, by rw [Finset.card_insert_of_notMem hi, J.2]⟩
  have : Koszul.boundary (R := S k n) MvPolynomial.X p (S k n) c =
      ∑ i, (MvPolynomial.X i : S k n) • g i := by
    ext1 J
    rw [Koszul.d_apply, Finset.sum_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Pi.smul_apply]
    change _ = _ • dite _ _ _
    split_ifs
    · rw [smul_zero]
    · rw [smul_smul, mul_comm]
  rw [LinearMap.comp_apply, this, map_sum, LinearMap.zero_apply]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [map_smul]
  obtain ⟨s, hs⟩ := Submodule.Quotient.mk_surjective _ (φ (g i))
  rw [← hs, ← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero, smul_eq_mul]
  exact Ideal.mul_mem_right _ _ (Ideal.subset_span ⟨i, rfl⟩)

/-- `Ext^n(k, k) ≅ k`. -/
theorem ext_residue (P : Resolution.{u, u, u} (S k n) (Residue k n)) :
    Nonempty (Ext (Residue k n) P n ≃ₗ[S k n] Residue k n) := by
  have low0 : LinearMap.lcomp (S k n) (Residue k n) ((koszul k n).low n) = 0 := by
    refine LinearMap.ext fun φ => ?_
    cases n with
    | zero => exact LinearMap.comp_zero φ
    | succ n => exact hom_zero k (n + 1) n φ
  have up0 : LinearMap.lcomp (S k n) (Residue k n) ((koszul k n).d n) = 0 :=
    LinearMap.ext fun φ => hom_zero k n n φ
  let U := {I : Finset (Fin n) // I.card = n}
  let _ : Unique U := ⟨⟨⟨Finset.univ, by simp⟩⟩, fun I => Subtype.ext
    (Finset.eq_univ_of_card _ (by rw [I.2, Fintype.card_fin]))⟩
  let e₁ : Koszul.K n n (S k n) ≃ₗ[S k n] S k n := LinearEquiv.funUnique U (S k n) (S k n)
  let e₂ : (Koszul.K n n (S k n) →ₗ[S k n] Residue k n) ≃ₗ[S k n] Residue k n :=
    (LinearEquiv.congrLeft (Residue k n) (S k n) e₁).trans
      (LinearMap.ringLmapEquivSelf (S k n) (S k n) (Residue k n))
  let e₃ : Ext (Residue k n) (koszul k n) n ≃ₗ[S k n]
      (Koszul.K n n (S k n) →ₗ[S k n] Residue k n) :=
    (Submodule.quotEquivOfEqBot _ (by
      rw [eq_bot_iff]
      rintro ⟨x, hx⟩ ⟨y, hy⟩
      have : LinearMap.lcomp (S k n) (Residue k n) ((koszul k n).low n) y = x := hy
      rw [low0] at this
      exact Subtype.ext this.symm)).trans
    (LinearEquiv.ofTop _ (by rw [up0, LinearMap.ker_zero]))
  exact ⟨(extEquiv _ P (koszul k n) n).trans (e₃.trans e₂)⟩

/-- There is no resolution of the residue field of length less than `n`. -/
theorem no_shorter (m : ℕ) (h : HasLength.{u, u} (S k n) (Residue k n) m) : n ≤ m := by
  by_contra hm
  obtain ⟨m', rfl⟩ : ∃ m', n = m' + 1 := ⟨n - 1, by omega⟩
  obtain ⟨P, hP⟩ := h
  obtain ⟨e⟩ := ext_residue k (m' + 1) P
  have := ext_of_length (Residue k (m' + 1)) hP (not_le.mp hm)
  have := e.symm.toEquiv.subsingleton
  obtain ⟨f⟩ := Koszul.residue_field (n := m' + 1) (k := k)
  have := f.symm.toEquiv.subsingleton
  exact not_subsingleton k this

end Residue

/-- mod.homological.polynomial.proof. For a module `M` over `R[x]` we have
`pd_{R[x]} M ≤ pd_R M + 1`. Every module over `S = k[x₁, …, xₙ]` has a projective resolution of
length `n`. The module `k = S/(x₁, …, xₙ)` has `Ext^n(k, k) ≅ k` and no shorter resolution. -/
theorem certificate :
    (∀ (R : Type u) [CommRing R] (M : Type (max u v)) [AddCommGroup M] [Module R M]
      [Module R[X] M] [IsScalarTower R R[X] M], pd.{u, v} R[X] M ≤ pd.{u, v} R M + 1) ∧
    ∀ (k : Type u) [Field k] (n : ℕ),
      (∀ (M : Type (max u v)) [AddCommGroup M] [Module (MvPolynomial (Fin n) k) M],
        HasLength.{u, v} (MvPolynomial (Fin n) k) M n) ∧
      (∀ P : Resolution.{u, u, u} (S k n) (Residue k n),
        Nonempty (Ext (Residue k n) P n ≃ₗ[S k n] Residue k n)) ∧
      (∀ m, HasLength.{u, u} (S k n) (Residue k n) m → n ≤ m) ∧
      pd.{u, u} (S k n) (Residue k n) = n := by
  refine ⟨fun R _ M _ _ _ _ => inequality R M, fun k _ n => ⟨fun M _ _ => variables_length k n M,
    ext_residue k n, no_shorter k n, le_antisymm ?_ ?_⟩⟩
  · exact (pd_le_iff _ _).mpr (variables_length.{u, u} k n _)
  · exact le_iInf₂ fun m hm => Nat.cast_le.mpr (no_shorter k n m hm)

end Arche.Lessons.Homological.Polynomial

