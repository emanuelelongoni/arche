import Arche.Lessons.SimpleAlgebras.CrossedForm

/-! Cyclic algebras: parts (a) and (b) of `ring.simple-algebras.cyclic` (steps 1 and 2 of the proof).
`L` is a cyclic extension of `K` of degree `n`, and `σ` generates its group. -/

namespace Arche.Lessons.SimpleAlgebras.CyclicAlgebra
open Module
open Arche.Lessons.NoncommutativeRings Shared Shared2 CrossedAlgebra CrossedSimple CrossedForm

section Index
variable {K L : Type*} [Field K] [Field L] [Algebra K L] [FiniteDimensional K L] [IsGalois K L]
  {σ : L ≃ₐ[K] L} (gen : ∀ τ, τ ∈ Subgroup.zpowers σ)

include gen in
lemma order : orderOf σ = finrank K L := by
  rw [orderOf_eq_card_of_forall_mem_zpowers gen, IsGalois.card_aut_eq_finrank]

include gen in
lemma exIndex (τ : L ≃ₐ[K] L) : ∃ i < finrank K L, σ^i = τ := by
  classical
  have := (mem_zpowers_iff_mem_range_orderOf (x := σ)).mp (gen τ)
  rw [order gen] at this
  simpa using this

/-- The number `i < n` with `σⁱ = τ`. -/
noncomputable def idx (τ : L ≃ₐ[K] L) : ℕ := (exIndex gen τ).choose

lemma idx_lt (τ) : idx gen τ < finrank K L := (exIndex gen τ).choose_spec.1
lemma idx_pow (τ) : σ^idx gen τ = τ := (exIndex gen τ).choose_spec.2

lemma idx_eq {i : ℕ} (h : i < finrank K L) : idx gen (σ^i) = i :=
  pow_injOn_Iio_orderOf (by simpa [order gen] using idx_lt gen _) (by simpa [order gen] using h)
    (idx_pow gen _)

include gen in
lemma pow_n : σ^finrank K L = 1 := by rw [← order gen, pow_orderOf_eq_one]

lemma idx_mul (ρ τ) : idx gen (ρ*τ) = if idx gen ρ + idx gen τ < finrank K L then idx gen ρ + idx gen τ
    else idx gen ρ + idx gen τ - finrank K L := by
  have h1 := idx_lt gen ρ
  have h2 := idx_lt gen τ
  have e : ρ*τ = σ^(idx gen ρ + idx gen τ) := by rw [pow_add, idx_pow, idx_pow]
  split_ifs with h
  · rw [e, idx_eq gen h]
  · have : σ^(idx gen ρ + idx gen τ) = σ^(idx gen ρ + idx gen τ - finrank K L) := by
      conv_lhs => rw [← Nat.sub_add_cancel (not_lt.mp h), pow_add, pow_n gen, mul_one]
    rw [e, this, idx_eq gen (by omega)]

/-- Step 1. The factor set with `c(σⁱ,σʲ) = 1` for `i + j < n` and `a` otherwise. -/
noncomputable def cyc (a : Kˣ) : FactorSet K L :=
  ⟨fun ρ τ => if idx gen ρ + idx gen τ < finrank K L then 1 else Units.map (algebraMap K L).toMonoidHom a, by
    intro ρ τ π
    have h1 := idx_lt gen ρ
    have h2 := idx_lt gen τ
    have h3 := idx_lt gen π
    simp only [idx_mul]
    split_ifs <;> first | omega | simp⟩

lemma cyc_apply (a : Kˣ) (ρ τ) : ((cyc gen a).1 ρ τ : L) =
    if idx gen ρ + idx gen τ < finrank K L then 1 else algebraMap K L a := by
  change ((if _ then _ else _ : Lˣ) : L) = _
  split_ifs <;> rfl

/-- The cyclic algebra `(L,σ,a)`. -/
abbrev Cyc (a : Kˣ) : Type _ := Crossed (cyc gen a)

/-- An element `w` of an algebra over `L` with `wx = σ(x)w` and `wⁿ = a` gives a homomorphism from
`(L,σ,a)` with `x u_{σⁱ} ↦ x wⁱ` for `i < n`. -/
theorem liftCyc (a : Kˣ) {B : Type*} [Ring B] [Algebra K B] (f : L →ₐ[K] B) (w : B)
    (hw : ∀ x, w * f x = f (σ x) * w) (ha : w^finrank K L = algebraMap K B a) :
    ∃ F : Cyc gen a →ₐ[K] B, (∀ x, F (incl _ x) = f x) ∧ ∀ τ x, F (mono _ τ x) = f x * w^idx gen τ := by
  have i1 : idx gen 1 = 0 := idx_eq gen (i := 0) finrank_pos
  have h0 : w^idx gen 1 = f ((cyc gen a).1 1 1) := by
    rw [cyc_apply, i1, ite_eq_left (by simpa using finrank_pos)]; simp
  have h1 (τ x) : w^idx gen τ * f x = f (τ x) * w^idx gen τ := by
    rw [powerRule f σ hw, idx_pow]
  have h2 (ρ τ) : w^idx gen ρ * w^idx gen τ = f ((cyc gen a).1 ρ τ) * w^idx gen (ρ*τ) := by
    rw [cyc_apply, idx_mul, ← pow_add]
    split_ifs with h
    · simp
    · rw [f.commutes, ← ha, ← pow_add, Nat.add_sub_cancel' (not_lt.mp h)]
  exact ⟨lift _ f _ h0 h1 h2, lift_incl _ f _ h0 h1 h2, lift_mono _ f _ h0 h1 h2⟩

/-- Step 1. The symbol `u` of `(L,σ,a)` with `ux = σ(x)u`, `uⁿ = a`, and `u_{σⁱ} = uⁱ` for `i < n`. For
`n = 1` it is `a`. -/
theorem exSymbol (a : Kˣ) : ∃ w : Cyc gen a, (∀ x, w * incl _ x = incl _ (σ x) * w) ∧
    w^finrank K L = algebraMap K _ a ∧ ∀ i < finrank K L, w^i = u _ (σ^i) := by
  have pos : 0 < finrank K L := finrank_pos
  have i1 : idx gen 1 = 0 := idx_eq gen (i := 0) pos
  have u1 : u (cyc gen a) 1 = 1 := by
    rw [u, mono_one, cyc_apply, i1, ite_eq_left (by simpa using pos)]; simp
  by_cases h : finrank K L = 1
  · refine ⟨algebraMap K _ a, fun x => ?_, by rw [h, pow_one], fun i hi => ?_⟩
    · have one : σ = 1 := by rw [← pow_one σ, ← h, pow_n gen]
      have sx : σ x = x := DFunLike.congr_fun one x
      rw [sx, Algebra.commutes]
    · obtain rfl : i = 0 := by omega
      rw [pow_zero, pow_zero, u1]
  · have p (i : ℕ) (hi : i < finrank K L) : (u (cyc gen a) σ)^i = u _ (σ^i) := by
      induction i with
      | zero => rw [pow_zero, pow_zero, u1]
      | succ i ih =>
        have s1 : idx gen σ = 1 := by simpa using idx_eq gen (i := 1) (by omega)
        rw [pow_succ, ih (by omega), u_mul, cyc_apply, idx_eq gen (by omega), s1, ite_eq_left hi, map_one,
          one_mul, pow_succ]
    refine ⟨u _ σ, u_incl _ σ, ?_, p⟩
    have s1 : idx gen σ = 1 := by simpa using idx_eq gen (i := 1) (by omega)
    have e : finrank K L = (finrank K L - 1) + 1 := by omega
    have : (u (cyc gen a) σ)^((finrank K L - 1) + 1) = algebraMap K _ a := by
      rw [pow_succ, p _ (by omega), u_mul, cyc_apply, idx_eq gen (by omega), s1, ite_eq_right (by omega),
        ← pow_succ, ← e, pow_n gen, u1, mul_one, AlgHom.commutes]
    rwa [← e] at this

/-- Step 1, part (a). `(L,σ,a)` is the vector space over `L` with the basis `1, u, …, uⁿ⁻¹`, and its
multiplication is given by `ux = σ(x)u` and `uⁿ = a`. -/
theorem presentation (a : Kˣ) : ∃ w : Cyc gen a, (∀ x, w * incl _ x = incl _ (σ x) * w) ∧
    w^finrank K L = algebraMap K _ a ∧
    ∀ z : Cyc gen a, ∃! x : Fin (finrank K L) → L, z = ∑ i, incl _ (x i) * w^(i:ℕ) := by
  obtain ⟨w,h1,h2,h3⟩ := exSymbol gen a
  refine ⟨w, h1, h2, fun z => ?_⟩
  let E : Fin (finrank K L) ≃ (L ≃ₐ[K] L) :=
    { toFun := fun i => σ^(i:ℕ)
      invFun := fun τ => ⟨idx gen τ, idx_lt gen τ⟩
      left_inv := fun i => Fin.ext (idx_eq gen i.2)
      right_inv := idx_pow gen }
  have coeff (x : Fin (finrank K L) → L) (j) : (∑ i, incl (cyc gen a) (x i) * w^(i:ℕ)) (E j) = x j := by
    have ap (s : Finset (Fin (finrank K L))) (g : Fin (finrank K L) → Cyc gen a) (τ) :
        (∑ i ∈ s, g i) τ = ∑ i ∈ s, g i τ := Finset.sum_apply τ s g
    rw [ap, Finset.sum_eq_single j (fun i _ hi => ?_) (by simp)]
    · rw [h3 j j.2, ← mono_eq]; exact mono_same ..
    · rw [h3 i i.2, ← mono_eq]; exact mono_ne _ (fun q => hi (E.injective q.symm)) _
  refine ⟨fun i => z (E i), ?_, fun x hx => funext fun i => ?_⟩
  · ext τ
    obtain ⟨j,rfl⟩ := E.surjective τ
    exact (coeff (fun i => z (E i)) j).symm
  · rw [hx, coeff]

/-- Step 1, part (a). Each central simple algebra of dimension `n²` that contains `L` has this form: a unit
`u` that induces `σ` has `uⁿ ∈ K`. -/
theorem cyclicForm {A : Type*} [Ring A] [Algebra K A] [FiniteDimensional K A] [IsSimpleRing A]
    [Algebra.IsCentral K A] (f : L →ₐ[K] A) (h : finrank K A = finrank K L ^ 2) :
    ∃ (a : Kˣ) (e : Cyc gen a ≃ₐ[K] A), ∀ x, e (incl _ x) = f x := by
  obtain ⟨w,hw⟩ := symbol f σ
  obtain ⟨a,ha⟩ := symbolPower f h σ gen w hw
  obtain ⟨F,hF,-⟩ := liftCyc gen a f w hw ha
  exact ⟨a, .ofBijective F (bijective F (by rw [dim, h])), hF⟩

omit [FiniteDimensional K L] [IsGalois K L] in
/-- The idea: `(xu)ⁱ = x σ(x) ⋯ σⁱ⁻¹(x) uⁱ`. -/
lemma mulPower {B : Type*} [Ring B] [Algebra K B] (f : L →ₐ[K] B) {w : B}
    (hw : ∀ x, w * f x = f (σ x) * w) (x : L) (i : ℕ) :
    (f x * w)^i = f (∏ j ∈ Finset.range i, (σ^j) x) * w^i := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [pow_succ, ih, Finset.prod_range_succ, map_mul, mul_assoc, ← mul_assoc (w^i), powerRule f σ hw,
      pow_succ, mul_assoc, mul_assoc]

/-- Step 2, part (b). `(L,σ,a) ≅ (L,σ,b)` if and only if `a/b` is a norm `x σ(x) ⋯ σⁿ⁻¹(x)`. -/
theorem norm_iff (a b : Kˣ) : Nonempty (Cyc gen a ≃ₐ[K] Cyc gen b) ↔
    ∃ x : Lˣ, ∏ i ∈ Finset.range (finrank K L), (σ^i) (x:L) = algebraMap K L (a/b) := by
  obtain ⟨v,v1,v2,-⟩ := exSymbol gen b
  have b0 : algebraMap K L b ≠ 0 := by simp
  constructor
  · rintro ⟨e⟩
    obtain ⟨g,hg⟩ := fixL e
    obtain ⟨w,w1,w2,-⟩ := exSymbol gen a
    have un {c : Kˣ} {w : Cyc gen c} {d : Kˣ} (h : w^finrank K L = algebraMap K _ d) : IsUnit w :=
      (isUnit_pow_iff finrank_pos.ne').mp (h ▸ d.isUnit.map (algebraMap K _))
    obtain ⟨x,hx⟩ := symbolUnique _ σ ((un w2).map g) (un v2)
      (fun y => by rw [← hg, ← map_mul, w1, map_mul, hg]) v1
    refine ⟨x, ?_⟩
    have := congrArg g w2
    rw [map_pow, hx, mulPower _ v1, v2, g.commutes, ← (incl (cyc gen b)).commutes,
      ← (incl (cyc gen b)).commutes, ← map_mul] at this
    rw [map_div₀, eq_div_iff b0]
    exact (incl (cyc gen b)).toRingHom.injective this
  · rintro ⟨x,hx⟩
    obtain ⟨F,-,-⟩ := liftCyc gen a (incl (cyc gen b)) (incl _ (x:L) * v)
      (fun y => by rw [mul_assoc, v1, ← mul_assoc, ← mul_assoc, ← map_mul, ← map_mul, mul_comm])
      (by rw [mulPower _ v1, v2, hx, ← (incl (cyc gen b)).commutes, ← (incl (cyc gen b)).commutes, ← map_mul,
        map_div₀, div_mul_cancel₀ _ b0])
    exact ⟨.ofBijective F (bijective F (by rw [dim, dim]))⟩

/-- Step 2. `(L,σ,1)` acts on `L` by the multiplications with elements of `L` and by `σ`, so it is the
algebra of the `K`-linear maps of `L`. -/
theorem one_matrix : Nonempty (Cyc gen 1 ≃ₐ[K] Matrix (Fin (finrank K L)) (Fin (finrank K L)) K) := by
  let s : End K L := σ.toLinearMap
  have sp (i : ℕ) (x : L) : (s^i) x = (σ^i) x := by
    induction i generalizing x with
    | zero => rfl
    | succ i ih => rw [pow_succ, pow_succ]; exact ih (σ x)
  obtain ⟨F,-,-⟩ := liftCyc gen 1 (Algebra.lmul K L) s (fun x => LinearMap.ext fun y => map_mul σ x y)
    (LinearMap.ext fun x => by rw [sp, pow_n gen]; simp)
  have := FiniteDimensional.finiteDimensional_self K
  have : Nontrivial (End K L) := inferInstance
  have d : finrank K (Cyc gen 1) = finrank K (End K L) := by
    rw [dim, pow_two]; exact (finrank_linearMap K K L L).symm
  exact ⟨(AlgEquiv.ofBijective F (bijective F d)).trans (LinearMap.toMatrixAlgEquiv (finBasis K L))⟩

/-- Step 2, part (b). `(L,σ,a) ≅ M_n(K)` if and only if `a` is a norm. -/
theorem matrix_iff (a : Kˣ) :
    Nonempty (Cyc gen a ≃ₐ[K] Matrix (Fin (finrank K L)) (Fin (finrank K L)) K) ↔
    ∃ x : Lˣ, ∏ i ∈ Finset.range (finrank K L), (σ^i) (x:L) = algebraMap K L a := by
  obtain ⟨m⟩ := one_matrix gen
  have := norm_iff gen a 1
  rw [Units.val_one, div_one] at this
  rw [← this]
  exact ⟨fun ⟨e⟩ => ⟨e.trans m.symm⟩, fun ⟨e⟩ => ⟨e.trans m⟩⟩
end Index
end Arche.Lessons.SimpleAlgebras.CyclicAlgebra
