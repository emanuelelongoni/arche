import Arche.Lessons.TateThesis.Shared

/-!
# Steps 1 to 5 of nt.tate.transform.proof: finite sums over cosets of ideals
-/

open Set Filter Topology IsDedekindDomain NumberField
open scoped RestrictedProduct NumberField.AdeleRing nonZeroDivisors
open Arche.Lessons.Adeles.Shared Arche.Lessons.Adeles.Completions
open Arche.Lessons.Adeles.ClassNumber Arche.Lessons.TateThesis.Shared
noncomputable section
namespace Arche.Lessons.TateThesis.Finite

variable {K : Type*} [Field K] [NumberField K]

/-- Step 1. For every fractional ideal `I` and every finite adele `x` there is `y ∈ K` with
`x - y ∈ Î`: divide by an integer `m` with `m 𝒪 ⊆ I`. -/
theorem approx_ideal (I : Frac K) (x : 𝔸ᶠ[K]) : ∃ y : K, x - fin y ∈ hat I := by
  obtain ⟨m, hm, hmI⟩ := exists_nat_le I
  obtain ⟨y, hy⟩ := exists_fin_sub_mem (fin ((m : K)⁻¹) * x)
  refine ⟨m * y, hat_mono hmI ?_⟩
  have e : x - fin (m * y) = fin ((Units.mk0 (m : K) hm : Kˣ) : K) * (fin ((m : K)⁻¹) * x - fin y) := by
    rw [mul_sub, ← mul_assoc, fin, fin, fin, fin, ← map_mul, ← map_mul, Units.val_mk0,
      mul_inv_cancel₀ hm, map_one, one_mul]
  rw [e, mem_hat_principal]
  exact hy

/-- The additive group of a fractional ideal. -/
abbrev grp (I : Frac K) : AddSubgroup K := (I : FractionalIdeal (𝓞 K)⁰ K).1.toAddSubgroup

omit [NumberField K] in
lemma mem_grp {I : Frac K} {x : K} : x ∈ grp I ↔ x ∈ (I : FractionalIdeal (𝓞 K)⁰ K) := Iff.rfl

/-- The index of an integral ideal in `𝒪`. -/
lemma relIndex_one {I : Frac K} (hI : (I : FractionalIdeal (𝓞 K)⁰ K) ≤ 1) :
    ((grp I).relIndex (grp 1) : ℝ) = N I := by
  obtain ⟨I₀, h0⟩ := FractionalIdeal.le_one_iff_exists_coeIdeal.1 hI
  have e1 : grp I = I₀.toAddSubgroup.map (algebraMap (𝓞 K) K : 𝓞 K →+ K) := by
    ext x
    rw [mem_grp, ← h0, FractionalIdeal.mem_coeIdeal]
    rfl
  have e2 : grp (1 : Frac K) = (⊤ : AddSubgroup (𝓞 K)).map (algebraMap (𝓞 K) K : 𝓞 K →+ K) := by
    ext x
    rw [mem_grp, Units.val_one, FractionalIdeal.mem_one_iff]
    simp
  rw [e1, e2, AddSubgroup.relIndex_map_map_of_injective _ _ RingOfIntegers.coe_injective,
    AddSubgroup.relIndex_top_right, N, ← h0, FractionalIdeal.coeIdeal_absNorm, Rat.cast_natCast,
    Ideal.absNorm_apply]
  rfl

/-- The number of the elements of `J / I` is `N(I) / N(J)`. -/
lemma relIndex_grp {I J : Frac K} (h : (I : FractionalIdeal (𝓞 K)⁰ K) ≤ J) :
    ((grp I).relIndex (grp J) : ℝ) = N I / N J := by
  -- an integer `m` with `m J ⊆ 𝒪`
  obtain ⟨m, hm, hmI⟩ := exists_nat_le J⁻¹
  let M := principalFrac (Units.mk0 (m : K) hm)
  have mg (L : Frac K) : (grp L).map (AddMonoidHom.mulLeft (m : K)) = grp (M * L) := by
    ext x
    rw [mem_grp, Units.val_mul]
    simp only [M, principalFrac, span_unit, Units.val_mk0, FractionalIdeal.mem_singleton_mul]
    exact ⟨fun ⟨y, hy, h⟩ => ⟨y, hy, h.symm⟩, fun ⟨y, hy, h⟩ => ⟨y, hy, h.symm⟩⟩
  have inj : Function.Injective (AddMonoidHom.mulLeft (m : K)) := mul_right_injective₀ hm
  have hJ : ((M * J : Frac K) : FractionalIdeal (𝓞 K)⁰ K) ≤ 1 := by
    rw [← Units.val_one, le_iff_ord]
    intro v
    have := le_iff_ord.1 hmI v
    rw [ord_inv] at this
    rw [ord_mul, ord_one]; linarith
  have hIJ : ((M * I : Frac K) : FractionalIdeal (𝓞 K)⁰ K) ≤ ((M * J : Frac K) : _) := by
    rw [Units.val_mul, Units.val_mul]; exact mul_le_mul' le_rfl h
  have r := AddSubgroup.relIndex_mul_relIndex (grp (M * I)) (grp (M * J)) (grp 1) hIJ
    (by rw [← Units.val_one] at hJ; exact hJ)
  have r' := congrArg (Nat.cast (R := ℝ)) r
  rw [Nat.cast_mul, relIndex_one hJ, relIndex_one (hIJ.trans hJ), ← mg I, ← mg J,
    AddSubgroup.relIndex_map_map_of_injective _ _ inj, N_mul, N_mul] at r'
  have := N_pos M
  have := N_pos J
  field_simp
  nlinarith [mul_left_cancel₀ (N_pos M).ne' (show N M * (((grp I).relIndex (grp J) : ℝ) * N J) =
    N M * N I by linarith)]

/-- Step 1. The map `J / I → Ĵ / Î` is an isomorphism, so both have `N(I) / N(J)` elements. -/
theorem relIndex_hat {I J : Frac K} (h : (I : FractionalIdeal (𝓞 K)⁰ K) ≤ J) :
    ((hat I).relIndex (hat J) : ℝ) = N I / N J := by
  rw [← relIndex_grp h]
  let f : grp J →+ hat J := ((algebraMap K 𝔸ᶠ[K] : K →+ 𝔸ᶠ[K]).comp (grp J).subtype).codRestrict _
    fun x => fin_mem_hat.2 x.2
  let q := (QuotientAddGroup.mk' ((hat I).addSubgroupOf (hat J))).comp f
  have hq : Function.Surjective q := by
    intro c
    obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective c
    obtain ⟨y, hy⟩ := approx_ideal I (x : 𝔸ᶠ[K])
    have hyJ : fin y ∈ hat J := by
      have := sub_mem x.2 (hat_mono h hy)
      rwa [sub_sub_cancel] at this
    refine ⟨⟨y, fin_mem_hat.1 hyJ⟩, QuotientAddGroup.eq.2 ?_⟩
    rw [AddSubgroup.mem_addSubgroupOf]
    change -fin y + (x : 𝔸ᶠ[K]) ∈ hat I
    rwa [neg_add_eq_sub]
  have hk : q.ker = (grp I).addSubgroupOf (grp J) := by
    ext x
    rw [AddMonoidHom.mem_ker, AddSubgroup.mem_addSubgroupOf]
    change ((f x : hat J) : hat J ⧸ (hat I).addSubgroupOf (hat J)) = 0 ↔ _
    rw [QuotientAddGroup.eq_zero_iff, AddSubgroup.mem_addSubgroupOf]
    exact fin_mem_hat
  rw [AddSubgroup.relIndex, AddSubgroup.relIndex, ← hk, AddSubgroup.index_ker,
    AddMonoidHom.range_eq_top.2 hq, AddSubgroup.card_top]
  rfl

/-- Step 2. The value of `ψ_f` does not depend on the choice of `y`. -/
theorem psi_eq {x : 𝔸ᶠ[K]} {y : K} (h : x - fin y ∈ hat (1 : Frac K)) : psi x = e y := by
  have h1 := (exists_fin_sub_mem x).choose_spec
  set z := (exists_fin_sub_mem x).choose with hz
  have h2 : z - y ∈ ((1 : Frac K) : FractionalIdeal (𝓞 K)⁰ K) := by
    rw [← fin_mem_hat]
    have := sub_mem h h1
    rwa [sub_sub_sub_cancel_left, fin, fin, ← map_sub] at this
  rw [Units.val_one, FractionalIdeal.mem_one_iff] at h2
  obtain ⟨a, ha⟩ := h2
  have h3 : Algebra.trace ℚ K z = Algebra.trace ℚ K y + (Algebra.trace ℤ (𝓞 K) a : ℤ) := by
    rw [← sub_eq_iff_eq_add', ← map_sub, ← ha]
    exact (Algebra.trace_localization ℤ (nonZeroDivisors ℤ) a)
  rw [psi, ← hz, e, e, h3, Complex.exp_eq_exp_iff_exists_int]
  exact ⟨Algebra.trace ℤ (𝓞 K) a, by push_cast; ring⟩

lemma e_add (x y : K) : e (x + y) = e x * e y := by
  rw [e, e, e, ← Complex.exp_add, map_add]; congr 1; push_cast; ring

lemma norm_e (x : K) : ‖e x‖ = 1 := by
  rw [e, show 2 * Real.pi * Complex.I * ((Algebra.trace ℚ K x : ℚ) : ℂ) =
    ((2 * Real.pi * (Algebra.trace ℚ K x : ℚ) : ℝ) : ℂ) * Complex.I by push_cast; ring]
  exact Complex.norm_exp_ofReal_mul_I _

lemma psi_fin (x : K) : psi (fin x) = e x := psi_eq (by rw [sub_self]; exact zero_mem _)

lemma psi_add (x y : 𝔸ᶠ[K]) : psi (x + y) = psi x * psi y := by
  obtain ⟨a, ha⟩ := exists_fin_sub_mem x
  obtain ⟨b, hb⟩ := exists_fin_sub_mem y
  rw [psi_eq ha, psi_eq hb, ← e_add]
  refine psi_eq ?_
  have := add_mem ha hb
  rwa [sub_add_sub_comm, fin, fin, ← map_add] at this

lemma psi_one {x : 𝔸ᶠ[K]} (h : x ∈ hat (1 : Frac K)) : psi x = 1 := by
  rw [psi_eq (y := 0) (by rwa [fin, map_zero, sub_zero]), e]; simp

lemma norm_psi (x : 𝔸ᶠ[K]) : ‖psi x‖ = 1 := norm_e _

/-- The groups `Î` are open. -/
lemma isOpen_hat (I : Frac K) : IsOpen (hat I : Set 𝔸ᶠ[K]) := by
  refine AddSubgroup.isOpen_of_mem_nhds _ (g := 0) ?_
  have fin : {v : FinPlace K | ¬ ord v I = 0}.Finite :=
    FractionalIdeal.finite_factors (I : FractionalIdeal (𝓞 K)⁰ K)
  have pos (v : FinPlace K) : 0 < q v ^ (-ord v I) := zpow_pos (zero_lt_one.trans (one_lt_q v)) _
  have h := box_mem_nhds (R := fun v : FinPlace K => v.adicCompletion K)
    (A := fun v => (v.adicCompletionIntegers K : Set _)) isOpen_integers 0 fin.toFinset
    (fun v => {x | ‖x‖ < q v ^ (-ord v I)})
    (fun v _ => (isOpen_lt continuous_norm continuous_const).mem_nhds (by
      change ‖(0 : v.adicCompletion K)‖ < _
      rw [norm_zero]; exact pos v)) (fun v _ => zero_mem _)
  refine mem_of_superset h fun x hx v => ?_
  by_cases hv : ord v I = 0
  · have := (mem_integers_iff v _).1 (hx.2 v (by simpa using hv))
    rw [hv, neg_zero, zpow_zero]
    exact this
  · exact (show ‖x v‖ < _ from hx.1 v (by simpa using hv)).le

/-- Step 3. `𝒪^∨` as a fractional ideal. -/
def codifferent (K : Type*) [Field K] [NumberField K] : Frac K :=
  Units.mk0 (FractionalIdeal.dual ℤ ℚ 1) (FractionalIdeal.dual_ne_zero ℤ ℚ one_ne_zero)

lemma mem_codifferent (y : K) : y ∈ (codifferent K : FractionalIdeal (𝓞 K)⁰ K) ↔
    y ∈ dual (1 : Frac K) := by
  rw [codifferent, Units.val_mk0, FractionalIdeal.mem_dual one_ne_zero]
  refine forall₂_congr fun x _ => ?_
  rw [Algebra.traceForm_apply, mul_comm y x]
  exact ⟨fun ⟨k, hk⟩ => ⟨k, by rw [← hk]; rfl⟩, fun ⟨k, hk⟩ => ⟨k, by rw [hk]; rfl⟩⟩

/-- Step 3. The dual ideal is `I⁻¹ 𝒪^∨`. -/
def dualFrac (I : Frac K) : Frac K := I⁻¹ * codifferent K

/-- Step 3. `tr (y I) ⊆ ℤ` if and only if `tr (y x 𝒪) ⊆ ℤ` for all `x ∈ I`, that is
`y I ⊆ 𝒪^∨`. -/
theorem mem_dualFrac (I : Frac K) (y : K) :
    y ∈ (dualFrac I : FractionalIdeal (𝓞 K)⁰ K) ↔ y ∈ dual I := by
  have h1 : y ∈ dual I ↔ ∀ x ∈ (I : FractionalIdeal (𝓞 K)⁰ K),
      y * x ∈ (codifferent K : FractionalIdeal (𝓞 K)⁰ K) := by
    refine ⟨fun h x hx => (mem_codifferent _).2 fun a ha => ?_, fun h x hx => ?_⟩
    · obtain ⟨r, rfl⟩ := (FractionalIdeal.mem_one_iff (𝓞 K)⁰).1 ha
      obtain ⟨k, hk⟩ := h _ (int_mul_mem I r hx)
      exact ⟨k, by rw [← hk]; congr 1; ring⟩
    · obtain ⟨k, hk⟩ := (mem_codifferent _).1 (h x hx) 1
        (by rw [Units.val_one]; exact FractionalIdeal.one_mem_one _)
      exact ⟨k, by rw [← hk]; congr 1; ring⟩
  rw [h1, ← FractionalIdeal.spanSingleton_le_iff_mem]
  have h2 : (∀ x ∈ (I : FractionalIdeal (𝓞 K)⁰ K),
      y * x ∈ (codifferent K : FractionalIdeal (𝓞 K)⁰ K)) ↔
      FractionalIdeal.spanSingleton (𝓞 K)⁰ y * I ≤ codifferent K := by
    refine ⟨fun h z hz => ?_, fun h x hx => h (FractionalIdeal.mem_singleton_mul.2 ⟨x, hx, rfl⟩)⟩
    obtain ⟨x, hx, rfl⟩ := FractionalIdeal.mem_singleton_mul.1 hz
    exact h x hx
  rw [h2, dualFrac, Units.val_mul]
  constructor
  · intro h
    calc FractionalIdeal.spanSingleton (𝓞 K)⁰ y * I
        ≤ ((I⁻¹ : Frac K) : FractionalIdeal (𝓞 K)⁰ K) * codifferent K * I := mul_le_mul' h le_rfl
      _ = codifferent K := by
        rw [mul_right_comm, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_mul]
  · intro h
    calc FractionalIdeal.spanSingleton (𝓞 K)⁰ y
        = ((I⁻¹ : Frac K) : FractionalIdeal (𝓞 K)⁰ K) *
          (FractionalIdeal.spanSingleton (𝓞 K)⁰ y * I) := by
          rw [mul_left_comm, ← Units.val_mul, inv_mul_cancel, Units.val_one, mul_one]
      _ ≤ ((I⁻¹ : Frac K) : FractionalIdeal (𝓞 K)⁰ K) * codifferent K := mul_le_mul' le_rfl h

/-- Step 3. `(I^∨)^∨ = I`. -/
theorem dualFrac_dualFrac (I : Frac K) : dualFrac (dualFrac I) = I := by
  rw [dualFrac, dualFrac, mul_inv, inv_inv, inv_mul_cancel_right]

/-- `b` is a basis of `K` over `ℚ` and of the fractional ideal `I` over `ℤ`. -/
def IsBasisOf {ι : Type*} (b : Module.Basis ι ℚ K) (I : Frac K) : Prop :=
  ∀ x, x ∈ (I : FractionalIdeal (𝓞 K)⁰ K) ↔ ∀ i, ∃ k : ℤ, b.repr x i = k

section
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [DecidableEq ι] in
lemma IsBasisOf.sum_mem {b : Module.Basis ι ℚ K} {I : Frac K} (hb : IsBasisOf b I) (k : ι → ℤ) :
    ∑ i, k i • b i ∈ (I : FractionalIdeal (𝓞 K)⁰ K) := by
  classical
  refine (hb _).2 fun i => ⟨k i, ?_⟩
  have : ∑ i, k i • b i = ∑ i, (k i : ℚ) • b i := by simp only [Int.cast_smul_eq_zsmul]
  rw [this, b.repr_sum_self]

omit [DecidableEq ι] in
lemma IsBasisOf.eq_sum {b : Module.Basis ι ℚ K} {I : Frac K} (hb : IsBasisOf b I) {x : K}
    (hx : x ∈ (I : FractionalIdeal (𝓞 K)⁰ K)) : ∃ k : ι → ℤ, x = ∑ i, k i • b i := by
  choose k hk using (hb x).1 hx
  refine ⟨k, ?_⟩
  conv_lhs => rw [← b.sum_repr x]
  exact Finset.sum_congr rfl fun i _ => by rw [hk, Int.cast_smul_eq_zsmul]

/-- Step 3. An element `y = ∑ c_j η_j` belongs to the dual ideal if and only if the traces
`tr (y ω_i)` are integers, so the dual basis is a basis of the dual ideal. -/
lemma IsBasisOf.dual {b : Module.Basis ι ℚ K} {I : Frac K} (hb : IsBasisOf b I) :
    IsBasisOf b.traceDual (dualFrac I) := fun y => by
  rw [mem_dualFrac]
  simp only [Module.Basis.traceDual_repr_apply, Algebra.traceForm_apply]
  constructor
  · intro h i
    obtain ⟨k, hk⟩ := h (b i) ((hb _).2 fun j => ⟨if i = j then 1 else 0, by
      rw [b.repr_self, Finsupp.single_apply]; split_ifs <;> simp_all⟩)
    exact ⟨k, by rw [mul_comm, hk]⟩
  · intro h x hx
    choose k hk using h
    obtain ⟨m, rfl⟩ := hb.eq_sum hx
    refine ⟨∑ i, m i * k i, ?_⟩
    rw [Finset.sum_mul, map_sum]
    push_cast
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [smul_mul_assoc, map_zsmul, mul_comm, hk]
    simp

/-- The norm of a fractional ideal is the determinant of a basis. -/
lemma IsBasisOf.norm_eq {b : Module.Basis ι ℚ K} {I : Frac K} (hb : IsBasisOf b I)
    (ω : Module.Basis ι ℤ (𝓞 K)) :
    |((ω.localizationLocalization ℚ (nonZeroDivisors ℤ) K).det b : ℝ)| = N I := by
  have mem (i) : b i ∈ (I : FractionalIdeal (𝓞 K)⁰ K) := by
    simpa [Pi.single_apply, ite_smul] using hb.sum_mem (Pi.single i 1)
  let c : ι → ((I : FractionalIdeal (𝓞 K)⁰ K) : Submodule (𝓞 K) K) := fun i => ⟨b i, mem i⟩
  have li : LinearIndependent ℤ c := by
    refine LinearIndependent.of_comp
      (((I : FractionalIdeal (𝓞 K)⁰ K) : Submodule (𝓞 K) K).subtype.restrictScalars ℤ) ?_
    exact b.linearIndependent.restrict_scalars (R := ℤ) (by
      intro x y h; simpa using h)
  let B : Module.Basis ι ℤ ((I : FractionalIdeal (𝓞 K)⁰ K) : Submodule (𝓞 K) K) :=
    Module.Basis.mk li (by
      rintro ⟨x, hx⟩ -
      obtain ⟨k, rfl⟩ := hb.eq_sum hx
      have : (⟨∑ i, k i • b i, hx⟩ : ((I : FractionalIdeal (𝓞 K)⁰ K) : Submodule (𝓞 K) K)) =
          ∑ i, k i • c i := by
        apply Subtype.ext
        simp [c]
      rw [this]
      exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _
        (Submodule.subset_span ⟨i, rfl⟩))
  have h := FractionalIdeal.abs_det_basis_change ω (I : FractionalIdeal (𝓞 K)⁰ K) B
  rw [N, ← h, Rat.cast_abs]
  congr 3
  funext i
  simp [B, c]

end

/-- An integral basis is a basis of the ideal `𝒪`. -/
lemma isBasisOf_integral : IsBasisOf (integralBasis K) (1 : Frac K) := fun x => by
  rw [Units.val_one, FractionalIdeal.mem_one_iff]
  constructor
  · rintro ⟨a, rfl⟩ i
    exact ⟨_, integralBasis_repr_apply K a i⟩
  · intro h
    choose k hk using h
    refine ⟨∑ i, k i • RingOfIntegers.basis K i, ?_⟩
    conv_rhs => rw [← (integralBasis K).sum_repr x]
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hk, map_zsmul, integralBasis_apply, Int.cast_smul_eq_zsmul]

open Classical in
/-- Step 3. The matrix of the traces `tr (ω_i ω_j)` leads from `𝒪` to `𝒪^∨`, and its
determinant is the discriminant. So `N(𝒪^∨) = 1 / |d|`. -/
theorem N_codifferent : N (codifferent K) = |(discr K : ℝ)|⁻¹ := by
  let B := integralBasis K
  have h1 : IsBasisOf B.traceDual (codifferent K) := by
    have := (isBasisOf_integral (K := K)).dual
    rwa [dualFrac, inv_one, one_mul] at this
  rw [← h1.norm_eq (RingOfIntegers.basis K)]
  change |((B.det B.traceDual : ℚ) : ℝ)| = _
  have h2 : B.det B.traceDual * B.traceDual.det B = 1 := by
    rw [Module.Basis.det_apply, Module.Basis.det_apply, ← Matrix.det_mul,
      Module.Basis.toMatrix_mul_toMatrix_flip, Matrix.det_one]
  have h3 : B.traceDual.det B = discr K := by
    rw [coe_discr, Module.Basis.det_apply, Algebra.discr_def]
    congr 1
    ext i j
    rw [Module.Basis.toMatrix_apply, Module.Basis.traceDual_repr_apply, Algebra.traceMatrix_apply,
      Algebra.traceForm_apply, Algebra.traceForm_apply, mul_comm]
  rw [h3] at h2
  rw [eq_inv_of_mul_eq_one_left h2]
  push_cast
  rw [abs_inv]

theorem N_dualFrac (I : Frac K) : N I * N (dualFrac I) = |(discr K : ℝ)|⁻¹ := by
  rw [dualFrac, N_mul, N_inv, N_codifferent, mul_inv_cancel_left₀ (N_pos I).ne']

/-- `e^{2πi tr z} = 1` exactly if the trace is an integer. -/
lemma e_eq_one {z : K} : e z = 1 ↔ ∃ k : ℤ, Algebra.trace ℚ K z = k := by
  rw [e, Complex.exp_eq_one_iff]
  refine exists_congr fun k => ?_
  have hp : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := Complex.two_pi_I_ne_zero
  rw [mul_comm (k : ℂ), mul_right_inj' hp]
  exact_mod_cast Iff.rfl

lemma fin_mul (x y : K) : fin x * fin y = fin (x * y) := (map_mul _ _ _).symm

/-- Step 4. The annihilator of `Î` is the group of the dual ideal. -/
theorem annihilator (I : Frac K) (y : 𝔸ᶠ[K]) :
    (∀ x ∈ hat I, psi (x * y) = 1) ↔ y ∈ hat (dualFrac I) := by
  obtain ⟨J, hJ1, hJ2⟩ := exists_le_le (dualFrac I) I⁻¹
  obtain ⟨y₀, hu⟩ := approx_ideal J y
  have hy (x) (hx : x ∈ hat I) : psi (x * y) = psi (x * fin y₀) := by
    have h1 : x * y = x * fin y₀ + x * (y - fin y₀) := by ring
    have h2 := mul_mem_hat hx (hat_mono hJ2 hu)
    rw [mul_inv_cancel] at h2
    rw [h1, psi_add, psi_one h2, mul_one]
  have h0 : y ∈ hat (dualFrac I) ↔ y₀ ∈ dual I := by
    rw [← mem_dualFrac, ← fin_mem_hat]
    have h3 := hat_mono hJ1 hu
    exact ⟨fun h => by simpa using sub_mem h h3, fun h => by simpa using add_mem h h3⟩
  rw [h0]
  constructor
  · intro h x hx
    have := h _ (fin_mem_hat.2 hx)
    rwa [hy _ (fin_mem_hat.2 hx), fin_mul, psi_fin, e_eq_one] at this
  · intro h x hx
    rw [hy x hx]
    -- an ideal `I' ⊆ I` with `y₀ I' ⊆ 𝒪`
    obtain ⟨I', h1, h2⟩ : ∃ I' : Frac K, (I' : FractionalIdeal (𝓞 K)⁰ K) ≤ I ∧
        ∀ w ∈ hat I', w * fin y₀ ∈ hat (1 : Frac K) := by
      by_cases hz : y₀ = 0
      · exact ⟨I, le_rfl, fun w _ => by rw [hz, fin, map_zero, mul_zero]; exact zero_mem _⟩
      · obtain ⟨I', h1, h2⟩ := exists_le_le I (principalFrac (Units.mk0 y₀ hz))⁻¹
        refine ⟨I', h1, fun w hw => ?_⟩
        have h3 : fin y₀ ∈ hat (principalFrac (Units.mk0 y₀ hz)) := by
          have := (mem_hat_principal (Units.mk0 y₀ hz) 1).2
            (mem_hat_one.2 fun v => (norm_one (α := v.adicCompletion K)).le)
          rwa [mul_one] at this
        have := mul_mem_hat (hat_mono h2 hw) h3
        rwa [inv_mul_cancel] at this
    obtain ⟨x₀, hw⟩ := approx_ideal I' x
    have hx₀ : x₀ ∈ (I : FractionalIdeal (𝓞 K)⁰ K) := by
      rw [← fin_mem_hat]
      simpa using sub_mem hx (hat_mono h1 hw)
    rw [show x * fin y₀ = fin x₀ * fin y₀ + (x - fin x₀) * fin y₀ by ring, psi_add,
      psi_one (h2 _ hw), mul_one, fin_mul, psi_fin, e_eq_one]
    exact h x₀ hx₀

/-! ### Step 5. Integrals over the finite adeles -/

lemma _root_.Arche.Lessons.TateThesis.Shared.LC.mono {φ : 𝔸ᶠ[K] → ℂ} {I J I' J' : Frac K} (h : LC φ I J)
    (h1 : (I' : FractionalIdeal (𝓞 K)⁰ K) ≤ I) (h2 : (J : FractionalIdeal (𝓞 K)⁰ K) ≤ J') :
    LC φ I' J' :=
  ⟨h1.trans (h.le.trans h2), fun x hx => h.zero x fun h' => hx (hat_mono h2 h'),
    fun x u hu => h.const x u (hat_mono h1 hu)⟩

/-- The sum over all cosets of `Î`. The cosets outside of `Ĵ` contribute nothing. -/
def total (φ : 𝔸ᶠ[K] → ℂ) (I : Frac K) : ℂ := ∑ᶠ c : 𝔸ᶠ[K] ⧸ hat I, φ c.out

lemma _root_.Arche.Lessons.TateThesis.Shared.LC.out {φ : 𝔸ᶠ[K] → ℂ} {I J : Frac K} (h : LC φ I J) (x : 𝔸ᶠ[K]) :
    φ ((x : 𝔸ᶠ[K] ⧸ hat I)).out = φ x := by
  have h1 := QuotientAddGroup.eq.1 (QuotientAddGroup.out_eq' (x : 𝔸ᶠ[K] ⧸ hat I)).symm
  have := h.const x _ h1
  rwa [add_neg_cancel_left] at this

lemma relIndex_ne_zero {I J : Frac K} (h : (I : FractionalIdeal (𝓞 K)⁰ K) ≤ J) :
    (hat I).relIndex (hat J) ≠ 0 := by
  have := relIndex_hat h
  intro h0
  rw [h0, Nat.cast_zero] at this
  exact (div_pos (N_pos I) (N_pos J)).ne this

lemma _root_.Arche.Lessons.TateThesis.Shared.LC.finite_support {φ : 𝔸ᶠ[K] → ℂ} {I J : Frac K} (h : LC φ I J) :
    (fun c : 𝔸ᶠ[K] ⧸ hat I => φ c.out).HasFiniteSupport := by
  have : Finite (hat J ⧸ (hat I).addSubgroupOf (hat J)) :=
    Nat.finite_of_card_ne_zero (relIndex_ne_zero h.le)
  refine (finite_range fun c : hat J ⧸ (hat I).addSubgroupOf (hat J) =>
    (((c.out : hat J) : 𝔸ᶠ[K]) : 𝔸ᶠ[K] ⧸ hat I)).subset fun c hc => ?_
  have hJ : c.out ∈ hat J := by
    by_contra h'; exact hc (h.zero _ h')
  refine ⟨((⟨c.out, hJ⟩ : hat J) : hat J ⧸ (hat I).addSubgroupOf (hat J)), ?_⟩
  have := QuotientAddGroup.eq.1 (QuotientAddGroup.out_eq'
    ((⟨c.out, hJ⟩ : hat J) : hat J ⧸ (hat I).addSubgroupOf (hat J)))
  rw [AddSubgroup.mem_addSubgroupOf] at this
  exact (QuotientAddGroup.eq.2 this).trans (QuotientAddGroup.out_eq' c)

lemma cosetSum_eq {φ : 𝔸ᶠ[K] → ℂ} {I J : Frac K} (h : LC φ I J) :
    cosetSum φ I J = ((√|(discr K : ℝ)| * N I)⁻¹ : ℝ) * total φ I := by
  classical
  rw [cosetSum, total]
  congr 1
  let g : hat J ⧸ (hat I).addSubgroupOf (hat J) → 𝔸ᶠ[K] ⧸ hat I :=
    fun c => ((c.out : hat J) : 𝔸ᶠ[K])
  have hg : Function.Injective g := fun c d hcd => by
    have := QuotientAddGroup.eq.1 hcd
    rw [← QuotientAddGroup.out_eq' c, ← QuotientAddGroup.out_eq' d]
    exact QuotientAddGroup.eq.2 (AddSubgroup.mem_addSubgroupOf.2 this)
  have h1 : ∀ c, φ (c.out : hat J) = φ (g c).out := fun c => (h.out _).symm
  rw [finsum_congr h1, ← finsum_mem_range (f := fun c => φ c.out) hg]
  refine finsum_congr fun c => ?_
  by_cases hc : c ∈ range g
  · exact finsum_eq_if.trans (ite_eq_left hc)
  · rw [finsum_eq_if, ite_eq_right hc]
    refine (h.zero _ fun hJ => hc ⟨((⟨c.out, hJ⟩ : hat J) : _ ⧸ _), ?_⟩).symm
    have := QuotientAddGroup.eq.1 (QuotientAddGroup.out_eq'
      ((⟨c.out, hJ⟩ : hat J) : hat J ⧸ (hat I).addSubgroupOf (hat J)))
    rw [AddSubgroup.mem_addSubgroupOf] at this
    exact (QuotientAddGroup.eq.2 this).trans (QuotientAddGroup.out_eq' c)

/-- Step 5. If `I` is replaced by a smaller ideal `I'`, each coset of `Î` consists of
`N(I') / N(I)` cosets of `Î'`. -/
lemma total_refine {φ : 𝔸ᶠ[K] → ℂ} {I J I' : Frac K} (h : LC φ I J)
    (hI : (I' : FractionalIdeal (𝓞 K)⁰ K) ≤ I) :
    total φ I' = (N I' / N I : ℝ) * total φ I := by
  have h' := h.mono hI le_rfl
  let E := AddSubgroup.quotientEquivProdOfLE (hat_mono hI)
  have hE (c) : φ (E c).1.out = φ c.out := by
    conv_lhs => rw [← QuotientAddGroup.out_eq' c]
    exact h.out _
  have fin : Finite (hat I ⧸ (hat I').addSubgroupOf (hat I)) :=
    Nat.finite_of_card_ne_zero (relIndex_ne_zero hI)
  have := Fintype.ofFinite (hat I ⧸ (hat I').addSubgroupOf (hat I))
  have card : (Fintype.card (hat I ⧸ (hat I').addSubgroupOf (hat I)) : ℝ) = N I' / N I := by
    rw [← relIndex_hat hI, ← Nat.card_eq_fintype_card]; rfl
  rw [total, ← finsum_congr hE, finsum_comp_equiv E (f := fun p => φ p.1.out), finsum_curry]
  · simp only [finsum_eq_sum_of_fintype, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    rw [← mul_finsum, ← card, total]
    push_cast; rfl
  · refine (h'.finite_support.preimage (E.symm.injective.injOn)).subset fun p hp => ?_
    have := hE (E.symm p)
    rw [E.apply_symm_apply] at this
    change φ (E.symm p).out ≠ 0
    rw [← this]; exact hp

/-- Step 5. The integral does not depend on the choice of the ideals, since two choices can be
compared with a common one. -/
theorem finInt_eq {φ : 𝔸ᶠ[K] → ℂ} {I J : Frac K} (h : LC φ I J) :
    finInt φ = cosetSum φ I J := by
  have key {I J I' : Frac K} (h : LC φ I J) (hI : (I' : FractionalIdeal (𝓞 K)⁰ K) ≤ I) :
      cosetSum φ I J = ((√|(discr K : ℝ)| * N I')⁻¹ : ℝ) * total φ I' := by
    rw [cosetSum_eq h, total_refine h hI, ← mul_assoc, ← Complex.ofReal_mul]
    congr 2
    have := (N_pos I).ne'
    have := (N_pos I').ne'
    field_simp
  have h0 : IsLC φ := ⟨I, J, h⟩
  rw [finInt, dite_eq_left h0]
  obtain ⟨L, h1, h2⟩ := exists_le_le I h0.choose
  rw [key h0.choose_spec.choose_spec h2, key h h1]

lemma finInt_total {φ : 𝔸ᶠ[K] → ℂ} {I J : Frac K} (h : LC φ I J) :
    finInt φ = ((√|(discr K : ℝ)| * N I)⁻¹ : ℝ) * total φ I := by
  rw [finInt_eq h, cosetSum_eq h]

/-- Every finite adele lies in the group of some fractional ideal. -/
lemma exists_mem_hat (x : 𝔸ᶠ[K]) : ∃ J : Frac K, x ∈ hat J := by
  obtain ⟨m, hm, h⟩ := Arche.Lessons.Adeles.Adeles.exists_multiplier ((0, x) : 𝔸[K])
  have hm : (m : K) ≠ 0 := Nat.cast_ne_zero.2 hm.ne'
  let M := principalFrac (Units.mk0 (m : K) hm)
  have h1 : fin (m : K) * x ∈ hat (1 : Frac K) := mem_hat_one.2 fun v => h v
  have h2 : M⁻¹ = principalFrac (Units.mk0 (m : K) hm)⁻¹ := by
    simp only [M, principalFrac, map_inv]
  have h3 := (mem_hat_principal (Units.mk0 (m : K) hm)⁻¹ _).2 h1
  rw [← h2, Units.val_inv_eq_inv_val, Units.val_mk0, ← mul_assoc, fin_mul, inv_mul_cancel₀ hm,
    fin, map_one, one_mul] at h3
  exact ⟨_, h3⟩

lemma exists_ge_ge (I J : Frac K) : ∃ L : Frac K, (I : FractionalIdeal (𝓞 K)⁰ K) ≤ L ∧
    (J : FractionalIdeal (𝓞 K)⁰ K) ≤ L := by
  obtain ⟨L, h1, h2⟩ := exists_le_le I⁻¹ J⁻¹
  refine ⟨L⁻¹, le_iff_ord.2 fun v => ?_, le_iff_ord.2 fun v => ?_⟩
  · have := le_iff_ord.1 h1 v; rw [ord_inv] at *; linarith
  · have := le_iff_ord.1 h2 v; rw [ord_inv] at *; linarith

lemma _root_.Arche.Lessons.TateThesis.Shared.LC.translate {φ : 𝔸ᶠ[K] → ℂ} {I J : Frac K} (h : LC φ I J) (a : 𝔸ᶠ[K]) :
    ∃ J', LC (fun x => φ (x + a)) I J' := by
  obtain ⟨A, hA⟩ := exists_mem_hat a
  obtain ⟨L, h1, h2⟩ := exists_ge_ge J A
  refine ⟨L, h.le.trans h1, fun x hx => h.zero _ fun h' => hx ?_, fun x u hu => ?_⟩
  · simpa using sub_mem (hat_mono h1 h') (hat_mono h2 hA)
  · have := h.const (x + a) u hu
    rwa [add_right_comm] at this

/-- Step 5. The integral is invariant under translations. -/
theorem finInt_translate {φ : 𝔸ᶠ[K] → ℂ} (hφ : IsLC φ) (a : 𝔸ᶠ[K]) :
    finInt (fun x => φ (x + a)) = finInt φ := by
  obtain ⟨I, J, h⟩ := hφ
  obtain ⟨J', h'⟩ := h.translate a
  rw [finInt_total h, finInt_total h', total, total]
  congr 1
  rw [← finsum_comp_equiv (Equiv.addRight (a : 𝔸ᶠ[K] ⧸ hat I)) (f := fun c => φ c.out)]
  refine finsum_congr fun c => ?_
  rw [Equiv.coe_addRight]
  have : c + (a : 𝔸ᶠ[K] ⧸ hat I) = ((c.out + a : 𝔸ᶠ[K]) : 𝔸ᶠ[K] ⧸ hat I) := by
    rw [QuotientAddGroup.mk_add, QuotientAddGroup.out_eq']
  change _ = φ (c + (a : 𝔸ᶠ[K] ⧸ hat I)).out
  rw [this, h.out]

/-- The absolute value of the finite part of an idele. -/
def absFin (b : 𝔸[K]ˣ) : ℝ := ∏ᶠ v : FinPlace K, ‖b.1.2 v‖

/-- Step 5. `N(B) = |b|_f⁻¹` for the ideal `B` of `b`. -/
lemma N_ideal (b : 𝔸[K]ˣ) : N (ideal b) = (absFin b)⁻¹ := by
  let f : Frac K →* ℝ := ⟨⟨N, N_one⟩, N_mul⟩
  have h : N (ideal b) = ∏ᶠ v, N (prime v ^ expo b v) := by
    rw [ideal_apply]; exact f.map_finprod (finite_expo b)
  have h2 (v : FinPlace K) : N (prime v ^ expo b v) = ‖b.1.2 v‖⁻¹ := by
    have h3 : N (prime v) = q v := by
      simp [N, prime, FractionalIdeal.coeIdeal_absNorm]
    rw [norm_expo, zpow_neg, inv_inv]
    refine (map_zpow f _ _).trans ?_
    change N (prime v) ^ _ = _
    rw [h3]
  rw [h, finprod_congr h2, absFin, finprod_inv_distrib]

/-- Step 5. `∫ φ(b x) dx = |b|_f⁻¹ ∫ φ(x) dx` for a finite idele `b`. -/
theorem finInt_dilate {φ : 𝔸ᶠ[K] → ℂ} (hφ : IsLC φ) (b : 𝔸[K]ˣ) :
    IsLC (fun x => φ (b.1.2 * x)) ∧
      finInt (fun x => φ (b.1.2 * x)) = ((absFin b)⁻¹ : ℝ) * finInt φ := by
  obtain ⟨I, J, h⟩ := hφ
  let B := ideal b
  have mem (L : Frac K) (x : 𝔸ᶠ[K]) : b.1.2 * x ∈ hat L ↔ x ∈ hat (B⁻¹ * L) := by
    refine forall_congr' fun v => ?_
    have h0 : 0 < ‖b.1.2 v‖ := norm_pos_iff.2 (idele_ne_fin b v)
    have q0 : q v ≠ 0 := (zero_lt_one.trans (one_lt_q v)).ne'
    have h1 : ‖(b.1.2 * x) v‖ = ‖b.1.2 v‖ * ‖x v‖ := norm_mul _ _
    have h2 : ‖b.1.2 v‖ = q v ^ (-ord v B) := by rw [ord_ideal]; exact norm_expo b v
    rw [h1, ord_mul, ord_inv, show -(-ord v B + ord v L) = ord v B + -ord v L by ring,
      zpow_add₀ q0, h2, zpow_neg, inv_mul_le_iff₀ (zpow_pos (zero_lt_one.trans (one_lt_q v)) _)]
  have h' : LC (fun x => φ (b.1.2 * x)) (B⁻¹ * I) (B⁻¹ * J) := by
    refine ⟨?_, fun x hx => h.zero _ fun h' => hx ((mem _ _).1 h'), fun x u hu => ?_⟩
    · rw [Units.val_mul, Units.val_mul]; exact mul_le_mul' le_rfl h.le
    · rw [mul_add]; exact h.const _ _ ((mem _ _).2 hu)
  refine ⟨⟨_, _, h'⟩, ?_⟩
  have u1 : b.1.2 * b⁻¹.1.2 = 1 := congrArg Prod.snd b.mul_inv
  have u2 : b⁻¹.1.2 * b.1.2 = 1 := congrArg Prod.snd b.inv_mul
  let E : 𝔸ᶠ[K] ⧸ hat (B⁻¹ * I) → 𝔸ᶠ[K] ⧸ hat I := fun c => (b.1.2 * c.out : 𝔸ᶠ[K])
  have hE : Function.Bijective E := by
    refine ⟨fun c d hcd => ?_, fun c => ⟨((b⁻¹.1.2 * c.out : 𝔸ᶠ[K]) : _ ⧸ _), ?_⟩⟩
    · have := QuotientAddGroup.eq.1 hcd
      rw [← mul_neg, ← mul_add, mem] at this
      rw [← QuotientAddGroup.out_eq' c, ← QuotientAddGroup.out_eq' d]
      exact QuotientAddGroup.eq.2 this
    · have := QuotientAddGroup.eq.1 (QuotientAddGroup.out_eq'
        ((b⁻¹.1.2 * c.out : 𝔸ᶠ[K]) : 𝔸ᶠ[K] ⧸ hat (B⁻¹ * I)))
      rw [← mem, mul_add, ← mul_assoc, u1, one_mul, mul_neg] at this
      exact (QuotientAddGroup.eq.2 this).trans (QuotientAddGroup.out_eq' c)
  have ht : total (fun x => φ (b.1.2 * x)) (B⁻¹ * I) = total φ I :=
    finsum_eq_of_bijective E hE fun c => (h.out _).symm
  rw [finInt_total h, finInt_total h', ht, ← mul_assoc, ← Complex.ofReal_mul, N_mul, N_inv,
    N_ideal, inv_inv]
  congr 2
  rw [mul_inv, mul_inv, mul_inv]
  ring

end Arche.Lessons.TateThesis.Finite
