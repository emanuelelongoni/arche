import Arche.Lessons.LocalFields.Expansion
import Mathlib.RingTheory.Norm.Basic
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.RingTheory.Localization.Module
import Mathlib.RingTheory.IntegralClosure.Algebra.Basic
import Mathlib.RingTheory.IntegralClosure.IsIntegralClosure.Basic

/-!
# The elements of a finite extension with an integral norm

The first two steps of `nt.local-fields.extension.proof`. By compactness the coordinates of an
element with an integral norm are bounded, so such an element is integral over `𝒪`; conversely an
integral element acts on a free module over `𝒪`. The integral elements form a free module of rank
`n = [L : K]`.
-/

namespace Arche.Lessons.LocalFields.ExtensionNorm

open Arche.Lessons.LocalFields.Basic Module

variable {K : Type*} [Field K] {v : AddValuation K (WithTop ℤ)}
variable {L : Type*} [Field L] [Algebra K L]

/-! ### `𝒪` is a principal ideal ring with the field of fractions `K` -/

theorem isPrincipalIdealRing (hv : IsLocalField v) : IsPrincipalIdealRing (𝒪 v) := by
  obtain ⟨π, hπ⟩ := hv.exists_unif
  refine ⟨fun I => ?_⟩
  by_cases hI : I = ⊥
  · rw [hI]; infer_instance
  · obtain ⟨m, rfl⟩ := Expansion.ideal_eq_pow hv I hI
    rw [hπ.𝔭_pow_eq_span]; exact ⟨_, rfl⟩

theorem mem_or_inv_mem (v : AddValuation K (WithTop ℤ)) (x : K) : x ∈ 𝒪 v ∨ x⁻¹ ∈ 𝒪 v := by
  by_cases hx : x = 0
  · left; rw [hx]; exact (𝒪 v).zero_mem
  · rcases le_total 0 (ord v x) with h | h
    · left; exact (le_iff_ord v (m := 0) hx).2 h
    · right; exact (le_iff_ord v (m := 0) (inv_ne_zero hx)).2 (by rw [ord_inv v hx]; omega)

instance isFractionRing : IsFractionRing (𝒪 v) K := by
  refine IsFractionRing.of_field (𝒪 v) K fun z => ?_
  rcases mem_or_inv_mem v z with h | h
  · exact ⟨⟨z, h⟩, 1, by simp [Algebra.algebraMap_ofSubring]⟩
  · exact ⟨1, ⟨z⁻¹, h⟩, by simp [Algebra.algebraMap_ofSubring]⟩

/-- Every element of `K` becomes integral after multiplication by a power of `π`. -/
theorem exists_pow_mul_mem {π : K} (hπ : IsUnif v π) (x : K) : ∃ s : ℕ, π ^ s * x ∈ 𝒪 v := by
  obtain ⟨m, hm⟩ := exists_le_val (v := v) x
  refine ⟨(-m).toNat, ?_⟩
  have := coe_add_le v (hπ.val_pow (-m).toNat).ge hm
  exact le_trans (WithTop.coe_le_coe.2 (by omega)) this

/-! ### Finitely generated `𝒪`-submodules that span `L` -/

theorem smul_def' (c : 𝒪 v) (x : L) : c • x = (c : K) • x := rfl

/-- A finitely generated `𝒪`-submodule of `L` that contains a nonzero multiple of every element is
free, and a basis of it is a basis of `L`. -/
theorem lattice_basis (hv : IsLocalField v) [FiniteDimensional K L] (Λ : Submodule (𝒪 v) L)
    (hfg : Λ.FG) (hspan : ∀ x : L, ∃ c : K, c ≠ 0 ∧ c • x ∈ Λ) :
    ∃ (B : Basis (Fin (finrank K L)) (𝒪 v) Λ) (B' : Basis (Fin (finrank K L)) K L),
      ∀ i, B' i = B i := by
  have := isPrincipalIdealRing hv
  have : Module.Finite (𝒪 v) Λ := Module.Finite.iff_fg.2 hfg
  have : IsTorsionFree (𝒪 v) L := IsTorsionFree.trans_faithfulSMul (𝒪 v) K L
  have : Module.Free (𝒪 v) Λ := Module.free_of_finite_type_torsion_free'
  let B := Module.finBasis (𝒪 v) Λ
  have hli : LinearIndependent K fun i => (B i : L) := by
    rw [← LinearIndependent.iff_fractionRing (𝒪 v) K]
    exact B.linearIndependent.map' Λ.subtype (Submodule.ker_subtype Λ)
  have hsp : ⊤ ≤ Submodule.span K (Set.range fun i => (B i : L)) := by
    intro x _
    obtain ⟨c, hc, hx⟩ := hspan x
    have h1 : c • x ∈ Submodule.span K (Set.range fun i => (B i : L)) := by
      have h2 := congrArg (Subtype.val : Λ → L) (B.sum_repr ⟨c • x, hx⟩)
      rw [Submodule.coe_sum] at h2
      rw [show c • x = _ from h2.symm]
      exact Submodule.sum_mem _ fun i _ =>
        Submodule.smul_mem _ ((B.repr ⟨c • x, hx⟩ i : 𝒪 v) : K) (Submodule.subset_span ⟨i, rfl⟩)
    simpa [smul_smul, inv_mul_cancel₀ hc] using Submodule.smul_mem _ c⁻¹ h1
  let B' := Basis.mk hli hsp
  have hn : finrank (𝒪 v) Λ = finrank K L := by
    rw [Module.finrank_eq_card_basis B', Fintype.card_fin]
  exact ⟨B.reindex (finCongr hn), B'.reindex (finCongr hn), fun i => by simp [B']⟩

/-- The coordinates of an element of the submodule are in `𝒪`. -/
theorem repr_coe {ι : Type*} [Fintype ι] {Λ : Submodule (𝒪 v) L} (B : Basis ι (𝒪 v) Λ)
    (B' : Basis ι K L) (h : ∀ i, B' i = B i) (y : Λ) (i : ι) :
    B'.repr (y : L) i = (B.repr y i : 𝒪 v) := by
  classical
  have h2 := congrArg (Subtype.val : Λ → L) (B.sum_repr y)
  rw [Submodule.coe_sum] at h2
  have h3 : (y : L) = ∑ j, ((B.repr y j : 𝒪 v) : K) • B' j := by
    rw [← h2]; exact Finset.sum_congr rfl fun j _ => by rw [h j]; rfl
  rw [h3, B'.repr_sum_self]

/-! ### Step 1: integral norm means integral -/

section Norm

variable {ι : Type*} [Fintype ι] (b : Basis ι K L)

/-- The norm is continuous in the coordinates. -/
theorem conv_norm {x : ι → ℕ → K} {y : ι → K} (h : ∀ i, Conv v (x i) (y i)) :
    Conv v (fun n => Algebra.norm K (∑ i, x i n • b i)) (Algebra.norm K (∑ i, y i • b i)) := by
  classical
  simp only [Algebra.norm_eq_matrix_det b, Matrix.det_apply, map_sum, map_smul]
  refine Conv.sum _ fun σ _ => ?_
  have hp : Conv v (fun n => ∏ i, (∑ k, x k n • Algebra.leftMulMatrix b (b k)) (σ i) i)
      (∏ i, (∑ k, y k • Algebra.leftMulMatrix b (b k)) (σ i) i) := by
    refine Conv.prod _ fun i _ => ?_
    simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
    exact Conv.sum _ fun k _ => (h k).mul (conv_const _)
  simp only [Units.smul_def, zsmul_eq_mul]
  exact hp.const_mul _

/-- The value of the norm is bounded on the elements whose smallest coordinate value is `0`. -/
theorem norm_bounded (hv : IsLocalField v) : ∃ c : ℕ, ∀ x : ι → K, (∀ i, 0 ≤ v (x i)) →
    (∃ i, v (x i) = 0) → ¬ ((c : ℤ) : WithTop ℤ) ≤ v (Algebra.norm K (∑ i, x i • b i)) := by
  classical
  by_contra hcon
  push Not at hcon
  choose x hx hx0 hN using hcon
  obtain ⟨φ, hφ, y, hy⟩ := Expansion.exists_subseq_pi hv Finset.univ
    fun i n => (⟨x n i, hx n i⟩ : 𝒪 v)
  have hconv : ∀ i, Conv v (fun n => x (φ n) i) (y i) := fun i => (hy i (Finset.mem_univ i)).2
  have h0 : Algebra.norm K (∑ i, y i • b i) = 0 :=
    (conv_norm b hconv).eq_zero (toInf_of_le fun n =>
      le_trans (WithTop.coe_le_coe.2 (by exact_mod_cast hφ.id_le n)) (hN (φ n)))
  have : FiniteDimensional K L := Module.Finite.of_basis b
  rw [Algebra.norm_eq_zero_iff] at h0
  have hy0 : ∀ i, y i = 0 := fun i => by
    have := congrArg (fun z => b.repr z i) h0
    simpa only [b.repr_sum_self, map_zero, zero_apply] using this
  -- so all coordinates have positive values from some point on
  choose N hN' using fun i => hconv i 1
  let M := Finset.univ.sup N
  obtain ⟨i, hi⟩ := hx0 (φ M)
  have h1 := hN' i M (Finset.le_sup (f := N) (Finset.mem_univ i))
  simp only [hy0 i, zero_sub, v.map_neg, hi] at h1
  exact absurd h1 (not_le.2 (WithTop.coe_lt_coe.2 (by norm_num : (0 : ℤ) < 1)))

/-- If `N x` is integral, the coordinates of `x` have values `≥ -c`, with one number `c`. -/
theorem exists_coord_bound (hv : IsLocalField v) : ∃ c : ℕ, ∀ x : L, 0 ≤ v (Algebra.norm K x) →
    ∀ i, ((-c : ℤ) : WithTop ℤ) ≤ v (b.repr x i) := by
  classical
  obtain ⟨π, hπ⟩ := hv.exists_unif
  obtain ⟨c, hc⟩ := norm_bounded b hv
  have : FiniteDimensional K L := Module.Finite.of_basis b
  refine ⟨c, fun x hx i => ?_⟩
  by_cases hi : b.repr x i = 0
  · simp [hi]
  -- `m` is the smallest value of a coordinate
  obtain ⟨j, hj, hmin⟩ := Finset.exists_min_image (Finset.univ.filter fun i => b.repr x i ≠ 0)
    (fun i => ord v (b.repr x i)) ⟨i, by simpa using hi⟩
  have hj0 : b.repr x j ≠ 0 := (Finset.mem_filter.1 hj).2
  set m := ord v (b.repr x j) with hm
  have hmi : m ≤ ord v (b.repr x i) := hmin i (by simpa using hi)
  rw [le_iff_ord v hi]
  have hval : ∀ k, b.repr x k ≠ 0 → v (π ^ (-m) * b.repr x k) = ((ord v (b.repr x k) - m : ℤ)) := by
    intro k hk
    rw [v.map_mul, hπ.val_zpow, ← coe_ord v hk, ← WithTop.coe_add]; congr 1; ring
  have h1 := hc (fun k => π ^ (-m) * b.repr x k) (fun k => by
    by_cases hk : b.repr x k = 0
    · simp [hk]
    · rw [hval k hk]
      exact WithTop.coe_le_coe.2 (by have := hmin k (by simpa using hk); omega))
    ⟨j, by rw [hval j hj0, ← hm, sub_self]; rfl⟩
  have e : ∑ k, (π ^ (-m) * b.repr x k) • b k = algebraMap K L (π ^ (-m)) * x := by
    simp only [mul_smul]
    rw [← Finset.smul_sum, b.sum_repr, Algebra.smul_def]
  have hx0 : x ≠ 0 := by rintro rfl; simp at hj0
  have hN0 : Algebra.norm K x ≠ 0 := by rwa [Ne, Algebra.norm_eq_zero_iff]
  have hz : (π ^ (-m)) ^ finrank K L ≠ 0 := pow_ne_zero _ (zpow_ne_zero _ hπ.ne_zero)
  rw [e, map_mul, Algebra.norm_algebraMap, le_iff_ord v (mul_ne_zero hz hN0), ord_mul v hz hN0,
    ord_pow v (zpow_ne_zero _ hπ.ne_zero), ord_zpow v hπ.ne_zero, hπ.ord_eq_one] at h1
  have h2 : 0 ≤ ord v (Algebra.norm K x) := (le_iff_ord v hN0).1 hx
  have hn : (1 : ℤ) ≤ finrank K L := by exact_mod_cast (finrank_pos : 0 < finrank K L)
  by_contra hlt
  push Not at hlt
  nlinarith

end Norm

section Integral

variable [FiniteDimensional K L]

/-- The lattice `π^{-c} M`, spanned over `𝒪` by the elements `π^{-c} e i`. -/
theorem exists_lattice (hv : IsLocalField v) : ∃ Λ : Submodule (𝒪 v) L, Λ.FG ∧
    ∀ x : L, 0 ≤ v (Algebra.norm K x) → x ∈ Λ := by
  obtain ⟨π, hπ⟩ := hv.exists_unif
  let b := Module.finBasis K L
  obtain ⟨c, hc⟩ := exists_coord_bound b hv
  refine ⟨Submodule.span (𝒪 v) (Set.range fun i => π ^ (-c : ℤ) • b i),
    Submodule.fg_span (Set.finite_range _), fun x hx => ?_⟩
  rw [← b.sum_repr x]
  refine Submodule.sum_mem _ fun i _ => ?_
  have h := hπ.le_iff.1 (hc x hx i)
  have e : b.repr x i • b i = (⟨_, h⟩ : 𝒪 v) • (π ^ (-c : ℤ) • b i) := by
    rw [smul_def', smul_smul]
    congr 1
    have := zpow_ne_zero c hπ.ne_zero
    simp only [neg_neg, zpow_neg]; field_simp
  rw [e]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)

omit [FiniteDimensional K L] in
theorem fg_of_le (hv : IsLocalField v) {Λ Λ' : Submodule (𝒪 v) L} (h : Λ.FG)
    (hle : Λ' ≤ Λ) : Λ'.FG := by
  have := isPrincipalIdealRing hv
  have := isNoetherian_of_fg_of_noetherian Λ h
  exact (isNoetherian_submodule.1 this) Λ' hle

/-- An element with an integral norm is integral. -/
theorem isIntegral_of_norm (hv : IsLocalField v) {x : L} (hx : 0 ≤ v (Algebra.norm K x)) :
    IsIntegral (𝒪 v) x := by
  obtain ⟨Λ, hΛ, hmem⟩ := exists_lattice (L := L) hv
  refine IsIntegral.of_mem_of_fg (Algebra.adjoin (𝒪 v) {x}) (fg_of_le hv hΛ ?_) x
    (Algebra.subset_adjoin rfl)
  rw [Algebra.adjoin_eq_span, Submodule.span_le]
  intro y hy
  obtain ⟨k, rfl⟩ := Submonoid.mem_closure_singleton.1 hy
  refine hmem _ ?_
  rw [map_pow]
  exact (𝒪 v).pow_mem hx k

/-- An integral element has an integral norm. -/
theorem norm_of_isIntegral (hv : IsLocalField v) {x : L} (hx : IsIntegral (𝒪 v) x) :
    0 ≤ v (Algebra.norm K x) := by
  classical
  let b := Module.finBasis K L
  let M : Submodule (𝒪 v) L := Submodule.span (𝒪 v) (Set.range b)
  let M' : Submodule (𝒪 v) L := Subalgebra.toSubmodule (Algebra.adjoin (𝒪 v) {x}) * M
  have hfg : M'.FG := hx.fg_adjoin_singleton.mul (Submodule.fg_span (Set.finite_range _))
  have hMM' : M ≤ M' := fun y hy => by
    simpa using Submodule.mul_mem_mul 
      ((Subalgebra.mem_toSubmodule _).2 (one_mem (Algebra.adjoin (𝒪 v) {x}))) hy
  have hxM' : ∀ y ∈ M', x * y ∈ M' := fun y hy => by
    induction hy using Submodule.mul_induction_on' with
    | mem_mul_mem a ha c hc =>
      rw [← mul_assoc]
      exact Submodule.mul_mem_mul ((Subalgebra.mem_toSubmodule _).2
        (mul_mem (Algebra.subset_adjoin rfl) ((Subalgebra.mem_toSubmodule _).1 ha))) hc
    | add a _ c _ ha hc => rw [mul_add]; exact M'.add_mem ha hc
  obtain ⟨π, hπ⟩ := hv.exists_unif
  obtain ⟨B, B', hB⟩ := lattice_basis hv M' hfg fun y => by
    choose s hs using fun i => exists_pow_mul_mem hπ (b.repr y i)
    refine ⟨π ^ (∑ i, s i), pow_ne_zero _ hπ.ne_zero, hMM' ?_⟩
    rw [← b.sum_repr y, Finset.smul_sum]
    refine Submodule.sum_mem _ fun i _ => ?_
    have h1 : π ^ (∑ i, s i) * b.repr y i ∈ 𝒪 v := by
      rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i), pow_add, mul_assoc]
      exact (𝒪 v).mul_mem ((𝒪 v).pow_mem hπ.mem_𝒪 _) (hs i)
    rw [smul_smul]
    exact Submodule.smul_mem _ (⟨_, h1⟩ : 𝒪 v) (Submodule.subset_span ⟨i, rfl⟩)
  rw [Algebra.norm_eq_matrix_det B', Matrix.det_apply]
  refine (𝒪 v).sum_mem fun σ _ => ?_
  rw [Units.smul_def]
  refine (𝒪 v).zsmul_mem ((𝒪 v).prod_mem fun i _ => ?_) _
  rw [Algebra.leftMulMatrix_eq_repr_mul, hB i,
    repr_coe B B' hB ⟨x * B i, hxM' _ (B i).2⟩]
  exact (B.repr _ _).2

/-- **Integral norm means integral** (step 1). -/
theorem isIntegral_iff_norm (hv : IsLocalField v) {x : L} :
    IsIntegral (𝒪 v) x ↔ 0 ≤ v (Algebra.norm K x) :=
  ⟨norm_of_isIntegral hv, isIntegral_of_norm hv⟩

/-- **The integral closure is free of rank `n`** (step 2), and a basis of it is a basis of `L`. -/
theorem integralClosure_basis (hv : IsLocalField v) :
    ∃ (B : Basis (Fin (finrank K L)) (𝒪 v) (Subalgebra.toSubmodule (integralClosure (𝒪 v) L)))
      (B' : Basis (Fin (finrank K L)) K L), ∀ i, B' i = B i := by
  obtain ⟨Λ, hΛ, hmem⟩ := exists_lattice (L := L) hv
  obtain ⟨π, hπ⟩ := hv.exists_unif
  refine lattice_basis hv _ (fg_of_le hv hΛ fun x hx =>
    hmem x (norm_of_isIntegral hv hx)) fun x => ?_
  obtain ⟨s, hs⟩ := exists_pow_mul_mem hπ (Algebra.norm K x)
  refine ⟨π ^ s, pow_ne_zero _ hπ.ne_zero, isIntegral_of_norm hv ?_⟩
  have hn : s ≤ s * finrank K L := Nat.le_mul_of_pos_right _ finrank_pos
  rw [Algebra.smul_def, map_mul, Algebra.norm_algebraMap, ← pow_mul,
    ← Nat.sub_add_cancel hn, pow_add, mul_assoc]
  exact (𝒪 v).mul_mem ((𝒪 v).pow_mem hπ.mem_𝒪 _) hs

end Integral

end Arche.Lessons.LocalFields.ExtensionNorm
