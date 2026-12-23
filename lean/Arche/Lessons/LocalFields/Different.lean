import Arche.Lessons.LocalFields.Monogenic
import Arche.Lessons.LocalFields.RamificationGroups
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.RingTheory.Trace.Basic

/-!
# The different

Certificate for `nt.local-fields.different.proof`. `IsDiffExp vK vL d` says that the integer `d` has
the property that defines the exponent of the different. Mathlib's `differentIdeal` is not used.
-/

namespace Arche.Lessons.LocalFields.Different

open Arche.Lessons.LocalFields.Basic Arche.Lessons.LocalFields.Extension
  Arche.Lessons.LocalFields.Unramified Arche.Lessons.LocalFields.UnramifiedPart
  Arche.Lessons.LocalFields.RamificationGroups Module Polynomial IntermediateField

variable {K : Type*} [Field K] {v : AddValuation K (WithTop ℤ)}
variable {L : Type*} [Field L] [Algebra K L]

/-- The integer `d` satisfies `Tr(y x) ∈ 𝒪_K` for all `x ∈ 𝒪_L` if and only if `v_L(y) ≥ -d`. -/
def IsDiffExp (vK : AddValuation K (WithTop ℤ)) (vL : AddValuation L (WithTop ℤ)) (d : ℤ) : Prop :=
  ∀ y : L, (∀ x ∈ 𝒪 vL, Algebra.trace K L (y * x) ∈ 𝒪 vK) ↔ ((-d : ℤ) : WithTop ℤ) ≤ vL y

theorem IsDiffExp.unique {vK : AddValuation K (WithTop ℤ)} {vL : AddValuation L (WithTop ℤ)}
    (h1 : ∃ x, vL x = ((1 : ℤ) : WithTop ℤ)) {d d' : ℤ} (h : IsDiffExp vK vL d)
    (h' : IsDiffExp vK vL d') : d = d' := by
  obtain ⟨π, hπ⟩ := h1
  have hπ' : IsUnif vL π := hπ
  have key : ∀ {a b : ℤ}, IsDiffExp vK vL a → IsDiffExp vK vL b → a ≤ b := fun {a b} ha hb => by
    have h2 := (hb (π ^ (-a))).1 ((ha (π ^ (-a))).2 (hπ'.val_zpow _).ge)
    rw [hπ'.val_zpow] at h2
    have := WithTop.coe_le_coe.1 h2
    omega
  exact le_antisymm (key h h') (key h' h)

/-! ### Step 1: Euler's formula -/

/-- If a monic polynomial `g` has as many different roots `r i` as its degree says, then
`g'(r i)` is the product of the differences `r i - r j`. -/
theorem derivative_eq_prod {E ι : Type*} [Field E] [Fintype ι] [DecidableEq ι] {g : E[X]}
    (hg : g.Monic) (r : ι → E) (hr : Function.Injective r) (hroot : ∀ i, g.eval (r i) = 0)
    (hcard : Fintype.card ι = g.natDegree) (i : ι) :
    (derivative g).eval (r i) = ∏ j ∈ Finset.univ.erase i, (r i - r j) := by
  have h1 : g = Lagrange.nodal Finset.univ r := by
    have hm : (Lagrange.nodal Finset.univ r).Monic := monic_prod_of_monic _ _ fun j _ => monic_X_sub_C _
    have hd : (Lagrange.nodal Finset.univ r).natDegree = g.natDegree := by
      rw [Lagrange.natDegree_nodal, Finset.card_univ, hcard]
    refine eq_of_degree_sub_lt_of_eval_index_eq Finset.univ hr.injOn ?_ fun j hj => ?_
    · rw [Finset.card_univ, hcard, ← degree_eq_natDegree hg.ne_zero]
      refine degree_sub_lt_left ?_ hg.ne_zero (by rw [hg.leadingCoeff, hm.leadingCoeff])
      rw [degree_eq_natDegree hg.ne_zero, degree_eq_natDegree hm.ne_zero, hd]
    · rw [hroot, Lagrange.eval_nodal_at_node hj]
  rw [h1, Lagrange.eval_nodal_derivative_eval_node_eq (Finset.mem_univ i), Lagrange.eval_nodal]

variable [FiniteDimensional K L]

theorem natDegree_eq {α : L} (hα : K⟮α⟯ = ⊤) : (minpoly K α).natDegree = finrank K L := by
  rw [← adjoin.finrank (Algebra.IsIntegral.isIntegral α), hα, finrank_top']

omit [FiniteDimensional K L] in
theorem hom_ext {E : Type*} [Field E] [Algebra K E] {α : L} (hα : K⟮α⟯ = ⊤) {σ τ : L →ₐ[K] E}
    (h : σ α = τ α) : σ = τ := by
  refine AlgHom.ext fun x => ?_
  have hx : x ∈ K⟮α⟯ := hα ▸ mem_top
  induction hx using adjoin_induction with
  | mem x hx => rw [Set.mem_singleton_iff.1 hx, h]
  | algebraMap c => rw [σ.commutes, τ.commutes]
  | add x y _ _ hx hy => rw [map_add, map_add, hx, hy]
  | inv x _ hx => rw [map_inv₀, map_inv₀, hx]
  | mul x y _ _ hx hy => rw [map_mul, map_mul, hx, hy]

/-- **Euler's formula**: `Tr(α^i / g'(α))` is `0` for `i ≤ n - 2` and `1` for `i = n - 1`. -/
theorem euler [Algebra.IsSeparable K L] {α : L} (hα : K⟮α⟯ = ⊤) {i : ℕ} (hi : i < finrank K L) :
    Algebra.trace K L (α ^ i / aeval α (derivative (minpoly K α))) =
      if i = finrank K L - 1 then 1 else 0 := by
  classical
  let E := AlgebraicClosure L
  let g := (minpoly K α).map (algebraMap K E)
  have hint : IsIntegral K α := Algebra.IsIntegral.isIntegral α
  -- the conjugates `σ α`, one for each embedding `σ`; they are different
  let r : (L →ₐ[K] E) → E := fun σ => σ α
  have hr : Function.Injective r := fun σ τ h => hom_ext hα h
  have hcard : Fintype.card (L →ₐ[K] E) = finrank K L := AlgHom.card K L E
  have hder : ∀ σ : L →ₐ[K] E, σ (aeval α (derivative (minpoly K α))) =
      ∏ τ ∈ Finset.univ.erase σ, (r σ - r τ) := fun σ => by
    rw [← derivative_eq_prod (g := g) ((minpoly.monic hint).map _) r hr (fun τ => ?_) ?_ σ,
      derivative_map, eval_map_algebraMap, aeval_algHom_apply]
    · rw [(minpoly.monic hint).natDegree_map, natDegree_eq hα, hcard]
    · rw [eval_map_algebraMap, aeval_algHom_apply, minpoly.aeval, map_zero]
  apply (algebraMap K E).injective
  rw [trace_eq_sum_embeddings]
  -- comparison of the coefficients of `X^(n-1)`
  have h1 := Lagrange.coeff_eq_sum (s := Finset.univ) (v := r) (P := (X ^ i : E[X])) hr.injOn
    (by rw [degree_X_pow, Finset.card_univ, hcard]; exact_mod_cast hi)
  rw [Finset.card_univ, hcard, coeff_X_pow] at h1
  rw [apply_ite (algebraMap K E), map_one, map_zero]
  refine Eq.trans ?_ (h1.symm.trans (ite_congr (propext eq_comm) (fun _ => rfl) fun _ => rfl))
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [map_div₀, hder, map_pow, eval_pow, eval_X]

/-! ### Step 2: the number `d` -/

/-- If `𝒪_L = 𝒪_K[α]`, then `L = K(α)`. -/
theorem adjoin_eq_top (hv : IsLocalField v) {α : 𝒪 (extVal L hv)}
    (hgen : Algebra.adjoin (𝒪 v) {α} = ⊤) : K⟮(α : L)⟯ = ⊤ := by
  have key : ∀ x : 𝒪 (extVal L hv), (x : L) ∈ K⟮(α : L)⟯ := fun x => by
    have hx : x ∈ Algebra.adjoin (𝒪 v) {α} := hgen ▸ Algebra.mem_top
    induction hx using Algebra.adjoin_induction with
    | mem x hx => rw [Set.mem_singleton_iff.1 hx]; exact mem_adjoin_simple_self K _
    | algebraMap c => exact K⟮(α : L)⟯.algebraMap_mem (c : K)
    | add x y _ _ hx hy => exact add_mem hx hy
    | mul x y _ _ hx hy => exact mul_mem hx hy
  refine eq_top_iff.2 fun x _ => ?_
  rcases ExtensionNorm.mem_or_inv_mem (extVal L hv) x with h | h
  · exact key ⟨x, h⟩
  · rw [← inv_inv x]; exact inv_mem (key ⟨_, h⟩)

/-- A matrix `(t (i + j))` with `t m = 0` for `m < n - 1` and `t (n - 1) = 1` has the determinant
`±1`. -/
theorem isUnit_det {R : Type*} [CommRing R] {n : ℕ} (t : ℕ → R) (h0 : ∀ m, m < n - 1 → t m = 0)
    (h1 : t (n - 1) = 1) : IsUnit (Matrix.of fun i j : Fin n => t (i + j)).det := by
  set T : Matrix (Fin n) (Fin n) R := Matrix.of fun i j => t (i + j)
  have h2 : (T.submatrix id Fin.revPerm).det = 1 := by
    rw [Matrix.det_of_isLowerTriangular]
    · refine Finset.prod_eq_one fun i _ => ?_
      change t (i + (Fin.rev i : Fin n)) = 1
      rw [← h1]; congr 1; rw [Fin.val_rev]; omega
    · intro i j hij
      have hij' : (i : ℕ) < j := hij
      refine h0 _ ?_
      change (i : ℕ) + (Fin.rev j : Fin n) < n - 1
      rw [Fin.val_rev]; omega
  rw [Matrix.det_permute'] at h2
  exact IsUnit.of_mul_eq_one_right _ h2

omit [FiniteDimensional K L] in
theorem derivative_ne_zero [Algebra.IsSeparable K L] (α : L) :
    aeval α (derivative (minpoly K α)) ≠ 0 :=
  (Algebra.IsSeparable.isSeparable K α).aeval_derivative_ne_zero (minpoly.aeval K α)

/-- **Step 2**: if `𝒪_L = 𝒪_K[α]`, then `d = v_L(g'(α))`. -/
theorem isDiffExp_generator [Algebra.IsSeparable K L] (hv : IsLocalField v) {α : 𝒪 (extVal L hv)}
    (hgen : Algebra.adjoin (𝒪 v) {α} = ⊤) :
    IsDiffExp v (extVal L hv)
      (ord (extVal L hv) (aeval (α : L) (derivative (minpoly K (α : L))))) := by
  classical
  have htop := adjoin_eq_top hv hgen
  have hn := natDegree_eq htop
  set δ : L := aeval (α : L) (derivative (minpoly K (α : L))) with hδ
  have hδ0 : δ ≠ 0 := derivative_ne_zero (α : L)
  -- every integer is a combination of `1, …, α^(n-1)` with integral coefficients
  have hcomb : ∀ x : 𝒪 (extVal L hv), ∃ c : Fin (finrank K L) → 𝒪 v,
      (x : L) = ∑ i, (c i : K) • (α : L) ^ (i : ℕ) := fun x => by
    obtain ⟨c, hc⟩ := exists_coeffs hv α (hgen ▸ Algebra.mem_top : x ∈ _)
    refine ⟨fun i => c i, ?_⟩
    rw [hn, Finset.sum_range] at hc
    rw [congrArg (Subtype.val : 𝒪 (extVal L hv) → L) hc, AddSubmonoidClass.coe_finsetSum]
    exact Finset.sum_congr rfl fun i _ => coe_smul_int hv _ _
  -- the numbers `t_m`
  let t : ℕ → K := fun m => Algebra.trace K L ((α : L) ^ m / δ)
  have ht : ∀ m, t m ∈ 𝒪 v := fun m => by
    obtain ⟨c, hc⟩ := hcomb (α ^ m)
    have h1 : t m = ∑ i : Fin (finrank K L), (c i : K) * t i := by
      change Algebra.trace K L _ = _
      rw [← Subring.coe_pow, hc, Finset.sum_div, map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [smul_div_assoc, map_smul, smul_eq_mul]
    rw [h1]
    refine (𝒪 v).sum_mem fun i _ => (𝒪 v).mul_mem (c i).2 ?_
    change Algebra.trace K L _ ∈ _
    rw [hδ, euler htop i.2]
    split_ifs
    · exact (𝒪 v).one_mem
    · exact (𝒪 v).zero_mem
  let T : Matrix (Fin (finrank K L)) (Fin (finrank K L)) (𝒪 v) :=
    Matrix.of fun i j => (⟨t (i + j), ht _⟩ : 𝒪 v)
  have hpos : 0 < finrank K L := finrank_pos
  have hT : IsUnit T.det := by
    refine isUnit_det (fun m => (⟨t m, ht m⟩ : 𝒪 v)) (fun m hm => Subtype.ext ?_) (Subtype.ext ?_)
    · change Algebra.trace K L _ = 0
      rw [hδ, euler htop (by omega), ite_eq_right (by omega)]
    · change Algebra.trace K L _ = 1
      rw [hδ, euler htop (by omega), ite_eq_left rfl]
  -- the powers are a basis of `L` over `K`
  have hli : LinearIndependent K fun i : Fin (finrank K L) => (α : L) ^ (i : ℕ) := by
    have := linearIndependent_pow (K := K) (α : L)
    rwa [hn] at this
  have : Nonempty (Fin (finrank K L)) := ⟨⟨0, hpos⟩⟩
  let B := basisOfLinearIndependentOfCardEqFinrank hli (by simp)
  have hB : ∀ i, B i = (α : L) ^ (i : ℕ) := fun i => by simp [B]
  intro y
  -- `y = (1/δ) ∑ c_i α^i`
  let c : Fin (finrank K L) → K := fun i => B.repr (y * δ) i
  have hy : y * δ = ∑ i, c i • (α : L) ^ (i : ℕ) := by
    simpa only [hB] using (B.sum_repr (y * δ)).symm
  have htr : ∀ j : Fin (finrank K L), Algebra.trace K L (y * (α : L) ^ (j : ℕ)) =
      ∑ i, c i * t (i + j) := fun j => by
    have h1 : y * (α : L) ^ (j : ℕ) = ∑ i, c i • ((α : L) ^ ((i : ℕ) + j) / δ) := by
      have h2 : y = (∑ i, c i • (α : L) ^ (i : ℕ)) / δ := by rw [← hy]; field_simp
      rw [h2, Finset.sum_div, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Algebra.smul_def, Algebra.smul_def, pow_add]; ring
    rw [h1, map_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [map_smul, smul_eq_mul]
  have h1 : (∀ x ∈ 𝒪 (extVal L hv), Algebra.trace K L (y * x) ∈ 𝒪 v) ↔ ∀ i, c i ∈ 𝒪 v := by
    constructor
    · intro h
      -- the traces `s_j`, and `c = s T⁻¹`
      have hs : ∀ j : Fin (finrank K L), Algebra.trace K L (y * (α : L) ^ (j : ℕ)) ∈ 𝒪 v :=
        fun j => h _ (pow_mem α.2 _)
      let s : Fin (finrank K L) → 𝒪 v := fun j => ⟨_, hs j⟩
      let φ : 𝒪 v →+* K := (𝒪 v).subtype
      have h2 : Matrix.vecMul c (T.map φ) = φ ∘ s := by
        funext j; exact (htr j).symm
      have h3 : T.map φ * (T⁻¹).map φ = 1 := by
        rw [← Matrix.map_mul, Matrix.mul_nonsing_inv _ hT, Matrix.map_one _ (map_zero φ) (map_one φ)]
      have h4 : c = φ ∘ Matrix.vecMul s T⁻¹ := by
        rw [← Matrix.vecMul_one c, ← h3, ← Matrix.vecMul_vecMul, h2]
        funext j
        exact (RingHom.map_vecMul φ T⁻¹ s j).symm
      intro i
      rw [h4]; exact (Matrix.vecMul s T⁻¹ i).2
    · intro h x hx
      obtain ⟨b, hb⟩ := hcomb ⟨x, hx⟩
      change x = _ at hb
      rw [hb, Finset.mul_sum, map_sum]
      refine (𝒪 v).sum_mem fun j _ => ?_
      rw [mul_smul_comm, map_smul, smul_eq_mul, htr]
      exact (𝒪 v).mul_mem (b j).2 ((𝒪 v).sum_mem fun i _ => (𝒪 v).mul_mem (h i) (ht _))
  have h2 : (∀ i, c i ∈ 𝒪 v) ↔ y * δ ∈ 𝒪 (extVal L hv) := by
    constructor
    · intro h
      rw [hy]
      refine (𝒪 _).sum_mem fun i _ => ?_
      rw [Algebra.smul_def]
      exact (𝒪 _).mul_mem (algebraMap_mem hv (h i)) (pow_mem α.2 _)
    · intro h i
      obtain ⟨b, hb⟩ := hcomb ⟨_, h⟩
      change y * δ = _ at hb
      have h3 : c i = b i := by
        change B.repr (y * δ) i = _
        simp only [← hB] at hb
        rw [hb, B.repr_sum_self]
      rw [h3]; exact (b i).2
  rw [h1, h2, mem_𝒪]
  by_cases hy0 : y = 0
  · rw [hy0, zero_mul, AddValuation.map_zero]; exact iff_of_true le_top le_top
  · rw [← WithTop.coe_zero, le_iff_ord _ (mul_ne_zero hy0 hδ0), ord_mul _ hy0 hδ0,
      le_iff_ord _ hy0]
    omega

theorem ord_derivative_nonneg [Algebra.IsSeparable K L] (hv : IsLocalField v)
    (α : 𝒪 (extVal L hv)) :
    aeval (α : L) (derivative (minpoly K (α : L))) =
      ((aeval α (derivative (minpoly (𝒪 v) α)) : 𝒪 (extVal L hv)) : L) ∧
    0 ≤ ord (extVal L hv) (aeval (α : L) (derivative (minpoly K (α : L)))) := by
  have h1 : aeval (α : L) (derivative (minpoly K (α : L))) =
      ((aeval α (derivative (minpoly (𝒪 v) α)) : 𝒪 (extVal L hv)) : L) := by
    rw [minpoly_map hv, derivative_map, aeval_map_algebraMap]
    exact aeval_algebraMap_apply L α _
  refine ⟨h1, (le_iff_ord _ (m := 0) (derivative_ne_zero (α : L))).1 ?_⟩
  rw [h1]
  exact (aeval α (derivative (minpoly (𝒪 v) α)) : 𝒪 (extVal L hv)).2

/-! ### Step 3: the unramified part -/

/-- If `𝒪_L = 𝒪_K[α]`, the class of `α` generates `k_L`. -/
theorem red_generates (hv : IsLocalField v) {α : 𝒪 (extVal L hv)}
    (hgen : Algebra.adjoin (𝒪 v) {α} = ⊤) :
    Algebra.adjoin (Res v) {red (extVal L hv) α} = ⊤ := by
  refine eq_top_iff.2 fun c _ => ?_
  obtain ⟨x, rfl⟩ := red_surjective _ c
  have hx : x ∈ Algebra.adjoin (𝒪 v) {α} := hgen ▸ Algebra.mem_top
  induction hx using Algebra.adjoin_induction with
  | mem x hx => rw [Set.mem_singleton_iff.1 hx]; exact Algebra.subset_adjoin rfl
  | algebraMap c => exact Subalgebra.algebraMap_mem _ (red v c)
  | add x y _ _ hx hy => rw [map_add]; exact add_mem (hx trivial) (hy trivial)
  | mul x y _ _ hx hy => rw [map_mul]; exact mul_mem (hx trivial) (hy trivial)

/-- An unramified extension has `d = 0`. -/
theorem isDiffExp_unramified [Algebra.IsSeparable K L] (hv : IsLocalField v)
    (h : IsUnramified L hv) : IsDiffExp v (extVal L hv) 0 := by
  obtain ⟨α, hα⟩ := Monogenic.exists_generator L hv
  have h1 := derivative_unit hv α (red_generates hv hα)
    (by rw [natDegree_eq (adjoin_eq_top hv hα), resDeg_of_isUnramified hv L h])
  have h2 := isDiffExp_generator hv hα
  rwa [(ord_derivative_nonneg hv α).1, ord_eq _ (m := 0) ((not_mem_𝔭 _).1 h1)] at h2

omit [FiniteDimensional K L] in
/-- `d(L/K) = d(L/K')` if `d(K'/K) = 0`. -/
theorem isDiffExp_tower {F : Type*} [Field F] [Algebra K F] [Algebra F L] [IsScalarTower K F L]
    [FiniteDimensional K F] [FiniteDimensional F L]
    {vK : AddValuation K (WithTop ℤ)} {vF : AddValuation F (WithTop ℤ)}
    {vL : AddValuation L (WithTop ℤ)} (hFL : ∀ x ∈ 𝒪 vF, algebraMap F L x ∈ 𝒪 vL) {d : ℤ}
    (h0 : IsDiffExp vK vF 0) (hd : IsDiffExp vF vL d) : IsDiffExp vK vL d := by
  intro y
  rw [← hd y]
  have h0' : ∀ a : F, (∀ c ∈ 𝒪 vF, Algebra.trace K F (a * c) ∈ 𝒪 vK) ↔ a ∈ 𝒪 vF := fun a => by
    rw [h0 a, neg_zero]; exact Iff.rfl
  constructor
  · intro h x hx
    refine (h0' _).1 fun c hc => ?_
    have h1 := h (x * algebraMap F L c) ((𝒪 vL).mul_mem hx (hFL c hc))
    rw [← Algebra.trace_trace (S := F)] at h1
    convert h1 using 2
    rw [← mul_assoc, mul_comm (y * x), ← Algebra.smul_def, map_smul, smul_eq_mul, mul_comm]
  · intro h x hx
    have h1 := (h0' _).2 (h x hx) 1 (𝒪 vF).one_mem
    rwa [mul_one, Algebra.trace_trace] at h1

/-! ### Step 4: the bound by `e` -/

theorem natCast_nonneg (v : AddValuation K (WithTop ℤ)) (m : ℕ) : 0 ≤ v (m : K) := (m : 𝒪 v).2

/-- For `m ∈ ℕ` the value of `m` is positive if and only if `p` divides `m`. -/
theorem natCast_pos_iff (v : AddValuation K (WithTop ℤ)) (m : ℕ) :
    0 < v (m : K) ↔ resChar v ∣ m := by
  have h1 := mem_𝔭_iff_pos v (x := (m : 𝒪 v))
  rw [← red_eq_zero, map_natCast, ringChar.spec] at h1
  exact h1.symm

/-- The value of `g'(π)` for a uniformiser `π` of a totally ramified extension of degree `n`. -/
theorem ord_derivative_totally [Algebra.IsSeparable K L] (hv : IsLocalField v)
    (hf : IsTotallyRamified L hv) {π : L} (hπ : IsUnif (extVal L hv) π) :
    (extVal L hv ((finrank K L : ℕ) : L) = 0 →
      ord (extVal L hv) (aeval π (derivative (minpoly K π))) = finrank K L - 1) ∧
    (0 < extVal L hv ((finrank K L : ℕ) : L) →
      (finrank K L : ℤ) ≤ ord (extVal L hv) (aeval π (derivative (minpoly K π)))) := by
  have hE := Totally.isEisenstein_minpoly hv hf hπ
  have hdeg := Totally.natDegree_minpoly hv hf hπ
  have hn : 0 < finrank K L := finrank_pos
  set n := finrank K L with hnn
  have hδ0 := derivative_ne_zero (K := K) π
  -- `g'(π) = n π^(n-1) + ∑ i a_i π^(i-1)`
  have h1 : aeval π (derivative (minpoly K π)) = (n : L) * π ^ (n - 1) +
      ∑ i ∈ Finset.range n, algebraMap K L ((minpoly K π).coeff i) * ((i : L) * π ^ (i - 1)) := by
    conv_lhs => rw [hE.monic.as_sum, hdeg]
    simp [derivative_X_pow]
  have h2 : ((n : ℤ) : WithTop ℤ) ≤ extVal L hv
      (∑ i ∈ Finset.range n, algebraMap K L ((minpoly K π).coeff i) * ((i : L) * π ^ (i - 1))) := by
    refine AddValuation.map_le_sum _ fun i hi => ?_
    rcases Nat.eq_zero_or_pos i with rfl | hi0
    · rw [Nat.cast_zero, zero_mul, mul_zero, AddValuation.map_zero]; exact le_top
    · have h3 : ((n : ℤ) : WithTop ℤ) ≤
          extVal L hv (algebraMap K L ((minpoly K π).coeff i)) := by
        rw [val_algebraMap hv, Totally.ramIdx_eq hv hf]
        refine le_trans (le_of_eq ?_)
          (nsmul_le_nsmul_right (hE.coeff_mem i (hdeg.symm ▸ Finset.mem_range.1 hi)) _)
        rw [← WithTop.coe_nsmul, nsmul_eq_mul, mul_one]
      have h4 := coe_add_le (extVal L hv) (m := 0) (natCast_nonneg _ i) (hπ.val_pow (i - 1)).ge
      have h5 := coe_add_le (extVal L hv) h3 h4
      exact le_trans (WithTop.coe_le_coe.2 (by omega)) h5
  constructor
  · intro h
    refine ord_eq _ ?_
    have h3 : extVal L hv ((n : L) * π ^ (n - 1)) = ((n - 1 : ℤ) : WithTop ℤ) := by
      rw [AddValuation.map_mul, h, zero_add, hπ.val_pow]
      exact congrArg _ (by omega)
    rw [h1, map_add_of_lt, h3]
    rw [h3]
    exact lt_of_lt_of_le (WithTop.coe_lt_coe.2 (by omega)) h2
  · intro h
    refine (le_iff_ord _ hδ0).1 ?_
    rw [h1]
    refine (extVal L hv).map_le_add ?_ h2
    exact le_trans (WithTop.coe_le_coe.2 (by omega))
      (coe_add_le (extVal L hv) (one_le_of_pos h) (hπ.val_pow (n - 1)).ge)

/-- For a totally ramified extension `d = v_L(g'(π))`. -/
theorem isDiffExp_uniformiser [Algebra.IsSeparable K L] (hv : IsLocalField v)
    (hf : IsTotallyRamified L hv) {π : L} (hπ : IsUnif (extVal L hv) π) :
    IsDiffExp v (extVal L hv) (ord (extVal L hv) (aeval π (derivative (minpoly K π)))) :=
  isDiffExp_generator hv (α := ⟨π, hπ.mem_𝒪⟩) (Totally.adjoin_int_eq_top hv hf hπ)

/-- **Step 4** with a field `F` between `K` and `L` such that `F / K` is unramified and `L / F` is
totally ramified. -/
theorem exists_bound_over [Algebra.IsSeparable K L] (hv : IsLocalField v) (F : Type*) [Field F]
    [Algebra K F] [Algebra F L] [IsScalarTower K F L] [FiniteDimensional K F]
    [FiniteDimensional F L] (hF : IsUnramified F hv)
    (hf : IsTotallyRamified L (isLocalField_ext (L := F) hv)) (hn : finrank F L = ramIdx L hv) :
    ∃ d : ℤ, IsDiffExp v (extVal L hv) d ∧ (¬ resChar v ∣ ramIdx L hv → d = ramIdx L hv - 1) ∧
      (resChar v ∣ ramIdx L hv → (ramIdx L hv : ℤ) ≤ d) := by
  have : Algebra.IsSeparable K F := Algebra.isSeparable_tower_bot_of_isSeparable K F L
  have : Algebra.IsSeparable F L := Algebra.isSeparable_tower_top_of_isSeparable K F L
  have hval := extVal_tower F L hv
  obtain ⟨π, hπ⟩ := exists_unif_ext (L := L) (isLocalField_ext (L := F) hv)
  have h1 := isDiffExp_uniformiser _ hf hπ
  obtain ⟨h2, h3⟩ := ord_derivative_totally _ hf hπ
  have h4 : 0 < extVal L hv ((ramIdx L hv : ℕ) : L) ↔ resChar v ∣ ramIdx L hv := by
    rw [← natCast_pos_iff v, ← val_algebraMap_pos (L := L) hv, map_natCast (algebraMap K L)]
  rw [hval, hn] at h2 h3
  rw [hval] at h1
  refine ⟨_, isDiffExp_tower (fun x hx => ?_) (isDiffExp_unramified hv hF) h1, fun h => h2 ?_,
    fun h => h3 (h4.2 h)⟩
  · have := algebraMap_mem (L := L) (isLocalField_ext (L := F) hv) hx
    rwa [hval] at this
  · refine le_antisymm (not_lt.1 fun h5 => h (h4.1 h5)) ?_
    exact natCast_nonneg _ _

/-- **Step 4** for an arbitrary extension: `d` is computed over `K'`. -/
theorem exists_bound [Algebra.IsSeparable K L] (hv : IsLocalField v) :
    ∃ d : ℤ, IsDiffExp v (extVal L hv) d ∧ (¬ resChar v ∣ ramIdx L hv → d = ramIdx L hv - 1) ∧
      (resChar v ∣ ramIdx L hv → (ramIdx L hv : ℤ) ≤ d) :=
  exists_bound_over hv (unramExt L v (resDeg L hv)) (unramExt_spec hv dvd_rfl).2.2.1
    (totally_part hv).1 (totally_part hv).2.1

/-! ### Step 5: the ramification groups -/

/-- **Step 5**: `v_L(g'(α)) = ∑ (|G_i| - 1)`, a sum over `i < N` with `G_i = 1` for `i ≥ N`. -/
theorem ord_derivative_galois [IsGalois K L] (hv : IsLocalField v) {α : 𝒪 (extVal L hv)}
    (hgen : Algebra.adjoin (𝒪 v) {α} = ⊤) {N : ℕ} (hN : ∀ i : ℤ, N ≤ i → ramGroup L hv i = ⊥) :
    ord (extVal L hv) (aeval (α : L) (derivative (minpoly K (α : L)))) =
      ∑ i ∈ Finset.range N, ((Nat.card (ramGroup L hv i) : ℤ) - 1) := by
  classical
  have := Fintype.ofFinite (L ≃ₐ[K] L)
  have htop := adjoin_eq_top hv hgen
  have hint : IsIntegral K (α : L) := Algebra.IsIntegral.isIntegral _
  let r : (L ≃ₐ[K] L) → L := fun σ => σ α
  have hr : Function.Injective r := fun σ τ h => AlgEquiv.coe_toAlgHom_injective (hom_ext htop h)
  -- `g'(α) = ∏ (α - σ α)`
  have h1 : aeval (α : L) (derivative (minpoly K (α : L))) =
      ∏ σ ∈ Finset.univ.erase (1 : L ≃ₐ[K] L), ((α : L) - σ α) := by
    have := derivative_eq_prod (g := (minpoly K (α : L)).map (algebraMap K L))
      ((minpoly.monic hint).map _) r hr (fun σ => ?_) ?_ 1
    · rw [derivative_map, eval_map_algebraMap] at this
      exact this
    · rw [eval_map_algebraMap]
      change aeval ((σ : L →ₐ[K] L) (α : L)) _ = 0
      rw [aeval_algHom_apply, minpoly.aeval, map_zero]
    · rw [(minpoly.monic hint).natDegree_map, natDegree_eq htop, ← Nat.card_eq_fintype_card,
        IsGalois.card_aut_eq_finrank]
  have hne : ∀ σ ∈ Finset.univ.erase (1 : L ≃ₐ[K] L), (α : L) - σ α ≠ 0 := fun σ hσ h =>
    Finset.ne_of_mem_erase hσ (hr (sub_eq_zero.1 h).symm)
  have h2 : ord (extVal L hv) (∏ σ ∈ Finset.univ.erase (1 : L ≃ₐ[K] L), ((α : L) - σ α)) =
      ∑ σ ∈ Finset.univ.erase (1 : L ≃ₐ[K] L), ord (extVal L hv) ((α : L) - σ α) := by
    have : ∀ s ⊆ Finset.univ.erase (1 : L ≃ₐ[K] L),
        ord (extVal L hv) (∏ σ ∈ s, ((α : L) - σ α)) =
          ∑ σ ∈ s, ord (extVal L hv) ((α : L) - σ α) := by
      intro s
      induction s using Finset.induction_on with
      | empty => intro _; simp
      | insert a s ha ih =>
        intro hs
        have hs' := (Finset.subset_insert a s).trans hs
        rw [Finset.prod_insert ha, Finset.sum_insert ha, ord_mul _ (hne a (hs (by simp)))
          (Finset.prod_ne_zero_iff.2 fun σ hσ => hne σ (hs' hσ)), ih hs']
    exact this _ subset_rfl
  -- the value `v(α - σ α)` is the number of all `i ≥ 0` with `σ ∈ G_i`
  have h3 : ∀ σ ∈ Finset.univ.erase (1 : L ≃ₐ[K] L), ord (extVal L hv) ((α : L) - σ α) =
      ∑ i ∈ Finset.range N, if σ ∈ ramGroup L hv i then (1 : ℤ) else 0 := fun σ hσ => by
    have h4 : ∀ i : ℕ, σ ∈ ramGroup L hv i ↔ (i : ℤ) + 1 ≤ ord (extVal L hv) ((α : L) - σ α) :=
      fun i => by
        rw [mem_ramGroup_generator hv α.2 hgen, (extVal L hv).map_sub_swap, le_iff_ord _ (hne σ hσ)]
    have h5 : 0 ≤ ord (extVal L hv) ((α : L) - σ α) :=
      (le_iff_ord _ (m := 0) (hne σ hσ)).1 ((𝒪 _).sub_mem α.2 (algEquiv_mem hv σ α.2))
    obtain ⟨m, hm⟩ := Int.eq_ofNat_of_zero_le h5
    have h6 : m ≤ N := by
      by_contra h7
      have h8 := (h4 N).2 (by omega)
      rw [hN _ le_rfl, Subgroup.mem_bot] at h8
      exact Finset.ne_of_mem_erase hσ h8
    simp only [h4, hm]
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, mul_one]
    have h9 : (Finset.range N).filter (fun i : ℕ => (i : ℤ) + 1 ≤ (m : ℕ)) = Finset.range m := by
      ext i; simp only [Finset.mem_filter, Finset.mem_range]; omega
    rw [h9, Finset.card_range]
  rw [h1, h2, Finset.sum_congr rfl h3, Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  -- `|G_i| - 1` elements `σ ≠ 1`
  have h4 : ∑ σ : L ≃ₐ[K] L, (if σ ∈ ramGroup L hv i then (1 : ℤ) else 0) =
      Nat.card (ramGroup L hv i) := by
    rw [Finset.sum_boole, Nat.card_eq_fintype_card, Fintype.card_subtype]
  rw [← h4, ← Finset.add_sum_erase _ _ (Finset.mem_univ (1 : L ≃ₐ[K] L)),
    ite_eq_left (one_mem _)]
  ring

/-! ### The statement -/

/-- The sum over all `i < N`, where `G_i = 1` for `i ≥ N`. -/
theorem isDiffExp_galois [IsGalois K L] (hv : IsLocalField v) {N : ℕ}
    (hN : ∀ i : ℤ, N ≤ i → ramGroup L hv i = ⊥) :
    IsDiffExp v (extVal L hv) (∑ i ∈ Finset.range N, ((Nat.card (ramGroup L hv i) : ℤ) - 1)) := by
  obtain ⟨α, hα⟩ := Monogenic.exists_generator L hv
  rw [← ord_derivative_galois hv hα hN]
  exact isDiffExp_generator hv hα

/-- **The different** (`nt.local-fields.different.proof`): existence and uniqueness of `d`, and the
parts (a), (b) and (c). The sum in (c) is over all `i ≥ 0`; almost all of its terms are `0`. -/
theorem different (hv : IsLocalField v) (L : Type*) [Field L] [Algebra K L] [FiniteDimensional K L]
    [Algebra.IsSeparable K L] :
    (∃! d : ℤ, 0 ≤ d ∧ ∀ y : L, (∀ x ∈ 𝒪 (extVal L hv), Algebra.trace K L (y * x) ∈ 𝒪 v) ↔
      ((-d : ℤ) : WithTop ℤ) ≤ extVal L hv y) ∧
    ∀ d : ℤ, IsDiffExp v (extVal L hv) d →
      -- (a)
      (∀ α : 𝒪 (extVal L hv), Algebra.adjoin (𝒪 v) {α} = ⊤ →
        extVal L hv (aeval (α : L) (derivative (minpoly K (α : L)))) = d) ∧
      -- (b)
      ((ramIdx L hv : ℤ) - 1 ≤ d ∧ (d = ramIdx L hv - 1 ↔ ¬ resChar v ∣ ramIdx L hv) ∧
        (d = 0 ↔ IsUnramified L hv)) ∧
      -- (c)
      (IsGalois K L → (∃ N : ℕ, ∀ i : ℕ, N ≤ i → Nat.card (ramGroup L hv i) = 1) ∧
        d = ∑ᶠ i : ℕ, ((Nat.card (ramGroup L hv i) : ℤ) - 1)) := by
  obtain ⟨α₀, hα₀⟩ := Monogenic.exists_generator L hv
  have huniq := fun {d d' : ℤ} => IsDiffExp.unique (vK := v) (d := d) (d' := d')
    (exists_unif_ext (L := L) hv)
  have h0 := isDiffExp_generator hv hα₀
  refine ⟨⟨_, ⟨(ord_derivative_nonneg hv α₀).2, h0⟩, fun d hd => huniq hd.2 h0⟩, fun d hd =>
    ⟨fun α hα => ?_, ?_, fun hgal => ?_⟩⟩
  · rw [huniq hd (isDiffExp_generator hv hα), coe_ord _ (derivative_ne_zero _)]
  · obtain ⟨d', hd', h1, h2⟩ := exists_bound (L := L) hv
    obtain rfl := huniq hd hd'
    have he := ramIdx_pos (L := L) hv
    have h3 : (ramIdx L hv : ℤ) - 1 ≤ d := by
      by_cases h : resChar v ∣ ramIdx L hv
      · have := h2 h; omega
      · exact (h1 h).ge
    refine ⟨h3, ⟨fun h h4 => ?_, h1⟩, fun h => ?_, fun h => ?_⟩
    · have := h2 h4; omega
    · change ramIdx L hv = 1; omega
    · exact huniq hd (isDiffExp_unramified hv h)
  · obtain ⟨N, hN⟩ := exists_ramGroup_eq_bot (L := L) hv
    have hN' : ∀ i : ℕ, N ≤ i → Nat.card (ramGroup L hv i) = 1 := fun i hi => by
      rw [hN i (by exact_mod_cast hi)]; simp
    refine ⟨⟨N, hN'⟩, (huniq hd (isDiffExp_galois hv hN)).trans ?_⟩
    refine (finsum_eq_finsetSum_of_support_subset _ fun i hi => ?_).symm
    rw [Function.mem_support] at hi
    by_contra h
    refine hi ?_
    rw [hN' i (by simpa using h)]; norm_num

end Arche.Lessons.LocalFields.Different
