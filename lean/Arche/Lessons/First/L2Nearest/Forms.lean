import Mathlib.LinearAlgebra.BilinearForm.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Matrix.Basis
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Tactic

/-! Bilinear forms, their Gram matrices, and the dimension of a perpendicular space. A bilinear form
on `V` is Mathlib's `LinearMap.BilinForm K V`: a map `V → V → K` that is linear in each argument. The
two notions of `lin.nearest.form` that the proofs use, the Gram matrix and `U^⊥`, are defined here. -/

namespace Arche.Lessons.First.L2Nearest.Forms
open Module Matrix
open LinearMap (BilinForm)

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

/-- The Gram matrix: the entry at `(i, j)` is `b(eᵢ, eⱼ)`. -/
def gram {n : ℕ} (b : BilinForm K V) (e : Fin n → V) : Matrix (Fin n) (Fin n) K :=
  of fun i j => b (e i) (e j)

/-- `U^⊥ = {v : b(v,u) = 0 for every u ∈ U}`, a subspace. -/
def perp (b : BilinForm K V) (U : Submodule K V) : Submodule K V where
  carrier := {v | ∀ u ∈ U, b v u = 0}
  add_mem' hv hw u hu := by simp [hv u hu, hw u hu]
  zero_mem' u _ := by simp
  smul_mem' c v hv u hu := by simp [hv u hu]

lemma mem_perp {b : BilinForm K V} {U : Submodule K V} {v : V} :
    v ∈ perp b U ↔ ∀ u ∈ U, b v u = 0 := Iff.rfl

/-- An alternating form changes its sign when the arguments are exchanged:
`0 = b(v+w,v+w) = b(v,w) + b(w,v)`. -/
lemma swap_neg {b : BilinForm K V} (h : ∀ v, b v v = 0) (v w : V) : b w v = -b v w := by
  have := h (v + w)
  simp only [map_add, LinearMap.add_apply, h, zero_add, add_zero] at this
  linear_combination this

/-- For a symmetric or alternating form perpendicularity does not depend on the order. -/
lemma perp_comm {b : BilinForm K V} (h : (∀ v w, b v w = b w v) ∨ ∀ v, b v v = 0) {v w : V}
    (hvw : b v w = 0) : b w v = 0 := by
  rcases h with h | h
  · rw [h, hvw]
  · rw [swap_neg h, hvw, neg_zero]

section Gram
variable {n : ℕ} (e : Basis (Fin n) K V)

/-- Step 1: expand both arguments, `b(v,w) = ∑ xᵢ yⱼ b(eᵢ,eⱼ)`. -/
lemma expand (b : BilinForm K V) (v w : V) :
    b v w = ∑ i, ∑ j, e.repr v i * e.repr w j * b (e i) (e j) := by
  conv_lhs => rw [← e.sum_repr v, ← e.sum_repr w]
  simp only [map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply, smul_eq_mul,
    Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

/-- Step 1: `b(v,w) = xᵀ G y`. -/
lemma value (b : BilinForm K V) (v w : V) :
    b v w = e.repr v ⬝ᵥ (gram b e *ᵥ e.repr w) := by
  rw [expand e b v w]
  simp only [dotProduct, mulVec, gram, of_apply, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

/-- Step 1: the form `xᵀ G y` of a given matrix. -/
def ofGram (G : Matrix (Fin n) (Fin n) K) : BilinForm K V :=
  LinearMap.mk₂ K (fun v w => e.repr v ⬝ᵥ (G *ᵥ e.repr w))
    (fun _ _ _ => by simp [add_dotProduct]) (fun _ _ _ => by simp [smul_dotProduct])
    (fun _ _ _ => by simp [mulVec_add, dotProduct_add])
    (fun _ _ _ => by simp [mulVec_smul, dotProduct_smul])

/-- Step 1: every matrix is the Gram matrix of exactly one form. -/
lemma unique_form (G : Matrix (Fin n) (Fin n) K) : ∃! b : BilinForm K V, gram b e = G := by
  refine ⟨ofGram e G, ?_, ?_⟩
  · ext i j
    simp [gram, ofGram, Finsupp.coe_single]
  · intro b hb
    refine LinearMap.ext₂ fun v w => ?_
    rw [value e b, hb]
    rfl

/-- Step 2: the entry at `(i,j)` in the second basis is `pᵢᵀ G pⱼ`. -/
lemma change (b : BilinForm K V) (e' : Basis (Fin n) K V) :
    gram b e' = (e.toMatrix e')ᵀ * gram b e * e.toMatrix e' := by
  ext i j
  have : gram b e' i j = (e.toMatrix e')ᵀ i ⬝ᵥ (gram b e *ᵥ (e.toMatrix e')ᵀ j) :=
    value e b (e' i) (e' j)
  rw [this, Matrix.mul_assoc]
  rfl

/-- Step 2: the matrix of a change of basis is invertible. -/
lemma change_unit (e' : Basis (Fin n) K V) : IsUnit (e.toMatrix e').det := by
  let := e.invertibleToMatrix e'
  exact isUnit_det_of_invertible _

/-- Step 3: symmetric forms. A number is its own transpose. -/
lemma symmetric_iff (b : BilinForm K V) :
    (∀ v w, b v w = b w v) ↔ (gram b e)ᵀ = gram b e := by
  constructor
  · intro h
    ext i j
    exact h _ _
  · intro h v w
    rw [value e b v w, value e b w v, dotProduct_mulVec, dotProduct_comm, ← mulVec_transpose, h]

/-- Step 3: alternating forms. The terms with `i = j` vanish and the others cancel in pairs. -/
lemma alternating_iff (b : BilinForm K V) :
    (∀ v, b v v = 0) ↔ (gram b e)ᵀ = -gram b e ∧ ∀ i, gram b e i i = 0 := by
  constructor
  · intro h
    refine ⟨?_, fun i => h _⟩
    ext i j
    exact swap_neg h _ _
  · rintro ⟨h, h0⟩ v
    rw [expand e b v v, ← Finset.sum_product']
    refine Finset.sum_involution (fun p _ => (p.2, p.1)) ?_ ?_ (by simp) (by simp)
    · rintro ⟨i, j⟩ _
      have : b (e j) (e i) = -b (e i) (e j) := congrFun (congrFun h i) j
      simp only [this]
      ring
    · rintro ⟨i, j⟩ _ hne heq
      obtain rfl : j = i := (Prod.ext_iff.mp heq).1
      have : b (e j) (e j) = 0 := h0 j
      exact hne (by simp [this])

/-- Step 4: `b(v,·) = 0` exactly when `xᵀ G = 0`, a relation between the rows. -/
lemma left_zero (b : BilinForm K V) (f : V →ₗ[K] K) (v : V) :
    (∀ w, f w = b v w) ↔ e.repr v ᵥ* gram b e = fun j => f (e j) := by
  have key : ∀ j, (e.repr v ᵥ* gram b e) j = b v (e j) := by
    intro j
    rw [value e b, dotProduct_mulVec]
    simp [Finsupp.coe_single]
  constructor
  · intro h
    funext j
    rw [key, h]
  · intro h w
    have : f = b v := e.ext fun j => by rw [← key, h]
    rw [this]

/-- Step 4: `b(·,w) = 0` exactly when `G y = 0`, a relation between the columns. -/
lemma right_zero (b : BilinForm K V) (w : V) :
    (∀ v, b v w = 0) ↔ gram b e *ᵥ e.repr w = 0 := by
  constructor
  · intro h
    funext i
    have := h (e i)
    rw [value e b] at this
    simpa [Finsupp.coe_single] using this
  · intro h v
    rw [value e b, h, dotProduct_zero]

/-- The second condition says that the rows of `G` are independent. -/
lemma rows (b : BilinForm K V) :
    (¬∃ v, v ≠ 0 ∧ ∀ w, b v w = 0) ↔ LinearIndependent K (gram b e).row := by
  have h0 : ∀ v, (∀ w, b v w = 0) ↔ e.equivFun v ᵥ* gram b e = 0 := fun v => by
    simpa [eq_comm, funext_iff] using left_zero e b 0 v
  rw [← vecMul_injective_iff, ← coe_vecMulLinear, injective_iff_map_eq_zero]
  constructor
  · intro h x hx
    by_contra hne
    refine h ⟨e.equivFun.symm x, e.equivFun.symm.map_ne_zero_iff.mpr hne, (h0 _).mpr ?_⟩
    rw [e.equivFun.apply_symm_apply]
    exact hx
  · rintro h ⟨v, hv, hw⟩
    exact hv (e.equivFun.map_eq_zero_iff.mp (h _ ((h0 v).mp hw)))

/-- The third condition says that the columns of `G` are independent. -/
lemma cols (b : BilinForm K V) :
    (¬∃ w, w ≠ 0 ∧ ∀ v, b v w = 0) ↔ LinearIndependent K (gram b e).col := by
  rw [← mulVec_injective_iff, ← coe_mulVecLin, injective_iff_map_eq_zero]
  constructor
  · intro h y hy
    by_contra hne
    refine h ⟨e.equivFun.symm y, e.equivFun.symm.map_ne_zero_iff.mpr hne, (right_zero e b _).mpr ?_⟩
    have : ⇑(e.repr (e.equivFun.symm y)) = y := e.equivFun.apply_symm_apply y
    rw [this]
    exact hy
  · rintro h ⟨w, hw, hv⟩
    exact hw (e.equivFun.map_eq_zero_iff.mp (h _ ((right_zero e b w).mp hv)))

/-- Independent rows mean rank `n`. -/
lemma rows_rank (G : Matrix (Fin n) (Fin n) K) : LinearIndependent K G.row ↔ G.rank = n := by
  rw [linearIndependent_iff_card_eq_finrank_span, ← finrank_span_range_row, Fintype.card_fin,
    eq_comm]
  rfl

/-- Independent columns mean rank `n`, because the row rank is the column rank. -/
lemma cols_rank (G : Matrix (Fin n) (Fin n) K) : LinearIndependent K G.col ↔ G.rank = n := by
  rw [← rank_transpose, ← rows_rank]
  rfl

/-- Step 4: the four conditions are equivalent. -/
lemma nothing (b : BilinForm K V) :
    List.TFAE [IsUnit (gram b e), ¬∃ v, v ≠ 0 ∧ ∀ w, b v w = 0, ¬∃ w, w ≠ 0 ∧ ∀ v, b v w = 0,
      ∀ f : V →ₗ[K] K, ∃! v, ∀ w, f w = b v w] := by
  tfae_have 2 ↔ 3 := by rw [rows e, cols e, rows_rank, cols_rank]
  tfae_have 1 ↔ 3 := by rw [cols e, linearIndependent_col_iff_isUnit]
  tfae_have 1 → 4 := by
    intro hG f
    have hd := (isUnit_iff_isUnit_det _).mp hG
    -- the row of `f`, and the only solution `x = r G⁻¹`
    let r : Fin n → K := fun j => f (e j)
    refine ⟨e.equivFun.symm (r ᵥ* (gram b e)⁻¹), (left_zero e b f _).mpr ?_, ?_⟩
    · have : ⇑(e.repr (e.equivFun.symm (r ᵥ* (gram b e)⁻¹))) = r ᵥ* (gram b e)⁻¹ :=
        e.equivFun.apply_symm_apply _
      rw [this, vecMul_vecMul, nonsing_inv_mul _ hd, vecMul_one]
    · intro v hv
      have := (left_zero e b f v).mp hv
      rw [LinearEquiv.eq_symm_apply]
      change _ = (fun j => f (e j)) ᵥ* _
      rw [← this, vecMul_vecMul, mul_nonsing_inv _ hd, vecMul_one]
      rfl
  tfae_have 4 → 2 := by
    rintro h ⟨v, hv, hw⟩
    exact hv ((h 0).unique (fun w => (hw w).symm) (fun w => by simp))
  tfae_finish

/-- `lin.nearest.gram.proof`. (a) `b(v,w) = xᵀGy`, and every matrix belongs to exactly one form;
(b) the change of basis, the rank and the determinant; (c) symmetric and alternating forms;
(d) the four equivalent conditions. -/
theorem gram_matrix :
    ((∀ (b : BilinForm K V) (v w : V), b v w = e.repr v ⬝ᵥ (gram b e *ᵥ e.repr w)) ∧
      ∀ G : Matrix (Fin n) (Fin n) K, ∃! b : BilinForm K V, gram b e = G) ∧
    (∀ (b : BilinForm K V) (e' : Basis (Fin n) K V),
      gram b e' = (e.toMatrix e')ᵀ * gram b e * e.toMatrix e' ∧
      (gram b e').rank = (gram b e).rank ∧
      (gram b e').det = (e.toMatrix e').det ^ 2 * (gram b e).det) ∧
    (∀ b : BilinForm K V, ((∀ v w, b v w = b w v) ↔ (gram b e)ᵀ = gram b e) ∧
      ((∀ v, b v v = 0) ↔ (gram b e)ᵀ = -gram b e ∧ ∀ i, gram b e i i = 0)) ∧
    ∀ b : BilinForm K V,
      List.TFAE [IsUnit (gram b e), ¬∃ v, v ≠ 0 ∧ ∀ w, b v w = 0,
        ¬∃ w, w ≠ 0 ∧ ∀ v, b v w = 0, ∀ f : V →ₗ[K] K, ∃! v, ∀ w, f w = b v w] := by
  refine ⟨⟨value e, unique_form e⟩, fun b e' => ⟨change e b e', ?_, ?_⟩,
    fun b => ⟨symmetric_iff e b, alternating_iff e b⟩, nothing e⟩
  · have hP := change_unit e e'
    rw [change e b e', rank_mul_eq_left_of_isUnit_det _ _ hP,
      rank_mul_eq_right_of_isUnit_det _ _ (by rwa [det_transpose])]
  · rw [change e b e', det_mul, det_mul, det_transpose]
    ring

end Gram

section Perp
variable [FiniteDimensional K V] {b : BilinForm K V}

/-- Rank and nullity for a table with `k` rows and `n` columns. -/
lemma nullity {k n : ℕ} (M : Matrix (Fin k) (Fin n) K) :
    M.rank + finrank K (LinearMap.ker M.mulVecLin) = n := by
  have := M.mulVecLin.finrank_range_add_finrank_ker
  rw [finrank_fin_fun, finrank_range_mulVecLin] at this
  exact this

/-- Step 1. The table `M = (b(uᵢ,eⱼ))` for a basis of `U` and a basis of `V`: `U^⊥` is given by
`My = 0` and `U ∩ V^⊥` by `Mᵀx = 0`. -/
lemma dimensions (h : (∀ v w, b v w = b w v) ∨ ∀ v, b v v = 0) (U : Submodule K V) :
    finrank K U + finrank K (perp b U) = finrank K V + finrank K ↥(U ⊓ perp b ⊤) := by
  let u := finBasis K U
  let e := finBasis K V
  let M : Matrix (Fin (finrank K U)) (Fin (finrank K V)) K := of fun i j => b (u i) (e j)
  -- a vector with the coordinates `y` lies in `U^⊥` exactly when `My = 0`
  have h1 : perp b U = (LinearMap.ker M.mulVecLin).map (e.equivFun.symm : _ →ₗ[K] V) := by
    have hM : ∀ y i, (M *ᵥ y) i = b (u i) (e.equivFun.symm y) := by
      intro y i
      simp [M, mulVec, dotProduct, e.equivFun_symm_apply, mul_comm]
    ext v
    rw [Submodule.mem_map_equiv, LinearMap.mem_ker, mulVecLin_apply, funext_iff, mem_perp]
    simp only [hM, LinearEquiv.symm_symm, LinearEquiv.symm_apply_apply, Pi.zero_apply]
    constructor
    · exact fun hv i => perp_comm h (hv _ (u i).2)
    · intro hv w hw
      refine perp_comm h ?_
      have : (b.flip v).comp U.subtype = 0 := u.ext fun i => by simpa using hv i
      simpa using LinearMap.congr_fun this ⟨w, hw⟩
  -- a vector of `U` with the coordinates `x` lies in `V^⊥` exactly when `Mᵀx = 0`
  let g : (Fin (finrank K U) → K) →ₗ[K] V := U.subtype ∘ₗ (u.equivFun.symm : _ →ₗ[K] U)
  have hg : Function.Injective g := U.injective_subtype.comp u.equivFun.symm.injective
  have h2 : U ⊓ perp b ⊤ = (LinearMap.ker Mᵀ.mulVecLin).map g := by
    have hM : ∀ x j, (Mᵀ *ᵥ x) j = b (g x) (e j) := by
      intro x j
      simp [M, g, mulVec, dotProduct, u.equivFun_symm_apply, mul_comm]
    ext v
    simp only [Submodule.mem_inf, Submodule.mem_map, LinearMap.mem_ker, mulVecLin_apply,
      funext_iff, hM, Pi.zero_apply]
    constructor
    · rintro ⟨hv, hp⟩
      have hgv : g (u.equivFun ⟨v, hv⟩) = v := by simp [g]
      exact ⟨_, fun j => by rw [hgv]; exact hp _ trivial, hgv⟩
    · rintro ⟨x, hx, rfl⟩
      refine ⟨(u.equivFun.symm x).2, fun w _ => ?_⟩
      have : b (g x) = 0 := e.ext fun j => by simpa using hx j
      rw [this, LinearMap.zero_apply]
  have d1 : finrank K (perp b U) = finrank K (LinearMap.ker M.mulVecLin) := by
    rw [h1]
    exact (Submodule.equivMapOfInjective _ e.equivFun.symm.injective _).finrank_eq.symm
  have d2 : finrank K ↥(U ⊓ perp b ⊤) = finrank K (LinearMap.ker Mᵀ.mulVecLin) := by
    rw [h2]
    exact (Submodule.equivMapOfInjective g hg _).finrank_eq.symm
  have n1 := nullity M
  have n2 := nullity Mᵀ
  have r := M.rank_transpose
  omega

/-- Step 2: the nondegenerate case. -/
lemma nondegenerate (h : (∀ v w, b v w = b w v) ∨ ∀ v, b v v = 0) (hb : perp b ⊤ = ⊥)
    (U : Submodule K V) :
    finrank K U + finrank K (perp b U) = finrank K V ∧ perp b (perp b U) = U := by
  have first : ∀ W : Submodule K V, finrank K W + finrank K (perp b W) = finrank K V := by
    intro W
    have := dimensions h W
    rwa [hb, inf_bot_eq, finrank_bot, add_zero] at this
  refine ⟨first U, ?_⟩
  have le : U ≤ perp b (perp b U) := fun u hu v hv => perp_comm h (hv u hu)
  have := first U
  have := first (perp b U)
  exact (Submodule.eq_of_le_of_finrank_eq le (by omega)).symm

/-- Step 3: when the two spaces fill everything. -/
lemma complement (h : (∀ v w, b v w = b w v) ∨ ∀ v, b v v = 0) (U : Submodule K V) :
    IsCompl U (perp b U) ↔ U ⊓ perp b U = ⊥ := by
  refine ⟨fun hc => hc.inf_eq_bot, fun hU => ?_⟩
  have small : U ⊓ perp b ⊤ = ⊥ := by
    refine le_bot_iff.mp (hU ▸ inf_le_inf_left U fun v hv u _ => hv u trivial)
  have d := dimensions h U
  have s := Submodule.finrank_sup_add_finrank_inf_eq U (perp b U)
  rw [small, finrank_bot] at d
  rw [hU, finrank_bot] at s
  exact IsCompl.of_eq hU (Submodule.eq_top_of_finrank_eq (by omega))

/-- `lin.nearest.perp.proof`. (a) The formula for the dimensions; (b) the nondegenerate case;
(c) `V = U ⊕ U^⊥` exactly when `U ∩ U^⊥ = {0}`. -/
theorem perpendicular (h : (∀ v w, b v w = b w v) ∨ ∀ v, b v v = 0) (U : Submodule K V) :
    finrank K U + finrank K (perp b U) = finrank K V + finrank K ↥(U ⊓ perp b ⊤) ∧
    (perp b ⊤ = ⊥ →
      finrank K U + finrank K (perp b U) = finrank K V ∧ perp b (perp b U) = U) ∧
    (IsCompl U (perp b U) ↔ U ⊓ perp b U = ⊥) :=
  ⟨dimensions h U, fun hb => nondegenerate h hb U, complement h U⟩

end Perp

end Arche.Lessons.First.L2Nearest.Forms
