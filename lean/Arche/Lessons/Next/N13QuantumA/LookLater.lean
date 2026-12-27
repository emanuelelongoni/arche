import Arche.Lessons.Next.N13QuantumA.Methods
import Mathlib.Analysis.InnerProductSpace.TensorProduct

/-! ana.quantum.look-later.proof: one may look later. `H` is any complex inner product space of finite
dimension, `K` has the orthonormal basis `e j`, and `H ⊗ K` carries the inner product of Mathlib. -/

open scoped InnerProductSpace TensorProduct
open Finset TensorProduct
open Arche.Lessons.Next.N13QuantumA.Methods

noncomputable section
namespace Arche.Lessons.Next.N13QuantumA.LookLater

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℂ H]
variable {J A : Type} [Fintype J] [DecidableEq J] [Fintype A]

/-- The register `K`. -/
abbrev K (J : Type) := EuclideanSpace ℂ J

/-- The basis vector `e_j` of the register. -/
abbrev e (j : J) : K J := EuclideanSpace.single j 1

/-- The operator `e_j e_j*`. -/
abbrev mark (j : J) : K J →ₗ[ℂ] K J := label id j

omit [Fintype J] in
theorem mark_e [Fintype J] (j k : J) : mark j (e k) = if k = j then e k else 0 := by
  ext i
  by_cases h : i = k
  · subst h; by_cases h' : i = j <;> simp [mark, label, h']
  · by_cases h' : k = j
    · simp [mark, label, h']
    · simp [mark, label, h, h']

omit [FiniteDimensional ℂ H] in
theorem ext_e {L : Type} [AddCommMonoid L] [Module ℂ L] {S T : H ⊗[ℂ] K J →ₗ[ℂ] L}
    (h : ∀ v j, S (v ⊗ₜ e j) = T (v ⊗ₜ e j)) : S = T := by
  refine TensorProduct.ext' fun v w => ?_
  have hw : w = ∑ j, w j • e j := by ext i; simp [Finset.sum_apply, Pi.single_apply]
  rw [hw, TensorProduct.tmul_sum, map_sum, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [TensorProduct.tmul_smul, map_smul, map_smul, h]

/-- An operator `S` with `S* S = 1` on a space of finite dimension is unitary. -/
def unitary {L : Type} [NormedAddCommGroup L] [InnerProductSpace ℂ L] [FiniteDimensional ℂ L]
    (S : L →ₗ[ℂ] L) (h : S.adjoint ∘ₗ S = 1) : L ≃ₗᵢ[ℂ] L :=
  LinearIsometry.toLinearIsometryEquiv (S.isometryOfInner fun x y => by
    rw [← LinearMap.adjoint_inner_right, ← LinearMap.comp_apply, h]; rfl) rfl

omit [FiniteDimensional ℂ H] in
theorem unitary_apply {L : Type} [NormedAddCommGroup L] [InnerProductSpace ℂ L]
    [FiniteDimensional ℂ L] (S : L →ₗ[ℂ] L) (h : S.adjoint ∘ₗ S = 1) (v : L) :
    unitary S h v = S v := rfl

theorem adjoint_unitary (V : H ≃ₗᵢ[ℂ] H) :
    LinearMap.adjoint V.toLinearEquiv.toLinearMap ∘ₗ V.toLinearEquiv.toLinearMap = 1 := by
  refine LinearMap.ext fun v => ext_inner_left ℂ fun w => ?_
  rw [LinearMap.comp_apply, LinearMap.adjoint_inner_right]
  exact V.inner_map_map w v

omit [FiniteDimensional ℂ H] in
/-- Projections with the sum 1 have the products 0. -/
theorem proj_mul {P : J → H →ₗ[ℂ] H} (hP : ∀ j, (P j).IsSymmetricProjection) (h1 : ∑ j, P j = 1)
    {j k : J} (hjk : j ≠ k) : P j ∘ₗ P k = 0 := by
  have sq (i : J) (v : H) : (⟪v, P i v⟫_ℂ).re = ‖P i v‖ ^ 2 := by
    have e1 : P i (P i v) = P i v := LinearMap.congr_fun (hP i).isIdempotentElem v
    rw [← e1, ← (hP i).isSymmetric, e1]
    exact inner_self_eq_norm_sq (𝕜 := ℂ) _
  refine LinearMap.ext fun v => ?_
  have hm : IsMeasurement P := ⟨fun i => (hP i).isPositive, h1⟩
  have h := meas_sum hm (P k v)
  simp only [sq] at h
  have hk : P k (P k v) = P k v := LinearMap.congr_fun (hP k).isIdempotentElem v
  rw [← Finset.add_sum_erase _ _ (mem_univ k), hk, add_eq_left,
    Finset.sum_eq_zero_iff_of_nonneg fun i _ => by positivity] at h
  simpa using h j (by simp [hjk])

/-- Step 1. The cyclic shift by the difference of the numbers of `j` and `o`: with the numbering in
which `o` has the number 0 it is `S^j`, and it takes `e_o` to `e_j`. -/
def shift [Nonempty J] (o j : J) : J ≃ J :=
  haveI : NeZero (Fintype.card J) := ⟨Fintype.card_ne_zero⟩
  (Fintype.equivFin J).trans
    ((Equiv.addRight (Fintype.equivFin J j - Fintype.equivFin J o)).trans (Fintype.equivFin J).symm)

omit [DecidableEq J] in
theorem shift_o [Nonempty J] (o j : J) : shift o j o = j := by
  have : NeZero (Fintype.card J) := ⟨Fintype.card_ne_zero⟩
  simp [shift]

/-- `S^j` as a unitary operator. -/
def turn [Nonempty J] (o j : J) : K J ≃ₗᵢ[ℂ] K J :=
  LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ (shift o j)

/-- `C = ∑_j P_j ⊗ S^j`. -/
def note [Nonempty J] (P : J → H →ₗ[ℂ] H) (o : J) : H ⊗[ℂ] K J →ₗ[ℂ] H ⊗[ℂ] K J :=
  ∑ j, map (P j) (turn o j).toLinearEquiv.toLinearMap

theorem note_unitary [Nonempty J] {P : J → H →ₗ[ℂ] H} (hP : ∀ j, (P j).IsSymmetricProjection)
    (h1 : ∑ j, P j = 1) (o : J) : (note P o).adjoint ∘ₗ note P o = 1 := by
  have hadj (j : J) : (P j).adjoint = P j := (hP j).isPositive.adjoint_eq
  rw [note, map_sum, ← Module.End.mul_eq_comp, Finset.sum_mul]
  simp only [Finset.mul_sum, Module.End.mul_eq_comp, TensorProduct.adjoint_map, ← TensorProduct.map_comp, hadj]
  have : ∀ j, ∑ k, map (P j ∘ₗ P k) (LinearMap.adjoint (turn o j).toLinearEquiv.toLinearMap ∘ₗ
      (turn o k).toLinearEquiv.toLinearMap) = map (P j) (1 : K J →ₗ[ℂ] K J) := fun j => by
    rw [Finset.sum_eq_single j, adjoint_unitary]
    · congr 1
      exact (hP j).isIdempotentElem
    · intro k _ hk
      rw [proj_mul hP h1 hk.symm, TensorProduct.map_zero_left]
    · simp
  simp only [this]
  refine ext_e fun v k => ?_
  simp only [LinearMap.sum_apply, TensorProduct.map_tmul, one_apply_eq_self]
  rw [← TensorProduct.sum_tmul, ← LinearMap.sum_apply, h1]
  rfl

omit [FiniteDimensional ℂ H] in
theorem note_apply [Nonempty J] (P : J → H →ₗ[ℂ] H) (o : J) (v : H) :
    note P o (v ⊗ₜ e o) = ∑ j, P j v ⊗ₜ e j := by
  rw [note, LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [TensorProduct.map_tmul]
  congr 1
  exact (LinearIsometryEquiv.piLpCongrLeft_single (shift o j) o 1).trans (by rw [shift_o])

/-- `∑_j V_j ⊗ e_j e_j*`. -/
def block (V : J → H →ₗ[ℂ] H) : H ⊗[ℂ] K J →ₗ[ℂ] H ⊗[ℂ] K J := ∑ j, map (V j) (mark j)

omit [FiniteDimensional ℂ H] in
theorem block_apply (V : J → H →ₗ[ℂ] H) (v : H) (j : J) : block V (v ⊗ₜ e j) = V j v ⊗ₜ e j := by
  rw [block, LinearMap.sum_apply, Finset.sum_eq_single j]
  · rw [TensorProduct.map_tmul, mark_e]; simp
  · intro k _ hk
    rw [TensorProduct.map_tmul, mark_e]; simp [hk.symm]
  · simp

theorem mark_adjoint (j : J) : (mark j).adjoint = mark j := ((label_meas (id : J → J)).pos j).adjoint_eq

/-- `V = ∑_j V_j ⊗ e_j e_j*` is unitary. -/
theorem block_unitary (V : J → H ≃ₗᵢ[ℂ] H) :
    (block fun j => (V j).toLinearEquiv.toLinearMap).adjoint ∘ₗ
      (block fun j => (V j).toLinearEquiv.toLinearMap) = 1 := by
  refine ext_e fun v k => ?_
  rw [LinearMap.comp_apply, block_apply, block, map_sum, LinearMap.sum_apply,
    Finset.sum_eq_single k]
  · rw [TensorProduct.adjoint_map, TensorProduct.map_tmul, mark_adjoint, mark_e,
      ← LinearMap.comp_apply, adjoint_unitary]
    simp
  · intro j _ hj
    rw [TensorProduct.adjoint_map, TensorProduct.map_tmul, mark_adjoint, mark_e]
    simp [hj.symm]
  · simp

/-- The unitary operator `∑_j V_j ⊗ e_j e_j*`. -/
def blockU (V : J → H ≃ₗᵢ[ℂ] H) : H ⊗[ℂ] K J ≃ₗᵢ[ℂ] H ⊗[ℂ] K J := unitary _ (block_unitary V)

theorem blockU_apply (V : J → H ≃ₗᵢ[ℂ] H) (v : H) (j : J) :
    blockU V (v ⊗ₜ e j) = V j v ⊗ₜ e j := block_apply _ v j

/-- The operators `E^j_a ⊗ e_j e_j*` form a measurement. -/
theorem block_meas {E : J → A → H →ₗ[ℂ] H} (hE : ∀ j, IsMeasurement (E j)) :
    IsMeasurement fun r : J × A => map (E r.1 r.2) (mark r.1) where
  pos r := by
    obtain ⟨S, hS, h⟩ := exists_root ((hE r.1).pos r.2)
    have hS' : S.adjoint = S := LinearMap.isSelfAdjoint_iff'.1
      ((LinearMap.isSymmetric_iff_isSelfAdjoint S).1 hS)
    have : map (E r.1 r.2) (mark r.1) =
        (map S (mark r.1)).adjoint ∘ₗ 1 ∘ₗ map S (mark r.1) := by
      refine ext_e fun v k => ?_
      simp only [LinearMap.comp_apply, TensorProduct.adjoint_map, TensorProduct.map_tmul, hS',
        mark_adjoint, mark_e, one_apply_eq_self, (h v).2]
      split_ifs with hk
      · rw [mark_e, ite_eq_left hk]
      · simp
    rw [this]
    exact LinearMap.isPositive_one.adjoint_conj _
  sum := by
    refine ext_e fun v k => ?_
    simp only [LinearMap.sum_apply, TensorProduct.map_tmul, mark_e, Fintype.sum_prod_type]
    rw [Finset.sum_eq_single k]
    · simp only [ite_true]
      rw [← TensorProduct.sum_tmul, ← LinearMap.sum_apply, (hE k).sum]
      rfl
    · intro j _ hj; simp [hj.symm]
    · simp

/-- Looking at once. The outcome `j` of `(P_j)` has the probability `⟨ψ, P_j ψ⟩`. If this is not 0, the
next state is `P_j ψ / |P_j ψ|`; the operator `V_j` is applied, and `a` follows with the probability for
`(E^j_a)` in the state that results. This is the probability of the pair `(j,a)`. -/
def once (ψ : H) (P : J → H →ₗ[ℂ] H) (V : J → H ≃ₗᵢ[ℂ] H) (E : J → A → H →ₗ[ℂ] H) (r : J × A) : ℂ :=
  open Classical in
  if P r.1 ψ = 0 then 0 else
    let χ := V r.1 ((‖P r.1 ψ‖⁻¹ : ℂ) • P r.1 ψ)
    ⟪ψ, P r.1 ψ⟫_ℂ * ⟪χ, E r.1 r.2 χ⟫_ℂ

/-- Looking later: the probability of `(j,a)` in the state `V C (ψ ⊗ e_o)`. -/
def later (ψ : H) (o : J) (C : H ⊗[ℂ] K J ≃ₗᵢ[ℂ] H ⊗[ℂ] K J) (V : J → H ≃ₗᵢ[ℂ] H)
    (E : J → A → H →ₗ[ℂ] H) (r : J × A) : ℂ :=
  ⟪blockU V (C (ψ ⊗ₜ e o)), map (E r.1 r.2) (mark r.1) (blockU V (C (ψ ⊗ₜ e o)))⟫_ℂ

omit [FiniteDimensional ℂ H] [Fintype J] [DecidableEq J] [Fintype A] in
/-- Step 2, looking at once. -/
theorem once_eq (ψ : H) {P : J → H →ₗ[ℂ] H} (hP : ∀ j, (P j).IsSymmetricProjection)
    (V : J → H ≃ₗᵢ[ℂ] H) (E : J → A → H →ₗ[ℂ] H) (r : J × A) :
    once ψ P V E r = ⟪V r.1 (P r.1 ψ), E r.1 r.2 (V r.1 (P r.1 ψ))⟫_ℂ := by
  unfold once
  split_ifs with h
  · simp [h]
  · have h0 : (‖P r.1 ψ‖ : ℂ) ≠ 0 := by simpa using h
    have h1 : ⟪ψ, P r.1 ψ⟫_ℂ = (‖P r.1 ψ‖ : ℂ) ^ 2 := by
      have e1 : P r.1 (P r.1 ψ) = P r.1 ψ := LinearMap.congr_fun (hP r.1).isIdempotentElem ψ
      rw [← e1, ← (hP r.1).isSymmetric, e1]
      exact inner_self_eq_norm_sq_to_K _
    simp only [map_smul, inner_smul_left, inner_smul_right, map_inv₀, Complex.conj_ofReal, h1]
    field_simp

omit [Fintype A] in
/-- Step 2, looking later. The state at the end is `∑_j V_j P_j ψ ⊗ e_j`. -/
theorem later_eq (ψ : H) {P : J → H →ₗ[ℂ] H} (o : J) {C : H ⊗[ℂ] K J ≃ₗᵢ[ℂ] H ⊗[ℂ] K J}
    (hC : ∀ v, C (v ⊗ₜ e o) = ∑ j, P j v ⊗ₜ e j)
    (V : J → H ≃ₗᵢ[ℂ] H) (E : J → A → H →ₗ[ℂ] H) (r : J × A) :
    later ψ o C V E r = ⟪V r.1 (P r.1 ψ), E r.1 r.2 (V r.1 (P r.1 ψ))⟫_ℂ := by
  have hs : blockU V (C (ψ ⊗ₜ e o)) = ∑ j, V j (P j ψ) ⊗ₜ e j := by
    rw [hC, map_sum]
    exact Finset.sum_congr rfl fun j _ => blockU_apply V _ j
  rw [later, hs]
  have h2 : map (E r.1 r.2) (mark r.1) (∑ j, V j (P j ψ) ⊗ₜ[ℂ] e j) =
      E r.1 r.2 (V r.1 (P r.1 ψ)) ⊗ₜ e r.1 := by
    rw [map_sum, Finset.sum_eq_single r.1]
    · rw [TensorProduct.map_tmul, mark_e, ite_eq_left rfl]
    · intro j _ hj; rw [TensorProduct.map_tmul, mark_e, ite_eq_right hj, TensorProduct.tmul_zero]
    · simp
  rw [h2, sum_inner, Finset.sum_eq_single r.1]
  · simp
  · intro j _ hj; simp [EuclideanSpace.inner_single_left, hj.symm]
  · simp

/-- The product `B_r Q B_{r-1} Q ⋯ Q B_0`, with `r` uses of `Q`. -/
def word {L : Type} [NormedAddCommGroup L] [InnerProductSpace ℂ L] (Q : L ≃ₗᵢ[ℂ] L)
    (B : ℕ → L ≃ₗᵢ[ℂ] L) : ℕ → L ≃ₗᵢ[ℂ] L
  | 0 => B 0
  | r + 1 => (word Q B r).trans (Q.trans (B (r + 1)))

/-- Step 3. `V = B_r (Q ⊗ 1) B_{r-1} ⋯ (Q ⊗ 1) B_0` with `B_i = ∑_j B_{i,j} ⊗ e_j e_j*`. -/
theorem block_word (Q : H ≃ₗᵢ[ℂ] H) (B : ℕ → J → H ≃ₗᵢ[ℂ] H) (r : ℕ) (v : H) (j : J) :
    word (Q.rTensor (K J)) (fun i => blockU (B i)) r (v ⊗ₜ e j) = word Q (fun i => B i j) r v ⊗ₜ e j := by
  induction r with
  | zero => exact blockU_apply _ _ _
  | succ r ih =>
    simp only [word, LinearIsometryEquiv.trans_apply, ih]
    exact blockU_apply _ _ _

/-- ana.quantum.look-later.proof. `C` depends only on the `P_j` and on `o`. -/
theorem look_later [Nonempty J] (P : J → H →ₗ[ℂ] H) (hP : ∀ j, (P j).IsSymmetricProjection)
    (h1 : ∑ j, P j = 1) (o : J) :
    ∃ C : H ⊗[ℂ] K J ≃ₗᵢ[ℂ] H ⊗[ℂ] K J,
      (∀ v, C (v ⊗ₜ e o) = ∑ j, P j v ⊗ₜ e j) ∧
      ∀ (V : J → H ≃ₗᵢ[ℂ] H),
        (blockU V).toLinearEquiv.toLinearMap =
          ∑ j, map (V j).toLinearEquiv.toLinearMap (mark j) ∧
        (∀ (ψ : H), ‖ψ‖ = 1 → ∀ (E : J → A → H →ₗ[ℂ] H), (∀ j, IsMeasurement (E j)) →
          IsMeasurement (fun r : J × A => map (E r.1 r.2) (mark r.1)) ∧
          ∀ r : J × A, once ψ P V E r = ⟪V r.1 (P r.1 ψ), E r.1 r.2 (V r.1 (P r.1 ψ))⟫_ℂ ∧
            later ψ o C V E r = ⟪V r.1 (P r.1 ψ), E r.1 r.2 (V r.1 (P r.1 ψ))⟫_ℂ) ∧
        ∀ (r : ℕ) (Q : H ≃ₗᵢ[ℂ] H) (B : ℕ → J → H ≃ₗᵢ[ℂ] H),
          (∀ j, V j = word Q (fun i => B i j) r) →
          ∃ B' : ℕ → (H ⊗[ℂ] K J ≃ₗᵢ[ℂ] H ⊗[ℂ] K J), blockU V = word (Q.rTensor (K J)) B' r := by
  refine ⟨unitary _ (note_unitary hP h1 o), note_apply P o, fun V => ⟨rfl, fun ψ _ E hE =>
    ⟨block_meas hE, fun r => ⟨once_eq ψ hP V E r, later_eq ψ o (note_apply P o) V E r⟩⟩,
    fun r Q B hV => ⟨fun i => blockU (B i), ?_⟩⟩⟩
  have := ext_e (S := (blockU V).toLinearEquiv.toLinearMap)
    (T := (word (Q.rTensor (K J)) (fun i => blockU (B i)) r).toLinearEquiv.toLinearMap)
    fun v j => (blockU_apply V v j).trans (by rw [hV j]; exact (block_word Q B r v j).symm)
  exact LinearIsometryEquiv.ext fun x => LinearMap.congr_fun this x

end Arche.Lessons.Next.N13QuantumA.LookLater
