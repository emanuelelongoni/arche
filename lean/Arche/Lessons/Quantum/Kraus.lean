import Arche.Lessons.Quantum.Shared2

/-! ana.quantum.kraus.proof. `M_n` is the space of matrices with the indices `Fin n`. -/

open Matrix
open scoped Kronecker ComplexOrder
open Arche.Lessons.Quantum.Shared Arche.Lessons.Quantum.Shared2

noncomputable section
namespace Arche.Lessons.Quantum.Kraus

variable {n m : ℕ}

/-- The block `(i, j) ↦ T (i, s) (j, t)` of `T`, the coefficient of `e_st` in the second factor. -/
def block {k : ℕ} (T : Op (Fin n × Fin k)) (s t : Fin k) : Op (Fin n) :=
  of fun i j => T (i, s) (j, t)

/-- `Φ ⊗ id` from `M_n ⊗ M_k` to `M_m ⊗ M_k`: `Φ` is applied to every block. -/
def amp (Φ : Op (Fin n) →ₗ[ℂ] Op (Fin m)) (k : ℕ) :
    Op (Fin n × Fin k) →ₗ[ℂ] Op (Fin m × Fin k) where
  toFun T := of fun p q => Φ (block T p.2 q.2) p.1 q.1
  map_add' S T := by
    ext p q
    have : block (S + T) p.2 q.2 = block S p.2 q.2 + block T p.2 q.2 := rfl
    simp [this]
  map_smul' c T := by
    ext p q
    have : block (c • T) p.2 q.2 = c • block T p.2 q.2 := rfl
    simp [this]

theorem amp_kronecker (Φ : Op (Fin n) →ₗ[ℂ] Op (Fin m)) {k : ℕ} (S : Op (Fin n)) (E : Op (Fin k)) :
    amp Φ k (S ⊗ₖ E) = Φ S ⊗ₖ E := by
  ext p q
  have : block (S ⊗ₖ E) p.2 q.2 = E p.2 q.2 • S := by
    ext i j
    simp [block, mul_comm]
  change Φ (block (S ⊗ₖ E) p.2 q.2) p.1 q.1 = _
  rw [this, map_smul, Matrix.smul_apply, kroneckerMap_apply, smul_eq_mul, mul_comm]

/-- Every element of `M_n ⊗ M_k` is a sum of products. -/
theorem sum_products {k : ℕ} (T : Op (Fin n × Fin k)) :
    T = ∑ s, ∑ t, block T s t ⊗ₖ single s t (1 : ℂ) := by
  ext ⟨i, a⟩ ⟨j, b⟩
  simp only [Matrix.sum_apply, kroneckerMap_apply, single_apply, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_eq_single a, Finset.sum_eq_single b]
  · simp [block]
  · intro t _ ht
    simp [ht]
  · simp
  · intro s _ hs
    simp [hs]
  · simp

/-- `Φ ⊗ id` is the only linear map with `S ⊗ E ↦ Φ(S) ⊗ E`. -/
theorem amp_unique (Φ : Op (Fin n) →ₗ[ℂ] Op (Fin m)) {k : ℕ}
    (Ψ : Op (Fin n × Fin k) →ₗ[ℂ] Op (Fin m × Fin k)) (h : ∀ S E, Ψ (S ⊗ₖ E) = Φ S ⊗ₖ E) :
    Ψ = amp Φ k := by
  ext1 T
  rw [sum_products T]
  simp only [map_sum, h, amp_kronecker]

/-- Complete positivity: `Φ ⊗ id` is positive for every `k ≥ 1`. -/
def CompletelyPositive (Φ : Op (Fin n) →ₗ[ℂ] Op (Fin m)) : Prop :=
  ∀ k : ℕ, 1 ≤ k → ∀ T : Op (Fin n × Fin k), T.PosSemidef → (amp Φ k T).PosSemidef

/-- `J = ∑ Φ(e_ij) ⊗ e_ij`. -/
def choi (Φ : Op (Fin n) →ₗ[ℂ] Op (Fin m)) : Op (Fin m × Fin n) :=
  ∑ i, ∑ j, Φ (single i j 1) ⊗ₖ single i j (1 : ℂ)

/-- `Ω = ∑ e_i ⊗ e_i`. -/
def Om (n : ℕ) : Fin n × Fin n → ℂ := ∑ i, tmul (Pi.single i 1) (Pi.single i 1)

/-- `Ω Ω* = ∑ e_ij ⊗ e_ij`. -/
theorem ketbra_Om (n : ℕ) :
    ketbra (Om n) = ∑ i : Fin n, ∑ j : Fin n, single i j (1 : ℂ) ⊗ₖ single i j (1 : ℂ) := by
  have h (i j : Fin n) : single i j (1 : ℂ) ⊗ₖ single i j (1 : ℂ) =
      vecMulVec (tmul (Pi.single i 1) (Pi.single i 1)) (star (tmul (Pi.single j 1) (Pi.single j 1))) := by
    ext ⟨a, b⟩ ⟨c, d⟩
    have r (x y : Fin n) : (Pi.single x 1 : Fin n → ℂ) y = if x = y then 1 else 0 := by
      rw [Pi.single_apply]
      exact ite_congr (propext eq_comm) (fun _ => rfl) (fun _ => rfl)
    simp only [kroneckerMap_apply, single_apply, vecMulVec_apply, tmul, Pi.star_apply, r]
    split_ifs <;> simp_all
  simp only [h]
  ext p q
  simp only [ketbra_apply, Om, Matrix.sum_apply, vecMulVec_apply, Finset.sum_apply, star_sum,
    Finset.sum_mul_sum, Pi.star_apply]

/-- The idea: `J = (Φ ⊗ id)(Ω Ω*)`. -/
theorem choi_eq (Φ : Op (Fin n) →ₗ[ℂ] Op (Fin m)) : choi Φ = amp Φ n (ketbra (Om n)) := by
  rw [ketbra_Om]
  simp only [map_sum, amp_kronecker, choi]

/-- Step 1: the first property implies the second. -/
theorem choi_pos {Φ : Op (Fin n) →ₗ[ℂ] Op (Fin m)} (h : CompletelyPositive Φ) :
    (choi Φ).PosSemidef := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have : choi Φ = 0 := by simp [choi]
    rw [this]
    exact PosSemidef.zero
  · rw [choi_eq]
    exact h n hn _ (posSemidef_vecMulVec_self_star _)

/-- The coefficient of `e_ij` in the second factor of `J` is `Φ(e_ij)`. -/
theorem choi_block (Φ : Op (Fin n) →ₗ[ℂ] Op (Fin m)) (i j : Fin n) :
    block (choi Φ) i j = Φ (single i j 1) := by
  ext a b
  simp only [block, of_apply, choi, Matrix.sum_apply, kroneckerMap_apply, single_apply, mul_ite,
    mul_one, mul_zero]
  rw [Finset.sum_eq_single i, Finset.sum_eq_single j]
  · simp
  · intro t _ ht
    simp [ht]
  · simp
  · intro s _ hs
    simp [hs]
  · simp

/-- `K₁, …, K_r` represent `Φ`. -/
def Represents {r : ℕ} (K : Fin r → Matrix (Fin m) (Fin n) ℂ) (Φ : Op (Fin n) →ₗ[ℂ] Op (Fin m)) :
    Prop := ∀ T, Φ T = ∑ i, K i * T * (K i)ᴴ

/-- `T ↦ ∑ K_l T K_l*` as a linear map. -/
def conjSum {ι κ : Type*} [Fintype ι] {r : ℕ} (K : Fin r → Matrix κ ι ℂ) : Op ι →ₗ[ℂ] Op κ where
  toFun T := ∑ l, K l * T * (K l)ᴴ
  map_add' S T := by simp only [Matrix.mul_add, Matrix.add_mul, Finset.sum_add_distrib]
  map_smul' c T := by
    simp only [Matrix.mul_smul, Matrix.smul_mul, Finset.smul_sum, RingHom.id_apply]

/-- Step 1: the second property implies the third. -/
theorem kraus_of_choi {Φ : Op (Fin n) →ₗ[ℂ] Op (Fin m)} (h : (choi Φ).PosSemidef) :
    ∃ (r : ℕ) (K : Fin r → Matrix (Fin m) (Fin n) ℂ), Represents K Φ := by
  obtain ⟨r, w, hw⟩ := posSemidef_iff_eq_sum_vecMulVec.mp h
  -- `w_l = ∑ K_l e_i ⊗ e_i`
  let K (l : Fin r) : Matrix (Fin m) (Fin n) ℂ := of fun a i => w l (a, i)
  have hK (l : Fin r) : w l = ∑ i, tmul (K l *ᵥ Pi.single i 1) (Pi.single i 1) := by
    ext ⟨a, i⟩
    simp [tmul, K, Finset.sum_apply, Pi.single_apply]
  -- compare the coefficients of `e_ij`
  have unit (i j : Fin n) : Φ (single i j 1) = conjSum K (single i j 1) := by
    change _ = ∑ l, K l * single i j (1 : ℂ) * (K l)ᴴ
    rw [← choi_block, hw]
    ext a b
    simp only [block, of_apply, Matrix.sum_apply]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [Matrix.mul_apply, Finset.sum_eq_single j]
    · rw [mul_single_apply_same, mul_one]
      rfl
    · intro t _ ht
      rw [mul_single_apply_of_ne _ _ _ _ _ ht, zero_mul]
    · simp
  refine ⟨r, K, fun T => ?_⟩
  -- extend linearly
  have ext (i j : Fin n) : single i j (T i j) = T i j • single i j (1 : ℂ) := by simp
  change Φ T = conjSum K T
  rw [matrix_eq_sum_single T]
  simp only [ext, map_sum, map_smul, unit]

/-- Step 1: `(Φ ⊗ id)(T) = ∑ (K_l ⊗ 1) T (K_l ⊗ 1)*`. -/
theorem amp_kraus {Φ : Op (Fin n) →ₗ[ℂ] Op (Fin m)} {r : ℕ} {K : Fin r → Matrix (Fin m) (Fin n) ℂ}
    (h : Represents K Φ) {k : ℕ} (T : Op (Fin n × Fin k)) :
    amp Φ k T = ∑ l, (K l ⊗ₖ (1 : Op (Fin k))) * T * (K l ⊗ₖ (1 : Op (Fin k)))ᴴ := by
  have : conjSum (fun l => K l ⊗ₖ (1 : Op (Fin k))) = amp Φ k := by
    refine amp_unique Φ _ fun S E => ?_
    change ∑ l, (K l ⊗ₖ (1 : Op (Fin k))) * (S ⊗ₖ E) * (K l ⊗ₖ (1 : Op (Fin k)))ᴴ = _
    simp only [conjTranspose_kronecker, conjTranspose_one, ← mul_kronecker_mul, one_mul, mul_one]
    rw [h S]
    ext p q
    simp only [Matrix.sum_apply, kroneckerMap_apply, Finset.sum_mul]
  exact (LinearMap.congr_fun this T).symm

/-- Step 1: the third property implies the first. -/
theorem cp_of_kraus {Φ : Op (Fin n) →ₗ[ℂ] Op (Fin m)} {r : ℕ} {K : Fin r → Matrix (Fin m) (Fin n) ℂ}
    (h : Represents K Φ) : CompletelyPositive Φ := by
  intro k _ T hT
  rw [amp_kraus h]
  exact posSemidef_sum _ fun l _ => hT.mul_mul_conjTranspose_same _

/-- Step 2: the criterion for the trace, for every representation. -/
theorem trace_iff {Φ : Op (Fin n) →ₗ[ℂ] Op (Fin m)} {r : ℕ} {K : Fin r → Matrix (Fin m) (Fin n) ℂ}
    (h : Represents K Φ) : (∀ T, (Φ T).trace = T.trace) ↔ ∑ i, (K i)ᴴ * K i = 1 := by
  have e (T : Op (Fin n)) : (Φ T).trace = ((∑ i, (K i)ᴴ * K i) * T).trace := by
    rw [h, trace_sum, Finset.sum_mul, trace_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [trace_mul_comm, Matrix.mul_assoc]
  constructor
  · intro ht
    refine trace_form_injective fun T => ?_
    rw [← e, ht, one_mul]
  · intro hK T
    rw [e, hK, one_mul]

/-- `V v = ∑ K_i v ⊗ f_i`, with the standard basis `f_i` of `ℂ^r`. -/
def V {r : ℕ} (K : Fin r → Matrix (Fin m) (Fin n) ℂ) : Matrix (Fin m × Fin r) (Fin n) ℂ :=
  of fun p j => K p.2 p.1 j

theorem V_mulVec {r : ℕ} (K : Fin r → Matrix (Fin m) (Fin n) ℂ) (v : Fin n → ℂ) :
    V K *ᵥ v = ∑ i, tmul (K i *ᵥ v) (Pi.single i 1) := by
  ext ⟨a, i⟩
  simp only [Finset.sum_apply, tmul, Pi.single_apply, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  rfl

/-- Step 2: `⟨V v, V w⟩ = ⟨v, (∑ K_i* K_i) w⟩`. -/
theorem V_inner {r : ℕ} (K : Fin r → Matrix (Fin m) (Fin n) ℂ) (v w : Fin n → ℂ) :
    star (V K *ᵥ v) ⬝ᵥ (V K *ᵥ w) = star v ⬝ᵥ ((∑ i, (K i)ᴴ * K i) *ᵥ w) := by
  have : (V K)ᴴ * V K = ∑ i, (K i)ᴴ * K i := by
    ext a b
    simp only [Matrix.sum_apply, Matrix.mul_apply, Fintype.sum_prod_type, conjTranspose_apply, V,
      of_apply]
    exact Finset.sum_comm
  rw [star_mulVec, ← dotProduct_mulVec, mulVec_mulVec, this]

/-- Step 2: `tr₂ (V T V*) = ∑ K_i T K_i*`. -/
theorem V_ptr2 {r : ℕ} (K : Fin r → Matrix (Fin m) (Fin n) ℂ) (T : Op (Fin n)) :
    ptr2 (V K * T * (V K)ᴴ) = ∑ i, K i * T * (K i)ᴴ := by
  ext a b
  simp only [ptr2, of_apply, Matrix.sum_apply]
  rfl

/-- The transposition on `M₂`. -/
def transp : Op (Fin 2) →ₗ[ℂ] Op (Fin 2) := (transposeLinearEquiv (Fin 2) (Fin 2) ℂ ℂ).toLinearMap

theorem transp_apply (T : Op (Fin 2)) : transp T = Tᵀ := rfl

/-- The transposition sends states to states. -/
theorem transp_state {ρ : Op (Fin 2)} (h : IsState ρ) : IsState (transp ρ) :=
  ⟨h.pos.transpose, (trace_transpose ρ).trans h.tr⟩

/-- Step 3: for the transposition `J` exchanges the factors, so it has the eigenvalue `-1`. -/
theorem transp_not_cp : ¬ CompletelyPositive transp := by
  intro h
  have e : choi transp = exchange (Fin 2) := by
    simp only [choi, exchange, transp_apply, transpose_single]
  refine not_pos anti_ne (c := -1) (by norm_num) ?_ (e ▸ choi_pos h)
  rw [exchange_anti]
  simp

/-- ana.quantum.kraus.proof. -/
theorem kraus (Φ : Op (Fin n) →ₗ[ℂ] Op (Fin m)) :
    (CompletelyPositive Φ ↔ (choi Φ).PosSemidef) ∧
    ((choi Φ).PosSemidef ↔
      ∃ (r : ℕ) (K : Fin r → Matrix (Fin m) (Fin n) ℂ), ∀ T, Φ T = ∑ i, K i * T * (K i)ᴴ) ∧
    (∀ (r : ℕ) (K : Fin r → Matrix (Fin m) (Fin n) ℂ), (∀ T, Φ T = ∑ i, K i * T * (K i)ᴴ) →
      ((∀ T, (Φ T).trace = T.trace) ↔ ∑ i, (K i)ᴴ * K i = 1) ∧
      ((∀ T, (Φ T).trace = T.trace) → ∃ V : Matrix (Fin m × Fin r) (Fin n) ℂ,
        (∀ v w, star (V *ᵥ v) ⬝ᵥ (V *ᵥ w) = star v ⬝ᵥ w) ∧ ∀ T, Φ T = ptr2 (V * T * Vᴴ))) ∧
    (∀ T, T.PosSemidef → (transp T).PosSemidef) ∧ (∀ ρ, IsState ρ → IsState (transp ρ)) ∧
    ¬ CompletelyPositive transp := by
  refine ⟨⟨choi_pos, fun h => ?_⟩, ⟨kraus_of_choi, fun ⟨r, K, h⟩ => choi_pos (cp_of_kraus h)⟩,
    fun r K h => ⟨trace_iff h, fun ht => ⟨V K, fun v w => ?_, fun T => ?_⟩⟩,
    fun _ hT => hT.transpose, fun ρ => transp_state, transp_not_cp⟩
  · obtain ⟨r, K, hK⟩ := kraus_of_choi h
    exact cp_of_kraus hK
  · rw [V_inner, (trace_iff h).mp ht, one_mulVec]
  · rw [V_ptr2, h]

end Arche.Lessons.Quantum.Kraus
