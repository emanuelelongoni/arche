import Arche.Lessons.Next.N11Portraits.QuaternionBody
import Mathlib.Data.Matrix.Block
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Tactic

/-!
# The space falls into blocks of four

`x.grp.portrait.four-at-a-time.solution`, parts (a), (b) and (c). The sizes are proved for every
natural number `m`, so in particular for `m ≥ 1`.
-/

namespace Arche.Lessons.Next.N11Portraits.FourAtATime

open Matrix Module

/-! ### Part (a) -/

/-- Equal blocks along the diagonal, as a matrix with rows and columns numbered by `Fin (n * k)`. -/
def blocks {n : ℕ} (k : ℕ) (M : Matrix (Fin n) (Fin n) ℝ) :
    Matrix (Fin (n * k)) (Fin (n * k)) ℝ :=
  reindex finProdFinEquiv finProdFinEquiv (blockDiagonal fun _ : Fin k => M)

theorem blocks_mul {n : ℕ} (k : ℕ) (M N : Matrix (Fin n) (Fin n) ℝ) :
    blocks k M * blocks k N = blocks k (M * N) := by
  simp only [blocks, reindex_apply, submatrix_mul_equiv, ← blockDiagonal_mul]

theorem blocks_neg {n : ℕ} (k : ℕ) (M : Matrix (Fin n) (Fin n) ℝ) :
    blocks k (-M) = -blocks k M := by
  have h := blockDiagonal_neg fun _ : Fin k => M
  ext i j
  exact congrFun (congrFun h _) _

theorem blocks_one {n : ℕ} (k : ℕ) : blocks k (1 : Matrix (Fin n) (Fin n) ℝ) = 1 := by
  have h : blockDiagonal (fun _ : Fin k => (1 : Matrix (Fin n) (Fin n) ℝ)) = 1 := blockDiagonal_one
  rw [blocks, h, reindex_apply, submatrix_one_equiv]

/-- Part (a) of `x.grp.portrait.four-at-a-time.solution`: a real `m × m` matrix `I` with `I² = -E`
exists exactly for even `m`. -/
theorem partA (m : ℕ) : (∃ I : Matrix (Fin m) (Fin m) ℝ, I * I = -1) ↔ Even m := by
  constructor
  · rintro ⟨I, hI⟩
    have hdet : I.det ^ 2 = (-1) ^ m := by
      rw [sq, ← det_mul, hI, det_neg, det_one, mul_one, Fintype.card_fin]
    by_contra odd
    rw [(Nat.not_even_iff_odd.mp odd).neg_one_pow] at hdet
    linarith [sq_nonneg I.det]
  · intro h
    obtain ⟨k, rfl⟩ := even_iff_two_dvd.mp h
    refine ⟨blocks k !![0, -1; 1, 0], ?_⟩
    have hR : (!![0, -1; 1, 0] : Matrix (Fin 2) (Fin 2) ℝ) * !![0, -1; 1, 0] = -1 := by
      ext i j; fin_cases i <;> fin_cases j <;> simp
    rw [blocks_mul, hR, blocks_neg, blocks_one]

/-! ### Part (b) -/

/-- For a multiple of four, the blocks of `grp.portrait.quaternion-four-dimensions` are put along
the diagonal. -/
theorem existence (k : ℕ) : ∃ I J : Matrix (Fin (4 * k)) (Fin (4 * k)) ℝ,
    I * I = -1 ∧ J * J = -1 ∧ J * I = -(I * J) := by
  obtain ⟨h1, h2, h3⟩ := QuaternionBody.relations
  refine ⟨blocks k QuaternionBody.α, blocks k QuaternionBody.β, ?_, ?_, ?_⟩
  · rw [blocks_mul, h1, blocks_neg, blocks_one]
  · rw [blocks_mul, h2, blocks_neg, blocks_one]
  · rw [blocks_mul, blocks_mul, h3, blocks_neg]

section Growth

variable {V : Type*} [AddCommGroup V] [Module ℝ V] {I J : End ℝ V}

/-- `x̄x = (a² + b² + c² + d²)E` for `x = aE + bI + cJ + dK` with `K = IJ`. -/
theorem undo (hI : I * I = -1) (hJ : J * J = -1) (hJI : J * I = -(I * J)) (a b c d : ℝ) :
    (a • 1 - b • I - c • J - d • (I * J)) * (a • 1 + b • I + c • J + d • (I * J)) =
      (a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2) • (1 : End ℝ V) := by
  -- the products of `I`, `J` and `K`
  have hIK : I * (I * J) = -J := by rw [← mul_assoc, hI, neg_one_mul]
  have hKJ : (I * J) * J = -I := by rw [mul_assoc, hJ, mul_neg_one]
  have hJK : J * (I * J) = I := by rw [← mul_assoc, hJI, neg_mul, hKJ, neg_neg]
  have hKI : (I * J) * I = J := by rw [mul_assoc, hJI, mul_neg, hIK, neg_neg]
  have hKK : (I * J) * (I * J) = -1 := by rw [mul_assoc, hJK, hI]
  simp only [sub_mul, mul_add, smul_mul_smul_comm, one_mul, mul_one, hI, hJ, hJI, hIK, hKJ, hJK,
    hKI, hKK]
  module

/-- A subspace is closed if `I` and `J` map it into itself. -/
def Closed (I J : End ℝ V) (W : Submodule ℝ V) : Prop :=
  (∀ w ∈ W, I w ∈ W) ∧ ∀ w ∈ W, J w ∈ W

/-- If `v` is outside the closed subspace `W` and `xv ∈ W`, then `a = b = c = d = 0`. -/
theorem outside (hI : I * I = -1) (hJ : J * J = -1) (hJI : J * I = -(I * J))
    {W : Submodule ℝ V} (hW : Closed I J W) {v : V} (hv : v ∉ W) {a b c d : ℝ}
    (hx : a • v + b • I v + c • J v + d • I (J v) ∈ W) : a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 0 := by
  -- `x̄xv ∈ W`, since `W` is closed
  have h : (a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2) • v ∈ W := by
    have e := LinearMap.congr_fun (undo hI hJ hJI a b c d) v
    have e' : (a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2) • v =
        (a • 1 - b • I - c • J - d • (I * J) : End ℝ V)
          (a • v + b • I v + c • J v + d • I (J v)) := e.symm
    rw [e']
    exact W.sub_mem (W.sub_mem (W.sub_mem (W.smul_mem _ hx) (W.smul_mem _ (hW.1 _ hx)))
      (W.smul_mem _ (hW.2 _ hx))) (W.smul_mem _ (hW.1 _ (hW.2 _ hx)))
  -- so the number `a² + b² + c² + d²` is `0`
  have h0 : a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 = 0 := by
    by_contra hne
    exact hv ((W.smul_mem_iff hne).mp h)
  refine ⟨?_, ?_, ?_, ?_⟩ <;> refine pow_eq_zero_iff two_ne_zero |>.mp ?_ <;>
    linarith [sq_nonneg a, sq_nonneg b, sq_nonneg c, sq_nonneg d]

/-- The four vectors `v, Iv, Jv, Kv`. -/
def four (I J : End ℝ V) (v : V) : Fin 4 → V := ![v, I v, J v, I (J v)]

theorem mem_four {v w : V} : w ∈ Submodule.span ℝ (Set.range (four I J v)) ↔
    ∃ a b c d : ℝ, a • v + b • I v + c • J v + d • I (J v) = w := by
  rw [Submodule.mem_span_range_iff_exists_fun]
  constructor
  · rintro ⟨t, rfl⟩
    exact ⟨t 0, t 1, t 2, t 3, by simp [Fin.sum_univ_four, four]⟩
  · rintro ⟨a, b, c, d, rfl⟩
    exact ⟨![a, b, c, d], by simp [Fin.sum_univ_four, four]⟩

/-- `I` and `J` exchange `±v, ±Iv, ±Jv, ±Kv` among themselves, so the span of the four vectors is
closed. -/
theorem fourClosed (hI : I * I = -1) (hJ : J * J = -1) (hJI : J * I = -(I * J)) (v : V) :
    Closed I J (Submodule.span ℝ (Set.range (four I J v))) := by
  have eI (w : V) : I (I w) = -w := LinearMap.congr_fun hI w
  have eJ (w : V) : J (J w) = -w := LinearMap.congr_fun hJ w
  have eJI (w : V) : J (I w) = -I (J w) := LinearMap.congr_fun hJI w
  constructor <;> intro w hw <;> obtain ⟨a, b, c, d, rfl⟩ := mem_four.mp hw <;> rw [mem_four]
  · refine ⟨-b, a, -d, c, ?_⟩
    simp only [map_add, map_smul, eI]
    module
  · refine ⟨-c, d, a, -b, ?_⟩
    simp only [map_add, map_smul, eJ, eJI, map_neg]
    module

/-- A closed subspace that is not the whole space lies in a closed subspace with four dimensions
more. -/
theorem fourMore [FiniteDimensional ℝ V] (hI : I * I = -1) (hJ : J * J = -1)
    (hJI : J * I = -(I * J)) {W : Submodule ℝ V} (hW : Closed I J W) (hne : W ≠ ⊤) :
    ∃ W' : Submodule ℝ V, W ≤ W' ∧ Closed I J W' ∧ finrank ℝ W' = finrank ℝ W + 4 := by
  obtain ⟨v, hv⟩ : ∃ v, v ∉ W := by
    by_contra! h
    exact hne (Submodule.eq_top_iff'.mpr h)
  let S := Submodule.span ℝ (Set.range (four I J v))
  have hS : Closed I J S := fourClosed hI hJ hJI v
  -- the four vectors are independent
  have ind : LinearIndependent ℝ (four I J v) := by
    rw [Fintype.linearIndependent_iff]
    intro t ht
    have hx : t 0 • v + t 1 • I v + t 2 • J v + t 3 • I (J v) ∈ W := by
      have : t 0 • v + t 1 • I v + t 2 • J v + t 3 • I (J v) = 0 := by
        simpa [Fin.sum_univ_four, four] using ht
      rw [this]
      exact W.zero_mem
    obtain ⟨h0, h1, h2, h3⟩ := outside hI hJ hJI hW hv hx
    intro i
    fin_cases i <;> assumption
  have dimS : finrank ℝ S = 4 := by
    simpa using finrank_span_eq_card ind
  -- their span meets `W` only in `0`
  have meet : W ⊓ S = ⊥ := by
    rw [eq_bot_iff]
    rintro w ⟨hw, hwS⟩
    obtain ⟨a, b, c, d, rfl⟩ := mem_four.mp hwS
    obtain ⟨rfl, rfl, rfl, rfl⟩ := outside hI hJ hJI hW hv hw
    simp
  refine ⟨W ⊔ S, le_sup_left, ⟨?_, ?_⟩, ?_⟩
  · intro w hw
    obtain ⟨p, hp, q, hq, rfl⟩ := Submodule.mem_sup.mp hw
    rw [map_add]
    exact Submodule.add_mem_sup (hW.1 p hp) (hS.1 q hq)
  · intro w hw
    obtain ⟨p, hp, q, hq, rfl⟩ := Submodule.mem_sup.mp hw
    rw [map_add]
    exact Submodule.add_mem_sup (hW.2 p hp) (hS.2 q hq)
  · have h := Submodule.finrank_sup_add_finrank_inf_eq W S
    rwa [meet, finrank_bot, add_zero, dimS] at h

/-- After finitely many steps the whole space is reached. -/
theorem wholeSpace [FiniteDimensional ℝ V] (hI : I * I = -1) (hJ : J * J = -1)
    (hJI : J * I = -(I * J)) (W : Submodule ℝ V) (hW : Closed I J W) (h4 : 4 ∣ finrank ℝ W) :
    4 ∣ finrank ℝ V := by
  by_cases hne : W = ⊤
  · rwa [hne, finrank_top] at h4
  · obtain ⟨W', -, hW', dim⟩ := fourMore hI hJ hJI hW hne
    have bound := W'.finrank_le
    exact wholeSpace hI hJ hJI W' hW' (dim ▸ Dvd.dvd.add h4 (dvd_refl 4))
termination_by finrank ℝ V - finrank ℝ W

/-- If `I² = J² = -E` and `JI = -IJ`, then the dimension is divisible by four: start with
`W = {0}`. -/
theorem fourDivides [FiniteDimensional ℝ V] (hI : I * I = -1) (hJ : J * J = -1)
    (hJI : J * I = -(I * J)) : 4 ∣ finrank ℝ V := by
  refine wholeSpace hI hJ hJI ⊥ ⟨?_, ?_⟩ (by simp) <;> simp

end Growth

/-- Part (b) of `x.grp.portrait.four-at-a-time.solution`: real `m × m` matrices with
`I² = J² = -E` and `JI = -IJ` exist exactly if `4` divides `m`. -/
theorem partB (m : ℕ) : (∃ I J : Matrix (Fin m) (Fin m) ℝ,
    I * I = -1 ∧ J * J = -1 ∧ J * I = -(I * J)) ↔ 4 ∣ m := by
  constructor
  · rintro ⟨I, J, hI, hJ, hJI⟩
    have h := fourDivides (I := toLinAlgEquiv' I) (J := toLinAlgEquiv' J)
      (by rw [← map_mul, hI, map_neg, map_one]) (by rw [← map_mul, hJ, map_neg, map_one])
      (by rw [← map_mul, hJI, map_neg, map_mul])
    rwa [finrank_fin_fun] at h
  · rintro ⟨k, rfl⟩
    exact existence k

/-! ### Part (c) -/

/-- Part (c) of `x.grp.portrait.four-at-a-time.solution`: if `Q₈` acts on `ℝ^m` by linear maps and
`-1`, which is `a 2` in Mathlib's `QuaternionGroup 2`, fixes only the vector `0`, then `4`
divides `m`. -/
theorem partC (m : ℕ) (ρ : QuaternionGroup 2 →* End ℝ (Fin m → ℝ))
    (fix : ∀ v, ρ (.a 2) v = v → v = 0) : 4 ∣ m := by
  -- `z² = E`, so `u + zu` is fixed by `z`; hence `z = -E`
  have hz : ρ (.a 2) = -1 := by
    have hzz : ρ (.a 2) * ρ (.a 2) = 1 := by
      rw [← map_mul, show (.a 2 * .a 2 : QuaternionGroup 2) = 1 by decide, map_one]
    refine LinearMap.ext fun u => ?_
    have h : u + ρ (.a 2) u = 0 := fix _ (by
      have e : ρ (.a 2) (ρ (.a 2) u) = u := LinearMap.congr_fun hzz u
      rw [map_add, e, add_comm])
    exact (neg_eq_of_add_eq_zero_right h).symm
  -- `I` and `J` belong to `i = a 1` and `j = xa 0`
  have h := fourDivides (I := ρ (.a 1)) (J := ρ (.xa 0))
    (by rw [← map_mul, show (.a 1 * .a 1 : QuaternionGroup 2) = .a 2 by decide, hz])
    (by rw [← map_mul, show (.xa 0 * .xa 0 : QuaternionGroup 2) = .a 2 by decide, hz])
    (by rw [← map_mul, show (.xa 0 * .a 1 : QuaternionGroup 2) = .a 2 * (.a 1 * .xa 0) by decide,
          map_mul, map_mul, hz]; exact LinearMap.ext fun _ => rfl)
  rwa [finrank_fin_fun] at h

/-- `x.grp.portrait.four-at-a-time.solution`: parts (a), (b) and (c). -/
theorem fourAtATime (m : ℕ) :
    ((∃ I : Matrix (Fin m) (Fin m) ℝ, I * I = -1) ↔ Even m) ∧
    ((∃ I J : Matrix (Fin m) (Fin m) ℝ, I * I = -1 ∧ J * J = -1 ∧ J * I = -(I * J)) ↔ 4 ∣ m) ∧
    ∀ ρ : QuaternionGroup 2 →* End ℝ (Fin m → ℝ), (∀ v, ρ (.a 2) v = v → v = 0) → 4 ∣ m :=
  ⟨partA m, partB m, partC m⟩

end Arche.Lessons.Next.N11Portraits.FourAtATime
