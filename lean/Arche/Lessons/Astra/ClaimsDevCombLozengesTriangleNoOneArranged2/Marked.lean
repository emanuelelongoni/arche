import Arche.Lessons.Astra.ClaimsDevCombLozengesTriangleNoOneArranged2.Slice

/-! Mark a single site on a line to read off its occupation probability. -/

namespace Arche.Lessons.Astra.ClaimsDevCombLozengesTriangleNoOneArranged2.Marked

open Finset Arche.Lessons.Astra.ClaimsDevCombLozengesTriangleNoOneArranged2.Uniform Slice Shared Spectral HahnDefs Labels Concentration
open scoped Classical Topology
noncomputable section

open Matrix hiding J

variable {n t : ℕ}

theorem mask_mul (C : Matrix (Fin n) (Fin n) ℝ) (W : Matrix (Fin n) ↥(sites n) ℝ)
    (A : Set ℤ) :
    masked A (C * W) = C * masked A W := by
  ext i z
  by_cases h : z.val ∈ A <;> simp [Matrix.mul_apply,masked,h]

/-- At one site the perturbation has rank at most one. -/
theorem rank_one (W : Matrix (Fin n) ↥(sites n) ℝ) (z : ↥(sites n)) (s : ℝ) :
    let D := masked {z.val} W
    (1 + s • (D * Dᵀ)).det = 1 + s * ∑ i, W i z ^ 2 := by
  intro D
  let u := fun i => W i z
  have eq : s • (D * Dᵀ) = replicateCol Unit (s • u) * replicateRow Unit u := by
    ext i j
    rw [Matrix.smul_apply,Matrix.mul_apply,sum_eq_single z, Matrix.mul_apply]
    · simp [D,masked,u,mul_assoc]
    · intro w _ hw
      simp [D,masked,hw]
    · simp
  rw [eq,det_one_add_replicateCol_mul_replicateRow]
  simp only [dotProduct,Pi.smul_apply,smul_eq_mul,mul_sum]
  congr 1
  exact sum_congr rfl fun i _ => by dsimp [u]; ring

theorem determinant (ht : t ≤ n+n) {v : Vectors n t} (ho : ortho v)
    {C : Matrix (Fin n) (Fin n) ℝ} (hC : Uniform.columns n (cutWeight n t) = C * low v)
    (z : ↥(sites n)) :
    ∃ c : ℝ, ∀ s : ℝ, (cut n t {z.val} s).det = c * (1 + s * ∑ i, low v i z ^ 2) := by
  obtain ⟨k,hk⟩ := decomposition ht {z.val}
  let W := low v
  let D := masked {z.val} W
  refine ⟨k * (C.det * C.det), fun s => ?_⟩
  have he : C * W * (C * W)ᵀ + s • (C * D * (C * D)ᵀ) =
      C * (1 + s • (D * Dᵀ)) * Cᵀ := by
    have hg : W * Wᵀ = 1 := gram ht ho
    rw [transpose_mul,transpose_mul,← hg]
    simp only [Matrix.mul_add,Matrix.add_mul,Matrix.mul_smul,Matrix.smul_mul,Matrix.mul_assoc]
  rw [hk,hC,mask_mul,he,det_mul,det_mul,det_transpose,rank_one W z]
  dsimp only [W]
  ring

theorem single (x : ℤ) (T : Hex n) :
    hits t {x} T = if x ∈ Arche.Lessons.Astra.ClaimsDevCombLozengesTriangleNoOneArranged1.Columns.walker_positions n t T.val
      then 1 else 0 := by
  simp only [hits,card_filter,Set.mem_singleton_iff,sum_ite_eq']

/-- The expected number of walkers at a single site is its diagonal
orthogonal projection onto the first n rows. -/
theorem one_site (hn : 0 < n) (ht : t ≤ n+n) {v : Vectors n t} (ho : ortho v)
    {C : Matrix (Fin n) (Fin n) ℝ} (hC : Uniform.columns n (cutWeight n t) = C * low v)
    (z : ↥(sites n)) :
    mean (hits (n := n) t {z.val}) = ∑ i, low v i z ^ 2 := by
  obtain ⟨fin,ne⟩ := sample n hn
  let _ := Fintype.ofFinite (Hex n)
  obtain ⟨c,hc⟩ := determinant ht ho hC z
  have he (s : ℝ) :
      ∑ T : Hex n, (1+s)^hits t {z.val} T = c * (1 + s * ∑ i, low v i z ^ 2) :=
    (generating hn ht {z.val} s).trans (hc s)
  have hc' : (Fintype.card (Hex n) : ℝ) = c := by simpa using he 0
  have e := he 1
  have hs (T : Hex n) :
      ((1:ℝ)+1)^hits t {z.val} T = 1 + (hits t {z.val} T : ℝ) := by
    rw [single]
    split <;> norm_num
  have hpos : (Fintype.card (Hex n) : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  rw [← hc'] at e
  simp only [hs,sum_add_distrib,sum_const,card_univ,nsmul_eq_mul,mul_one,one_mul] at e
  rw [mean,finsum_eq_sum_of_fintype,Nat.card_eq_fintype_card,div_eq_iff hpos]
  linarith

end

end Arche.Lessons.Astra.ClaimsDevCombLozengesTriangleNoOneArranged2.Marked
