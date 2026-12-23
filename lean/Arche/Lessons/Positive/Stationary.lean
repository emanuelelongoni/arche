import Mathlib

open Matrix Filter Topology Finset
noncomputable section
namespace Arche.Lessons.Positive.Stationary
variable {S : Type*} [Fintype S] {P : Matrix S S ℝ}

def simplex (S : Type*) [Fintype S] : Set (S → ℝ) :=
  {z | (∀ i, 0 ≤ z i) ∧ ∑ i, z i = 1}

lemma isCompact_simplex (S : Type*) [Fintype S] : IsCompact (simplex S) := by
  apply (isCompact_Icc (a := (0 : S → ℝ)) (b := 1)).of_isClosed_subset
  · change IsClosed (Set.Ici (0 : S → ℝ) ∩ {z : S → ℝ | ∑ i, z i = 1})
    exact isClosed_Ici.inter (isClosed_eq (by fun_prop) continuous_const)
  · intro z hz
    exact ⟨hz.1, fun i => (single_le_sum (f := z) (fun j _ => hz.1 j) (mem_univ i)).trans_eq hz.2⟩

def Chain (P : Matrix S S ℝ) : Prop :=
  (∀ i j, 0 ≤ P i j) ∧ ∀ i, ∑ j, P i j = 1

def mass (z : S → ℝ) := ∑ i, |z i|

lemma total (h : Chain P) (z : S → ℝ) : ∑ j, (z ᵥ* P) j = ∑ i, z i := by
  simp only [vecMul, dotProduct]
  rw [sum_comm]
  simp [← mul_sum, h.2]

lemma move (h : Chain P) {z : S → ℝ} (hz : z ∈ simplex S) :
    z ᵥ* P ∈ simplex S :=
  ⟨fun _ => sum_nonneg fun i _ => mul_nonneg (hz.1 i) (h.1 i _), (total h z).trans hz.2⟩

lemma distance {x y : S → ℝ} (hx : x ∈ simplex S) (hy : y ∈ simplex S) :
    mass (x-y) ≤ 2 := by
  calc
    _ ≤ ∑ i, (x i + y i) := sum_le_sum fun i _ => by
      simpa [abs_of_nonneg (hx.1 i), abs_of_nonneg (hy.1 i)] using abs_sub (x i) (y i)
    _ = 2 := by rw [sum_add_distrib, hx.2, hy.2]; norm_num

lemma component (x : S → ℝ) (i : S) : |x i| ≤ mass x :=
  single_le_sum (f := fun j => |x j|) (fun _ _ => abs_nonneg _) (mem_univ i)

variable [Nonempty S]

/-- lin.positive.stationary.proof-by-absolute-values -/
theorem absolute (h : Chain P) : ∃ π ∈ simplex S, π ᵥ* P = π := by
  classical
  have fixed : ∃ z : S → ℝ, z ≠ 0 ∧ z ᵥ* P = z := by
    let A := P - 1
    have kill : A *ᵥ (1 : S → ℝ) = 0 := by
      rw [show A = P - 1 from rfl, sub_mulVec, one_mulVec]
      ext i
      simp [mulVec, dotProduct, h.2]
    have singular : A.rank ≠ Fintype.card S := by
      intro hr
      have inj := (LinearMap.injective_iff_surjective (f := A.mulVecLin)).mpr
        (mulVec_surjective_iff_rank_eq_card.mpr hr)
      exact one_ne_zero (inj (show A.mulVecLin 1 = A.mulVecLin 0 by rw [map_zero]; exact kill))
    have bad : ¬ Function.Injective Aᵀ.mulVecLin := by
      intro hi
      apply singular
      rw [← rank_transpose]
      exact mulVec_surjective_iff_rank_eq_card.mp (LinearMap.injective_iff_surjective.mp hi)
    obtain ⟨z, hz, hn⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
      (mt LinearMap.ker_eq_bot.mp bad)
    change Aᵀ *ᵥ z = 0 at hz
    rw [mulVec_transpose, show A = P - 1 from rfl, vecMul_sub, vecMul_one] at hz
    exact ⟨z, hn, sub_eq_zero.mp hz⟩
  obtain ⟨z, hn, hz⟩ := fixed
  let u := fun i => |z i|
  have le : ∀ j ∈ univ, u j ≤ (u ᵥ* P) j := by
    intro j _
    change |z j| ≤ _
    rw [← congrFun hz j]
    exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => by
      simp [abs_mul, abs_of_nonneg (h.1 i j), u])
  have hu : u ᵥ* P = u := funext fun j =>
    ((sum_eq_sum_iff_of_le le).mp (total h u).symm j (mem_univ _)).symm
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hn
  have pos : 0 < ∑ j, u j := (abs_pos.mpr hi).trans_le (component z i)
  refine ⟨(∑ j, u j)⁻¹ • u, ⟨fun j => mul_nonneg (inv_nonneg.mpr pos.le)
    (abs_nonneg _), ?_⟩, by rw [smul_vecMul, hu]⟩
  simp [← mul_sum, pos.ne']

/-- lin.positive.stationary.proof-by-averaging -/
theorem averaging (h : Chain P) : ∃ π ∈ simplex S, π ᵥ* P = π := by
  classical
  let a := Classical.arbitrary S
  let μ : S → ℝ := fun i => if i = a then 1 else 0
  let x (k : ℕ) := μ ᵥ* P^k
  have step (k) : x k ᵥ* P = x (k+1) := by simp [x, pow_succ, vecMul_vecMul]
  have hx (k) : x k ∈ simplex S := by
    induction k with
    | zero => simp [x, μ, simplex]; intros; split <;> norm_num
    | succ k ih => rw [← step]; exact move h ih
  let avg (k : ℕ) := (k : ℝ)⁻¹ • ∑ i ∈ range k, x i
  have ha (k : ℕ) (hk : k ≠ 0) : avg k ∈ simplex S := by
    constructor
    · intro j
      simp only [avg, Pi.smul_apply, smul_eq_mul, Finset.sum_apply]
      exact mul_nonneg (by positivity) (sum_nonneg fun i _ => (hx i).1 j)
    · simp only [avg, Pi.smul_apply, smul_eq_mul, Finset.sum_apply, ← mul_sum]
      rw [sum_comm]
      simp [fun i => (hx i).2, hk]
  have bound (k : ℕ) : mass (avg k ᵥ* P - avg k) ≤ 2 / k := by
    have cancel : avg k ᵥ* P - avg k = (k : ℝ)⁻¹ • (x k - x 0) := by
      simp only [avg, smul_vecMul, sum_vecMul, step, ← smul_sub, ← sum_sub_distrib,
        sum_range_sub]
    rw [cancel]
    simp only [mass, Pi.smul_apply, smul_eq_mul, abs_mul, abs_inv, Nat.abs_cast, ← mul_sum]
    rw [div_eq_inv_mul]
    exact mul_le_mul_of_nonneg_left (distance (hx k) (hx 0)) (by positivity)
  obtain ⟨π, hp, φ, hs, ht⟩ := (isCompact_simplex S).tendsto_subseq
    (x := fun n => avg (n+1)) (fun n => ha _ (Nat.succ_ne_zero n))
  refine ⟨π, hp, sub_eq_zero.mp ?_⟩
  ext j
  have hc : Continuous (fun z : S → ℝ => (z ᵥ* P - z) j) := by
    simp only [Pi.sub_apply, vecMul, dotProduct]
    fun_prop
  have lim : Tendsto (fun k => (avg k ᵥ* P - avg k) j) atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    simp only [Real.norm_eq_abs]
    exact squeeze_zero (fun _ => abs_nonneg _) (fun k => (component _ j).trans (bound k))
      (tendsto_const_div_atTop_nhds_zero_nat 2)
  exact tendsto_nhds_unique (hc.continuousAt.tendsto.comp ht)
    (((tendsto_add_atTop_iff_nat 1).mpr lim).comp hs.tendsto_atTop)

end Arche.Lessons.Positive.Stationary
