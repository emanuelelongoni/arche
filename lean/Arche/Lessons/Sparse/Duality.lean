import Arche.Lessons.Sparse.Shared
import Mathlib.Analysis.Convex.Cone.Extension
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.DotProduct
import Mathlib.LinearAlgebra.Dual.Lemmas

/-! `ana.sparse.duality`: certificates for a smallest sum. -/

namespace Arche.Lessons.Sparse.Duality

open Finset Matrix Shared Filter Topology

variable {m n : ℕ}

/-- The product of the column `a_i` with `w`. -/
def prod (A : Matrix (Fin m) (Fin n) ℝ) (w : Fin m → ℝ) (i : Fin n) : ℝ := ∑ k, A k i * w k

/-- `w` is a certificate for `x`: its products with the columns are the signs of the entries of
`x` on the support, and at most one in absolute value elsewhere. -/
def Certificate (A : Matrix (Fin m) (Fin n) ℝ) (x : Fin n → ℝ) (w : Fin m → ℝ) : Prop :=
  (∀ i ∈ supp x, prod A w i = x i / |x i|) ∧ ∀ i ∉ supp x, |prod A w i| ≤ 1

/-- `⟨Aᵀw, z⟩ = ⟨w, Az⟩`. -/
lemma prod_sum (A : Matrix (Fin m) (Fin n) ℝ) (w : Fin m → ℝ) (z : Fin n → ℝ) :
    ∑ i, prod A w i * z i = ∑ k, w k * (A *ᵥ z) k := by
  simp only [prod, mulVec, dotProduct, mul_sum, sum_mul]
  rw [sum_comm]
  exact sum_congr rfl fun j _ => sum_congr rfl fun k _ => by ring

lemma sign_mul {a : ℝ} (h : a ≠ 0) : a / |a| * a = |a| := by
  rw [div_mul_eq_mul_div, div_eq_iff (abs_ne_zero.mpr h), abs_mul_abs_self]

lemma abs_sign {a : ℝ} (h : a ≠ 0) : abs (a / |a|) = 1 := by
  rw [abs_div, abs_abs, div_self (abs_ne_zero.mpr h)]

lemma zero_off {x : Fin n → ℝ} {i : Fin n} (h : i ∉ supp x) : x i = 0 := by
  simpa [mem_supp] using h

variable {A : Matrix (Fin m) (Fin n) ℝ} {x : Fin n → ℝ} {w : Fin m → ℝ}

lemma Certificate.abs_le (h : Certificate A x w) (i : Fin n) : |prod A w i| ≤ 1 := by
  by_cases hi : i ∈ supp x
  · rw [h.1 i hi, abs_sign (mem_supp.mp hi)]
  · exact h.2 i hi

/-- The products of `u = Aᵀw` with all solutions are the sum for `x`. -/
lemma Certificate.value (h : Certificate A x w) {z : Fin n → ℝ} (hz : A *ᵥ z = A *ᵥ x) :
    ∑ i, prod A w i * z i = l1 x := by
  rw [prod_sum, hz, ← prod_sum]
  refine sum_congr rfl fun i _ => ?_
  by_cases hi : i ∈ supp x
  · rw [h.1 i hi, sign_mul (mem_supp.mp hi)]
  · simp [zero_off hi]

lemma Certificate.term (h : Certificate A x w) (z : Fin n → ℝ) (i : Fin n) :
    prod A w i * z i ≤ |z i| := by
  refine (le_abs_self _).trans ?_
  rw [abs_mul]
  exact mul_le_of_le_one_left (abs_nonneg _) (h.abs_le i)

/-- Step 1: a certificate proves the bound. -/
lemma bound (h : Certificate A x w) {z : Fin n → ℝ} (hz : A *ᵥ z = A *ᵥ x) : l1 x ≤ l1 z := by
  rw [← h.value hz]
  exact sum_le_sum fun i _ => h.term z i

/-- Step 2, first half: a strict certificate forces every solution with the smallest sum to be
zero outside the support. -/
lemma zero_outside (h : Certificate A x w) (hs : ∀ i ∉ supp x, |prod A w i| < 1)
    {z : Fin n → ℝ} (hz : A *ᵥ z = A *ᵥ x) (he : l1 z = l1 x) : ∀ i ∉ supp x, z i = 0 := by
  intro i hi
  have h0 : ∑ i, (|z i| - prod A w i * z i) = 0 := by
    rw [sum_sub_distrib, h.value hz, sub_eq_zero]
    exact he
  have hi0 := (sum_eq_zero_iff_of_nonneg fun j _ => sub_nonneg.mpr (h.term z j)).mp h0 i
    (mem_univ i)
  by_contra hne
  have : prod A w i * z i < |z i| := by
    refine (le_abs_self _).trans_lt ?_
    rw [abs_mul]
    exact mul_lt_of_lt_one_left (abs_pos.mpr hne) (hs i hi)
  linarith

/-- Step 2: a strict certificate and independence prove uniqueness. -/
lemma unique (h : Certificate A x w) (hs : ∀ i ∉ supp x, |prod A w i| < 1)
    (hi : LinearIndependent ℝ fun j : supp x => fun k => A k j)
    {z : Fin n → ℝ} (hne : z ≠ x) (hz : A *ᵥ z = A *ᵥ x) : l1 x < l1 z := by
  refine (bound h hz).lt_of_ne fun he => hne ?_
  have hz0 := zero_outside h hs hz he.symm
  have rel : ∑ j : supp x, (z j - x j) • (fun k => A k j) = 0 := by
    rw [Finset.sum_coe_sort (supp x) fun j => (z j - x j) • fun k => A k j]
    funext k
    have hk := congrFun hz k
    rw [← sub_eq_zero] at hk
    simp only [mulVec, dotProduct, ← sum_sub_distrib] at hk
    rw [Finset.sum_apply, Pi.zero_apply, ← hk]
    rw [← sum_subset (subset_univ (supp x)) fun j _ hj => by simp [hz0 j hj, zero_off hj]]
    exact sum_congr rfl fun j _ => by simp only [Pi.smul_apply, smul_eq_mul]; ring
  have hc := Fintype.linearIndependent_iff.mp hi (fun j => z j - x j) rel
  funext j
  by_cases hj : j ∈ supp x
  · exact sub_eq_zero.mp (hc ⟨j, hj⟩)
  · rw [hz0 j hj, zero_off hj]

/-- For small `t > 0` the entries `x_i + t h_i` on the support keep their signs, so the sum
changes by a linear amount. -/
lemma small_step (x h : Fin n → ℝ) : ∃ t : ℝ, 0 < t ∧
    l1 (x + t • h) = l1 x + t * ∑ i ∈ supp x, x i / |x i| * h i + t * ∑ i ∈ (supp x)ᶜ, |h i| := by
  have ev : ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ i ∈ supp x, t * |h i| < |x i| := by
    rw [Filter.eventually_all_finset]
    intro i hi
    have ht : Tendsto (fun t : ℝ => t * |h i|) (𝓝 0) (𝓝 0) :=
      (continuous_id.mul continuous_const).tendsto' 0 0 (by simp)
    exact (ht.eventually_lt_const (abs_pos.mpr (mem_supp.mp hi))).filter_mono nhdsWithin_le_nhds
  obtain ⟨t, hsmall, ht⟩ := (ev.and self_mem_nhdsWithin).exists
  have ht : 0 < t := ht
  refine ⟨t, ht, ?_⟩
  have h1 : l1 x = ∑ i ∈ supp x, |x i| := by
    rw [l1, ← sum_subset (subset_univ (supp x)) fun i _ hi => by simp [zero_off hi]]
  rw [h1, l1, ← sum_add_sum_compl (supp x), mul_sum, mul_sum, ← sum_add_distrib]
  congr 1
  · refine sum_congr rfl fun i hi => ?_
    have hs := hsmall i hi
    have hth : |t * h i| < |x i| := by rwa [abs_mul, abs_of_pos ht]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rcases lt_or_gt_of_ne (mem_supp.mp hi) with hx | hx
    · rw [abs_of_neg hx] at hth ⊢
      rw [abs_of_neg (by linarith [le_abs_self (t * h i)]), div_neg, div_self hx.ne]
      ring
    · rw [abs_of_pos hx] at hth ⊢
      rw [abs_of_pos (by linarith [neg_abs_le (t * h i)]), div_self hx.ne']
      ring
  · refine sum_congr rfl fun i hi => ?_
    simp [zero_off (mem_compl.mp hi), abs_mul, abs_of_pos ht]

/-- Step 3: the inequality on the kernel. -/
lemma on_kernel (hmin : ∀ z, A *ᵥ z = A *ᵥ x → l1 x ≤ l1 z) {h : Fin n → ℝ} (hh : A *ᵥ h = 0) :
    -∑ i ∈ supp x, x i / |x i| * h i ≤ ∑ i ∈ (supp x)ᶜ, |h i| := by
  obtain ⟨t, ht, e⟩ := small_step x h
  have := hmin (x + t • h) (by rw [mulVec_add, mulVec_smul, hh, smul_zero, add_zero])
  rw [e] at this
  have : 0 ≤ t * (∑ i ∈ supp x, x i / |x i| * h i + ∑ i ∈ (supp x)ᶜ, |h i|) := by linarith
  linarith [nonneg_of_mul_nonneg_right this ht]

/-- The end of Step 4: a vector perpendicular to the kernel is `Aᵀw`, because the space of the
vectors `Aᵀw` and the space of the vectors perpendicular to the kernel have equal dimensions. -/
lemma mem_rows {u : Fin n → ℝ} (hu : ∀ h, A *ᵥ h = 0 → u ⬝ᵥ h = 0) : ∃ w, prod A w = u := by
  let K := LinearMap.ker A.mulVecLin
  let P := K.dualAnnihilator.map (dotProductEquiv ℝ (Fin n)).symm.toLinearMap
  have memP : ∀ v, v ∈ P ↔ ∀ h, A *ᵥ h = 0 → v ⬝ᵥ h = 0 := by
    intro v
    rw [Submodule.mem_map_equiv, LinearEquiv.symm_symm, Submodule.mem_dualAnnihilator]
    rfl
  have hpw : ∀ w, Aᵀ *ᵥ w = prod A w := fun w => rfl
  have hle : LinearMap.range Aᵀ.mulVecLin ≤ P := by
    rintro _ ⟨w, rfl⟩
    rw [memP]
    intro h hh
    change ∑ i, prod A w i * h i = 0
    rw [prod_sum, hh]
    simp
  have hdim : Module.finrank ℝ (LinearMap.range Aᵀ.mulVecLin) = Module.finrank ℝ P := by
    have h1 : Module.finrank ℝ (LinearMap.range Aᵀ.mulVecLin) =
        Module.finrank ℝ (LinearMap.range A.mulVecLin) := by
      rw [finrank_range_mulVecLin, finrank_range_mulVecLin, rank_transpose]
    have h2 := A.mulVecLin.finrank_range_add_finrank_ker
    have h3 := Subspace.finrank_add_finrank_dualAnnihilator_eq K
    have h4 : Module.finrank ℝ P = Module.finrank ℝ K.dualAnnihilator :=
      LinearEquiv.finrank_map_eq _ _
    change _ + Module.finrank ℝ K = _ at h2
    omega
  have : u ∈ LinearMap.range Aᵀ.mulVecLin := by
    rw [Submodule.eq_of_le_of_finrank_eq hle hdim]
    exact (memP u).mpr hu
  obtain ⟨w, hw⟩ := this
  exact ⟨w, (hpw w).symm.trans hw⟩

/-- Step 4: the certificate exists, by the theorem of Hahn and Banach. -/
lemma exists_certificate (hmin : ∀ z, A *ᵥ z = A *ᵥ x → l1 x ≤ l1 z) :
    ∃ w, Certificate A x w := by
  let f : (Fin n → ℝ) →ₗ[ℝ] ℝ := -∑ i ∈ supp x, (x i / |x i|) • LinearMap.proj i
  have hf : ∀ h, f h = -∑ i ∈ supp x, x i / |x i| * h i := fun h => by simp [f]
  let p : (Fin n → ℝ) → ℝ := fun h => ∑ i ∈ (supp x)ᶜ, |h i|
  let U := LinearMap.ker A.mulVecLin
  obtain ⟨F, hF, hFp⟩ := exists_extension_of_le_sublinear ⟨U, f.domRestrict U⟩ p
    (fun c hc h => by simp [p, abs_mul, abs_of_pos hc, mul_sum])
    (fun h k => by
      simp only [p, ← sum_add_distrib]
      exact sum_le_sum fun i _ => abs_add_le _ _)
    (fun h => (hf h).le.trans (on_kernel hmin h.2))
  have hFU : ∀ h, A *ᵥ h = 0 → F h = f h := fun h hh => hF ⟨h, hh⟩
  let c : Fin n → ℝ := fun i => F (Pi.single i 1)
  have hFc : ∀ h, F h = ∑ i, c i * h i := by
    intro h
    conv_lhs => rw [← Finset.univ_sum_single h, map_sum]
    refine sum_congr rfl fun i _ => ?_
    have : Pi.single i (h i) = h i • (Pi.single i 1 : Fin n → ℝ) := by
      rw [← Pi.single_smul, smul_eq_mul, mul_one]
    rw [this, map_smul, smul_eq_mul, mul_comm]
  have hps : ∀ i, p (Pi.single i 1) = if i ∈ supp x then 0 else 1 := by
    intro i
    have : ∀ j, |(Pi.single i 1 : Fin n → ℝ) j| = if j = i then 1 else 0 := by
      intro j
      by_cases hj : j = i <;> simp [hj]
    simp only [p, this, sum_ite_eq', mem_compl]
    split_ifs <;> simp_all
  have hcp : ∀ i, |c i| ≤ if i ∈ supp x then 0 else 1 := by
    intro i
    rw [abs_le', ← hps]
    refine ⟨hFp _, ?_⟩
    have := hFp (-Pi.single i 1)
    rw [map_neg] at this
    exact this.trans_eq (sum_congr rfl fun j _ => by rw [Pi.neg_apply, abs_neg])
  have hc0 : ∀ i ∈ supp x, c i = 0 := fun i hi =>
    abs_nonpos_iff.mp (by simpa [hi] using hcp i)
  have hc1 : ∀ i ∉ supp x, |c i| ≤ 1 := fun i hi => by simpa [hi] using hcp i
  let u : Fin n → ℝ := fun i => if i ∈ supp x then x i / |x i| else c i
  have hu : ∀ h, A *ᵥ h = 0 → u ⬝ᵥ h = 0 := by
    intro h hh
    have e : u ⬝ᵥ h = F h - f h := by
      rw [hFc, hf, sub_neg_eq_add, dotProduct, ← sum_add_sum_compl (supp x),
        ← sum_add_sum_compl (supp x) fun i => c i * h i,
        sum_eq_zero (s := supp x) (f := fun i => c i * h i) fun i hi => by rw [hc0 i hi, zero_mul],
        zero_add, add_comm]
      congr 1
      · exact sum_congr rfl fun i hi => by simp only [u, ite_eq_right (mem_compl.mp hi)]
      · exact sum_congr rfl fun i hi => by simp only [u, ite_eq_left hi]
    rw [e, hFU h hh, sub_self]
  obtain ⟨w, hw⟩ := mem_rows hu
  refine ⟨w, fun i hi => ?_, fun i hi => ?_⟩
  · rw [hw]; simp only [u, ite_eq_left hi]
  · rw [hw]; simpa only [u, ite_eq_right hi] using hc1 i hi

/-- `ana.sparse.duality.proof`. (a) The sum of `x` is least among the vectors with the same
measurements if and only if there is a certificate. (b) A certificate that is strict outside the
support, with independent columns on the support, makes `x` the only vector with the least sum. -/
theorem duality (A : Matrix (Fin m) (Fin n) ℝ) (x : Fin n → ℝ) :
    ((∀ z, A *ᵥ z = A *ᵥ x → l1 x ≤ l1 z) ↔
      ∃ w : Fin m → ℝ, (∀ i ∈ supp x, ∑ k, A k i * w k = x i / |x i|) ∧
        ∀ i ∉ supp x, |∑ k, A k i * w k| ≤ 1) ∧
    ((∃ w : Fin m → ℝ, (∀ i ∈ supp x, ∑ k, A k i * w k = x i / |x i|) ∧
        ∀ i ∉ supp x, |∑ k, A k i * w k| < 1) →
      LinearIndependent ℝ (fun j : supp x => fun k => A k j) →
      ∀ z, z ≠ x → A *ᵥ z = A *ᵥ x → l1 x < l1 z) :=
  ⟨⟨exists_certificate, fun ⟨_, hw⟩ _ hz => bound hw hz⟩,
    fun ⟨_, h1, h2⟩ hi _ hne hz => unique ⟨h1, fun i hi => (h2 i hi).le⟩ h2 hi hne hz⟩

end Arche.Lessons.Sparse.Duality
