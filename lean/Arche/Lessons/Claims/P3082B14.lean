import Mathlib

/-!
Certificates for claims of the inquiry on singular values (batch P3082B14).
-/

namespace Arche.Lessons.Claims.P3082B14

open scoped Matrix RealInnerProductSpace
open Matrix Module

/-! ### Two planes -/

/-- A basis of each of two planes, the images under the projection being perpendicular. -/
lemma two_bases {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    (E F : Submodule ℝ V) (hE : finrank ℝ E = 2) (hF : finrank ℝ F = 2) :
    ∃ (e : OrthonormalBasis (Fin 2) ℝ E) (f : OrthonormalBasis (Fin 2) ℝ F),
      ⟪(e 0 : V), (f 1 : V)⟫ = 0 ∧ ⟪(e 1 : V), (f 0 : V)⟫ = 0 := by
  set T : E →ₗ[ℝ] F := (F.orthogonalProjectionOnto.toLinearMap).comp E.subtype with hT
  have hsym : (LinearMap.adjoint T ∘ₗ T).IsSymmetric := T.isSymmetric_adjoint_comp_self
  set e := hsym.eigenvectorBasis hE with he
  have horth : ∀ i j, i ≠ j → ⟪T (e i), T (e j)⟫ = 0 := by
    intro i j hij
    rw [← LinearMap.adjoint_inner_right]
    have : LinearMap.adjoint T (T (e j)) = (hsym.eigenvalues hE j : ℝ) • e j := by
      exact hsym.apply_eigenvectorBasis hE j
    rw [this, inner_smul_right, e.inner_eq_zero hij, mul_zero]
  have hF' : finrank ℝ F = Fintype.card (Fin 2) := by simpa using hF
  set f := InnerProductSpace.gramSchmidtOrthonormalBasis hF' (fun i => T (e i)) with hf
  have hgs : ∀ i, InnerProductSpace.gramSchmidt ℝ (fun i => T (e i)) i = T (e i) := by
    intro i
    have := InnerProductSpace.gramSchmidt_of_orthogonal ℝ (f := fun i => T (e i))
      (fun a b hab => horth a b hab)
    exact congrFun this i
  have key : ∀ i j, i ≠ j → ⟪T (e i), f j⟫ = 0 := by
    intro i j hij
    by_cases h0 : T (e i) = 0
    · rw [h0, inner_zero_left]
    · have hn : InnerProductSpace.gramSchmidtNormed ℝ (fun i => T (e i)) i ≠ 0 := by
        rw [InnerProductSpace.gramSchmidtNormed, hgs]
        refine smul_ne_zero ?_ h0
        simpa using h0
      have hfi : f i = InnerProductSpace.gramSchmidtNormed ℝ (fun i => T (e i)) i :=
        InnerProductSpace.gramSchmidtOrthonormalBasis_apply hF' hn
      have : T (e i) = (‖T (e i)‖ : ℝ) • f i := by
        rw [hfi, InnerProductSpace.gramSchmidtNormed, hgs, smul_smul]
        change _ = (‖T (e i)‖ * ‖T (e i)‖⁻¹) • T (e i)
        rw [mul_inv_cancel₀ (norm_ne_zero_iff.mpr h0), one_smul]
      rw [this, inner_smul_left, f.inner_eq_zero hij, mul_zero]
  have proj : ∀ (x : E) (y : F), ⟪(x : V), (y : V)⟫ = ⟪T x, y⟫ := by
    intro x y
    have := F.starProjection_inner_eq_zero (x : V) (y : V) y.2
    rw [inner_sub_left, sub_eq_zero] at this
    rw [this]
    rfl
  refine ⟨e, f, ?_, ?_⟩
  · rw [proj]; exact key 0 1 (by decide)
  · rw [proj]; exact key 1 0 (by decide)

/-- The plane of all `(x, y, 0, 0)`. -/
def planeE : Submodule ℝ (EuclideanSpace ℝ (Fin 4)) where
  carrier := {v | v 2 = 0 ∧ v 3 = 0}
  add_mem' := by
    rintro a b ⟨h1, h2⟩ ⟨h3, h4⟩
    exact ⟨by simp [h1, h3], by simp [h2, h4]⟩
  zero_mem' := by simp
  smul_mem' := by
    rintro c a ⟨h1, h2⟩
    exact ⟨by simp [h1], by simp [h2]⟩

/-- The plane of all `(x, y, x, y)`. -/
def planeF : Submodule ℝ (EuclideanSpace ℝ (Fin 4)) where
  carrier := {v | v 2 = v 0 ∧ v 3 = v 1}
  add_mem' := by
    rintro a b ⟨h1, h2⟩ ⟨h3, h4⟩
    exact ⟨by simp [h1, h3], by simp [h2, h4]⟩
  zero_mem' := by simp
  smul_mem' := by
    rintro c a ⟨h1, h2⟩
    exact ⟨by simp [h1], by simp [h2]⟩

lemma finrank_planeE : finrank ℝ planeE = 2 := by
  let φ : (Fin 2 → ℝ) ≃ₗ[ℝ] planeE :=
    { toFun := fun p => ⟨!₂[p 0, p 1, 0, 0], by constructor <;> simp⟩
      map_add' := fun p q => by
        apply Subtype.ext; ext i; fin_cases i <;> simp
      map_smul' := fun c p => by
        apply Subtype.ext; ext i; fin_cases i <;> simp
      invFun := fun v => ![(v : EuclideanSpace ℝ (Fin 4)) 0, (v : EuclideanSpace ℝ (Fin 4)) 1]
      left_inv := fun p => by ext i; fin_cases i <;> simp
      right_inv := fun v => by
        obtain ⟨v, h2, h3⟩ := v
        apply Subtype.ext; ext i; fin_cases i <;> simp [h2, h3] }
  rw [← φ.finrank_eq, finrank_fin_fun]

lemma finrank_planeF : finrank ℝ planeF = 2 := by
  let φ : (Fin 2 → ℝ) ≃ₗ[ℝ] planeF :=
    { toFun := fun p => ⟨!₂[p 0, p 1, p 0, p 1], by constructor <;> simp⟩
      map_add' := fun p q => by
        apply Subtype.ext; ext i; fin_cases i <;> simp
      map_smul' := fun c p => by
        apply Subtype.ext; ext i; fin_cases i <;> simp
      invFun := fun v => ![(v : EuclideanSpace ℝ (Fin 4)) 0, (v : EuclideanSpace ℝ (Fin 4)) 1]
      left_inv := fun p => by ext i; fin_cases i <;> simp
      right_inv := fun v => by
        obtain ⟨v, h2, h3⟩ := v
        apply Subtype.ext; ext i; fin_cases i <;> simp [h2, h3] }
  rw [← φ.finrank_eq, finrank_fin_fun]

lemma proj_length (v : EuclideanSpace ℝ (Fin 4)) (hv : v ∈ planeE) :
    ‖planeF.starProjection v‖ = ‖v‖ / Real.sqrt 2 := by
  obtain ⟨h2, h3⟩ := hv
  set w : EuclideanSpace ℝ (Fin 4) := !₂[v 0 / 2, v 1 / 2, v 0 / 2, v 1 / 2] with hw
  have hp : planeF.starProjection v = w := by
    apply Submodule.eq_starProjection_of_mem_orthogonal
    · constructor <;> simp [hw]
    · rw [Submodule.mem_orthogonal]
      rintro u ⟨u2, u3⟩
      rw [PiLp.inner_apply]
      simp [Fin.sum_univ_four, hw, h2, h3, u2, u3]
      ring
  rw [hp, eq_div_iff (by positivity), EuclideanSpace.norm_eq, EuclideanSpace.norm_eq,
    ← Real.sqrt_mul (by positivity)]
  congr 1
  simp [Fin.sum_univ_four, hw, h2, h3]
  ring

/-- `two-planes-two-angles`. -/
theorem two_planes_two_angles :
    (∀ E F : Submodule ℝ (EuclideanSpace ℝ (Fin 4)), finrank ℝ E = 2 → finrank ℝ F = 2 →
      ∃ (e : OrthonormalBasis (Fin 2) ℝ E) (f : OrthonormalBasis (Fin 2) ℝ F),
        ⟪(e 0 : EuclideanSpace ℝ (Fin 4)), (f 1 : EuclideanSpace ℝ (Fin 4))⟫ = 0 ∧
        ⟪(e 1 : EuclideanSpace ℝ (Fin 4)), (f 0 : EuclideanSpace ℝ (Fin 4))⟫ = 0) ∧
    (∃ E F : Submodule ℝ (EuclideanSpace ℝ (Fin 4)),
      (∀ v, v ∈ E ↔ v 2 = 0 ∧ v 3 = 0) ∧ (∀ v, v ∈ F ↔ v 2 = v 0 ∧ v 3 = v 1) ∧
      finrank ℝ E = 2 ∧ finrank ℝ F = 2 ∧
      ∀ v ∈ E, ‖F.starProjection v‖ = ‖v‖ / Real.sqrt 2) :=
  ⟨fun E F hE hF => two_bases E F hE hF,
    planeE, planeF, fun _ => Iff.rfl, fun _ => Iff.rfl, finrank_planeE, finrank_planeF,
    proj_length⟩

/-! ### All images equally long -/

lemma sum_sq_images {n : ℕ} (L : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n))
    (b c : OrthonormalBasis (Fin n) ℝ (EuclideanSpace ℝ (Fin n))) :
    ∑ j, ‖L (b j)‖ ^ 2 = ∑ j, ‖L (c j)‖ ^ 2 := by
  have h : ∀ b : OrthonormalBasis (Fin n) ℝ (EuclideanSpace ℝ (Fin n)),
      ∑ j, ‖L (b j)‖ ^ 2
        = ∑ i, ‖LinearMap.adjoint L (EuclideanSpace.basisFun (Fin n) ℝ i)‖ ^ 2 := by
    intro b
    set s := EuclideanSpace.basisFun (Fin n) ℝ
    have h1 : ∀ j, ‖L (b j)‖ ^ 2 = ∑ i, ⟪LinearMap.adjoint L (s i), b j⟫ ^ 2 := by
      intro j
      rw [← s.sum_sq_inner_right (L (b j))]
      exact Finset.sum_congr rfl fun i _ => by rw [LinearMap.adjoint_inner_left]
    simp_rw [h1]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => b.sum_sq_inner_left _
  rw [h b, h c]

lemma equal_lengths {n : ℕ} (hn : 1 ≤ n)
    (L : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n)) :
    ∃ w : OrthonormalBasis (Fin n) ℝ (EuclideanSpace ℝ (Fin n)),
      ∀ i j, ‖L (w i)‖ = ‖L (w j)‖ := by
  classical
  set s := EuclideanSpace.basisFun (Fin n) ℝ with hs
  set S : ℝ := ∑ j, ‖L (s j)‖ ^ 2 with hS
  set r : ℝ := Real.sqrt (S / n) with hr
  have hnr : (0 : ℝ) < n := by exact_mod_cast hn
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hr2 : (n : ℝ) * r ^ 2 = S := by
    rw [hr, Real.sq_sqrt (div_nonneg hS0 hnr.le)]; field_simp
  have hr0 : 0 ≤ r := Real.sqrt_nonneg _
  let count : OrthonormalBasis (Fin n) ℝ (EuclideanSpace ℝ (Fin n)) → ℕ :=
    fun w => (Finset.univ.filter fun j => ‖L (w j)‖ = r).card
  have hfin : (Set.range count).Finite := by
    refine (Set.finite_Iic n).subset ?_
    rintro _ ⟨w, rfl⟩
    exact (Finset.card_le_univ _).trans (by simp)
  obtain ⟨m, ⟨w, hw⟩, hmax⟩ := Set.exists_max_image (Set.range count) id hfin ⟨_, s, rfl⟩
  have hmax' : ∀ w', count w' ≤ count w := fun w' => by
    rw [hw]; exact hmax _ ⟨w', rfl⟩
  suffices h : ∀ j, ‖L (w j)‖ = r from ⟨w, fun i j => by rw [h i, h j]⟩
  by_contra hcon
  push Not at hcon
  have hsum : ∑ j, ‖L (w j)‖ ^ 2 = ∑ _j : Fin n, r ^ 2 := by
    rw [sum_sq_images L w s]
    simp [← hS, ← hr2]
  have hlt : ∃ i, ‖L (w i)‖ < r := by
    by_contra h
    push Not at h
    obtain ⟨j0, hj0⟩ := hcon
    have : ∑ _j : Fin n, r ^ 2 < ∑ j, ‖L (w j)‖ ^ 2 := by
      refine Finset.sum_lt_sum (fun j _ => by have := h j; gcongr) ⟨j0, Finset.mem_univ _, ?_⟩
      have h1 : r < ‖L (w j0)‖ := lt_of_le_of_ne (h j0) (Ne.symm hj0)
      gcongr
    exact this.ne hsum.symm
  have hgt : ∃ j, r < ‖L (w j)‖ := by
    by_contra h
    push Not at h
    obtain ⟨j0, hj0⟩ := hcon
    have : ∑ j, ‖L (w j)‖ ^ 2 < ∑ _j : Fin n, r ^ 2 := by
      refine Finset.sum_lt_sum (fun j _ => by have := h j; gcongr) ⟨j0, Finset.mem_univ _, ?_⟩
      have h1 : ‖L (w j0)‖ < r := lt_of_le_of_ne (h j0) hj0
      gcongr
    exact this.ne hsum
  obtain ⟨i, hi⟩ := hlt
  obtain ⟨j, hj⟩ := hgt
  have hij : i ≠ j := by rintro rfl; exact lt_irrefl _ (hi.trans hj)
  have hcont : Continuous fun t : ℝ => ‖L (Real.cos t • w i + Real.sin t • w j)‖ := by
    have hL : Continuous L := L.continuous_of_finiteDimensional
    fun_prop
  obtain ⟨t, _, ht⟩ : ∃ t ∈ Set.Icc 0 (Real.pi / 2),
      ‖L (Real.cos t • w i + Real.sin t • w j)‖ = r := by
    have := intermediate_value_Icc (a := 0) (b := Real.pi / 2) (by positivity) hcont.continuousOn
    apply this
    constructor
    · simpa using hi.le
    · simpa using hj.le
  set u : Fin n → EuclideanSpace ℝ (Fin n) := fun k =>
    if k = i then Real.cos t • w i + Real.sin t • w j
    else if k = j then -Real.sin t • w i + Real.cos t • w j
    else w k with hu
  have hw2 : ∀ a b, ⟪w a, w b⟫ = if a = b then (1 : ℝ) else 0 :=
    fun a b => orthonormal_iff_ite.mp w.orthonormal a b
  have hji : j ≠ i := Ne.symm hij
  have hui : u i = Real.cos t • w i + Real.sin t • w j := by simp [hu]
  have huj : u j = -Real.sin t • w i + Real.cos t • w j := by simp [hu, hji]
  have huk : ∀ k, k ≠ i → k ≠ j → u k = w k := fun k h1 h2 => by simp [hu, h1, h2]
  have hon : Orthonormal ℝ u := by
    rw [orthonormal_iff_ite]
    intro a b
    have hcs := Real.cos_sq_add_sin_sq t
    have cases3 : ∀ a, a = i ∨ a = j ∨ (a ≠ i ∧ a ≠ j) := fun a => by tauto
    rcases cases3 a with ha | ha | ⟨hai, haj⟩ <;> rcases cases3 b with hb | hb | ⟨hbi, hbj⟩ <;>
      (try subst a) <;> (try subst b) <;>
      (try rw [huk a hai haj]) <;> (try rw [huk b hbi hbj]) <;>
      (try rw [hui]) <;> (try rw [huj]) <;>
      simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
        hw2] <;>
      simp [*, Ne.symm] <;>
      nlinarith
  have hsp : ⊤ ≤ Submodule.span ℝ (Set.range u) := by
    rw [hon.linearIndependent.span_eq_top_of_card_eq_finrank' (by simp)]
  set w' := OrthonormalBasis.mk hon hsp with hw'
  have hw'u : ∀ k, w' k = u k := fun k => by rw [hw', OrthonormalBasis.coe_mk]
  have : count w < count w' := by
    apply Finset.card_lt_card
    rw [Finset.ssubset_iff_of_subset]
    · refine ⟨i, ?_, ?_⟩
      · rw [Finset.mem_filter]
        refine ⟨Finset.mem_univ _, ?_⟩
        rw [hw'u]; simp only [hu, ite_true]; exact ht
      · simp [hi.ne]
    · intro k hk
      rw [Finset.mem_filter] at hk ⊢
      refine ⟨Finset.mem_univ _, ?_⟩
      have hki : k ≠ i := by rintro rfl; exact hi.ne hk.2
      have hkj : k ≠ j := by rintro rfl; exact hj.ne' hk.2
      rw [hw'u]; simp only [hu, ite_eq_right hki, ite_eq_right hkj]; exact hk.2
  exact absurd (hmax' w') (not_le.mpr this)

/-- `all-images-equally-long`. -/
theorem all_images_equally_long (n : ℕ) (hn : 1 ≤ n) (A : Matrix (Fin n) (Fin n) ℝ) :
    ∃ w : OrthonormalBasis (Fin n) ℝ (EuclideanSpace ℝ (Fin n)),
      ∀ i j, ‖Matrix.toEuclideanLin A (w i)‖ = ‖Matrix.toEuclideanLin A (w j)‖ :=
  equal_lengths hn (Matrix.toEuclideanLin A)

/-! ### In the other order -/

/-- `other-order`. -/
theorem other_order :
    ∃ A B : Matrix (Fin 2) (Fin 2) ℝ,
      (Matrix.toEuclideanLin (A * B)).singularValues
        ≠ (Matrix.toEuclideanLin (B * A)).singularValues := by
  refine ⟨!![1, 0; 0, 0], !![0, 1; 0, 0], ?_⟩
  have hBA : (!![0, 1; 0, 0] : Matrix (Fin 2) (Fin 2) ℝ) * !![1, 0; 0, 0] = 0 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  have hAB : (!![1, 0; 0, 0] : Matrix (Fin 2) (Fin 2) ℝ) * !![0, 1; 0, 0] ≠ 0 := by
    intro h
    have := congrFun (congrFun h 0) 1
    simp [Matrix.mul_apply, Fin.sum_univ_two] at this
  rw [hBA, map_zero, LinearMap.singularValues_zero]
  intro h
  rw [LinearMap.singularValues_eq_zero_iff, LinearEquiv.map_eq_zero_iff] at h
  exact hAB h

/-! ### The repaired calculation -/

/-- The iteration `X ↦ (X + X⁻ᵀ)/2` started at `A`. -/
noncomputable def iter {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) : ℕ → Matrix (Fin n) (Fin n) ℝ
  | 0 => A
  | k + 1 => (1 / 2 : ℝ) • (iter A k + ((iter A k)⁻¹)ᵀ)

/-- The same iteration for one number. -/
noncomputable def num (s : ℝ) : ℕ → ℝ
  | 0 => s
  | k + 1 => (1 / 2) * (num s k + (num s k)⁻¹)

lemma num_pos {s : ℝ} (hs : 0 < s) : ∀ k, 0 < num s k
  | 0 => hs
  | k + 1 => by
    have := num_pos hs k
    simp only [num]; positivity

lemma one_le_num {s : ℝ} (hs : 0 < s) (k : ℕ) : 1 ≤ num s (k + 1) := by
  have h := num_pos hs k
  have e : num s (k + 1) - 1 = (num s k - 1) ^ 2 / (2 * num s k) := by
    simp only [num]; field_simp; ring
  have : 0 ≤ (num s k - 1) ^ 2 / (2 * num s k) := by positivity
  linarith

lemma num_bound {s : ℝ} (hs : 0 < s) (k : ℕ) :
    num s (k + 1) - 1 ≤ (num s 1 - 1) * (1 / 2) ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h1 := one_le_num hs k
    have hinv : (num s (k + 1))⁻¹ ≤ 1 := inv_le_one_of_one_le₀ h1
    have : num s (k + 1 + 1) - 1 ≤ (num s (k + 1) - 1) * (1 / 2) := by
      have e : num s (k + 1 + 1) = (1 / 2) * (num s (k + 1) + (num s (k + 1))⁻¹) := rfl
      rw [e]; linarith
    rw [pow_succ, ← mul_assoc]
    exact this.trans (mul_le_mul_of_nonneg_right ih (by norm_num))

lemma num_tendsto {s : ℝ} (hs : 0 < s) :
    Filter.Tendsto (num s) Filter.atTop (nhds 1) := by
  rw [← Filter.tendsto_add_atTop_iff_nat 1]
  have hu : Filter.Tendsto (fun k : ℕ => 1 + (num s 1 - 1) * (1 / 2) ^ k)
      Filter.atTop (nhds (1 + (num s 1 - 1) * 0)) :=
    tendsto_const_nhds.add (tendsto_const_nhds.mul
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)))
  rw [mul_zero, add_zero] at hu
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hu
    (fun k => one_le_num hs k) (fun k => ?_)
  have := num_bound hs k
  change num s (k + 1) ≤ _
  linarith

lemma iter_converges {n : ℕ} (A U V : Matrix (Fin n) (Fin n) ℝ) (d : Fin n → ℝ)
    (hU : Uᵀ * U = 1) (hV : Vᵀ * V = 1) (hd : ∀ i, 0 < d i) (hA : A = U * diagonal d * Vᵀ) :
    (∀ k, (iter A k).det ≠ 0) ∧ Filter.Tendsto (iter A) Filter.atTop (nhds (U * Vᵀ)) := by
  have hU' : U * Uᵀ = 1 := mul_eq_one_comm.mp hU
  have hV' : V * Vᵀ = 1 := mul_eq_one_comm.mp hV
  have dd : ∀ s : Fin n → ℝ, (∀ i, 0 < s i) → diagonal s * diagonal (fun i => (s i)⁻¹) = 1 := by
    intro s hs
    rw [diagonal_mul_diagonal, ← diagonal_one]
    congr 1; funext i; exact mul_inv_cancel₀ (hs i).ne'
  have inv : ∀ s : Fin n → ℝ, (∀ i, 0 < s i) →
      (U * diagonal s * Vᵀ) * (V * diagonal (fun i => (s i)⁻¹) * Uᵀ) = 1 := by
    intro s hs
    have : (U * diagonal s * Vᵀ) * (V * diagonal (fun i => (s i)⁻¹) * Uᵀ)
        = U * (diagonal s * (Vᵀ * V) * diagonal (fun i => (s i)⁻¹)) * Uᵀ := by
      simp only [Matrix.mul_assoc]
    rw [this, hV, Matrix.mul_one, dd s hs, Matrix.mul_one, hU']
  have form : ∀ k, iter A k = U * diagonal (fun i => num (d i) k) * Vᵀ := by
    intro k
    induction k with
    | zero => simpa [iter, num] using hA
    | succ k ih =>
      have hp : ∀ i, 0 < num (d i) k := fun i => num_pos (hd i) k
      have hinv : (iter A k)⁻¹ = V * diagonal (fun i => (num (d i) k)⁻¹) * Uᵀ := by
        rw [ih]; exact inv_eq_right_inv (inv _ hp)
      have htr : ((iter A k)⁻¹)ᵀ = U * diagonal (fun i => (num (d i) k)⁻¹) * Vᵀ := by
        rw [hinv]
        simp only [transpose_mul, transpose_transpose, diagonal_transpose, Matrix.mul_assoc]
      have hdg : diagonal (fun i => num (d i) (k + 1))
          = (1 / 2 : ℝ) • (diagonal (fun i => num (d i) k)
              + diagonal (fun i => (num (d i) k)⁻¹)) := by
        rw [diagonal_add, ← diagonal_smul]
        rfl
      change (1 / 2 : ℝ) • (iter A k + ((iter A k)⁻¹)ᵀ) = _
      rw [htr, ih, hdg, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_add, Matrix.add_mul]
  refine ⟨fun k => ?_, ?_⟩
  · rw [form k]
    exact det_ne_zero_of_right_inverse (inv _ fun i => num_pos (hd i) k)
  · have hlim : Filter.Tendsto (fun k => fun i => num (d i) k) Filter.atTop
        (nhds (fun _ => (1 : ℝ))) :=
      tendsto_pi_nhds.mpr fun i => num_tendsto (hd i)
    have hcont : Continuous fun s : Fin n → ℝ => U * diagonal s * Vᵀ :=
      (continuous_const.matrix_mul continuous_id.matrix_diagonal).matrix_mul continuous_const
    have := (hcont.tendsto _).comp hlim
    rw [diagonal_one, Matrix.mul_one] at this
    exact this.congr fun k => (form k).symm

/-- Diagonalisation of a positive definite real matrix. -/
lemma diagonalise {n : ℕ} {P : Matrix (Fin n) (Fin n) ℝ} (hP : P.PosDef) :
    ∃ (V : Matrix (Fin n) (Fin n) ℝ) (p : Fin n → ℝ),
      Vᵀ * V = 1 ∧ (∀ i, 0 < p i) ∧ P = V * diagonal p * Vᵀ := by
  have h := hP.isHermitian
  set V : Matrix (Fin n) (Fin n) ℝ := (h.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ) with hV
  have hst : star V = Vᵀ := by
    rw [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial]
  refine ⟨V, h.eigenvalues, ?_, hP.eigenvalues_pos, ?_⟩
  · rw [← hst]; exact Unitary.coe_star_mul_self h.eigenvectorUnitary
  · conv_lhs => rw [h.spectral_theorem]
    rw [Unitary.conjStarAlgAut_apply, hst.symm]
    rfl

/-- `repaired-calculation`: the factorisation `A = R P` exists, and for every such factorisation
all iterates are invertible and converge to `R`. -/
theorem repaired_calculation (n : ℕ) (A : Matrix (Fin n) (Fin n) ℝ) (hA : A.det ≠ 0) :
    (∃ R P : Matrix (Fin n) (Fin n) ℝ, Rᵀ * R = 1 ∧ P.PosDef ∧ A = R * P) ∧
    (∀ R P : Matrix (Fin n) (Fin n) ℝ, Rᵀ * R = 1 → P.PosDef → A = R * P →
      (∀ k, (iter A k).det ≠ 0) ∧ Filter.Tendsto (iter A) Filter.atTop (nhds R)) := by
  constructor
  · have hinj : Function.Injective A.mulVec :=
      mulVec_injective_of_isUnit ((isUnit_iff_isUnit_det A).mpr (isUnit_iff_ne_zero.mpr hA))
    have hG : (Aᵀ * A).PosDef := by
      have := PosDef.conjTranspose_mul_self A hinj
      rwa [conjTranspose_eq_transpose_of_trivial] at this
    obtain ⟨V, g, hV, hg, hGV⟩ := diagonalise hG
    have hV' : V * Vᵀ = 1 := mul_eq_one_comm.mp hV
    set d : Fin n → ℝ := fun i => Real.sqrt (g i) with hd
    have hd0 : ∀ i, 0 < d i := fun i => Real.sqrt_pos.mpr (hg i)
    have hdi : diagonal d * diagonal (fun i => (d i)⁻¹) = 1 := by
      rw [diagonal_mul_diagonal, ← diagonal_one]
      congr 1; funext i; exact mul_inv_cancel₀ (hd0 i).ne'
    have hdi' : diagonal (fun i => (d i)⁻¹) * diagonal d = 1 := mul_eq_one_comm.mp hdi
    have hdg : diagonal (fun i => (d i)⁻¹) * diagonal g * diagonal (fun i => (d i)⁻¹) = 1 := by
      rw [diagonal_mul_diagonal, diagonal_mul_diagonal, ← diagonal_one]
      congr 1; funext i
      have h2 : d i ^ 2 = g i := Real.sq_sqrt (hg i).le
      have := (hd0 i).ne'
      rw [← h2]; field_simp
    set U := A * V * diagonal (fun i => (d i)⁻¹) with hUdef
    have hU : Uᵀ * U = 1 := by
      have : Uᵀ * U = diagonal (fun i => (d i)⁻¹) * (Vᵀ * (Aᵀ * A) * V)
          * diagonal (fun i => (d i)⁻¹) := by
        simp only [hUdef, transpose_mul, diagonal_transpose, Matrix.mul_assoc]
      have e : Vᵀ * (Aᵀ * A) * V = diagonal g := by
        rw [hGV]
        have : Vᵀ * (V * diagonal g * Vᵀ) * V = (Vᵀ * V) * diagonal g * (Vᵀ * V) := by
          simp only [Matrix.mul_assoc]
        rw [this, hV, Matrix.one_mul, Matrix.mul_one]
      rw [this, e, hdg]
    set P := V * diagonal d * Vᵀ with hPdef
    have hP : P.PosDef := by
      have hD : (diagonal d).PosDef := PosDef.diagonal hd0
      have hVi : Function.Injective Vᵀ.mulVec :=
        mulVec_injective_of_isUnit (isUnit_iff_exists.mpr ⟨V, hV, hV'⟩)
      have := hD.conjTranspose_mul_mul_same hVi
      rwa [conjTranspose_eq_transpose_of_trivial, transpose_transpose] at this
    refine ⟨U * Vᵀ, P, ?_, hP, ?_⟩
    · have : (U * Vᵀ)ᵀ * (U * Vᵀ) = V * (Uᵀ * U) * Vᵀ := by
        simp only [transpose_mul, transpose_transpose, Matrix.mul_assoc]
      rw [this, hU, Matrix.mul_one, hV']
    · have : (U * Vᵀ) * P
          = A * V * (diagonal (fun i => (d i)⁻¹) * (Vᵀ * V) * diagonal d) * Vᵀ := by
        simp only [hUdef, hPdef, Matrix.mul_assoc]
      rw [this, hV, Matrix.mul_one, hdi', Matrix.mul_one, Matrix.mul_assoc, hV', Matrix.mul_one]
  · intro R P hR hP hAP
    obtain ⟨V, p, hV, hp, hPV⟩ := diagonalise hP
    have hU : (R * V)ᵀ * (R * V) = 1 := by
      have : (R * V)ᵀ * (R * V) = Vᵀ * (Rᵀ * R) * V := by
        simp only [transpose_mul, Matrix.mul_assoc]
      rw [this, hR, Matrix.mul_one, hV]
    have hAU : A = (R * V) * diagonal p * Vᵀ := by
      rw [hAP, hPV]; simp only [Matrix.mul_assoc]
    have := iter_converges A (R * V) V p hU hV hp hAU
    have hRR : (R * V) * Vᵀ = R := by
      rw [Matrix.mul_assoc, mul_eq_one_comm.mp hV, Matrix.mul_one]
    rwa [hRR] at this

/-! ### Maps of the earth -/

/-- A place of the unit sphere, by latitude and longitude. -/
noncomputable def sphere (x : ℝ × ℝ) : Fin 3 → ℝ :=
  ![Real.cos x.1 * Real.cos x.2, Real.cos x.1 * Real.sin x.2, Real.sin x.1]

/-- The derivative of `sphere`. -/
noncomputable def dsphere (φ l : ℝ) : ℝ × ℝ →L[ℝ] (Fin 3 → ℝ) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v =>
        ![-Real.sin φ * Real.cos l * v.1 - Real.cos φ * Real.sin l * v.2,
          -Real.sin φ * Real.sin l * v.1 + Real.cos φ * Real.cos l * v.2,
          Real.cos φ * v.1]
      map_add' := fun a b => by
        ext i; fin_cases i <;> simp <;> ring
      map_smul' := fun c a => by
        ext i; fin_cases i <;> simp <;> ring }

lemma hasFDerivAt_sphere (φ l : ℝ) : HasFDerivAt sphere (dsphere φ l) (φ, l) := by
  have h1 : HasFDerivAt (fun x : ℝ × ℝ => x.1) (ContinuousLinearMap.fst ℝ ℝ ℝ) (φ, l) :=
    hasFDerivAt_fst
  have h2 : HasFDerivAt (fun x : ℝ × ℝ => x.2) (ContinuousLinearMap.snd ℝ ℝ ℝ) (φ, l) :=
    hasFDerivAt_snd
  rw [hasFDerivAt_pi']
  intro i
  fin_cases i
  · refine (h1.cos.mul h2.cos).congr_fderiv ?_
    refine ContinuousLinearMap.ext fun v => ?_
    simp [dsphere]
    ring
  · refine (h1.cos.mul h2.sin).congr_fderiv ?_
    refine ContinuousLinearMap.ext fun v => ?_
    simp [dsphere]
    ring
  · refine h1.sin.congr_fderiv ?_
    refine ContinuousLinearMap.ext fun v => ?_
    simp [dsphere]

/-- The directions east and north are orthonormal. -/
lemma frame (φ l : ℝ) (hc : Real.cos φ ≠ 0) :
    let east := dsphere φ l (0, 1 / Real.cos φ)
    let north := dsphere φ l (1, 0)
    ∑ i, east i ^ 2 = 1 ∧ ∑ i, north i ^ 2 = 1 ∧ ∑ i, east i * north i = 0 := by
  intro east north
  have e : east = ![-Real.sin l, Real.cos l, 0] := by
    ext i; fin_cases i <;> simp [east, dsphere] <;> field_simp
  have n : north = ![-Real.sin φ * Real.cos l, -Real.sin φ * Real.sin l, Real.cos φ] := by
    ext i; fin_cases i <;> simp [north, dsphere]
  have h1 := Real.sin_sq_add_cos_sq l
  have h2 := Real.sin_sq_add_cos_sq φ
  refine ⟨?_, ?_, ?_⟩
  · rw [e]; simp [Fin.sum_univ_three]
  · rw [n]; simp [Fin.sum_univ_three]
    linear_combination Real.sin φ ^ 2 * h1 + h2
  · rw [e, n]; simp [Fin.sum_univ_three]; ring

/-- The derivative of the map `(φ, λ) ↦ (λ, y φ)`. -/
noncomputable def dmap (y' : ℝ) : ℝ × ℝ →L[ℝ] ℝ × ℝ :=
  (ContinuousLinearMap.snd ℝ ℝ ℝ).prod (y' • ContinuousLinearMap.fst ℝ ℝ ℝ)

lemma hasFDerivAt_map (y : ℝ → ℝ) (y' φ l : ℝ) (h : HasDerivAt y y' φ) :
    HasFDerivAt (fun x : ℝ × ℝ => (x.2, y x.1)) (dmap y') (φ, l) := by
  have h1 : HasFDerivAt (fun x : ℝ × ℝ => y x.1) (y' • ContinuousLinearMap.fst ℝ ℝ ℝ) (φ, l) :=
    h.comp_hasFDerivAt (φ, l) hasFDerivAt_fst
  exact hasFDerivAt_snd.prodMk h1

/-- `right-areas`. -/
theorem right_areas (φ l : ℝ) (hφ : |φ| < Real.pi / 2) :
    ∃ (Dσ : ℝ × ℝ →L[ℝ] (Fin 3 → ℝ)) (Df : ℝ × ℝ →L[ℝ] ℝ × ℝ),
      HasFDerivAt (fun x : ℝ × ℝ =>
        ![Real.cos x.1 * Real.cos x.2, Real.cos x.1 * Real.sin x.2, Real.sin x.1]) Dσ (φ, l) ∧
      HasFDerivAt (fun x : ℝ × ℝ => (x.2, Real.sin x.1)) Df (φ, l) ∧
      (let east : ℝ × ℝ := (0, 1 / Real.cos φ);
       let north : ℝ × ℝ := (1, 0);
       ∑ i, (Dσ east) i ^ 2 = 1 ∧ ∑ i, (Dσ north) i ^ 2 = 1 ∧
       ∑ i, (Dσ east) i * (Dσ north) i = 0 ∧
       Df east = (1 / Real.cos φ, 0) ∧ Df north = (0, Real.cos φ) ∧
       Matrix.det !![(Df east).1, (Df north).1; (Df east).2, (Df north).2] = 1) := by
  have hc : 0 < Real.cos φ :=
    Real.cos_pos_of_mem_Ioo ⟨(abs_lt.mp hφ).1, (abs_lt.mp hφ).2⟩
  obtain ⟨a, b, c⟩ := frame φ l hc.ne'
  refine ⟨dsphere φ l, dmap (Real.cos φ), hasFDerivAt_sphere φ l,
    hasFDerivAt_map _ _ φ l (Real.hasDerivAt_sin φ), a, b, c, ?_, ?_, ?_⟩
  · simp [dmap]
  · simp [dmap]
  · simp [dmap, det_fin_two]
    exact inv_mul_cancel₀ hc.ne'

/-- `right-angles`: in the coordinates `v 0` (east) and `v 1` (north) of the tangent plane, the
derivative is `v ↦ D (v 1, v 0 / cos φ)`. -/
theorem right_angles (y : ℝ → ℝ) (hmono : StrictMonoOn y (Set.Ioo (-(Real.pi / 2)) (Real.pi / 2)))
    (hdiff : ∀ φ ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2), DifferentiableAt ℝ y φ) :
    (∀ φ ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2), ∀ l : ℝ,
      ∃ D : ℝ × ℝ →L[ℝ] ℝ × ℝ, HasFDerivAt (fun x : ℝ × ℝ => (x.2, y x.1)) D (φ, l) ∧
        ∃ (c : ℝ) (Q : EuclideanSpace ℝ (Fin 2) →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2)),
          ∀ v : EuclideanSpace ℝ (Fin 2),
            (!₂[(D (v 1, v 0 / Real.cos φ)).1, (D (v 1, v 0 / Real.cos φ)).2]
              : EuclideanSpace ℝ (Fin 2)) = c • Q v)
    ↔ ∀ φ ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2), deriv y φ = 1 / Real.cos φ := by
  have hD : ∀ φ ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2), ∀ l : ℝ,
      HasFDerivAt (fun x : ℝ × ℝ => (x.2, y x.1)) (dmap (deriv y φ)) (φ, l) :=
    fun φ hφ l => hasFDerivAt_map y _ φ l (hdiff φ hφ).hasDerivAt
  constructor
  · intro h φ hφ
    have hc : 0 < Real.cos φ := Real.cos_pos_of_mem_Ioo hφ
    obtain ⟨D, hDf, c, Q, hQ⟩ := h φ hφ 0
    have hDD : D = dmap (deriv y φ) := hDf.unique (hD φ hφ 0)
    have hn : ∀ i : Fin 2,
        ‖c • Q (EuclideanSpace.single i (1 : ℝ))‖ = ‖c‖ := by
      intro i
      rw [norm_smul, Q.norm_map, PiLp.norm_single, norm_one, mul_one]
    have e0 : (!₂[(D ((EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) 1,
        (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) 0 / Real.cos φ)).1,
        (D ((EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) 1,
        (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) 0 / Real.cos φ)).2]
          : EuclideanSpace ℝ (Fin 2)) = EuclideanSpace.single 0 (1 / Real.cos φ) := by
      ext i; fin_cases i <;> simp [hDD, dmap]
    have e1 : (!₂[(D ((EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) 1,
        (EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) 0 / Real.cos φ)).1,
        (D ((EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) 1,
        (EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) 0 / Real.cos φ)).2]
          : EuclideanSpace ℝ (Fin 2)) = EuclideanSpace.single 1 (deriv y φ) := by
      ext i; fin_cases i <;> simp [hDD, dmap]
    have k0 := congrArg norm (hQ (EuclideanSpace.single 0 1))
    have k1 := congrArg norm (hQ (EuclideanSpace.single 1 1))
    rw [e0, hn, PiLp.norm_single] at k0
    rw [e1, hn, PiLp.norm_single] at k1
    have hpos : 0 ≤ deriv y φ := by
      have := hmono.monotoneOn.derivWithin_nonneg (x := φ)
      rwa [derivWithin_of_isOpen isOpen_Ioo hφ] at this
    have := k1.trans k0.symm
    rwa [Real.norm_of_nonneg hpos, Real.norm_of_nonneg (by positivity)] at this
  · intro h φ hφ l
    have hc : 0 < Real.cos φ := Real.cos_pos_of_mem_Ioo hφ
    refine ⟨_, hD φ hφ l, 1 / Real.cos φ, LinearIsometry.id, fun v => ?_⟩
    ext i
    fin_cases i
    · simp [dmap]; ring
    · simp [dmap, h φ hφ]

/-! ### No short description -/

/-- `no-short-description`. -/
theorem no_short_description (n k : ℕ) (hn : 1 ≤ n) (hk : k ≤ n)
    (H B : Matrix (Fin n) (Fin n) ℝ) (hH : ∀ i j, H i j = 1 ∨ H i j = -1)
    (horth : ∀ i j, i ≠ j → ∑ l, H i l * H j l = 0) (hB : B.rank ≤ k) :
    (n : ℝ) * ((n : ℝ) - k) ≤ ∑ i, ∑ j, (H i j - B i j) ^ 2 := by
  have hn0 : (n : ℝ) ≠ 0 := by
    have : 0 < n := hn
    positivity
  have hHH : H * Hᵀ = (n : ℝ) • 1 := by
    ext i j
    rw [Matrix.mul_apply]
    by_cases hij : i = j
    · subst hij
      have h1 : ∀ l, H i l * H i l = 1 := by
        intro l
        rcases hH i l with h | h <;> simp [h]
      simp [h1]
    · simp only [transpose_apply, Matrix.smul_apply, Matrix.one_apply_ne hij, smul_zero]
      exact horth i j hij
  have hHtH : Hᵀ * H = (n : ℝ) • 1 := by
    have h1 : H * ((n : ℝ)⁻¹ • Hᵀ) = 1 := by
      rw [Matrix.mul_smul, hHH, smul_smul, inv_mul_cancel₀ hn0, one_smul]
    have h2 := mul_eq_one_comm.mp h1
    rw [Matrix.smul_mul] at h2
    rw [← h2, smul_smul, mul_inv_cancel₀ hn0, one_smul]
  set TB := Matrix.toEuclideanLin B with hTB
  set K := LinearMap.ker TB with hK
  have hrank : finrank ℝ (LinearMap.range TB) ≤ k := by
    have : B.rank = finrank ℝ (LinearMap.range TB) := by
      rw [hTB]
      exact Matrix.rank_eq_finrank_range_toLin B (PiLp.basisFun 2 ℝ (Fin n))
        (PiLp.basisFun 2 ℝ (Fin n))
    omega
  have hdim : n - k ≤ finrank ℝ K := by
    have h := LinearMap.finrank_range_add_finrank_ker TB
    rw [finrank_euclideanSpace_fin, ← hK] at h
    omega
  set v := stdOrthonormalBasis ℝ K with hv
  have hv' : Orthonormal ℝ (fun j => (v j : EuclideanSpace ℝ (Fin n))) :=
    v.orthonormal.comp_linearIsometry K.subtypeₗᵢ
  have hHv : ∀ j, ‖Matrix.toEuclideanLin H (v j)‖ ^ 2 = n := by
    intro j
    have h1 : ‖(v j : EuclideanSpace ℝ (Fin n))‖ = 1 := hv'.1 j
    set x : Fin n → ℝ := WithLp.ofLp (v j : EuclideanSpace ℝ (Fin n)) with hx
    have hxx : x ⬝ᵥ x = 1 := by
      have := EuclideanSpace.real_norm_sq_eq (v j : EuclideanSpace ℝ (Fin n))
      rw [h1, one_pow] at this
      rw [this, dotProduct]
      exact Finset.sum_congr rfl fun i _ => (sq _).symm
    have h2 : ‖Matrix.toEuclideanLin H (v j)‖ ^ 2 = (H *ᵥ x) ⬝ᵥ (H *ᵥ x) := by
      rw [EuclideanSpace.real_norm_sq_eq, dotProduct]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [sq]; rfl
    rw [h2, dotProduct_mulVec, ← mulVec_transpose, mulVec_mulVec, hHtH, smul_mulVec,
      one_mulVec, smul_dotProduct, hxx, smul_eq_mul, mul_one]
  have hrow : ∀ i, ∑ j, ⟪(v j : EuclideanSpace ℝ (Fin n)),
      (WithLp.toLp 2 ((H - B) i) : EuclideanSpace ℝ (Fin n))⟫ ^ 2
        ≤ ∑ j, (H i j - B i j) ^ 2 := by
    intro i
    have := hv'.sum_inner_products_le
      (WithLp.toLp 2 ((H - B) i) : EuclideanSpace ℝ (Fin n)) (s := Finset.univ)
    simp only [Real.norm_eq_abs, sq_abs] at this
    refine this.trans (le_of_eq ?_)
    rw [EuclideanSpace.real_norm_sq_eq]
    rfl
  have hcol : ∀ j, ∑ i, ⟪(v j : EuclideanSpace ℝ (Fin n)),
      (WithLp.toLp 2 ((H - B) i) : EuclideanSpace ℝ (Fin n))⟫ ^ 2 = n := by
    intro j
    rw [← hHv j, EuclideanSpace.real_norm_sq_eq]
    refine Finset.sum_congr rfl fun i _ => ?_
    congr 1
    have h0 : TB (v j) = 0 := (v j).2
    set x : Fin n → ℝ := WithLp.ofLp (v j : EuclideanSpace ℝ (Fin n)) with hx
    have h4 : (H - B) *ᵥ x = H *ᵥ x := by
      have : B *ᵥ x = 0 := congrArg WithLp.ofLp h0
      rw [sub_mulVec, this, sub_zero]
    change _ = (H *ᵥ x) i
    rw [← h4, PiLp.inner_apply]
    exact Finset.sum_congr rfl fun l _ => by simp [hx]
  calc (n : ℝ) * ((n : ℝ) - k) = ((n - k : ℕ) : ℝ) * n := by
        rw [Nat.cast_sub hk]; ring
    _ ≤ (finrank ℝ K : ℝ) * n := by gcongr
    _ = ∑ j : Fin (finrank ℝ K), ∑ i, ⟪(v j : EuclideanSpace ℝ (Fin n)),
          (WithLp.toLp 2 ((H - B) i) : EuclideanSpace ℝ (Fin n))⟫ ^ 2 := by
        simp only [hcol]; simp
    _ = ∑ i, ∑ j, ⟪(v j : EuclideanSpace ℝ (Fin n)),
          (WithLp.toLp 2 ((H - B) i) : EuclideanSpace ℝ (Fin n))⟫ ^ 2 := Finset.sum_comm
    _ ≤ ∑ i, ∑ j, (H i j - B i j) ^ 2 := Finset.sum_le_sum fun i _ => hrow i

end Arche.Lessons.Claims.P3082B14
