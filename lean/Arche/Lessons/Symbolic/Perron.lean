import Arche.Lessons.Symbolic.Graph
import Arche.Lessons.Positive.Perron

/-! The entropy of an edge shift is the logarithm of the largest eigenvalue, and traces count
periodic points. -/

open Set Filter Topology Matrix
open Arche.Lessons.Symbolic.Subshift Arche.Lessons.Symbolic.Graph Arche.Lessons.Symbolic.Language
namespace Arche.Lessons.Symbolic.Perron

variable {I : Type} [Fintype I] [DecidableEq I]

/-- The repetition of the word `w`. -/
def repetition {E : Type} (w : List E) (h : 0 < w.length) : Seq E := fun k =>
  w[(k % w.length).toNat]'(by
    have := Int.emod_nonneg k (show (w.length : ℤ) ≠ 0 by omega)
    have := Int.emod_lt_of_pos k (show (0 : ℤ) < w.length by omega)
    omega)

lemma repetition_word {E : Type} (w : List E) (h : 0 < w.length) :
    word (repetition w h) 0 w.length = w := by
  refine List.ext_getElem (length_word _ _ _) fun k _ hk => ?_
  rw [getElem_word]
  have e : ((0 + (k : ℤ)) % w.length).toNat = k := by
    rw [zero_add, Int.emod_eq_of_lt (by omega) (by omega)]
    simp
  simp only [repetition, e]

lemma repetition_periodic {E : Type} (w : List E) (h : 0 < w.length) :
    shift^[w.length] (repetition w h) = repetition w h := by
  funext i
  rw [shift_iterate]
  simp only [repetition, Int.add_emod_right]

omit [Fintype I] [DecidableEq I] in
/-- The repetition of a closed path is a walk. -/
lemma repetition_mem {E : Type} {b t : E → I} {i : I} {w : List E} (h : 0 < w.length)
    (hw : IsPath b t i i w) : repetition w h ∈ walks b t := by
  obtain ⟨p, q, r⟩ := (isPath_iff h).mp hw
  intro k
  have a := Int.emod_nonneg k (show (w.length : ℤ) ≠ 0 by omega)
  have c := Int.emod_lt_of_pos k (show (0 : ℤ) < w.length by omega)
  rcases lt_or_ge (k % w.length + 1) w.length with l | l
  · have e : ((k + 1) % w.length).toNat = (k % w.length).toNat + 1 := by
      rw [← Int.emod_add_emod, Int.emod_eq_of_lt (by omega) l]
      omega
    simp only [repetition, e]
    exact q _ (by omega)
  · have e : ((k + 1) % w.length).toNat = 0 := by
      rw [← Int.emod_add_emod, show k % w.length + 1 = w.length by omega, Int.emod_self]
      rfl
    have e' : (k % w.length).toNat = w.length - 1 := by omega
    simp only [repetition, e, e', r, p]

/-- Step 1: part (a). -/
theorem periodic (M : Matrix I I ℕ) {n : ℕ} (hn : 1 ≤ n) :
    {x ∈ edgeShift M | shift^[n] x = x}.Finite ∧
      {x ∈ edgeShift M | shift^[n] x = x}.ncard = (M ^ n).trace := by
  let C := {w : List (Edge M) | w.length = n ∧ ∃ p ∈ (Finset.univ : Finset I).diag,
    IsPath (fun e : Edge M => e.1.1) (fun e => e.1.2) p.1 p.2 w}
  have bij : BijOn (fun x => word x 0 n) {x ∈ edgeShift M | shift^[n] x = x} C := by
    refine ⟨fun x hx => ⟨length_word _ _ _, ((x 0).1.1, (x 0).1.1), by simp, ?_⟩,
      fun x hx y hy e => periodic_determined hn hx.2 hy.2 e, ?_⟩
    · have := isPath_word hx.1 0 n
      rwa [periodic_eq hx.2] at this
    · rintro w ⟨rfl, ⟨i, j⟩, hp, hw⟩
      obtain rfl : i = j := by simpa using hp
      exact ⟨repetition w hn, ⟨repetition_mem hn hw, repetition_periodic w hn⟩,
        repetition_word w hn⟩
  have fin : C.Finite := (finite_length n).subset fun _ h => h.1
  refine ⟨Finite.of_injOn bij.mapsTo bij.injOn fin, ?_⟩
  rw [← bij.injOn.ncard_image, bij.image_eq, ncard_paths (edge_isMatrixOf M) hn,
    Finset.sum_diag]
  rfl

/-- No row and no column of `M` is zero. -/
def NoZero (M : Matrix I I ℕ) : Prop := (∀ i, ∃ j, M i j ≠ 0) ∧ ∀ j, ∃ i, M i j ≠ 0

omit [Fintype I] [DecidableEq I] in
/-- Each vertex is the end of some edge and the beginning of some edge. -/
lemma continue_edges {M : Matrix I I ℕ} (h : NoZero M) :
    (∀ e : Edge M, ∃ f : Edge M, f.1.2 = e.1.1) ∧ ∀ e : Edge M, ∃ f : Edge M, f.1.1 = e.1.2 := by
  constructor
  · intro e
    obtain ⟨i, hi⟩ := h.2 e.1.1
    exact ⟨⟨(i, e.1.1), ⟨0, Nat.pos_of_ne_zero hi⟩⟩, rfl⟩
  · intro e
    obtain ⟨j, hj⟩ := h.1 e.1.2
    exact ⟨⟨(e.1.2, j), ⟨0, Nat.pos_of_ne_zero hj⟩⟩, rfl⟩

omit [Fintype I] [DecidableEq I] in
/-- Step 2: the words of length `n ≥ 1` in the walks are the paths. -/
theorem words_eq_paths {M : Matrix I I ℕ} (h : NoZero M) {n : ℕ} (hn : 1 ≤ n) :
    Ln (edgeShift M) n = {w | w.length = n ∧
      ∃ i j, IsPath (fun e : Edge M => e.1.1) (fun e => e.1.2) i j w} := by
  ext w
  rw [mem_Ln]
  constructor
  · rintro ⟨x, hx, i, rfl⟩
    exact ⟨length_word _ _ _, _, _, isPath_word hx i n⟩
  · rintro ⟨rfl, i, j, hw⟩
    obtain ⟨x, hx, e⟩ := exists_walk (continue_edges h).1 (continue_edges h).2 hn hw
    exact ⟨x, hx, 0, e⟩

/-- Step 2: the number of the words. -/
theorem card_words {M : Matrix I I ℕ} (h : NoZero M) {n : ℕ} (hn : 1 ≤ n) :
    (Ln (edgeShift M) n).ncard = ∑ i, ∑ j, (M ^ n) i j := by
  have := ncard_paths (edge_isMatrixOf M) hn Finset.univ
  rw [Fintype.sum_prod_type] at this
  rw [words_eq_paths h hn, ← this]
  simp

omit [Fintype I] [DecidableEq I] in
lemma nonempty [Nonempty I] {M : Matrix I I ℕ} (h : NoZero M) : (edgeShift M).Nonempty := by
  obtain ⟨j, hj⟩ := h.1 (Classical.arbitrary I)
  let e : Edge M := ⟨(_, j), ⟨0, Nat.pos_of_ne_zero hj⟩⟩
  obtain ⟨x, hx, -⟩ := exists_walk (w := [e]) (continue_edges h).1 (continue_edges h).2
    (by simp) ⟨rfl, rfl⟩
  exact ⟨x, hx⟩

lemma cast_pow (R : Type) [CommSemiring R] (M : Matrix I I ℕ) (n : ℕ) :
    (M.map (Nat.cast : ℕ → R)) ^ n = (M ^ n).map Nat.cast :=
  (map_pow (Nat.castRingHom R).mapMatrix M n).symm

/-! ### The norm given by the sum of the absolute values of the entries -/

/-- `‖P‖ = ∑ |P i j|` as a norm on the additive group. -/
noncomputable def entryNorm : AddGroupNorm (Matrix I I ℂ) where
  toFun P := ∑ i, ∑ j, ‖P i j‖
  map_zero' := by simp
  add_le' P Q := by
    simp only [← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => norm_add_le _ _
  neg' P := by simp
  eq_zero_of_map_eq_zero' P h := by
    ext i j
    have a := (Finset.sum_eq_zero_iff_of_nonneg fun i _ =>
      Finset.sum_nonneg fun j _ => norm_nonneg (P i j)).mp h i (Finset.mem_univ i)
    exact norm_eq_zero.mp ((Finset.sum_eq_zero_iff_of_nonneg fun j _ => norm_nonneg (P i j)).mp a j
      (Finset.mem_univ j))

omit [DecidableEq I] in
/-- `‖PQ‖ ≤ ‖P‖ ‖Q‖`. -/
lemma entryNorm_mul (P Q : Matrix I I ℂ) :
    entryNorm (P * Q) ≤ entryNorm P * entryNorm Q := by
  change ∑ i, ∑ j, ‖(P * Q) i j‖ ≤ (∑ i, ∑ k, ‖P i k‖) * ∑ k, ∑ j, ‖Q k j‖
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ => ?_
  calc ∑ j, ‖(P * Q) i j‖ ≤ ∑ j, ∑ k, ‖P i k‖ * ‖Q k j‖ := Finset.sum_le_sum fun j _ => by
        rw [Matrix.mul_apply]
        exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => norm_mul_le _ _)
    _ = ∑ k, ‖P i k‖ * ∑ j, ‖Q k j‖ := by
        rw [Finset.sum_comm]
        simp only [Finset.mul_sum]
    _ ≤ ∑ k, ‖P i k‖ * ∑ l, ∑ j, ‖Q l j‖ := Finset.sum_le_sum fun k _ =>
        mul_le_mul_of_nonneg_left (Finset.single_le_sum (f := fun l => ∑ j, ‖Q l j‖)
          (fun l _ => Finset.sum_nonneg fun j _ => norm_nonneg _) (Finset.mem_univ k))
          (norm_nonneg _)
    _ = _ := (Finset.sum_mul _ _ _).symm

/-- The absolute values of the complex eigenvalues of `M`. -/
def absEigenvalues (M : Matrix I I ℕ) : Set ℝ :=
  {r | ∃ z : ℂ, Module.End.HasEigenvalue (Matrix.mulVecLin (M.map (Nat.cast : ℕ → ℂ))) z ∧ ‖z‖ = r}

/-- The formula for the spectral radius with this norm: the largest absolute value of an
eigenvalue exists and is the limit of `(∑ (M^n)_{ij})^{1/n}`. -/
theorem radius [Nonempty I] (M : Matrix I I ℕ) :
    ∃ ρ : ℝ, IsGreatest (absEigenvalues M) ρ ∧
      Tendsto (fun n : ℕ => ((∑ i, ∑ j, (M ^ n) i j : ℕ) : ℝ) ^ (1 / n : ℝ)) atTop (𝓝 ρ) := by
  let _ : NormedAddCommGroup (Matrix I I ℂ) := entryNorm.toNormedAddCommGroup
  let _ : NormedRing (Matrix I I ℂ) :=
    { (inferInstance : NormedAddCommGroup (Matrix I I ℂ)), (inferInstance : Ring (Matrix I I ℂ)) with
      norm_mul_le := entryNorm_mul }
  let _ : NormedAlgebra ℂ (Matrix I I ℂ) :=
    { (inferInstance : Algebra ℂ (Matrix I I ℂ)) with
      norm_smul_le := fun z P => by
        change ∑ i, ∑ j, ‖z * P i j‖ ≤ ‖z‖ * ∑ i, ∑ j, ‖P i j‖
        simp only [norm_mul, Finset.mul_sum, le_refl] }
  have : CompleteSpace (Matrix I I ℂ) := FiniteDimensional.completeSpace ℂ _
  let P := M.map (Nat.cast : ℕ → ℂ)
  have eig (z : ℂ) : Module.End.HasEigenvalue (Matrix.mulVecLin P) z ↔ z ∈ spectrum ℂ P := by
    rw [Module.End.hasEigenvalue_iff_mem_spectrum, Matrix.spectrum_mulVecLin]
  obtain ⟨z, hz, e⟩ := spectrum.exists_eNorm_eq_spectralRadius P
  refine ⟨‖z‖, ⟨⟨z, (eig z).mpr hz, rfl⟩, ?_⟩, ?_⟩
  · rintro _ ⟨y, hy, rfl⟩
    have : ‖y‖ₑ ≤ ‖z‖ₑ := by
      rw [e, spectralRadius]
      exact le_iSup₂ (f := fun (k : ℂ) (_ : k ∈ quasispectrum ℂ P) => ‖k‖ₑ) y
        (spectrum_subset_quasispectrum ℂ P ((eig y).mp hy))
    rw [eNorm_eq_nnNorm, eNorm_eq_nnNorm] at this
    exact_mod_cast this
  · have lim := spectrum.pow_norm_pow_one_div_tendsto_nhds_spectralRadius P
    rw [← e] at lim
    have r := (ENNReal.tendsto_toReal ENNReal.coe_ne_top).comp lim
    refine r.congr fun n => ?_
    have hP : ‖P ^ n‖ = ((∑ i, ∑ j, (M ^ n) i j : ℕ) : ℝ) := by
      rw [cast_pow]
      change ∑ i, ∑ j, ‖(((M ^ n) i j : ℕ) : ℂ)‖ = _
      simp
    rw [Function.comp_apply, ENNReal.toReal_ofReal (by positivity), hP]

/-- Step 3: part (b). -/
theorem entropy_radius [Nonempty I] {M : Matrix I I ℕ} (h : NoZero M) :
    ∃ ρ : ℝ, IsGreatest (absEigenvalues M) ρ ∧ entropy (edgeShift M) = Real.log ρ := by
  obtain ⟨ρ, hρ, lim⟩ := radius M
  refine ⟨ρ, hρ, ?_⟩
  have pos (n : ℕ) (hn : 1 ≤ n) : (1 : ℝ) ≤ ((∑ i, ∑ j, (M ^ n) i j : ℕ) : ℝ) := by
    rw [← card_words h hn]
    exact_mod_cast ncard_pos (nonempty h) n
  have one : 1 ≤ ρ := by
    refine ge_of_tendsto lim ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    exact Real.one_le_rpow (pos n hn) (by positivity)
  refine tendsto_nhds_unique (entropy_limit (nonempty h)).1 ?_
  refine ((Real.continuousAt_log (by positivity)).tendsto.comp lim).congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  rw [Function.comp_apply, Real.log_rpow (by linarith [pos n hn]), card_words h hn]
  ring

omit [DecidableEq I] in
lemma mulVec_nonneg' {P : Matrix I I ℝ} (hP : ∀ i j, 0 ≤ P i j) {v : I → ℝ} (hv : ∀ i, 0 ≤ v i)
    (i : I) : 0 ≤ (P *ᵥ v) i :=
  Finset.sum_nonneg fun j _ => mul_nonneg (hP i j) (hv j)

/-- Step 4: a positive eigenvector gives the entropy. -/
theorem entropy_eigenvector [Nonempty I] {M : Matrix I I ℕ} (h : NoZero M) {l : ℝ} {v : I → ℝ}
    (hv : ∀ i, 0 < v i) (e : M.map (Nat.cast : ℕ → ℝ) *ᵥ v = l • v) :
    0 < l ∧ entropy (edgeShift M) = Real.log l := by
  obtain ⟨a, ha⟩ := Finite.exists_min v
  obtain ⟨b, hb⟩ := Finite.exists_max v
  let N (n : ℕ) : ℝ := (Ln (edgeShift M) n).ncard
  let V := ∑ i, v i
  have Vp : 0 < V := Finset.sum_pos (fun i _ => hv i) Finset.univ_nonempty
  have N1 (n : ℕ) : 1 ≤ N n := Nat.one_le_cast.mpr (ncard_pos (nonempty h) n)
  have pw (n : ℕ) (i : I) : ∑ j, ((M ^ n) i j : ℝ) * v j = l ^ n * v i := by
    have : (M.map (Nat.cast : ℕ → ℝ)) ^ n *ᵥ v = l ^ n • v := by
      induction n with
      | zero => simp
      | succ n ih => rw [pow_succ, ← mulVec_mulVec, e, mulVec_smul, ih, smul_smul, pow_succ']
    rw [cast_pow] at this
    exact congrFun this i
  have sum (n : ℕ) (hn : 1 ≤ n) : N n = ∑ i, ∑ j, ((M ^ n) i j : ℝ) := by
    simp only [N, card_words h hn]
    push_cast
    rfl
  -- the two estimates
  have lower (n : ℕ) (hn : 1 ≤ n) : v a * N n ≤ l ^ n * V := by
    rw [sum n hn, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [← pw, Finset.mul_sum]
    exact Finset.sum_le_sum fun j _ => by
      rw [mul_comm]; exact mul_le_mul_of_nonneg_left (ha j) (Nat.cast_nonneg _)
  have upper (n : ℕ) (hn : 1 ≤ n) : l ^ n * V ≤ v b * N n := by
    rw [sum n hn, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [← pw, Finset.mul_sum]
    exact Finset.sum_le_sum fun j _ => by
      rw [mul_comm (v b)]; exact mul_le_mul_of_nonneg_left (hb j) (Nat.cast_nonneg _)
  have lp : 0 < l := by
    have := (mul_pos (hv a) (zero_lt_one.trans_le (N1 1))).trans_le (lower 1 le_rfl)
    rw [pow_one] at this
    exact pos_of_mul_pos_left this Vp.le
  refine ⟨lp, tendsto_nhds_unique (entropy_limit (nonempty h)).1 ?_⟩
  -- take logarithms and divide by `n`
  have lim (c : ℝ) : Tendsto (fun n : ℕ => Real.log l + c / n) atTop (𝓝 (Real.log l)) := by
    simpa using tendsto_const_nhds.add (tendsto_const_div_atTop_nhds_zero_nat c)
  have lg (n : ℕ) : Real.log (l ^ n * V) = n * Real.log l + Real.log V := by
    rw [Real.log_mul (by positivity) Vp.ne', Real.log_pow]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (lim (Real.log V - Real.log (v b)))
    (lim (Real.log V - Real.log (v a))) ?_ ?_
  all_goals
    filter_upwards [eventually_ge_atTop 1] with n hn
    have np : (0 : ℝ) < n := by exact_mod_cast hn
    have Np := zero_lt_one.trans_le (N1 n)
  · rw [← sub_nonneg]
    have := Real.log_le_log (by positivity) (upper n hn)
    rw [lg, Real.log_mul (hv b).ne' Np.ne'] at this
    rw [show Real.log (N n) / n - (Real.log l + (Real.log V - Real.log (v b)) / n) =
      (Real.log (v b) + Real.log (N n) - (n * Real.log l + Real.log V)) / n by field_simp; ring]
    exact div_nonneg (by linarith) np.le
  · rw [← sub_nonneg]
    have := Real.log_le_log (mul_pos (hv a) Np) (lower n hn)
    rw [lg, Real.log_mul (hv a).ne' Np.ne'] at this
    rw [show Real.log l + (Real.log V - Real.log (v a)) / n - Real.log (N n) / n =
      (n * Real.log l + Real.log V - (Real.log (v a) + Real.log (N n))) / n by field_simp; ring]
    exact div_nonneg (by linarith) np.le

/-- Step 4: a positive power gives a positive eigenvector. -/
theorem exists_eigenvector [Nonempty I] {M : Matrix I I ℕ} (h : NoZero M)
    (hk : ∃ k, ∀ i j, 0 < (M ^ k) i j) :
    ∃ (l : ℝ) (v : I → ℝ), (∀ i, 0 < v i) ∧ M.map (Nat.cast : ℕ → ℝ) *ᵥ v = l • v := by
  obtain ⟨k, kp, hk⟩ : ∃ k, 0 < k ∧ ∀ i j, 0 < (M ^ k) i j := by
    obtain ⟨k, hk⟩ := hk
    rcases k.eq_zero_or_pos with rfl | kp
    · -- if the unit matrix is positive, there is only one vertex
      have one (i j : I) : i = j := by
        by_contra ne
        simpa [Matrix.one_apply, ne] using hk i j
      refine ⟨1, one_pos, fun i j => ?_⟩
      obtain ⟨j', hj⟩ := h.1 i
      rw [pow_one, one j j']
      exact Nat.pos_of_ne_zero hj
    · exact ⟨k, kp, hk⟩
  let P := M.map (Nat.cast : ℕ → ℝ)
  have P0 (n : ℕ) (i j : I) : 0 ≤ (P ^ n) i j := by
    rw [cast_pow]
    exact Nat.cast_nonneg _
  obtain ⟨m, mp, u, up, eu⟩ := Positive.Perron.bestRatio (P ^ k) fun i j => by
    rw [cast_pow]
    exact Nat.cast_pos.mpr (hk i j)
  let l := m ^ (1 / k : ℝ)
  have lp : 0 < l := Real.rpow_pos_of_pos mp _
  have lk : l ^ k = m := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul mp.le, one_div_mul_cancel (by positivity),
      Real.rpow_one]
  let f (j : ℕ) : I → ℝ := (l⁻¹) ^ j • (P ^ j *ᵥ u)
  have f0 : f 0 = u := by simp [f]
  have fk : f k = u := by
    simp only [f]
    rw [eu, smul_smul, inv_pow, lk, inv_mul_cancel₀ mp.ne', one_smul]
  refine ⟨l, ∑ j ∈ Finset.range k, f j, fun i => ?_, ?_⟩
  · rw [Finset.sum_apply]
    refine Finset.sum_pos' (fun j _ => ?_) ⟨0, Finset.mem_range.mpr kp, by rw [f0]; exact up i⟩
    exact mul_nonneg (by positivity) (mulVec_nonneg' (P0 j) (fun i => (up i).le) i)
  · have step (j : ℕ) : P *ᵥ f j = l • f (j + 1) := by
      simp only [f]
      rw [mulVec_smul, mulVec_mulVec, ← pow_succ', smul_smul, pow_succ (l⁻¹) j, mul_comm l,
        mul_assoc, inv_mul_cancel₀ lp.ne', mul_one]
    have sh : ∑ j ∈ Finset.range k, f (j + 1) = ∑ j ∈ Finset.range k, f j := by
      have a := Finset.sum_range_succ f k
      rw [Finset.sum_range_succ', f0, fk] at a
      exact add_right_cancel a
    change P *ᵥ _ = _
    rw [Matrix.mulVec_sum, ← sh, Finset.smul_sum]
    exact Finset.sum_congr rfl fun j _ => step j

/-- top.symbolic.perron.proof, all three parts. -/
theorem perron [Nonempty I] (M : Matrix I I ℕ) :
    (∀ n : ℕ, 1 ≤ n → {x ∈ edgeShift M | shift^[n] x = x}.Finite ∧
      {x ∈ edgeShift M | shift^[n] x = x}.ncard = (M ^ n).trace) ∧
    ((∀ i, ∃ j, M i j ≠ 0) → (∀ j, ∃ i, M i j ≠ 0) →
      (∀ n : ℕ, 1 ≤ n → (Ln (edgeShift M) n).ncard = ∑ i, ∑ j, (M ^ n) i j) ∧
      (∃ ρ : ℝ, IsGreatest {r | ∃ z : ℂ,
          Module.End.HasEigenvalue (Matrix.mulVecLin (M.map (Nat.cast : ℕ → ℂ))) z ∧ ‖z‖ = r} ρ ∧
        entropy (edgeShift M) = Real.log ρ) ∧
      (∀ (l : ℝ) (v : I → ℝ), (∀ i, 0 < v i) → M.map (Nat.cast : ℕ → ℝ) *ᵥ v = l • v →
        entropy (edgeShift M) = Real.log l) ∧
      ((∃ k, ∀ i j, 0 < (M ^ k) i j) →
        ∃ (l : ℝ) (v : I → ℝ), (∀ i, 0 < v i) ∧ M.map (Nat.cast : ℕ → ℝ) *ᵥ v = l • v)) :=
  ⟨fun _ hn => periodic M hn, fun r c => ⟨fun _ hn => card_words ⟨r, c⟩ hn,
    entropy_radius ⟨r, c⟩, fun _ _ hv e => (entropy_eigenvector ⟨r, c⟩ hv e).2,
    exists_eigenvector ⟨r, c⟩⟩⟩

end Arche.Lessons.Symbolic.Perron
