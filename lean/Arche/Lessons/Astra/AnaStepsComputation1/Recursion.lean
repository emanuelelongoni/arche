import Mathlib

/-! The characteristic polynomial applied to the shift. A boundary pole can be
split off as a geometric sequence. An interior pole, even if repeated, can
instead be restored by a stable first order solve. -/
namespace Arche.Lessons.Astra.AnaStepsComputation1.Recursion

open Polynomial Finset
noncomputable section

def rho (m : ℕ) (a : ℕ → ℂ) : ℂ[X] := ∑ j ∈ range (m+1), C (a j) * X ^ j

def Root (p : ℂ[X]) : Prop :=
  ∀ w : ℂ, p.eval w = 0 → ‖w‖ ≤ 1 ∧ (‖w‖ = 1 → p.derivative.eval w ≠ 0)

def shift : Module.End ℂ (ℕ → ℂ) where
  toFun x k := x (k+1)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

lemma shift_pow (x : ℕ → ℂ) (j k : ℕ) : (shift ^ j) x k = x (k+j) := by
  induction j generalizing k with
  | zero => rfl
  | succ j ih =>
    rw [pow_succ', mul_apply_eq_comp]
    change (shift ^ j) x (k+1) = _
    rw [ih, show k+1+j = k+(j+1) by omega]

lemma applyRho (m : ℕ) (a x : ℕ → ℂ) (k : ℕ) :
    aeval shift (rho m a) x k = ∑ j ∈ range (m+1), a j * x (k+j) := by
  simp only [rho, map_sum, map_mul, aeval_C, aeval_X_pow, LinearMap.sum_apply,
    Finset.sum_apply, mul_apply_eq_comp, Module.algebraMap_end_apply, Pi.smul_apply,
    smul_eq_mul, shift_pow]

lemma degreeRho {m : ℕ} {a : ℕ → ℂ} (ha : a m = 1) :
    rho m a ≠ 0 ∧ (rho m a).natDegree ≤ m := by
  have coeff (n : ℕ) : (rho m a).coeff n = if n < m+1 then a n else 0 := by
    simp [rho]
  constructor
  · intro h
    have := coeff m
    simp [h, ha] at this
  · apply natDegree_le_iff_coeff_eq_zero.mpr
    intro N h
    rw [coeff, ite_eq_right (by omega)]

lemma eigBound {w : ℂ} (hw : ‖w‖ ≤ 1) {y : ℕ → ℂ} (hy : shift y = w • y)
    (k : ℕ) : ‖y k‖ ≤ ‖y 0‖ := by
  induction k with
  | zero => exact le_rfl
  | succ k ih =>
    change ‖shift y k‖ ≤ _
    rw [hy, Pi.smul_apply, norm_smul]
    exact (mul_le_of_le_one_left (norm_nonneg _) hw).trans ih

def Estimate (m : ℕ) (p : ℂ[X]) : Prop :=
  ∃ K : ℝ, 1 ≤ K ∧ ∀ x : ℕ → ℂ, aeval shift p x = 0 →
    ∀ B : ℝ, 0 ≤ B → (∀ j < m, ‖x j‖ ≤ B) → ∀ k, ‖x k‖ ≤ K * B

lemma interior {q : ℂ[X]} {m : ℕ} (ih : Estimate m q) {w : ℂ} (hw : ‖w‖ < 1) :
    Estimate (m+1) ((X - C w)*q) := by
  obtain ⟨K,hK,h⟩ := ih
  have hd : 0 < 1 - ‖w‖ := by linarith
  let L := 2*K / (1 - ‖w‖)
  have hL : 1 ≤ L := by
    apply (le_div_iff₀ hd).mpr
    linarith [norm_nonneg w]
  refine ⟨L,hL,?_⟩
  intro x hx B hB hi k
  let y := shift x - w • x
  have hy : aeval shift q y = 0 := by
    rw [mul_comm, map_mul, mul_apply_eq_comp, map_sub, aeval_X, aeval_C,
      LinearMap.sub_apply, Module.algebraMap_end_apply] at hx
    exact hx
  have hiy : ∀ j < m, ‖y j‖ ≤ 2 * B := by
    intro j hj
    change ‖x (j+1) - w * x j‖ ≤ _
    apply (norm_sub_le _ _).trans
    rw [norm_mul, two_mul]
    exact add_le_add (hi _ (by omega))
      ((mul_le_of_le_one_left (norm_nonneg _) hw.le).trans (hi _ (by omega)))
  have hb := h y hy _ (by positivity) hiy
  induction k with
  | zero => exact (hi 0 (by omega)).trans (le_mul_of_one_le_left hB hL)
  | succ k hk =>
    have he : x (k+1) = y k + w * x k := (sub_add_cancel _ _).symm
    rw [he]
    apply (norm_add_le _ _).trans
    rw [norm_mul]
    apply (add_le_add (hb k) (mul_le_mul_of_nonneg_left hk (norm_nonneg w))).trans
    have heL : L * (1 - ‖w‖) = 2*K := div_mul_cancel₀ _ hd.ne'
    linarith [congrArg (fun z : ℝ => z * B) heL]

lemma boundary {q : ℂ[X]} {m : ℕ} (ih : Estimate m q) (hq : q.natDegree ≤ m)
    {w : ℂ} (hw : ‖w‖ = 1) (hne : q.eval w ≠ 0) :
    Estimate (m+1) ((X - C w)*q) := by
  obtain ⟨K,hK,h⟩ := ih
  let D := ∑ i ∈ range (m+1), ‖q.coeff i‖
  let L := ‖(q.eval w)⁻¹‖ * D
  have hD : 0 ≤ D := Finset.sum_nonneg fun _ _ => norm_nonneg _
  have hL : 0 ≤ L := by unfold L; positivity
  refine ⟨K*(1+L)+L, by nlinarith, ?_⟩
  intro x hx B hB hi k
  let y := aeval shift q x
  have hy : shift y = w • y := by
    rw [map_mul, mul_apply_eq_comp, map_sub, aeval_X, aeval_C,
      LinearMap.sub_apply, Module.algebraMap_end_apply, sub_eq_zero] at hx
    exact hx
  have h0 : ‖y 0‖ ≤ D * B := by
    change ‖aeval shift q x 0‖ ≤ D * B
    have hq' : q = rho m q.coeff := q.as_sum_range_C_mul_X_pow' (by omega)
    rw [hq', applyRho]
    unfold D
    rw [Finset.sum_mul]
    apply (norm_sum_le _ _).trans
    apply Finset.sum_le_sum
    intro i hi'
    rw [norm_mul, zero_add]
    exact mul_le_mul_of_nonneg_left (hi i (mem_range.mp hi')) (norm_nonneg _)
  let z := (q.eval w)⁻¹ • y
  have hz : ∀ n, ‖z n‖ ≤ L * B := by
    intro n
    unfold z L
    rw [Pi.smul_apply, norm_smul, mul_assoc]
    exact mul_le_mul_of_nonneg_left ((eigBound hw.le hy n).trans h0) (norm_nonneg _)
  have hxz : aeval shift q (x-z) = 0 := by
    unfold z
    rw [map_sub, map_smul, Module.End.aeval_apply_of_mem_apply_eq_smul hy,
      inv_smul_smul₀ hne]
    exact sub_self y
  have hi' : ∀ j < m, ‖(x-z) j‖ ≤ (1+L)*B := by
    intro j hj
    rw [Pi.sub_apply, add_mul, one_mul]
    exact (norm_sub_le _ _).trans (add_le_add (hi j (by omega)) (hz j))
  have hb := h (x-z) hxz _ (by positivity) hi' k
  rw [← sub_add_cancel (x k) (z k), add_mul, mul_assoc]
  exact (norm_add_le _ _).trans (add_le_add hb (hz k))

lemma derivative_root (q : ℂ[X]) (w : ℂ) :
    (derivative ((X - C w)*q)).eval w = q.eval w := by
  simp [derivative_mul]

lemma estimate (m : ℕ) {p : ℂ[X]} (hp : p ≠ 0) (hd : p.natDegree ≤ m)
    (hr : Root p) : Estimate m p := by
  induction m generalizing p with
  | zero =>
    have he := eq_C_of_natDegree_le_zero hd
    have hc : p.coeff 0 ≠ 0 := by
      intro h
      rw [h, map_zero] at he
      exact hp he
    refine ⟨1, le_rfl, ?_⟩
    intro x hx B hB hi k
    rw [he, aeval_C, Module.algebraMap_end_apply, smul_eq_zero] at hx
    simpa [hx.resolve_left hc] using hB
  | succ m ih =>
    by_cases h : p.natDegree = 0
    · obtain ⟨K,hK,H⟩ := ih hp (by omega) hr
      exact ⟨K,hK,fun x hx B hB hi => H x hx B hB fun j hj => hi j (by omega)⟩
    obtain ⟨w,hw⟩ := IsAlgClosed.exists_root p (by
      intro hz
      rw [degree_eq_natDegree hp] at hz
      exact h (by exact_mod_cast hz))
    obtain ⟨q,hq⟩ := dvd_iff_isRoot.mpr hw
    obtain ⟨hw1,hw2⟩ := hr w hw
    subst p
    have hq0 : q ≠ 0 := right_ne_zero_of_mul hp
    rw [natDegree_mul (X_sub_C_ne_zero _) hq0, natDegree_X_sub_C] at hd
    have hdq : q.natDegree ≤ m := by omega
    have hrq : Root q := by
      intro z hz
      obtain ⟨hz1,hz2⟩ := hr z (by simp [hz])
      refine ⟨hz1,fun e f => hz2 e ?_⟩
      simp [derivative_mul,hz,f]
    rcases hw1.eq_or_lt with e|e
    · apply boundary (ih hq0 hdq hrq) hdq e
      simpa only [derivative_root] using hw2 e
    · exact interior (ih hq0 hdq hrq) e

def BoundedSolutions (p : ℂ[X]) : Prop :=
  ∀ x : ℕ → ℂ, aeval shift p x = 0 → ∃ B : ℝ, ∀ k, ‖x k‖ ≤ B

lemma necessary {p : ℂ[X]} (h : BoundedSolutions p) : Root p := by
  intro w hw
  let x : ℕ → ℂ := fun k => w ^ k
  have hx : shift x = w • x := by
    funext k
    exact pow_succ' w k
  have hw1 : ‖w‖ ≤ 1 := by
    obtain ⟨B,hB⟩ := h x (by
      rw [Module.End.aeval_apply_of_mem_apply_eq_smul hx, hw, zero_smul])
    by_contra! hlt
    obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt B hlt
    exact (not_le_of_gt hn) (by simpa [x] using hB n)
  refine ⟨hw1,?_⟩
  intro he hd
  obtain ⟨q,hq⟩ := dvd_iff_isRoot.mpr (show p.IsRoot w from hw)
  subst p
  rw [derivative_root] at hd
  let y : ℕ → ℂ := fun k => (k : ℂ) * w^k
  have hy : shift y - w • y = w • x := by
    funext k
    change ((k+1 : ℕ) : ℂ)*w^(k+1) - w*((k:ℂ)*w^k) = w*w^k
    rw [pow_succ, Nat.cast_add, Nat.cast_one]
    ring
  obtain ⟨B,hB⟩ := h y (by
    rw [mul_comm, map_mul, mul_apply_eq_comp, map_sub, aeval_X, aeval_C,
      LinearMap.sub_apply, Module.algebraMap_end_apply, hy, map_smul,
      Module.End.aeval_apply_of_mem_apply_eq_smul hx, hd, zero_smul, smul_zero])
  obtain ⟨n,hn⟩ := exists_nat_gt B
  exact (not_le_of_gt hn) (by simpa [y, norm_mul, he] using hB n)

theorem bound {m : ℕ} (a : ℕ → ℂ) (ha : a m = 1) (hr : Root (rho m a)) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ x : ℕ → ℂ,
      (∀ k, ∑ j ∈ range (m+1), a j * x (k+j) = 0) →
      ∀ B : ℝ, 0 ≤ B → (∀ j < m, ‖x j‖ ≤ B) → ∀ k, ‖x k‖ ≤ K * B := by
  obtain ⟨K,hK,h⟩ := estimate m (degreeRho ha).1 (degreeRho ha).2 hr
  refine ⟨K,hK,?_⟩
  intro x hx
  apply h x
  funext k
  rw [applyRho, hx]
  rfl

theorem complex_iff {m : ℕ} (a : ℕ → ℂ) (ha : a m = 1) :
    (∀ x : ℕ → ℂ, (∀ k, ∑ j ∈ range (m+1), a j * x (k+j) = 0) →
      ∃ B : ℝ, ∀ k, ‖x k‖ ≤ B) ↔ Root (rho m a) := by
  constructor
  · intro h
    apply necessary
    intro x hx
    apply h x
    intro k
    rw [← applyRho, hx]
    rfl
  · intro hr x hx
    obtain ⟨K,_,H⟩ := bound a ha hr
    let B := ∑ j ∈ range m, ‖x j‖
    refine ⟨K*B,H x hx B (Finset.sum_nonneg fun _ _ => norm_nonneg _) ?_⟩
    intro j hj
    exact single_le_sum (f := fun i => ‖x i‖) (fun _ _ => norm_nonneg _) (mem_range.mpr hj)

lemma cast_rec {m : ℕ} {a x : ℕ → ℝ}
    (h : ∀ k, ∑ j ∈ range (m+1), a j * x (k+j) = 0) :
    ∀ k, ∑ j ∈ range (m+1), (a j : ℂ) * (x (k+j) : ℂ) = 0 := by
  intro k
  exact_mod_cast h k

theorem real_iff {m : ℕ} (_hm : 0 < m) (a : ℕ → ℝ) (ha : a m = 1) :
    (∀ x : ℕ → ℝ, (∀ k, ∑ j ∈ range (m+1), a j * x (k+j) = 0) →
      ∃ B : ℝ, ∀ k, ‖x k‖ ≤ B) ↔ Root (rho m (fun i => (a i : ℂ))) := by
  rw [← complex_iff (fun i => (a i : ℂ)) (by simp [ha])]
  constructor
  · intro h x hx
    obtain ⟨B,hB⟩ := h (fun i => (x i).re) (by
      intro k
      simpa [Complex.re_sum] using congrArg Complex.re (hx k))
    obtain ⟨D,hD⟩ := h (fun i => (x i).im) (by
      intro k
      simpa [Complex.im_sum] using congrArg Complex.im (hx k))
    refine ⟨B+D,fun k => (Complex.norm_le_abs_re_add_abs_im _).trans ?_⟩
    simpa only [Real.norm_eq_abs] using add_le_add (hB k) (hD k)
  · intro h x hx
    obtain ⟨B,hB⟩ := h (fun i => (x i : ℂ)) (cast_rec hx)
    exact ⟨B,fun k => by simpa using hB k⟩

theorem real_bound {m : ℕ} (_hm : 0 < m) (a : ℕ → ℝ) (ha : a m = 1)
    (hr : Root (rho m (fun i => (a i : ℂ)))) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ x : ℕ → ℝ,
      (∀ k, ∑ j ∈ range (m+1), a j * x (k+j) = 0) →
      ∀ B : ℝ, 0 ≤ B → (∀ j < m, ‖x j‖ ≤ B) → ∀ k, ‖x k‖ ≤ K * B := by
  obtain ⟨K,hK,H⟩ := bound (m := m) (fun i => (a i : ℂ)) (by simp [ha]) hr
  refine ⟨K,hK,?_⟩
  intro x hx B hB hi k
  have H' := H (fun i => (x i : ℂ)) (cast_rec hx) B hB
    (by intro j hj; simpa using hi j hj) k
  simpa using H'

theorem certificate {m : ℕ} (hm : 0 < m) (a : ℕ → ℂ) (ha : a m = 1) :
    ((∀ x : ℕ → ℂ, (∀ k, ∑ j ∈ range (m+1), a j * x (k+j) = 0) →
      ∃ B : ℝ, ∀ k, ‖x k‖ ≤ B) ↔ Root (rho m a)) ∧
    (Root (rho m a) → ∃ K : ℝ, 1 ≤ K ∧ ∀ x : ℕ → ℂ,
      (∀ k, ∑ j ∈ range (m+1), a j * x (k+j) = 0) →
      ∀ k, ‖x k‖ ≤ K * (range m).sup' (nonempty_range_iff.mpr hm.ne')
        (fun j => ‖x j‖)) ∧
    (∀ b : ℕ → ℝ, (∀ j ≤ m, a j = (b j : ℂ)) →
      ((∀ x : ℕ → ℝ, (∀ k, ∑ j ∈ range (m+1), b j * x (k+j) = 0) →
        ∃ B : ℝ, ∀ k, ‖x k‖ ≤ B) ↔ Root (rho m a))) := by
  refine ⟨complex_iff a ha,?_,?_⟩
  · intro hr
    obtain ⟨K,hK,H⟩ := bound a ha hr
    refine ⟨K,hK,?_⟩
    intro x hx
    apply H x hx
    · exact (norm_nonneg (x 0)).trans
        (le_sup' (fun j => ‖x j‖) (mem_range.mpr hm))
    · intro j hj
      exact le_sup' (fun j => ‖x j‖) (mem_range.mpr hj)
  · intro b hb
    have hbm : b m = 1 := by exact_mod_cast (hb m le_rfl).symm.trans ha
    have he : rho m a = rho m (fun j => (b j : ℂ)) := by
      apply Finset.sum_congr rfl
      intro j hj
      rw [hb j (Nat.le_of_lt_succ (mem_range.mp hj))]
    rw [he]
    exact real_iff hm b hbm

end
end Arche.Lessons.Astra.AnaStepsComputation1.Recursion
