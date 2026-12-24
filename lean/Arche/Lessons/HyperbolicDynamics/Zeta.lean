import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Tactic
import TauCeti.RingTheory.PowerSeries.Log.Basic
import TauCeti.RingTheory.PowerSeries.Exp.Subst
import TauCeti.LinearAlgebra.Matrix.Charpoly.Roots

namespace Arche.Lessons.HyperbolicDynamics.Zeta
open Function PowerSeries
noncomputable section

variable {r : ℕ}

/-- The two-sided sequences that follow the arrows of `M`. -/
def Shift (M : Matrix (Fin r) (Fin r) ℕ) : Set (ℤ → Fin r) := {x | ∀ k, M (x k) (x (k+1)) = 1}

/-- The shift, `(σ x)_k = x_{k+1}`. -/
def σ {α : Type*} (x : ℤ → α) : ℤ → α := fun k => x (k+1)

lemma σ_iter {α : Type*} (n : ℕ) (x : ℤ → α) (k : ℤ) : σ^[n] x k = x (k+n) := by
  induction n generalizing x with
  | zero => simp
  | succ n ih => rw [iterate_succ_apply, ih]; simp [σ]; ring_nf

/-- The number `N_k` of points of the shift of finite type with `σ^k x = x`. -/
def N (M : Matrix (Fin r) (Fin r) ℕ) (k : ℕ) : ℕ := {x ∈ Shift M | σ^[k] x = x}.ncard

/-- Step 1: an entry of a power is the sum over all words of the products of entries. -/
lemma power (M : Matrix (Fin r) (Fin r) ℕ) (n : ℕ) (a b : Fin r) :
    (M^n) a b = ∑ w : Fin (n+1) → Fin r,
      if w 0 = a ∧ w (Fin.last n) = b then ∏ i : Fin n, M (w i.castSucc) (w i.succ) else 0 := by
  induction n generalizing a with
  | zero =>
    rw [← (Equiv.funUnique (Fin 1) (Fin r)).symm.sum_comp]
    by_cases h : a = b
    · subst h; simp
    · have (x : Fin r) : ¬ (x = a ∧ x = b) := fun e => h (e.1.symm.trans e.2)
      simp [h, this]
  | succ n ih =>
    rw [pow_succ', Matrix.mul_apply, ← (Fin.consEquiv (fun _ => Fin r)).sum_comp,
      Fintype.sum_prod_type]
    simp_rw [ih, Finset.mul_sum]
    rw [Finset.sum_comm]
    simp_rw [Fin.prod_univ_succ]
    rw [Finset.sum_comm (γ := Fin r)]
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [Finset.sum_eq_single (w 0), Finset.sum_eq_single a]
    · by_cases h : w (Fin.last n) = b
      · simp [Fin.consEquiv, h, ← Fin.succ_last, Fin.castSucc_succ]
      · simp [Fin.consEquiv, h, ← Fin.succ_last]
    · intro c _ hc; simp [Fin.consEquiv, hc]
    · simp
    · intro c _ hc; simp [Ne.symm hc]
    · simp

/-- Step 1: the trace is the sum of the products along all closed words. -/
lemma traceSum (M : Matrix (Fin r) (Fin r) ℕ) (n : ℕ) :
    (M^n).trace = ∑ w : Fin (n+1) → Fin r,
      if w (Fin.last n) = w 0 then ∏ i : Fin n, M (w i.castSucc) (w i.succ) else 0 := by
  simp_rw [Matrix.trace, Matrix.diag, power]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [Finset.sum_eq_single (w 0)]
  · simp
  · intro c _ hc; simp [Ne.symm hc]
  · simp

/-- Step 1: a periodic sequence is determined by its first symbols, which form a closed path. -/
theorem trace (M : Matrix (Fin r) (Fin r) ℕ) (hM : ∀ i j, M i j = 0 ∨ M i j = 1) {k : ℕ}
    (hk : 1 ≤ k) : N M k = (M^k).trace := by
  classical
  have prod (w : Fin (k+1) → Fin r) : ∏ i : Fin k, M (w i.castSucc) (w i.succ) =
      if ∀ i : Fin k, M (w i.castSucc) (w i.succ) = 1 then 1 else 0 := by
    split_ifs with h
    · exact Finset.prod_eq_one fun i _ => h i
    · push Not at h
      obtain ⟨i,hi⟩ := h
      exact Finset.prod_eq_zero (Finset.mem_univ i) ((hM _ _).resolve_right hi)
  have kp : (0:ℤ) < k := by omega
  rw [traceSum]
  simp_rw [prod, ← ite_and]
  rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one, ← Set.ncard_coe_finset]
  unfold N
  refine Set.ncard_congr (fun x _ (i : Fin (k+1)) => x (i.val:ℤ)) ?_ ?_ ?_
  · rintro x ⟨hx,hp⟩
    have := congrFun hp 0
    rw [σ_iter] at this
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq]
    refine ⟨by simpa using this, fun i => by simpa using hx i⟩
  · rintro x y ⟨_,hx⟩ ⟨_,hy⟩ e
    have red (z : ℤ → Fin r) (hz : σ^[k] z = z) (j : ℤ) : z (j % k) = z j := by
      have per : Periodic z (k:ℤ) := fun t => by rw [← σ_iter k z t, hz]
      rw [Int.emod_def, mul_comm]
      exact per.sub_int_mul_eq _
    funext j
    rw [← red x hx, ← red y hy]
    have h0 := Int.emod_nonneg j kp.ne'
    have h1 := Int.emod_lt_of_pos j kp
    have := congrFun e ⟨(j % k).toNat, by omega⟩
    simpa [Int.toNat_of_nonneg h0] using this
  · intro w hw
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hw
    let x : ℤ → Fin r := fun j => w ⟨(j % k).toNat, by
      have := Int.emod_lt_of_pos j kp; omega⟩
    have val (i : Fin (k+1)) : x i.val = w i := by
      rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp i.isLt) with h|h
      · have : i = Fin.last k := Fin.ext h
        subst this
        rw [hw.1]
        simp only [x, Fin.val_last, Int.emod_self]
        rfl
      · simp only [x]
        congr 1
        ext
        change ((i.val:ℤ) % k).toNat = i.val
        rw [Int.emod_eq_of_lt (by positivity) (by exact_mod_cast h)]
        simp
    have per (j : ℤ) : x (j+k) = x j := by simp [x]
    refine ⟨x, ⟨fun j => ?_, funext fun j => by rw [σ_iter, per]⟩, funext val⟩
    have h0 := Int.emod_nonneg j kp.ne'
    have h1 := Int.emod_lt_of_pos j kp
    have a := val (Fin.castSucc ⟨(j % k).toNat, by omega⟩)
    have b := val (Fin.succ ⟨(j % k).toNat, by omega⟩)
    simp only [Fin.val_castSucc, Fin.val_succ, Nat.cast_add, Nat.cast_one,
      Int.toNat_of_nonneg h0] at a b
    have e := hw.2 ⟨(j % k).toNat, by omega⟩
    rw [← a, ← b] at e
    have e1 : x (j % k) = x j := by simp [x]
    have e2 : x (j % k + 1) = x (j+1) := by simp [x]
    rwa [e1, e2] at e

/-- The series `∑_{k≥1} (a_k/k) z^k`. -/
def series (a : ℕ → ℂ) : PowerSeries ℂ := PowerSeries.mk fun k => (k : ℂ)⁻¹ * a k

lemma series_zero (a : ℕ → ℂ) : constantCoeff (series a) = 0 := by simp [series]

/-- Step 2: one eigenvalue, `exp (∑ μ^k z^k / k) (1 - μ z) = 1`. -/
lemma one (μ : ℂ) : (exp ℂ).subst (series fun k => μ^k) * (1 - C μ * X) = 1 := by
  have h := subst_exp_mul_one_sub_C_mul_X (A := ℂ) μ
  convert h using 4
  ext n
  simp [series, Algebra.smul_def]

/-- Step 2: multiply the equations for all eigenvalues. -/
lemma many (s : Multiset ℂ) :
    (exp ℂ).subst (series fun k => (s.map (· ^ k)).sum) *
      (s.map fun μ => 1 - C μ * X).prod = 1 := by
  induction s using Multiset.induction with
  | empty =>
    have : series (fun k => ((0 : Multiset ℂ).map (· ^ k)).sum) = 0 := by ext; simp [series]
    rw [this]
    have h := one 0
    have e : series (fun k => (0:ℂ)^k) = 0 := by
      ext n; rcases n with _|n <;> simp [series]
    simpa [e] using h
  | cons μ s ih =>
    have : series (fun k => ((μ ::ₘ s).map (· ^ k)).sum) =
        series (fun k => μ^k) + series fun k => (s.map (· ^ k)).sum := by
      ext; simp [series, mul_add]
    rw [this, subst_exp_add (HasSubst.of_constantCoeff_zero' (series_zero _))
      (HasSubst.of_constantCoeff_zero' (series_zero _)), Multiset.map_cons, Multiset.prod_cons,
      mul_mul_mul_comm, one, ih, one_mul]

/-- top.hyperbolic-dynamics.zeta.proof. For a matrix with entries 0 and 1 the numbers of periodic
points of the shift of finite type are the traces of the powers, and the zeta function is the
inverse of `det (I - zM)`. -/
theorem zeta (M : Matrix (Fin r) (Fin r) ℕ) (hM : ∀ i j, M i j = 0 ∨ M i j = 1) :
    (∀ k, 1 ≤ k → N M k = (M^k).trace) ∧
    (exp ℂ).subst (series fun k => (N M k : ℂ)) =
      (Matrix.det (1 - (X : PowerSeries ℂ) • M.map fun m => (m : PowerSeries ℂ)))⁻¹ := by
  refine ⟨fun k => trace M hM, ?_⟩
  let A : Matrix (Fin r) (Fin r) ℂ := M.map (Nat.castRingHom ℂ)
  have hA := IsAlgClosed.splits A.charpoly
  have tr (k : ℕ) : ((M^k).trace : ℂ) = (A.charpoly.roots.map (· ^ k)).sum := by
    have h := Matrix.trace_aeval_eq_sum_roots_charpoly_of_splits hA (Polynomial.X ^ k)
    simp only [map_pow, Polynomial.aeval_X, Polynomial.eval_pow, Polynomial.eval_X] at h
    rw [← h, ← Matrix.map_pow]
    simp [Matrix.trace]
  have ser : series (fun k => (N M k : ℂ)) =
      series fun k => (A.charpoly.roots.map (· ^ k)).sum := by
    ext n
    rcases n with _|n
    · simp [series]
    · simp only [series, coeff_mk]
      rw [trace M hM (by omega), tr]
  have dt : Matrix.det (1 - (X : PowerSeries ℂ) • M.map fun m => (m : PowerSeries ℂ)) =
      (A.charpoly.roots.map fun μ => 1 - C μ * X).prod := by
    have h := congrArg (Polynomial.coeToPowerSeries.ringHom (R := ℂ))
      (Matrix.charpolyRev_eq_prod_roots_charpoly_of_splits hA)
    rw [Matrix.charpolyRev, RingHom.map_det, map_multiset_prod, Multiset.map_map] at h
    convert h using 2
    · ext i j : 1
      have cast (m : ℕ) : (((m : Polynomial ℂ)) : PowerSeries ℂ) = m :=
        map_natCast (Polynomial.coeToPowerSeries.ringHom (R := ℂ)) m
      by_cases e : i = j <;> simp [A, Matrix.map_apply, e, cast]
    · apply Multiset.map_congr rfl
      intro μ _
      simp
  rw [ser, dt]
  apply (PowerSeries.eq_inv_iff_mul_eq_one _).mpr (many _)
  intro h
  have := congrArg constantCoeff (many A.charpoly.roots)
  rw [map_mul, h] at this
  simp at this

/-- top.hyperbolic-dynamics.zeta, the example: the golden mean shift. -/
theorem golden : Matrix.det (1 - (X : PowerSeries ℂ) •
    (!![1,1;1,0] : Matrix (Fin 2) (Fin 2) ℕ).map fun m => (m : PowerSeries ℂ)) = 1 - X - X^2 := by
  rw [Matrix.det_fin_two]; simp; ring

end
end Arche.Lessons.HyperbolicDynamics.Zeta
