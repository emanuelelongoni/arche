import Mathlib

namespace Arche.Lessons.Astra.ClaimsDevAnaOdeLogarithmWheelsThatTurnBack1.Swing
open Matrix
noncomputable section

def Sol (q x v : ℝ → ℝ) :=
  ∀ t, HasDerivAt x (v t) t ∧ HasDerivAt v (-q t * x t) t

def Bounded (x : ℝ → ℝ) := ∃ B : ℝ, ∀ t, |x t| ≤ B

variable {q x v y w : ℝ → ℝ} {T τ : ℝ}

lemma wronskian (hx : Sol q x v) (hy : Sol q y w) (t : ℝ) :
    x t * w t - v t * y t = x 0 * w 0 - v 0 * y 0 := by
  let f (s : ℝ) := x s * w s - v s * y s
  have hd (s : ℝ) : HasDerivAt f 0 s := by
    have d := ((hx s).1.mul (hy s).2).sub ((hx s).2.mul (hy s).1)
    convert d using 1
    ring
  exact is_const_of_deriv_eq_zero (fun s => (hd s).differentiableAt) (fun s => (hd s).deriv) t 0

lemma shift (per : Function.Periodic q T) (hx : Sol q x v) :
    Sol q (fun t => x (t+T)) (fun t => v (t+T)) := by
  intro t
  exact ⟨((hx (t+T)).1.comp_add_const t T), by
    simpa only [per t] using ((hx (t+T)).2.comp_add_const t T)⟩

def Rec (T τ : ℝ) (x : ℝ → ℝ) :=
  ∀ t, x (t+T+T) + x t = τ*x (t+T)

lemma elliptic (hT : 0 < T) (hτ : |τ| < 2) (hc : Continuous x) (h : Rec T τ x) :
    Bounded x := by
  let E (t : ℝ) := x t ^ 2 + x (t+T) ^ 2 - τ*x t*x (t+T)
  have he : Function.Periodic E T := by
    intro t
    unfold E
    rw [show x (t+T+T) = τ*x (t+T) - x t by linarith [h t]]
    ring
  obtain ⟨B,hB⟩ := (he.compact_of_continuous hT.ne' (by unfold E; fun_prop)).bddAbove
  have hp : 0 < 1 - τ^2/4 := by
    obtain ⟨l,r⟩ := abs_lt.mp hτ
    nlinarith [mul_pos (sub_pos.mpr r) (sub_pos.mpr l)]
  refine ⟨Real.sqrt (B / (1 - τ^2/4)),fun t => ?_⟩
  apply Real.le_sqrt_of_sq_le
  rw [sq_abs,le_div_iff₀ hp]
  have hb : E t ≤ B := hB ⟨t,rfl⟩
  unfold E at hb
  nlinarith [sq_nonneg (x (t+T) - τ*x t/2)]

lemma hyperbolic (hτ : 2 < |τ|) (h : Rec T τ x) (hx : x 0 = 1) : ¬ Bounded x := by
  rintro ⟨b,hb⟩
  let s := Set.range (fun t => |x t|)
  have upper : BddAbove s := ⟨b,by rintro _ ⟨t,rfl⟩; exact hb t⟩
  have le (t : ℝ) : |x t| ≤ sSup s := le_csSup upper ⟨t,rfl⟩
  have hs : 0 < sSup s := by simpa [hx] using lt_of_lt_of_le (by simp [hx] : 0 < |x 0|) (le 0)
  have ht : sSup s ≤ (2*sSup s)/|τ| := by
    apply csSup_le (Set.range_nonempty _)
    rintro _ ⟨t,rfl⟩
    change |x t| ≤ _
    rw [le_div_iff₀ (by linarith),mul_comm,← abs_mul]
    have r := h (t-T)
    rw [sub_add_cancel] at r
    rw [← r]
    exact (abs_add_le ..).trans (by linarith [le (t+T),le (t-T)])
  rw [le_div_iff₀ (by linarith)] at ht
  nlinarith

abbrev Mat := Matrix (Fin 2) (Fin 2) ℝ

/-- A fundamental matrix specified by its two position-velocity columns. -/
def Fundamental (q : ℝ → ℝ) (X : ℝ → Mat) :=
  X 0 = 1 ∧ ∀ j, Sol q (fun t => X t 0 j) (fun t => X t 1 j)

variable {X : ℝ → Mat}

lemma det (h : Fundamental q X) (t : ℝ) : (X t).det = 1 := by
  rw [Matrix.det_fin_two,mul_comm (X t 0 1)]
  simpa [h.1] using wronskian (h.2 0) (h.2 1) t

lemma representation (h : Fundamental q X) (hx : Sol q x v) (t : ℝ) :
    x t = X t 0 0*x 0 + X t 0 1*v 0 ∧ v t = X t 1 0*x 0 + X t 1 1*v 0 := by
  have d := det h t
  rw [Matrix.det_fin_two] at d
  have a : x t * X t 1 1 - v t * X t 0 1 = x 0 := by
    simpa [h.1] using wronskian hx (h.2 1) t
  have b : X t 0 0 * v t - X t 1 0 * x t = v 0 := by
    simpa [h.1] using wronskian (h.2 0) hx t
  rw [← a,← b]
  constructor
  · linear_combination -x t * d
  · linear_combination -v t * d

lemma recurrence (h : Fundamental q X) (per : Function.Periodic q T) (hx : Sol q x v) :
    Rec T (X T).trace x ∧ Rec T (X T).trace v := by
  have sh (t : ℝ) : x (t+T) = X t 0 0*x T + X t 0 1*v T ∧
      v (t+T) = X t 1 0*x T + X t 1 1*v T := by
    simpa using representation h (shift per hx) t
  have sh2 (t : ℝ) : x (t+T+T) = X t 0 0*x (T+T) + X t 0 1*v (T+T) ∧
      v (t+T+T) = X t 1 0*x (T+T) + X t 1 1*v (T+T) := by
    simpa using representation h (shift per (shift per hx)) t
  have d := det h T
  rw [Matrix.det_fin_two] at d
  have tr : (X T).trace = X T 0 0 + X T 1 1 := by simp [Matrix.trace,Fin.sum_univ_two]
  obtain ⟨a,b⟩ := representation h hx T
  constructor
  · intro t
    rw [tr,(sh2 t).1,(sh t).1,(sh T).1,(sh T).2,a,b,(representation h hx t).1]
    linear_combination -(X t 0 0*x 0 + X t 0 1*v 0)*d
  · intro t
    rw [tr,(sh2 t).2,(sh t).2,(sh T).1,(sh T).2,a,b,(representation h hx t).2]
    linear_combination -(X t 1 0*x 0 + X t 1 1*v 0)*d

theorem certificate (q : ℝ → ℝ) (_hq : Continuous q) (T : ℝ) (hT : 0 < T)
    (per : Function.Periodic q T) (X : ℝ → Mat) (h : Fundamental q X) :
    (X T).det = 1 ∧
    (|(X T).trace| < 2 → ∀ x v : ℝ → ℝ, Sol q x v → Bounded x ∧ Bounded v) ∧
    (2 < |(X T).trace| → ∃ x v : ℝ → ℝ, Sol q x v ∧ ¬ Bounded x) := by
  refine ⟨det h T,?_,?_⟩
  · intro ht x v hx
    obtain ⟨rx,rv⟩ := recurrence h per hx
    exact ⟨elliptic hT ht (continuous_iff_continuousAt.mpr fun t => (hx t).1.continuousAt) rx,
      elliptic hT ht (continuous_iff_continuousAt.mpr fun t => (hx t).2.continuousAt) rv⟩
  · intro ht
    exact ⟨_,_,h.2 0,hyperbolic ht (recurrence h per (h.2 0)).1 (by simp [h.1])⟩

end
end Arche.Lessons.Astra.ClaimsDevAnaOdeLogarithmWheelsThatTurnBack1.Swing
