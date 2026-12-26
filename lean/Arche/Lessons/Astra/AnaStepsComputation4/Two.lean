import Arche.Lessons.Astra.AnaStepsComputation4.Local
import Mathlib
namespace Arche.Lessons.Astra.AnaStepsComputation4.Two
open Set Filter
open scoped Topology
noncomputable section

def clock (T : ℝ) (N k : ℕ) := (k:ℝ)*(T/N)

def converges (u v : ℝ) :=
  ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E],
  ∀ T : ℝ, 0 < T → ∀ (f : ℝ → E → E) (y : ℝ → E) (z : ℕ → ℕ → E),
  ContinuousOn (Function.uncurry f) (Icc 0 T ×ˢ univ) →
  (∃ L : ℝ, 0 ≤ L ∧ ∀ t ∈ Icc 0 T, ∀ x w, ‖f t x - f t w‖ ≤ L * ‖x-w‖) →
  (∀ t ∈ Icc 0 T, HasDerivWithinAt y (f t (y t)) (Icc 0 T) t) →
  (∀ N k : ℕ, k + 2 ≤ N → z N (k+2) = z N (k+1) + (T/N) •
    (v • f (clock T N (k+1)) (z N (k+1)) + u • f (clock T N k) (z N k))) →
  (∀ ε : ℝ, 0 < ε → ∀ᶠ N in atTop, ∀ j < 2, ‖y (clock T N j) - z N j‖ ≤ ε) →
  ∀ ε : ℝ, 0 < ε → ∀ᶠ N in atTop, ∀ k ≤ N, ‖y (clock T N k) - z N k‖ ≤ ε

lemma necessary (u v : ℝ) (hc : converges u v) : u+v = 1 := by
  let z (N k : ℕ) := clock 1 N k * (u+v)
  have init : ∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℕ in atTop,
      ∀ j < 2, ‖clock 1 N j - z N j‖ ≤ ε := by
    intro ε he
    have tend : Tendsto (fun n : ℕ => 1/(n:ℝ) - 1/n*(u+v)) atTop (𝓝 0) := by
      simpa using tendsto_one_div_atTop_nhds_zero_nat.sub
        (tendsto_one_div_atTop_nhds_zero_nat.mul_const (u+v))
    filter_upwards [tend.norm.eventually (gt_mem_nhds (by simpa using he : ‖(0:ℝ)‖ < ε))]
      with N h
    intro j hj
    interval_cases j
    · simpa [clock,z] using he.le
    · simpa [clock,z] using h.le
  have out := hc ℝ 1 one_pos (fun _ _ => 1) id z continuousOn_const
    ⟨0,le_rfl,by simp⟩ (fun t _ => hasDerivWithinAt_id _ _)
    (by intro N k _;simp [clock,z];ring) init
  by_contra hn
  have pos := norm_pos_iff.mpr (sub_ne_zero.mpr (Ne.symm hn))
  obtain ⟨N,hN,h⟩ := ((eventually_gt_atTop 0).and (out _ (half_pos pos))).exists
  have H := h N le_rfl
  have t : clock 1 N N = 1 := by unfold clock;field_simp
  simp only [id,z,t,one_mul] at H
  linarith

lemma estimate (e : ℕ → ℝ) {N : ℕ} {h D δ : ℝ} (hh : 0 < h) (hd : 0 ≤ D)
    (he : 0 < δ) (init : ∀ j < 2, e j ≤ δ)
    (step : ∀ k : ℕ, k+2 ≤ N → ∀ R : ℝ, e k ≤ R → e (k+1) ≤ R →
      e (k+2) ≤ (1+h*D)*R + h*δ) (j : ℕ) (hj : j ≤ N) :
    e j ≤ (δ + (N:ℝ)*h*δ)*Real.exp (N*(h*D)) := by
  let B (i : ℕ) := (δ + (i:ℝ)*h*δ)*(1+h*D)^i
  have base : 1 ≤ 1+h*D := le_add_of_nonneg_right (by positivity)
  have mono : Monotone B := by
    intro i j ij
    unfold B
    gcongr
  have bound (i : ℕ) (hi : i ≤ N) : e i ≤ B i := by
    induction i using Nat.twoStepInduction with
    | zero => simpa [B] using init 0 (by decide)
    | one => exact (init 1 (by decide)).trans (by simpa [B] using mono (Nat.zero_le 1))
    | more i ih jh =>
      refine (step i hi _ ((ih (by omega)).trans (mono (Nat.le_succ i))) (jh (by omega))).trans ?_
      have one := one_le_pow₀ base (n := i+2)
      have good := mul_le_mul_of_nonneg_left one (by positivity : 0 ≤ h*δ)
      unfold B
      rw [pow_succ _ (i+1)]
      rw [pow_succ _ (i+1)] at good
      push_cast
      simp only [Nat.succ_eq_add_one]
      linarith only [good]
  refine ((bound j hj).trans (mono hj)).trans ?_
  unfold B
  rw [Real.exp_natCast_mul]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
    (by simpa [add_comm] using Real.add_one_le_exp (h*D)) _) (by positivity)

lemma sufficient (u v : ℝ) (sum : u+v = 1) : converges u v := by
  intro E _ _ _ T ht f y z hf lip hy calcZ start ε he
  obtain ⟨L,hl,lip⟩ := lip
  let D := (|v|+|u|)*L
  have hd : 0 ≤ D := by unfold D;positivity
  let δ := ε / ((1+T)*Real.exp (T*D))
  have pos : 0 < δ := by unfold δ; positivity
  filter_upwards [eventually_gt_atTop 0, start δ pos, Local.defect u v sum ht f y hf hy δ pos]
    with N hn initial localErr
  intro j hj
  let h := T / (N:ℝ)
  let t := clock T N
  let x (i : ℕ) := y (t i)
  let d (i : ℕ) := x i - z N i
  let e (i : ℕ) := ‖d i‖
  let g (i : ℕ) := f (t i) (x i)
  let F (i : ℕ) := f (t i) (z N i)
  have hh : 0 < h := by unfold h;positivity
  have mesh : (N:ℝ)*h = T := by unfold h;field_simp
  have le (i : ℕ) (hi : i ≤ N) (R : ℝ) (he : e i ≤ R) : ‖g i - F i‖ ≤ L*R := by
    have mem : t i ∈ Icc 0 T := by
      change 0 ≤ (i:ℝ)*h ∧ (i:ℝ)*h ≤ T
      exact ⟨by positivity, (mul_le_mul_of_nonneg_right (by exact_mod_cast hi : (i:ℝ) ≤ N)
        hh.le).trans_eq mesh⟩
    exact (lip _ mem _ _).trans (mul_le_mul_of_nonneg_left he hl)
  have step (k : ℕ) (hk : k+2 ≤ N) (R : ℝ) (hk0 : e k ≤ R) (hk1 : e (k+1) ≤ R) :
      e (k+2) ≤ (1+h*D)*R + h*δ := by
    let r := x (k+2) - x (k+1) - h • (v • g (k+1) + u • g k)
    have err : ‖r‖ ≤ h*δ := localErr k hk
    have upd : z N (k+2) = z N (k+1) + h • (v • F (k+1) + u • F k) := calcZ N k hk
    have eq : d (k+2) = d (k+1) + h • (v • (g (k+1) - F (k+1)) + u • (g k - F k)) + r := by
      unfold d r
      rw [upd]
      module
    unfold e
    rw [eq]
    apply (norm_add_le _ _).trans
    apply add_le_add _ err
    apply (norm_add_le _ _).trans
    rw [norm_smul,Real.norm_of_nonneg hh.le]
    have w := norm_add_le (v • (g (k+1) - F (k+1))) (u • (g k - F k))
    rw [norm_smul,norm_smul,Real.norm_eq_abs, Real.norm_eq_abs] at w
    exact (add_le_add hk1 (mul_le_mul_of_nonneg_left (w.trans (add_le_add
      (mul_le_mul_of_nonneg_left (le _ (by omega) R hk1) (abs_nonneg _))
      (mul_le_mul_of_nonneg_left (le _ (by omega) R hk0) (abs_nonneg _)))) hh.le)).trans_eq
      (by unfold D;ring)
  refine (estimate e hh hd pos initial step j hj).trans_eq ?_
  rw [← mul_assoc (N:ℝ) h D,mesh]
  unfold δ
  field_simp

def exactTests (u v : ℝ) := ∀ t h : ℝ, 0 < h →
    1 = (1:ℝ) + h*(v*0+u*0) ∧
    t+2*h = t+h+h*(v*1+u*1) ∧
    (t+2*h)^2 = (t+h)^2+h*(v*(2*(t+h))+u*(2*t))

theorem certificate :
    (∀ u v : ℝ, exactTests u v ↔ u = -1/2 ∧ v = 3/2) ∧
    converges (-1/2) (3/2) ∧ (∀ u v : ℝ, converges u v ↔ u+v = 1) ∧
    (∀ w : ℂ, w^2-w = 0 ↔ w = 0 ∨ w = 1) ∧
    (∀ w : ℂ, w^2-w = 0 → ‖w‖ ≤ 1 ∧ 2*w-1 ≠ 0) := by
  have roots (w : ℂ) : w^2-w = 0 ↔ w = 0 ∨ w = 1 := by
    rw [show w^2-w=w*(w-1) by ring,mul_eq_zero,sub_eq_zero]
  refine ⟨?_,sufficient _ _ (by norm_num),fun u v => ⟨necessary u v,sufficient u v⟩,roots,?_⟩
  · intro u v
    constructor
    · intro h
      obtain ⟨_,l,q⟩ := h 0 1 one_pos
      constructor <;> linarith
    · rintro ⟨rfl,rfl⟩ t h _
      refine ⟨?_,?_,?_⟩ <;> ring
  · intro w hw
    rcases (roots w).mp hw with rfl|rfl <;> norm_num

end
end Arche.Lessons.Astra.AnaStepsComputation4.Two
