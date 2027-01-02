import Mathlib

namespace Arche.Lessons.Astra.ClaimsDevAnaRatesSwingTheShadowOfAWheel2.Arrow
open Real Set
noncomputable section

def phase := arcsin (3/5)
def pos (t : ℝ) := 10 * sin (2*t + phase)
def vel (t : ℝ) := 20 * cos (2*t + phase)

lemma initial : sin phase = 3/5 ∧ cos phase = 4/5 := by
  refine ⟨sin_arcsin (by norm_num) (by norm_num),?_⟩
  rw [phase,cos_arcsin,Real.sqrt_eq_iff_mul_self_eq_of_pos (by norm_num)]
  norm_num

lemma motion (t : ℝ) :
    HasDerivAt pos (vel t) t ∧ HasDerivAt vel (-4 * pos t) t := by
  have h : HasDerivAt (fun x : ℝ => 2*x + phase) 2 t := by
    simpa using (((hasDerivAt_id' t).const_mul 2).add_const phase)
  constructor
  · unfold pos vel
    convert h.sin.const_mul 10 using 1
    ring
  · unfold pos vel
    convert h.cos.const_mul 20 using 1
    ring

lemma unique (x v : ℝ → ℝ) (dx : ∀ t, HasDerivAt x (v t) t)
    (dv : ∀ t, HasDerivAt v (-4*x t) t) (hx : x 0 = 6) (hv : v 0 = 16) :
    x = pos ∧ v = vel := by
  let E (t : ℝ) := 4 * (x t - pos t)^2 + (v t - vel t)^2
  have d (t : ℝ) : HasDerivAt E 0 t := by
    have a := (dx t).sub (motion t).1
    have b := (dv t).sub (motion t).2
    convert ((a.pow 2).const_mul 4).add (b.pow 2) using 1
    simp only [Pi.sub_apply]
    push_cast
    ring
  have zero : E 0 = 0 := by norm_num [E,hx,hv,pos,vel,initial.1,initial.2]
  have e (t : ℝ) : E t = 0 :=
    (is_const_of_deriv_eq_zero (fun t => (d t).differentiableAt)
      (fun t => (d t).deriv) t 0).trans zero
  constructor <;> funext t <;>
    have ht := e t <;> unfold E at ht <;>
    nlinarith [sq_nonneg (x t - pos t),sq_nonneg (v t - vel t)]

def crossing (k : ℤ) := (k * π - phase) / 2

lemma zeros (t : ℝ) : pos t = 0 ↔ ∃ k, t = crossing k := by
  simp only [pos,mul_eq_zero, show (10:ℝ) ≠ 0 by norm_num,false_or,sin_eq_zero_iff]
  apply exists_congr
  intro k
  unfold crossing
  constructor <;> intro h <;> linarith

lemma count (n : ℕ) :
    {t : ℝ | 0 < t ∧ t < n*π/2 ∧ pos t = 0}.ncard = n := by
  let f (i : Fin n) := crossing (i.val + 1)
  have inj : Function.Injective f := by
    intro i j he
    unfold f crossing at he
    push_cast at he
    have e : (i.val : ℝ) = j.val := mul_right_cancel₀ pi_pos.ne' (by linarith)
    exact Fin.ext (by exact_mod_cast e)
  have ha : 0 < phase := arcsin_pos.mpr (by norm_num)
  have hb : phase < π := by unfold phase; linarith [arcsin_le_pi_div_two (3/5), pi_pos]
  have eq : {t : ℝ | 0 < t ∧ t < n*π/2 ∧ pos t = 0} = Set.range f := by
    ext t
    simp only [mem_ofPred_eq, zeros, mem_range]
    constructor
    · rintro ⟨ht,hu,k,rfl⟩
      unfold crossing at ht hu
      have low : 0 < (k : ℝ) := (mul_pos_iff_of_pos_right pi_pos).mp (by linarith)
      have high : (k : ℝ) < n + 1 :=
        (mul_lt_mul_iff_left₀ pi_pos).mp (by linarith)
      have l : 0 < k := by exact_mod_cast low
      have u : k < (n : ℤ) + 1 := by exact_mod_cast high
      refine ⟨⟨(k-1).toNat,by omega⟩,?_⟩
      unfold f
      congr 1
      simp only
      omega
    · rintro ⟨i,rfl⟩
      refine ⟨?_,?_,_,rfl⟩
      · unfold f crossing
        push_cast
        linarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) i.val) pi_pos.le]
      · unfold f crossing
        push_cast
        have h : (i.val : ℝ) + 1 ≤ n := by exact_mod_cast i.isLt
        linarith [mul_le_mul_of_nonneg_right h pi_pos.le]
  rw [eq, ← image_univ, ncard_image_of_injective _ inj,ncard_univ,Nat.card_eq_fintype_card,Fintype.card_fin]

theorem from_the_beginning (x v : ℝ → ℝ) (dx : ∀ t, HasDerivAt x (v t) t)
    (dv : ∀ t, HasDerivAt v (-4*x t) t) (hx : x 0 = 6) (hv : v 0 = 16) :
    v 0 / 2 = 8 ∧ √((x 0)^2 + (v 0 / 2)^2) = 10 ∧
    IsGreatest ((fun t => |x t|) '' Ici 0) 10 ∧
    IsGreatest ((fun t => |v t|) '' Ici 0) 20 ∧
    {t : ℝ | 0 < t ∧ t < 3*π/2 ∧ x t = 0}.ncard = 3 ∧
    {t : ℝ | 0 < t ∧ t < π ∧ x t = 0}.ncard = 2 ∧
    x (π/2) = -6 ∧
    (∀ t, x t = 0 ↔ |v t| = 20) ∧
    (∀ t, x t = 0 ↔ ∃ k, t = crossing k) ∧
    (∀ k, crossing (k+1) - crossing k = π/2) := by
  obtain ⟨rfl,rfl⟩ := unique x v dx dv hx hv
  have hb : phase ≤ π/2 := arcsin_le_pi_div_two _
  refine ⟨by norm_num [hv],?_,⟨?_,?_⟩,⟨?_,?_⟩,?_,?_,?_,?_,zeros,?_⟩
  · rw [hx,hv,Real.sqrt_eq_iff_mul_self_eq_of_pos (by norm_num)]
    norm_num
  · refine ⟨(π/2-phase)/2,by rw [mem_Ici]; linarith,?_⟩
    change |pos _| = _
    rw [pos,show 2*((π/2-phase)/2)+phase = π/2 by ring,sin_pi_div_two]
    norm_num
  · rintro _ ⟨t,_,rfl⟩
    change |pos t| ≤ 10
    rw [pos,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<10)]
    linarith [abs_sin_le_one (2*t+phase)]
  · refine ⟨(π-phase)/2,by rw [mem_Ici]; linarith [pi_pos],?_⟩
    change |vel _| = _
    rw [vel,show 2*((π-phase)/2)+phase = π by ring,cos_pi]
    norm_num
  · rintro _ ⟨t,_,rfl⟩
    change |vel t| ≤ 20
    rw [vel,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<20)]
    linarith [abs_cos_le_one (2*t+phase)]
  · simpa using count 3
  · simpa [show 2*π/2 = π by ring] using count 2
  · rw [pos,show 2*(π/2)+phase = phase+π by ring,sin_add_pi,initial.1]
    norm_num
  · intro t
    rw [pos,vel,abs_eq (by norm_num : (0:ℝ) ≤ 20),mul_eq_zero,
        sin_eq_zero_iff_cos_eq]
    norm_num only [show ((10 : ℝ) = 0) = False by norm_num,false_or]
    constructor <;> rintro (h|h) <;> [left;right;left;right] <;> linarith
  · intro k
    unfold crossing
    push_cast
    ring

end
end Arche.Lessons.Astra.ClaimsDevAnaRatesSwingTheShadowOfAWheel2.Arrow
