import Mathlib

namespace Arche.Lessons.Astra.ClaimsDevAnaEndsTonesHalfTurns2.StringModes
open Real Set

theorem travel :
    (∫ _x : ℝ in (0:ℝ)..1, √(1/4 : ℝ)) = 1/2 ∧
    (∫ x : ℝ in (0:ℝ)..1, √(((1+x)^2)/1)) = 3/2 ∧
    (∫ x : ℝ in (1:ℝ)..exp 1, √(1/x^2)) = 1 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [intervalIntegral.integral_const, sqrt_div (by norm_num)]
    norm_num
  · calc
      _ = ∫ x : ℝ in (0:ℝ)..1, 1+x := by
        apply intervalIntegral.integral_congr
        intro x hx
        dsimp only
        rw [uIcc_of_le zero_le_one] at hx
        rw [div_one, sqrt_sq (by linarith [hx.1])]
      _ = _ := by
        rw [intervalIntegral.integral_add (intervalIntegrable_const (c := (1:ℝ))) ((show Continuous (fun x : ℝ => x) from continuous_id).intervalIntegrable _ _),
          intervalIntegral.integral_const, integral_id]
        norm_num
  · calc
      _ = ∫ x : ℝ in (1:ℝ)..exp 1, 1/x := by
        apply intervalIntegral.integral_congr
        intro x hx
        dsimp only
        rw [uIcc_of_le (one_le_exp_iff.mpr zero_le_one)] at hx
        rw [sqrt_div zero_le_one, sqrt_one, sqrt_sq (by linarith [hx.1])]
      _ = _ := by rw [integral_one_div_of_pos zero_lt_one (exp_pos _), div_one, log_exp]

def Shot (L k : ℝ) (u v : ℝ → ℝ) : Prop :=
  u 0 = 0 ∧ ∀ x ∈ Icc 0 L, HasDerivWithinAt u (v x) (Icc 0 L) x ∧
    HasDerivWithinAt v (-(k^2)*u x) (Icc 0 L) x

lemma shot (L k a : ℝ) (hk : 0 < k) :
    Shot L k (fun x => a/k*sin (k*x)) (fun x => a*cos (k*x)) := by
  refine ⟨by simp, fun x _ => ?_⟩
  have d := (hasDerivAt_id' x).const_mul k
  constructor
  · convert! (d.sin.const_mul (a/k)).hasDerivWithinAt using 1
    field_simp
  · convert! (d.cos.const_mul a).hasDerivWithinAt using 1
    field_simp


lemma formula {L k : ℝ} {u v : ℝ → ℝ} (hk : 0 < k) (h : Shot L k u v)
    {x : ℝ} (hx : x ∈ Icc 0 L) :
    u x = v 0/k*sin (k*x) ∧ v x = v 0*cos (k*x) := by
  let U := fun t => v 0/k*sin (k*t)
  let V := fun t => v 0*cos (k*t)
  have g : Shot L k U V := shot L k _ hk
  let E := fun t => (v t - V t)^2 + k^2*(u t - U t)^2
  have de (t) (ht : t ∈ Icc 0 L) : HasDerivWithinAt E 0 (Icc 0 L) t := by
    obtain ⟨du,dv⟩ := h.2 t ht
    obtain ⟨dU,dV⟩ := g.2 t ht
    convert! ((dv.sub dV).pow 2).add (((du.sub dU).pow 2).const_mul (k^2)) using 1
    simp only [Pi.sub_apply]
    ring
  have h0 : (0:ℝ) ∈ Icc 0 L := ⟨le_rfl,hx.1.trans hx.2⟩
  have b := (convex_Icc (0:ℝ) L).norm_image_sub_le_of_norm_hasDerivWithin_le
    de (C := 0) (by simp) hx h0
  have e : E 0 = 0 := by simp [E,U,V,h.1]
  simp [e, Real.norm_eq_abs] at b
  change _ + _ = (0:ℝ) at b
  have z := (add_eq_zero_iff_of_nonneg (sq_nonneg _) (mul_nonneg (sq_nonneg _) (sq_nonneg _))).mp b
  exact ⟨sub_eq_zero.mp (sq_eq_zero_iff.mp ((mul_eq_zero.mp z.2).resolve_left
    (pow_ne_zero _ hk.ne'))), sub_eq_zero.mp (sq_eq_zero_iff.mp z.1)⟩



noncomputable def speed (p w : ℝ) := √(p/w)
def Mode (free : Bool) (p w L ω : ℝ) : Prop :=
  0 < ω ∧ ∃ u v, Shot L (ω/speed p w) u v ∧ v 0 ≠ 0 ∧
    (if free then v L = 0 else u L = 0)

lemma boundary {p w L ω : ℝ} (hp : 0 < p) (hw : 0 < w) (hL : 0 < L)
    (ho : 0 < ω) (b : Bool) :
    Mode b p w L ω ↔ (if b then cos else sin) (ω/speed p w * L) = 0 := by
  have hk : 0 < ω/speed p w := by unfold speed; positivity
  constructor
  · rintro ⟨_,u,v,h,hn,he⟩
    obtain ⟨a,c⟩ := formula hk h (right_mem_Icc.mpr hL.le)
    cases b
    · exact (mul_eq_zero.mp (a.symm.trans he)).resolve_left (div_ne_zero hn hk.ne')
    · exact (mul_eq_zero.mp (c.symm.trans he)).resolve_left hn
  · intro h
    refine ⟨ho,_,_,shot L _ 1 hk,by simp,?_⟩
    cases b <;> simp_all

noncomputable def tone (p w L : ℝ) (n : ℕ) := speed p w * (n*π/L)

theorem held {p w L : ℝ} (hp : 0 < p) (hw : 0 < w) (hL : 0 < L) :
    (∀ ω, Mode false p w L ω ↔ ∃ n : ℕ, 0 < n ∧ ω = tone p w L n) ∧
    StrictMono (tone p w L) ∧
    tone p w L 3 ^ 2 = 9 * tone p w L 1 ^ 2 ∧
    tone p w L 3 = 3 * tone p w L 1 ∧
    tone (4*p) w L 1 ^ 2 = 4 * tone p w L 1 ^ 2 ∧
    tone p w (2*L) 1 ^ 2 = 1/4 * tone p w L 1 ^ 2 := by
  have hs : 0 < speed p w := by unfold speed; positivity
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro ω
    constructor
    · intro hm
      have ho := hm.1
      obtain ⟨j,hj⟩ := sin_eq_zero_iff.mp ((boundary hp hw hL ho false).mp hm)
      have hjp : (0:ℝ) < j := pos_of_mul_pos_left (hj.symm ▸ (by positivity : 0 < ω/speed p w * L)) pi_pos.le
      have jp : 0 < j := by exact_mod_cast hjp
      refine ⟨j.toNat, by omega, ?_⟩
      unfold tone
      rw [show (j.toNat : ℝ) = j by exact_mod_cast Int.toNat_of_nonneg jp.le, hj]
      field_simp
    · rintro ⟨n,hn,rfl⟩
      unfold tone
      apply (boundary hp hw hL (by positivity) false).mpr
      apply sin_eq_zero_iff.mpr
      refine ⟨n, ?_⟩
      push_cast
      field_simp
  · intro m n h
    unfold tone
    gcongr
  · norm_num [tone]; ring
  · norm_num [tone]; ring
  · simp only [tone, speed, mul_pow, sq_sqrt (show 0 ≤ p/w by positivity),
      sq_sqrt (show 0 ≤ 4*p/w by positivity)]
    ring
  · norm_num [tone]; ring

noncomputable def mixed (p w : ℝ) (n : ℕ) := speed p w * ((2*n+1)*π/2)

theorem free {p w : ℝ} (hp : 0 < p) (hw : 0 < w) :
    (∀ ω, Mode true p w 1 ω ↔ ∃ n : ℕ, ω = mixed p w n) ∧
    StrictMono (mixed p w) ∧ mixed p w 1 = 3*mixed p w 0 ∧
    mixed p w 2 = 5*mixed p w 0 ∧
    ∀ n : ℕ, mixed 1 1 n = (2*n+1)*π/2 := by
  have hs : 0 < speed p w := by unfold speed; positivity
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro ω
    constructor
    · intro hm
      have ho := hm.1
      obtain ⟨j,hj⟩ := cos_eq_zero_iff.mp ((boundary hp hw zero_lt_one ho true).mp hm)
      rw [mul_one] at hj
      have hpos : (0:ℝ) < 2*j+1 := by
        by_contra! bad
        have hbad := mul_nonpos_of_nonpos_of_nonneg bad pi_pos.le
        linarith [div_pos ho hs]
      have jpos : (0:ℤ) < 2*j+1 := by exact_mod_cast hpos
      refine ⟨j.toNat, ?_⟩
      unfold mixed
      rw [show (j.toNat : ℝ) = j by exact_mod_cast Int.toNat_of_nonneg (show 0 ≤ j by omega), ← hj]
      field_simp
    · rintro ⟨n,rfl⟩
      unfold mixed
      apply (boundary hp hw zero_lt_one (by positivity) true).mpr
      apply cos_eq_zero_iff.mpr
      refine ⟨n, ?_⟩
      push_cast
      field_simp
  · intro m n h
    unfold mixed
    gcongr
  · norm_num [mixed]; ring
  · norm_num [mixed]; ring
  · intro n; simp [mixed,speed]

end Arche.Lessons.Astra.ClaimsDevAnaEndsTonesHalfTurns2.StringModes
