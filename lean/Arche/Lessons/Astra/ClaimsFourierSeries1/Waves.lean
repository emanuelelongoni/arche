import Mathlib

namespace Arche.Lessons.Astra.ClaimsFourierSeries1.Waves

open Set Topology
open scoped Real
noncomputable section

/-- n intermediate samples, with opposite signs at each successive pair
including the last pair ending at b. Thus there are n+1 changes. -/
def Swings (f : ℝ → ℝ) (b : ℝ) : ℕ → ℝ → Prop
  | 0, x => f x * f b < 0
  | n+1, x => ∃ y ∈ Ioo x b, f x * f y < 0 ∧ Swings f b n y

lemma transfer {f g : ℝ → ℝ} {a b : ℝ} (n : ℕ) (h : Swings g b n a)
    (hab : a ≤ b) (k : ∀ x ∈ Icc a b, ∀ y ∈ Icc a b, g x * g y < 0 → f x * f y < 0) :
    Swings f b n a := by
  induction n generalizing a with
  | zero => exact k a (left_mem_Icc.mpr hab) b (right_mem_Icc.mpr hab) h
  | succ n ih =>
    obtain ⟨x,hx,e,r⟩ := h
    have sub := Icc_subset_Icc_left (b := b) hx.1.le
    exact ⟨x,hx,k a (left_mem_Icc.mpr hab) x (Ioo_subset_Icc_self hx) e,
      ih r hx.2.le (fun u hu v hv => k u (sub hu) v (sub hv))⟩

def wave (n : ℤ) (x : ℝ) := Complex.exp (n * (2 * π * Complex.I) * x)
def mode (f : ℝ → ℝ) (n : ℤ) (x : ℝ) := wave n x * (f x : ℂ)
def Quiet (f : ℝ → ℝ) (a : ℝ) (N : ℕ) :=
  ∀ n : ℤ, |n| ≤ (N : ℤ) → (∫ x in a..a+1, mode f n x) = 0

def cut (s t x : ℝ) := 2 * Real.sin (π*(x-s)) * Real.sin (π*(x-t))

/-- Two half waves remove just one level of orthogonality. -/
lemma remove {f : ℝ → ℝ} {N : ℕ} {a : ℝ} (c : Continuous f)
    (h : Quiet f a (N+1)) (s t : ℝ) : Quiet (fun x => cut s t x * f x) a N := by
  intro n hn
  let A := (Real.cos (π*(t-s)) : ℂ)
  let B := Complex.exp (-(π : ℂ)*(s+t)*Complex.I) / 2
  let C := Complex.exp ((π : ℂ)*(s+t)*Complex.I) / 2
  have eq : mode (fun x => cut s t x * f x) n =
      fun x => A * mode f n x - B * mode f (n+1) x - C * mode f (n-1) x := by
    funext x
    have e : (cut s t x : ℂ) = A - B * wave 1 x - C * wave (-1) x := by
      unfold cut
      rw [Real.two_mul_sin_mul_sin,show π*(x-s)-π*(x-t) = π*(t-s) by ring]
      unfold A B C wave
      push_cast
      simp only [Complex.cos]
      simp only [div_mul_eq_mul_div, ← Complex.exp_add]
      ring_nf
    have w (m : ℤ) : wave (n+m) x = wave n x * wave m x := by
      unfold wave
      rw [← Complex.exp_add]
      push_cast
      ring_nf
    unfold mode
    rw [Complex.ofReal_mul,e,w,sub_eq_add_neg n 1,w]
    ring
  have ci (m : ℤ) (z : ℂ) : IntervalIntegrable (fun x => z * mode f m x) MeasureTheory.volume a (a+1) :=
    (show Continuous (fun x => z * mode f m x) by unfold mode wave; fun_prop).intervalIntegrable _ _
  rw [eq,intervalIntegral.integral_sub ((ci n A).sub (ci (n+1) B)) (ci (n-1) C),
    intervalIntegral.integral_sub (ci n A) (ci (n+1) B)]
  have bounds := abs_le.mp hn
  simp only [intervalIntegral.integral_const_mul,h n (by apply abs_le.mpr; omega),h (n+1) (by apply abs_le.mpr; omega),
    h (n-1) (by apply abs_le.mpr; omega),mul_zero,sub_zero]

private lemma neg_sample {f : ℝ → ℝ} {a : ℝ} {N : ℕ} (c : Continuous f)
    (ha : 0 < f a) (hb : 0 < f (a+1)) (h : Quiet f a N) :
    ∃ x ∈ Ioo a (a+1), f x < 0 := by
  by_contra! bad
  have eq := h 0 (by simp)
  simp [mode,wave,intervalIntegral.integral_ofReal] at eq
  have ab : a < a+1 := by linarith
  have pos := intervalIntegral.integral_pos ab c.continuousOn (fun x hx => by
    rcases hx.2.eq_or_lt with e | e
    · exact e.symm ▸ hb.le
    · exact bad x ⟨hx.1,e⟩) ⟨a,left_mem_Icc.mpr ab.le,ha⟩
  exact pos.ne' eq

private lemma left {a s x : ℝ} (hs : s ∈ Ioo a (a+1)) (hx : a ≤ x) (e : x < s) :
    Real.sin (π*(x-s)) < 0 := by
  have ht := hs.2
  apply Real.sin_neg_of_neg_of_neg_pi_lt
  · exact mul_neg_of_pos_of_neg Real.pi_pos (by linarith)
  · nlinarith [Real.pi_pos,mul_pos Real.pi_pos (show 0 < x-s+1 by linarith)]

private lemma right {a s x : ℝ} (hs : s ∈ Ioo a (a+1)) (hx : x ≤ a+1) (e : s < x) :
    0 < Real.sin (π*(x-s)) := by
  have ht := hs.1
  apply Real.sin_pos_of_pos_of_lt_pi
  · exact mul_pos Real.pi_pos (by linarith)
  · nlinarith [Real.pi_pos,mul_pos Real.pi_pos (show 0 < 1-(x-s) by linarith)]

private lemma many {f : ℝ → ℝ} {a : ℝ} {N : ℕ} (c : Continuous f)
    (ha : 0 < f a) (hb : 0 < f (a+1)) (h : Quiet f a N) :
    Swings f (a+1) (2*N+1) a := by
  induction N generalizing f with
  | zero =>
    obtain ⟨x,hx,e⟩ := neg_sample c ha hb h
    exact ⟨x,hx,mul_neg_of_pos_of_neg ha e,mul_neg_of_neg_of_pos e hb⟩
  | succ N ih =>
    let S := {x ∈ Ioo a (a+1) | f x < 0}
    have ne : S.Nonempty := by
      obtain ⟨x,hx,e⟩ := neg_sample c ha hb h
      exact ⟨x,hx,e⟩
    let s := sInf S
    have bs : BddBelow S := ⟨a,fun _ hx => hx.1.1.le⟩
    have hs : s ∈ Ioo a (a+1) := by
      obtain ⟨u,v,⟨ua,av⟩,hv⟩ := mem_nhds_iff_exists_Ioo_subset.mp
        ((isOpen_lt (continuous_const (y := (0 : ℝ))) c).mem_nhds (x := a) ha)
      refine ⟨av.trans_le (le_csInf ne ?_), (csInf_le bs ne.choose_spec).trans_lt ne.choose_spec.1.2⟩
      intro x hx
      by_contra! hlt
      exact hx.2.not_ge (le_of_lt (hv ⟨by linarith [hx.1.1],hlt⟩))
    let T := {x ∈ Ioo s (a+1) | 0 < f x}
    have nt : T.Nonempty := by
      obtain ⟨u,v,⟨ub,bv⟩,hu⟩ := mem_nhds_iff_exists_Ioo_subset.mp
        ((isOpen_lt (continuous_const (y := (0 : ℝ))) c).mem_nhds (x := a+1) hb)
      obtain ⟨x,hx,xb⟩ := exists_between (max_lt hs.2 ub)
      exact ⟨x,⟨(le_max_left _ _).trans_lt hx,xb⟩,
        hu ⟨(le_max_right _ _).trans_lt hx,xb.trans bv⟩⟩
    let t := sInf T
    have bt : BddBelow T := ⟨s,fun _ hx => hx.1.1.le⟩
    have st : s ≤ t := le_csInf nt (fun _ hx => hx.1.1.le)
    have ht : t ∈ Ioo a (a+1) :=
      ⟨hs.1.trans_le st,(csInf_le bt nt.choose_spec).trans_lt nt.choose_spec.1.2⟩
    let g (x : ℝ) := cut s t x * f x
    have cg : Continuous g := by unfold g cut; fun_prop
    have early (x : ℝ) (ax : a ≤ x) (xs : x < s) : 0 < cut s t x :=
      mul_pos_of_neg_of_neg (mul_neg_of_pos_of_neg (by norm_num) (left hs ax xs))
        (left ht ax (xs.trans_le st))
    have late (x : ℝ) (tx : t < x) (xb : x ≤ a+1) : 0 < cut s t x :=
      mul_pos (mul_pos (by norm_num) (right hs xb (st.trans_lt tx))) (right ht xb tx)
    have ga : 0 < g a := mul_pos (early a le_rfl hs.1) ha
    have gb : 0 < g (a+1) := mul_pos (late _ ht.2 le_rfl) hb
    have big := ih cg ga gb (remove c h s t)
    obtain ⟨z,hz,ez,rest⟩ := big
    have gz : g z < 0 := neg_of_mul_neg_right ez ga.le
    have tz : t < z := by
      by_contra! zt
      apply gz.not_ge
      rcases lt_trichotomy z s with hzs|rfl|sz
      · have nn : 0 ≤ f z := not_lt.mp fun e => hzs.not_ge (csInf_le bs ⟨hz,e⟩)
        exact mul_nonneg (early z hz.1.le hzs).le nn
      · simp [g,cut]
      rcases zt.eq_or_lt with hzt|zt'
      · simp [g,cut,hzt]
      have nn : f z ≤ 0 := not_lt.mp fun e => zt'.not_ge (csInf_le bt ⟨⟨sz,hz.2⟩,e⟩)
      exact mul_nonneg_of_nonpos_of_nonpos
        (mul_neg_of_pos_of_neg (mul_pos (by norm_num) (right hs hz.2.le sz))
          (left ht hz.1.le zt')).le nn
    have fz : f z < 0 := neg_of_mul_neg_right gz (late _ tz hz.2.le).le
    obtain ⟨y,hy,yz⟩ := exists_lt_of_csInf_lt nt tz
    obtain ⟨x,hx,xy⟩ := exists_lt_of_csInf_lt ne hy.1.1
    rw [show 2*(N+1)+1 = 2*N+1+1+1 by omega]
    refine ⟨x,hx.1,mul_neg_of_pos_of_neg ha hx.2,
      y,⟨xy,hy.1.2⟩,mul_neg_of_neg_of_pos hx.2 hy.2,
      z,⟨yz,hz.2⟩,mul_neg_of_pos_of_neg hy.2 fz,transfer _ rest hz.2.le ?_⟩
    intro u hu v hv e
    have k := mul_pos (late u (tz.trans_le hu.1) hu.2) (late v (tz.trans_le hv.1) hv.2)
    unfold g at e
    rw [mul_mul_mul_comm] at e
    exact neg_of_mul_neg_right e k.le

theorem certificate {f : ℝ → ℝ} (c : Continuous f) (per : Function.Periodic f 1)
    (nz : ∃ x, f x ≠ 0) (N : ℕ)
    (h : ∀ n : ℤ, |n| ≤ (N : ℤ) → (∫ x in (0:ℝ)..1, mode f (-n) x) = 0) :
    ∃ a, Swings f (a+1) (2*N+1) a := by
  obtain ⟨a,ha⟩ := nz
  have quiet : Quiet (fun x => f a * f x) a N := by
    intro n hn
    have e : Function.Periodic (mode f n) 1 := by
      intro x
      unfold mode wave
      rw [per x]
      push_cast
      rw [mul_add, mul_one, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
    have eq : mode (fun x => f a * f x) n = fun x => (f a : ℂ)*mode f n x := by
      funext x
      unfold mode
      push_cast
      ring
    have hn' := h (-n) (by simpa using hn)
    rw [neg_neg] at hn'
    rw [eq,intervalIntegral.integral_const_mul,e.intervalIntegral_add_eq a 0,zero_add,hn',mul_zero]
  have pos := mul_self_pos.mpr ha
  have big := many (f := fun x => f a * f x) (continuous_const.mul c) pos (by rw [per a]; exact pos) quiet
  refine ⟨a,transfer _ big (by linarith) ?_⟩
  intro x _ y _ e
  rw [mul_mul_mul_comm] at e
  exact neg_of_mul_neg_right e pos.le

end
end Arche.Lessons.Astra.ClaimsFourierSeries1.Waves
