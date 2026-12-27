import Mathlib

namespace Arche.Lessons.Astra.ClaimsDevAnaEndsTonesHalfTurns2.Shapes
open Real Set
noncomputable section
abbrev C := ℝ → ℂ
variable {a b : ℝ} {A B u v r s : C}

/-- First order form with v the flux p u'. -/
def Shot (a b : ℝ) (A B u v : C) := ∀ x ∈ Icc a b,
    HasDerivWithinAt u (A x * v x) (Icc a b) x ∧
    HasDerivWithinAt v (B x * u x) (Icc a b) x

lemma zero (ha : ContinuousOn A (Icc a b)) (hb : ContinuousOn B (Icc a b))
    (hu : Shot a b A B u v) (h0 : u a = 0) (h1 : v a = 0) :
    ∀ x ∈ Icc a b, u x = 0 := by
  let f := fun x => (u x,v x)
  let d := fun x => (A x*v x,B x*u x)
  have df (x) (hx : x ∈ Icc a b) : HasDerivWithinAt f (d x) (Icc a b) x :=
    (hu x hx).1.prodMk (hu x hx).2
  obtain ⟨M,hM⟩ := isCompact_Icc.exists_bound_of_continuousOn (ha.prodMk hb)
  have bound (x) (hx : x ∈ Ico a b) : ‖d x‖ ≤ M * ‖f x‖ := by
    have h := hM x (Ico_subset_Icc_self hx)
    rw [Prod.norm_def] at h
    simp only [d,f,Prod.norm_def,norm_mul]
    have hm := (norm_nonneg (A x)).trans (le_trans (le_max_left _ _) h)
    exact max_le
      (mul_le_mul ((le_max_left _ _).trans h) (le_max_right _ _) (norm_nonneg _) hm)
      (mul_le_mul ((le_max_right _ _).trans h) (le_max_left _ _) (norm_nonneg _) hm)
  have h := eq_zero_of_abs_deriv_le_mul_abs_self_of_eq_zero_right
    (show ContinuousOn f (Icc a b) from fun x hx => (df x hx).continuousWithinAt)
    (fun x hx => (df x (Ico_subset_Icc_self hx)).mono_of_mem_nhdsWithin
      (Icc_mem_nhdsGE_of_mem hx)) (show f a = 0 from Prod.ext h0 h1) bound
  exact fun x hx => congrArg Prod.fst (h x hx)

lemma shot_sub (hu : Shot a b A B u v) (hr : Shot a b A B r s) (c : ℂ) :
    Shot a b A B (fun x => r x - c * u x) (fun x => s x - c * v x) := by
  intro x hx
  constructor
  · convert! (hr x hx).1.sub ((hu x hx).1.const_mul c) using 1
    ring
  · convert! (hr x hx).2.sub ((hu x hx).2.const_mul c) using 1
    ring

def Simple : Prop := ∀ (a b : ℝ) (p q w : ℝ → ℝ) (l : ℂ),
    ContinuousOn p (Icc a b) → (∀ x ∈ Icc a b, 0 < p x) →
    ContinuousOn q (Icc a b) → ContinuousOn w (Icc a b) →
    ∀ (u v r s : C), Shot a b (fun x => (p x : ℂ)⁻¹) (fun x => q x - l*w x) u v →
      Shot a b (fun x => (p x : ℂ)⁻¹) (fun x => q x - l*w x) r s →
      u a = 0 → r a = 0 → (∃ x ∈ Icc a b, u x ≠ 0) →
      ∃ c : ℂ, ∀ x ∈ Icc a b, r x = c * u x

lemma simple : Simple := by
  intro a b p q w l cp hp cq cw u v r s hu hr u0 r0 ne
  have ca : ContinuousOn (fun x => (p x : ℂ)⁻¹) (Icc a b) :=
    (Complex.continuous_ofReal.comp_continuousOn cp).inv₀
      (fun x hx => Complex.ofReal_ne_zero.mpr (hp x hx).ne')
  have cb : ContinuousOn (fun x => (q x : ℂ) - l*w x) (Icc a b) := by fun_prop
  obtain ⟨x,hx,hn⟩ := ne
  have vn : v a ≠ 0 := fun h => hn (zero ca cb hu u0 h x hx)
  refine ⟨s a / v a, fun y hy => sub_eq_zero.mp ?_⟩
  exact zero ca cb (shot_sub hu hr (s a/v a)) (by simp [u0,r0]) (by simp [vn]) y hy

def sine (n x : ℝ) := sin (n*x)
def cosine (n x : ℝ) := cos (n*x)

lemma ds (n x : ℝ) : HasDerivAt (sine n) (cosine n x * n) x := by
  simpa [sine,cosine] using! ((hasDerivAt_id' x).const_mul n).sin

lemma dc (n x : ℝ) : HasDerivAt (cosine n) (-sine n x * n) x := by
  simpa [sine,cosine] using! ((hasDerivAt_id' x).const_mul n).cos

lemma dds (n x : ℝ) : HasDerivAt (deriv (sine n)) (-(n^2)*sine n x) x := by
  rw [show deriv (sine n) = fun z => cosine n z * n from funext fun z => (ds n z).deriv]
  convert! (dc n x).mul_const n using 1
  ring

lemma ddc (n x : ℝ) : HasDerivAt (deriv (cosine n)) (-(n^2)*cosine n x) x := by
  rw [show deriv (cosine n) = fun z => -sine n z * n from funext fun z => (dc n z).deriv]
  convert! (ds n x).neg.mul_const n using 1
  ring

def RingMode (f : ℝ → ℝ) : Prop :=
    f 0 = f 1 ∧ deriv f 0 = deriv f 1 ∧
    ∀ x, HasDerivAt (deriv f) (-(4*π^2)*f x) x

def Different {X : Type} (D : Set X) (f g : X → ℝ) : Prop :=
  (∀ c : ℂ, ∃ x ∈ D, (f x : ℂ) ≠ c*g x) ∧ (∀ c : ℂ, ∃ x ∈ D, (g x : ℂ) ≠ c*f x)

lemma ring_modes : RingMode (sine (2*π)) ∧ RingMode (cosine (2*π)) ∧
    Different (Icc 0 1) (sine (2*π)) (cosine (2*π)) := by
  refine ⟨⟨?_,?_,?_⟩,⟨?_,?_,?_⟩,?_,?_⟩
  · simp [sine]
  · rw [(ds ..).deriv,(ds ..).deriv]; simp [cosine]
  · intro x; convert! dds (2*π) x using 1; ring
  · simp [cosine]
  · rw [(dc ..).deriv,(dc ..).deriv]; simp [sine]
  · intro x; convert! ddc (2*π) x using 1; ring
  · intro c
    refine ⟨1/4,by norm_num,?_⟩
    unfold sine cosine
    rw [show 2*π*(1/4) = π/2 by ring, sin_pi_div_two, cos_pi_div_two]
    simp
  · intro c
    exact ⟨0,by simp,by simp [sine,cosine]⟩

def drum (m n : ℝ) (z : ℝ × ℝ) := sine m z.1 * sine n z.2

def DrumMode (f : ℝ × ℝ → ℝ) : Prop :=
    (∀ y, f (0,y) = 0 ∧ f (π,y) = 0) ∧ (∀ x, f (x,0) = 0 ∧ f (x,π) = 0) ∧
    ∀ x y, -deriv (deriv (fun t => f (t,y))) x - deriv (deriv (fun t => f (x,t))) y = 5*f (x,y)

lemma mode (m n : ℝ) (hm : sine m π = 0) (hn : sine n π = 0) (h : m^2+n^2=5) :
    DrumMode (drum m n) := by
  have h0 (j : ℝ) : sine j 0 = 0 := by simp [sine]
  refine ⟨by simp [drum,h0,hm], by simp [drum,h0,hn], fun x y => ?_⟩
  have dx : deriv (fun t => drum m n (t,y)) = fun t => deriv (sine m) t * sine n y :=
    funext fun t => ((ds m t).differentiableAt.hasDerivAt.mul_const (sine n y)).deriv
  have dy : deriv (fun t => drum m n (x,t)) = fun t => sine m x * deriv (sine n) t :=
    funext fun t => ((ds n t).differentiableAt.hasDerivAt.const_mul (sine m x)).deriv
  rw [dx,dy,((dds m x).mul_const (sine n y)).deriv,((dds n y).const_mul (sine m x)).deriv]
  unfold drum
  dsimp
  linear_combination sine m x * sine n y * h

lemma drum_modes : DrumMode (drum 1 2) ∧ DrumMode (drum 2 1) ∧
    Different (Icc 0 π ×ˢ Icc 0 π) (drum 1 2) (drum 2 1) := by
  refine ⟨mode _ _ (by simp [sine]) (by simp [sine]) (by norm_num),
    mode _ _ (by simp [sine]) (by simp [sine]) (by norm_num),?_,?_⟩
  · intro c
    refine ⟨(π/2,π/4), by simp only [mem_prod,mem_Icc]; split_ands <;> linarith [pi_pos], ?_⟩
    simp [drum,sine,show 2*(π/4) = π/2 by ring,show 2*(π/2) = π by ring]
  · intro c
    refine ⟨(π/4,π/2), by simp only [mem_prod,mem_Icc]; split_ands <;> linarith [pi_pos], ?_⟩
    simp [drum,sine,show 2*(π/4) = π/2 by ring,show 2*(π/2) = π by ring]

/-- Simplicity with a held left end covers all three string cases, even without the
right condition. The ring and square have two independent modes each. -/
theorem two_shapes :
    Simple ∧ (RingMode (sine (2*π)) ∧ RingMode (cosine (2*π)) ∧
      Different (Icc 0 1) (sine (2*π)) (cosine (2*π))) ∧
    (DrumMode (drum 1 2) ∧ DrumMode (drum 2 1) ∧
      Different (Icc 0 π ×ˢ Icc 0 π) (drum 1 2) (drum 2 1)) :=
  ⟨simple,ring_modes,drum_modes⟩

end
end Arche.Lessons.Astra.ClaimsDevAnaEndsTonesHalfTurns2.Shapes
