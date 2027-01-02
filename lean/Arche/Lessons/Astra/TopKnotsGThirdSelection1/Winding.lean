import Mathlib

open Set Real
open scoped unitInterval
namespace Arche.Lessons.Astra.TopKnotsGThirdSelection1.Winding
noncomputable section

/-- A circle based at x+u, parametrised counterclockwise. -/
def ray (x u : ℂ) (θ : ℝ) := x + u * Complex.exp (θ * Complex.I)

/-- Take the image of the centre for origin and of the first radius for unit. -/
def frame (h : ℂ → ℂ) (x u : ℂ) (θ : ℝ) :=
  (h (ray x u θ) - h x) / (h (x + u) - h x)

theorem winding (H : I → ℂ → ℂ) (hc : Continuous (Function.uncurry H))
    (h0 : ∀ z, H 0 z = z) (hi : ∀ t, Function.Injective (H t))
    (x u : ℂ) (hu : u ≠ 0) :
    ∃ L : C(I × ℝ, ℂ), (∀ t θ, Complex.exp (L (t, θ)) = frame (H t) x u θ) ∧
      (∀ t, L (t, 0) = 0) ∧ (∀ t, L (t, 2*π) = 2*π*Complex.I) := by
  have hd (t : I) : H t (x+u) - H t x ≠ 0 :=
    sub_ne_zero.mpr ((hi t).ne (by simpa using hu))
  have ne (t : I) (θ : ℝ) : frame (H t) x u θ ≠ 0 := by
    apply div_ne_zero _ (hd t)
    apply sub_ne_zero.mpr
    exact (hi t).ne (by simp [ray, hu])
  have cont : Continuous (fun p : I × ℝ => frame (H p.1) x u p.2) := by
    have c (g : I × ℝ → ℂ) (hg : Continuous g) : Continuous (fun p => H p.1 (g p)) :=
      hc.comp (continuous_fst.prodMk hg)
    have cc := c (fun _ => x) continuous_const
    exact ((c (fun p => ray x u p.2) (by unfold ray; fun_prop)).sub cc).div
      ((c (fun _ => x+u) continuous_const).sub cc) (fun p => hd p.1)
  let F : C(I × ℝ, {z : ℂ // z ≠ 0}) :=
    ⟨fun p => ⟨_, ne p.1 p.2⟩, cont.subtype_mk _⟩
  let l : C(ℝ, ℂ) := ⟨fun θ => θ * Complex.I, by fun_prop⟩
  have start (θ : ℝ) : F (0,θ) = ⟨_, Complex.exp_ne_zero (l θ)⟩ := by
    apply Subtype.ext
    change frame (H 0) x u θ = Complex.exp (θ * Complex.I)
    simp [frame, ray, h0, hu]
  let cov := Complex.isCoveringMap_exp
  let L := cov.liftHomotopy F l start
  have eq (t : I) (θ : ℝ) : Complex.exp (L (t,θ)) = frame (H t) x u θ :=
    congrArg Subtype.val (congrFun (cov.liftHomotopy_lifts F l start) (t,θ))
  have constant (θ : ℝ) (hθ : Complex.exp (θ * Complex.I) = 1) :
      ∀ t, L (t,θ) = θ * Complex.I := by
    have e : (fun t : I => L (t,θ)) = (fun _ => θ * Complex.I) := by
      refine cov.eq_of_comp_eq (by fun_prop) continuous_const ?_ 0
        (cov.liftHomotopy_zero F l start θ)
      funext t
      apply Subtype.ext
      change Complex.exp (L (t,θ)) = Complex.exp (θ * Complex.I)
      rw [eq, hθ, frame, ray, hθ, mul_one, div_self (hd t)]
    exact congrFun e
  refine ⟨L, eq, ?_, ?_⟩
  · simpa using constant 0 (by simp)
  · simpa using constant (2*π) (by simp)

private lemma between {f : ℝ → ℝ} (hf : Continuous f) {a b : ℝ} (ha : f a = a) (hb : f b = b)
    (avoid : ∀ t ∈ Ioo a b, f t ≠ a ∧ f t ≠ b) : MapsTo f (Ioo a b) (Ioo a b) := by
  intro t ht
  constructor
  · by_contra! hl
    obtain ⟨s, hs, he⟩ := intermediate_value_Icc ht.2.le hf.continuousOn
      (show a ∈ Icc (f t) (f b) from ⟨hl, hb.symm ▸ (ht.1.trans ht.2).le⟩)
    have hsb : s ≠ b := by rintro rfl; exact (ht.1.trans ht.2).ne (he.symm.trans hb)
    exact (avoid s ⟨ht.1.trans_le hs.1, lt_of_le_of_ne hs.2 hsb⟩).1 he
  · by_contra! hl
    obtain ⟨s, hs, he⟩ := intermediate_value_Icc ht.1.le hf.continuousOn
      (show b ∈ Icc (f a) (f t) from ⟨by rw [ha]; exact (ht.1.trans ht.2).le, hl⟩)
    have hsa : s ≠ a := by rintro rfl; exact (ht.1.trans ht.2).ne (ha.symm.trans he)
    exact (avoid s ⟨lt_of_le_of_ne hs.1 hsa.symm, hs.2.trans_lt ht.2⟩).2 he

theorem semicircles (H : I → ℂ → ℂ) (hc : Continuous (Function.uncurry H))
    (h0 : ∀ z, H 0 z = z) (hi : ∀ t, Function.Injective (H t))
    (x u : ℂ) (hu : u ≠ 0)
    (avoid : ∀ θ ∈ Ioo 0 (2*π), (frame (H 1) x u θ).im = 0 → θ = π) :
    (∀ θ ∈ Ioo 0 π, 0 < (frame (H 1) x u θ).im) ∧
    (∀ θ ∈ Ioo π (2*π), (frame (H 1) x u θ).im < 0) := by
  obtain ⟨L, e, l0, l2⟩ := winding H hc h0 hi x u hu
  let f := fun θ => (L (1,θ)).im
  have cf : Continuous f := by unfold f; fun_prop
  have f0 : f 0 = 0 := by simp [f, l0]
  have f2 : f (2*π) = 2*π := by simp [f, l2]
  have hit (θ) (hθ : θ ∈ Ioo 0 (2*π)) (he : f θ = 0 ∨ f θ = π ∨ f θ = 2*π) : θ = π := by
    apply avoid θ hθ
    rw [← e, Complex.exp_im]
    change _ * sin (f θ) = 0
    rcases he with h | h | h <;> simp [h]
  have fp : f π = π := by
    obtain ⟨s, hs, he⟩ := intermediate_value_Icc (by positivity : 0 ≤ 2*π) cf.continuousOn
      (show π ∈ Icc (f 0) (f (2*π)) by rw [f0, f2]; constructor <;> linarith [pi_pos])
    have hso : s ∈ Ioo 0 (2*π) := by
      refine ⟨lt_of_le_of_ne hs.1 ?_,lt_of_le_of_ne hs.2 ?_⟩
      · rintro rfl; linarith [pi_pos]
      · rintro rfl; linarith [pi_pos]
    exact (hit s hso (.inr (.inl he))) ▸ he
  constructor
  · intro θ hθ
    have h : f θ ∈ Ioo 0 π := between cf f0 fp (fun t ht =>
      ⟨fun h => ht.2.ne (hit t ⟨ht.1, by linarith [ht.2, pi_pos]⟩ (.inl h)),
       fun h => ht.2.ne (hit t ⟨ht.1, by linarith [ht.2, pi_pos]⟩ (.inr (.inl h)))⟩) hθ
    rw [← e, Complex.exp_im]
    exact mul_pos (exp_pos _) (sin_pos_of_mem_Ioo h)
  · intro θ hθ
    have h : f θ ∈ Ioo π (2*π) := between cf fp f2 (fun t ht =>
      ⟨fun h => ht.1.ne' (hit t ⟨pi_pos.trans ht.1, ht.2⟩ (.inr (.inl h))),
       fun h => ht.1.ne' (hit t ⟨pi_pos.trans ht.1, ht.2⟩ (.inr (.inr h)))⟩) hθ
    rw [← e, Complex.exp_im]
    apply mul_neg_of_pos_of_neg (exp_pos _)
    change sin (f θ) < 0
    have e' := sin_add_pi (f θ - π)
    rw [sub_add_cancel] at e'
    rw [e']
    exact neg_neg_of_pos (sin_pos_of_mem_Ioo ⟨sub_pos.mpr h.1, by linarith [h.2]⟩)

/-- A straight image of a diameter fills an interval about the origin.
Injectivity excludes every other preimage of that interval. -/
private lemma small (q : ℂ → ℂ) (hc : Continuous q) (hi : Function.Injective q)
    (h0 : q 0 = 0) (h1 : q 1 = 1) (hl : ∀ a ∈ Icc (-1:ℝ) 1, (q a).im = 0) :
    (q (-1)).re < 0 ∧ ∃ δ : ℝ, 0 < δ ∧ (∀ r ∈ Ioo 0 δ, 0 < (q r).re ∧ (q r).im = 0) ∧
      ∀ z : ℂ, ‖z‖ < δ → (q z).im = 0 → z.im = 0 := by
  let f : ℝ → ℝ := fun a => (q a).re
  have cf : Continuous f := by unfold f; fun_prop
  have inj : InjOn f (Icc (-1:ℝ) 1) := by
    intro a ha b hb he
    exact Complex.ofReal_injective (hi (Complex.ext he ((hl a ha).trans (hl b hb).symm)))
  have f0 : f 0 = 0 := by simp [f, h0]
  have f1 : f 1 = 1 := by simp [f, h1]
  have mono := (cf.continuousOn.strictMonoOn_of_injOn_Icc' (by norm_num) inj).resolve_right
    (fun anti => by
      have hh := anti (show (0:ℝ) ∈ Icc (-1) 1 by norm_num) (by simp) zero_lt_one
      linarith)
  have hneg : f (-1) < 0 := (mono (by norm_num) (by norm_num) (by norm_num : (-1:ℝ)<0)).trans_eq f0
  refine ⟨by simpa [f] using hneg, ?_⟩
  have nh : (0:ℂ) ∈ (fun z => (q z).re) ⁻¹' Ioo (f (-1)) 1 := by
    simpa [h0] using hneg
  obtain ⟨d, hd, ball⟩ := Metric.isOpen_iff.mp (isOpen_Ioo.preimage hc.re) _ nh
  refine ⟨min d 1, lt_min hd one_pos, ?_, ?_⟩
  · intro r hr
    have hr' : r ∈ Icc (-1:ℝ) 1 := ⟨by linarith [hr.1], hr.2.le.trans (min_le_right _ _)⟩
    exact ⟨f0.symm.trans_lt (mono (by norm_num) hr' hr.1), hl r hr'⟩
  · intro z hz he
    have im : (q z).re ∈ Ioo (f (-1)) 1 :=
      ball (by rw [Metric.mem_ball, dist_zero_right]; exact hz.trans_le (min_le_left _ _))
    obtain ⟨a,ha,eq⟩ := intermediate_value_Icc (by norm_num : (-1:ℝ) ≤ 1) cf.continuousOn
      (show (q z).re ∈ Icc (f (-1)) (f 1) from ⟨im.1.le, im.2.le.trans_eq f1.symm⟩)
    have := hi (Complex.ext eq ((hl a ha).trans he.symm))
    rw [← this, Complex.ofReal_im]

private lemma radius_sin {r θ : ℝ} (hr : 0 < r) (ht : θ ∈ Ioo 0 (2*π))
    (he : ((r : ℂ) * Complex.exp (θ * Complex.I)).im = 0) : θ = π := by
  rw [Complex.mul_im, Complex.ofReal_im, Complex.ofReal_re, zero_mul, add_zero, Complex.exp_ofReal_mul_I_im] at he
  have hz := (mul_eq_zero.mp he).resolve_left hr.ne'
  rcases lt_trichotomy θ π with h | h | h
  · exact False.elim ((sin_pos_of_mem_Ioo ⟨ht.1,h⟩).ne' hz)
  · exact h
  · have hn := sin_pos_of_mem_Ioo (show θ-π ∈ Ioo 0 π from
      ⟨sub_pos.mpr h, by linarith [ht.2]⟩)
    rw [sin_sub_pi, hz] at hn
    linarith

def radial (h : ℂ → ℂ) (x u z : ℂ) : ℂ := (h (x+z*u)-h x)/(h (x+u)-h x)

private lemma control (h : ℂ → ℂ) (hc1 : Continuous h) (hi : Function.Injective h)
    (x u : ℂ) (hu : u ≠ 0) (straight : ∀ a ∈ Icc (-1:ℝ) 1, (radial h x u a).im = 0) :
    (radial h x u (-1)).re < 0 ∧ ∃ δ : ℝ, 0 < δ ∧
      (∀ r ∈ Ioo 0 δ, 0 < (radial h x u r).re ∧ (radial h x u r).im = 0) ∧
      ∀ z : ℂ, ‖z‖ < δ → (radial h x u z).im = 0 → z.im = 0 := by
  let q := radial h x u
  have hd : h (x+u) - h x ≠ 0 := sub_ne_zero.mpr ((hi).ne (by simpa using hu))
  have cq : Continuous q := by unfold q radial; fun_prop
  have iq : Function.Injective q := by
    intro a b e
    exact mul_right_cancel₀ hu (add_left_cancel (hi (sub_left_inj.mp
      ((div_left_inj₀ hd).mp e))))
  exact small q cq iq (by simp [q, radial]) (by simp [q, radial, div_self hd]) straight

/-- Local preservation of the two sides of the first strand, on all
sufficiently small circles. -/
theorem sides (H : I → ℂ → ℂ) (hc : Continuous (Function.uncurry H))
    (h0 : ∀ z, H 0 z = z) (hi : ∀ t, Function.Injective (H t))
    (x u : ℂ) (hu : u ≠ 0)
    (straight : ∀ a ∈ Icc (-1:ℝ) 1, (radial (H 1) x u a).im = 0) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ r ∈ Ioo 0 δ,
      (∀ θ ∈ Ioo 0 π, 0 < (radial (H 1) x u (r * Complex.exp (θ * Complex.I))).im) ∧
      (∀ θ ∈ Ioo π (2*π), (radial (H 1) x u (r * Complex.exp (θ * Complex.I))).im < 0) := by
  let q := radial (H 1) x u
  have hd : H 1 (x+u) - H 1 x ≠ 0 := sub_ne_zero.mpr ((hi 1).ne (by simpa using hu))
  have hc1 : Continuous (H 1) := hc.comp ((continuous_const (y := (1:I))).prodMk continuous_id)
  obtain ⟨-,δ,hδ,pos,avoid⟩ := control _ hc1 (hi 1) x u hu straight
  refine ⟨δ,hδ,fun r hr => ?_⟩
  have qr := pos r hr
  have eq (θ : ℝ) : (q (r * Complex.exp (θ * Complex.I))).im =
      (frame (H 1) x (r*u) θ).im * (q r).re := by
    have he : q (r * Complex.exp (θ * Complex.I)) = frame (H 1) x (r*u) θ * q r := by
      have hru : (r : ℂ) * u ≠ 0 := mul_ne_zero (by exact_mod_cast hr.1.ne') hu
      have den : H 1 (x+r*u) - H 1 x ≠ 0 := sub_ne_zero.mpr ((hi 1).ne (by simpa using hru))
      unfold q radial frame ray
      rw [mul_right_comm (r:ℂ), ← mul_div_assoc, div_mul_cancel₀ _ den]
    rw [he, Complex.mul_im, qr.2, mul_zero, zero_add]
  have ex (θ : ℝ) (ht : θ ∈ Ioo 0 (2*π)) (hz : (frame (H 1) x (r*u) θ).im = 0) :
      θ = π := by
    apply radius_sin hr.1 ht
    apply avoid
    · simpa [norm_mul, Complex.norm_exp_ofReal_mul_I, abs_of_pos hr.1] using hr.2
    · rw [eq, hz, zero_mul]
  have s := semicircles H hc h0 hi x (r*u) (mul_ne_zero (by exact_mod_cast hr.1.ne') hu) ex
  exact ⟨fun θ h => (eq θ).symm ▸ mul_pos (s.1 θ h) qr.1,
    fun θ h => (eq θ).symm ▸ mul_neg_of_neg_of_pos (s.2 θ h) qr.1⟩

/-- For two transverse diameters, with v counterclockwise from u through
less than half a turn, orient the target line from H₁(x) toward H₁(x+u).
The second and fourth ends go to its left and right sides respectively. -/
theorem four (H : I → ℂ → ℂ) (hc : Continuous (Function.uncurry H))
    (h0 : ∀ z, H 0 z = z) (hi : ∀ t, Function.Injective (H t))
    (x u v : ℂ) (hu : u ≠ 0) (hv : 0 < (v/u).im)
    (straight : ∀ a ∈ Icc (-1:ℝ) 1, ((H 1 (x+a*u)-H 1 x)/(H 1 (x+u)-H 1 x)).im = 0) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ r ∈ Ioo 0 δ,
      0 < ((H 1 (x+r*v)-H 1 x)/(H 1 (x+u)-H 1 x)).im ∧
      ((H 1 (x-r*v)-H 1 x)/(H 1 (x+u)-H 1 x)).im < 0 := by
  obtain ⟨δ,hδ,hs⟩ := sides H hc h0 hi x u hu straight
  let z := v/u
  have him : 0 < z.im := hv
  have hz : z ≠ 0 := by intro he; simp [he] at him
  have hn := norm_pos_iff.mpr hz
  have ht : z.arg ∈ Ioo 0 π := by
    refine ⟨lt_of_le_of_ne (Complex.arg_nonneg_iff.mpr him.le) ?_,
      Complex.arg_lt_pi_iff.mpr (.inr him.ne')⟩
    intro he
    have h := Complex.sin_arg z
    rw [← he, sin_zero] at h
    exact (div_pos him hn).ne h
  refine ⟨δ / ‖z‖, div_pos hδ hn, fun r hr => ?_⟩
  have ss := hs (r * ‖z‖) ⟨mul_pos hr.1 hn, (lt_div_iff₀ hn).mp hr.2⟩
  have left := ss.1 z.arg ht
  have right := ss.2 (z.arg + π) ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have e : ((r*‖z‖ : ℝ) : ℂ) * Complex.exp (z.arg * Complex.I) * u = r*v := by
    rw [Complex.ofReal_mul, mul_assoc (r:ℂ) _ (Complex.exp _), Complex.norm_mul_exp_arg_mul_I,
      mul_assoc, show z*u = v from div_mul_cancel₀ _ hu]
  unfold radial at left right
  rw [e] at left
  rw [Complex.ofReal_add, add_mul, Complex.exp_add, Complex.exp_pi_mul_I, mul_neg_one,
    mul_neg, neg_mul, e, ← sub_eq_add_neg] at right
  exact ⟨left,right⟩

theorem ordered (H : I → ℂ → ℂ) (hc : Continuous (Function.uncurry H))
    (h0 : ∀ z, H 0 z = z) (hi : ∀ t, Function.Injective (H t))
    (x u v : ℂ) (hu : u ≠ 0) (hv : 0 < (v/u).im)
    (straight : ∀ a ∈ Icc (-1:ℝ) 1, (radial (H 1) x u a).im = 0)
    (straightV : ∀ a ∈ Icc (-1:ℝ) 1, (radial (H 1) x v a).im = 0) :
    0 < ((H 1 (x+v)-H 1 x)/(H 1 (x+u)-H 1 x)).im ∧
    ((H 1 (x-u)-H 1 x)/(H 1 (x+u)-H 1 x)).re < 0 ∧
    ((H 1 (x-v)-H 1 x)/(H 1 (x+v)-H 1 x)).re < 0 := by
  have hc1 : Continuous (H 1) := hc.comp ((continuous_const (y := (1:I))).prodMk continuous_id)
  have hv' : v ≠ 0 := by intro h; simp [h] at hv
  have negU := (control _ hc1 (hi 1) x u hu straight).1
  obtain ⟨negV,d,hd,pos,-⟩ := control _ hc1 (hi 1) x v hv' straightV
  refine ⟨?_, by simpa [radial, sub_eq_add_neg] using negU,
    by simpa [radial, sub_eq_add_neg] using negV⟩
  obtain ⟨δ,hδ,sign⟩ := four H hc h0 hi x u v hu hv straight
  obtain ⟨r,hr,hr'⟩ := exists_between (lt_min hd hδ)
  have hrV := pos r ⟨hr,hr'.trans_le (min_le_left _ _)⟩
  have hp := (sign r ⟨hr,hr'.trans_le (min_le_right _ _)⟩).1
  have hden : H 1 (x+v)-H 1 x ≠ 0 := sub_ne_zero.mpr ((hi 1).ne (by simpa using hv'))
  have eq : (H 1 (x+r*v)-H 1 x)/(H 1 (x+u)-H 1 x) =
      radial (H 1) x v r * ((H 1 (x+v)-H 1 x)/(H 1 (x+u)-H 1 x)) := by
    rw [radial, ← mul_div_assoc, div_mul_cancel₀ _ hden]
  rw [eq, Complex.mul_im, hrV.2, zero_mul, add_zero] at hp
  exact pos_of_mul_pos_right hp hrV.1.le

open scoped Classical

/-- Ends at a labelled crossing. Angle 0 names a chosen initial ray. -/
abbrev EndAt (n : ℕ) := Fin n × Fin 4

structure Code (n : ℕ) where
  e : EndAt n → EndAt n
  involution : Function.Involutive e
  fixedPointFree : ∀ d, e d ≠ d
  ε : Fin n → Bool
  z : ℕ

/-- Data read from a polygonal diagram. Use short straight pieces from
x−u to x+u and from x−v to x+v at each crossing. The lengths can be
chosen independently. The four labelled ends begin towards +u,+v,−u,−v.
The trace of an edge includes its two ends, also for a loop. -/
structure Picture (n : ℕ) where
  x : Fin n → ℂ
  u : Fin n → ℂ
  v : Fin n → ℂ
  edge : EndAt n → Set ℂ
  upperOdd : Fin n → Bool
  free : Finset (Set ℂ)
  distinct : Function.Injective x
  nonzero : ∀ i, u i ≠ 0
  oriented : ∀ i, 0 < (v i / u i).im

variable {n : ℕ}

/-- D is already numbered in the source plane. Test if the same labelling
reads a given code after applying h pointwise to the diagram. In particular,
the cyclic order must be checked in the target plane. -/
def reads (D : Picture n) (h : ℂ → ℂ) (C : Code n) : Prop :=
  Function.Injective (h ∘ D.x) ∧
  (∀ i,
    0 < ((h (D.x i + D.v i) - h (D.x i)) / (h (D.x i + D.u i) - h (D.x i))).im ∧
    (radial h (D.x i) (D.u i) (-1)).im = 0 ∧
    (radial h (D.x i) (D.u i) (-1)).re < 0 ∧
    (radial h (D.x i) (D.v i) (-1)).im = 0 ∧
    (radial h (D.x i) (D.v i) (-1)).re < 0) ∧
  (∀ a b : EndAt n, a ≠ b → (C.e a = b ↔ h '' D.edge a = h '' D.edge b)) ∧
  C.ε = D.upperOdd ∧
  C.z = (D.free.image (Set.image h)).card

/-- On either strand, choose the source diameter short enough to lie on
the straight portion at the destination crossing. No cyclic order in
the image is assumed. -/
def straightAt (h : ℂ → ℂ) (x u : ℂ) :=
  ∀ a ∈ Icc (-1:ℝ) 1, (radial h x u a).im = 0

/-- In the initial labelling the geometric tests give precisely the edge
pairing, upper slots and free-circle count. -/
lemma read_id (D : Picture n) (C : Code n) :
    reads D id C ↔
      (∀ a b : EndAt n, a ≠ b → (C.e a = b ↔ D.edge a = D.edge b)) ∧
      C.ε = D.upperOdd ∧ C.z = D.free.card := by
  have im : Set.image (id : ℂ → ℂ) = id := by funext s; simp
  have neg (x u : ℂ) (hu : u ≠ 0) : radial id x u (-1) = -1 := by
    simp [radial, hu]
  have hv (i) : D.v i ≠ 0 := by
    have h := D.oriented i
    intro e
    simp [e] at h
  constructor
  · rintro ⟨_,_,e,h,k⟩
    exact ⟨by simpa using e,h,by simpa [im] using k⟩
  · rintro ⟨e,h,k⟩
    refine ⟨D.distinct, fun i => ?_, by simpa using e,h,by simpa [im] using k⟩
    simp [neg _ _ (D.nonzero i),neg _ _ (hv i), D.oriented i]

theorem deformation (H : I → ℂ → ℂ) (hc : Continuous (Function.uncurry H))
    (h0 : ∀ z, H 0 z = z) (hi : ∀ t, Function.Injective (H t))
    (D : Picture n) (C : Code n) (source : reads D id C)
    (final : ∀ i, straightAt (H 1) (D.x i) (D.u i) ∧ straightAt (H 1) (D.x i) (D.v i)) :
    reads D (H 1) C := by
  have inj : Function.Injective (Set.image (H 1)) := Set.image_injective.mpr (hi 1)
  obtain ⟨edge, upper, free⟩ := (read_id D C).mp source
  refine ⟨(hi 1).comp D.distinct, fun i => ?_, fun a b hab => ?_, upper, ?_⟩
  · obtain ⟨hu,hv⟩ := final i
    obtain ⟨pos,neg1,neg2⟩ := ordered H hc h0 hi (D.x i) (D.u i) (D.v i)
      (D.nonzero i) (D.oriented i) hu hv
    have ha : (-1:ℝ) ∈ Icc (-1:ℝ) 1 := by norm_num
    exact ⟨pos, by simpa using hu _ ha, by simpa [radial,sub_eq_add_neg] using neg1,
      by simpa using hv _ ha, by simpa [radial,sub_eq_add_neg] using neg2⟩
  · rw [inj.eq_iff]
    exact edge a b hab
  · rw [Finset.card_image_of_injective _ inj]
    exact free

end

end Arche.Lessons.Astra.TopKnotsGThirdSelection1.Winding
