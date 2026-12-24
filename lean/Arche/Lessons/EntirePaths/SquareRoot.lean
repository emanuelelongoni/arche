import Arche.Lessons.Conformal.Star
import Arche.Lessons.Loops.Lifting
import Arche.Lessons.EntirePaths.Shared
import Arche.Lessons.EntirePaths.Monodromy

open Set Filter Metric Complex
open scoped Topology unitInterval Real
noncomputable section
namespace Arche.Lessons.EntirePaths.SquareRoot
open Shared Arche.Lessons.Loops

/-- `h` is a holomorphic square root on `D`. -/
def Root (h : ℂ → ℂ) (D : Set ℂ) := DifferentiableOn ℂ h D ∧ ∀ z ∈ D, h z ^ 2 = z

lemma off {c z : ℂ} (hz : z ∈ ball c ‖c‖) : z ≠ 0 := by
  rintro rfl; simp at hz

/-- On the disc with the centre `c` and the radius `|c|` one of `h`, `-h` has a given value at the
centre. -/
lemma branch {c v : ℂ} (hc : c ≠ 0) (hv : v ^ 2 = c) :
    ∃ h, Root h (ball c ‖c‖) ∧ h c = v := by
  have m : c ∈ ball c ‖c‖ := mem_ball_self (norm_pos_iff.2 hc)
  obtain ⟨_, h, _, dh, e⟩ := (Conformal.Star.star isOpen_ball m
    ((convex_ball c ‖c‖).starConvex m) differentiableOn_id).2 fun z hz => off hz
  have sq (z) (hz : z ∈ ball c ‖c‖) : h z ^ 2 = z := (e z hz).2.symm
  rcases sq_eq_sq_iff_eq_or_eq_neg.1 ((sq c m).trans hv.symm) with k | k
  · exact ⟨h, ⟨dh, sq⟩, k⟩
  · exact ⟨fun z => -h z, ⟨dh.neg, fun z hz => by rw [neg_sq, sq z hz]⟩, by simp [k]⟩

/-- Two roots on a convex set without zero have a quotient with the values `1` and `-1` only. If
it is `1` at one point, it is `1` everywhere. -/
lemma agree {h k : ℂ → ℂ} {D : Set ℂ} (cD : Convex ℝ D) (hh : Root h D) (hk : Root k D)
    (h0 : (0:ℂ) ∉ D) {p : ℂ} (hp : p ∈ D) (e : h p = k p) : EqOn h k D := by
  have nz {z} (hz : z ∈ D) : k z ≠ 0 := fun e => by
    have := hk.2 z hz; rw [e, zero_pow two_ne_zero] at this; exact h0 (this ▸ hz)
  exact cD.isPreconnected.eq_of_sq_eq hh.1.continuousOn hk.1.continuousOn
    (fun z hz => (hh.2 z hz).trans (hk.2 z hz).symm) (fun {z} hz => nz hz) hp e

/-- The numbers `e(x) = e^{2πix}`. -/
def e (x : ℝ) : ℂ := exp (2*π*x*Complex.I)

lemma e_half (x : ℝ) : e (x/2) ^ 2 = e x := by
  rw [e, e, ← exp_natCast_mul]; push_cast; ring_nf

lemma norm_e (x : ℝ) : ‖e x‖ = 1 := by
  have := norm_exp_ofReal_mul_I (2*π*x); push_cast at this; exact this

/-- An angle that varies continuously along a path that avoids zero. -/
lemma angle (γ : C(I, ℂ)) (h0 : γ 0 = 1) (nz : ∀ t, γ t ≠ 0) :
    ∃ θ : C(I, ℝ), θ 0 = 0 ∧ ∀ t, γ t = ‖γ t‖ * e (θ t) := by
  have np t : ‖γ t‖ ≠ 0 := norm_ne_zero_iff.2 (nz t)
  let u : C(I, Circle) := ⟨fun t => ⟨γ t / ‖γ t‖, by
    change _ ∈ sphere (0:ℂ) 1; simp [np t]⟩, by
      refine Continuous.subtype_mk ?_ _
      exact γ.continuous.div (by fun_prop) fun t => by exact_mod_cast np t⟩
  have u0 : Lifting.e 0 = u 0 := by
    rw [Lifting.e0]; ext; change (1:ℂ) = γ 0 / ‖γ 0‖; simp [h0]
  obtain ⟨θ, ⟨h, k⟩, _⟩ := Lifting.smallSteps u 0 u0
  refine ⟨θ, h, fun t => ?_⟩
  have := congrArg (fun z : Circle => (z : ℂ)) (k t)
  simp only [Lifting.e, Circle.coe_exp, u] at this
  change _ = γ t / ‖γ t‖ at this
  have n : (‖γ t‖ : ℂ) ≠ 0 := by exact_mod_cast np t
  have ex : e (θ t) = γ t / ‖γ t‖ := by
    rw [← this, e]; congr 1; push_cast; ring
  rw [ex, mul_div_cancel₀ _ n]

/-- The continuation along a path with a given angle, and its value at the end. -/
lemma carry {f : ℂ → ℂ} (hf : Root f (ball 1 1)) (f1 : f 1 = 1) (γ : C(I, ℂ)) (h0 : γ 0 = 1)
    (nz : ∀ t, γ t ≠ 0) (θ : C(I, ℝ)) (θ0 : θ 0 = 0) (hθ : ∀ t, γ t = ‖γ t‖ * e (θ t)) :
    ∃ F r, Continuation f γ F r ∧ Root (F 1) (ball (γ 1) (r 1)) ∧
      F 1 (γ 1) = √‖γ 1‖ * e (θ 1 / 2) := by
  let w : I → ℂ := fun t => √‖γ t‖ * e (θ t / 2)
  have cw : Continuous w := by unfold w e; fun_prop
  have sq t : w t ^ 2 = γ t := by
    simp only [w]
    rw [mul_pow, e_half, ← ofReal_pow, Real.sq_sqrt (norm_nonneg _), ← hθ]
  have w0 : w 0 = 1 := by simp [w, h0, θ0, e]
  have wn t : w t ≠ 0 := fun e => nz t (by rw [← sq, e, zero_pow two_ne_zero])
  choose F rF Fw using fun t => branch (nz t) (sq t)
  have pos t : 0 < ‖γ t‖ := norm_pos_iff.2 (nz t)
  refine ⟨F, fun t => ‖γ t‖, ⟨pos, fun t => (rF t).1, ?_, fun t => ?_⟩, rF 1, Fw 1⟩
  · -- `F 0 = f` near `1`
    have r0 := rF 0
    have F0 := Fw 0
    rw [w0] at F0
    simp only [h0, norm_one] at r0 F0 ⊢
    exact eventuallyEq_of_mem (ball_mem_nhds 1 one_pos) (agree (convex_ball 1 1) r0 hf
      (by simp) (mem_ball_self one_pos) (F0.trans f1.symm))
  · have inD : ∀ᶠ s in 𝓝 t, γ s ∈ ball (γ t) ‖γ t‖ :=
      γ.continuous.continuousAt.eventually (ball_mem_nhds _ (pos t))
    -- `F t (γ s)` and `w s` are both near `w t`, so they are not opposite
    have sum : ∀ᶠ s in 𝓝 t, F t (γ s) + w s ≠ 0 := by
      have c : ContinuousAt (fun s => F t (γ s) + w s) t :=
        (((rF t).1.continuousOn.continuousAt (ball_mem_nhds _ (pos t))).comp
          γ.continuous.continuousAt).add cw.continuousAt
      refine c.eventually_ne ?_
      simp only [Fw, ← two_mul]
      exact mul_ne_zero two_ne_zero (wn t)
    filter_upwards [inD, sum] with s hs hsum
    refine ⟨hs, ?_⟩
    have same : F t (γ s) = w s :=
      (sq_eq_sq_iff_eq_or_eq_neg.1 (((rF t).2 _ hs).trans (sq s).symm)).resolve_right
        fun e => hsum (by rw [e, neg_add_cancel])
    have ms := mem_ball_self (x := γ s) (pos s)
    have A := agree ((convex_ball (γ s) ‖γ s‖).inter (convex_ball (γ t) ‖γ t‖))
      ⟨(rF s).1.mono inter_subset_left, fun z hz => (rF s).2 z hz.1⟩
      ⟨(rF t).1.mono inter_subset_right, fun z hz => (rF t).2 z hz.2⟩
      (fun h => off h.1 rfl) ⟨ms, hs⟩ ((Fw s).trans same.symm)
    exact eventuallyEq_of_mem ((isOpen_ball.inter isOpen_ball).mem_nhds ⟨ms, hs⟩) A

/-- There is no holomorphic function on the plane without zero that is `f` near `1`. -/
lemma noFunction {f : ℂ → ℂ} (hf : Root f (ball 1 1)) :
    ¬ ∃ G : ℂ → ℂ, DifferentiableOn ℂ G {0}ᶜ ∧ G =ᶠ[𝓝 1] f := by
  rintro ⟨G, dG, eG⟩
  have o : IsOpen ({0}ᶜ : Set ℂ) := isOpen_compl_singleton
  have con : IsPreconnected ({0}ᶜ : Set ℂ) :=
    (isConnected_compl_singleton_of_one_lt_rank (by simp) 0).isPreconnected
  -- the equation for a root is carried to the whole region
  have sq : EqOn (fun z => G z ^ 2) id {0}ᶜ := by
    refine AnalyticOnNhd.eqOn_of_preconnected_of_eventuallyEq ((dG.pow 2).analyticOnNhd o)
      (differentiableOn_id.analyticOnNhd o) con (z₀ := 1) (by simp) ?_
    filter_upwards [eG, ball_mem_nhds 1 one_pos] with z h1 h2
    rw [h1, hf.2 z h2, id]
  have ne x : e x ≠ 0 := norm_pos_iff.1 (by rw [norm_e]; exact one_pos)
  have ce : Continuous e := by unfold e; fun_prop
  have cG : Continuous fun t => G (e t) :=
    dG.continuousOn.comp_continuous ce fun t => ne t
  -- the quotient of `G (e t)` and `e (t/2)` is constant
  have q := isPreconnected_univ.eq_one_or_eq_neg_one_of_sq_eq
    (f := fun t => G (e t) / e (t/2)) (cG.div (by fun_prop) fun t => ne _).continuousOn
    fun t _ => by
      have := sq (ne t)
      simp only [id] at this
      simp only [Pi.pow_apply, div_pow, this, e_half, div_self (ne t), Pi.one_apply]
  have e0 : e 0 = 1 := by simp [e]
  have e1 : e 1 = 1 := by simp [e]
  have eh : e (1/2) = -1 := by
    rw [e, show (2*π*((1/2:ℝ):ℂ)*Complex.I) = π*Complex.I by push_cast; ring, exp_pi_mul_I]
  rcases q with q | q
  all_goals
    have a := q (mem_univ 0)
    have b := q (mem_univ 1)
    simp only [zero_div, e0, e1, eh, div_one, Pi.one_apply, Pi.neg_apply] at a b
    rw [a] at b
    norm_num at b

/-- The unit circle, run through once. -/
def circle : C(I, ℂ) := ⟨fun t => e t, by unfold e; fun_prop⟩

/-- The unit circle as a path in the plane without zero. -/
def around : Path (⟨1, one_ne_zero⟩ : ({0}ᶜ : Set ℂ)) ⟨1, one_ne_zero⟩ where
  toFun t := ⟨circle t, norm_pos_iff.1 (by rw [show ‖circle t‖ = 1 from norm_e t]; exact one_pos)⟩
  continuous_toFun := by fun_prop
  source' := by ext; simp [circle, e]
  target' := by ext; simp [circle, e]

/-- `ana.complex.false-single-valued.witness`: the continuation exists along every path in the
plane without zero, there is no function on the whole region, once around the unit circle
`f` becomes `-f`, and the unit circle is not homotopic to a constant path. -/
theorem squareRoot : IsOpen ({0}ᶜ : Set ℂ) ∧ IsConnected ({0}ᶜ : Set ℂ) ∧
    ∃ f : ℂ → ℂ, DifferentiableOn ℂ f (ball 1 1) ∧ (∀ z ∈ ball (1:ℂ) 1, f z ^ 2 = z) ∧ f 1 = 1 ∧
      (∀ γ : C(I, ℂ), γ 0 = 1 → (∀ t, γ t ∈ ({0}ᶜ : Set ℂ)) → ∃ F r, Continuation f γ F r) ∧
      (¬ ∃ G : ℂ → ℂ, DifferentiableOn ℂ G {0}ᶜ ∧ G =ᶠ[𝓝 1] f) ∧
      circle 0 = 1 ∧ circle 1 = 1 ∧ (∀ t, circle t ≠ 0) ∧
      (∃ F r, Continuation f circle F r ∧ F 1 =ᶠ[𝓝 1] fun z => -f z) ∧
      ¬ around.Homotopic (Path.refl _) := by
  refine ⟨isOpen_compl_singleton, isConnected_compl_singleton_of_one_lt_rank (by simp) 0, ?_⟩
  obtain ⟨f, rf, f1⟩ := branch (c := 1) (v := 1) one_ne_zero (one_pow 2)
  rw [norm_one] at rf
  have c0 : circle 0 = 1 := by simp [circle, e]
  have c1 : circle 1 = 1 := by simp [circle, e]
  have n t : ‖circle t‖ = 1 := norm_e t
  have cn t : circle t ≠ 0 := norm_pos_iff.1 (by rw [n]; exact one_pos)
  have every (γ : C(I, ℂ)) (h0 : γ 0 = 1) (nz : ∀ t, γ t ≠ 0) : ∃ F r, Continuation f γ F r := by
    obtain ⟨θ, θ0, hθ⟩ := angle γ h0 nz
    obtain ⟨F, r, h, _⟩ := carry rf f1 γ h0 nz θ θ0 hθ
    exact ⟨F, r, h⟩
  have turn : ∃ F r, Continuation f circle F r ∧ F 1 =ᶠ[𝓝 1] fun z => -f z := by
    obtain ⟨F, r, h, R, v⟩ := carry rf f1 circle c0 cn ⟨fun t => t, by fun_prop⟩ rfl
      fun t => by rw [n]; simp [circle]
    refine ⟨F, r, h, ?_⟩
    have eh : e (1/2) = -1 := by
      rw [e, show (2*π*((1/2:ℝ):ℂ)*Complex.I) = π*Complex.I by push_cast; ring, exp_pi_mul_I]
    have p := h.pos 1
    simp only [n, Real.sqrt_one, ofReal_one, one_mul, ContinuousMap.coe_mk, Icc.coe_one, eh] at v
    rw [c1] at v R
    have m1 := mem_ball_self (x := (1:ℂ)) one_pos
    have mr := mem_ball_self (x := (1:ℂ)) p
    have A := agree ((convex_ball (1:ℂ) (r 1)).inter (convex_ball 1 1))
      (k := fun z => -f z) ⟨R.1.mono inter_subset_left, fun z hz => R.2 z hz.1⟩
      ⟨(rf.1.mono inter_subset_right).neg, fun z hz => by rw [neg_sq, rf.2 z hz.2]⟩
      (fun h => by simpa using h.2) ⟨mr, m1⟩ (by rw [v, f1])
    exact eventuallyEq_of_mem ((isOpen_ball.inter isOpen_ball).mem_nhds ⟨mr, m1⟩) A
  refine ⟨f, rf.1, rf.2, f1, every, noFunction rf, c0, c1, cn, turn, fun hom => ?_⟩
  -- by the monodromy theorem `f` and `-f` would agree near `1`
  obtain ⟨F, r, h, e⟩ := turn
  have all : Monodromy.Everywhere f (⟨1, one_ne_zero⟩ : ({0}ᶜ : Set ℂ)) := fun z p =>
    every ⟨fun t => (p t : ℂ), by fun_prop⟩ (congrArg Subtype.val p.source) fun t => (p t).2
  have rest : Continuation f (fun t => ((Path.refl (⟨1, one_ne_zero⟩ : ({0}ᶜ : Set ℂ))) t : ℂ))
      (fun _ => f) fun _ => 1 :=
    ⟨fun _ => one_pos, fun _ => rf.1, .refl _ _,
      fun _ => .of_forall fun _ => ⟨mem_ball_self one_pos, .refl _ _⟩⟩
  have := (e.symm.trans (Monodromy.homotopic all hom h rest)).eq_of_nhds
  rw [f1] at this
  norm_num at this

end Arche.Lessons.EntirePaths.SquareRoot
