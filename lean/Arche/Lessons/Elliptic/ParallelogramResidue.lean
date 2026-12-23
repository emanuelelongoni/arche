import Mathlib
import Arche.Lessons.Conformal.Star
import Arche.Lessons.Elliptic.LocalResidue

/-!
`ana.elliptic.liouville.proof`, Step 2: the integral along the border of a parallelogram is `2πi`
times the sum of the residues inside. The principal parts are subtracted, the rest has a primitive
on a convex set, and `1/(z-b)` is integrated by logarithms along the four sides.
-/

open Filter Set Topology Complex
noncomputable section
namespace Arche.Lessons.Elliptic.ParallelogramResidue
open ComplexAnalysis.Residue LocalResidue

variable {f g F : ℂ → ℂ} {a b u v w x : ℂ}

/-- The integral of `f` along the side from `a` to `a + w`. -/
def side (f : ℂ → ℂ) (a w : ℂ) : ℂ := ∫ t : ℝ in (0)..1, f (a + t*w) * w

/-- The integral along the border `a, a+u, a+u+v, a+v`. Two sides are run through in the reverse
direction, hence the signs. -/
def boundary (f : ℂ → ℂ) (a u v : ℂ) : ℂ :=
  side f a u + side f (a+u) v - side f (a+v) u - side f a v

/-- The closed parallelogram. -/
def closedPar (a u v : ℂ) : Set ℂ :=
  {z | ∃ s ∈ Icc (0:ℝ) 1, ∃ t ∈ Icc (0:ℝ) 1, z = a + s*u + t*v}

/-- The points inside. -/
def openPar (a u v : ℂ) : Set ℂ :=
  {z | ∃ s ∈ Ioo (0:ℝ) 1, ∃ t ∈ Ioo (0:ℝ) 1, z = a + s*u + t*v}

/-- The border: one of the two coordinates is `0` or `1`. -/
def border (a u v : ℂ) : Set ℂ :=
  {z | ∃ s ∈ Icc (0:ℝ) 1, ∃ t ∈ Icc (0:ℝ) 1, (s = 0 ∨ s = 1 ∨ t = 0 ∨ t = 1) ∧ z = a + s*u + t*v}

lemma border_closed : border a u v ⊆ closedPar a u v :=
  fun _ ⟨s, hs, t, ht, _, e⟩ => ⟨s, hs, t, ht, e⟩

/-- The four sides belong to the border. -/
lemma sides {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) :
    a + t*u ∈ border a u v ∧ a + u + t*v ∈ border a u v ∧
      a + v + t*u ∈ border a u v ∧ a + t*v ∈ border a u v := by
  refine ⟨⟨t, ht, 0, by simp, by simp, by simp⟩, ⟨1, by simp, t, ht, by simp, by push_cast; ring⟩,
    ⟨t, ht, 1, by simp, by simp, by push_cast; ring⟩, ⟨0, by simp, t, ht, by simp, by simp⟩⟩

lemma sideInt {B : Set ℂ} (hf : ContinuousOn f B) (h : ∀ t ∈ Icc (0:ℝ) 1, x + t*w ∈ B) :
    IntervalIntegrable (fun t : ℝ => f (x + t*w) * w) MeasureTheory.volume 0 1 := by
  refine ContinuousOn.intervalIntegrable ?_
  rw [uIcc_of_le zero_le_one]
  exact (hf.comp (by fun_prop) h).mul continuousOn_const

lemma side_add {B : Set ℂ} (hf : ContinuousOn f B) (hg : ContinuousOn g B)
    (h : ∀ t ∈ Icc (0:ℝ) 1, x + t*w ∈ B) :
    side (fun z => f z + g z) x w = side f x w + side g x w := by
  unfold side
  rw [← intervalIntegral.integral_add (sideInt hf h) (sideInt hg h)]
  simp only [add_mul]

lemma side_congr {B : Set ℂ} (e : EqOn f g B) (h : ∀ t ∈ Icc (0:ℝ) 1, x + t*w ∈ B) :
    side f x w = side g x w := by
  refine intervalIntegral.integral_congr fun t ht => ?_
  rw [uIcc_of_le zero_le_one] at ht
  simp only [e (h t ht)]

lemma side_smul (c : ℂ) : side (fun z => c * f z) x w = c * side f x w := by
  unfold side
  rw [← intervalIntegral.integral_const_mul]
  simp only [mul_assoc]

lemma boundary_add (hf : ContinuousOn f (border a u v)) (hg : ContinuousOn g (border a u v)) :
    boundary (fun z => f z + g z) a u v = boundary f a u v + boundary g a u v := by
  unfold boundary
  rw [side_add hf hg fun t ht => (sides ht).1, side_add hf hg fun t ht => (sides ht).2.1,
    side_add hf hg fun t ht => (sides ht).2.2.1, side_add hf hg fun t ht => (sides ht).2.2.2]
  ring

lemma boundary_congr (e : EqOn f g (border a u v)) : boundary f a u v = boundary g a u v := by
  unfold boundary
  rw [side_congr e fun t ht => (sides ht).1, side_congr e fun t ht => (sides ht).2.1,
    side_congr e fun t ht => (sides ht).2.2.1, side_congr e fun t ht => (sides ht).2.2.2]

lemma boundary_smul (c : ℂ) : boundary (fun z => c * f z) a u v = c * boundary f a u v := by
  simp only [boundary, side_smul]
  ring

lemma boundary_zero : boundary (fun _ => 0) a u v = 0 := by simp [boundary, side]

lemma boundary_sum {ι : Type*} (s : Finset ι) {G : ι → ℂ → ℂ}
    (hG : ∀ i ∈ s, ContinuousOn (G i) (border a u v)) :
    boundary (fun z => ∑ i ∈ s, G i z) a u v = ∑ i ∈ s, boundary (G i) a u v := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [boundary_zero]
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    rw [boundary_add (hG i (Finset.mem_insert_self i s))
      (continuousOn_finsetSum _ fun j hj => hG j (Finset.mem_insert_of_mem hj)),
      ih fun j hj => hG j (Finset.mem_insert_of_mem hj)]

/-- A primitive along a side. -/
lemma side_prim {B : Set ℂ} (hf : ContinuousOn f B) (h : ∀ t ∈ Icc (0:ℝ) 1, x + t*w ∈ B)
    (hF : ∀ z ∈ B, HasDerivAt F (f z) z) : side f x w = F (x+w) - F x := by
  have I := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := 1)
    (f := fun t : ℝ => F (x + t*w)) (f' := fun t : ℝ => f (x + t*w) * w)
    (fun t ht => by
      rw [uIcc_of_le zero_le_one] at ht
      have l : HasDerivAt (fun t : ℝ => x + t*w) w t := by
        simpa using ((hasDerivAt_id t).ofReal_comp.mul_const w).const_add x
      exact ((hF _ (h t ht)).scomp t l).congr_deriv (by rw [smul_eq_mul, mul_comm]))
    (sideInt hf h)
  simpa [side] using I

/-- The integral around the border is `0` if there is a primitive. -/
lemma boundary_prim (hf : ContinuousOn f (border a u v))
    (hF : ∀ z ∈ border a u v, HasDerivAt F (f z) z) : boundary f a u v = 0 := by
  unfold boundary
  rw [side_prim hf (fun t ht => (sides ht).1) hF, side_prim hf (fun t ht => (sides ht).2.1) hF,
    side_prim hf (fun t ht => (sides ht).2.2.1) hF, side_prim hf (fun t ht => (sides ht).2.2.2) hF]
  rw [show a + u + v = a + v + u by ring]
  ring

/-- By `ana.conformal.star` it is `0` for a holomorphic function on a convex open set. -/
lemma boundary_holo {U : Set ℂ} (o : IsOpen U) (cv : Convex ℝ U) (sub : closedPar a u v ⊆ U)
    (hf : DifferentiableOn ℂ f U) : boundary f a u v = 0 := by
  have aU : a ∈ U := sub ⟨0, by simp, 0, by simp, by simp⟩
  obtain ⟨F, dF, eF⟩ := (Conformal.Star.star o aU (cv.starConvex aU) hf).1
  have in' := border_closed.trans sub
  refine boundary_prim (F := F) (hf.continuousOn.mono in') fun z hz => ?_
  rw [← eF z (in' hz)]
  exact (dF.differentiableAt (o.mem_nhds (in' hz))).hasDerivAt

/-- No point inside belongs to the border. -/
lemma inside_ne (h : 0 < (v/u).im) (hb : b ∈ openPar a u v) : ∀ z ∈ border a u v, z ≠ b := by
  rintro z ⟨s, _, t, _, e, rfl⟩ k
  obtain ⟨s', hs, t', ht, rfl⟩ := hb
  have u0 : u ≠ 0 := by rintro rfl; simp at h
  have k2 : ((s - s' : ℝ) : ℂ) + (t - t' : ℝ) * (v/u) = 0 := by
    push_cast
    field_simp
    linear_combination k
  have i := congrArg im k2
  rw [add_im, ofReal_im, im_ofReal_mul, zero_add, zero_im] at i
  have tt : t - t' = 0 := by
    rcases mul_eq_zero.mp i with i | i
    · exact i
    · exact absurd i h.ne'
  rw [tt] at k2
  have ss : s - s' = 0 := by
    have : (s:ℂ) - s' = 0 := by simpa using k2
    exact_mod_cast this
  rcases e with e | e | e | e <;> linarith [hs.1, hs.2, ht.1, ht.2]

/-- If `y = x + w` lies to the left of the ray from `b` through `x`, then
`log ((z-b)/(x-b))` is a primitive of `1/(z-b)` along the side from `x` to `y`. -/
lemma side_log (h : 0 < ((x+w-b)/(x-b)).im) :
    side (fun z => 1/(z-b)) x w = log ((x+w-b)/(x-b)) := by
  have x0 : x - b ≠ 0 := by intro k; simp [k] at h
  let B := (fun t : ℝ => x + t*w) '' Icc 0 1
  have slit : ∀ z ∈ B, (z-b)/(x-b) ∈ slitPlane := by
    rintro _ ⟨t, ht, rfl⟩
    have e : (x + t*w - b)/(x-b) = 1 + t * ((x+w-b)/(x-b) - 1) := by field_simp; ring
    simp only [e]
    rcases ht.1.eq_or_lt with rfl | pos
    · simp
    · refine mem_slitPlane_iff.mpr (.inr ?_)
      simpa using ⟨pos.ne', h.ne'⟩
  have ne : ∀ z ∈ B, z - b ≠ 0 := fun z hz k => slitPlane_ne_zero (slit z hz) (by simp [k])
  have D : ∀ z ∈ B, HasDerivAt (fun z => log ((z-b)/(x-b))) (1/(z-b)) z := by
    intro z hz
    convert (((hasDerivAt_id' z).sub_const b).div_const (x-b)).clog (slit z hz) using 1
    have := ne z hz
    field_simp
  have ct : ContinuousOn (fun z => 1/(z-b)) B := continuousOn_const.div (by fun_prop) ne
  rw [side_prim ct
    (fun t ht => mem_image_of_mem _ ht) D, div_self x0, log_one, sub_zero]

lemma side_rev : side f (x+w) (-w) = - side f x w := by
  unfold side
  have := intervalIntegral.integral_comp_sub_left (a := 0) (b := 1)
    (fun t : ℝ => f (x + t*w) * w) 1
  rw [sub_self, sub_zero] at this
  rw [← this, ← intervalIntegral.integral_neg]
  refine intervalIntegral.integral_congr fun t _ => ?_
  push_cast
  ring_nf

lemma left_im {p q : ℂ} (h : 0 < q.im * p.re - q.re * p.im) : 0 < (q/p).im := by
  have p0 : p ≠ 0 := by rintro rfl; simp at h
  rw [div_im, ← sub_div]
  exact div_pos h (normSq_pos.mpr p0)

/-- The integral of `1/(z-b)` around the border is `2πi`: the four quotients of neighbouring
corners have their angles between `0` and `π`, and their product is `1`. -/
lemma winding (h : 0 < (v/u).im) (hb : b ∈ openPar a u v) :
    boundary (fun z => 1/(z-b)) a u v = 2*Real.pi*I := by
  obtain ⟨s, ⟨s0, s1⟩, t, ⟨t0, t1⟩, rfl⟩ := hb
  have u0 : u ≠ 0 := by rintro rfl; simp at h
  set τ := v/u with hτ
  have ev : v = u * τ := by rw [hτ]; field_simp
  -- the corners seen from the point, divided by `u`
  let X0 : ℂ := -s - t*τ
  let X1 : ℂ := 1 - s - t*τ
  let X2 : ℂ := 1 - s + (1-t)*τ
  let X3 : ℂ := -s + (1-t)*τ
  have q1 : 0 < (X1/X0).im := left_im (by simp [X0, X1]; nlinarith)
  have q2 : 0 < (X2/X1).im := left_im (by simp [X1, X2]; nlinarith)
  have q3 : 0 < (X3/X2).im := left_im (by simp [X2, X3]; nlinarith)
  have q4 : 0 < (X0/X3).im := left_im (by simp [X0, X3]; nlinarith)
  have e0 : a - (a + s*u + t*v) = u * X0 := by rw [ev]; ring
  have e1 : a + u - (a + s*u + t*v) = u * X1 := by rw [ev]; ring
  have e2 : a + u + v - (a + s*u + t*v) = u * X2 := by rw [ev]; ring
  have e3 : a + v - (a + s*u + t*v) = u * X3 := by rw [ev]; ring
  have L1 := side_log (x := a) (w := u) (b := a + s*u + t*v)
    (by rw [e0, e1, mul_div_mul_left _ _ u0]; exact q1)
  have L2 := side_log (x := a+u) (w := v) (b := a + s*u + t*v)
    (by rw [e1, e2, mul_div_mul_left _ _ u0]; exact q2)
  have L3 := side_log (x := a+v+u) (w := -u) (b := a + s*u + t*v)
    (by rw [add_neg_cancel_right, e3, show a + v + u = a + u + v by ring, e2,
          mul_div_mul_left _ _ u0]; exact q3)
  have L4 := side_log (x := a+v) (w := -v) (b := a + s*u + t*v)
    (by rw [add_neg_cancel_right, e0, e3, mul_div_mul_left _ _ u0]; exact q4)
  rw [side_rev, add_neg_cancel_right, e3, show a + v + u = a + u + v by ring, e2,
    mul_div_mul_left _ _ u0] at L3
  rw [side_rev, add_neg_cancel_right, e3, e0, mul_div_mul_left _ _ u0] at L4
  rw [e0, e1, mul_div_mul_left _ _ u0] at L1
  rw [e1, e2, mul_div_mul_left _ _ u0] at L2
  have sum : boundary (fun z => 1/(z-(a + s*u + t*v))) a u v =
      log (X1/X0) + log (X2/X1) + log (X3/X2) + log (X0/X3) := by
    unfold boundary
    rw [L1, L2, ← L3, ← L4]
    ring
  rw [sum]
  have n0 (z : ℂ) (hz : 0 < z.im) : z ≠ 0 := by rintro rfl; simp at hz
  have x0 := (div_ne_zero_iff.mp (n0 _ q4)).1
  have x1 := (div_ne_zero_iff.mp (n0 _ q1)).1
  have x2 := (div_ne_zero_iff.mp (n0 _ q2)).1
  have x3 := (div_ne_zero_iff.mp (n0 _ q3)).1
  have E : exp (log (X1/X0) + log (X2/X1) + log (X3/X2) + log (X0/X3)) = 1 := by
    rw [exp_add, exp_add, exp_add, exp_log (n0 _ q1), exp_log (n0 _ q2), exp_log (n0 _ q3),
      exp_log (n0 _ q4)]
    field_simp
  obtain ⟨n, hn⟩ := exp_eq_one_iff.mp E
  have angle (z : ℂ) (hz : 0 < z.im) : 0 < arg z ∧ arg z < Real.pi := by
    refine ⟨(arg_nonneg_iff.mpr hz.le).lt_of_ne fun k => ?_, (arg_le_pi z).lt_of_ne fun k => ?_⟩
    · exact hz.ne (arg_eq_zero_iff.mp k.symm).2.symm
    · exact hz.ne' (arg_eq_pi_iff.mp k).2
  have i := congrArg im hn
  simp only [add_im, log_im] at i
  rw [show ((n:ℂ) * (2*Real.pi*I)).im = n * (2*Real.pi) by simp] at i
  have := angle _ q1
  have := angle _ q2
  have := angle _ q3
  have := angle _ q4
  have lo : (0:ℝ) < n := by
    by_contra k
    nlinarith [Real.pi_pos]
  have hi : (n:ℝ) < 2 := by
    by_contra k
    nlinarith [Real.pi_pos]
  have : n = 1 := by
    have l : 0 < n := by exact_mod_cast lo
    have r : n < 2 := by exact_mod_cast hi
    omega
  rw [hn, this]
  simp

/-- For the other powers there is a primitive, so a principal part gives `2πi c₁`. -/
lemma boundary_part (h : 0 < (v/u).im) (hb : b ∈ openPar a u v) (m : ℕ) (c : ℕ → ℂ) :
    boundary (part m c b) a u v = 2*Real.pi*I * c 0 := by
  have ne := inside_ne h hb
  have ct (n : ℤ) : ContinuousOn (fun z => (z-b)^n) (border a u v) := fun z hz => by
    have := termDiff (a := b) 1 n (ne z hz)
    simpa using this.continuousAt.continuousWithinAt
  unfold part
  rw [boundary_sum _ (G := fun k z => c k * (z-b)^(-(k:ℤ)-1))
    fun k _ => continuousOn_const.mul (ct _), Finset.sum_eq_single_of_mem 0 (by simp)]
  · rw [boundary_smul]
    have := winding h hb
    simp only [one_div] at this
    simp [this, mul_comm]
  intro k _ hk
  rw [boundary_smul]
  let n : ℤ := -(k : ℤ)-1
  have dn : (n+1 : ℂ) ≠ 0 := by
    exact_mod_cast (show n+1 ≠ 0 by unfold n; omega)
  rw [boundary_prim (F := fun z => (z-b)^(n+1) / (n+1 : ℂ)) (ct n), mul_zero]
  intro z hz
  have d := ((hasDerivAt_zpow (n+1) (z-b) (.inl (sub_ne_zero.mpr (ne z hz)))).comp z
    ((hasDerivAt_id z).sub_const b)).div_const (n+1 : ℂ)
  simpa [Function.comp_def, mul_div_cancel_left₀ _ dn] using d

/-- `ana.elliptic.liouville.proof`, Step 2. If `g` is holomorphic on a convex open set that contains
the closed parallelogram, except for poles at finitely many points inside, then the integral along
the border, run through counterclockwise, is `2πi` times the sum of the residues. -/
theorem residues {U : Set ℂ} (h : 0 < (v/u).im) (o : IsOpen U) (cv : Convex ℝ U)
    (sub : closedPar a u v ⊆ U) (S : Finset ℂ) (hS : ∀ b ∈ S, b ∈ openPar a u v)
    (hol : ∀ z ∈ U, z ∉ S → DifferentiableAt ℂ g z) (mer : ∀ b ∈ S, MeromorphicAt g b) :
    boundary g a u v = 2*Real.pi*I * ∑ b ∈ S, res g b := by
  classical
  choose! m c hc using fun b hb => expand (mer b hb)
  let P (b : ℂ) := part (m b) (c b) b
  -- the function without its principal parts
  let R := fun z => g z - ∑ b ∈ S, P b z
  have an (z : ℂ) (hz : z ∈ U) (hn : z ∉ S) : AnalyticAt ℂ R z := by
    refine DifferentiableOn.analyticAt (s := U \ S) (fun w hw => ?_)
      ((o.sdiff S.finite_toSet.isClosed).mem_nhds ⟨hz, hn⟩)
    exact ((hol w hw.1 hw.2).sub (DifferentiableAt.fun_sum fun b hb =>
      partDiff _ _ (by rintro rfl; exact hw.2 hb))).differentiableWithinAt
  have fill (b : ℂ) (hb : b ∈ S) : ∃ k, AnalyticAt ℂ k b ∧ R =ᶠ[𝓝[≠] b] k := by
    obtain ⟨k, ak, ek⟩ := hc b hb
    refine ⟨fun z => k z - ∑ i ∈ S.erase b, P i z, ak.sub ?_, ?_⟩
    · refine Finset.analyticAt_fun_sum _ fun i hi => ?_
      refine DifferentiableOn.analyticAt (s := {i}ᶜ) (fun w hw =>
        (partDiff _ _ hw).differentiableWithinAt) (isOpen_ne.mem_nhds (Finset.ne_of_mem_erase hi).symm)
    · filter_upwards [ek] with z hz
      simp only [R]
      rw [hz, ← Finset.add_sum_erase S (fun i => P i z) hb]
      ring
  have mR : MeromorphicOn R U := fun z hz => by
    by_cases hn : z ∈ S
    · obtain ⟨k, ak, ek⟩ := fill z hn
      exact ak.meromorphicAt.congr ek.symm
    · exact (an z hz hn).meromorphicAt
  -- the rest is holomorphic after filling the points of `S`
  let G := toMeromorphicNFOn R U
  have dG : DifferentiableOn ℂ G U := fun z hz => by
    refine AnalyticAt.differentiableWithinAt ?_
    rw [← (meromorphicNFOn_toMeromorphicNFOn R U hz).meromorphicOrderAt_nonneg_iff_analyticAt,
      meromorphicOrderAt_toMeromorphicNFOn mR hz]
    by_cases hn : z ∈ S
    · obtain ⟨k, ak, ek⟩ := fill z hn
      rw [meromorphicOrderAt_congr ek]
      exact ak.meromorphicOrderAt_nonneg
    · exact (an z hz hn).meromorphicOrderAt_nonneg
  have offS (z : ℂ) (hz : z ∈ border a u v) : z ∉ S := fun hn => inside_ne h (hS z hn) z hz rfl
  have inU := border_closed.trans sub
  have eG : EqOn G R (border a u v) := fun z hz => by
    have := (an z (inU hz) (offS z hz)).meromorphicNFAt
    rw [← toMeromorphicNFAt_eq_self] at this
    rw [show G z = _ from toMeromorphicNFOn_eq_toMeromorphicNFAt mR (inU hz), this]
  have cP (b : ℂ) (hb : b ∈ S) : ContinuousOn (P b) (border a u v) := fun z hz =>
    (partDiff _ _ (inside_ne h (hS b hb) z hz)).continuousAt.continuousWithinAt
  have split : EqOn g (fun z => G z + ∑ b ∈ S, P b z) (border a u v) := fun z hz => by
    simp only [eG hz, R]
    ring
  rw [boundary_congr split, boundary_add (dG.continuousOn.mono inU)
    (continuousOn_finsetSum _ cP), boundary_holo o cv sub dG, zero_add, boundary_sum S cP,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun b hb => ?_
  rw [boundary_part h (hS b hb), res_eq (hc b hb)]

end Arche.Lessons.Elliptic.ParallelogramResidue
