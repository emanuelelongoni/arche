import Arche.Lessons.Loops.Lifting

/-! The rotation of a path in the punctured plane (`top.intersections.rotation`)
and its properties (a) to (d). -/

open Set Complex
open scoped Real
noncomputable section
namespace Arche.Lessons.VectorFields.Rotation
open Arche.Lessons.Loops

variable {X : Type*} [TopologicalSpace X]

/-- A continuous angle of `c` on the set `K`. -/
def Angle (c : X → ℂ) (K : Set X) (θ : X → ℝ) : Prop :=
  ContinuousOn θ K ∧ ∀ x ∈ K, c x = ‖c x‖ * exp (θ x * I)

open Classical in
/-- The rotation of a path `c` on `[a,b]`: the change of a continuous angle, divided by `2π`. -/
def rot (c : ℝ → ℂ) (a b : ℝ) : ℝ :=
  if h : ∃ θ, Angle c (Icc a b) θ then (h.choose b - h.choose a) / (2 * π) else 0

lemma expEq {x y : ℝ} (h : exp (x * I) = exp (y * I)) : ∃ n : ℤ, x - y = n * (2 * π) := by
  obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.mp h
  refine ⟨n, ?_⟩
  have := congrArg Complex.im hn
  simp at this
  linarith

lemma sameDirection {z : ℂ} (hz : z ≠ 0) {x y : ℝ} (hx : z = ‖z‖ * exp (x * I))
    (hy : z = ‖z‖ * exp (y * I)) : exp (x * I) = exp (y * I) :=
  mul_left_cancel₀ (ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hz)) (hx.symm.trans hy)

/-- A continuous function with values in `2πℤ` is constant. -/
lemma constantTurns {K : Set X} (hK : IsPreconnected K) {f : X → ℝ} (cf : ContinuousOn f K)
    (h : ∀ x ∈ K, ∃ n : ℤ, f x = n * (2 * π)) {x y : X} (hx : x ∈ K) (hy : y ∈ K) : f x = f y := by
  have := isPreconnected_iff_preconnectedSpace.mp hK
  have H := Lifting.constant (X := K) (f := fun t => f t / (2 * π))
    ((continuousOn_iff_continuous_domRestrict.mp cf).div_const _) (fun t => by
      obtain ⟨n, hn⟩ := h t t.2
      exact Lifting.integral.mpr ⟨n, by rw [hn]; field_simp⟩) ⟨x, hx⟩ ⟨y, hy⟩
  have : (2 * π) ≠ 0 := by positivity
  simpa [div_left_inj₀ this] using H

lemma angleUnique {K : Set X} (hK : IsPreconnected K) {c : X → ℂ} (nz : ∀ x ∈ K, c x ≠ 0)
    {θ η : X → ℝ} (h : Angle c K θ) (k : Angle c K η) {x y : X} (hx : x ∈ K) (hy : y ∈ K) :
    θ x - θ y = η x - η y := by
  have := constantTurns hK (h.1.sub k.1)
    (fun t ht => expEq (sameDirection (nz t ht) (h.2 t ht) (k.2 t ht))) hx hy
  simp only [Pi.sub_apply] at this
  linarith

/-- The rotation does not depend on the choice of the angle. -/
lemma rot_eq {c : ℝ → ℂ} {a b : ℝ} (hab : a ≤ b) (nz : ∀ t ∈ Icc a b, c t ≠ 0) {θ : ℝ → ℝ}
    (h : Angle c (Icc a b) θ) : rot c a b = (θ b - θ a) / (2 * π) := by
  have H : ∃ θ, Angle c (Icc a b) θ := ⟨θ, h⟩
  rw [rot, dite_eq_left H, angleUnique isPreconnected_Icc nz H.choose_spec h (right_mem_Icc.mpr hab)
    (left_mem_Icc.mpr hab)]

/-- An angle on a compact set that is star-shaped around `p`: choose the angle at `p` and
continue it along each segment, in finitely many small steps. -/
theorem starAngle {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {K : Set E}
    (hK : IsCompact K) {p : E} (hp : p ∈ K) (star : StarConvex ℝ p K) {f : E → ℂ}
    (cf : ContinuousOn f K) (nz : ∀ x ∈ K, f x ≠ 0) : ∃ θ, Angle f K θ := by
  have := isCompact_iff_compactSpace.mp hK
  let F : C(K, Circle) := ⟨fun x => ⟨f x / ‖f x‖, by
      simp [Submonoid.unitSphere, nz x x.2]⟩, by
    refine Continuous.subtype_mk ?_ _
    have h := continuousOn_iff_continuous_domRestrict.mp cf
    exact h.div (continuous_ofReal.comp h.norm) (fun x => by simp [nz x x.2])⟩
  let S (q : K × unitInterval) : K := ⟨p + (q.2 : ℝ) • (q.1.val - p),
    star.add_smul_sub_mem q.1.2 q.2.2.1 q.2.2.2⟩
  let H : C(K × unitInterval, Circle) := ⟨fun q => F (S q), by unfold S; fun_prop⟩
  have h1 (q : K) : S (q, 1) = q := by apply Subtype.ext; simp [S]
  obtain ⟨g, _, hg⟩ := Lifting.mesh H ⟨p, hp⟩ (Lifting.ell (F ⟨p, hp⟩))
    (by intro q; rw [Lifting.sectionE]; exact congrArg F (Subtype.ext (by simp [S])))
    (by intro q; rw [Lifting.sectionE]; exact congrArg F (Subtype.ext (by simp [S])))
  classical
  refine ⟨fun x => if h : x ∈ K then g ⟨x, h⟩ * (2 * π) else 0, ?_, fun x hx => ?_⟩
  · rw [continuousOn_iff_continuous_domRestrict]
    have : Continuous fun x : K => g x * (2 * π) := by fun_prop
    refine this.congr fun x => ?_
    simp
  · have e := congrArg (fun z : Circle => (z : ℂ)) (hg ⟨x, hx⟩)
    have e' : exp (((g ⟨x, hx⟩ * (2 * π) : ℝ) : ℂ) * I) = f x / ‖f x‖ := by
      have e2 : ((H (⟨x, hx⟩, 1) : Circle) : ℂ) = f x / ‖f x‖ := by
        change ((F (S (⟨x, hx⟩, 1)) : Circle) : ℂ) = _
        rw [h1]; rfl
      rw [← e2, ← e, Lifting.e, Circle.coe_exp]
    beta_reduce
    rw [dite_eq_left hx, e', mul_div_cancel₀]
    simpa using nz x hx

lemma convexAngle {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {K : Set E}
    (hK : IsCompact K) (cv : Convex ℝ K) {f : E → ℂ}
    (cf : ContinuousOn f K) (nz : ∀ x ∈ K, f x ≠ 0) : ∃ θ, Angle f K θ := by
  rcases K.eq_empty_or_nonempty with rfl | ⟨p, hp⟩
  · exact ⟨0, by simp [Angle]⟩
  · exact starAngle hK hp (cv.starConvex hp) cf nz

lemma pathAngle {c : ℝ → ℂ} {a b : ℝ} (cc : ContinuousOn c (Icc a b))
    (nz : ∀ t ∈ Icc a b, c t ≠ 0) : ∃ θ, Angle c (Icc a b) θ :=
  convexAngle isCompact_Icc (convex_Icc a b) cc nz

/-- A continuous path without zeros on the whole line has a continuous angle. -/
lemma lineAngle {c : ℝ → ℂ} (cc : Continuous c) (nz : ∀ t, c t ≠ 0) :
    ∃ θ : ℝ → ℝ, Continuous θ ∧ ∀ t, c t = ‖c t‖ * exp (θ t * I) := by
  obtain ⟨g, ⟨_, hg⟩, _⟩ := Complex.isCoveringMapOn_exp.existsUnique_continuousMap_lifts
    ⟨c, cc⟩ (Complex.exp_log (nz 0)) (fun t => nz t)
  refine ⟨fun t => (g t).im, by fun_prop, fun t => ?_⟩
  have e : exp (g t) = c t := congrFun hg t
  rw [← e, Complex.norm_exp, ofReal_exp, ← Complex.exp_add]
  congr 1
  exact (Complex.re_add_im _).symm

/-- If the path runs through a set on which there is an angle, the rotation can be read off. -/
lemma rot_along {c : X → ℂ} {K : Set X} (nz : ∀ x ∈ K, c x ≠ 0) {θ : X → ℝ} (h : Angle c K θ)
    {φ : ℝ → X} {a b : ℝ} (hab : a ≤ b) (cφ : ContinuousOn φ (Icc a b))
    (m : MapsTo φ (Icc a b) K) :
    rot (fun t => c (φ t)) a b = (θ (φ b) - θ (φ a)) / (2 * π) :=
  rot_eq (θ := fun t => θ (φ t)) hab (fun _ ht => nz _ (m ht))
    ⟨h.1.comp cφ m, fun _ ht => h.2 _ (m ht)⟩

lemma rot_congr {c d : ℝ → ℂ} {a b : ℝ} (h : ∀ t ∈ Icc a b, c t = d t) : rot c a b = rot d a b := by
  have : ∀ θ, Angle c (Icc a b) θ ↔ Angle d (Icc a b) θ := fun θ =>
    and_congr_right fun _ => forall₂_congr fun t ht => by rw [h t ht]
  have : Angle c (Icc a b) = Angle d (Icc a b) := funext fun θ => propext (this θ)
  unfold rot
  rw [this]

section
variable {c d : ℝ → ℂ} {a b : ℝ}

/-- (a) Composition of paths. -/
lemma rot_add {m : ℝ} (h : a ≤ m) (k : m ≤ b) (cc : ContinuousOn c (Icc a b))
    (nz : ∀ t ∈ Icc a b, c t ≠ 0) : rot c a b = rot c a m + rot c m b := by
  obtain ⟨θ, hθ⟩ := pathAngle cc nz
  have l := rot_along nz hθ (φ := fun t => t) h continuousOn_id (Icc_subset_Icc le_rfl k)
  have r := rot_along nz hθ (φ := fun t => t) k continuousOn_id (Icc_subset_Icc h le_rfl)
  beta_reduce at l r
  rw [rot_eq (h.trans k) nz hθ, l, r]
  ring

/-- A change of the parameter that keeps the end points. -/
lemma rot_comp {a' b' : ℝ} (h : a ≤ b) (h' : a' ≤ b') (cc : ContinuousOn c (Icc a b))
    (nz : ∀ t ∈ Icc a b, c t ≠ 0) {φ : ℝ → ℝ} (cφ : ContinuousOn φ (Icc a' b'))
    (m : MapsTo φ (Icc a' b') (Icc a b)) (ha : φ a' = a) (hb : φ b' = b) :
    rot (fun t => c (φ t)) a' b' = rot c a b := by
  obtain ⟨θ, hθ⟩ := pathAngle cc nz
  rw [rot_eq h nz hθ, rot_along nz hθ h' cφ m, ha, hb]

/-- (a) The opposite direction, with any change of the parameter that swaps the end points. -/
lemma rot_reverse {a' b' : ℝ} (h : a ≤ b) (h' : a' ≤ b') (cc : ContinuousOn c (Icc a b))
    (nz : ∀ t ∈ Icc a b, c t ≠ 0) {φ : ℝ → ℝ} (cφ : ContinuousOn φ (Icc a' b'))
    (m : MapsTo φ (Icc a' b') (Icc a b)) (ha : φ a' = b) (hb : φ b' = a) :
    rot (fun t => c (φ t)) a' b' = -rot c a b := by
  obtain ⟨θ, hθ⟩ := pathAngle cc nz
  rw [rot_eq h nz hθ, rot_along nz hθ h' cφ m, ha, hb]
  ring

/-- (b) Products. -/
lemma rot_mul (h : a ≤ b) (cc : ContinuousOn c (Icc a b)) (nc : ∀ t ∈ Icc a b, c t ≠ 0)
    (cd : ContinuousOn d (Icc a b)) (nd : ∀ t ∈ Icc a b, d t ≠ 0) :
    rot (fun t => c t * d t) a b = rot c a b + rot d a b := by
  obtain ⟨θ, hθ⟩ := pathAngle cc nc
  obtain ⟨η, hη⟩ := pathAngle cd nd
  rw [rot_eq h nc hθ, rot_eq h nd hη, rot_eq (θ := fun t => θ t + η t) h
    (fun t ht => mul_ne_zero (nc t ht) (nd t ht)) ⟨hθ.1.add hη.1, fun t ht => ?_⟩]
  · ring
  · beta_reduce
    conv_lhs => rw [hθ.2 t ht, hη.2 t ht]
    rw [norm_mul, ofReal_add, add_mul, Complex.exp_add]
    push_cast
    ring

/-- (b) A constant factor. -/
lemma rot_const (h : a ≤ b) {z : ℂ} (hz : z ≠ 0) : rot (fun _ => z) a b = 0 := by
  rw [rot_eq (θ := fun _ => arg z) h (fun _ _ => hz)
    ⟨continuousOn_const, fun _ _ => (Complex.norm_mul_exp_arg_mul_I z).symm⟩]
  simp

lemma rot_const_mul (h : a ≤ b) {z : ℂ} (hz : z ≠ 0) (cc : ContinuousOn c (Icc a b))
    (nc : ∀ t ∈ Icc a b, c t ≠ 0) : rot (fun t => z * c t) a b = rot c a b := by
  rw [rot_mul h continuousOn_const (fun _ _ => hz) cc nc, rot_const h hz, zero_add]

/-- (b) A factor with positive real values; it need not even be continuous. -/
lemma rot_pos (h : a ≤ b) (cc : ContinuousOn c (Icc a b)) (nc : ∀ t ∈ Icc a b, c t ≠ 0)
    {r : ℝ → ℝ} (hr : ∀ t ∈ Icc a b, 0 < r t) (hd : ∀ t ∈ Icc a b, d t = r t * c t) :
    rot d a b = rot c a b := by
  obtain ⟨θ, hθ⟩ := pathAngle cc nc
  rw [rot_eq h nc hθ, rot_eq (θ := θ) h (fun t ht => by
    rw [hd t ht]; exact mul_ne_zero (ofReal_ne_zero.mpr (hr t ht).ne') (nc t ht))
    ⟨hθ.1, fun t ht => ?_⟩]
  rw [hd t ht, norm_mul, norm_real, Real.norm_of_nonneg (hr t ht).le]
  push_cast
  rw [mul_assoc, ← hθ.2 t ht]

/-- (b) The complex conjugate. -/
lemma rot_conj (h : a ≤ b) (cc : ContinuousOn c (Icc a b)) (nc : ∀ t ∈ Icc a b, c t ≠ 0) :
    rot (fun t => (starRingEnd ℂ) (c t)) a b = -rot c a b := by
  obtain ⟨θ, hθ⟩ := pathAngle cc nc
  rw [rot_eq h nc hθ, rot_eq (θ := fun t => -θ t) h
    (fun t ht => (map_ne_zero _).mpr (nc t ht)) ⟨hθ.1.neg, fun t ht => ?_⟩]
  · ring
  · beta_reduce
    conv_lhs => rw [hθ.2 t ht]
    simp [← Complex.exp_conj]

/-- (c) The rotation of a closed path is an integer. -/
lemma rot_int (h : a ≤ b) (cc : ContinuousOn c (Icc a b)) (nc : ∀ t ∈ Icc a b, c t ≠ 0)
    (closed : c a = c b) : ∃ n : ℤ, rot c a b = n := by
  obtain ⟨θ, hθ⟩ := pathAngle cc nc
  have hb := hθ.2 b ⟨h, le_rfl⟩
  have ha := hθ.2 a ⟨le_rfl, h⟩
  rw [closed] at ha
  obtain ⟨n, hn⟩ := expEq (sameDirection (nc b ⟨h, le_rfl⟩) hb ha)
  exact ⟨n, by rw [rot_eq h nc hθ, hn]; field_simp⟩

end

/-- (c) It is the degree of the loop `c/|c|`: the difference of the ends of a lift. -/
lemma rot_degree {c : ℝ → ℂ} (nc : ∀ t ∈ Icc (0:ℝ) 1, c t ≠ 0)
    (f : C(unitInterval, Circle)) (hf : ∀ t : unitInterval, (f t : ℂ) = c t / ‖c t‖) (x : ℝ) (g : C(unitInterval, ℝ))
    (hg : Lifting.Lifts f 0 x g) : rot c 0 1 = g 1 - g 0 := by
  classical
  rw [rot_eq (θ := fun t => if h : t ∈ unitInterval then g ⟨t, h⟩ * (2 * π) else 0) zero_le_one nc ⟨?_, ?_⟩]
  · rw [dite_eq_left (show (1:ℝ) ∈ unitInterval from ⟨zero_le_one, le_rfl⟩),
      dite_eq_left (show (0:ℝ) ∈ unitInterval from ⟨le_rfl, zero_le_one⟩), ← sub_mul]
    exact mul_div_cancel_right₀ _ (by positivity)
  · rw [continuousOn_iff_continuous_domRestrict]
    have : Continuous fun x : unitInterval => g x * (2 * π) := by fun_prop
    refine this.congr fun x => ?_
    simp only [Set.domRestrict_apply]
    rw [dite_eq_left x.2]
  · intro t ht
    have e := congrArg (fun z : Circle => (z : ℂ)) (hg.2 ⟨t, ht⟩)
    have e' : exp (((g ⟨t, ht⟩ * (2 * π) : ℝ) : ℂ) * I) = c t / ‖c t‖ := by
      simpa [Lifting.e, Circle.coe_exp, hf] using e
    beta_reduce
    rw [dite_eq_left (show t ∈ unitInterval from ht), e', mul_div_cancel₀]
    simpa using nc t ht

/-- (d) Closed paths that are deformed into each other in the punctured plane have the same
rotation. -/
theorem rot_homotopy {H : ℝ × ℝ → ℂ} {a b : ℝ} (hab : a ≤ b)
    (cH : ContinuousOn H (Icc 0 1 ×ˢ Icc a b)) (nz : ∀ p ∈ Icc (0:ℝ) 1 ×ˢ Icc a b, H p ≠ 0)
    (closed : ∀ u ∈ Icc (0:ℝ) 1, H (u, a) = H (u, b)) :
    rot (fun t => H (0, t)) a b = rot (fun t => H (1, t)) a b := by
  obtain ⟨θ, hθ⟩ := convexAngle (isCompact_Icc.prod isCompact_Icc)
    ((convex_Icc (0:ℝ) 1).prod (convex_Icc a b)) cH nz
  have along {u : ℝ} (hu : u ∈ Icc (0:ℝ) 1) :
      rot (fun t => H (u, t)) a b = (θ (u, b) - θ (u, a)) / (2 * π) :=
    rot_along nz hθ (φ := fun t => (u, t)) hab (by fun_prop) (fun _ ht => ⟨hu, ht⟩)
  have l : (0:ℝ) ∈ Icc (0:ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have r : (1:ℝ) ∈ Icc (0:ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  rw [along l, along r]
  congr 1
  refine constantTurns (f := fun u => θ (u, b) - θ (u, a)) (isPreconnected_Icc (a := (0:ℝ)) (b := 1))
    ?_ (fun u hu => ?_) l r
  · exact (hθ.1.comp (by fun_prop) (fun u hu => ⟨hu, hab, le_rfl⟩)).sub
      (hθ.1.comp (by fun_prop) (fun u hu => ⟨hu, le_rfl, hab⟩))
  · have ha := hθ.2 (u, a) ⟨hu, le_rfl, hab⟩
    rw [closed u hu] at ha
    exact expEq (sameDirection (nz (u, b) ⟨hu, hab, le_rfl⟩) (hθ.2 (u, b) ⟨hu, hab, le_rfl⟩) ha)

/-- The path `t ↦ e^{int}` turns `n` times. -/
lemma rot_exp {a b : ℝ} (h : a ≤ b) (n : ℝ) :
    rot (fun t => exp ((n * t : ℝ) * I)) a b = n * (b - a) / (2 * π) := by
  rw [rot_eq (θ := fun t => n * t) h (fun _ _ => Complex.exp_ne_zero _)
    ⟨by fun_prop, fun t _ => by simp only [Complex.norm_exp_ofReal_mul_I]; simp⟩]
  ring

/-- A field on a circle, along a path in this circle whose angle grows by `2πn`. -/
lemma rot_circle {w : ℂ → ℂ} {z : ℂ} {s : ℝ} (cw : Continuous fun t : ℝ => w (z + s * exp (t * I)))
    (nw : ∀ t : ℝ, w (z + s * exp (t * I)) ≠ 0) {a b : ℝ} (hab : a ≤ b) {φ : ℝ → ℝ}
    (cφ : ContinuousOn φ (Icc a b)) {n : ℤ} (hn : φ b - φ a = 2 * π * n) :
    rot (fun t => w (z + s * exp (φ t * I))) a b
      = n * rot (fun t : ℝ => w (z + s * exp (t * I))) 0 (2 * π) := by
  obtain ⟨θ, cθ, hθ⟩ := lineAngle cw nw
  have A : Angle (fun t : ℝ => w (z + s * exp (t * I))) univ θ := ⟨cθ.continuousOn, fun t _ => hθ t⟩
  have per (t : ℝ) : θ (t + 2 * π) - θ t = θ (2 * π) - θ 0 := by
    have := constantTurns (f := fun t => θ (t + 2 * π) - θ t) isPreconnected_univ (by fun_prop)
      (fun t _ => ?_) (mem_univ t) (mem_univ 0)
    · simpa using this
    · have e := hθ (t + 2 * π)
      have p : exp (((t + 2 * π : ℝ) : ℂ) * I) = exp (t * I) := by
        rw [ofReal_add, add_mul, Complex.exp_add]
        push_cast
        rw [Complex.exp_two_pi_mul_I, mul_one]
      rw [p] at e
      exact expEq (sameDirection (nw t) e (hθ t))
  have many (n : ℤ) (t : ℝ) : θ (t + 2 * π * n) - θ t = n * (θ (2 * π) - θ 0) := by
    induction n with
    | zero => simp
    | succ k ih =>
      have := per (t + 2 * π * k)
      push_cast at ih ⊢
      rw [show t + 2 * π * k + 2 * π = t + 2 * π * (k + 1) by ring] at this
      linarith
    | pred k ih =>
      have := per (t + 2 * π * (-k - 1))
      push_cast at ih ⊢
      rw [show t + 2 * π * (-k - 1) + 2 * π = t + 2 * π * (-k) by ring] at this
      linarith
  rw [rot_along (fun t _ => nw t) A hab cφ (mapsTo_univ _ _),
    rot_eq (by positivity) (fun t _ => nw t) ⟨cθ.continuousOn, fun t _ => hθ t⟩,
    show φ b = φ a + 2 * π * n by linarith, many]
  ring

/-- A path in the closed upper half plane without `0`: its angle is the argument in `[0,π]`. -/
lemma rot_upper {c : ℝ → ℂ} {a b : ℝ} (h : a ≤ b) (cc : ContinuousOn c (Icc a b))
    (nc : ∀ t ∈ Icc a b, c t ≠ 0) (up : ∀ t ∈ Icc a b, 0 ≤ (c t).im) :
    rot c a b = (arg (c b) - arg (c a)) / (2 * π) := by
  refine rot_eq (θ := fun t => arg (c t)) h nc
    ⟨fun t ht => ?_, fun t _ => (Complex.norm_mul_exp_arg_mul_I _).symm⟩
  have H : ContinuousWithinAt arg {z | 0 ≤ z.im} (c t) := by
    by_cases hs : c t ∈ slitPlane
    · exact (Complex.continuousAt_arg hs).continuousWithinAt
    · rw [Complex.mem_slitPlane_iff, not_or, not_lt, not_not] at hs
      have : (c t).re ≠ 0 := fun e => nc t ht (Complex.ext e hs.2)
      exact Complex.continuousWithinAt_arg_of_re_neg_of_im_zero (lt_of_le_of_ne hs.1 this) hs.2
  exact H.comp (cc t ht) (fun x hx => up x hx)

/-- The rotation of the field `v` along the circle with centre `a` and radius `r`. -/
def circ (v : ℂ → ℂ) (a : ℂ) (r : ℝ) : ℝ := rot (fun t : ℝ => v (a + r * exp (t * I))) 0 (2 * π)

lemma exp_period (t : ℝ) : exp (((t + 2 * π : ℝ) : ℂ) * I) = exp (t * I) := by
  rw [ofReal_add, add_mul, Complex.exp_add]
  push_cast
  rw [Complex.exp_two_pi_mul_I, mul_one]

lemma exp_closed : exp (((0 : ℝ) : ℂ) * I) = exp (((2 * π : ℝ) : ℂ) * I) := by
  have := exp_period 0
  rw [zero_add] at this
  exact this.symm

/-- The rotations along two concentric circles agree if the field has no zero between them. -/
lemma circ_radius {v : ℂ → ℂ} {a : ℂ} {r s : ℝ} {K : Set ℂ} (cv : ContinuousOn v K)
    (nz : ∀ x ∈ K, v x ≠ 0) (m : ∀ q ∈ uIcc r s, ∀ t : ℝ, a + q * exp (t * I) ∈ K) :
    circ v a r = circ v a s := by
  have mem (p : ℝ × ℝ) (hp : p ∈ Icc (0:ℝ) 1 ×ˢ Icc 0 (2 * π)) :
      a + ((r + p.1 * (s - r) : ℝ) : ℂ) * exp (p.2 * I) ∈ K := by
    refine m _ ?_ _
    rw [← segment_eq_uIcc]
    exact (segment_eq_image' ℝ r s).ge ⟨p.1, hp.1, rfl⟩
  have H := rot_homotopy
    (H := fun p : ℝ × ℝ => v (a + ((r + p.1 * (s - r) : ℝ) : ℂ) * exp (p.2 * I)))
    (a := 0) (b := 2 * π) (by positivity) (cv.comp (by fun_prop) mem)
    (fun p hp => nz _ (mem p hp)) (fun u _ => by simp only [exp_closed])
  simpa [circ] using H

end Arche.Lessons.VectorFields.Rotation
