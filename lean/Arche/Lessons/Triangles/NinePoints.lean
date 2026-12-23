import Arche.Lessons.PlaneGeometry.EulerLine

noncomputable section
namespace Arche.Lessons.Triangles.NinePoints
-- Only the definitions of the certified statement are used, none of its lemmas.
open Arche.Lessons.PlaneGeometry.EulerLine
  (P mid G dot det median altitude allThree circle)

/-- The homothety with centre `z` and factor `t`. -/
def hom (z : P) (t : ℝ) (x : P) : P := z + t • (x - z)

/-- `σ`, with centre `g` and factor `-1/2`. -/
def σ (a b c : P) : P → P := hom (G a b c) (-1/2)
/-- `τ`, with centre `h = a+b+c` and factor `1/2`. -/
def τ (a b c : P) : P → P := hom (a + b + c) (1/2)

lemma hom_sub (z : P) (t : ℝ) (x y : P) : hom z t x - hom z t y = t • (x - y) := by
  unfold hom; module

/-- A homothety sends circles to circles. -/
lemma hom_circle {z o x : P} (t : ℝ) {r : ℝ} (h : circle o r x) :
    circle (hom z t o) (t * r) (hom z t x) := by
  unfold circle at *
  rw [hom_sub]
  simp [dot] at *
  linear_combination t^2 * h

lemma det_unique {x u v : P} (d : det u v ≠ 0) (h : det x u = 0) (k : det x v = 0) : x = 0 := by
  simp only [det] at *
  refine Prod.ext (mul_left_cancel₀ d ?_) (mul_left_cancel₀ d ?_)
  · change _ * _ = _ * (0:ℝ); linear_combination u.1 * k - v.1 * h
  · change _ * _ = _ * (0:ℝ); linear_combination u.2 * k - v.2 * h

lemma dot_unique {x u v : P} (d : det u v ≠ 0) (h : dot x u = 0) (k : dot x v = 0) : x = 0 := by
  simp only [det, dot] at *
  refine Prod.ext (mul_left_cancel₀ d ?_) (mul_left_cancel₀ d ?_)
  · change _ * _ = _ * (0:ℝ); linear_combination v.2 * h - u.2 * k
  · change _ * _ = _ * (0:ℝ); linear_combination u.1 * k - v.1 * h

lemma mixed_unique {x u : P} (d : u ≠ 0) (h : dot x u = 0) (k : det x u = 0) : x = 0 := by
  have p : u.1 ^ 2 + u.2 ^ 2 ≠ 0 := by
    intro e
    exact d (Prod.ext (by simp; nlinarith [sq_nonneg u.1, sq_nonneg u.2])
      (by simp; nlinarith [sq_nonneg u.1, sq_nonneg u.2]))
  simp only [det, dot] at *
  refine Prod.ext (mul_left_cancel₀ p ?_) (mul_left_cancel₀ p ?_)
  · change _ * _ = _ * (0:ℝ); linear_combination u.1 * h + u.2 * k
  · change _ * _ = _ * (0:ℝ); linear_combination u.2 * h - u.1 * k

/-- Step 1. `σ` sends the vertex `a` to the midpoint of the opposite side. -/
lemma σ_vertex (a b c : P) : σ a b c a = mid b c := by
  unfold σ hom G mid; module

/-- Step 1. So the median from `a`, the line through `a` and `σ(a)`, contains `g`. -/
lemma median_G (a b c : P) : median a b c (G a b c) := by
  have e : σ a b c a - a = (3/2 : ℝ) • (G a b c - a) := by unfold σ hom; module
  unfold median
  rw [← σ_vertex, e]
  simp [det]; ring

/-- Step 2. `σ` sends the altitude from `a` to the perpendicular bisector of `bc`. -/
lemma altitude_iff (a b c x : P) :
    altitude a b c x ↔ dot (σ a b c x - mid b c) (b - c) = 0 := by
  rw [← σ_vertex a b c, σ, hom_sub]
  unfold altitude
  simp only [dot, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  constructor <;> intro h
  · linear_combination -h / 2
  · linear_combination -2 * h

/-- Step 2. The perpendicular bisector of `bc` contains the circumcentre `0`. -/
lemma bisector_zero {b c : P} (h : dot b b = dot c c) : dot (0 - mid b c) (b - c) = 0 := by
  simp [dot, mid] at *
  linear_combination -h / 2

lemma σ_h (a b c : P) : σ a b c (a + b + c) = 0 := by
  unfold σ hom G; module

lemma altitude_h {a b c : P} (h : dot b b = dot c c) : altitude a b c (a + b + c) := by
  rw [altitude_iff, σ_h]; exact bisector_zero h

/-- Step 3. `σ` and `τ` send the circumcentre `0` to `h/2`. -/
lemma σ_zero (a b c : P) : σ a b c 0 = (1/2 : ℝ) • (a + b + c) := by
  unfold σ hom G; module

lemma τ_zero (a b c : P) : τ a b c 0 = (1/2 : ℝ) • (a + b + c) := by
  unfold τ hom; module

/-- Step 3. The two images of the circumcircle are the same circle. -/
lemma σ_circle {a b c x : P} {R : ℝ} (h : circle 0 R x) :
    circle ((1/2 : ℝ) • (a + b + c)) (R / 2) (σ a b c x) := by
  have k := hom_circle (z := G a b c) (-1/2) h
  change circle (σ a b c 0) _ (σ a b c x) at k
  rw [σ_zero] at k
  unfold circle at *
  linear_combination k

lemma τ_circle {a b c x : P} {R : ℝ} (h : circle 0 R x) :
    circle ((1/2 : ℝ) • (a + b + c)) (R / 2) (τ a b c x) := by
  have k := hom_circle (z := a + b + c) (1/2) h
  change circle (τ a b c 0) _ (τ a b c x) at k
  rw [τ_zero] at k
  unfold circle at *
  linear_combination k

lemma τ_vertex (a b c : P) : τ a b c a = mid (a + b + c) a := by
  unfold τ hom mid; module

lemma τ_opposite (a b c : P) : τ a b c (-a) = mid b c := by
  unfold τ hom mid; module

/-- Step 4. The foot `s` of the perpendicular from `-a` to the altitude from `a` is on the
circumcircle. -/
lemma foot_on_circle {a b c : P} {R : ℝ} (ha : circle 0 R a) (n : b - c ≠ 0) :
    ∃ s, altitude a b c s ∧ det (s - -a) (b - c) = 0 ∧ circle 0 R s := by
  -- `d` is the direction of the altitude.
  let d : P := (-(b - c).2, (b - c).1)
  have p : dot (b - c) (b - c) ≠ 0 := fun e => n (mixed_unique n e (by simp [det]; ring))
  let t := -2 * dot a d / dot (b - c) (b - c)
  let s := a + t • d
  have alt : altitude a b c s := by
    simp [altitude, s, dot, d]; ring
  have par : det (s - -a) (b - c) = 0 := by
    have : t * dot (b - c) (b - c) = -2 * dot a d := div_mul_cancel₀ _ p
    simp [det, s, dot, d] at this ⊢
    linear_combination -this
  refine ⟨s, alt, par, ?_⟩
  -- The angle at `s` between `a` and `-a` is right (or `s = a`).
  have right : dot (s - a) (s - -a) = 0 := by
    have e : s - a = t • d := by simp [s]
    rw [e]
    simp [det, dot, d] at par ⊢
    linear_combination -t * par
  unfold circle at *
  simp [dot] at right ha ⊢
  linear_combination right + ha

/-- Step 4. The foot of the altitude is `τ(s)`, so it is on the image circle. -/
lemma foot {a b c f : P} {R : ℝ} (ha : circle 0 R a) (hbc : dot b b = dot c c)
    (n : b - c ≠ 0) (onSide : ∃ t : ℝ, f = c + t • (b - c)) (onAlt : altitude a b c f) :
    circle ((1/2 : ℝ) • (a + b + c)) (R / 2) f := by
  obtain ⟨s, alt, par, cir⟩ := foot_on_circle ha n
  have h := altitude_h (a := a) hbc
  have t1 : dot (τ a b c s - a) (b - c) = 0 := by
    have e : τ a b c s - a = (1/2 : ℝ) • ((a + b + c - a) + (s - a)) := by
      unfold τ hom; module
    rw [e]
    simp [altitude, dot] at h alt ⊢
    linear_combination h / 2 + alt / 2
  have t2 : det (τ a b c s - mid b c) (b - c) = 0 := by
    rw [← τ_opposite a b c, τ, hom_sub]
    simp [det] at par ⊢
    linear_combination par / 2
  have e : τ a b c s = f := by
    obtain ⟨t, rfl⟩ := onSide
    apply sub_eq_zero.mp
    apply mixed_unique n
    · simp [altitude, dot] at onAlt t1 ⊢
      linear_combination t1 - onAlt
    · simp [det, mid] at t2 ⊢
      linear_combination t2
  rw [← e]
  exact τ_circle cir

/-- geo.plane.euler-line.proof-by-homotheties. The statement is that of the certified
`EulerLine.euler`. -/
theorem euler (a b c : P) (R : ℝ) (_hr : 0 ≤ R)
    (ha : dot a a = R^2) (hb : dot b b = R^2) (hc : dot c c = R^2)
    (tri : det (b-a) (c-a) ≠ 0) :
    let h := a+b+c
    let g := G a b c
    let onC := circle ((1/2 : ℝ) • h) (R/2)
    (∀ x, allThree median a b c x ↔ x = g) ∧
    (∀ x, allThree altitude a b c x ↔ x = h) ∧
    h = (3:ℝ) • g ∧ det (g-0) (h-0) = 0 ∧
    allThree (fun u v w y => onC (mid v w) ∧ onC (mid y u) ∧
      ∀ f, (∃ t : ℝ, f = w+t • (v-w)) → altitude u v w f → onC f) a b c h := by
  intro h g onC
  have r : b+c+a = h := by unfold h; abel
  have s : c+a+b = h := by unfold h; abel
  have gr : G b c a = g := by unfold g G; rw [r]
  have gs : G c a b = g := by unfold g G; rw [s]
  have ca : circle 0 R a := by simpa [circle] using ha
  have cb : circle 0 R b := by simpa [circle] using hb
  have cc : circle 0 R c := by simpa [circle] using hc
  have M : allThree median a b c g := ⟨median_G a b c, gr ▸ median_G b c a, gs ▸ median_G c a b⟩
  have H : allThree altitude a b c h := ⟨altitude_h (hb.trans hc.symm),
    r ▸ altitude_h (hc.trans ha.symm), s ▸ altitude_h (ha.trans hb.symm)⟩
  have hg : h = (3:ℝ) • g := by unfold h g G; module
  have n1 : b - c ≠ 0 := by
    intro e; apply tri; rw [sub_eq_zero.mp e]; simp [det]; ring
  have n2 : c - a ≠ 0 := by
    intro e; apply tri; rw [e]; simp [det]
  have n3 : a - b ≠ 0 := by
    intro e; apply tri; rw [← neg_sub, e]; simp [det]
  refine ⟨fun x => ⟨fun X => ?_, fun e => e.symm ▸ M⟩,
    fun x => ⟨fun X => ?_, fun e => e.symm ▸ H⟩, hg, by rw [hg]; simp [det]; ring, ?_⟩
  · -- Two medians have different directions.
    apply sub_eq_zero.mp
    apply det_unique (u := mid b c - a) (v := mid c a - b)
    · have : det (mid b c-a) (mid c a-b) = 3/4*det (b-a) (c-a) := by simp [det, mid]; ring
      rw [this]; exact mul_ne_zero (by norm_num) tri
    · have p := X.1; have q := M.1
      simp [median, det] at p q ⊢; linear_combination p - q
    · have p := X.2.1; have q := M.2.1
      simp [median, det] at p q ⊢; linear_combination p - q
  · -- Two altitudes have different directions.
    apply sub_eq_zero.mp
    apply dot_unique (u := b - c) (v := c - a)
    · have : det (b-c) (c-a) = det (b-a) (c-a) := by simp [det]; ring
      rwa [this]
    · have p := X.1; have q := H.1
      simp [altitude, dot] at p q ⊢; linear_combination p - q
    · have p := X.2.1; have q := H.2.1
      simp [altitude, dot] at p q ⊢; linear_combination p - q
  · refine ⟨⟨?_, ?_, fun f => foot ca (hb.trans hc.symm) n1⟩, ⟨?_, ?_, fun f k l => ?_⟩,
      ⟨?_, ?_, fun f k l => ?_⟩⟩
    · rw [← σ_vertex a b c]; exact σ_circle ca
    · rw [← τ_vertex a b c]; exact τ_circle ca
    · have k := σ_circle (a := b) (b := c) (c := a) cb
      rwa [σ_vertex, r] at k
    · have k := τ_circle (a := b) (b := c) (c := a) cb
      rwa [τ_vertex, r] at k
    · have m := foot cb (hc.trans ha.symm) n2 k l
      rwa [r] at m
    · have k := σ_circle (a := c) (b := a) (c := b) cc
      rwa [σ_vertex, s] at k
    · have k := τ_circle (a := c) (b := a) (c := b) cc
      rwa [τ_vertex, s] at k
    · have m := foot cc (ha.trans hb.symm) n3 k l
      rwa [s] at m

end Arche.Lessons.Triangles.NinePoints
