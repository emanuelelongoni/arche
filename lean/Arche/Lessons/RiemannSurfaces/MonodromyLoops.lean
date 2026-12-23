import Arche.Lessons.RiemannSurfaces.MonodromyPlane
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-! Circles in the plane without the points `0, -1, …, -(k - 1)`: a circle that is in the upper part
at the start, crosses the strip `a`, then the lower part and then the strip `b`, is conjugate to the
standard loop through these strips. -/

namespace Arche.Lessons.RiemannSurfaces.MonodromyLoops
noncomputable section
open Set Topology Filter Complex FundamentalGroup Path.Homotopic.Quotient MonodromyTwo MonodromyFree
  MonodromyPlane
open scoped unitInterval
set_option linter.unusedSectionVars false

section abstract_
variable {B : Type*} [TopologicalSpace B] {u v x : B} {J : Type*} {U V : Set B} {S : J → Set B}
  (T : Strips U V S) {e : J → Path.Homotopic.Quotient u v} (he : ∀ j, Cross U V S j (e j))

lemma within_sub {W : Set B} (δ : Path x x) {s t : I} (h : s ≤ t) (hW : ∀ r, s ≤ r → r ≤ t → δ r ∈ W) :
    Within W (mk (δ.subpath s t)) := by
  refine ⟨_, fun r => ?_, rfl⟩
  have : δ.subpath s t r ∈ range (δ.subpath s t) := mem_range_self r
  rw [Path.range_subpath_of_le _ _ _ h] at this
  obtain ⟨r', hr, e⟩ := this
  exact e ▸ hW r' hr.1 hr.2

lemma within_cast {W : Set B} {a b a' b' : B} {q : Path.Homotopic.Quotient a b} (h1 : a' = a)
    (h2 : b' = b) (h : Within W q) : Within W (q.cast h1 h2) := by
  subst h1; subst h2; rwa [cast_rfl_rfl]

lemma parts (δ : Path x x) (s t : I) : (mk δ : Path.Homotopic.Quotient x x) =
    ((mk (δ.subpath 0 s)).cast δ.source.symm rfl).trans ((mk (δ.subpath s t)).trans
      ((mk (δ.subpath t 1)).cast rfl δ.target.symm)) := by
  have aux {a b c d : B} (h1 : x = a) (h2 : x = d) (q : Path.Homotopic.Quotient a b)
      (r : Path.Homotopic.Quotient b c) (w : Path.Homotopic.Quotient c d) :
      (q.cast h1 rfl).trans (r.trans (w.cast rfl h2)) = (q.trans (r.trans w)).cast h1 h2 := by
    subst h1; subst h2; simp
  rw [aux, Path.Homotopic.mk_subpath_trans_mk_subpath, Path.Homotopic.mk_subpath_trans_mk_subpath,
    Path.subpath_zero_one, mk_cast]
  simp

include T he in
/-- A loop with four parts. -/
lemma four (δ : Path x x) {s t : I} (st : s ≤ t) {a b : J} (hs : δ s ∈ S a) (ht : δ t ∈ S b)
    (h1 : ∀ r ≤ s, δ r ∈ U) (h2 : ∀ r, s ≤ r → r ≤ t → δ r ∈ V) (h3 : ∀ r, t ≤ r → δ r ∈ U)
    (hv : v ∈ V) {A : Path.Homotopic.Quotient u x} (hA : Within U A) :
    (A.trans (mk δ)).trans A.symm = (e a).trans (e b).symm := by
  have w1 : Within U ((mk (δ.subpath 0 s)).cast δ.source.symm rfl) :=
    within_cast _ _ (within_sub δ unitInterval.nonneg' fun r _ h => h1 r h)
  have w2 := within_sub δ st h2
  have w3 : Within U ((mk (δ.subpath t 1)).cast rfl δ.target.symm) :=
    within_cast _ _ (within_sub δ unitInterval.le_one' fun r h _ => h3 r h)
  obtain ⟨b', hb⟩ := exists_within T.sV.isPathConnected (T.sub b ht).2 hv
  rw [parts δ s t]
  generalize ((mk (δ.subpath 0 s)).cast δ.source.symm rfl) = q1 at *
  generalize mk (δ.subpath s t) = q2 at *
  generalize ((mk (δ.subpath t 1)).cast rfl δ.target.symm) = q3 at *
  have ea : e a = (A.trans q1).trans (q2.trans b') :=
    cross_unique T (he a) ⟨_, hs, _, _, hA.trans w1, w2.trans hb, rfl⟩
  have eb : e b = (A.trans q3.symm).trans b' :=
    cross_unique T (he b) ⟨_, ht, _, _, hA.trans w3.symm, hb, rfl⟩
  have s' : ((A.trans q3.symm).trans b').symm = b'.symm.trans (q3.trans A.symm) := by
    obtain ⟨A⟩ := A; obtain ⟨q3⟩ := q3; obtain ⟨b'⟩ := b'
    exact congrArg Path.Homotopic.Quotient.mk (by simp)
  rw [ea, eb, s']
  simp only [trans_assoc]
  rw [← trans_assoc b', trans_symm, refl_trans]

end abstract_

variable {k : ℕ} {u v : Pl k} {e : Fin (k + 1) → Path.Homotopic.Quotient u v}

lemma circle_re_im (c ρ τ t : ℝ) : ((c : ℂ) + ρ * Complex.I * exp (τ * (2 * Real.pi * Complex.I * t))).re =
      c - ρ * Real.sin (τ * (2 * Real.pi * t)) ∧
    ((c : ℂ) + ρ * Complex.I * exp (τ * (2 * Real.pi * Complex.I * t))).im =
      ρ * Real.cos (τ * (2 * Real.pi * t)) := by
  rw [show (τ * (2 * Real.pi * Complex.I * t) : ℂ) = ((τ * (2 * Real.pi * t) : ℝ) : ℂ) * Complex.I by
    push_cast; ring, exp_mul_I, ← ofReal_cos, ← ofReal_sin]
  generalize Real.cos _ = C
  generalize Real.sin _ = S
  constructor <;> simp <;> ring

/-- The circle around a point `c` of the real axis with the radius `ρ`, once counterclockwise
(`τ = 1`) or clockwise (`τ = -1`) from the top. -/
theorem circle (hu : u ∈ cut k 1) (hv : v ∈ cut k (-1)) (he : ∀ j, Cross (cut k 1) (cut k (-1)) (strip k) j (e j))
    {c ρ τ : ℝ} (hρ : 0 < ρ) (hτ : τ = 1 ∨ τ = -1)
    (H : ∀ (i : Fin k) (θ : ℝ), c - ρ * Real.sin θ = -(i : ℝ) → Real.cos θ ≠ 0) {a b : Fin (k + 1)}
    (ha : ∀ z : Pl k, z.1.re = c - τ * ρ → z ∈ strip k a)
    (hb : ∀ z : Pl k, z.1.re = c + τ * ρ → z ∈ strip k b) :
    ∃ (x : Pl k) (δ : Path x x) (A : Path.Homotopic.Quotient u x),
      (∀ t : I, (δ t).1 = c + ρ * Complex.I * exp (τ * (2 * Real.pi * Complex.I * (t : ℝ)))) ∧
      (A.trans (mk δ)).trans A.symm = (e a).trans (e b).symm := by
  let z (t : ℝ) : ℂ := c + ρ * Complex.I * exp (τ * (2 * Real.pi * Complex.I * t))
  have z1 (t) : (z t).re = c - ρ * Real.sin (τ * (2 * Real.pi * t)) := (circle_re_im c ρ τ t).1
  have z2 (t) : (z t).im = ρ * Real.cos (2 * Real.pi * t) := by
    rw [show (z t).im = _ from (circle_re_im c ρ τ t).2]
    rcases hτ with rfl | rfl
    · rw [one_mul]
    · rw [neg_one_mul, Real.cos_neg]
  have cc (t : ℝ) : Real.cos (τ * (2 * Real.pi * t)) = Real.cos (2 * Real.pi * t) := by
    rcases hτ with rfl | rfl
    · rw [one_mul]
    · rw [neg_one_mul, Real.cos_neg]
  have H' (i : Fin k) (t : ℝ) (h : (z t).re = -(i : ℝ)) : Real.cos (2 * Real.pi * t) ≠ 0 := by
    rw [← cc]; exact H i _ ((z1 t).symm.trans h)
  have out (t : ℝ) (i : Fin k) : z t ≠ -(i : ℂ) := fun h => by
    have := (eq_point h).2
    rw [z2] at this
    exact H' i t (eq_point h).1 ((mul_eq_zero.mp this).resolve_left hρ.ne')
  let w (t : ℝ) : Pl k := ⟨z t, out t⟩
  have cw : Continuous w := by
    refine Continuous.subtype_mk ?_ _
    fun_prop
  have loop : w 1 = w 0 := Subtype.ext (by
    change (c : ℂ) + _ = c + _
    congr 2
    rcases hτ with rfl | rfl
    · simp [exp_two_pi_mul_I]
    · simp [exp_neg, exp_two_pi_mul_I])
  let δ : Path (w 0) (w 0) := ⟨⟨fun t => w t, by fun_prop⟩, by simp, by simpa using loop⟩
  have up (t : ℝ) (h : 0 ≤ Real.cos (2 * Real.pi * t)) : w t ∈ cut k 1 := fun i hi => by
    rw [one_mul]
    change 0 < (z t).im
    rw [z2]
    exact mul_pos hρ (lt_of_le_of_ne h (H' i t hi).symm)
  have down (t : ℝ) (h : Real.cos (2 * Real.pi * t) ≤ 0) : w t ∈ cut k (-1) := fun i hi => by
    change 0 < -1 * (z t).im
    rw [z2]
    have := mul_neg_of_pos_of_neg hρ (lt_of_le_of_ne h (H' i t hi))
    linarith
  have hx := up 0 (by simp)
  obtain ⟨A, hA⟩ := exists_within (strips (k := k)).sU.isPathConnected hu hx
  let s : I := ⟨1 / 4, by norm_num, by norm_num⟩
  let t : I := ⟨3 / 4, by norm_num, by norm_num⟩
  have pp := Real.pi_pos
  refine ⟨w 0, δ, A, fun t => rfl, four strips he δ (s := s) (t := t) ?_ (ha _ ?_) (hb _ ?_) ?_ ?_ ?_ hv hA⟩
  · rw [← Subtype.coe_le_coe]; norm_num [s, t]
  · change (z (1 / 4)).re = _
    rw [z1, show τ * (2 * Real.pi * (1 / 4)) = τ * (Real.pi / 2) by ring]
    rcases hτ with rfl | rfl
    · rw [one_mul, Real.sin_pi_div_two]; ring
    · rw [neg_one_mul, Real.sin_neg, Real.sin_pi_div_two]; ring
  · change (z (3 / 4)).re = _
    have : Real.sin (2 * Real.pi * (3 / 4)) = -1 := by
      rw [show 2 * Real.pi * (3 / 4) = Real.pi / 2 + Real.pi by ring, Real.sin_add_pi,
        Real.sin_pi_div_two]
    rw [z1]
    rcases hτ with rfl | rfl
    · rw [one_mul, this]; ring
    · rw [neg_one_mul, Real.sin_neg, this]; ring
  · intro r hr
    have h1 : (r : ℝ) ≤ 1 / 4 := hr
    have h0 := r.2.1
    exact up r (Real.cos_nonneg_of_neg_pi_div_two_le_of_le (by nlinarith) (by nlinarith))
  · intro r hr hr'
    have h1 : 1 / 4 ≤ (r : ℝ) := hr
    have h2 : (r : ℝ) ≤ 3 / 4 := hr'
    exact down r (Real.cos_nonpos_of_pi_div_two_le_of_le (by nlinarith) (by nlinarith))
  · intro r hr
    have h1 : 3 / 4 ≤ (r : ℝ) := hr
    have h2 := r.2.2
    refine up r ?_
    rw [← Real.cos_sub_two_pi]
    exact Real.cos_nonneg_of_neg_pi_div_two_le_of_le (by nlinarith) (by nlinarith)

/-- The standard loop number `i` is conjugate to each small circle around the point `-i`. -/
theorem small_circle (hu : u ∈ cut k 1) (hv : v ∈ cut k (-1))
    (he : ∀ j, Cross (cut k 1) (cut k (-1)) (strip k) j (e j)) (i : Fin k) {ρ : ℝ} (h0 : 0 < ρ) (h1 : ρ < 1) :
    ∃ (x : Pl k) (δ : Path x x) (A : Path.Homotopic.Quotient u x),
      (∀ t : I, (δ t).1 = -(i : ℂ) + ρ * Complex.I * exp (2 * Real.pi * Complex.I * (t : ℝ))) ∧
      (A.trans (mk δ)).trans A.symm = (e i.succ).trans (e i.castSucc).symm := by
  have key := circle hu hv he (c := -(i : ℝ)) (τ := 1) h0 (.inl rfl) (a := i.succ) (b := i.castSucc)
    (fun j θ h hc => ?_) (fun z hz => ?_) fun z hz => ?_
  · simpa using key
  · have s := Real.sin_sq_add_cos_sq θ
    rw [hc] at s
    have e1 : ((j : ℕ) : ℝ) - (i : ℕ) = ρ * Real.sin θ := by linarith
    have e2 : (((j : ℕ) : ℝ) - (i : ℕ)) ^ 2 = ρ ^ 2 := by rw [e1]; linear_combination ρ ^ 2 * s
    have e3 : (((j : ℕ) : ℤ) - (i : ℕ)) ^ 2 < 1 := by
      have : (((j : ℕ) : ℝ) - (i : ℕ)) ^ 2 < 1 := by rw [e2]; nlinarith
      exact_mod_cast this
    have e4 : (((j : ℕ) : ℤ) - (i : ℕ)) = 0 := by nlinarith [sq_nonneg (((j : ℕ) : ℤ) - (i : ℕ)), Int.lt_iff_add_one_le.mp e3]
    have e5 : ((j : ℕ) : ℝ) - (i : ℕ) = 0 := by exact_mod_cast e4
    rw [e5] at e2
    nlinarith
  · constructor
    · intro j hj
      have : (j.1 : ℝ) ≤ i.1 := by exact_mod_cast (by simpa using hj : j.1 < i.1 + 1) |> Nat.lt_succ_iff.mp
      rw [hz]; linarith
    · intro j hj
      have : (i.1 : ℝ) + 1 ≤ j.1 := by exact_mod_cast (by simpa using hj : i.1 + 1 ≤ j.1)
      rw [hz]; linarith
  · constructor
    · intro j hj
      have : (j.1 : ℝ) + 1 ≤ i.1 := by exact_mod_cast (by simpa using hj : j.1 < i.1)
      rw [hz]; linarith
    · intro j hj
      have : (i.1 : ℝ) ≤ j.1 := by exact_mod_cast (by simpa using hj : i.1 ≤ j.1)
      rw [hz]; linarith

/-- The clockwise large circles are conjugate to the loop through the first and the last strip. -/
theorem large_circle (hu : u ∈ cut k 1) (hv : v ∈ cut k (-1))
    (he : ∀ j, Cross (cut k 1) (cut k (-1)) (strip k) j (e j)) {ρ : ℝ} (h0 : 0 < ρ) (h1 : (k : ℝ) < ρ) :
    ∃ (x : Pl k) (δ : Path x x) (A : Path.Homotopic.Quotient u x),
      (∀ t : I, (δ t).1 = ρ * Complex.I * exp (-(2 * Real.pi * Complex.I * (t : ℝ)))) ∧
      (A.trans (mk δ)).trans A.symm = (e 0).trans (e (Fin.last k)).symm := by
  have key := circle hu hv he (c := 0) (τ := -1) h0 (.inr rfl) (a := 0) (b := Fin.last k)
    (fun j θ h hc => ?_) (fun z hz => ?_) fun z hz => ?_
  · simpa using key
  · have s := Real.sin_sq_add_cos_sq θ
    rw [hc] at s
    have j1 : (j.1 : ℝ) < k := by exact_mod_cast j.2
    have j0 : (0 : ℝ) ≤ j.1 := by positivity
    have : (j.1 : ℝ) = ρ * Real.sin θ := by linarith
    have h2 : (j.1 : ℝ) ^ 2 = ρ ^ 2 := by rw [this]; linear_combination ρ ^ 2 * s
    nlinarith
  · refine ⟨fun j hj => absurd hj (by simp), fun j _ => ?_⟩
    have : (0 : ℝ) ≤ j.1 := by positivity
    rw [hz]; linarith
  · refine ⟨fun j _ => ?_, fun j hj => absurd j.2 (not_lt.mpr (by simpa using hj))⟩
    have : (j.1 : ℝ) < k := by exact_mod_cast j.2
    rw [hz]; linarith

end
end Arche.Lessons.RiemannSurfaces.MonodromyLoops
