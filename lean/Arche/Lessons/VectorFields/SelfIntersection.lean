import Arche.Lessons.VectorFields.RotationSum
import Arche.Lessons.VectorFields.ZeroIndex
import Arche.Lessons.Curves.RotationIndex

/-! The rotation index of a closed curve with transversal double points
(`top.intersections.self-intersection.proof`). -/

open Set Complex Filter
open scoped Real Topology ComplexConjugate
noncomputable section
namespace Arche.Lessons.VectorFields.SelfIntersection
open Rotation RotationSum ZeroIndex
open Arche.Lessons.Curves.RotationIndex (chord chordCont diagonal corner oriented)

/-- The determinant of the matrix with the columns `u`, `v`. -/
def cross (u v : ℂ) : ℝ := u.re * v.im - u.im * v.re

/-- The pairs `0 ≤ s < t < L` with `γ s = γ t`. -/
def doublePoints (γ : ℝ → ℂ) (L : ℝ) : Set (ℝ × ℝ) :=
  {p | 0 ≤ p.1 ∧ p.1 < p.2 ∧ p.2 < L ∧ γ p.1 = γ p.2}

lemma cross_ne {u v : ℂ} (h : LinearIndependent ℝ ![u, v]) : cross u v ≠ 0 := by
  intro e
  have H := LinearIndependent.pair_iff.mp h
  unfold cross at e
  have h1 := H v.im (-u.im) (by apply Complex.ext <;> simp <;> linarith)
  have h2 := H v.re (-u.re) (by apply Complex.ext <;> simp <;> linarith)
  have : v = 0 := Complex.ext h2.1 h1.1
  have := H 0 1 (by simp [this])
  norm_num at this

lemma cross_im (u v : ℂ) : cross u v = (conj u * v).im := by simp [cross]; ring

variable {L : ℝ} {γ T : ℝ → ℂ}

/-- The chord on the square: the function `g ∘ Φ` of the proof, up to the factor `L`. -/
def G (T : ℝ → ℂ) (L : ℝ) (z : ℂ) : ℂ := chord T L (z.re * z.im * L, z.im * L)

/-- The difference `γ(t) - γ(s)` on the square. -/
def D (γ : ℝ → ℂ) (L : ℝ) (z : ℂ) : ℂ := γ (z.im * L) - γ (z.re * z.im * L)

lemma triangle_map (hL : 0 < L) {z : ℂ} (hz : z ∈ Core 0 1 0 1) :
    0 < z.re * z.im * L ∧ z.re * z.im * L < z.im * L ∧ z.im * L < L := by
  obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hz
  exact ⟨by positivity, mul_lt_mul_of_pos_right (mul_lt_of_lt_one_left h3 h2) hL,
    mul_lt_of_lt_one_left hL h4⟩

/-- *Step 2.* The base point is not a double point: the curve would touch its tangent there. -/
lemma base_simple (d : ∀ t, HasDerivAt γ (T t) t)
    (side : ∀ t, 0 ≤ cross (T 0) (γ t - γ 0))
    (trans : ∀ s t, 0 ≤ s → s < t → t < L → γ s = γ t → cross (T s) (T t) ≠ 0)
    {t : ℝ} (h : 0 < t) (k : t < L) : γ t ≠ γ 0 := by
  intro e
  refine trans 0 t le_rfl h k e.symm ?_
  have H : HasDerivAt (fun x => cross (T 0) (γ x - γ 0)) (cross (T 0) (T t)) t := by
    have h1 := Complex.reCLM.hasFDerivAt.comp_hasDerivAt t ((d t).sub_const (γ 0))
    have h2 := Complex.imCLM.hasFDerivAt.comp_hasDerivAt t ((d t).sub_const (γ 0))
    exact (h2.const_mul (T 0).re).sub (h1.const_mul (T 0).im)
  have min : IsLocalMin (fun x => cross (T 0) (γ x - γ 0)) t :=
    Eventually.of_forall fun x => by
      have := side x
      simpa [e, cross] using this
  exact min.hasDerivAt_eq_zero H

/-- *Step 2.* The derivative of `D` at a point of the square and the sign of its determinant. -/
lemma derivative (d : ∀ t, HasDerivAt γ (T t) t) (z : ℂ) :
    ∃ A : ℂ →L[ℝ] ℂ, HasFDerivAt (D γ L) A z ∧
      A.det = z.im * L ^ 2 * cross (T (z.im * L)) (T (z.re * z.im * L)) := by
  have f1 : HasFDerivAt (fun w : ℂ => w.im * L) (L • Complex.imCLM) z := by
    simpa using Complex.imCLM.hasFDerivAt.mul_const (x := z) L
  have f2 : HasFDerivAt (fun w : ℂ => w.re * w.im * L)
      (L • (z.re • Complex.imCLM + z.im • Complex.reCLM)) z := by
    simpa using (Complex.reCLM.hasFDerivAt.mul Complex.imCLM.hasFDerivAt).mul_const (x := z) L
  refine ⟨_, ((d _).hasFDerivAt.comp z f1).sub ((d _).hasFDerivAt.comp z f2), ?_⟩
  rw [det_eq]
  simp [cross]
  ring

/-- *Step 3.* A path that begins at a positive and ends at a negative real number and stays in the
upper half plane makes half a turn. -/
lemma half_turn {c : ℝ → ℂ} (cc : ContinuousOn c (Icc 0 1)) (nc : ∀ t ∈ Icc (0:ℝ) 1, c t ≠ 0)
    (up : ∀ t ∈ Icc (0:ℝ) 1, 0 ≤ (c t).im) {x : ℝ} (hx : 0 < x) :
    (c 0 = x → c 1 = -x → rot c 0 1 = 1 / 2) ∧ (c 0 = -x → c 1 = x → rot c 0 1 = -(1 / 2)) := by
  have p : arg (x : ℂ) = 0 := Complex.arg_ofReal_of_nonneg hx.le
  have n : arg (-(x : ℂ)) = π := by
    rw [← ofReal_neg]; exact Complex.arg_ofReal_of_neg (by linarith)
  constructor <;> intro h k <;> rw [rot_upper zero_le_one cc nc up, h, k, p, n] <;> field_simp <;>
    ring

section
variable (hL : 0 < L) (cT : Continuous T) (d : ∀ t, HasDerivAt γ (T t) t)
  (per : Function.Periodic γ L) (nz : ∀ t, T t ≠ 0)
  (side : ∀ t, 0 ≤ cross (T 0) (γ t - γ 0))
  (trans : ∀ s t, 0 ≤ s → s < t → t < L → γ s = γ t → cross (T s) (T t) ≠ 0)
include hL cT d per

omit hL cT in
lemma periodic_tangent : T L = T 0 := by
  have h : HasDerivAt γ (T L) 0 := by
    have := HasDerivAt.comp_add_const (f := γ) 0 L (by rw [zero_add]; exact d L)
    exact this.congr_of_eventuallyEq (Eventually.of_forall fun t => (per t).symm)
  exact h.unique (d 0)

omit hL cT in
/-- The first side of the triangle in the statement, seen from the base point. -/
lemma chord_start {t : ℝ} (cT : Continuous T) (h : 0 < t) (k : t < L) :
    ∃ r : ℝ, 0 < r ∧ chord T L (0, t) = r • (γ t - γ 0) :=
  oriented cT d per h (by linarith)

omit hL cT in
lemma chord_end {s : ℝ} (cT : Continuous T) (h : 0 < s) (k : s < L) :
    ∃ r : ℝ, 0 < r ∧ chord T L (s, L) = r • (γ 0 - γ s) := by
  obtain ⟨r, hr, e⟩ := oriented cT d per k (by linarith)
  have p := per 0
  rw [zero_add] at p
  exact ⟨r, hr, by rw [e, p]⟩

include nz side trans

lemma start_side {t : ℝ} (ht : t ∈ Icc 0 L) :
    chord T L (0, t) ≠ 0 ∧ 0 ≤ cross (T 0) (chord T L (0, t)) := by
  rcases ht.1.eq_or_lt with rfl | h
  · rw [diagonal hL cT d per]; exact ⟨nz 0, by simp [cross, mul_comm]⟩
  rcases ht.2.eq_or_lt with rfl | k
  · rw [corner hL cT d per, periodic_tangent d per]
    exact ⟨neg_ne_zero.mpr (nz 0), by simp [cross, mul_comm]⟩
  obtain ⟨r, hr, e⟩ := chord_start d per cT h k
  rw [e]
  refine ⟨smul_ne_zero hr.ne' (sub_ne_zero.mpr (base_simple d side trans h k)), ?_⟩
  have := mul_nonneg hr.le (side t)
  have e : cross (T 0) (r • (γ t - γ 0)) = r * cross (T 0) (γ t - γ 0) := by simp [cross]; ring
  rw [e]; exact this

lemma end_side {s : ℝ} (hs : s ∈ Icc 0 L) :
    chord T L (s, L) ≠ 0 ∧ cross (T 0) (chord T L (s, L)) ≤ 0 := by
  rcases hs.1.eq_or_lt with rfl | h
  · rw [corner hL cT d per, periodic_tangent d per]
    exact ⟨neg_ne_zero.mpr (nz 0), by simp [cross, mul_comm]⟩
  rcases hs.2.eq_or_lt with rfl | k
  · rw [diagonal hL cT d per, periodic_tangent d per]; exact ⟨nz 0, by simp [cross, mul_comm]⟩
  obtain ⟨r, hr, e⟩ := chord_end d per cT h k
  rw [e]
  refine ⟨smul_ne_zero hr.ne' (sub_ne_zero.mpr (base_simple d side trans h k).symm), ?_⟩
  have := mul_nonneg hr.le (side s)
  have e : cross (T 0) (r • (γ 0 - γ s)) = -(r * cross (T 0) (γ s - γ 0)) := by simp [cross]; ring
  rw [e]; linarith

/-- *Step 2.* No zero lies on the border. -/
lemma border_ne {z : ℂ} (hz : z ∈ Box 0 1 0 1) (out : z ∉ Core 0 1 0 1) : G T L z ≠ 0 := by
  obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hz
  unfold G
  rcases h3.eq_or_lt with e | h3
  · rw [← e]; simp only [mul_zero, zero_mul]; rw [diagonal hL cT d per]; exact nz 0
  rcases h2.eq_or_lt with e | h2
  · rw [e]; simp only [one_mul]; rw [diagonal hL cT d per]; exact nz _
  rcases h1.eq_or_lt with e | h1
  · rw [← e]; simp only [zero_mul]
    exact (start_side hL cT d per nz side trans
      ⟨by positivity, mul_le_of_le_one_left hL.le h4⟩).1
  rcases h4.eq_or_lt with e | h4
  · rw [e]; simp only [mul_one, one_mul]
    exact (end_side hL cT d per nz side trans
      ⟨by positivity, mul_le_of_le_one_left hL.le h2.le⟩).1
  exact absurd ⟨⟨h1, h2⟩, h3, h4⟩ out

/-- *Step 3.* The rotation of the chord along the border of the square is `m - 1`. -/
lemma border_rotation : rot (fun t => G T L (frame 0 1 0 1 t)) 0 4 = rot T 0 L - 1 := by
  have cG : Continuous (G T L) := (chordCont cT L).comp (by fun_prop)
  have cc := chordCont cT L
  have hTL := periodic_tangent d per
  rw [frame_sides zero_le_one zero_le_one cG.continuousOn
    (fun z hz h => border_ne hL cT d per nz side trans hz h), sides]
  have s1 : seg (G T L) ⟨0, 0⟩ ⟨1, 0⟩ = 0 := by
    refine (rot_congr (d := fun _ => T 0) fun t _ => ?_).trans (rot_const zero_le_one (nz 0))
    have := diagonal hL cT d per 0
    simpa [G] using this
  have s2 : seg (G T L) ⟨1, 0⟩ ⟨1, 1⟩ = rot T 0 L := by
    rw [← rot_comp (φ := fun t => t * L) hL.le zero_le_one cT.continuousOn (fun t _ => nz t)
      (by fun_prop) (fun t ht => ⟨mul_nonneg ht.1 hL.le, mul_le_of_le_one_left hL.le ht.2⟩)
      (by ring) (by ring)]
    refine rot_congr fun t _ => ?_
    have := diagonal hL cT d per (t * L)
    simpa [G] using this
  have pos : 0 < ‖T 0‖ ^ 2 := pow_pos (norm_pos_iff.mpr (nz 0)) 2
  have sq : conj (T 0) * T 0 = ((‖T 0‖ ^ 2 : ℝ) : ℂ) := by
    rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  have c0 : conj (T 0) ≠ 0 := (map_ne_zero _).mpr (nz 0)
  have icc {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) : (1 - t) * L ∈ Icc 0 L :=
    ⟨mul_nonneg (sub_nonneg.mpr ht.2) hL.le,
      mul_le_of_le_one_left hL.le (by linarith [ht.1])⟩
  have s3 : seg (G T L) ⟨1, 1⟩ ⟨0, 1⟩ = -(1 / 2) := by
    have e : seg (G T L) ⟨1, 1⟩ ⟨0, 1⟩ = rot (fun t => chord T L ((1 - t) * L, L)) 0 1 :=
      rot_congr fun t _ => by simp [G]; ring_nf
    have c1 : Continuous fun t : ℝ => chord T L ((1 - t) * L, L) := cc.comp (by fun_prop)
    have c2 : Continuous fun t : ℝ => conj (T 0) * chord T L ((1 - t) * L, L) :=
      continuous_const.mul c1
    have n1 (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) := end_side hL cT d per nz side trans (icc ht)
    have n2 (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) :
        conj (T 0) * chord T L ((1 - t) * L, L) ≠ 0 := mul_ne_zero c0 (n1 t ht).1
    rw [e, ← rot_const_mul zero_le_one c0 c1.continuousOn (fun t ht => (n1 t ht).1),
      ← neg_neg (rot _ 0 1), ← rot_conj zero_le_one c2.continuousOn n2,
      (half_turn (c := fun t : ℝ => conj (conj (T 0) * chord T L ((1 - t) * L, L)))
        (Complex.continuous_conj.comp c2).continuousOn
        (fun t ht => (map_ne_zero _).mpr (n2 t ht)) (fun t ht => by
          have := (n1 t ht).2
          rw [cross_im] at this
          rw [conj_im]; linarith) pos).1 ?_ ?_]
    · simp only [sub_zero, one_mul]; rw [diagonal hL cT d per, hTL, sq, conj_ofReal]
    · simp only [sub_self, zero_mul]
      rw [corner hL cT d per, hTL, mul_neg, sq, map_neg, conj_ofReal]
  have s4 : seg (G T L) ⟨0, 1⟩ ⟨0, 0⟩ = -(1 / 2) := by
    have e : seg (G T L) ⟨0, 1⟩ ⟨0, 0⟩ = rot (fun t => chord T L (0, (1 - t) * L)) 0 1 :=
      rot_congr fun t _ => by simp [G]; ring_nf
    have c1 : Continuous fun t : ℝ => chord T L (0, (1 - t) * L) := cc.comp (by fun_prop)
    have c2 : Continuous fun t : ℝ => conj (T 0) * chord T L (0, (1 - t) * L) :=
      continuous_const.mul c1
    have n1 (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) := start_side hL cT d per nz side trans (icc ht)
    rw [e, ← rot_const_mul zero_le_one c0 c1.continuousOn (fun t ht => (n1 t ht).1),
      (half_turn c2.continuousOn (fun t ht => mul_ne_zero c0 (n1 t ht).1)
        (fun t ht => by rw [← cross_im]; exact (n1 t ht).2) pos).2 ?_ ?_]
    · simp only [sub_zero, one_mul]; rw [corner hL cT d per, hTL, mul_neg, sq]
    · simp only [sub_self, zero_mul]; rw [diagonal hL cT d per, sq]
  rw [s1, s2, s3, s4]; ring

/-- *Steps 2 and 3.* The formula for a curve on the left of its tangent at the base point. -/
theorem left_formula : ∃ h : (doublePoints γ L).Finite,
    rot T 0 L = 1 + ∑ p ∈ h.toFinset, ((SignType.sign (cross (T p.2) (T p.1)) : ℤ) : ℝ) := by
  have cG : Continuous (G T L) := (chordCont cT L).comp (by fun_prop)
  have cγ : Continuous γ := continuous_iff_continuousAt.mpr fun t => (d t).continuousAt
  have cD : Continuous (D γ L) := by unfold D; fun_prop
  -- in the interior the chord is a positive multiple of `D`
  have mult : ∀ z ∈ Core 0 1 0 1, ∃ r : ℝ, 0 < r ∧ G T L z = r * D γ L z := fun z hz => by
    obtain ⟨h1, h2, h3⟩ := triangle_map hL hz
    obtain ⟨r, hr, e⟩ := oriented cT d per h2 (by linarith)
    exact ⟨r, hr, by rw [G, e, real_smul]; rfl⟩
  have core {z : ℂ} (hz : z ∈ Box 0 1 0 1) (e : G T L z = 0) : z ∈ Core 0 1 0 1 := by
    by_contra h; exact border_ne hL cT d per nz side trans hz h e
  have zeroD {z : ℂ} (hz : z ∈ Core 0 1 0 1) : G T L z = 0 ↔ D γ L z = 0 := by
    obtain ⟨r, hr, e⟩ := mult z hz
    rw [e, mul_eq_zero, or_iff_right (by exact_mod_cast hr.ne')]
  choose! r hr hrG using mult
  -- the derivative at a zero
  have der : ∀ z ∈ Box 0 1 0 1, G T L z = 0 → ∃ A : ℂ →L[ℝ] ℂ, HasFDerivAt (D γ L) A z ∧
      A.det ≠ 0 ∧ sgn A = SignType.sign (cross (T (z.im * L)) (T (z.re * z.im * L))) := by
    intro z hz e
    have iz := core hz e
    obtain ⟨h1, h2, h3⟩ := triangle_map hL iz
    obtain ⟨A, hA, det⟩ := derivative (L := L) d z
    have eq : γ (z.re * z.im * L) = γ (z.im * L) := (sub_eq_zero.mp ((zeroD iz).mp e)).symm
    have t := trans _ _ h1.le h2 h3 eq
    have t' : cross (T (z.im * L)) (T (z.re * z.im * L)) ≠ 0 := fun h => t (by
      unfold cross at h ⊢; linarith)
    have pos : 0 < z.im * L ^ 2 := mul_pos iz.2.1 (by positivity)
    refine ⟨A, hA, by rw [det]; exact mul_ne_zero pos.ne' t', ?_⟩
    rw [sgn, det, sign_mul, sign_pos pos, one_mul]
  have K : IsCompact (Box 0 1 0 1) := by
    have : Box 0 1 0 1 = (Icc 0 1) ×ℂ (Icc 0 1) := by ext z; simp [Box, mem_reProdIm]
    rw [this]; exact isCompact_Icc.reProdIm isCompact_Icc
  have fin := finite_zeros K cG.continuousOn fun z hz e => by
    obtain ⟨A, hA, det, _⟩ := der z hz e
    filter_upwards [isolated hA det, mem_nhdsWithin_of_mem_nhds
      (isOpen_inner.mem_nhds (core hz e))] with x hx cx h
    exact hx ((zeroD cx).mp h)
  let N (z : ℂ) : ℝ := ((SignType.sign (cross (T (z.im * L)) (T (z.re * z.im * L))) : ℤ) : ℝ)
  have near : ∀ z ∈ fin.toFinset, ∀ᶠ ρ in 𝓝[>] (0:ℝ), circ (G T L) z ρ = N z := by
    intro z hz
    obtain ⟨hz, e⟩ := fin.mem_toFinset.mp hz
    obtain ⟨A, hA, det, sg⟩ := der z hz e
    have Dz := (zeroD (core hz e)).mp e
    obtain ⟨R, hR, ball⟩ := Metric.isOpen_iff.mp isOpen_inner z (core hz e)
    filter_upwards [circ_deriv hA det (Eventually.of_forall fun x => cD.continuousAt),
      Ioo_mem_nhdsGT hR] with ρ h hρ
    rw [Dz] at h
    simp only [sub_zero] at h
    have inside (t : ℝ) : z + ρ * exp (t * I) ∈ Core 0 1 0 1 :=
      ball (by rw [Metric.mem_ball, circle_dist hρ.1]; exact hρ.2)
    have := rot_pos (a := 0) (b := 2 * π) (c := fun t : ℝ => D γ L (z + ρ * exp (t * I)))
      (d := fun t : ℝ => G T L (z + ρ * exp (t * I))) (by positivity)
      (cD.comp (by fun_prop)).continuousOn (fun t _ => h.1 t) (fun t _ => hr _ (inside t))
      (fun t _ => hrG _ (inside t))
    rw [circ, this]
    refine h.2.trans ?_
    rw [sg]
  have S := sum_index N _ zero_lt_one zero_lt_one cG.continuousOn fin.toFinset le_rfl
    (fun z => fin.mem_toFinset) (fun z hz => core (fin.mem_toFinset.mp hz).1
      (fin.mem_toFinset.mp hz).2) near
  rw [border_rotation hL cT d per nz side trans] at S
  -- zeros of the chord on the square and double points
  let Φ (z : ℂ) : ℝ × ℝ := (z.re * z.im * L, z.im * L)
  have into : MapsTo Φ {z | z ∈ Box 0 1 0 1 ∧ G T L z = 0} (doublePoints γ L) := by
    rintro z ⟨hz, e⟩
    obtain ⟨h1, h2, h3⟩ := triangle_map hL (core hz e)
    exact ⟨h1.le, h2, h3, (sub_eq_zero.mp ((zeroD (core hz e)).mp e)).symm⟩
  have onto : SurjOn Φ {z | z ∈ Box 0 1 0 1 ∧ G T L z = 0} (doublePoints γ L) := by
    rintro ⟨s, t⟩ ⟨h1, h2, h3, h4⟩
    dsimp only at h1 h2 h3 h4
    have ht : 0 < t := h1.trans_lt h2
    have hs : 0 < s := lt_of_le_of_ne h1 fun e => base_simple d side trans ht h3 (by
      rw [← h4, e])
    have e2 : t / L * L = t := div_mul_cancel₀ _ hL.ne'
    have e1 : s / t * (t / L) * L = s := by field_simp
    have cz : (⟨s / t, t / L⟩ : ℂ) ∈ Core 0 1 0 1 :=
      ⟨⟨div_pos hs ht, (div_lt_one ht).mpr h2⟩, div_pos ht hL, (div_lt_one hL).mpr h3⟩
    refine ⟨⟨s / t, t / L⟩, ⟨inner_box cz, (zeroD cz).mpr ?_⟩, Prod.ext e1 e2⟩
    unfold D
    dsimp only
    rw [e1, e2, h4, sub_self]
  have inj : InjOn Φ {z | z ∈ Box 0 1 0 1 ∧ G T L z = 0} := by
    rintro z ⟨hz, e⟩ w ⟨hw, _⟩ h
    have h1 := congrArg Prod.fst h
    have h2 := mul_right_cancel₀ hL.ne' (congrArg Prod.snd h)
    have h1 := mul_right_cancel₀ hL.ne' h1
    rw [h2] at h1
    refine Complex.ext (mul_right_cancel₀ ?_ h1) h2
    rw [← h2]; exact (core hz e).2.1.ne'
  have F : (doublePoints γ L).Finite := (fin.image Φ).subset onto
  refine ⟨F, ?_⟩
  have bij : ∑ z ∈ fin.toFinset, N z
      = ∑ p ∈ F.toFinset, ((SignType.sign (cross (T p.2) (T p.1)) : ℤ) : ℝ) :=
    Finset.sum_nbij Φ (fun z hz => F.mem_toFinset.mpr (into (fin.mem_toFinset.mp hz)))
      (by rw [fin.coe_toFinset]; exact inj)
      (by rw [fin.coe_toFinset, F.coe_toFinset]; exact onto) (fun z _ => rfl)
  linarith
end

/-- top.intersections.self-intersection.proof. The rotation index is an integer. If the double
points are transversal and the curve lies on the left of its tangent at `γ(0)`, there are finitely
many double points and the rotation index is `1` plus the sum of their signs; on the right it is
`-1` plus this sum. A starting point with one of these properties exists: each point where the
second coordinate is smallest. -/
theorem selfIntersection {L : ℝ} (hL : 0 < L) {γ : ℝ → ℂ} (cγ : ContDiff ℝ 1 γ)
    (per : Function.Periodic γ L) (nz : ∀ t, deriv γ t ≠ 0) :
    (∃ m : ℤ, rot (deriv γ) 0 L = m) ∧
    ((∀ s t, 0 ≤ s → s < t → t < L → γ s = γ t → LinearIndependent ℝ ![deriv γ s, deriv γ t]) →
      ((∀ t, 0 ≤ cross (deriv γ 0) (γ t - γ 0)) → ∃ h : (doublePoints γ L).Finite,
        rot (deriv γ) 0 L = 1 + ∑ p ∈ h.toFinset,
          ((SignType.sign (cross (deriv γ p.2) (deriv γ p.1)) : ℤ) : ℝ)) ∧
      ((∀ t, cross (deriv γ 0) (γ t - γ 0) ≤ 0) → ∃ h : (doublePoints γ L).Finite,
        rot (deriv γ) 0 L = -1 + ∑ p ∈ h.toFinset,
          ((SignType.sign (cross (deriv γ p.2) (deriv γ p.1)) : ℤ) : ℝ))) ∧
    (∃ t₀ ∈ Ico 0 L, ∀ t, (γ t₀).im ≤ (γ t).im) ∧
    ∀ t₀, (∀ t, (γ t₀).im ≤ (γ t).im) →
      (∀ t, 0 ≤ cross (deriv γ t₀) (γ t - γ t₀)) ∨ ∀ t, cross (deriv γ t₀) (γ t - γ t₀) ≤ 0 := by
  have d (t : ℝ) : HasDerivAt γ (deriv γ t) t := (cγ.differentiable (by norm_num) t).hasDerivAt
  have cT : Continuous (deriv γ) := cγ.continuous_deriv (by norm_num)
  refine ⟨rot_int hL.le cT.continuousOn (fun t _ => nz t) (periodic_tangent d per).symm,
    fun ind => ?_, ?_, fun t₀ low => ?_⟩
  · have trans (s t : ℝ) (h1 : 0 ≤ s) (h2 : s < t) (h3 : t < L) (h4 : γ s = γ t) :=
      cross_ne (ind s t h1 h2 h3 h4)
    refine ⟨fun side => left_formula hL cT d per nz side trans, fun side => ?_⟩
    -- *Step 4.* the reflected curve
    have cc (u v : ℂ) : cross (conj u) (conj v) = -cross u v := by simp [cross]; ring
    obtain ⟨h, e⟩ := left_formula (γ := fun t => conj (γ t)) (T := fun t => conj (deriv γ t)) hL
      (Complex.continuous_conj.comp cT)
      (fun t => Complex.conjCLE.hasFDerivAt.comp_hasDerivAt t (d t))
      (fun t => congrArg _ (per t)) (fun t => (map_ne_zero _).mpr (nz t))
      (fun t => by rw [← map_sub, cc]; linarith [side t])
      (fun s t h1 h2 h3 h4 => by
        rw [cc]; exact neg_ne_zero.mpr (trans s t h1 h2 h3 ((starRingEnd ℂ).injective h4)))
    have same : doublePoints (fun t => conj (γ t)) L = doublePoints γ L := by
      ext p
      simp only [doublePoints, mem_ofPred_eq, (starRingEnd ℂ).injective.eq_iff]
    rw [rot_conj hL.le cT.continuousOn (fun t _ => nz t)] at e
    refine ⟨same ▸ h, ?_⟩
    have fs : h.toFinset = (same ▸ h : (doublePoints γ L).Finite).toFinset := by
      ext p; simp only [Set.Finite.mem_toFinset, same]
    rw [fs] at e
    simp only [cc, Left.sign_neg] at e
    push_cast at e ⊢
    rw [Finset.sum_neg_distrib] at e
    linarith
  · obtain ⟨m, hm, low⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr hL.le)
      (Complex.continuous_im.comp cγ.continuous).continuousOn
    obtain ⟨x, hx, ex⟩ := per.exists_mem_Ico₀ hL m
    refine ⟨x, hx, fun t => ?_⟩
    obtain ⟨y, hy, ey⟩ := per.exists_mem_Ico₀ hL t
    rw [← ex, ey]
    exact low (Ico_subset_Icc_self hy)
  · have flat : (deriv γ t₀).im = 0 :=
      (show IsLocalMin (fun t => (γ t).im) t₀ from Eventually.of_forall low).hasDerivAt_eq_zero
        (Complex.imCLM.hasFDerivAt.comp_hasDerivAt t₀ (d t₀))
    simp only [cross, flat, zero_mul, sub_zero, sub_im]
    rcases le_total 0 (deriv γ t₀).re with h | h
    · exact .inl fun t => mul_nonneg h (sub_nonneg.mpr (low t))
    · exact .inr fun t => mul_nonpos_of_nonpos_of_nonneg h (sub_nonneg.mpr (low t))

end Arche.Lessons.VectorFields.SelfIntersection
