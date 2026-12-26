import Arche.Lessons.Next.N10Circles.OneCentre
import Arche.Lessons.CircleInversion.Steiner

/-! geo.circles.eg-four-beads: a ring of four circles between two circles. -/

noncomputable section
namespace Arche.Lessons.Next.N10Circles.FourBeads

open Complex OnePoint MirrorPairs
open Arche.Lessons.CircleInversion.Shared Arche.Lessons.CircleInversion.Touching
open Arche.Lessons.CircleInversion.Steiner

/-- The two circles. -/
def K : Circ := (0, 6)
def L : Circ := (1, 1)

/-- The four beads. -/
def bead : Fin 4 → Circ :=
  ![(4, 2), (6 / 5 + (12 * √2 / 5 : ℝ) * I, 12 / 5), (-3, 3),
    (6 / 5 - (12 * √2 / 5 : ℝ) * I, 12 / 5)]

lemma s2 : √2 * √2 = 2 := Real.mul_self_sqrt (by norm_num)
lemma s0 : 0 < √2 := Real.sqrt_pos.mpr (by norm_num)

/-! ### The touching -/

lemma norm_of {x y v : ℝ} (hv : 0 ≤ v) (h : x ^ 2 + y ^ 2 = v ^ 2) :
    ‖((x : ℂ) + (y : ℂ) * I)‖ = v := by
  rw [← pow_left_inj₀ (norm_nonneg _) hv two_ne_zero, ← normSq_eq_norm_sq, normSq_add_mul_I]
  exact h

/-- The distances of the second and the fourth centre from the other points: `e` is the sign. -/
lemma far {e : ℝ} (he : e ^ 2 = 1) (c v : ℝ) (hv : 0 ≤ v)
    (h : (6 / 5 - c) ^ 2 + 288 / 25 = v ^ 2) :
    ‖(6 / 5 + e * (12 * √2 / 5 : ℝ) * I - c : ℂ)‖ = v := by
  rw [show (6 / 5 + e * (12 * √2 / 5 : ℝ) * I - c : ℂ) =
    ((6 / 5 - c : ℝ) : ℂ) + ((e * (12 * √2 / 5) : ℝ) : ℂ) * I by push_cast; ring]
  refine norm_of hv ?_
  rw [← h]; linear_combination (12 * √2 / 5) ^ 2 * he + 144 / 25 * s2

/-- The numbers of the example. -/
lemma numbers {e : ℝ} (he : e ^ 2 = 1) :
    ‖(6 / 5 + e * (12 * √2 / 5 : ℝ) * I : ℂ)‖ = 18 / 5 ∧
    ‖(6 / 5 + e * (12 * √2 / 5 : ℝ) * I - 1 : ℂ)‖ = 17 / 5 ∧
    ‖(6 / 5 + e * (12 * √2 / 5 : ℝ) * I - 4 : ℂ)‖ = 22 / 5 ∧
    ‖(6 / 5 + e * (12 * √2 / 5 : ℝ) * I - (-3) : ℂ)‖ = 27 / 5 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · have := far he 0 (18 / 5) (by norm_num) (by norm_num); simpa using this
  · have := far he 1 (17 / 5) (by norm_num) (by norm_num); simpa using this
  · have := far he 4 (22 / 5) (by norm_num) (by norm_num); rwa [ofReal_ofNat] at this
  · have := far he (-3) (27 / 5) (by norm_num) (by norm_num)
    rwa [ofReal_neg, ofReal_ofNat] at this

lemma up : (6 / 5 + (12 * √2 / 5 : ℝ) * I : ℂ) =
    6 / 5 + ((1 : ℝ) : ℂ) * (12 * √2 / 5 : ℝ) * I := by push_cast; ring
lemma down : (6 / 5 - (12 * √2 / 5 : ℝ) * I : ℂ) =
    6 / 5 + ((-1 : ℝ) : ℂ) * (12 * √2 / 5 : ℝ) * I := by push_cast; ring

/-- The four circles touch `K` from inside and `L` from outside. -/
lemma isBead (i : Fin 4) : Bead K L (bead i) := by
  obtain ⟨a1, a2, -⟩ := numbers (e := 1) (by norm_num)
  obtain ⟨b1, b2, -⟩ := numbers (e := -1) (by norm_num)
  rw [← up] at a1 a2
  rw [← down] at b1 b2
  rw [bead_iff_dist (by norm_num [K]) (by norm_num [L])]
  fin_cases i
  · simp only [bead, K, L]; norm_num
  · change 0 < (12 / 5 : ℝ) ∧ (12 / 5 : ℝ) < 6 ∧ ‖(6 / 5 + (12 * √2 / 5 : ℝ) * I : ℂ) - 0‖ =
      6 - 12 / 5 ∧ ‖(6 / 5 + (12 * √2 / 5 : ℝ) * I : ℂ) - 1‖ = 12 / 5 + 1
    rw [sub_zero, a1, a2]; norm_num
  · change 0 < (3 : ℝ) ∧ (3 : ℝ) < 6 ∧ ‖(-3 : ℂ) - 0‖ = 6 - 3 ∧ ‖(-3 : ℂ) - 1‖ = 3 + 1
    norm_num
  · change 0 < (12 / 5 : ℝ) ∧ (12 / 5 : ℝ) < 6 ∧ ‖(6 / 5 - (12 * √2 / 5 : ℝ) * I : ℂ) - 0‖ =
      6 - 12 / 5 ∧ ‖(6 / 5 - (12 * √2 / 5 : ℝ) * I : ℂ) - 1‖ = 12 / 5 + 1
    rw [sub_zero, b1, b2]; norm_num

/-- Each touches the next one, the last one the first. -/
lemma isRing (i : Fin 4) : Neighbours K L (bead i) (bead (i + 1)) := by
  obtain ⟨-, -, a3, a4⟩ := numbers (e := 1) (by norm_num)
  obtain ⟨-, -, b3, b4⟩ := numbers (e := -1) (by norm_num)
  rw [← up] at a3 a4
  rw [← down] at b3 b4
  refine ⟨isBead i, isBead (i + 1), (outside_iff _ _ (isBead i).1 (isBead (i + 1)).1).mpr ?_⟩
  fin_cases i
  · change ‖(4 : ℂ) - (6 / 5 + (12 * √2 / 5 : ℝ) * I)‖ = 2 + 12 / 5
    rw [norm_sub_rev, a3]; norm_num
  · change ‖(6 / 5 + (12 * √2 / 5 : ℝ) * I : ℂ) - (-3)‖ = 12 / 5 + 3
    rw [a4]; norm_num
  · change ‖(-3 : ℂ) - (6 / 5 - (12 * √2 / 5 : ℝ) * I)‖ = 3 + 12 / 5
    rw [norm_sub_rev, b4]; norm_num
  · change ‖(6 / 5 - (12 * √2 / 5 : ℝ) * I : ℂ) - 4‖ = 12 / 5 + 2
    rw [b3]; norm_num

/-! ### One centre -/

/-- The centre of the inversion. -/
def z' : ℝ := 18 + 12 * √2

lemma solutions (x : ℝ) : x ^ 2 - 36 * x + 36 = 0 ↔ x = 18 - 12 * √2 ∨ x = 18 + 12 * √2 := by
  rw [show x ^ 2 - 36 * x + 36 = (x - (18 - 12 * √2)) * (x - (18 + 12 * √2)) by
    linear_combination 144 * s2, mul_eq_zero, sub_eq_zero, sub_eq_zero]

/-- The two solutions are the pair of geo.circles.one-centre. -/
lemma pair : mirror K.set ((18 - 12 * √2 : ℝ) : ℂ) = ((z' : ℝ) : ℂ) ∧
    mirror L.set ((18 - 12 * √2 : ℝ) : ℂ) = ((z' : ℝ) : ℂ) := by
  obtain ⟨z, w, ⟨h0, h1, -⟩, h2, -⟩ :=
    OneCentre.one_centre (δ := 1) (r := 1) (R := 6) one_pos one_pos (by norm_num)
  have eq (x : ℝ) : x = 18 - 12 * √2 ∨ x = 18 + 12 * √2 ↔ x = z ∨ x = w := by
    rw [← h1, ← solutions]; norm_num
  have a := (eq _).mp (Or.inl rfl)
  have b := (eq _).mp (Or.inr rfl)
  have p := s0
  have c := (eq z).mpr (Or.inl rfl)
  have d := (eq w).mpr (Or.inr rfl)
  have ez : z = 18 - 12 * √2 := by
    rcases c with c | c
    · exact c
    · rcases d with d | d <;> linarith
  have ew : w = 18 + 12 * √2 := by
    rcases d with d | d
    · linarith
    · exact d
  have := (h2 (z : ℂ) (w : ℂ)).mpr (Or.inl ⟨rfl, rfl⟩)
  rw [ez, ew, ofReal_one] at this
  exact this

/-- The image of a circle, with the inverse `J` of the power of `z'`. -/
lemma image {a : ℂ} {s ρ J : ℝ} (hρ : 0 < ρ) (hs : 0 < s) (hJ : 0 < J)
    (h : (‖a - z'‖ ^ 2 - s ^ 2) * J = 1) :
    inv z' ρ '' circle a s =
      circle (z' + ((ρ ^ 2 * J : ℝ) : ℂ) * (a - z')) (ρ ^ 2 * (s * J)) := by
  have hN : ‖a - z'‖ ^ 2 - s ^ 2 = 1 / J := eq_one_div_of_mul_eq_one_left h
  have hNp : 0 < ‖a - z'‖ ^ 2 - s ^ 2 := by rw [hN]; positivity
  rw [CircleInversion.Circles.circle_image _ _ hρ hs (by
    intro e; rw [← e, sub_self] at hNp; exact lt_irrefl _ hNp), abs_of_pos hNp, hN]
  have : (J : ℂ) ≠ 0 := ofReal_ne_zero.mpr hJ.ne'
  congr 1
  · push_cast; field_simp
  · field_simp

lemma power (x y s : ℝ) :
    ‖((x : ℂ) + (y : ℂ) * I) - z'‖ ^ 2 - s ^ 2 = (x - 18 - 12 * √2) ^ 2 + y ^ 2 - s ^ 2 := by
  rw [show ((x : ℂ) + (y : ℂ) * I) - z' = ((x - z' : ℝ) : ℂ) + (y : ℂ) * I by push_cast; ring,
    ← normSq_eq_norm_sq, normSq_add_mul_I, z']
  ring

/-- The common centre, the radius of the four images, and the distance of their centres from the
common centre, for the inversion with the radius `ρ`. -/
def mid (ρ : ℝ) : ℂ := ((z' - ρ ^ 2 * (√2 / 48) : ℝ) : ℂ)
def small (ρ : ℝ) : ℝ := ρ ^ 2 * ((10 - 7 * √2) / 48)
def arm (ρ : ℝ) : ℝ := ρ ^ 2 * ((10 * √2 - 14) / 48)

lemma bounds : 0 < 10 - 7 * √2 ∧ 0 < 10 * √2 - 14 ∧ 0 < 3 * √2 - 4 ∧ 0 < 17 * √2 - 24 := by
  have := s2
  have := s0
  refine ⟨?_, ?_, ?_, ?_⟩ <;> by_contra h <;> push Not at h <;> nlinarith

/-- The two circles get one centre. -/
lemma image_KL {ρ : ℝ} (hρ : 0 < ρ) :
    inv z' ρ '' K.set = circle (mid ρ) (ρ ^ 2 * ((3 * √2 - 4) / 48)) ∧
    inv z' ρ '' L.set = circle (mid ρ) (ρ ^ 2 * ((17 * √2 - 24) / 48)) := by
  obtain ⟨-, -, h1, h2⟩ := bounds
  constructor
  · have p := power 0 0 6
    simp only [ofReal_zero, zero_mul, add_zero] at p
    change inv z' ρ '' circle 0 6 = _
    rw [image (J := (3 * √2 - 4) / 288) hρ (by norm_num) (by positivity) (by
      rw [p]; linear_combination (3 * √2 / 2 + 5 / 2) * s2)]
    congr 1
    · rw [zero_sub, mid, ← ofReal_neg, ← ofReal_mul, ← ofReal_add]
      congr 1; rw [z']; linear_combination -ρ ^ 2 / 8 * s2
    · ring
  · have p := power 1 0 1
    simp only [ofReal_zero, zero_mul, add_zero, ofReal_one] at p
    change inv z' ρ '' circle 1 1 = _
    rw [image (J := (17 * √2 - 24) / 48) hρ one_pos (by positivity) (by
      rw [p]; linear_combination (51 * √2 + 72.5) * s2)]
    congr 1
    · rw [mid, ← ofReal_one, ← ofReal_sub, ← ofReal_mul, ← ofReal_add]
      congr 1; rw [z']; linear_combination -ρ ^ 2 * 17 / 4 * s2
    · ring

/-- The four beads become four equal circles, and their centres form a square around the common
centre. -/
lemma image_bead {ρ : ℝ} (hρ : 0 < ρ) (i : Fin 4) :
    inv z' ρ '' (bead i).set = circle (mid ρ + arm ρ * ![-1, I, 1, -I] i) (small ρ) := by
  obtain ⟨h1, -⟩ := bounds
  have side (e : ℝ) (he : e ^ 2 = 1) :
      inv z' ρ '' circle (6 / 5 + e * (12 * √2 / 5 : ℝ) * I) (12 / 5) =
        circle (mid ρ + arm ρ * (e * I)) (small ρ) := by
    have p := power (6 / 5) (e * (12 * √2 / 5)) (12 / 5)
    rw [show (((6 / 5 : ℝ) : ℂ) + ((e * (12 * √2 / 5) : ℝ) : ℂ) * I) =
      6 / 5 + e * (12 * √2 / 5 : ℝ) * I by push_cast; ring] at p
    rw [image (J := 5 * (10 - 7 * √2) / 576) hρ (by norm_num) (by positivity) (by
      rw [p]
      linear_combination (12 * √2 / 5) ^ 2 * (5 * (10 - 7 * √2) / 576) * he -
        (91 * √2 / 10 + 23 / 2) * s2)]
    congr 1
    · apply Complex.ext
      · simp [mid, arm, z', -ofReal_pow]; linear_combination 35 / 48 * ρ ^ 2 * s2
      · simp [mid, arm, z', -ofReal_pow]; linear_combination -(7 / 48 * ρ ^ 2 * e) * s2
    · rw [small]; ring
  fin_cases i
  · have p := power 4 0 2
    simp only [ofReal_zero, zero_mul, add_zero, ofReal_ofNat] at p
    change inv z' ρ '' circle 4 2 = circle (mid ρ + arm ρ * (-1)) (small ρ)
    rw [image (J := (10 - 7 * √2) / 96) hρ two_pos (by positivity) (by
      rw [p]; linear_combination -(21 * √2 / 2 + 19 / 2) * s2)]
    congr 1
    · rw [mid, arm, z', show (-1 : ℂ) = ((-1 : ℝ) : ℂ) by simp, ← ofReal_mul, ← ofReal_add,
        ← ofReal_ofNat, ← ofReal_sub, ← ofReal_mul, ← ofReal_add]
      congr 1; linear_combination 7 / 8 * ρ ^ 2 * s2
    · rw [small]; ring
  · have := side 1 (by norm_num)
    rw [← up, ofReal_one, one_mul] at this
    exact this
  · have p := power (-3) 0 3
    simp only [ofReal_zero, zero_mul, add_zero] at p
    have e3 : (-3 : ℂ) = ((-3 : ℝ) : ℂ) := by simp
    change inv z' ρ '' circle (-3) 3 = circle (mid ρ + arm ρ * 1) (small ρ)
    rw [e3, image (J := (10 - 7 * √2) / 144) hρ three_pos (by positivity) (by
      rw [p]; linear_combination -(7 * √2 + 29 / 2) * s2)]
    congr 1
    · rw [mid, arm, z', mul_one, ← ofReal_add, ← ofReal_sub, ← ofReal_mul, ← ofReal_add]
      congr 1; linear_combination 7 / 12 * ρ ^ 2 * s2
    · rw [small]; ring
  · have := side (-1) (by norm_num)
    rw [← down, ofReal_neg, ofReal_one, neg_one_mul] at this
    exact this

/-! ### The quotient of the radii -/

lemma quotient_iff {R r : ℝ} (hr : 0 < r) (hR : r < R) :
    (R - r) / (R + r) = √2 / 2 ↔ R / r = 3 + 2 * √2 := by
  have := s0
  rw [div_eq_div_iff (by linarith) two_ne_zero, div_eq_iff hr.ne']
  constructor
  · intro h; linear_combination (2 + √2) / 2 * h + (R + r) / 2 * s2
  · intro h; linear_combination (2 - √2) * h - 2 * r * s2

/-- A ring of four beads between two circles with one centre: it closes exactly for the quotient
`3 + 2 √2`. -/
lemma closes {a : ℂ} {R r : ℝ} (hr : 0 < r) (hR : r < R) {B : ℕ → Circ}
    (hB : Chain (a, R) (a, r) B) : B 4 = B 0 ↔ R / r = 3 + 2 * √2 := by
  have hn : Nested (a, R) (a, r) := ⟨hr.trans hR, hr, Metric.closedBall_subset_ball hR⟩
  rw [(steiner hn).2.2 rfl 4 (by norm_num) B hB, ← quotient_iff hr hR]
  have s : Real.sin (Real.pi * (1 : ℤ) / (4 : ℕ)) = √2 / 2 := by
    rw [← Real.sin_pi_div_four]; congr 1; push_cast; ring
  constructor
  · rintro ⟨q, h1, h2, h3⟩
    have hq : q = 1 := by
      have : (q : ℝ) < 2 := by push_cast at h2; linarith
      have : q < 2 := by exact_mod_cast this
      omega
    rw [hq, s] at h3
    exact h3.symm
  · intro h
    exact ⟨1, one_pos, by norm_num, by rw [s, h]⟩

/-- geo.circles.eg-four-beads. -/
theorem four_beads :
    -- the ring
    (Nested K L ∧ (∀ i, Bead K L (bead i)) ∧ ∀ i, Neighbours K L (bead i) (bead (i + 1))) ∧
    -- the two solutions, which are the pair of geo.circles.one-centre
    ((∀ x : ℝ, x ^ 2 - 36 * x + 36 = 0 ↔ x = 18 - 12 * √2 ∨ x = 18 + 12 * √2) ∧
      mirror K.set ((18 - 12 * √2 : ℝ) : ℂ) = ((18 + 12 * √2 : ℝ) : ℂ) ∧
      mirror L.set ((18 - 12 * √2 : ℝ) : ℂ) = ((18 + 12 * √2 : ℝ) : ℂ)) ∧
    -- the picture after an inversion with the centre `18 + 12 √2`
    (∀ ρ : ℝ, 0 < ρ → ∃ (c : ℂ) (R r s d : ℝ), 0 < r ∧ r < R ∧ 0 < s ∧ 0 < d ∧
      inv ((18 + 12 * √2 : ℝ) : ℂ) ρ '' K.set = circle c R ∧
      inv ((18 + 12 * √2 : ℝ) : ℂ) ρ '' L.set = circle c r ∧ R / r = 3 + 2 * √2 ∧
      ∀ i, inv ((18 + 12 * √2 : ℝ) : ℂ) ρ '' (bead i).set =
        circle (c + d * ![-1, I, 1, -I] i) s) ∧
    -- four beads between two circles with one centre
    (∀ (a : ℂ) (R r : ℝ), 0 < r → r < R → ∀ B, Chain (a, R) (a, r) B →
      (B 4 = B 0 ↔ R / r = 3 + 2 * √2)) ∧
    ((3 + 2 * √2 - 1) / (3 + 2 * √2 + 1) = Real.sin (Real.pi / 4)) ∧
    -- the quotient `6`
    ((6 - 1) / (6 + 1) ≠ 1 / √2 ∧ ∀ B, Chain K (0, 1) B → B 4 ≠ B 0) := by
  obtain ⟨b1, b2, b3, b4⟩ := bounds
  have p := s0
  have q := s2
  have seven : ((6 : ℝ) - 1) / (6 + 1) ≠ 1 / √2 := by
    intro h
    rw [div_eq_div_iff (by norm_num) p.ne'] at h
    nlinarith
  refine ⟨⟨⟨by norm_num [K], by norm_num [L], Metric.closedBall_subset_ball' ?_⟩, isBead, isRing⟩,
    ⟨solutions, pair⟩, fun ρ hρ => ⟨mid ρ, _, _, small ρ, arm ρ, ?_, ?_, ?_, ?_, (image_KL hρ).1,
      (image_KL hρ).2, ?_, image_bead hρ⟩, fun a R r hr hR B hB => closes hr hR hB, ?_, seven,
    fun B hB h => ?_⟩
  · simp only [K, L, dist_zero_right]; norm_num
  · positivity
  · apply mul_lt_mul_of_pos_left _ (by positivity : 0 < ρ ^ 2); nlinarith
  · rw [small]; positivity
  · rw [arm]; positivity
  · rw [div_eq_iff (by positivity)]; linear_combination -(ρ ^ 2 * 34 / 48) * s2
  · rw [Real.sin_pi_div_four, div_eq_div_iff (by positivity) two_ne_zero]
    linear_combination -2 * s2
  · have h6 := (closes one_pos (by norm_num : (1 : ℝ) < 6) hB).mp h
    have h7 := (quotient_iff one_pos (by norm_num : (1 : ℝ) < 6)).mpr h6
    refine seven (h7.trans ?_)
    rw [div_eq_div_iff two_ne_zero p.ne']; linear_combination s2

end Arche.Lessons.Next.N10Circles.FourBeads
end
