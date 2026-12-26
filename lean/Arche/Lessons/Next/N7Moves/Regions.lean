import Arche.Lessons.Counting.Binomial
import Arche.Lessons.Next.N7Moves.RegionsCut

/-! Points on a circle and all their chords. `RegionsCut.lean` contains the first step of the
proof, one chord after another. Here the crossing points are counted, and the theorem and the
sixth point are stated. -/

namespace Arche.Lessons.Next.N7Moves.Regions
open Finset RegionsCut

/-- Positive on one side of the line through `a` and `b`, negative on the other, `0` on it. -/
def side (a b x : V) : ℝ := (b.1 - a.1) * (x.2 - a.2) - (b.2 - a.2) * (x.1 - a.1)

/-- The circle with the centre `m` and the radius `r`. -/
def circle (m : V) (r : ℝ) : Set V := {x | (x.1 - m.1) ^ 2 + (x.2 - m.2) ^ 2 = r ^ 2}

/-- The open disc inside the circle. -/
def disc (m : V) (r : ℝ) : Set V := {x | (x.1 - m.1) ^ 2 + (x.2 - m.2) ^ 2 < r ^ 2}

lemma side_aff (a b : V) : Aff (side a b) where
  cont := by unfold side; fun_prop
  aff x y t := by simp only [side, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
    Prod.fst_sub, Prod.snd_sub, smul_eq_mul]; ring

lemma side_symm (a b x : V) : side b a x = -side a b x := by unfold side; ring

lemma side_left (a b : V) : side a b a = 0 := by unfold side; ring
lemma side_right (a b : V) : side a b b = 0 := by unfold side; ring

section Disc
variable {m : V} {r : ℝ}

lemma disc_convex : Convex ℝ (disc m r) := by
  intro x hx y hy s t hs ht e
  simp only [disc, Set.mem_ofPred_eq, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
    smul_eq_mul] at *
  obtain rfl : s = 1 - t := by linarith
  have k : ((1 - t) * x.1 + t * y.1 - m.1) ^ 2 + ((1 - t) * x.2 + t * y.2 - m.2) ^ 2 =
      (1 - t) * ((x.1 - m.1) ^ 2 + (x.2 - m.2) ^ 2) + t * ((y.1 - m.1) ^ 2 + (y.2 - m.2) ^ 2)
        - (1 - t) * t * ((x.1 - y.1) ^ 2 + (x.2 - y.2) ^ 2) := by ring
  have p : 0 ≤ (1 - t) * t * ((x.1 - y.1) ^ 2 + (x.2 - y.2) ^ 2) := by positivity
  rcases ht.eq_or_lt with rfl | ht
  · linarith
  · nlinarith [mul_lt_mul_of_pos_left hy ht, mul_le_mul_of_nonneg_left hx.le hs]

lemma disc_open : IsOpen (disc m r) := isOpen_lt (by fun_prop) (by fun_prop)

lemma length_pos {a b : V} (h : a ≠ b) : 0 < (b.1 - a.1) ^ 2 + (b.2 - a.2) ^ 2 := by
  by_contra k
  exact h (Prod.ext (by nlinarith [sq_nonneg (b.1 - a.1), sq_nonneg (b.2 - a.2)])
    (by nlinarith [sq_nonneg (b.1 - a.1), sq_nonneg (b.2 - a.2)]))

/-- The line through two points of the circle meets the open disc in the open segment. -/
lemma chord {a b : V} (ha : a ∈ circle m r) (hb : b ∈ circle m r) (h : a ≠ b) :
    IsChord (disc m r) (side a b) a b := by
  have L := length_pos h
  refine ⟨h, fun x => ?_⟩
  have inside (t : ℝ) : a + t • (b - a) ∈ disc m r ↔ 0 < t ∧ t < 1 := by
    have q : ((a + t • (b - a)).1 - m.1) ^ 2 + ((a + t • (b - a)).2 - m.2) ^ 2 =
        r ^ 2 - t * (1 - t) * ((b.1 - a.1) ^ 2 + (b.2 - a.2) ^ 2) := by
      simp only [circle, Set.mem_ofPred_eq] at ha hb
      simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, Prod.fst_sub,
        Prod.snd_sub, smul_eq_mul]
      linear_combination (1 - t) * ha + t * hb
    rw [disc, Set.mem_ofPred_eq, q]
    constructor
    · intro k
      have k : 0 < t * (1 - t) := pos_of_mul_pos_left (by linarith) L.le
      constructor <;> nlinarith
    · rintro ⟨t0, t1⟩
      have := mul_pos (mul_pos t0 (sub_pos.mpr t1)) L
      linarith
  constructor
  · rintro ⟨hx, e⟩
    let t := ((x.1 - a.1) * (b.1 - a.1) + (x.2 - a.2) * (b.2 - a.2)) /
      ((b.1 - a.1) ^ 2 + (b.2 - a.2) ^ 2)
    have ht : x = a + t • (b - a) := by
      unfold side at e
      ext
      · simp only [Prod.fst_add, Prod.smul_fst, Prod.fst_sub, smul_eq_mul, t]
        field_simp
        linear_combination (-(b.2 - a.2)) * e
      · simp only [Prod.snd_add, Prod.smul_snd, Prod.snd_sub, smul_eq_mul, t]
        field_simp
        linear_combination (b.1 - a.1) * e
    rw [ht] at hx
    exact ⟨t, ((inside t).mp hx).1, ((inside t).mp hx).2, ht⟩
  · rintro ⟨t, t0, t1, rfl⟩
    refine ⟨(inside t).mpr ⟨t0, t1⟩, ?_⟩
    rw [(side_aff a b).aff, side_left, side_right]; ring

/-- Inside the disc, a point lies on the chord if and only if it lies on the line. -/
lemma mem_chord {a b x : V} (ha : a ∈ circle m r) (hb : b ∈ circle m r) (h : a ≠ b)
    (hx : x ∈ disc m r) : x ∈ segment ℝ a b ↔ side a b x = 0 := by
  rw [segment_eq_image']
  constructor
  · rintro ⟨t, -, rfl⟩
    change side a b (a + t • (b - a)) = 0
    rw [(side_aff a b).aff, side_left, side_right]; ring
  · intro e
    obtain ⟨t, t0, t1, rfl⟩ := ((chord ha hb h).2 x).mp ⟨hx, e⟩
    exact ⟨t, ⟨t0.le, t1.le⟩, rfl⟩

end Disc

section Points
variable {m : V} {r : ℝ} {n : ℕ} {p : Fin n → V}

/-- With half angles: `4 d(a,b) d(b,c) d(a,c)` where `d` is the sine of half the difference. -/
lemma half (hr : 0 < r) (hp : ∀ i, p i ∈ circle m r) (hinj : Function.Injective p) :
    ∃ d : Fin n → Fin n → ℝ, (∀ i j, d j i = -d i j) ∧ (∀ i j, i ≠ j → d i j ≠ 0) ∧
      (∀ i j k l, d i j * d k l - d i k * d j l + d i l * d j k = 0) ∧
      ∀ i j k, side (p i) (p j) (p k) = 4 * r ^ 2 * (d i j * d j k * d i k) := by
  have ang (i) : ∃ u v : ℝ, u ^ 2 + v ^ 2 = 1 ∧ (p i).1 = m.1 + r * (u ^ 2 - v ^ 2) ∧
      (p i).2 = m.2 + r * (2 * u * v) := by
    have h := hp i
    simp only [circle, Set.mem_ofPred_eq] at h
    let z : ℂ := ⟨(p i).1 - m.1, (p i).2 - m.2⟩
    have nz : ‖z‖ = r := by
      rw [Complex.norm_def, Complex.normSq_apply, ← Real.sqrt_sq hr.le, ← h]
      congr 1; simp only [z]; ring
    refine ⟨Real.cos (z.arg / 2), Real.sin (z.arg / 2), Real.cos_sq_add_sin_sq _, ?_, ?_⟩
    · have := Complex.norm_mul_cos_arg z
      rw [nz, show z.arg = 2 * (z.arg / 2) by ring, Real.cos_two_mul'] at this
      simp only [z] at this ⊢; linarith
    · have := Complex.norm_mul_sin_arg z
      rw [nz, show z.arg = 2 * (z.arg / 2) by ring, Real.sin_two_mul] at this
      simp only [z] at this ⊢; linarith
  choose u v one x y using ang
  refine ⟨fun i j => u i * v j - v i * u j, fun i j => by ring, fun i j ne h => ?_,
    fun i j k l => by ring, fun i j k => ?_⟩
  · have a := one i
    have b := one j
    have e1 : u i ^ 2 - v i ^ 2 = u j ^ 2 - v j ^ 2 := by
      linear_combination (-(u i ^ 2 - v i ^ 2)) * b + (u j ^ 2 - v j ^ 2) * a +
        2 * (u i * v j + v i * u j) * h
    have e2 : u i * v i = u j * v j := by
      linear_combination (-(u i * v i)) * b + (u j * v j) * a - (u i * u j - v i * v j) * h
    exact ne (hinj (Prod.ext (by rw [x, x, e1]) (by rw [y, y]; linear_combination 2 * r * e2)))
  · have key : (u i ^ 2 + v i ^ 2) * ((u j ^ 2 - v j ^ 2) * (2 * u k * v k) -
          (2 * u j * v j) * (u k ^ 2 - v k ^ 2)) -
        (u j ^ 2 + v j ^ 2) * ((u i ^ 2 - v i ^ 2) * (2 * u k * v k) -
          (2 * u i * v i) * (u k ^ 2 - v k ^ 2)) +
        (u k ^ 2 + v k ^ 2) * ((u i ^ 2 - v i ^ 2) * (2 * u j * v j) -
          (2 * u i * v i) * (u j ^ 2 - v j ^ 2)) =
        4 * ((u i * v j - v i * u j) * (u j * v k - v j * u k) * (u i * v k - v i * u k)) := by
      ring
    rw [one, one, one] at key
    rw [side, x, x, x, y, y, y]
    linear_combination r ^ 2 * key

/-- No three of the points lie on a line. -/
lemma side_ne (hr : 0 < r) (hp : ∀ i, p i ∈ circle m r) (hinj : Function.Injective p)
    {i j k : Fin n} (h1 : i ≠ j) (h2 : i ≠ k) (h3 : j ≠ k) : side (p i) (p j) (p k) ≠ 0 := by
  obtain ⟨d, -, ne, -, s⟩ := half hr hp hinj
  rw [s]
  have := ne i j h1; have := ne j k h3; have := ne i k h2
  positivity

/-- The chords `ij` and `kl` meet inside the circle. -/
def Meet (m : V) (r : ℝ) (p : Fin n → V) (i j k l : Fin n) : Prop :=
  ∃ x ∈ disc m r, side (p i) (p j) x = 0 ∧ side (p k) (p l) x = 0

/-- Two chords with four different ends meet inside if and only if the ends of one lie on
different sides of the other. -/
lemma meet_iff (hr : 0 < r) (hp : ∀ i, p i ∈ circle m r) (hinj : Function.Injective p)
    {i j k l : Fin n} (ij : i ≠ j) (ik : i ≠ k) (il : i ≠ l) (jk : j ≠ k) (jl : j ≠ l)
    (kl : k ≠ l) :
    Meet m r p i j k l ↔ side (p i) (p j) (p k) * side (p i) (p j) (p l) < 0 := by
  have A := side_ne hr hp hinj ij ik jk
  have B := side_ne hr hp hinj ij il jl
  have c := chord (hp k) (hp l) (hinj.ne kl)
  have aff := (side_aff (p i) (p j)).aff (p k) (p l)
  set α := side (p i) (p j) (p k)
  set β := side (p i) (p j) (p l)
  constructor
  · rintro ⟨x, hx, e1, e2⟩
    obtain ⟨t, t0, t1, rfl⟩ := (c.2 x).mp ⟨hx, e2⟩
    rw [aff] at e1
    have : t * (α * β) = -(1 - t) * α ^ 2 := by linear_combination α * e1
    have := mul_pos (sub_pos.mpr t1) (sq_pos_of_ne_zero A)
    by_contra n
    nlinarith [mul_nonneg t0.le (not_lt.mp n)]
  · intro h
    have ne : α - β ≠ 0 := fun e => by
      have : α = β := by linarith
      rw [this] at h; nlinarith [mul_self_nonneg β]
    have t0 : 0 < α / (α - β) := by
      rw [← mul_div_mul_right _ _ ne]
      exact div_pos (by nlinarith [sq_pos_of_ne_zero A]) (mul_self_pos.mpr ne)
    have t1 : 0 < 1 - α / (α - β) := by
      have : 1 - α / (α - β) = (-β * (α - β)) / ((α - β) * (α - β)) := by field_simp; ring
      rw [this]
      exact div_pos (by nlinarith [sq_pos_of_ne_zero B]) (mul_self_pos.mpr ne)
    have hx := (c.2 _).mpr ⟨_, t0, by linarith, rfl⟩
    refine ⟨_, hx.1, ?_, hx.2⟩
    rw [aff]; field_simp; ring

/-- Of the three ways to divide four points into two pairs, exactly one gives chords that meet
inside. -/
lemma one_of_three (hr : 0 < r) (hp : ∀ i, p i ∈ circle m r) (hinj : Function.Injective p)
    {i j k l : Fin n} (ij : i ≠ j) (ik : i ≠ k) (il : i ≠ l) (jk : j ≠ k) (jl : j ≠ l)
    (kl : k ≠ l) :
    (Meet m r p i j k l ∧ ¬Meet m r p i k j l ∧ ¬Meet m r p i l j k) ∨
    (¬Meet m r p i j k l ∧ Meet m r p i k j l ∧ ¬Meet m r p i l j k) ∨
    (¬Meet m r p i j k l ∧ ¬Meet m r p i k j l ∧ Meet m r p i l j k) := by
  rw [meet_iff hr hp hinj ij ik il jk jl kl, meet_iff hr hp hinj ik ij il jk.symm kl jl,
    meet_iff hr hp hinj il ij ik jl.symm kl.symm jk]
  obtain ⟨d, anti, ne, pl, s⟩ := half hr hp hinj
  have sg {c t : ℝ} (hc : c ≠ 0) : 16 * r ^ 4 * c ^ 2 * t < 0 ↔ t < 0 := by
    have : 0 < 16 * r ^ 4 * c ^ 2 := by positivity
    exact ⟨fun h => neg_of_mul_neg_right h this.le, fun h => mul_neg_of_pos_of_neg this h⟩
  have e1 : side (p i) (p j) (p k) * side (p i) (p j) (p l) =
      16 * r ^ 4 * d i j ^ 2 * ((d i k * d j l) * (d i l * d j k)) := by rw [s, s]; ring
  have e2 : side (p i) (p k) (p j) * side (p i) (p k) (p l) =
      16 * r ^ 4 * d i k ^ 2 * (-((d i j * d k l) * (d i l * d j k))) := by
    rw [s, s, anti j k]; ring
  have e3 : side (p i) (p l) (p j) * side (p i) (p l) (p k) =
      16 * r ^ 4 * d i l ^ 2 * ((d i j * d k l) * (d i k * d j l)) := by
    rw [s, s, anti j l, anti k l]; ring
  rw [e1, e2, e3, sg (ne _ _ ij), sg (ne _ _ ik), sg (ne _ _ il)]
  have P := pl i j k l
  have X : d i j * d k l ≠ 0 := mul_ne_zero (ne _ _ ij) (ne _ _ kl)
  have Y : d i k * d j l ≠ 0 := mul_ne_zero (ne _ _ ik) (ne _ _ jl)
  have Z : d i l * d j k ≠ 0 := mul_ne_zero (ne _ _ il) (ne _ _ jk)
  generalize d i j * d k l = x at *
  generalize d i k * d j l = y at *
  generalize d i l * d j k = z at *
  obtain rfl : y = x + z := by linarith
  rcases lt_or_gt_of_ne X with hx | hx <;> rcases lt_or_gt_of_ne Z with hz | hz
  · refine Or.inr (Or.inl ⟨?_, ?_, ?_⟩) <;> nlinarith [mul_pos_of_neg_of_neg hx hz]
  · rcases lt_or_gt_of_ne Y with hy | hy
    · refine Or.inl ⟨?_, ?_, ?_⟩ <;>
        nlinarith [mul_neg_of_neg_of_pos hx hz, mul_neg_of_neg_of_pos hy hz,
          mul_pos_of_neg_of_neg hx hy]
    · refine Or.inr (Or.inr ⟨?_, ?_, ?_⟩) <;>
        nlinarith [mul_neg_of_neg_of_pos hx hz, mul_pos hy hz, mul_neg_of_neg_of_pos hx hy]
  · rcases lt_or_gt_of_ne Y with hy | hy
    · refine Or.inr (Or.inr ⟨?_, ?_, ?_⟩) <;>
        nlinarith [mul_neg_of_pos_of_neg hx hz, mul_pos_of_neg_of_neg hy hz,
          mul_neg_of_pos_of_neg hx hy]
    · refine Or.inl ⟨?_, ?_, ?_⟩ <;>
        nlinarith [mul_neg_of_pos_of_neg hx hz, mul_neg_of_pos_of_neg hy hz, mul_pos hx hy]
  · refine Or.inr (Or.inl ⟨?_, ?_, ?_⟩) <;> nlinarith [mul_pos hx hz]

/-- Two different chords from one point do not meet inside. -/
lemma common_end (hr : 0 < r) (hp : ∀ i, p i ∈ circle m r) (hinj : Function.Injective p)
    {i j k : Fin n} (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k) {x : V} (hx : x ∈ disc m r)
    (h1 : side (p i) (p j) x = 0) (h2 : side (p i) (p k) x = 0) : False := by
  obtain ⟨t, t0, -, rfl⟩ := ((chord (hp i) (hp j) (hinj.ne ij)).2 x).mp ⟨hx, h1⟩
  rw [(side_aff _ _).aff, side_left, zero_add, sub_zero] at h2
  exact (mul_ne_zero t0.ne' (side_ne hr hp hinj ik ij jk.symm)) h2

/-- Two chords have at most one common point. -/
lemma one_point (hr : 0 < r) (hp : ∀ i, p i ∈ circle m r) (hinj : Function.Injective p)
    {i j k l : Fin n} (ij : i ≠ j) (ik : i ≠ k) (il : i ≠ l) (kl : k ≠ l)
    {x y : V} (hx : x ∈ disc m r) (hy : y ∈ disc m r)
    (x1 : side (p i) (p j) x = 0) (x2 : side (p k) (p l) x = 0)
    (y1 : side (p i) (p j) y = 0) (y2 : side (p k) (p l) y = 0) : x = y := by
  have c := chord (hp i) (hp j) (hinj.ne ij)
  obtain ⟨t, -, -, rfl⟩ := (c.2 x).mp ⟨hx, x1⟩
  obtain ⟨s, -, -, rfl⟩ := (c.2 y).mp ⟨hy, y1⟩
  have a := side_ne hr hp hinj kl ik.symm il.symm
  rw [(side_aff _ _).aff] at x2 y2
  have d : side (p k) (p l) (p j) - side (p k) (p l) (p i) ≠ 0 := by
    intro d; rw [d] at x2; exact a (by linarith)
  rw [mul_right_cancel₀ d (show t * _ = s * _ by linarith)]

/-- The chords, each written with its smaller index first. -/
def chords (n : ℕ) : Finset (Fin n × Fin n) := univ.filter fun c => c.1 < c.2

/-- The side function of a chord. -/
def line (p : Fin n → V) (c : Fin n × Fin n) : V → ℝ := side (p c.1) (p c.2)

lemma mem_chords {c : Fin n × Fin n} : c ∈ chords n ↔ c.1 < c.2 := by simp [chords]

lemma card_chords : #(chords n) = n.choose 2 := by
  rw [chords, card_filter, Fintype.sum_prod_type_right]
  have : ∀ y : Fin n, ∑ x : Fin n, (if x < y then 1 else 0) = (y : ℕ) := by
    intro y
    rw [← card_filter]
    have : (univ.filter fun x => x < y) = Iio y := by ext; simp
    rw [this, Fin.card_Iio]
  simp only [this]
  rw [Fin.sum_univ_eq_sum_range (fun i => i), sum_range_id, Nat.choose_two_right]

/-- Different chords that meet inside have four different ends. -/
lemma four_ends (hr : 0 < r) (hp : ∀ i, p i ∈ circle m r) (hinj : Function.Injective p)
    {c e : Fin n × Fin n} (hc : c ∈ chords n) (he : e ∈ chords n) (ne : c ≠ e) {x : V}
    (hx : x ∈ disc m r) (h1 : line p c x = 0) (h2 : line p e x = 0) :
    c.1 ≠ e.1 ∧ c.1 ≠ e.2 ∧ c.2 ≠ e.1 ∧ c.2 ≠ e.2 := by
  obtain ⟨i, j⟩ := c
  obtain ⟨k, l⟩ := e
  simp only [mem_chords, line] at *
  have h1' : side (p j) (p i) x = 0 := by rw [side_symm, h1, neg_zero]
  have h2' : side (p l) (p k) x = 0 := by rw [side_symm, h2, neg_zero]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> rintro rfl
  · exact common_end hr hp hinj hc.ne he.ne (fun k => ne (by rw [k])) hx h1 h2
  · exact common_end hr hp hinj hc.ne he.ne' (by rintro rfl; exact hc.not_gt he) hx h1 h2'
  · exact common_end hr hp hinj hc.ne' he.ne (by rintro rfl; exact hc.not_gt he) hx h1' h2
  · exact common_end hr hp hinj hc.ne' he.ne' (fun k => ne (by rw [k])) hx h1' h2'

/-- No three chords meet in one point inside, in terms of the lines. -/
def NoThree (m : V) (r : ℝ) (p : Fin n → V) : Prop :=
  ∀ x ∈ disc m r, ∀ c ∈ chords n, ∀ e ∈ chords n, ∀ f ∈ chords n, c ≠ e → c ≠ f → e ≠ f →
    ¬(line p c x = 0 ∧ line p e x = 0 ∧ line p f x = 0)

/-- The third chord through a meeting point is one of the two. -/
lemma third (hn : NoThree m r p) {i j k l s t : Fin n} (ij : i ≠ j) (kl : k ≠ l) (st : s ≠ t)
    (ik : i ≠ k) (il : i ≠ l) {x : V} (hx : x ∈ disc m r)
    (h1 : side (p i) (p j) x = 0) (h2 : side (p k) (p l) x = 0) (h3 : side (p s) (p t) x = 0) :
    (s = i ∧ t = j) ∨ (s = j ∧ t = i) ∨ (s = k ∧ t = l) ∨ (s = l ∧ t = k) := by
  have norm (a b : Fin n) (ab : a ≠ b) (h : side (p a) (p b) x = 0) :
      ∃ c ∈ chords n, line p c x = 0 ∧ ((c.1 = a ∧ c.2 = b) ∨ (c.1 = b ∧ c.2 = a)) := by
    rcases lt_or_gt_of_ne ab with k | k
    · exact ⟨(a, b), mem_chords.mpr k, h, Or.inl ⟨rfl, rfl⟩⟩
    · exact ⟨(b, a), mem_chords.mpr k, by rw [line, side_symm, h, neg_zero], Or.inr ⟨rfl, rfl⟩⟩
  obtain ⟨c, hc, c0, c'⟩ := norm i j ij h1
  obtain ⟨e, he, e0, e'⟩ := norm k l kl h2
  obtain ⟨f, hf, f0, f'⟩ := norm s t st h3
  have ce : c ≠ e := by
    rintro rfl
    rcases c' with ⟨a, b⟩ | ⟨a, b⟩ <;> rcases e' with ⟨a', b'⟩ | ⟨a', b'⟩ <;> simp_all
  by_contra no
  refine hn x hx c hc e he f hf ce ?_ ?_ ⟨c0, e0, f0⟩
  · rintro rfl
    rcases c' with ⟨a, b⟩ | ⟨a, b⟩ <;> rcases f' with ⟨a', b'⟩ | ⟨a', b'⟩ <;> simp_all
  · rintro rfl
    rcases e' with ⟨a, b⟩ | ⟨a, b⟩ <;> rcases f' with ⟨a', b'⟩ | ⟨a', b'⟩ <;> simp_all

open scoped Classical in
/-- The ends of the chords through a point. -/
noncomputable def ends (p : Fin n → V) (x : V) : Finset (Fin n) :=
  univ.filter fun i => ∃ j, i ≠ j ∧ side (p i) (p j) x = 0

lemma ends_eq (hn : NoThree m r p) {i j k l : Fin n} (ij : i ≠ j) (kl : k ≠ l)
    (ik : i ≠ k) (il : i ≠ l) {x : V} (hx : x ∈ disc m r)
    (h1 : side (p i) (p j) x = 0) (h2 : side (p k) (p l) x = 0) : ends p x = {i, j, k, l} := by
  ext s
  simp only [ends, mem_filter, mem_univ, true_and, mem_insert, mem_singleton]
  constructor
  · rintro ⟨t, st, h⟩
    rcases third hn ij kl st ik il hx h1 h2 h with ⟨a, -⟩ | ⟨a, -⟩ | ⟨a, -⟩ | ⟨a, -⟩ <;> simp [a]
  · rintro (rfl | rfl | rfl | rfl)
    · exact ⟨_, ij, h1⟩
    · exact ⟨_, ij.symm, by rw [side_symm, h1, neg_zero]⟩
    · exact ⟨_, kl, h2⟩
    · exact ⟨_, kl.symm, by rw [side_symm, h2, neg_zero]⟩

/-- Step 2, the meeting points: they correspond to the sets of four of the given points. -/
lemma card_meetings (hr : 0 < r) (hp : ∀ i, p i ∈ circle m r) (hinj : Function.Injective p)
    (hn : NoThree m r p) : (meetings (disc m r) (line p) (chords n)).ncard = n.choose 4 := by
  have four {x : V} (hx : x ∈ meetings (disc m r) (line p) (chords n)) :
      x ∈ disc m r ∧ ∃ i j k l, i ≠ j ∧ i ≠ k ∧ i ≠ l ∧ j ≠ k ∧ j ≠ l ∧ k ≠ l ∧
        side (p i) (p j) x = 0 ∧ side (p k) (p l) x = 0 := by
    obtain ⟨hx, c, hc, e, he, ne, c0, e0⟩ := hx
    obtain ⟨a, b, a', b'⟩ := four_ends hr hp hinj hc he ne hx c0 e0
    exact ⟨hx, c.1, c.2, e.1, e.2, (mem_chords.mp hc).ne, a, b, a', b', (mem_chords.mp he).ne,
      c0, e0⟩
  have im : ends p '' meetings (disc m r) (line p) (chords n) =
      ((univ : Finset (Fin n)).powersetCard 4 : Set (Finset (Fin n))) := by
    ext S
    rw [mem_coe, mem_powersetCard]
    constructor
    · rintro ⟨x, hx, rfl⟩
      obtain ⟨hx, i, j, k, l, ij, ik, il, jk, jl, kl, h1, h2⟩ := four hx
      exact ⟨subset_univ _, card_eq_four.mpr ⟨i, j, k, l, ij, ik, il, jk, jl, kl,
        ends_eq hn ij kl ik il hx h1 h2⟩⟩
    · rintro ⟨-, hS⟩
      obtain ⟨i, j, k, l, ij, ik, il, jk, jl, kl, rfl⟩ := card_eq_four.mp hS
      -- a point on two chords is a meeting point
      have get {a b c e : Fin n} (ab : a ≠ b) (ce : c ≠ e) (ac : a ≠ c) (ae : a ≠ e)
          (M : Meet m r p a b c e) :
          ∃ x ∈ meetings (disc m r) (line p) (chords n), ends p x = {a, b, c, e} := by
        obtain ⟨x, hx, h1, h2⟩ := M
        refine ⟨x, ⟨hx, ?_⟩, ends_eq hn ab ce ac ae hx h1 h2⟩
        have h1' : side (p b) (p a) x = 0 := by rw [side_symm, h1, neg_zero]
        have h2' : side (p e) (p c) x = 0 := by rw [side_symm, h2, neg_zero]
        rcases lt_or_gt_of_ne ab with u | u <;> rcases lt_or_gt_of_ne ce with v | v
        · exact ⟨(a, b), mem_chords.mpr u, (c, e), mem_chords.mpr v,
            fun h => ac (congrArg Prod.fst h), h1, h2⟩
        · exact ⟨(a, b), mem_chords.mpr u, (e, c), mem_chords.mpr v,
            fun h => ae (congrArg Prod.fst h), h1, h2'⟩
        · exact ⟨(b, a), mem_chords.mpr u, (c, e), mem_chords.mpr v,
            fun h => ae (congrArg Prod.snd h), h1', h2⟩
        · exact ⟨(b, a), mem_chords.mpr u, (e, c), mem_chords.mpr v,
            fun h => ac (congrArg Prod.snd h), h1', h2'⟩
      rcases one_of_three hr hp hinj ij ik il jk jl kl with ⟨M, -, -⟩ | ⟨-, M, -⟩ | ⟨-, -, M⟩
      · exact get ij kl ik il M
      · obtain ⟨x, hx, e⟩ := get ik jl ij il M
        exact ⟨x, hx, by rw [e]; ext; simp only [mem_insert, mem_singleton]; tauto⟩
      · obtain ⟨x, hx, e⟩ := get il jk ij ik M
        exact ⟨x, hx, by rw [e]; ext; simp only [mem_insert, mem_singleton]; tauto⟩
  have inj : Set.InjOn (ends p) (meetings (disc m r) (line p) (chords n)) := by
    intro x hx y hy e
    obtain ⟨hx, i, j, k, l, ij, ik, il, jk, jl, kl, h1, h2⟩ := four hx
    have hy := (four hy).1
    have ex := ends_eq hn ij kl ik il hx h1 h2
    have ey : ends p y = {i, j, k, l} := e.symm.trans ex
    -- each of the four points lies on a chord through `y` whose other end is one of the four
    have partner (a) (ha : a ∈ ends p y) :
        ∃ b, a ≠ b ∧ (b = i ∨ b = j ∨ b = k ∨ b = l) ∧ side (p a) (p b) y = 0 := by
      obtain ⟨b, ab, h⟩ := (mem_filter.mp ha).2
      refine ⟨b, ab, ?_, h⟩
      have : b ∈ ends p y :=
        mem_filter.mpr ⟨mem_univ _, a, ab.symm, by rw [side_symm, h, neg_zero]⟩
      simpa [ey] using this
    have sy {a b : Fin n} (h : side (p a) (p b) y = 0) : side (p b) (p a) y = 0 := by
      rw [side_symm, h, neg_zero]
    have M : Meet m r p i j k l := ⟨x, hx, h1, h2⟩
    have three := one_of_three hr hp hinj ij ik il jk jl kl
    obtain ⟨b, ib, hb, yb⟩ := partner i (by simp [ey])
    rcases hb with rfl | rfl | rfl | rfl
    · exact (ib rfl).elim
    · obtain ⟨c, kc, hc, yc⟩ := partner k (by simp [ey])
      rcases hc with rfl | rfl | rfl | rfl
      · exact (common_end hr hp hinj ij ik jk hy yb (sy yc)).elim
      · exact (common_end hr hp hinj ij.symm jk ik hy (sy yb) (sy yc)).elim
      · exact (kc rfl).elim
      · exact one_point hr hp hinj ij ik il kl hx hy h1 h2 yb yc
    · obtain ⟨c, jc, hc, yc⟩ := partner j (by simp [ey])
      rcases hc with rfl | rfl | rfl | rfl
      · exact (common_end hr hp hinj ij ik jk hy (sy yc) yb).elim
      · exact (jc rfl).elim
      · exact (common_end hr hp hinj ik.symm jk.symm ij hy (sy yb) (sy yc)).elim
      · have M' : Meet m r p i b j c := ⟨y, hy, yb, yc⟩
        tauto
    · obtain ⟨c, jc, hc, yc⟩ := partner j (by simp [ey])
      rcases hc with rfl | rfl | rfl | rfl
      · exact (common_end hr hp hinj ij il jl hy (sy yc) yb).elim
      · exact (jc rfl).elim
      · have M' : Meet m r p i b j c := ⟨y, hy, yb, yc⟩
        tauto
      · exact (common_end hr hp hinj il.symm jl.symm ij hy (sy yb) (sy yc)).elim
  rw [← inj.ncard_image, im, Set.ncard_coe_finset, card_powersetCard, card_univ, Fintype.card_fin]

/-- The number of sign patterns, by the first step applied to one chord after another. -/
lemma card_regions (hr : 0 < r) (hp : ∀ i, p i ∈ circle m r) (hinj : Function.Injective p)
    (hn : NoThree m r p) :
    (regions (disc m r) (line p) (chords n)).ncard = 1 + n.choose 2 + n.choose 4 := by
  have lt {c : Fin n × Fin n} (hc : c ∈ chords n) := mem_chords.mp hc
  have h := (count (l := line p) disc_convex disc_open ⟨m, by simp [disc]; positivity⟩
    (fun c => side_aff (p c.1) (p c.2)) (chords n) (fun c => p c.1) (fun c => p c.2)
    (fun c hc => chord (hp _) (hp _) (hinj.ne (lt hc).ne)) ?_ ?_ hn).2
  · rw [h, card_chords]
    congr 1
    exact card_meetings hr hp hinj hn
  · intro c hc
    have L := length_pos (hinj.ne (lt hc).ne)
    refine ⟨((p c.1).1 - ((p c.2).2 - (p c.1).2), (p c.1).2 + ((p c.2).1 - (p c.1).1)), ?_⟩
    simp only [line, side]
    nlinarith
  · rintro c hc e he ne ⟨h1, h2⟩
    have a : c.1 = e.1 ∨ c.1 = e.2 := by
      by_contra! k
      exact side_ne hr hp hinj (lt he).ne k.1.symm k.2.symm h1
    have b : c.2 = e.1 ∨ c.2 = e.2 := by
      by_contra! k
      exact side_ne hr hp hinj (lt he).ne k.1.symm k.2.symm h2
    have hc := lt hc
    have he := lt he
    rcases a with a | a <;> rcases b with b | b
    · rw [a, b] at hc; exact hc.false
    · exact ne (Prod.ext a.symm b.symm)
    · rw [a, b] at hc; exact hc.not_gt he
    · rw [a, b] at hc; exact hc.false

/-- The points of the open disc that lie on no chord. -/
def OffChords (m : V) (r : ℝ) (p : Fin n → V) : Type :=
  {x : V // x ∈ disc m r ∧ ∀ i j, i < j → x ∉ segment ℝ (p i) (p j)}

/-- Two such points belong to the same region if they lie on the same side of every chord. -/
def sameRegion (m : V) (r : ℝ) (p : Fin n → V) : Setoid (OffChords m r p) where
  r x y := ∀ i j, i < j → (0 < side (p i) (p j) x.1 ↔ 0 < side (p i) (p j) y.1)
  iseqv := ⟨fun _ _ _ _ => Iff.rfl, fun h i j k => (h i j k).symm,
    fun h g i j k => (h i j k).trans (g i j k)⟩

/-- The number of regions into which the chords divide the open disc. -/
noncomputable def numberOfRegions (m : V) (r : ℝ) (p : Fin n → V) : ℕ :=
  Nat.card (Quotient (sameRegion m r p))

lemma number_eq (hp : ∀ i, p i ∈ circle m r) (hinj : Function.Injective p) :
    numberOfRegions m r p = (regions (disc m r) (line p) (chords n)).ncard := by
  have conv (x : OffChords m r p) : x.1 ∈ off (disc m r) (line p) (chords n) :=
    ⟨x.2.1, fun c hc e => x.2.2 c.1 c.2 (mem_chords.mp hc)
      ((mem_chord (hp _) (hp _) (hinj.ne (mem_chords.mp hc).ne) x.2.1).mpr e)⟩
  let f : Quotient (sameRegion m r p) → regions (disc m r) (line p) (chords n) :=
    Quotient.lift (fun x => ⟨pattern (line p) (chords n) x.1, x.1, conv x, rfl⟩) fun x y h =>
      Subtype.ext (pattern_eq.mpr fun c hc => h c.1 c.2 (mem_chords.mp hc))
  rw [numberOfRegions, ← Nat.card_coe_set_eq]
  refine Nat.card_congr (Equiv.ofBijective f ⟨?_, ?_⟩)
  · intro a b
    induction a using Quotient.inductionOn
    induction b using Quotient.inductionOn
    intro h
    exact Quotient.sound fun i j k =>
      pattern_eq.mp (congrArg Subtype.val h) (i, j) (mem_chords.mpr k)
  · rintro ⟨_, x, hx, rfl⟩
    exact ⟨Quotient.mk _ ⟨x, hx.1, fun i j k e => hx.2 (i, j) (mem_chords.mpr k)
      ((mem_chord (hp _) (hp _) (hinj.ne k.ne) hx.1).mp e)⟩, rfl⟩

/-- No three chords meet in one point inside the circle. -/
def General (m : V) (r : ℝ) (p : Fin n → V) : Prop :=
  ∀ x ∈ disc m r, ∀ c e f : Fin n × Fin n, c.1 < c.2 → e.1 < e.2 → f.1 < f.2 →
    c ≠ e → c ≠ f → e ≠ f →
    ¬(x ∈ segment ℝ (p c.1) (p c.2) ∧ x ∈ segment ℝ (p e.1) (p e.2) ∧
      x ∈ segment ℝ (p f.1) (p f.2))

/-- comb.moves.regions.proof. -/
theorem regions_circle (hr : 0 < r) (hp : ∀ i, p i ∈ circle m r) (hinj : Function.Injective p)
    (hg : General m r p) (hn : 1 ≤ n) :
    numberOfRegions m r p = 1 + n.choose 2 + n.choose 4 ∧
    1 + n.choose 2 + n.choose 4 = (n - 1).choose 0 + (n - 1).choose 1 + (n - 1).choose 2 +
      (n - 1).choose 3 + (n - 1).choose 4 ∧
    ([1, 2, 3, 4, 5, 6, 7].map fun k => 1 + k.choose 2 + k.choose 4) =
      [1, 2, 4, 8, 16, 31, 57] := by
  refine ⟨?_, ?_, by decide⟩
  · rw [number_eq hp hinj]
    refine card_regions hr hp hinj fun x hx c hc e he f hf ce cf ef h => ?_
    have on {c : Fin n × Fin n} (hc : c ∈ chords n) (h : line p c x = 0) :
        x ∈ segment ℝ (p c.1) (p c.2) :=
      (mem_chord (hp _) (hp _) (hinj.ne (mem_chords.mp hc).ne) hx).mpr h
    exact hg x hx c e f (mem_chords.mp hc) (mem_chords.mp he) (mem_chords.mp hf) ce cf ef
      ⟨on hc h.1, on he h.2.1, on hf h.2.2⟩
  · -- Step 3
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
    have a := (Counting.Binomial.pascal k 1).2.1
    have b := (Counting.Binomial.pascal k 3).2.1
    simp only [Nat.add_sub_cancel, Nat.choose_zero_right]
    norm_num at a b ⊢
    omega

end Points

section Sixth

/-- Six points on the unit circle. -/
noncomputable def six : Fin 6 → V :=
  ![(0, 1), (1, 0), (0, -1), (-1, 0), (3 / 5, 4 / 5), (4 / 5, -3 / 5)]

/-- The same points as integers: denominator and the two numerators. -/
def W : Fin 6 → ℤ := ![1, 1, 1, 1, 5, 5]
def X : Fin 6 → ℤ := ![0, 1, 0, -1, 3, 4]
def Y : Fin 6 → ℤ := ![1, 0, -1, 0, 4, -3]

/-- The coefficients of the line through two of the points. -/
def A (i j : Fin 6) : ℤ := X i * Y j - Y i * X j
def B (i j : Fin 6) : ℤ := Y i * W j - W i * Y j
def C (i j : Fin 6) : ℤ := W i * X j - X i * W j

/-- The determinant of three such lines. -/
def det (i j k l s t : Fin 6) : ℤ :=
  A i j * (B k l * C s t - C k l * B s t) - B i j * (A k l * C s t - C k l * A s t) +
    C i j * (A k l * B s t - B k l * A s t)

lemma det_ne : ∀ i j, i < j → ∀ k l, k < l → i ≠ k → i ≠ l → j ≠ k → j ≠ l →
    ∀ s t, s < t → i ≠ s → i ≠ t → j ≠ s → j ≠ t → k ≠ s → k ≠ t → l ≠ s → l ≠ t →
    det i j k l s t ≠ 0 := by
  decide +kernel

lemma six_line (i j : Fin 6) (x : V) :
    (W i * W j : ℝ) * side (six i) (six j) x = A i j + B i j * x.1 + C i j * x.2 := by
  fin_cases i <;> fin_cases j <;>
    simp [side, six, W, X, Y, A, B, C, -mul_eq_mul_left_iff, -mul_eq_mul_right_iff] <;> ring

lemma six_circle (i : Fin 6) : six i ∈ circle (0, 0) 1 := by
  fin_cases i <;> simp [six, circle] <;> norm_num

lemma six_injective : Function.Injective six := by
  intro i j h
  have h1 := congrArg Prod.fst h
  have h2 := congrArg Prod.snd h
  fin_cases i <;> fin_cases j <;> first
    | rfl
    | (exfalso; norm_num [six] at h1; done)
    | (exfalso; norm_num [six] at h2)

lemma six_general : General (0, 0) 1 six := by
  intro x hx c e f hc he hf ce cf ef ⟨h1, h2, h3⟩
  have on {c : Fin 6 × Fin 6} (hc : c.1 < c.2) (h : x ∈ segment ℝ (six c.1) (six c.2)) :
      side (six c.1) (six c.2) x = 0 :=
    (mem_chord (six_circle _) (six_circle _) (six_injective.ne hc.ne) hx).mp h
  have h1 := on hc h1
  have h2 := on he h2
  have h3 := on hf h3
  have F {c e : Fin 6 × Fin 6} (hc : c.1 < c.2) (he : e.1 < e.2) (ne : c ≠ e)
      (h1 : side (six c.1) (six c.2) x = 0) (h2 : side (six e.1) (six e.2) x = 0) :=
    four_ends one_pos six_circle six_injective (mem_chords.mpr hc) (mem_chords.mpr he) ne hx h1 h2
  obtain ⟨a1, a2, a3, a4⟩ := F hc he ce h1 h2
  obtain ⟨b1, b2, b3, b4⟩ := F hc hf cf h1 h3
  obtain ⟨c1, c2, c3, c4⟩ := F he hf ef h2 h3
  apply det_ne _ _ hc _ _ he a1 a2 a3 a4 _ _ hf b1 b2 b3 b4 c1 c2 c3 c4
  have l1 := six_line c.1 c.2 x
  have l2 := six_line e.1 e.2 x
  have l3 := six_line f.1 f.2 x
  rw [h1, mul_zero] at l1
  rw [h2, mul_zero] at l2
  rw [h3, mul_zero] at l3
  have : (det c.1 c.2 e.1 e.2 f.1 f.2 : ℝ) = 0 := by
    unfold det
    push_cast
    linear_combination
      (-(B e.1 e.2 * C f.1 f.2 - C e.1 e.2 * B f.1 f.2 : ℝ)) * l1 +
      (B c.1 c.2 * C f.1 f.2 - C c.1 c.2 * B f.1 f.2 : ℝ) * l2 -
      (B c.1 c.2 * C e.1 e.2 - C c.1 c.2 * B e.1 e.2 : ℝ) * l3
  exact_mod_cast this

/-- comb.moves.false-doubling.witness. Six points in general position with `31` regions, so the
claim `2 ^ (n - 1)` is false. The other parts say where the pattern comes from. -/
theorem sixth_point :
    ((∀ i, six i ∈ circle (0, 0) 1) ∧ Function.Injective six ∧ General (0, 0) 1 six ∧
      numberOfRegions (0, 0) 1 six = 31 ∧ 2 ^ (6 - 1) = 32) ∧
    ¬(∀ (n : ℕ) (m : V) (r : ℝ) (p : Fin n → V), 1 ≤ n → 0 < r → (∀ i, p i ∈ circle m r) →
      Function.Injective p → General m r p → numberOfRegions m r p = 2 ^ (n - 1)) ∧
    (∀ n, 1 ≤ n → n ≤ 5 → ∑ k ∈ range 5, (n - 1).choose k = 2 ^ (n - 1)) ∧
    ∑ k ∈ range 5, Nat.choose 5 k = 2 ^ 5 - Nat.choose 5 5 ∧
    1 + Nat.choose 10 2 + Nat.choose 10 4 = 2 ^ 8 := by
  have s : numberOfRegions (0, 0) 1 six = 31 :=
    (regions_circle one_pos six_circle six_injective six_general (by norm_num)).1
  refine ⟨⟨six_circle, six_injective, six_general, s, rfl⟩, fun h => ?_, ?_, by decide, by decide⟩
  · have := h 6 _ _ six (by norm_num) one_pos six_circle six_injective six_general
    rw [s] at this
    norm_num at this
  · intro n h1 h2
    interval_cases n <;> decide

end Sixth

end Arche.Lessons.Next.N7Moves.Regions
