import Mathlib
namespace Arche.Lessons.Games.IntegerSide
noncomputable section
open Finset MeasureTheory
structure Span where
  l : ℝ
  r : ℝ
  lt : l < r
abbrev Box := Span × Span
def integral (x : ℝ) := ∃ n : ℤ, x = n
def good (b : Box) := integral (b.1.r-b.1.l) ∨ integral (b.2.r-b.2.l)

-- A direction chooses the germ immediately right or left of x.
def side (s : Span) (x : ℝ) (d : Bool) : ℤ :=
  if d then (if s.l ≤ x ∧ x < s.r then 1 else 0)
  else (if s.l < x ∧ x ≤ s.r then 1 else 0)
def quarter (b : Box) (x y : ℝ) (d e : Bool) :=
  side b.1 x d * side b.2 y e

/-- At every point each open quarter near it belongs to exactly one tile
if inside the large rectangle and none outside. This is the four half-open
conventions for a finite partition, including at T junctions. -/
def Dissection (B : Box) (T : Finset Box) :=
  ∀ x y d e, ∑ b ∈ T, quarter b x y d e = quarter B x y d e

def delta (s : Span) (x : ℝ) : ℤ :=
  (if s.r = x then 1 else 0) - (if s.l = x then 1 else 0)
lemma jump (s : Span) (x : ℝ) : delta s x = side s x false - side s x true := by
  have := s.lt
  simp only [delta, side, Bool.false_eq_true, ↓reduceIte]
  split_ifs <;> grind

-- One occupied quarter contributes ±1, two neighbouring quarters cancel,
-- as do all four. This also handles a point on the outer edge.
lemma corners {B T} (h : Dissection B T) (x y : ℝ) :
    ∑ b ∈ T, delta b.1 x * delta b.2 y = delta B.1 x * delta B.2 y := by
  simp only [jump, sub_mul, mul_sub, sum_sub_distrib]
  unfold Dissection quarter at h
  rw [h,h,h,h]

variable {K : Type} [CommRing K]
def value (F G : ℝ → K) (b : Box) :=
  (F b.1.r - F b.1.l) * (G b.2.r - G b.2.l)
lemma addValues {B T} (h : Dissection B T) (F G : ℝ → K) :
    ∑ b ∈ T, value F G b = value F G B := by
  classical
  let U := insert B T
  let X := (U.image fun b => b.1.l) ∪ (U.image fun b => b.1.r)
  let Y := (U.image fun b => b.2.l) ∪ (U.image fun b => b.2.r)
  have diff (F : ℝ → K) (s : Span) (S : Finset ℝ) (l : s.l ∈ S) (r : s.r ∈ S) :
      ∑ x ∈ S, (delta s x : K) * F x = F s.r - F s.l := by
    simp [delta,sub_mul,sum_sub_distrib,ite_mul,l,r]
  have expand (b : Box) (hb : b ∈ U) :
      value F G b = ∑ x ∈ X, ∑ y ∈ Y, ((delta b.1 x * delta b.2 y : ℤ) : K) * (F x * G y) := by
    unfold value
    rw [← diff F b.1 X (mem_union_left _ (mem_image_of_mem _ hb))
      (mem_union_right _ (mem_image_of_mem _ hb)),
      ← diff G b.2 Y (mem_union_left _ (mem_image_of_mem _ hb))
      (mem_union_right _ (mem_image_of_mem _ hb)), sum_mul]
    refine sum_congr rfl fun x _ => ?_
    rw [mul_sum]
    refine sum_congr rfl fun y _ => ?_
    push_cast
    ring
  rw [sum_congr rfl (fun b hb => expand b (mem_insert_of_mem hb)),
    expand B (mem_insert_self _ _), sum_comm]
  apply sum_congr rfl
  intro x _
  rw [sum_comm]
  apply sum_congr rfl
  intro y _
  rw [← sum_mul, ← Int.cast_sum, corners h]

open Complex in
def freq : ℂ := 2 * Real.pi * I
lemma freq_ne : freq ≠ 0 := by
  unfold freq
  exact mul_ne_zero (mul_ne_zero two_ne_zero (by exact_mod_cast Real.pi_ne_zero)) Complex.I_ne_zero
def wave (x : ℝ) := Complex.exp (freq*x) / freq
lemma waveTest (s : Span) : wave s.r - wave s.l = 0 ↔ integral (s.r-s.l) := by
  have eval : (∫ x in s.l..s.r, Complex.exp (freq*x)) = wave s.r - wave s.l := by
    rw [integral_exp_mul_complex freq_ne, sub_div]
    rfl
  rw [← eval, integral_exp_mul_complex freq_ne, div_eq_zero_iff, or_iff_left freq_ne,
    sub_eq_zero, Complex.exp_eq_exp_iff_exp_sub_eq_one, Complex.exp_eq_one_iff]
  unfold integral
  apply exists_congr
  intro n
  change freq * _ - freq * _ = _ * freq ↔ _
  rw [← mul_sub, mul_comm _ freq, mul_right_inj' freq_ne]
  norm_cast

/-- comb.games.integer-side.proof-by-an-integral. Product of the two wave integrals. -/
theorem byWave {B T} (h : Dissection B T) (a : ∀ b ∈ T, good b) : good B := by
  have test (b : Box) : value wave wave b = 0 ↔ good b := by
    rw [value,mul_eq_zero,waveTest,waveTest]; rfl
  apply (test B).mp
  rw [← addValues h]
  exact sum_eq_zero fun b hb => (test b).mpr (a b hb)

open Classical in
def mark (o x : ℝ) : ZMod 2 := if integral (x-o) then 1 else 0
lemma paired (o : ℝ) (s : Span) (h : integral (s.r-s.l)) :
    mark o s.r - mark o s.l = 0 := by
  obtain ⟨n,hn⟩ := h
  have eq : integral (s.r-o) ↔ integral (s.l-o) := by
    constructor
    · rintro ⟨m,hm⟩
      exact ⟨m-n, by push_cast; linarith⟩
    · rintro ⟨m,hm⟩
      exact ⟨m+n, by push_cast; linarith⟩
  unfold mark
  split_ifs <;> simp_all

/-- comb.games.integer-side.proof-by-counting-corners. In characteristic two
the signed corner sum counts integral incidences modulo two. -/
theorem byCorners {B T} (h : Dissection B T) (a : ∀ b ∈ T, good b) : good B := by
  have evenTiles : ∀ b ∈ T, value (mark B.1.l) (mark B.2.l) b = 0 := by
    intro b hb
    unfold value
    rcases a b hb with e|e
    · rw [paired _ _ e, zero_mul]
    · rw [paired _ _ e, mul_zero]
  have evenOuter := (addValues h (mark B.1.l) (mark B.2.l)).symm.trans (sum_eq_zero evenTiles)
  have orig : integral 0 := ⟨0,by simp⟩
  by_contra bad
  unfold good at bad
  push Not at bad
  simp [value,mark,orig,bad.1,bad.2] at evenOuter

def stripe (x : ℝ) : ℝ := if ⌊2*x⌋ % 2 = 0 then 1 else -1
lemma periodic : Function.Periodic stripe 1 := by
  intro x
  simp [stripe,mul_add,Int.floor_add_ofNat]
lemma halves (a b : ℝ) (hab : a ≤ b) (c : ℝ)
    (h : ∀ x, a < x → x < b → stripe x = c) :
    IntervalIntegrable stripe volume a b ∧ (∫ x in a..b, stripe x) = (b-a)*c := by
  have eq : Set.EqOn stripe (fun _ => c) (Set.Ioo a b) := fun x hx => h x hx.1 hx.2
  constructor
  · rw [intervalIntegrable_congr_uIoo (g:=fun _ => c) (by rwa [Set.uIoo_of_le hab])]
    exact intervalIntegrable_const
  · rw [intervalIntegral.integral_congr_Ioo_of_le hab eq, intervalIntegral.integral_const,
        smul_eq_mul]
lemma white (b : ℝ) (h : 0 ≤ b) (k : b ≤ 1/2) :
    IntervalIntegrable stripe volume 0 b ∧ (∫ x in (0:ℝ)..b, stripe x) = b := by
  simpa using halves 0 b h 1 (by
    intro x hx hy
    simp [stripe,show ⌊2*x⌋ = 0 from Int.floor_eq_zero_iff.mpr ⟨by linarith, by linarith⟩])
lemma black (b : ℝ) (h : 1/2 ≤ b) (k : b ≤ 1) :
    IntervalIntegrable stripe volume (1/2) b ∧
      (∫ x in (1/2:ℝ)..b, stripe x) = (b-1/2)*(-1) := by
  apply halves _ _ h
  intro x hx hy
  norm_num [stripe,show ⌊2*x⌋ = 1 from Int.floor_eq_iff.mpr
    ⟨by norm_num; linarith, by norm_num; linarith⟩]
def S (t : ℝ) := ∫ x in (0:ℝ)..t, stripe x
lemma triangle (t : ℝ) (h : 0 ≤ t) (k : t ≤ 1) :
    S t = if t ≤ 1/2 then t else 1-t := by
  split
  · exact (white _ h (by assumption)).2
  · have l := white (1/2) (by norm_num) le_rfl
    have r := black t (by linarith) k
    unfold S
    rw [← intervalIntegral.integral_add_adjacent_intervals l.1 r.1,l.2,r.2]
    ring
lemma integrableStripe (a b : ℝ) : IntervalIntegrable stripe volume a b := by
  apply periodic.intervalIntegrable₀ one_ne_zero
  exact (white (1/2) (by norm_num) le_rfl).1.trans (black 1 (by norm_num) le_rfl).1
lemma repeatS (x : ℝ) (n : ℤ) : S (x+n) = S x := by
  have h := periodic.intervalIntegral_add_zsmul_eq n x integrableStripe
  rw [periodic.intervalIntegral_add_eq x 0,zero_add] at h
  have z : S 1 = 0 := by norm_num [triangle 1 zero_le_one le_rfl]
  unfold S at *
  simp [z] at h
  rw [← intervalIntegral.integral_add_adjacent_intervals (integrableStripe 0 x)
    (integrableStripe x (x+n)),h,add_zero]
lemma stripeZero (o : ℝ) (s : Span) (h : integral (s.r-s.l)) :
    S (s.r-o) - S (s.l-o) = 0 := by
  obtain ⟨n,e⟩ := h
  rw [show s.r-o=s.l-o+n by linarith,repeatS,sub_self]
lemma detect (x : ℝ) (h : S x = 0) : integral x := by
  have h' := repeatS (Int.fract x) ⌊x⌋
  rw [Int.fract_add_floor, h, triangle _ (Int.fract_nonneg _) (Int.fract_lt_one _).le] at h'
  have := Int.fract_lt_one x
  refine ⟨⌊x⌋,?_⟩
  split at h' <;> unfold Int.fract at * <;> linarith

/-- comb.games.integer-side.proof-by-a-chessboard. Signed area in coordinates
relative to the lower left corner, with half-unit alternating stripes. -/
theorem byChess {B T} (h : Dissection B T) (a : ∀ b ∈ T, good b) : good B := by
  let F := fun x => S (x-B.1.l)
  let G := fun y => S (y-B.2.l)
  have balanced : value F G B = 0 := by
    rw [← addValues h]
    apply sum_eq_zero
    intro b hb
    unfold value F G
    rcases a b hb with e|e
    · rw [stripeZero _ _ e,zero_mul]
    · rw [stripeZero _ _ e,mul_zero]
  have z : S 0 = 0 := by simp [S]
  simp only [value,F,G,sub_self,z,sub_zero,mul_eq_zero] at balanced
  exact balanced.imp (detect _) (detect _)
end
end Arche.Lessons.Games.IntegerSide
