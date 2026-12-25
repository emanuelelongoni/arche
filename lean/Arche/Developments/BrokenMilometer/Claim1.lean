import Arche.Developments.BrokenMilometer.Basic

set_option autoImplicit false

namespace Arche.Developments.BrokenMilometer.Claim1

open Set
open Arche.Lessons.RiemannIntegral Arche.Lessons.RiemannIntegral.Defs
open Arche.Developments.BrokenMilometer.Basic

/-!
Certificate for the claim `m1` of `dev.ana.integral.fundamental-one.broken-milometer`, stated
in the section "Too little and too much" (the column of boxes).

`Defs.Partition a b` is the type of cuttings of `[a, b]`, `cuts p` the set of inner cutting
points of `p`. The hour is the interval `[0, 1]`, the speed is in kilometres an hour.
-/

/-- `p` cuts `[a, b]` into `n` equal pieces. -/
def EqualPieces {a b : ℝ} (n : ℕ) (p : Defs.Partition a b) : Prop :=
  cuts p = (Finset.Ioo 0 n).image fun i : ℕ => a + i * ((b - a) / n)

/-- For a function that never falls, the lower box has the height at the left end of the piece, and
the upper box the height at the right end. -/
theorem heights {f : ℝ → ℝ} {a b x y : ℝ} (h : MonotoneOn f (Icc a b)) (l : a ≤ x) (r : y ≤ b)
    (e : x ≤ y) : lo f x y = f x ∧ hi f x y = f y := by
  have m : MonotoneOn f (Icc x y) := h.mono (Icc_subset_Icc l r)
  have hx := left_mem_Icc.2 e
  have hy := right_mem_Icc.2 e
  constructor
  · exact IsLeast.csInf_eq ⟨mem_image_of_mem f hx, by
      rintro _ ⟨t, ht, rfl⟩; exact m hx ht ht.1⟩
  · exact IsGreatest.csSup_eq ⟨mem_image_of_mem f hy, by
      rintro _ ⟨t, ht, rfl⟩; exact m ht hy ht.2⟩

/-- `m + 1` neighbouring pieces of the width `w`, one after the other from `a`: the small boxes
between the sums fit into one column of the width `w`. -/
theorem column {f : ℝ → ℝ} {a b w : ℝ} (hw : 0 < w) (h : MonotoneOn f (Icc a b)) (m : ℕ) :
    ∀ c : ℝ, c = a + (m + 1 : ℕ) * w → c ≤ b → ∃ p : Defs.Partition a c,
      cuts p = (Finset.Ioo 0 (m + 1)).image (fun i : ℕ => a + i * w) ∧
      upper f p - lower f p = w * (f c - f a) := by
  induction m with
  | zero =>
    intro c hc hb
    have e : a < c := by rw [hc]; simpa using hw
    refine ⟨.one e, by ext t; simp, ?_⟩
    obtain ⟨A, B⟩ := heights h le_rfl hb e.le
    change hi f a c * (c - a) - lo f a c * (c - a) = _
    rw [A, B, show c - a = w by rw [hc]; simp]
    ring
  | succ m ih =>
    intro c hc hb
    have hd : a + (m + 1 : ℕ) * w + w = c := by rw [hc]; push_cast; ring
    obtain ⟨p, P, Q⟩ := ih _ rfl (by linarith)
    generalize hD : a + (m + 1 : ℕ) * w = d at p P Q hd
    have e : d < c := by linarith
    refine ⟨p.join (.one e), ?_, ?_⟩
    · rw [cuts_join, cuts_one, P, Finset.union_empty, ← hD,
        show Finset.Ioo 0 (m + 1 + 1) = insert (m + 1) (Finset.Ioo 0 (m + 1)) by
          ext i; simp only [Finset.mem_Ioo, Finset.mem_insert]; omega,
        Finset.image_insert]
    · obtain ⟨A, B⟩ := heights h p.lt.le hb e.le
      rw [lower_join, upper_join]
      change upper f p + hi f d c * (c - d) - (lower f p + lo f d c * (c - d)) = _
      rw [A, B, show c - d = w by linarith]
      linarith

/-- The formula of the claim. -/
theorem gap {f : ℝ → ℝ} {a b : ℝ} (e : a < b) (h : MonotoneOn f (Icc a b)) (n : ℕ) (hn : 0 < n) :
    (∃ p : Defs.Partition a b, EqualPieces n p) ∧ ∀ p : Defs.Partition a b, EqualPieces n p →
      upper f p - lower f p = (b - a) * (f b - f a) / n := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_lt hn
  rw [zero_add] at *
  have N : (0 : ℝ) < (m + 1 : ℕ) := by positivity
  obtain ⟨p, P, Q⟩ := column (div_pos (sub_pos.2 e) N) h m b (by field_simp; ring) le_rfl
  refine ⟨⟨p, P⟩, fun q hq => ?_⟩
  obtain ⟨A, B⟩ := sums_eq (Classes.increasing e h).1 q p (hq.trans P.symm)
  rw [A, B, Q]
  ring

/-- The claim `m1`. -/
theorem certificate :
    -- on each piece the small box between the sums reaches from the height at the left end to the
    -- height at the right end
    (∀ (f : ℝ → ℝ) (a b : ℝ), MonotoneOn f (Icc a b) → ∀ x y, a ≤ x → x ≤ y → y ≤ b →
      lo f x y = f x ∧ hi f x y = f y) ∧
    -- the exact difference of the sums for `n` equal pieces, and there is such a cutting
    (∀ (f : ℝ → ℝ) (a b : ℝ), a < b → MonotoneOn f (Icc a b) → ∀ n : ℕ, 0 < n →
      (∃ p : Defs.Partition a b, EqualPieces n p) ∧ ∀ p : Defs.Partition a b, EqualPieces n p →
        upper f p - lower f p = (b - a) * (f b - f a) / n) ∧
    -- one hour, from 0 to 120 kilometres an hour, however the speed grew
    (∀ f : ℝ → ℝ, MonotoneOn f (Icc 0 1) → f 0 = 0 → f 1 = 120 →
      (∀ p : Defs.Partition 0 1, EqualPieces 60 p → upper f p - lower f p = 2) ∧
      ∀ p : Defs.Partition 0 1, EqualPieces 3600 p → upper f p - lower f p = 1 / 30) := by
  refine ⟨fun f a b h x y l e r => heights h l r e, fun f a b e h n hn => gap e h n hn,
    fun f h h0 h1 => ⟨fun p hp => ?_, fun p hp => ?_⟩⟩
  · rw [(gap one_pos h 60 (by norm_num)).2 p hp, h0, h1]; norm_num
  · rw [(gap one_pos h 3600 (by norm_num)).2 p hp, h0, h1]; norm_num

end Arche.Developments.BrokenMilometer.Claim1
