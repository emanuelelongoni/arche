import Arche.Lessons.Next.N14Fixed.Shared
import Arche.Lessons.Next.N14Orbits.LimitSetBasics
import Arche.Lessons.RealLine.Sequences
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Tactic

/-! Three polynomials that touch the diagonal at `0`: one attracts, one repels, one does both. -/

namespace Arche.Lessons.Next.N14Fixed.FalseOne

open Filter Topology Polynomial Set Arche.Lessons.Next.N14Fixed.Shared
open Arche.Lessons.Next.N14Orbits.LimitSetBasics (fixed_of_tendsto)
open Arche.Lessons.RealLine.Sequences (monotoneLimits)

/-- `f(x) = x - x³`. -/
noncomputable def f : ℝ[X] := X - X ^ 3
/-- `g(x) = x + x³`. -/
noncomputable def g : ℝ[X] := X + X ^ 3
/-- `h(x) = x + x²`. -/
noncomputable def h : ℝ[X] := X + X ^ 2

theorem f_eval (x : ℝ) : f.eval x = x * (1 - x ^ 2) := by simp [f]; ring
theorem g_eval (x : ℝ) : g.eval x = x * (1 + x ^ 2) := by simp [g]; ring
theorem h_eval (x : ℝ) : h.eval x = x * (1 + x) := by simp [h]; ring

/-- All three have the fixed point `0` and no other. -/
theorem fixed_iff (x : ℝ) :
    (f.eval x = x ↔ x = 0) ∧ (g.eval x = x ↔ x = 0) ∧ (h.eval x = x ↔ x = 0) := by
  rw [f_eval, g_eval, h_eval]
  refine ⟨⟨fun e => ?_, fun e => by simp [e]⟩, ⟨fun e => ?_, fun e => by simp [e]⟩,
    ⟨fun e => ?_, fun e => by simp [e]⟩⟩
  · exact pow_eq_zero_iff (n := 3) (by norm_num) |>.1 (by linarith)
  · exact pow_eq_zero_iff (n := 3) (by norm_num) |>.1 (by linarith)
  · exact pow_eq_zero_iff (n := 2) (by norm_num) |>.1 (by linarith)

/-- All three have the derivative `1` at `0`. -/
theorem derivs : deriv (fun x => f.eval x) 0 = 1 ∧ deriv (fun x => g.eval x) 0 = 1 ∧
    deriv (fun x => h.eval x) 0 = 1 := by
  simp [f, g, h]

/-- An increasing orbit of a polynomial that stays below `b` converges to a fixed point. -/
theorem increasing_limit (P : ℝ[X]) {x b : ℝ}
    (hm : ∀ n : ℕ, (P.eval ·)^[n] x ≤ (P.eval ·)^[n + 1] x) (hb : ∀ n : ℕ, (P.eval ·)^[n] x ≤ b) :
    ∃ l, x ≤ l ∧ P.eval l = l ∧ Tendsto (fun n : ℕ => (P.eval ·)^[n] x) atTop (𝓝 l) := by
  have hmono := monotone_nat_of_le_succ hm
  have hbdd : BddAbove (range fun n : ℕ => (P.eval ·)^[n] x) := ⟨b, by rintro _ ⟨n, rfl⟩; exact hb n⟩
  have ht := (monotoneLimits _).1 hmono hbdd
  exact ⟨_, hmono.ge_of_tendsto ht 0, fixed_of_tendsto P.continuous ht, ht⟩

/-- A decreasing orbit of a polynomial that stays above `b` converges to a fixed point. -/
theorem decreasing_limit (P : ℝ[X]) {x b : ℝ}
    (hm : ∀ n : ℕ, (P.eval ·)^[n + 1] x ≤ (P.eval ·)^[n] x) (hb : ∀ n : ℕ, b ≤ (P.eval ·)^[n] x) :
    ∃ l, l ≤ x ∧ P.eval l = l ∧ Tendsto (fun n : ℕ => (P.eval ·)^[n] x) atTop (𝓝 l) := by
  have hanti : Antitone (fun n : ℕ => (P.eval ·)^[n] x) := antitone_nat_of_succ_le hm
  have hbdd : BddBelow (range fun n : ℕ => (P.eval ·)^[n] x) := ⟨b, by rintro _ ⟨n, rfl⟩; exact hb n⟩
  have ht := (monotoneLimits _).2 hanti hbdd
  exact ⟨_, hanti.le_of_tendsto ht 0, fixed_of_tendsto P.continuous ht, ht⟩

/-- An orbit stays in a set that the map keeps. -/
theorem stays {T : ℝ → ℝ} {s : Set ℝ} (hT : ∀ y ∈ s, T y ∈ s) {x : ℝ} (hx : x ∈ s) (n : ℕ) :
    T^[n] x ∈ s := by
  induction n with
  | zero => exact hx
  | succ n ih => rw [Function.iterate_succ_apply']; exact hT _ ih

/-- `f` attracts from the right: the orbit decreases and stays between `x` and `0`. -/
theorem f_pos {x : ℝ} (h0 : 0 < x) (h1 : x < 1) :
    Tendsto (fun n : ℕ => (f.eval ·)^[n] x) atTop (𝓝 0) := by
  have key : ∀ y ∈ Ioo (0 : ℝ) 1, 0 < f.eval y ∧ f.eval y < y := fun y hy => by
    have h2 : y ^ 2 < 1 := by nlinarith [hy.1, hy.2]
    rw [f_eval]
    exact ⟨mul_pos hy.1 (by linarith), by nlinarith [hy.1, pow_pos hy.1 2]⟩
  have hs := stays (T := (f.eval ·)) (s := Ioo 0 1)
    (fun y hy => ⟨(key y hy).1, (key y hy).2.trans hy.2⟩) ⟨h0, h1⟩
  obtain ⟨l, -, hl, ht⟩ := decreasing_limit f
    (fun n => by rw [Function.iterate_succ_apply']; exact (key _ (hs n)).2.le)
    (fun n => (hs n).1.le)
  rwa [(fixed_iff l).1.1 hl] at ht

/-- `f` attracts from the left: the orbit increases and stays between `x` and `0`. -/
theorem f_neg {x : ℝ} (h0 : x < 0) (h1 : -1 < x) :
    Tendsto (fun n : ℕ => (f.eval ·)^[n] x) atTop (𝓝 0) := by
  have key : ∀ y ∈ Ioo (-1 : ℝ) 0, f.eval y < 0 ∧ y < f.eval y := fun y hy => by
    have h2 : y ^ 2 < 1 := by nlinarith [hy.1, hy.2]
    have h3 : 0 < y ^ 2 := by nlinarith [hy.2]
    rw [f_eval]
    exact ⟨mul_neg_of_neg_of_pos hy.2 (by linarith), by nlinarith [hy.2]⟩
  have hs := stays (T := (f.eval ·)) (s := Ioo (-1) 0)
    (fun y hy => ⟨hy.1.trans (key y hy).2, (key y hy).1⟩) ⟨h1, h0⟩
  obtain ⟨l, -, hl, ht⟩ := increasing_limit f
    (fun n => by rw [Function.iterate_succ_apply']; exact (key _ (hs n)).2.le)
    (fun n => (hs n).2.le)
  rwa [(fixed_iff l).1.1 hl] at ht

theorem f_attracts {x : ℝ} (hx : |x| < 1) :
    Tendsto (fun n : ℕ => (f.eval ·)^[n] x) atTop (𝓝 0) := by
  obtain ⟨h1, h2⟩ := abs_lt.1 hx
  rcases lt_trichotomy x 0 with h0 | rfl | h0
  · exact f_neg h0 h1
  · have : ∀ n : ℕ, (f.eval ·)^[n] (0 : ℝ) = 0 :=
      Function.iterate_fixed ((fixed_iff 0).1.2 rfl)
    simp only [this]; exact tendsto_const_nhds
  · exact f_pos h0 h2

/-- `g` repels: a bounded orbit would converge to a fixed point different from `0`. -/
theorem g_unbounded {x : ℝ} (hx : x ≠ 0) (b : ℝ) : ∃ n : ℕ, b < |(g.eval ·)^[n] x| := by
  by_contra hcon
  push Not at hcon
  rcases lt_or_gt_of_ne hx with h0 | h0
  · have key : ∀ y < 0, g.eval y < y := fun y hy => by
      rw [g_eval]; nlinarith [pow_pos (neg_pos.2 hy) 3]
    have hs := stays (T := (g.eval ·)) (s := Iio 0) (fun y hy => (key y hy).trans hy) h0
    obtain ⟨l, hlx, hl, -⟩ := decreasing_limit g (b := -b)
      (fun n => by rw [Function.iterate_succ_apply']; exact (key _ (hs n)).le)
      (fun n => (abs_le.1 (hcon n)).1)
    rw [(fixed_iff l).2.1.1 hl] at hlx
    exact absurd h0 hlx.not_gt
  · have key : ∀ y > 0, y < g.eval y := fun y hy => by
      rw [g_eval]; nlinarith [pow_pos hy 3]
    have hs := stays (T := (g.eval ·)) (s := Ioi 0) (fun y hy => lt_trans (Set.mem_Ioi.1 hy) (key y hy)) h0
    obtain ⟨l, hlx, hl, -⟩ := increasing_limit g
      (fun n => by rw [Function.iterate_succ_apply']; exact (key _ (hs n)).le)
      (fun n => (abs_le.1 (hcon n)).2)
    rw [(fixed_iff l).2.1.1 hl] at hlx
    exact absurd h0 hlx.not_gt

theorem g_repelling : Repelling (g.eval ·) 0 := by
  refine ⟨1, one_pos, fun x hx hx1 => ?_⟩
  obtain ⟨n, hn⟩ := g_unbounded hx 1
  rw [Real.dist_eq, sub_zero] at hx1
  refine ⟨n, Nat.one_le_iff_ne_zero.2 ?_, by rw [Real.dist_eq, sub_zero]; exact hn.le⟩
  rintro rfl
  exact absurd hx1 (by simpa using hn.le)

/-- A convergent orbit is bounded, so no start except `0` is attracted by `g`. -/
theorem g_not_attracting : ¬ Attracting (g.eval ·) 0 := by
  rintro ⟨δ, hδ, h⟩
  have ht := h (δ / 2) (by rw [Real.dist_eq, sub_zero, abs_of_pos (half_pos hδ)]; linarith)
  obtain ⟨b, hb⟩ := ht.abs.bddAbove_range
  obtain ⟨n, hn⟩ := g_unbounded (half_pos hδ).ne' b
  exact absurd (hb ⟨n, rfl⟩) hn.not_ge

/-- `h` attracts from the left. -/
theorem h_left {x : ℝ} (h1 : -1 < x) (h0 : x < 0) :
    Tendsto (fun n : ℕ => (h.eval ·)^[n] x) atTop (𝓝 0) := by
  have key : ∀ y ∈ Ioo (-1 : ℝ) 0, h.eval y < 0 ∧ y < h.eval y := fun y hy => by
    rw [h_eval]
    exact ⟨mul_neg_of_neg_of_pos hy.2 (by linarith [hy.1]), by nlinarith [hy.2]⟩
  have hs := stays (T := (h.eval ·)) (s := Ioo (-1) 0)
    (fun y hy => ⟨hy.1.trans (key y hy).2, (key y hy).1⟩) ⟨h1, h0⟩
  obtain ⟨l, -, hl, ht⟩ := increasing_limit h
    (fun n => by rw [Function.iterate_succ_apply']; exact (key _ (hs n)).2.le)
    (fun n => (hs n).2.le)
  rwa [(fixed_iff l).2.2.1 hl] at ht

/-- `h` repels on the right: the orbit increases without a bound. -/
theorem h_right {x : ℝ} (h0 : 0 < x) :
    StrictMono (fun n : ℕ => (h.eval ·)^[n] x) ∧
      Tendsto (fun n : ℕ => (h.eval ·)^[n] x) atTop atTop := by
  have key : ∀ y > 0, y < h.eval y := fun y hy => by rw [h_eval]; nlinarith
  have hs := stays (T := (h.eval ·)) (s := Ioi 0) (fun y hy => lt_trans (Set.mem_Ioi.1 hy) (key y hy)) h0
  have hm : StrictMono (fun n : ℕ => (h.eval ·)^[n] x) := strictMono_nat_of_lt_succ fun n => by
    rw [Function.iterate_succ_apply']; exact key _ (hs n)
  refine ⟨hm, tendsto_atTop_atTop_of_monotone hm.monotone fun b => ?_⟩
  by_contra hcon
  push Not at hcon
  obtain ⟨l, hlx, hl, -⟩ := increasing_limit h (fun n => (hm n.lt_succ_self).le)
    (fun n => (hcon n).le)
  rw [(fixed_iff l).2.2.1 hl] at hlx
  exact absurd h0 hlx.not_gt

/-- **top.fixed.false-one.witness**. The claim is false, and the three polynomials have all the
properties stated in the example. -/
theorem false_one :
    (¬ ∀ P Q : ℝ[X], P.eval 0 = 0 → Q.eval 0 = 0 →
      deriv (fun x => P.eval x) 0 = deriv (fun x => Q.eval x) 0 →
      Attracting (P.eval ·) 0 → Attracting (Q.eval ·) 0) ∧
    (∀ x : ℝ, f.eval x = x - x ^ 3 ∧ g.eval x = x + x ^ 3 ∧ h.eval x = x + x ^ 2) ∧
    (∀ x : ℝ, (f.eval x = x ↔ x = 0) ∧ (g.eval x = x ↔ x = 0) ∧ (h.eval x = x ↔ x = 0)) ∧
    (deriv (fun x => f.eval x) 0 = 1 ∧ deriv (fun x => g.eval x) 0 = 1 ∧
      deriv (fun x => h.eval x) 0 = 1) ∧
    (∀ x : ℝ, |x| < 1 → Tendsto (fun n : ℕ => (f.eval ·)^[n] x) atTop (𝓝 0)) ∧
    (Repelling (g.eval ·) 0 ∧ ¬ Attracting (g.eval ·) 0) ∧
    (∀ x : ℝ, -1 < x → x < 0 → Tendsto (fun n : ℕ => (h.eval ·)^[n] x) atTop (𝓝 0)) ∧
    (∀ x : ℝ, 0 < x → StrictMono (fun n : ℕ => (h.eval ·)^[n] x) ∧
      Tendsto (fun n : ℕ => (h.eval ·)^[n] x) atTop atTop) := by
  refine ⟨fun H => g_not_attracting (H f g ((fixed_iff 0).1.2 rfl) ((fixed_iff 0).2.1.2 rfl)
      (derivs.1.trans derivs.2.1.symm) ⟨1, one_pos, fun x hx => f_attracts ?_⟩),
    fun x => by simp [f, g, h], fixed_iff, derivs, fun x => f_attracts,
    ⟨g_repelling, g_not_attracting⟩, fun x => h_left, fun x => h_right⟩
  rwa [Real.dist_eq, sub_zero] at hx

end Arche.Lessons.Next.N14Fixed.FalseOne
