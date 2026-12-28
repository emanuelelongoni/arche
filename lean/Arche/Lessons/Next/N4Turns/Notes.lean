import Mathlib
import Arche.Lessons.Next.N4Turns.CircleIntegers

/-!
How a finite number of positions decides the growth of a lift, and why without a bound on the speed
it does not.
-/

open scoped unitInterval Real
noncomputable section
namespace Arche.Lessons.Next.N4Turns.Notes
open Arche.Lessons.Loops Lifting CircleIntegers

lemma e_half : e (1/2) = -1 := by
  unfold e; rw [show 1/2*(2*π) = π by ring,epi]

lemma e_neg_half : e (-(1/2)) = -1 := by
  rw [show (-(1/2) : ℝ) = 1/2 - 1 by norm_num,esub,e_half,e1,div_one]

/-- In `(-1/2,1/2)` there is at most one number with a given value of `e`. -/
lemma small_unique {x y : ℝ} (hx : x ∈ Set.Ioo (-(1/2)) (1/2)) (hy : y ∈ Set.Ioo (-(1/2)) (1/2))
    (h : e x = e y) : x = y := by
  obtain ⟨n,hn⟩ := (integral (a := x - y)).mp (by rw [esub,h,div_self'])
  have lo : (-1 : ℝ) < n := by linarith [hx.1,hy.2]
  have hi : (n : ℝ) < 1 := by linarith [hx.2,hy.1]
  have : -1 < n := by exact_mod_cast lo
  have : n < 1 := by exact_mod_cast hi
  obtain rfl : n = 0 := by omega
  simpa [sub_eq_zero] using hn

/-- The number `ℓ z` of the statement exists: `Lifting.ell` is such a function. -/
lemma ell_spec (z : Circle) (hz : z ≠ -1) :
    ell z ∈ Set.Ioo (-(1/2) : ℝ) (1/2) ∧ e (ell z) = z :=
  ⟨(halfAngle hz).1,sectionE z⟩

variable {α : C(I,Circle)} {a : C(I,ℝ)}

/-- Step 1 for one interval: the lift stays within `1/2` of its first value. -/
lemma stays (lift : ∀ t, e (a t) = α t) {p q : I}
    (far : ∀ t, p ≤ t → t ≤ q → α t ≠ -α p) {t : I} (pt : p ≤ t) (tq : t ≤ q) :
    a t - a p ∈ Set.Ioo (-(1/2) : ℝ) (1/2) := by
  let h (t : I) := a t - a p
  have ch : Continuous h := by unfold h; fun_prop
  have h0 : h p = 0 := sub_self _
  -- `h` never has the value `1/2` or `-1/2`
  have miss (r : I) (pr : p ≤ r) (rt : r ≤ t) : e (h r) ≠ -1 := by
    unfold h
    rw [esub,lift,lift]
    intro H
    exact far r pr (rt.trans tq) (by rw [div_eq_iff_eq_mul.mp H,neg_one_mul])
  constructor
  · by_contra! H
    obtain ⟨r,hr,v⟩ := intermediate_value_Icc' pt ch.continuousOn
      (show -(1/2) ∈ Set.Icc (h t) (h p) from ⟨H,by rw [h0]; norm_num⟩)
    exact miss r hr.1 hr.2 (by rw [v,e_neg_half])
  · by_contra! H
    obtain ⟨r,hr,v⟩ := intermediate_value_Icc pt ch.continuousOn
      (show 1/2 ∈ Set.Icc (h p) (h t) from ⟨by rw [h0]; norm_num,H⟩)
    exact miss r hr.1 hr.2 (by rw [v,e_half])

/-- Step 1. -/
lemma partA (ℓ : Circle → ℝ) (hℓ : ∀ z, z ≠ -1 → ℓ z ∈ Set.Ioo (-(1/2) : ℝ) (1/2) ∧ e (ℓ z) = z)
    (lift : ∀ t, e (a t) = α t) (N : ℕ) (s : ℕ → I) (s0 : s 0 = 0) (sN : s N = 1)
    (mono : ∀ k < N, s k < s (k+1))
    (far : ∀ k < N, ∀ t, s k ≤ t → t ≤ s (k+1) → α t ≠ -α (s k)) :
    a 1 - a 0 = ∑ k ∈ Finset.range N, ℓ (α (s (k+1)) / α (s k)) := by
  have piece (k) (hk : k ∈ Finset.range N) :
      ℓ (α (s (k+1)) / α (s k)) = a (s (k+1)) - a (s k) := by
    rw [Finset.mem_range] at hk
    have le := (mono k hk).le
    have ne : α (s (k+1)) / α (s k) ≠ -1 := fun H =>
      far k hk _ le le_rfl (by rw [div_eq_iff_eq_mul.mp H,neg_one_mul])
    refine small_unique (hℓ _ ne).1 (stays lift (far k hk) le le_rfl) ?_
    rw [(hℓ _ ne).2,esub,lift,lift]
  rw [Finset.sum_congr rfl piece,Finset.sum_range_sub (fun k => a (s k)),s0,sN]

/-- Step 2. -/
lemma partB (lift : ∀ t, e (a t) = α t) (N : ℕ) (s : ℕ → I) (L : ℝ) (hL : 0 ≤ L)
    (slow : ∀ t t' : I, |a t - a t'| ≤ L * |(t:ℝ) - t'|)
    (dense : (∀ k < N, (s (k+1) : ℝ) - s k < 1 / (2*L)) ∨ L = 0) :
    ∀ k < N, ∀ t, s k ≤ t → t ≤ s (k+1) → α t ≠ -α (s k) := by
  intro k hk t lo hi H
  have lo' : (s k : ℝ) ≤ t := lo
  have hi' : (t : ℝ) ≤ s (k+1) := hi
  have small : |a t - a (s k)| < 1/2 := by
    refine (slow t (s k)).trans_lt ?_
    rw [abs_of_nonneg (sub_nonneg.mpr lo')]
    refine (mul_le_mul_of_nonneg_left (sub_le_sub_right hi' _) hL).trans_lt ?_
    rcases dense with d | rfl
    · rcases hL.eq_or_lt with rfl | pos
      · norm_num
      · have := (lt_div_iff₀ (by positivity : 0 < 2*L)).mp (d k hk)
        linarith
    · norm_num
  have val : e (a t - a (s k)) = e (1/2) := by
    rw [esub,lift,lift,H,neg_div,div_self',e_half]
  -- a number with the value `-1` differs from `1/2` by an integer
  obtain ⟨n,hn⟩ := (integral (a := a t - a (s k) - 1/2)).mp (by rw [esub,val,div_self'])
  rw [abs_lt] at small
  have l : (-1 : ℝ) < n := by linarith [small.1]
  have r : (n : ℝ) < 0 := by linarith [small.2]
  have : -1 < n := by exact_mod_cast l
  have : n < 0 := by exact_mod_cast r
  omega

/-- Step 3. -/
lemma partC {b : Circle} (γ : Path b b) (N : ℕ) (s : ℕ → I) (s0 : s 0 = 0) (sN : s N = 1)
    (mono : ∀ k < N, s k < s (k+1)) :
    ∃ β : Path b b, (∀ k ≤ N, β (s k) = γ (s k)) ∧ deg β = deg γ + 1 := by
  have hN : 0 < N := by
    rcases Nat.eq_zero_or_pos N with rfl | h
    · rw [s0] at sN; exact absurd sN zero_ne_one
    · exact h
  have pos : (0:ℝ) < s 1 := by
    have : s 0 < s 1 := mono 0 hN
    rw [s0] at this
    exact this
  -- one whole round before the time `s 1`, and then rest
  let u (t : I) : ℝ := if t.val ≤ s 1 then t.val / s 1 else 1
  have cu : Continuous u := continuous_if_le continuous_subtypeVal continuous_const
    (by fun_prop) continuousOn_const (fun t ht => by rw [ht,div_self pos.ne'])
  have u0 : u 0 = 0 := by simp [u]
  have ub (t : I) (ht : s 1 ≤ t) : u t = 1 := by
    unfold u
    split_ifs with h
    · rw [le_antisymm h ht,div_self pos.ne']
    · rfl
  have u1 : u 1 = 1 := ub 1 (s 1).property.2
  have late (k : ℕ) (h1 : 1 ≤ k) (hk : k ≤ N) : s 1 ≤ s k := by
    induction k, h1 using Nat.le_induction with
    | base => exact le_rfl
    | succ k h1 ih => exact (ih (by omega)).trans (mono k (by omega)).le
  let β : Path b b := ⟨⟨fun t => γ t * e (u t),by fun_prop⟩,by simp [u0],by simp [u1]⟩
  refine ⟨β,?_,?_⟩
  · intro k hk
    change γ (s k) * e (u (s k)) = γ (s k)
    rcases Nat.eq_zero_or_pos k with rfl | h
    · rw [s0,u0,e0,mul_one]
    · rw [ub _ (late k h hk),e1,mul_one]
  · have H := deg_eq β (a := fun t => CircleIntegers.lift γ t + u t) (by fun_prop)
      (fun t => by rw [eadd,e_lift]; rfl)
    rw [lift_one,lift_zero,u0,u1] at H
    have : (deg β : ℝ) = deg γ + 1 := by linarith
    exact_mod_cast this

/-- `top.turns.notes.proof`. Here `ℓ` is the function of the statement, `a` is a lift of `α`, and
`0 = s 0 < s 1 < … < s N = 1`. -/
theorem notes (ℓ : Circle → ℝ)
    (hℓ : ∀ z, z ≠ -1 → ℓ z ∈ Set.Ioo (-(1/2) : ℝ) (1/2) ∧ e (ℓ z) = z)
    (α : C(I,Circle)) (a : C(I,ℝ)) (lift : ∀ t, e (a t) = α t)
    (N : ℕ) (s : ℕ → I) (s0 : s 0 = 0) (sN : s N = 1) (mono : ∀ k < N, s k < s (k+1)) :
    ((∀ k < N, ∀ t, s k ≤ t → t ≤ s (k+1) → α t ≠ -α (s k)) →
      a 1 - a 0 = ∑ k ∈ Finset.range N, ℓ (α (s (k+1)) / α (s k))) ∧
    (∀ L : ℝ, 0 ≤ L → (∀ t t' : I, |a t - a t'| ≤ L * |(t:ℝ) - t'|) →
      ((∀ k < N, (s (k+1) : ℝ) - s k < 1 / (2*L)) ∨ L = 0) →
      ∀ k < N, ∀ t, s k ≤ t → t ≤ s (k+1) → α t ≠ -α (s k)) ∧
    (∀ (b : Circle) (γ : Path b b), (∀ t, γ t = α t) →
      ∃ β : Path b b, (∀ k ≤ N, β (s k) = α (s k)) ∧ deg β = deg γ + 1) := by
  refine ⟨partA ℓ hℓ lift N s s0 sN mono,fun L hL slow dense => partB lift N s L hL slow dense,?_⟩
  intro b γ hγ
  obtain ⟨β,h,d⟩ := partC γ N s s0 sN mono
  exact ⟨β,fun k hk => (h k hk).trans (hγ _),d⟩

end Arche.Lessons.Next.N4Turns.Notes
