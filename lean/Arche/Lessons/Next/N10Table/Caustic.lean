import Arche.Lessons.Next.N10Table.FocalProduct

/-!
# What a reflected ray never forgets

Certificate for `geo.table.caustic.proof`. That the mirror exchanges the directions to the two foci comes
from `Conics/Reflection.lean`.
-/

namespace Arche.Lessons.Next.N10Table.Caustic
open EuclideanGeometry
open Arche.Lessons.Conics
open Arche.Lessons.Conics.Focal (Plane ellipse)
open Arche.Lessons.Conics.Reflection (tangent h self_mem)
open SharedB
open FocalProduct (k)

/-- Step 1. For a line through `P` the number `k` is `⟨F₁ - P, n⟩ ⟨F₂ - P, n⟩`. -/
theorem step_one {c u v w : ℝ} {P : Plane} (hP : P ∈ Line u v w) :
    k c u w = ((c - P 0) * u + (0 - P 1) * v) * ((-c - P 0) * u + (0 - P 1) * v) := by
  have hP : u * P 0 + v * P 1 = w := hP
  rw [show (c - P 0) * u + (0 - P 1) * v = c * u - w by rw [← hP]; ring,
    show (-c - P 0) * u + (0 - P 1) * v = -c * u - w by rw [← hP]; ring, k]
  ring

/-- The first half of step 2. With `d₁ = |F₁ - P|` and `d₂ = |F₂ - P|` the mirror image of `d₂ (F₁ - P)`
in the tangent is `-d₁ (F₂ - P)`: the mirror image in the normal exchanges `f₁` and `f₂`. -/
theorem exchange {a b c : ℝ} (hb : 0 < b) (hab : b ≤ a) (hc : 0 ≤ c) (hc2 : c ^ 2 = a ^ 2 - b ^ 2)
    {P : Plane} (hP : P ∈ ellipse a b) : ∃ d₁ d₂ : ℝ, 0 < d₁ ∧ 0 < d₂ ∧
      d₂ * ((c - P 0) - 2 * σ a b P (c - P 0) (0 - P 1) * (P 0 / a ^ 2)) = -d₁ * (-c - P 0) ∧
      d₂ * ((0 - P 1) - 2 * σ a b P (c - P 0) (0 - P 1) * (P 1 / b ^ 2)) = -d₁ * (0 - P 1) := by
  have : Nonempty (tangent a b P) := ⟨⟨P, self_mem hP⟩⟩
  have ha : 0 < a := hb.trans_le hab
  have eP : h a b P P = 1 := self_mem hP
  obtain ⟨seg, -, side⟩ := Reflection.step_four hb hab hc hc2 hP
  have dm := dist_reflection_eq_of_mem (tangent a b P) (self_mem hP) !₂[c, 0]
  set F' := reflection (tangent a b P) !₂[c, 0] with hF'
  have f1 : h a b P !₂[c, 0] < 1 := Reflection.step_three hb hab hc2 rfl hP
  have f2 : h a b P !₂[-c, 0] < 1 := Reflection.step_three hb hab hc2 (by ring) hP
  have p1 : 0 < dist P !₂[c, 0] := dist_pos.2 fun e => by rw [← e, eP] at f1; exact lt_irrefl _ f1
  have p2 : 0 < dist P !₂[-c, 0] := dist_pos.2 fun e => by rw [← e, eP] at f2; exact lt_irrefl _ f2
  refine ⟨_, _, p1, p2, ?_⟩
  -- the coordinates of the mirror image
  have co : F' = !₂[c - 2 * ((h a b P !₂[c, 0] - 1) / κ a b P) * (P 0 / a ^ 2),
      0 - 2 * ((h a b P !₂[c, 0] - 1) / κ a b P) * (P 1 / b ^ 2)] := by
    rw [hF', ← mirror_eq, mirror_apply hP]; rfl
  have es : (h a b P !₂[c, 0] - 1) / κ a b P = σ a b P (c - P 0) (0 - P 1) := by
    unfold σ; congr 1
    rw [← eP]; unfold h
    change P 0 * c / a ^ 2 + P 1 * 0 / b ^ 2 - _ = _
    ring
  rw [es] at co
  set s' := σ a b P (c - P 0) (0 - P 1)
  have F0 : F' 0 = c - 2 * s' * (P 0 / a ^ 2) := by rw [co]; rfl
  have F1 : F' 1 = 0 - 2 * s' * (P 1 / b ^ 2) := by rw [co]; rfl
  -- `P` is between `F₂` and `F₁'`, so the two vectors have opposite directions
  obtain ⟨s, t, hs, ht, hst, e⟩ := seg
  have e0 : s * (-c - P 0) + t * (F' 0 - P 0) = 0 := by
    have : s * -c + t * F' 0 = P 0 := by rw [← e]; rfl
    linear_combination this - P 0 * hst
  have e1 : s * (0 - P 1) + t * (F' 1 - P 1) = 0 := by
    have : s * 0 + t * F' 1 = P 1 := by rw [← e]; rfl
    linear_combination this - P 1 * hst
  have len : s * dist P !₂[-c, 0] = t * dist P !₂[c, 0] := by
    rw [← dm, ← sq_eq_sq₀ (by positivity) (by positivity), mul_pow, mul_pow, Focal.dist_sq, dist_sq2]
    linear_combination (s * (-c - P 0) - t * (F' 0 - P 0)) * e0
      + (s * (0 - P 1) - t * (F' 1 - P 1)) * e1
  set d₁ := dist P !₂[c, 0]
  set d₂ := dist P !₂[-c, 0]
  have t0 : 0 < t := by
    refine lt_of_le_of_ne ht fun h0 => ?_
    rw [← h0] at len hst
    have : s = 1 := by linarith
    rw [this] at len; linarith
  refine ⟨mul_left_cancel₀ t0.ne' ?_, mul_left_cancel₀ t0.ne' ?_⟩
  · linear_combination d₂ * e0 - (-c - P 0) * len - t * d₂ * F0
  · linear_combination d₂ * e1 - (0 - P 1) * len - t * d₂ * F1

/-- Step 2. The mirror image of a line through `P` in the tangent at `P` has the same number `k`. -/
theorem step_two {a b c : ℝ} (hb : 0 < b) (hab : b ≤ a) (hc : 0 ≤ c) (hc2 : c ^ 2 = a ^ 2 - b ^ 2)
    {P : Plane} (hP : P ∈ ellipse a b) {u v w u' v' w' : ℝ} (n : u ^ 2 + v ^ 2 = 1)
    (n' : u' ^ 2 + v' ^ 2 = 1) (hL : P ∈ Line u v w)
    (e : mirror a b P '' Line u v w = Line u' v' w') : k c u' w' = k c u w := by
  obtain ⟨d₁, d₂, p1, p2, e0, e1⟩ := exchange hb hab hc hc2 hP
  have hk := (κ_pos hP).ne'
  have hL' : P ∈ mirror a b P '' Line u v w := by rwa [mem_mirror hP, mirror_self hP]
  -- take the mirror image of the normal vector
  have m := mirror_Line hP u v w
  have mu := mirror_unit hP u v
  rw [m] at hL'
  have same : k c u' w' = k c (u - 2 * σ a b P u v * (P 0 / a ^ 2)) (w - 2 * σ a b P u v) := by
    obtain ⟨h1, -, h3⟩ := Line_unit (mu.trans n) n' (m.symm.trans e)
    rw [FocalProduct.k_eq, FocalProduct.k_eq, h1, h3]
  rw [same, step_one hL', step_one hL]
  set N₀ := P 0 / a ^ 2 with hN₀
  set N₁ := P 1 / b ^ 2 with hN₁
  have ks : κ a b P = N₀ ^ 2 + N₁ ^ 2 := rfl
  have s1 : σ a b P u v * κ a b P = u * N₀ + v * N₁ := div_mul_cancel₀ _ hk
  have s2 : σ a b P (c - P 0) (0 - P 1) * κ a b P = (c - P 0) * N₀ + (0 - P 1) * N₁ :=
    div_mul_cancel₀ _ hk
  set τ := σ a b P (c - P 0) (0 - P 1)
  set s := σ a b P u v
  -- the mirror keeps inner products
  have move (x y : ℝ) : x * (u - 2 * s * N₀) + y * (v - 2 * s * N₁)
      = x * u + y * v - 2 * s * (x * N₀ + y * N₁) := by ring
  have i1 : d₂ * ((c - P 0) * (u - 2 * s * N₀) + (0 - P 1) * (v - 2 * s * N₁))
      = -d₁ * ((-c - P 0) * u + (0 - P 1) * v) := by
    rw [move]
    linear_combination u * e0 + v * e1 + 2 * d₂ * s * s2 - 2 * d₂ * τ * s1
  have nn : d₁ * ((-c - P 0) * N₀ + (0 - P 1) * N₁) = d₂ * ((c - P 0) * N₀ + (0 - P 1) * N₁) := by
    rw [ks] at s2
    linear_combination N₀ * e0 + N₁ * e1 + 2 * d₂ * s2
  have i2 : d₁ * ((-c - P 0) * (u - 2 * s * N₀) + (0 - P 1) * (v - 2 * s * N₁))
      = -d₂ * ((c - P 0) * u + (0 - P 1) * v) := by
    rw [move]
    linear_combination u * e0 + v * e1 - 2 * s * nn + 2 * d₂ * s * s2 - 2 * d₂ * τ * s1
  have : d₁ * d₂ ≠ 0 := by positivity
  apply mul_left_cancel₀ this
  linear_combination ((-c - P 0) * (u - 2 * s * N₀) + (0 - P 1) * (v - 2 * s * N₁)) * d₁ * i1
    - d₁ * ((-c - P 0) * u + (0 - P 1) * v) * i2

/-- Step 3. All lines of a path have the same number `k`. -/
theorem step_three {a b c : ℝ} (hb : 0 < b) (hab : b ≤ a) (hc : 0 ≤ c) (hc2 : c ^ 2 = a ^ 2 - b ^ 2)
    {P : ℕ → Plane} (hP : IsPath a b P) {u v w : ℝ} (n : u ^ 2 + v ^ 2 = 1)
    (e : thru (P 0) (P 1) = Line u v w) (i : ℕ) {u' v' w' : ℝ} (n' : u' ^ 2 + v' ^ 2 = 1)
    (e' : thru (P i) (P (i + 1)) = Line u' v' w') : k c u' w' = k c u w := by
  induction i generalizing u' v' w' with
  | zero =>
    obtain ⟨h1, -, h3⟩ := Line_unit n n' (e.symm.trans e')
    rw [FocalProduct.k_eq, FocalProduct.k_eq, h1, h3]
  | succ i ih =>
    obtain ⟨x, y, z, m, f⟩ := exists_unit (hP.ne i)
    rw [← ih m f]
    refine step_two hb hab hc hc2 (hP.on (i + 1)) m n' (f ▸ right_mem _ _) ?_
    rw [← f, ← e']; exact (hP.bounce i).symm

/-- A line touches the ellipse with the half axes `a'`, `b'` and the same foci exactly if `k = b'²`. -/
theorem confocal_iff {a' b' c u v w : ℝ} (ha : 0 < a') (hb : 0 < b') (hc2 : c ^ 2 = a' ^ 2 - b' ^ 2)
    (n : u ^ 2 + v ^ 2 = 1) : IsTangent (a' ^ 2) (b' ^ 2) (Line u v w) ↔ k c u w = b' ^ 2 := by
  rw [FocalProduct.step_one_ellipse (by positivity) (by positivity) (by linarith),
    FocalProduct.k_eq, hc2]
  constructor <;> intro h
  · linear_combination b' ^ 2 * n - h
  · linear_combination b' ^ 2 * n - h

/-- If the first line of a path touches an ellipse with the same foci, all lines do. -/
theorem all_touch {a b a' b' c : ℝ} (hb : 0 < b) (hab : b ≤ a) (hc : 0 ≤ c)
    (hc2 : c ^ 2 = a ^ 2 - b ^ 2) (ha' : 0 < a') (hb' : 0 < b') (hc2' : c ^ 2 = a' ^ 2 - b' ^ 2)
    {P : ℕ → Plane} (hP : IsPath a b P) (h0 : IsTangent (a' ^ 2) (b' ^ 2) (thru (P 0) (P 1))) (i : ℕ) :
    IsTangent (a' ^ 2) (b' ^ 2) (thru (P i) (P (i + 1))) := by
  obtain ⟨u, v, w, n, e⟩ := exists_unit (hP.ne 0)
  obtain ⟨u', v', w', n', e'⟩ := exists_unit (hP.ne i)
  rw [e] at h0
  rw [e', confocal_iff ha' hb' hc2' n', step_three hb hab hc hc2 hP n e i n' e']
  exact (confocal_iff ha' hb' hc2' n).1 h0

/-- geo.table.caustic.proof. The number `k` of a line and its mirror image; the paths of a ball, and the
three cases. -/
theorem caustic {a b : ℝ} (hb : 0 < b) (hab : b < a) :
    let c := √(a ^ 2 - b ^ 2)
    let F₁ : Plane := !₂[c, 0]
    let F₂ : Plane := !₂[-c, 0]
    (∀ P ∈ ellipse a b, ∀ u v w u' v' w' : ℝ, u ^ 2 + v ^ 2 = 1 → u' ^ 2 + v' ^ 2 = 1 →
      P ∈ Line u v w → mirror a b P '' Line u v w = Line u' v' w' → k c u' w' = k c u w) ∧
    ∀ P : ℕ → Plane, IsPath a b P → ∃ K : ℝ,
      (∀ i, ∀ u v w : ℝ, u ^ 2 + v ^ 2 = 1 → thru (P i) (P (i + 1)) = Line u v w → k c u w = K) ∧
      (0 < K → ∃ a' b', 0 < a' ∧ 0 < b' ∧
        ellipse a' b' = {X | dist X F₁ + dist X F₂ = 2 * a'} ∧
        ∀ i, IsTangent (a' ^ 2) (b' ^ 2) (thru (P i) (P (i + 1)))) ∧
      (K < 0 → ∀ i, F₁ ∉ thru (P i) (P (i + 1)) ∧ F₂ ∉ thru (P i) (P (i + 1)) ∧
        ∃ X ∈ segment ℝ F₂ F₁, X ∈ thru (P i) (P (i + 1))) ∧
      (K = 0 → ∀ i, F₁ ∈ thru (P i) (P (i + 1)) ∨ F₂ ∈ thru (P i) (P (i + 1))) := by
  intro c F₁ F₂
  have hc : 0 < c := Real.sqrt_pos.2 (by nlinarith)
  have hc2 : c ^ 2 = a ^ 2 - b ^ 2 := Real.sq_sqrt (by nlinarith)
  refine ⟨fun P hP u v w u' v' w' n n' hL e => step_two hb hab.le hc.le hc2 hP n n' hL e, ?_⟩
  intro P hP
  obtain ⟨u, v, w, n, e⟩ := exists_unit (hP.ne 0)
  have same (i) (u' v' w' : ℝ) (n' : u' ^ 2 + v' ^ 2 = 1)
      (e' : thru (P i) (P (i + 1)) = Line u' v' w') : k c u' w' = k c u w :=
    step_three hb hab.le hc.le hc2 hP n e i n' e'
  refine ⟨k c u w, same, fun h => ?_, fun h i => ?_, fun h i => ?_⟩
  · refine ⟨√(k c u w + c ^ 2), √(k c u w), Real.sqrt_pos.2 (by positivity), Real.sqrt_pos.2 h, ?_⟩
    have key := fun u' v' w' (n' : u' ^ 2 + v' ^ 2 = 1) (e : k c u' w' = k c u w) =>
      ((FocalProduct.focal_product (w := w') hc n').2.1 (by change 0 < k c u' w'; rwa [e])
        √(k c u w + c ^ 2) √(k c u w) (Real.sqrt_pos.2 (by positivity)) (Real.sqrt_pos.2 h)).2
        (by rw [← e]; exact ⟨rfl, rfl⟩)
    refine ⟨(key u v w n rfl).1, fun i => ?_⟩
    obtain ⟨u', v', w', n', e'⟩ := exists_unit (hP.ne i)
    rw [e']; exact (key u' v' w' n' (same i u' v' w' n' e')).2
  · obtain ⟨u', v', w', n', e'⟩ := exists_unit (hP.ne i)
    rw [e']
    exact (FocalProduct.focal_product (w := w') hc n').1.2.2.1.1
      (by change k c u' w' < 0; rwa [same i u' v' w' n' e'])
  · obtain ⟨u', v', w', n', e'⟩ := exists_unit (hP.ne i)
    rw [e']
    exact (FocalProduct.focal_product (w := w') hc n').2.2.2.1.1
      (by change k c u' w' = 0; rwa [same i u' v' w' n' e'])

end Arche.Lessons.Next.N10Table.Caustic
