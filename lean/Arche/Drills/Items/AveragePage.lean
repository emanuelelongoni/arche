import Mathlib

/-!
Certificates for the fixed drills of `library/drills/geo.affine.average.yaml`.

`P` is an affine space over the field `K`, with the space `V` of shifts (`AddTorsor V P`). Mathlib
writes `Q -ᵥ P` for the shift from `P` to `Q`, and `v +ᵥ P` for the point to which `v` carries `P`.
-/

set_option autoImplicit false

namespace Arche.Drills.Items.AveragePage

section Combinations

variable {K V P : Type*} [Field K] [AddCommGroup V] [Module K V] [AddTorsor V P]

/-- `l₁P₁ + ⋯ + lₙPₙ` calculated with the origin `O` and read as a shift:
`l₁(P₁ - O) + ⋯ + lₙ(Pₙ - O)`. -/
def combShift {n : ℕ} (O : P) (l : Fin n → K) (p : Fin n → P) : V :=
  ∑ i, l i • (p i -ᵥ O)

/-- `l₁P₁ + ⋯ + lₙPₙ` calculated with the origin `O` and read as a point:
`O + l₁(P₁ - O) + ⋯ + lₙ(Pₙ - O)`. -/
def comb {n : ℕ} (O : P) (l : Fin n → K) (p : Fin n → P) : P :=
  combShift O l p +ᵥ O

/-- Read as shifts, the results for two origins differ by the sum of the weights times the shift
between the origins. -/
theorem combShift_sub {n : ℕ} (O O' : P) (l : Fin n → K) (p : Fin n → P) :
    combShift O' l p - combShift O l p = -((∑ i, l i) • (O' -ᵥ O)) := by
  simp only [combShift, ← Finset.sum_sub_distrib, ← smul_sub, vsub_sub_vsub_cancel_left,
    ← Finset.sum_smul]
  rw [← smul_neg, neg_vsub_eq_vsub_rev]

/-- Read as points, they differ by `1 - (l₁ + ⋯ + lₙ)` times this shift. -/
theorem comb_vsub_comb {n : ℕ} (O O' : P) (l : Fin n → K) (p : Fin n → P) :
    comb O' l p -ᵥ comb O l p = (1 - ∑ i, l i) • (O' -ᵥ O) := by
  have h := combShift_sub O O' l p
  rw [comb, comb, vadd_vsub_vadd_comm, h, sub_smul, one_smul]
  abel

/-- With the sum `1` every origin gives the same point. -/
theorem comb_same {n : ℕ} {l : Fin n → K} (h : ∑ i, l i = 1) (p : Fin n → P) (O O' : P) :
    comb O l p = comb O' l p := by
  rw [← vsub_eq_zero_iff_eq, comb_vsub_comb, h, sub_self, zero_smul]

/-- With another sum any two different origins give different points. -/
theorem comb_ne {n : ℕ} {l : Fin n → K} (h : ∑ i, l i ≠ 1) (p : Fin n → P) {O O' : P}
    (hO : O ≠ O') : comb O l p ≠ comb O' l p := by
  rw [← vsub_ne_zero, comb_vsub_comb]
  exact smul_ne_zero (sub_ne_zero.2 h.symm) (vsub_ne_zero.2 hO)

/-- With the sum `0` every origin gives the same shift. -/
theorem combShift_same {n : ℕ} {l : Fin n → K} (h : ∑ i, l i = 0) (p : Fin n → P) (O O' : P) :
    combShift O l p = combShift O' l p := by
  rw [← sub_eq_zero, combShift_sub, h, zero_smul, neg_zero]

/-- With another sum any two different origins give different shifts. -/
theorem combShift_ne {n : ℕ} {l : Fin n → K} (h : ∑ i, l i ≠ 0) (p : Fin n → P) {O O' : P}
    (hO : O ≠ O') : combShift O l p ≠ combShift O' l p := by
  rw [← sub_ne_zero, combShift_sub]
  exact neg_ne_zero.2 (smul_ne_zero h (vsub_ne_zero.2 hO))

end Combinations

/-! ### Point, shift, or nothing? -/

/-- The formula `f` names the same moment on every scale `t ↦ at + b` with `a ≠ 0`: calculated with
the new numbers it gives the new number of the old result. -/
def SameMoment (f : ℝ → ℝ → ℝ → ℝ) : Prop :=
  ∀ a b : ℝ, a ≠ 0 → ∀ x y z : ℝ, f (a * x + b) (a * y + b) (a * z + b) = a * f x y z + b

/-- The numbers in front must add up to `1`, and this is enough. -/
theorem sameMoment_iff (l m n : ℝ) :
    SameMoment (fun x y z => l * x + m * y + n * z) ↔ l + m + n = 1 := by
  constructor
  · intro h
    have := h 1 1 one_ne_zero 0 0 0
    simp only at this
    linarith
  · intro h a b _ x y z
    simp only
    linear_combination b * h

/-- Drill `geo.affine.average/which-make-sense`. Options 1, 2 and 4 name the same moment on every
scale, options 0 and 3 do not. A formula `lx + my + nz` does so exactly when `l + m + n = 1`. The
difference `x - y` does not notice where the zero is, and on the scale `t ↦ at + b` it is multiplied by
`a`, as a length of time is. -/
theorem which_make_sense :
    (¬ SameMoment (fun x y _ => x + y) ∧ SameMoment (fun x y _ => 2 * y - x) ∧
      SameMoment (fun x y z => x + y - z) ∧ ¬ SameMoment (fun x y _ => x - y) ∧
      SameMoment (fun x _ z => 1 / 3 * x + 2 / 3 * z)) ∧
    (∀ l m n : ℝ, SameMoment (fun x y z => l * x + m * y + n * z) ↔ l + m + n = 1) ∧
    (∀ b x y : ℝ, (x + b) - (y + b) = x - y) ∧
    (∀ a b x y : ℝ, (a * x + b) - (a * y + b) = a * (x - y)) := by
  refine ⟨⟨fun h => ?_, ?_, ?_, fun h => ?_, ?_⟩, sameMoment_iff, fun b x y => by ring,
    fun a b x y => by ring⟩
  · have := h 1 1 one_ne_zero 0 0 0
    norm_num at this
  · intro a b _ x y z; ring
  · intro a b _ x y z; ring
  · have := h 1 1 one_ne_zero 0 0 0
    norm_num at this
  · intro a b _ x y z; ring

/-- Drill `geo.affine.average/which-c`, for points of any real affine space with more than one point,
in particular of a plane. `2P - 3Q + cR`, read as a point, is the same for all origins exactly for
`c = 2`; read as a shift, exactly for `c = 1`. For every other `c` any two different origins give
different results. -/
theorem which_c {V X : Type*} [AddCommGroup V] [Module ℝ V] [AddTorsor V X] [Nontrivial X]
    (P Q R : X) (c : ℝ) :
    ((∀ O O' : X, comb O ![2, -3, c] ![P, Q, R] = comb O' ![2, -3, c] ![P, Q, R]) ↔ c = 2) ∧
    ((∀ O O' : X, combShift O ![2, -3, c] ![P, Q, R] = combShift O' ![2, -3, c] ![P, Q, R]) ↔
      c = 1) ∧
    (c ≠ 2 → ∀ O O' : X, O ≠ O' →
      comb O ![2, -3, c] ![P, Q, R] ≠ comb O' ![2, -3, c] ![P, Q, R]) ∧
    (c ≠ 1 → ∀ O O' : X, O ≠ O' →
      combShift O ![2, -3, c] ![P, Q, R] ≠ combShift O' ![2, -3, c] ![P, Q, R]) ∧
    ((2 - 3 + 2 : ℝ) = 1 ∧ (2 - 3 + 1 : ℝ) = 0) := by
  have hs : ∑ i, ![2, -3, c] i = c - 1 := by
    simp only [Fin.sum_univ_three, Matrix.cons_val]; ring
  have h1 : c ≠ 2 → ∀ O O' : X, O ≠ O' →
      comb O ![2, -3, c] ![P, Q, R] ≠ comb O' ![2, -3, c] ![P, Q, R] := fun hc O O' h =>
    comb_ne (by rw [hs]; intro h; exact hc (by linarith)) _ h
  have h2 : c ≠ 1 → ∀ O O' : X, O ≠ O' →
      combShift O ![2, -3, c] ![P, Q, R] ≠ combShift O' ![2, -3, c] ![P, Q, R] := fun hc O O' h =>
    combShift_ne (by rw [hs]; intro h; exact hc (by linarith)) _ h
  obtain ⟨O, O', hO⟩ := exists_pair_ne X
  refine ⟨⟨fun h => ?_, fun h => comb_same (by rw [hs, h]; norm_num) _⟩,
    ⟨fun h => ?_, fun h => combShift_same (by rw [hs, h]; norm_num) _⟩, h1, h2, by norm_num⟩
  · by_contra hc; exact h1 hc O O' hO (h O O')
  · by_contra hc; exact h2 hc O O' hO (h O O')

/-- Drill `geo.affine.average/two-elements`, for points of any affine space over the field with two
elements. The weights `1, 1, 1` add up to `1`, and `P + Q + R` is the same point for every origin. The
weights `1, 1` add up to `0`: read as a point, `P + Q` is different for any two different origins, and
read as a shift it is the shift from `P` to `Q` for every origin. In coordinates `P + Q = Q - P`. -/
theorem two_elements {V X : Type*} [AddCommGroup V] [Module (ZMod 2) V] [AddTorsor V X]
    (P Q R : X) :
    ((1 + 1 + 1 : ZMod 2) = 1 ∧
      ∀ O O' : X, comb O ![(1 : ZMod 2), 1, 1] ![P, Q, R] = comb O' ![(1 : ZMod 2), 1, 1] ![P, Q, R]) ∧
    ((1 + 1 : ZMod 2) = 0 ∧
      ∀ O O' : X, O ≠ O' → comb O ![(1 : ZMod 2), 1] ![P, Q] ≠ comb O' ![(1 : ZMod 2), 1] ![P, Q]) ∧
    (∀ O : X, combShift O ![(1 : ZMod 2), 1] ![P, Q] = Q -ᵥ P) ∧
    (∀ p q : V, p + q = q - p) := by
  have h0 : ∑ i, ![(1 : ZMod 2), 1] i = 0 := by decide
  refine ⟨⟨by decide, comb_same (by decide) _⟩, ⟨by decide, fun O O' h => ?_⟩, fun O => ?_,
    fun p q => ?_⟩
  · exact comb_ne (by rw [h0]; decide) _ h
  · rw [combShift_same h0 _ O P]
    simp [combShift, Fin.sum_univ_two]
  · have : p + p = 0 := by
      rw [← two_smul (ZMod 2) p, show (2 : ZMod 2) = 0 from rfl, zero_smul]
    rw [eq_sub_iff_add_eq, add_right_comm, this, zero_add]

/-! ### Step by step -/

/-- Drill `geo.affine.average/two-classes`. Whatever the single results are: if `10` pupils have the
average `4` and `30` pupils the average `8`, then all `40` together have the average `7`. The two classes
carry the weights `10/40` and `30/40`, and the average of the two averages is `6`. There are such
results. -/
theorem two_classes :
    (∀ (r : Fin 10 → ℝ) (s : Fin 30 → ℝ), (∑ i, r i) / 10 = 4 → (∑ i, s i) / 30 = 8 →
      (∑ i, Sum.elim r s i) / Fintype.card (Fin 10 ⊕ Fin 30) = 7) ∧
    Fintype.card (Fin 10 ⊕ Fin 30) = 40 ∧
    (∀ (r : Fin 10 → ℝ) (s : Fin 30 → ℝ), (∑ i, Sum.elim r s i) / 40 =
      10 / 40 * ((∑ i, r i) / 10) + 30 / 40 * ((∑ i, s i) / 30)) ∧
    ((10 / 40 : ℝ) = 1 / 4 ∧ (30 / 40 : ℝ) = 3 / 4 ∧ (1 / 4 * 4 + 3 / 4 * 8 : ℝ) = 7 ∧
      ((4 + 8) / 2 : ℝ) = 6) ∧
    (∃ (r : Fin 10 → ℝ) (s : Fin 30 → ℝ), (∑ i, r i) / 10 = 4 ∧ (∑ i, s i) / 30 = 8) := by
  refine ⟨fun r s hr hs => ?_, by simp, fun r s => ?_, by norm_num,
    ⟨fun _ => 4, fun _ => 8, by norm_num, by norm_num⟩⟩
  · simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, Fintype.card_sum, Fintype.card_fin]
    push_cast
    linarith
  · simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr]
    ring

/-- Drill `geo.affine.average/way-back`. For every length `d > 0` of the road, the whole way `2d`
divided by the whole time `d/30 + d/60` is `40`. The way there takes twice as long as the way back, and
the shares of the time are `2/3` and `1/3`. For any number of parts with speeds `vᵢ` and times `tᵢ`, the
whole way divided by the whole time is the average of the speeds, weighted with the shares of the
time. -/
theorem way_back :
    (∀ d : ℝ, 0 < d → (d + d) / (d / 30 + d / 60) = 40 ∧ d / 30 = 2 * (d / 60) ∧
      d / 30 / (d / 30 + d / 60) = 2 / 3 ∧ d / 60 / (d / 30 + d / 60) = 1 / 3) ∧
    (2 / 3 * 30 + 1 / 3 * 60 : ℝ) = 40 ∧
    (∀ (n : ℕ) (v t : Fin n → ℝ),
      (∑ i, v i * t i) / (∑ i, t i) = ∑ i, t i / (∑ j, t j) * v i) := by
  refine ⟨fun d hd => ⟨?_, by ring, ?_, ?_⟩, by norm_num, fun n v t => ?_⟩
  · field_simp; norm_num
  · field_simp; norm_num
  · field_simp; norm_num
  · rw [Finset.sum_div]
    exact Finset.sum_congr rfl fun i _ => by ring

/-- Drill `geo.affine.average/three-corners`. `S = (2, 3)` and `D = (6, -9)`. The shifts from `S` to the
corners are `(-2, -3)`, `(4, -3)`, `(-2, 6)`, with the sum `0`. In the parallelogram `C, A, D, B` the side
from `C` to `A` is the side from `B` to `D`, the side from `C` to `B` is the side from `A` to `D`, the
diagonals `CD` and `AB` have the same midpoint, and `A`, `B`, `C` are not on one line. -/
theorem three_corners :
    let A : ℝ × ℝ := (0, 0)
    let B : ℝ × ℝ := (6, 0)
    let C : ℝ × ℝ := (0, 9)
    let S : ℝ × ℝ := (1 / 3 : ℝ) • A + (1 / 3 : ℝ) • B + (1 / 3 : ℝ) • C
    let D : ℝ × ℝ := A + B - C
    (S = (2, 3) ∧ D = (6, -9)) ∧
    (A - S = (-2, -3) ∧ B - S = (4, -3) ∧ C - S = (-2, 6) ∧ (A - S) + (B - S) + (C - S) = 0) ∧
    (A - C = D - B ∧ B - C = D - A ∧ midpoint ℝ C D = midpoint ℝ A B ∧
      AffineIndependent ℝ ![A, B, C]) := by
  intro A B C S D
  have hS : S = (2, 3) := by norm_num [S, A, B, C]
  have hD : D = (6, -9) := by norm_num [D, A, B, C]
  refine ⟨⟨hS, hD⟩, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hS]; norm_num [A, B, C]
  · rw [hD]; norm_num [A, B, C]
  · rw [hD]; norm_num [A, B, C]
  · rw [hD, midpoint_eq_smul_add, midpoint_eq_smul_add]; norm_num [A, B, C]
  · rw [affineIndependent_iff_not_collinear_set, collinear_iff_of_mem (p₀ := A) (by simp)]
    rintro ⟨v, hv⟩
    obtain ⟨r, hr⟩ := hv B (by simp)
    obtain ⟨t, ht⟩ := hv C (by simp)
    simp only [A, B, C, vadd_eq_add, Prod.ext_iff, Prod.fst_add, Prod.snd_add, Prod.smul_fst,
      Prod.smul_snd, smul_eq_mul, add_zero] at hr ht
    rcases mul_eq_zero.1 hr.2.symm with h | h
    · rw [h] at hr; norm_num at hr
    · rw [h] at ht; norm_num at ht

section Beyond

variable {V X : Type*} [AddCommGroup V] [Module ℝ V] [AddTorsor V X]

/-- `sA + tB` with `s + t = 1` is the point that Mathlib calls `lineMap A B t`. -/
theorem comb_pair (O A B : X) {s t : ℝ} (h : s + t = 1) :
    comb O ![s, t] ![A, B] = AffineMap.lineMap A B t := by
  rw [comb_same (by simpa [Fin.sum_univ_two] using h) _ O A]
  simp [comb, combShift, Fin.sum_univ_two, AffineMap.lineMap_apply]

/-- The point with the weight `t` at `B` lies beyond `B` exactly when `t > 1`. -/
theorem beyond_iff {A B : X} (h : A ≠ B) (t : ℝ) :
    Sbtw ℝ A B (AffineMap.lineMap A B t) ↔ 1 < t := by
  have inj := AffineMap.lineMap_injective ℝ h
  constructor
  · rintro ⟨⟨r, ⟨h0, h1⟩, hr⟩, -, hB⟩
    rw [AffineMap.lineMap_lineMap_right] at hr
    have e : r * t = 1 := inj (by rw [hr, AffineMap.lineMap_apply_one])
    have ht : t ≠ 1 := by rintro rfl; exact hB (AffineMap.lineMap_apply_one _ _).symm
    refine lt_of_le_of_ne ?_ ht.symm
    by_contra hlt
    push Not at hlt
    have hr0 : 0 < r := lt_of_le_of_ne h0 (by rintro rfl; norm_num at e)
    have := mul_pos hr0 (sub_pos.2 hlt)
    linarith
  · intro ht
    have h0 : 0 < t := by linarith
    refine ⟨⟨1 / t, ⟨by positivity, by rw [div_le_one h0]; exact ht.le⟩, ?_⟩, h.symm, fun hB => ?_⟩
    · rw [AffineMap.lineMap_lineMap_right, one_div_mul_cancel h0.ne', AffineMap.lineMap_apply_one]
    · have : (1 : ℝ) = t := inj (by rw [AffineMap.lineMap_apply_one]; exact hB)
      exact ht.ne this

/-- Drill `geo.affine.average/beyond`, for different points `A`, `B` of any real affine space, in
particular of a plane, and any origin. The point `E = 3/2 A - 1/2 B` is on the line `AB` beyond `A`: `A`
lies strictly between `B` and `E` (option 0). It is not beyond `B` (option 1), not between `A` and `B`,
ends included (option 2), and it is on the line (against option 3). It is `A + 1/2 (A - B)`.
For the notes: every `sA + tB` with `s + t = 1` is on the line; it is beyond `B` exactly when `t > 1`,
strictly between `A` and `B` exactly when both weights are positive, and beyond `A` exactly when the
weight of `B` is negative. -/
theorem beyond (A B : X) (h : A ≠ B) (O : X) :
    let E := comb O ![(3 / 2 : ℝ), -1 / 2] ![A, B]
    (Sbtw ℝ B A E ∧ ¬ Sbtw ℝ A B E ∧ ¬ Wbtw ℝ A E B ∧ E ∈ line[ℝ, A, B]) ∧
    (E = (1 / 2 : ℝ) • (A -ᵥ B) +ᵥ A) ∧
    (∀ s t : ℝ, s + t = 1 →
      let F := comb O ![s, t] ![A, B]
      F ∈ line[ℝ, A, B] ∧ (Sbtw ℝ A B F ↔ 1 < t) ∧ (Sbtw ℝ A F B ↔ 0 < s ∧ 0 < t) ∧
        (Sbtw ℝ B A F ↔ t < 0)) := by
  have g : ∀ t : ℝ, Sbtw ℝ B A (AffineMap.lineMap A B t) ↔ t < 0 := by
    intro t
    rw [← AffineMap.lineMap_apply_one_sub, beyond_iff h.symm]
    constructor <;> intro h <;> linarith
  intro E
  have hE : E = AffineMap.lineMap A B (-1 / 2 : ℝ) := comb_pair O A B (by norm_num)
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_, fun s t hst => ?_⟩
  · rw [hE, g]; norm_num
  · rw [hE, beyond_iff h]; norm_num
  · rw [hE, wbtw_lineMap_iff]
    rintro (h' | h')
    · exact h h'
    · exact absurd h'.1 (by norm_num)
  · rw [hE]; exact AffineMap.lineMap_mem_affineSpan_pair _ _ _
  · rw [hE, AffineMap.lineMap_apply, ← neg_vsub_eq_vsub_rev A B, smul_neg, ← neg_smul]
    norm_num
  · intro F
    have hF : F = AffineMap.lineMap A B t := comb_pair O A B hst
    rw [hF]
    refine ⟨AffineMap.lineMap_mem_affineSpan_pair _ _ _, beyond_iff h t, ?_, g t⟩
    rw [sbtw_lineMap_iff]
    constructor
    · rintro ⟨-, h1, h2⟩; exact ⟨by linarith, h1⟩
    · rintro ⟨h1, h2⟩; exact ⟨h, h2, by linarith⟩

end Beyond

/-! ### Is it an average? -/

/-- The plane. -/
abbrev Plane := ℝ × ℝ

/-- The square of the distance to `(0, 0)`. -/
def sq (v : Plane) : ℝ := v.1 ^ 2 + v.2 ^ 2

/-- Positive exactly when `R` is to the left when one goes from `P` to `Q`. -/
def left (P Q R : Plane) : ℝ := (Q.1 - P.1) * (R.2 - P.2) - (Q.2 - P.2) * (R.1 - P.1)

/-- The third corner of the triangle with equal sides on `PQ`, to the left when one goes from `P` to
`Q`. For `P = Q` this is `P`. That the formula is right is proved in `corner_iff`. -/
noncomputable def corner (P Q : Plane) : Plane :=
  (P.1 + (Q.1 - P.1) / 2 - √3 / 2 * (Q.2 - P.2), P.2 + (Q.2 - P.2) / 2 + √3 / 2 * (Q.1 - P.1))

/-- The one of the two that is nearer to `(0, 0)`, and `P` if they are equally near. -/
noncomputable def nearer (P Q : Plane) : Plane := if sq P ≤ sq Q then P else Q

/-- The result of the rule `F` moves along with every affine map of the plane to itself. -/
def MovesAlong (F : Plane → Plane → Plane) : Prop :=
  ∀ (f : Plane →ᵃ[ℝ] Plane) (P Q : Plane), F (f P) (f Q) = f (F P Q)

theorem sq_pos {v : Plane} (h : v ≠ 0) : 0 < sq v := by
  unfold sq
  by_contra hn
  apply h
  have h1 : v.1 = 0 := by nlinarith [sq_nonneg v.1, sq_nonneg v.2]
  have h2 : v.2 = 0 := by nlinarith [sq_nonneg v.1, sq_nonneg v.2]
  exact Prod.ext h1 h2

/-- `corner P Q` is the only point to the left of `PQ` whose distances to `P` and to `Q` are the
distance of `P` and `Q`. -/
theorem corner_iff {P Q : Plane} (h : P ≠ Q) (R : Plane) :
    (sq (R - P) = sq (Q - P) ∧ sq (R - Q) = sq (Q - P) ∧ 0 < left P Q R) ↔ R = corner P Q := by
  have h3 : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have h3' : 0 < √3 := by positivity
  have hv := sq_pos (sub_ne_zero.2 h.symm)
  obtain ⟨p, p'⟩ := P
  obtain ⟨q, q'⟩ := Q
  obtain ⟨r, r'⟩ := R
  simp only [sq, left, corner, Prod.mk_sub_mk, Prod.mk.injEq] at hv ⊢
  constructor
  · rintro ⟨h1, h2, hl⟩
    set N := (q - p) ^ 2 + (q' - p') ^ 2 with hN
    set L := (q - p) * (r' - p') - (q' - p') * (r - p) with hL
    have hd : (q - p) * (r - p) + (q' - p') * (r' - p') = N / 2 := by
      rw [hN] at h1 h2 ⊢; linarith
    have hL2 : L ^ 2 = (√3 / 2 * N) ^ 2 := by
      have : L ^ 2 = N * ((r - p) ^ 2 + (r' - p') ^ 2)
          - ((q - p) * (r - p) + (q' - p') * (r' - p')) ^ 2 := by rw [hL, hN]; ring
      rw [this, hd, h1]
      linear_combination (-(N ^ 2) / 4) * h3
    have hL' : L = √3 / 2 * N :=
      (pow_left_inj₀ hl.le (by positivity) two_ne_zero).1 hL2
    constructor
    · apply mul_left_cancel₀ hv.ne'
      have : N * (r - p) = (q - p) * (N / 2) - (q' - p') * L := by rw [← hd, hL, hN]; ring
      rw [hL'] at this
      linear_combination this
    · apply mul_left_cancel₀ hv.ne'
      have : N * (r' - p') = (q' - p') * (N / 2) + (q - p) * L := by rw [← hd, hL, hN]; ring
      rw [hL'] at this
      linear_combination this
  · rintro ⟨rfl, rfl⟩
    refine ⟨?_, ?_, ?_⟩
    · linear_combination (((q - p) ^ 2 + (q' - p') ^ 2) / 4) * h3
    · linear_combination (((q - p) ^ 2 + (q' - p') ^ 2) / 4) * h3
    · have : 0 < √3 / 2 * ((q - p) ^ 2 + (q' - p') ^ 2) := by positivity
      linarith

/-- The rules that move along are the averages with fixed weights. -/
theorem movesAlong_iff (F : Plane → Plane → Plane) :
    MovesAlong F ↔ ∃ l : ℝ, ∀ P Q, F P Q = l • P + (1 - l) • Q := by
  constructor
  · intro h
    have flat := h ((LinearMap.fst ℝ ℝ ℝ).smulRight ((1, 0) : Plane)).toAffineMap (0, 0) (1, 0)
    simp only [LinearMap.coe_toAffineMap, LinearMap.smulRight_apply, LinearMap.fst_apply,
      zero_smul, one_smul] at flat
    refine ⟨1 - (F (0, 0) (1, 0)).1, fun P Q => ?_⟩
    have := h (((LinearMap.fst ℝ ℝ ℝ).smulRight (Q - P)).toAffineMap +
      AffineMap.const ℝ Plane P) (0, 0) (1, 0)
    simp only [FunLike.coe_add, Pi.add_apply, AffineMap.const_apply, LinearMap.coe_toAffineMap,
      LinearMap.smulRight_apply, LinearMap.fst_apply, zero_smul, one_smul, zero_add,
      sub_add_cancel] at this
    rw [this]
    module
  · rintro ⟨l, hl⟩ f P Q
    have e : ∀ x, f x = f.linear x + f 0 := fun x => congrFun f.decomp x
    rw [hl, hl, e P, e Q, e (_ + _), map_add, map_smul, map_smul]
    module

/-- If `P ≠ Q`, a shift that carries the farther one of the two to `(0, 0)` changes which of them is
nearer. -/
theorem nearer_shift {P Q : Plane} (h : P ≠ Q) :
    (nearer P Q = P ∧ nearer (-Q + P) (-Q + Q) = -Q + Q) ∨
      (nearer P Q = Q ∧ nearer (-P + P) (-P + Q) = -P + P) := by
  have z : sq 0 = 0 := by simp [sq]
  by_cases hn : sq P ≤ sq Q
  · left
    have : 0 < sq (-Q + P) := sq_pos fun e => h (neg_add_eq_zero.1 e).symm
    refine ⟨ite_eq_left hn, ?_⟩
    rw [nearer, ite_eq_right]
    rw [neg_add_cancel, z]; exact not_le.2 this
  · right
    have : 0 < sq (-P + Q) := sq_pos fun e => h (neg_add_eq_zero.1 e)
    refine ⟨ite_eq_right hn, ?_⟩
    rw [nearer, ite_eq_left]
    rw [neg_add_cancel, z]; exact this.le

/-- Drill `geo.affine.average/which-rules`. The rules of options 0 and 2 move along with every affine
map of the plane, those of options 1 and 3 do not, and they already fail for an affine map that can be
undone. A rule moves along exactly when it is `lP + (1 - l)Q` with a fixed `l`; for option 0 this `l` is
`1` and nothing else, for option 2 it is `2/3` and nothing else.
For the notes: the map `(x, y) ↦ (x, 2y)` leaves `(0, 0)` and `(1, 0)` where they are and carries the
third corner to a point at another distance. And for any two different points, the shift that carries
the farther one to `(0, 0)` changes which of the two is nearer. -/
theorem which_rules :
    (MovesAlong (fun P _ => P) ∧ ¬ MovesAlong corner ∧
      MovesAlong (fun P Q => AffineMap.lineMap P Q (1 / 3 : ℝ)) ∧ ¬ MovesAlong nearer) ∧
    ((∃ (f : Plane ≃ᵃ[ℝ] Plane) (P Q : Plane), corner (f P) (f Q) ≠ f (corner P Q)) ∧
      (∃ (f : Plane ≃ᵃ[ℝ] Plane) (P Q : Plane), nearer (f P) (f Q) ≠ f (nearer P Q))) ∧
    (∀ F, MovesAlong F ↔ ∃ l : ℝ, ∀ P Q, F P Q = l • P + (1 - l) • Q) ∧
    (∀ l : ℝ, (∀ P Q : Plane, P = l • P + (1 - l) • Q) ↔ l = 1) ∧
    (∀ l : ℝ, (∀ P Q : Plane, AffineMap.lineMap P Q (1 / 3 : ℝ) = l • P + (1 - l) • Q) ↔
      l = 2 / 3) ∧
    (∃ f : Plane ≃ᵃ[ℝ] Plane, (∀ x y, f (x, y) = (x, 2 * y)) ∧
      sq (f (corner (0, 0) (1, 0)) - f (0, 0)) ≠ sq (f (1, 0) - f (0, 0))) ∧
    (∀ P Q : Plane, P ≠ Q →
      (nearer P Q = P ∧ nearer (-Q + P) (-Q + Q) = -Q + Q) ∨
      (nearer P Q = Q ∧ nearer (-P + P) (-P + Q) = -P + P)) := by
  have h3 : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have h3' : 0 < √3 := by positivity
  let f : Plane ≃ᵃ[ℝ] Plane := (LinearEquiv.prodCongr (LinearEquiv.refl ℝ ℝ)
    (LinearEquiv.smulOfNeZero ℝ ℝ (2 : ℝ) two_ne_zero)).toAffineEquiv
  have hf : ∀ x y, f (x, y) = (x, 2 * y) := fun x y => rfl
  have c : corner (0, 0) (1, 0) = (1 / 2, √3 / 2) := by simp [corner]
  have h1 : corner (f (0, 0)) (f (1, 0)) ≠ f (corner (0, 0) (1, 0)) := by
    rw [hf, hf, mul_zero, c, hf]
    intro h
    have := congrArg Prod.snd h
    simp only at this
    linarith
  have h2 : nearer (AffineEquiv.constVAdd ℝ Plane (-(1, 0)) (0, 0))
      (AffineEquiv.constVAdd ℝ Plane (-(1, 0)) (1, 0)) ≠
      AffineEquiv.constVAdd ℝ Plane (-(1, 0)) (nearer (0, 0) (1, 0)) := by
    norm_num [nearer, sq]
  have lm : ∀ P Q : Plane,
      AffineMap.lineMap P Q (1 / 3 : ℝ) = (2 / 3 : ℝ) • P + (1 - 2 / 3 : ℝ) • Q := by
    intro P Q
    rw [AffineMap.lineMap_apply_module]; norm_num
  refine ⟨⟨fun _ _ _ => rfl, fun h => h1 (h f.toAffineMap _ _),
    (movesAlong_iff _).2 ⟨2 / 3, lm⟩, fun h => h2 (h (AffineEquiv.toAffineMap _) _ _)⟩,
    ⟨⟨f, _, _, h1⟩, ⟨_, _, _, h2⟩⟩, movesAlong_iff, fun l => ⟨fun h => ?_, ?_⟩,
    fun l => ⟨fun h => ?_, ?_⟩, ⟨f, hf, ?_⟩, fun P Q => nearer_shift⟩
  · have := congrArg Prod.fst (h (1, 0) 0)
    simpa using this.symm
  · rintro rfl P Q; simp
  · have := congrArg Prod.fst ((lm (1, 0) 0).symm.trans (h (1, 0) 0))
    simpa using this.symm
  · rintro rfl; exact lm
  · rw [c, hf, hf, hf]
    simp only [sq, Prod.mk_sub_mk]
    intro h
    nlinarith

/-- Drill `geo.affine.average/the-larger`. No two fixed weights give the larger of any two real
numbers. The pair `1, 0` forces the first weight to be `1`, the pair `0, 1` forces the second to be `1`,
and then the pair `1, 1` gives `2` and not `1`. On a scale `t ↦ at + b` with `a < 0` the larger of the new
numbers belongs to the smaller of the old ones, and so for `x ≠ y` it does not name the same point. -/
theorem the_larger :
    (¬ ∃ l m : ℝ, ∀ x y : ℝ, max x y = l * x + m * y) ∧
    (∀ l m : ℝ, (max 1 0 = l * 1 + m * 0 ↔ l = 1) ∧ (max 0 1 = l * 0 + m * 1 ↔ m = 1)) ∧
    ((1 * 1 + 1 * 1 : ℝ) = 2 ∧ max (1 : ℝ) 1 = 1) ∧
    (∀ a b x y : ℝ, a < 0 → max (a * x + b) (a * y + b) = a * min x y + b ∧
      (x ≠ y → max (a * x + b) (a * y + b) ≠ a * max x y + b)) := by
  refine ⟨?_, fun l m => ⟨?_, ?_⟩, by norm_num, fun a b x y ha => ?_⟩
  · rintro ⟨l, m, h⟩
    have h1 := h 1 0
    have h2 := h 0 1
    have h3 := h 1 1
    norm_num at h1 h2 h3
    linarith
  · norm_num [eq_comm]
  · norm_num [eq_comm]
  · have e : max (a * x + b) (a * y + b) = a * min x y + b := by
      rcases le_total x y with h | h
      · rw [min_eq_left h, max_eq_left]
        linarith [mul_le_mul_of_nonpos_left h ha.le]
      · rw [min_eq_right h, max_eq_right]
        linarith [mul_le_mul_of_nonpos_left h ha.le]
    refine ⟨e, fun hxy h => ?_⟩
    rw [e] at h
    have e' := mul_left_cancel₀ ha.ne (add_right_cancel h)
    exact hxy (le_antisymm (by linarith [le_max_left x y, min_le_right x y])
      (by linarith [le_max_right x y, min_le_left x y]))

/-- The set `F` contains the midpoint of any two of its points. -/
def HasMidpoints (F : Set ℝ) : Prop := ∀ P ∈ F, ∀ Q ∈ F, 1 / 2 * P + 1 / 2 * Q ∈ F

/-- The set `F` contains every average of its points with weights between `0` and `1`. -/
def HasMixtures (F : Set ℝ) : Prop :=
  ∀ (n : ℕ) (l p : Fin n → ℝ), (∀ i, 0 ≤ l i ∧ l i ≤ 1) → ∑ i, l i = 1 → (∀ i, p i ∈ F) →
    ∑ i, l i * p i ∈ F

/-- The fractions `m / 2ᵏ` with whole `m`. -/
def halvings : Set ℝ := {x | ∃ (m : ℤ) (k : ℕ), x = m / 2 ^ k}

theorem halvings_midpoints : HasMidpoints halvings := by
  rintro _ ⟨m, k, rfl⟩ _ ⟨n, j, rfl⟩
  refine ⟨m * 2 ^ j + n * 2 ^ k, k + j + 1, ?_⟩
  push_cast
  field_simp
  ring

theorem third_notMem : (1 / 3 : ℝ) ∉ halvings := by
  rintro ⟨m, k, h⟩
  have h' : (2 : ℝ) ^ k = 3 * m := by field_simp at h; linarith
  have h2 : (2 : ℤ) ^ k = 3 * m := by exact_mod_cast h'
  have h3 : (3 : ℤ) ∣ 2 := Int.prime_three.dvd_of_dvd_pow ⟨m, h2⟩
  norm_num at h3

/-- Halving again and again reaches every weight `m / 2ᵏ` from `0` to `1`. -/
theorem halving {F : Set ℝ} (hF : HasMidpoints F) {P Q : ℝ} (hP : P ∈ F) (hQ : Q ∈ F) (k : ℕ) :
    ∀ m : ℕ, m ≤ 2 ^ k → (1 - m / 2 ^ k : ℝ) * P + (m / 2 ^ k : ℝ) * Q ∈ F := by
  induction k with
  | zero =>
    intro m hm
    have : m = 0 ∨ m = 1 := by rw [pow_zero] at hm; omega
    rcases this with rfl | rfl
    · simpa using hP
    · simpa using hQ
  | succ k ih =>
    intro m hm
    rw [pow_succ] at hm
    rcases Nat.even_or_odd' m with ⟨j, rfl | rfl⟩
    · convert ih j (by omega) using 1
      push_cast
      field_simp
      ring
    · convert hF _ (ih j (by omega)) _ (ih (j + 1) (by omega)) using 1
      push_cast
      field_simp
      ring

/-- Drill `geo.affine.average/midpoints-only`. Lines 0 and 1 hold for every set `F` with midpoints, and
"and so on" reaches every weight `m / 2ᵏ` from `0` to `1`. Line 2 does not follow: it is false for some
non-empty set with midpoints. Line 3 follows from line 2, for every set. The claim itself is false.
For the explanation: the fractions `m / 2ᵏ` contain `0`, `1` and all their midpoints, but not `1/3`; and
for any `P` and `Q` the points `(1 - t)P + tQ` whose weight `t` from `0` to `1` is such a fraction contain
`P`, `Q` and all their midpoints, so halving gives no other weights. -/
theorem midpoints_only :
    (∀ F : Set ℝ, HasMidpoints F → ∀ P ∈ F, ∀ Q ∈ F,
      1 / 2 * P + 1 / 2 * Q ∈ F ∧ (3 / 4 * P + 1 / 4 * Q ∈ F ∧ 1 / 4 * P + 3 / 4 * Q ∈ F) ∧
      ∀ k m : ℕ, m ≤ 2 ^ k → (1 - m / 2 ^ k : ℝ) * P + (m / 2 ^ k : ℝ) * Q ∈ F) ∧
    (¬ ∀ F : Set ℝ, F.Nonempty → HasMidpoints F →
      ∀ P ∈ F, ∀ Q ∈ F, ∀ t : ℝ, 0 ≤ t → t ≤ 1 → (1 - t) * P + t * Q ∈ F) ∧
    (∀ F : Set ℝ, (∀ P ∈ F, ∀ Q ∈ F, ∀ t : ℝ, 0 ≤ t → t ≤ 1 → (1 - t) * P + t * Q ∈ F) →
      HasMixtures F) ∧
    (¬ ∀ F : Set ℝ, F.Nonempty → HasMidpoints F → HasMixtures F) ∧
    ((0 : ℝ) ∈ halvings ∧ (1 : ℝ) ∈ halvings ∧ HasMidpoints halvings ∧ (1 / 3 : ℝ) ∉ halvings) ∧
    (∀ P Q : ℝ, let H := {x | ∃ t ∈ halvings, 0 ≤ t ∧ t ≤ 1 ∧ x = (1 - t) * P + t * Q}
      P ∈ H ∧ Q ∈ H ∧ HasMidpoints H) := by
  have h0 : (0 : ℝ) ∈ halvings := ⟨0, 0, by simp⟩
  have h1 : (1 : ℝ) ∈ halvings := ⟨1, 0, by simp⟩
  have step : ∀ F : Set ℝ,
      (∀ P ∈ F, ∀ Q ∈ F, ∀ t : ℝ, 0 ≤ t → t ≤ 1 → (1 - t) * P + t * Q ∈ F) → HasMixtures F := by
    intro F h n l p hl hs hp
    have hc : Convex ℝ F := by
      intro P hP Q hQ a b ha hb hab
      have := h P hP Q hQ b hb (by linarith)
      rwa [show 1 - b = a by linarith] at this
    simpa using hc.sum_mem (t := Finset.univ) (fun i _ => (hl i).1) hs (fun i _ => hp i)
  have bad : ¬ HasMixtures halvings := by
    intro h
    have := h 2 ![2 / 3, 1 / 3] ![0, 1] (by intro i; fin_cases i <;> norm_num)
      (by norm_num [Fin.sum_univ_two]) (by intro i; fin_cases i <;> simp [h0, h1])
    exact third_notMem (by simpa [Fin.sum_univ_two] using this)
  refine ⟨fun F hF P hP Q hQ => ?_, fun h => bad (step _ (h _ ⟨0, h0⟩ halvings_midpoints)), step,
    fun h => bad (h _ ⟨0, h0⟩ halvings_midpoints), ⟨h0, h1, halvings_midpoints, third_notMem⟩,
    fun P Q => ⟨⟨0, h0, le_rfl, zero_le_one, by ring⟩, ⟨1, h1, zero_le_one, le_rfl, by ring⟩, ?_⟩⟩
  · refine ⟨hF P hP Q hQ, ⟨?_, ?_⟩, halving hF hP hQ⟩
    · convert halving hF hP hQ 2 1 (by norm_num) using 1; norm_num
    · convert halving hF hP hQ 2 3 (by norm_num) using 1; norm_num
  · rintro _ ⟨s, hs, s0, s1, rfl⟩ _ ⟨t, ht, t0, t1, rfl⟩
    exact ⟨1 / 2 * s + 1 / 2 * t, halvings_midpoints s hs t ht, by linarith, by linarith, by ring⟩

end Arche.Drills.Items.AveragePage
