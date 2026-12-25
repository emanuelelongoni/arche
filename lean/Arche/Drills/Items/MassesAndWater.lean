import Arche.Drills.Items.ThreePoints
import Arche.Lessons.First.G1Affine.Thales
import Arche.Lessons.Triangles.Routh
import Mathlib.Analysis.Convex.Side
import Mathlib.Tactic
import TauCeti.LinearAlgebra.AffineSpace.Triangle.Menelaus

set_option autoImplicit false

namespace Arche.Drills.Items.MassesAndWater

/-!
Certificates for the drills of `library/drills/dev.geo.affine.ceva.masses-and-water.yaml`.

The points are the elements of a real vector space `V`, that is, an origin has been chosen, so that
`a • A + b • B` can be written down. The real plane is the case of the dimension `2`; what does not
need this dimension is proved for every `V`. `line[ℝ, P, Q]` is the line through `P` and `Q`.
`IsRatio w v t` says that `v` is not `0` and `w = t v`, so that `t` is the ratio of `w` to `v`. `Par`
says that two lines are parallel; a line is parallel to itself. `IsAffine ℝ h` says that `h` respects
averages (`Arche.Lessons.First.G1Affine.Averages`). For areas the plane is `ℂ`, and `area A B C` is the
Lebesgue measure of the convex hull of the three points.
-/

open Arche.Lessons.First.G1Affine.Thales Arche.Lessons.First.G1Affine.Frames
  Arche.Lessons.First.G1Affine.Determined Arche.Lessons.First.G1Affine.Group

section Tools

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- `A`, `B`, `C` are the corners of a triangle: they are not on one line. -/
def Tri (A B C : V) : Prop := ¬ Collinear ℝ {A, B, C}

theorem Tri.rot {A B C : V} (h : Tri A B C) : Tri B C A := by
  have e : ({B, C, A} : Set V) = {A, B, C} := by
    ext x; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
  rwa [Tri, e]

/-- `P` is the balance point of the masses `a` in `A` and `b` in `B`. -/
def Balance (a b : ℝ) (A B P : V) : Prop := a + b ≠ 0 ∧ (a + b) • P = a • A + b • B

/-- Three numbers with the sum `0` that give the shift `0` are all `0`. -/
theorem Tri.zero {A B C : V} (h : Tri A B C) {x y z : ℝ} (hs : x + y + z = 0)
    (h0 : x • A + y • B + z • C = 0) : x = 0 ∧ y = 0 ∧ z = 0 := by
  have h1 := affineIndependent_iff.1 (affineIndependent_iff_not_collinear_set.2 h) Finset.univ
    ![x, y, z] (by simpa [Fin.sum_univ_three] using hs) (by simpa [Fin.sum_univ_three] using h0)
  exact ⟨h1 0 (by simp), h1 1 (by simp), h1 2 (by simp)⟩

/-- Two lists of weights with the same sum that give the same point are equal. -/
theorem Tri.inj {A B C : V} (h : Tri A B C) {x y z x' y' z' : ℝ} (hs : x + y + z = x' + y' + z')
    (h0 : x • A + y • B + z • C = x' • A + y' • B + z' • C) : x = x' ∧ y = y' ∧ z = z' := by
  obtain ⟨h1, h2, h3⟩ := h.zero (x := x - x') (y := y - y') (z := z - z') (by linarith) (by
    rw [← sub_eq_zero] at h0
    rw [← h0]
    module)
  exact ⟨by linarith, by linarith, by linarith⟩

theorem Tri.ne {A B C : V} (h : Tri A B C) : A ≠ B := by
  rintro rfl
  have := h.zero (x := 1) (y := -1) (z := 0) (by norm_num) (by module)
  norm_num at this

/-- The points of the line through `P` and `Q`. -/
theorem mem_line' {P Q R : V} : R ∈ line[ℝ, P, Q] ↔ ∃ t : ℝ, R = (1 - t) • P + t • Q := by
  rw [mem_line]
  refine exists_congr fun t => ?_
  rw [vsub_eq_sub, vsub_eq_sub, sub_eq_iff_eq_add,
    show t • (Q - P) + P = (1 - t) • P + t • Q by module]

/-- The balance point of masses in `B` and `C`, as an average. -/
theorem Balance.eq {b c : ℝ} {B C D : V} (h : Balance b c B C D) :
    D = (b / (b + c)) • B + (c / (b + c)) • C := by
  have h1 := h.1
  refine smul_right_injective V h1 ?_
  change (b + c) • D = (b + c) • _
  rw [h.2, smul_add, smul_smul, smul_smul, mul_div_cancel₀ _ h1, mul_div_cancel₀ _ h1]

/-- The line from the corner `A` through the balance point of `b` in `B` and `c` in `C`: it contains
the point with the weights `x, y, z` exactly when `y : z = b : c`. -/
theorem Tri.cevian {A B C D : V} (h : Tri A B C) {b c : ℝ} (hD : Balance b c B C D) {x y z : ℝ}
    (hs : x + y + z = 1) : x • A + y • B + z • C ∈ line[ℝ, A, D] ↔ y * c = z * b := by
  have h1 := hD.1
  rw [mem_line']
  constructor
  · rintro ⟨t, ht⟩
    rw [hD.eq] at ht
    obtain ⟨-, h2, h3⟩ := h.inj (x := x) (y := y) (z := z) (x' := 1 - t)
      (y' := t * (b / (b + c))) (z' := t * (c / (b + c)))
      (by field_simp; linear_combination (b + c) * hs) (by rw [ht]; module)
    rw [h2, h3]
    ring
  · intro e
    refine ⟨y + z, ?_⟩
    have h2 : (y + z) * (b / (b + c)) = y := by field_simp; linear_combination -e
    have h3 : (y + z) * (c / (b + c)) = z := by field_simp; linear_combination e
    rw [hD.eq, smul_add, smul_smul, smul_smul, h2, h3, ← hs]
    module

/-- Every point of the line has weights. -/
theorem weights_of_mem {A B C D P : V} {b c : ℝ} (hD : Balance b c B C D)
    (hP : P ∈ line[ℝ, A, D]) : ∃ x y z : ℝ, x + y + z = 1 ∧ P = x • A + y • B + z • C := by
  have h1 := hD.1
  obtain ⟨t, rfl⟩ := mem_line'.1 hP
  refine ⟨1 - t, t * (b / (b + c)), t * (c / (b + c)), by field_simp; ring, ?_⟩
  nth_rw 1 [hD.eq]
  module

/-- The masses in the ends of a side are determined by the balance point, up to a factor. -/
theorem Balance.iff {b c b' c' : ℝ} {B C D : V} (hBC : B ≠ C) (hD : Balance b c B C D)
    (h' : b' + c' ≠ 0) : Balance b' c' B C D ↔ b' * c = c' * b := by
  have h1 := hD.1
  rw [Balance, and_iff_right h', hD.eq]
  have e : (b' + c') • ((b / (b + c)) • B + (c / (b + c)) • C) - (b' • B + c' • C) =
      ((c' * b - b' * c) / (b + c)) • (B - C) := by
    have e1 : (b' + c') * (b / (b + c)) - b' = (c' * b - b' * c) / (b + c) := by field_simp; ring
    have e2 : (b' + c') * (c / (b + c)) - c' = -((c' * b - b' * c) / (b + c)) := by
      field_simp; ring
    linear_combination (norm := module) e1 • B + e2 • C
  rw [← sub_eq_zero, e, smul_eq_zero, or_iff_left (sub_ne_zero.2 hBC), div_eq_zero_iff,
    or_iff_left h1, sub_eq_zero, eq_comm]

/-- The balance point of `a` in `A` and `b` in `B` divides `AB` in the ratio `b / a`. -/
theorem Balance.ratio {a b : ℝ} {A B F : V} (hAB : A ≠ B) (ha : a ≠ 0) (h : Balance a b A B F)
    (t : ℝ) : IsRatio (F - A) (B - F) t ↔ t = b / a := by
  have h1 := h.1
  have e1 : F - A = (b / (a + b)) • (B - A) := by
    rw [h.eq, show a / (a + b) = 1 - b / (a + b) by field_simp; ring]; module
  have e2 : B - F = (a / (a + b)) • (B - A) := by
    rw [h.eq, show b / (a + b) = 1 - a / (a + b) by field_simp; ring]; module
  have h2 : IsRatio (F - A) (B - F) (b / a) := by
    refine ⟨by rw [e2]; exact smul_ne_zero (div_ne_zero ha h1) (sub_ne_zero.2 hAB.symm), ?_⟩
    rw [e1, e2, smul_smul]
    congr 1
    field_simp
  exact ⟨fun h => h.unique h2, fun h => h ▸ h2⟩

end Tools

/-! ### Find the masses -/

/-- `find-the-masses`: the point `D` is two fifths of the way from `B` to `C`, and `E` is one fifth of
the way from `C` to `A`. With the mass `1` in `A`, exactly the masses `6` in `B` and `4` in `C` have the
balance points `D` and `E`. The lines `AD` and `BE` have exactly one common point `P`, the balance point
of the three masses. The line through `C` and `P` meets `AB` in exactly one point `F`. It is the balance
point of `1` in `A` and `6` in `B` and lies six sevenths of the way from `A` to `B`, and the ratio of
`F - A` to `B - F` is `6`. -/
theorem find_the_masses (V : Type*) [AddCommGroup V] [Module ℝ V] (A B C D E : V) (h : Tri A B C)
    (hD : D - B = (2 / 5 : ℝ) • (C - B)) (hE : E - C = (1 / 5 : ℝ) • (A - C)) :
    (∀ b c : ℝ, Balance b c B C D ∧ Balance c 1 C A E ↔ c = 4 ∧ b = 6) ∧
    (E = (4 / 5 : ℝ) • C + (1 / 5 : ℝ) • A ∧ D = (3 / 5 : ℝ) • B + (2 / 5 : ℝ) • C) ∧
    ∃ P F : V, (∀ X, X ∈ line[ℝ, A, D] ∧ X ∈ line[ℝ, B, E] ↔ X = P) ∧
      (1 + 6 + 4 : ℝ) • P = (1 : ℝ) • A + (6 : ℝ) • B + (4 : ℝ) • C ∧ C ≠ P ∧
      (∀ X, X ∈ line[ℝ, C, P] ∧ X ∈ line[ℝ, A, B] ↔ X = F) ∧
      Balance 1 6 A B F ∧ F - A = (6 / 7 : ℝ) • (B - A) ∧
      ∀ t : ℝ, IsRatio (F - A) (B - F) t ↔ t = 6 := by
  have eD : D = (3 / 5 : ℝ) • B + (2 / 5 : ℝ) • C := by rw [sub_eq_iff_eq_add.1 hD]; module
  have eE : E = (4 / 5 : ℝ) • C + (1 / 5 : ℝ) • A := by rw [sub_eq_iff_eq_add.1 hE]; module
  have bD : Balance 6 4 B C D := ⟨by norm_num, by rw [eD]; module⟩
  have bE : Balance 4 1 C A E := ⟨by norm_num, by rw [eE]; module⟩
  have bF : Balance 1 6 A B ((1 / 7 : ℝ) • A + (6 / 7 : ℝ) • B) := ⟨by norm_num, by module⟩
  refine ⟨fun b c => ?_, ⟨eE, eD⟩, (1 / 11 : ℝ) • A + (6 / 11 : ℝ) • B + (4 / 11 : ℝ) • C,
    (1 / 7 : ℝ) • A + (6 / 7 : ℝ) • B, fun X => ?_, by module, ?_, fun X => ?_, bF, by module,
    fun t => (bF.ratio h.ne one_ne_zero t).trans (by norm_num)⟩
  · constructor
    · rintro ⟨h1, h2⟩
      have h3 := (bD.iff h.rot.ne h1.1).1 h1
      have h4 := (bE.iff h.rot.rot.ne h2.1).1 h2
      constructor <;> linarith
    · rintro ⟨rfl, rfl⟩
      exact ⟨bD, bE⟩
  · constructor
    · rintro ⟨h1, h2⟩
      obtain ⟨x, y, z, hs, rfl⟩ := weights_of_mem bD h1
      have h3 := (h.cevian bD hs).1 h1
      have h4 := (h.rot.cevian (x := y) (y := z) (z := x) bE (by linarith)).1 (by
        convert h2 using 1; module)
      obtain rfl : x = 1 / 11 := by linarith
      obtain rfl : y = 6 / 11 := by linarith
      obtain rfl : z = 4 / 11 := by linarith
      rfl
    · rintro rfl
      refine ⟨(h.cevian bD (by norm_num)).2 (by norm_num), ?_⟩
      convert (h.rot.cevian (x := 6 / 11) (y := 4 / 11) (z := 1 / 11) bE (by norm_num)).2
        (by norm_num) using 1
      module
  · intro e
    have := h.inj (x := 0) (y := 0) (z := 1) (x' := 1 / 11) (y' := 6 / 11) (z' := 4 / 11)
      (by norm_num) (by rw [← e]; module)
    norm_num at this
  · constructor
    · rintro ⟨h1, h2⟩
      obtain ⟨s, rfl⟩ := mem_line'.1 h1
      obtain ⟨t, ht⟩ := mem_line'.1 h2
      obtain ⟨h3, h4, h5⟩ := h.inj (x := s / 11) (y := 6 / 11 * s) (z := 1 - s + 4 / 11 * s)
        (x' := 1 - t) (y' := t) (z' := 0) (by ring) (by
          rw [zero_smul, add_zero, ← ht]; module)
      obtain rfl : s = 11 / 7 := by linarith
      module
    · rintro rfl
      exact ⟨mem_line'.2 ⟨11 / 7, by module⟩, mem_line'.2 ⟨6 / 7, by module⟩⟩

/-- `on-one-cevian`: exactly the first, the third and the last of the four points lie on `AD`. A point
with the weights `x, y, z` of the sum `1` lies on `AD` exactly when the weights of `B` and `C` are
equal. The point of `AD` with the weight `x` of `A` is `D` for `x = 0` only, and for `x > 1` it lies beyond
`A`, that is, `A` is between it and `D`. -/
theorem on_one_cevian (V : Type*) [AddCommGroup V] [Module ℝ V] (A B C D : V) (h : Tri A B C)
    (hD : D = midpoint ℝ B C) :
    ((1 / 5 : ℝ) • A + (2 / 5 : ℝ) • B + (2 / 5 : ℝ) • C ∈ line[ℝ, A, D] ∧
      (2 / 5 : ℝ) • A + (2 / 5 : ℝ) • B + (1 / 5 : ℝ) • C ∉ line[ℝ, A, D] ∧
      (3 : ℝ) • A - B - C ∈ line[ℝ, A, D] ∧
      (1 / 2 : ℝ) • B + (1 / 2 : ℝ) • C ∈ line[ℝ, A, D]) ∧
    (∀ x y z : ℝ, x + y + z = 1 → (x • A + y • B + z • C ∈ line[ℝ, A, D] ↔ y = z)) ∧
    (∀ x y : ℝ, x + y + y = 1 → (x • A + y • B + y • C = D ↔ x = 0) ∧
      (1 < x → Sbtw ℝ (x • A + y • B + y • C) A D)) := by
  have bD : Balance 1 1 B C D := ⟨by norm_num, by rw [hD, midpoint_eq_smul_add, invOf_eq_inv]; module⟩
  have eD : D = (0 : ℝ) • A + (1 / 2 : ℝ) • B + (1 / 2 : ℝ) • C := by rw [bD.eq]; norm_num
  have key : ∀ x y z : ℝ, x + y + z = 1 → (x • A + y • B + z • C ∈ line[ℝ, A, D] ↔ y = z) :=
    fun x y z hs => by rw [h.cevian bD hs, mul_one, mul_one]
  refine ⟨⟨(key _ _ _ (by norm_num)).2 rfl, fun h' => ?_, ?_, ?_⟩, key, fun x y hs => ⟨?_, ?_⟩⟩
  · have := (key _ _ _ (by norm_num)).1 h'
    norm_num at this
  · convert (key 3 (-1) (-1) (by norm_num)).2 rfl using 1; module
  · convert (key 0 (1 / 2) (1 / 2) (by norm_num)).2 rfl using 1; module
  · constructor
    · intro e
      exact (h.inj (by linarith) (e.trans eD)).1
    · rintro rfl
      obtain rfl : y = 1 / 2 := by linarith
      exact eD.symm
  · intro hx
    have hAD : A ≠ D := fun e => by
      have := (h.inj (x := 1) (y := 0) (z := 0) (x' := 0) (y' := 1 / 2) (z' := 1 / 2) (by norm_num)
        (by rw [← eD, ← e]; module)).1
      norm_num at this
    have x0 : x ≠ 0 := by linarith
    refine ⟨⟨(x - 1) / x, ⟨by apply div_nonneg <;> linarith, by rw [div_le_one] <;> linarith⟩, ?_⟩,
      fun e => ?_, hAD⟩
    · obtain rfl : y = (1 - x) / 2 := by linarith
      rw [AffineMap.lineMap_apply_module, eD]
      have e1 : 1 - (x - 1) / x = 1 / x := by field_simp; ring
      rw [e1]
      refine smul_right_injective V x0 ?_
      simp only [smul_add, smul_smul]
      have e2 : x * (1 / x * x) = x := by field_simp
      have e3 : x * (1 / x * ((1 - x) / 2)) = (1 - x) / 2 := by field_simp
      have e4 : x * ((x - 1) / x * (1 / 2)) = (x - 1) / 2 := by field_simp
      rw [e2, e3, e4]
      module
    · have := (h.inj (x := 1) (y := 0) (z := 0) (x' := x) (y' := y) (z' := y) (by linarith)
        (by rw [← e]; module)).1
      linarith

/-! ### Once round -/

section Round

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- `A`, `B`, `C` are the corners of a triangle, the points `D`, `E`, `F` lie on the lines `BC`, `CA`,
`AB` and are not corners, and `l`, `m`, `n` are the ratios of `D - B` to `C - D`, of `E - C` to `A - E` and
of `F - A` to `B - F`. -/
structure Marked (A B C D E F : V) (l m n : ℝ) : Prop where
  tri : Tri A B C
  onD : D ∈ line[ℝ, B, C] ∧ D ≠ B ∧ D ≠ C
  onE : E ∈ line[ℝ, C, A] ∧ E ≠ C ∧ E ≠ A
  onF : F ∈ line[ℝ, A, B] ∧ F ≠ A ∧ F ≠ B
  rD : IsRatio (D - B) (C - D) l
  rE : IsRatio (E - C) (A - E) m
  rF : IsRatio (F - A) (B - F) n

/-- The three lines have a common point, or all three are parallel. -/
def MeetOrParallel (A B C D E F : V) : Prop :=
  (∃ P, P ∈ line[ℝ, A, D] ∧ P ∈ line[ℝ, B, E] ∧ P ∈ line[ℝ, C, F]) ∨
  (Par line[ℝ, A, D] line[ℝ, B, E] ∧ Par line[ℝ, B, E] line[ℝ, C, F] ∧
    Par line[ℝ, A, D] line[ℝ, C, F])

theorem balance_of_ratio {B C D : V} {l : ℝ} (hBC : B ≠ C) (hD : D ≠ B)
    (h : IsRatio (D - B) (C - D) l) : l ≠ 0 ∧ Balance 1 l B C D := by
  refine ⟨?_, ?_, ?_⟩
  · rintro rfl
    exact hD (sub_eq_zero.1 (by rw [h.2, zero_smul]))
  · intro e
    obtain rfl : l = -1 := by linarith
    apply hBC
    have := h.2
    rw [← sub_eq_zero] at this ⊢
    rw [← neg_eq_zero, ← this]
    module
  · have := h.2
    rw [sub_eq_iff_eq_add] at this
    linear_combination (norm := module) this

/-- The point that divides a side in a given ratio exists if the ratio is neither `0` nor `-1`. -/
theorem exists_ratio {B C : V} {l : ℝ} (hBC : B ≠ C) (h0 : l ≠ 0) (h1 : 1 + l ≠ 0) :
    ∃ D, (D ∈ line[ℝ, B, C] ∧ D ≠ B ∧ D ≠ C) ∧ IsRatio (D - B) (C - D) l := by
  have b : Balance 1 l B C ((1 / (1 + l)) • B + (l / (1 + l)) • C) := by
    refine ⟨h1, ?_⟩
    rw [smul_add, smul_smul, smul_smul, mul_div_cancel₀ _ h1, mul_div_cancel₀ _ h1]
  have r := (b.ratio hBC one_ne_zero l).2 (by rw [div_one])
  refine ⟨_, ⟨mem_line'.2 ⟨l / (1 + l), ?_⟩, fun e => ?_, fun e => ?_⟩, r⟩
  · congr 2; field_simp; ring
  · have := r.2
    rw [sub_eq_zero.2 e, eq_comm, smul_eq_zero] at this
    exact this.elim h0 r.1
  · exact r.1 (sub_eq_zero.2 e.symm)

theorem Balance.ne_corner {A B C D : V} (h : Tri A B C) {b c : ℝ} (hD : Balance b c B C D) :
    A ≠ D := fun e => by
  have h1 := hD.1
  have := (h.inj (x := b + c) (y := 0) (z := 0) (x' := 0) (y' := b) (z' := c) (by ring) (by
    have := hD.2
    rw [← e] at this
    rw [this]; module)).1
  exact h1 this

/-- The theorem of Ceva. -/
theorem ceva {A B C D E F : V} {l m n : ℝ} (h : Marked A B C D E F l m n) :
    MeetOrParallel A B C D E F ↔ l * m * n = 1 := by
  obtain ⟨tri, ⟨-, d1, -⟩, ⟨-, e1, -⟩, ⟨-, f1, -⟩, rD, rE, rF⟩ := h
  obtain ⟨l0, bD⟩ := balance_of_ratio tri.rot.ne d1 rD
  obtain ⟨m0, bE⟩ := balance_of_ratio tri.rot.rot.ne e1 rE
  obtain ⟨n0, bF⟩ := balance_of_ratio tri.ne f1 rF
  have nA := bD.ne_corner tri
  have nB := bE.ne_corner tri.rot
  have nC := bF.ne_corner tri.rot.rot
  have cE : ∀ x y z : ℝ, x + y + z = 1 → (x • A + y • B + z • C ∈ line[ℝ, B, E] ↔ z * m = x) := by
    intro x y z hs
    rw [← mul_one x, ← tri.rot.cevian (x := y) (y := z) (z := x) bE (by linarith), mul_one,
      show y • B + z • C + x • A = x • A + y • B + z • C by module]
  have cF : ∀ x y z : ℝ, x + y + z = 1 → (x • A + y • B + z • C ∈ line[ℝ, C, F] ↔ x * n = y) := by
    intro x y z hs
    rw [← mul_one y, ← tri.rot.rot.cevian (x := z) (y := x) (z := y) bF (by linarith), mul_one,
      show z • C + x • A + y • B = x • A + y • B + z • C by module]
  have vD : (1 + l) • (D - A) = (-(1 + l)) • A + (1 : ℝ) • B + l • C := by
    rw [smul_sub, bD.2]; module
  have vE : (1 + m) • (E - B) = m • A + (-(1 + m)) • B + (1 : ℝ) • C := by
    rw [smul_sub, bE.2]; module
  have vF : (1 + n) • (F - C) = (1 : ℝ) • A + n • B + (-(1 + n)) • C := by
    rw [smul_sub, bF.2]; module
  constructor
  · rintro (⟨P, h1, h2, h3⟩ | ⟨h1, -, h3⟩)
    · obtain ⟨x, y, z, hs, rfl⟩ := weights_of_mem bD h1
      have k1 := (tri.cevian bD hs).1 h1
      have k2 := (cE _ _ _ hs).1 h2
      have k3 := (cF _ _ _ hs).1 h3
      rw [mul_one] at k1
      have z0 : z ≠ 0 := by
        rintro rfl
        obtain rfl : x = 0 := by rw [← k2, zero_mul]
        obtain rfl : y = 0 := by rw [← k3, zero_mul]
        norm_num at hs
      refine mul_right_cancel₀ z0 ?_
      rw [← k3, ← k2] at k1
      linear_combination k1
    · obtain ⟨r, -, k⟩ := (par_iff nA nB).1 h1
      obtain ⟨s, -, k'⟩ := (par_iff nA nC).1 h3
      rw [vsub_eq_sub, vsub_eq_sub] at k k'
      -- compare the weights of the shifts
      have q : ((1 + l) * m) • A + (-((1 + l) * (1 + m))) • B + (1 + l) • C =
          (-(r * (1 + m) * (1 + l))) • A + (r * (1 + m)) • B + (r * (1 + m) * l) • C := by
        have e : (1 + l) • ((1 + m) • (E - B)) = (r * (1 + m)) • ((1 + l) • (D - A)) := by
          rw [k]; module
        rw [vD, vE] at e
        linear_combination (norm := module) e
      have q' : (1 + l) • A + ((1 + l) * n) • B + (-((1 + l) * (1 + n))) • C =
          (-(s * (1 + n) * (1 + l))) • A + (s * (1 + n)) • B + (s * (1 + n) * l) • C := by
        have e : (1 + l) • ((1 + n) • (F - C)) = (s * (1 + n)) • ((1 + l) • (D - A)) := by
          rw [k']; module
        rw [vD, vF] at e
        linear_combination (norm := module) e
      obtain ⟨a1, -, a3⟩ := tri.inj (by ring) q
      obtain ⟨b1, b2, -⟩ := tri.inj (by ring) q'
      have l1 := bD.1
      have a : m = -(r * (1 + m)) := mul_left_cancel₀ l1 (by linear_combination a1)
      have b : 1 = -(s * (1 + n)) := mul_left_cancel₀ l1 (by linear_combination b1)
      have c : (1 + l) * n = -1 := by linear_combination b2 + b
      have d : 1 + l = -(m * l) := by linear_combination a3 + l * a
      rw [d] at c
      linear_combination -c
  · intro hp
    by_cases s0 : l * m + 1 + l = 0
    · right
      have par : ∀ {P Q R S : V} {p q r : ℝ}, P ≠ Q → R ≠ S → p ≠ 0 → q ≠ 0 → r ≠ 0 →
          q • (S - R) = r • (p • (Q - P)) → Par line[ℝ, P, Q] line[ℝ, R, S] := by
        intro P Q R S p q r h1 h2 p0 q0 r0 e
        refine (par_iff h1 h2).2 ⟨q⁻¹ * (r * p), by positivity, ?_⟩
        rw [mul_smul, mul_smul, eq_inv_smul_iff₀ q0]
        exact e
      have hl : l = m * n * l * l := by linear_combination -l * hp
      have e1 : l • ((1 + m) • (E - B)) = (1 + l) • (D - A) := by
        rw [vE, vD]
        have i1 : l * m = -(1 + l) := by linear_combination s0
        have i2 : l * (1 + m) = -1 := by linear_combination s0
        linear_combination (norm := module) i1 • A - i2 • B
      have hn : (1 + l) * n = -1 := by
        have : 1 + l = -(l * m) := by linear_combination s0
        rw [this]; linear_combination -hp
      have e2 : (-(1 + l)) • ((1 + n) • (F - C)) = (1 + l) • (D - A) := by
        rw [vF, vD]
        linear_combination (norm := module) (-hn) • B + hn • C
      refine ⟨par nA nB bD.1 bE.1 (inv_ne_zero l0) ?_, par nB nC bE.1 bF.1
        (r := (-(1 + l))⁻¹ * l) (mul_ne_zero (inv_ne_zero (neg_ne_zero.2 bD.1)) l0) ?_,
        par nA nC bD.1 bF.1 (inv_ne_zero (neg_ne_zero.2 bD.1)) ?_⟩
      · rw [eq_inv_smul_iff₀ l0, e1]
      · rw [mul_smul, eq_inv_smul_iff₀ (neg_ne_zero.2 bD.1), e1, e2]
      · rw [eq_inv_smul_iff₀ (neg_ne_zero.2 bD.1), e2]
    · left
      set s := l * m + 1 + l with hs
      have sum : l * m / s + 1 / s + l / s = 1 := by rw [← add_div, ← add_div, ← hs, div_self s0]
      refine ⟨(l * m / s) • A + (1 / s) • B + (l / s) • C, (tri.cevian bD sum).2 (by ring),
        (cE _ _ _ sum).2 (by ring), (cF _ _ _ sum).2 ?_⟩
      rw [div_mul_eq_mul_div, hp]

/-- The theorem of Menelaus, from the library TauCeti. -/
theorem menelaus {A B C D E F : V} {l m n : ℝ} (h : Marked A B C D E F l m n) :
    Collinear ℝ {D, E, F} ↔ l * m * n = -1 := by
  obtain ⟨tri, ⟨-, d1, -⟩, ⟨-, e1, -⟩, ⟨-, f1, -⟩, rD, rE, rF⟩ := h
  obtain ⟨l0, bD⟩ := balance_of_ratio tri.rot.ne d1 rD
  obtain ⟨m0, bE⟩ := balance_of_ratio tri.rot.rot.ne e1 rE
  obtain ⟨n0, bF⟩ := balance_of_ratio tri.ne f1 rF
  have l1 := bD.1
  have m1 := bE.1
  have n1 := bF.1
  have key := Affine.Triangle.collinear_range_lineMap_iff_prod_eq_neg_prod_one_sub (k := ℝ)
    ⟨![A, B, C], affineIndependent_iff_not_collinear_set.2 tri⟩
    ![l / (1 + l), m / (1 + m), n / (1 + n)]
  have pt : ∀ {X Y Z : V} {t : ℝ}, Balance 1 t X Y Z → AffineMap.lineMap X Y (t / (1 + t)) = Z := by
    intro X Y Z t b
    have := b.1
    rw [b.eq, AffineMap.lineMap_apply_module]
    congr 2
    field_simp
    ring
  have e : (fun i : Fin 3 => AffineMap.lineMap (k := ℝ) ((![A, B, C] : Fin 3 → V) (i + 1))
      ((![A, B, C] : Fin 3 → V) (i + 2)) ((![l / (1 + l), m / (1 + m), n / (1 + n)] : Fin 3 → ℝ) i)) =
      ![D, E, F] := by
    funext i
    fin_cases i
    exacts [pt bD, pt bE, pt bF]
  have e' : Set.range ![D, E, F] = {D, E, F} := by
    simp only [Matrix.range_cons, Matrix.range_empty, Set.union_empty, Set.singleton_union]
  rw [e, e'] at key
  rw [key, Fin.prod_univ_three, Fin.prod_univ_three]
  simp only [Matrix.cons_val]
  have i1 : 1 - l / (1 + l) = 1 / (1 + l) := by field_simp; ring
  have i2 : 1 - m / (1 + m) = 1 / (1 + m) := by field_simp; ring
  have i3 : 1 - n / (1 + n) = 1 / (1 + n) := by field_simp; ring
  rw [i1, i2, i3]
  field_simp

end Round

/-- `which-meet`: the three lines have a common point or are all parallel for the first, the second and
the last list of ratios, and not for the other two. In general this happens exactly when the product
of the three ratios is `1`, and the points `D`, `E`, `F` are on one line exactly when it is `-1`, as for
the fourth list. On every triangle there are points with each of the five lists. -/
theorem which_meet (V : Type*) [AddCommGroup V] [Module ℝ V] (A B C : V) (h : Tri A B C) :
    let r : Fin 5 → ℝ × ℝ × ℝ :=
      ![(1, 1, 1), (2, 3, 1 / 6), (1 / 2, 1 / 2, 1 / 2), (2, 2, -1 / 4), (2, -3, -1 / 6)]
    (∀ i D E F, Marked A B C D E F (r i).1 (r i).2.1 (r i).2.2 →
      (MeetOrParallel A B C D E F ↔ i ∈ ({0, 1, 4} : Finset (Fin 5))) ∧
      (Collinear ℝ {D, E, F} ↔ i = 3)) ∧
    (∀ i, ∃ D E F, Marked A B C D E F (r i).1 (r i).2.1 (r i).2.2) ∧
    (∀ D E F l m n, Marked A B C D E F l m n →
      (MeetOrParallel A B C D E F ↔ l * m * n = 1) ∧ (Collinear ℝ {D, E, F} ↔ l * m * n = -1)) ∧
    (fun i => (r i).1 * (r i).2.1 * (r i).2.2) = ![1, 1, 1 / 8, -1, 1] := by
  intro r
  have e : (fun i => (r i).1 * (r i).2.1 * (r i).2.2) = ![1, 1, 1 / 8, -1, 1] := by
    funext i
    fin_cases i <;> norm_num [r]
  refine ⟨fun i D E F hM => ?_, fun i => ?_, fun D E F l m n hM => ⟨ceva hM, menelaus hM⟩, e⟩
  · rw [ceva hM, menelaus hM, congrFun e i]
    fin_cases i <;> norm_num
  · have h0 : ((r i).1 ≠ 0 ∧ 1 + (r i).1 ≠ 0) ∧ ((r i).2.1 ≠ 0 ∧ 1 + (r i).2.1 ≠ 0) ∧
        ((r i).2.2 ≠ 0 ∧ 1 + (r i).2.2 ≠ 0) := by
      fin_cases i <;> norm_num [r]
    obtain ⟨D, d, d'⟩ := exists_ratio h.rot.ne h0.1.1 h0.1.2
    obtain ⟨E, e, e'⟩ := exists_ratio h.rot.rot.ne h0.2.1.1 h0.2.1.2
    obtain ⟨F, f, f'⟩ := exists_ratio h.ne h0.2.2.1 h0.2.2.2
    exact ⟨D, E, F, h, d, e, f, d', e', f'⟩

/-- `meet-or-parallel`: any two of the three lines are parallel, different and without a common point.
The masses in the ends of each side have the ratio of the explanation, and the masses `-3, 1, 2` do all
three. Their sum is `0`. The shift `-3 A + B + 2 C` is the same for every origin, it is not `0`, and it
spans the direction of all three lines. -/
theorem meet_or_parallel (V : Type*) [AddCommGroup V] [Module ℝ V] (A B C D E F : V)
    (h : Tri A B C) (hD : D = (1 / 3 : ℝ) • B + (2 / 3 : ℝ) • C)
    (hE : E = (3 : ℝ) • A - (2 : ℝ) • C) (hF : F = (3 / 2 : ℝ) • A - (1 / 2 : ℝ) • B) :
    (Par line[ℝ, A, D] line[ℝ, B, E] ∧ Par line[ℝ, B, E] line[ℝ, C, F] ∧
      Par line[ℝ, A, D] line[ℝ, C, F]) ∧
    (line[ℝ, A, D] ≠ line[ℝ, B, E] ∧ line[ℝ, B, E] ≠ line[ℝ, C, F] ∧
      line[ℝ, A, D] ≠ line[ℝ, C, F]) ∧
    ((∀ X, ¬ (X ∈ line[ℝ, A, D] ∧ X ∈ line[ℝ, B, E])) ∧
      (∀ X, ¬ (X ∈ line[ℝ, B, E] ∧ X ∈ line[ℝ, C, F])) ∧
      ∀ X, ¬ (X ∈ line[ℝ, A, D] ∧ X ∈ line[ℝ, C, F])) ∧
    ((∀ b c : ℝ, b + c ≠ 0 → (Balance b c B C D ↔ c = 2 * b)) ∧
      (∀ a c : ℝ, a + c ≠ 0 → (Balance a c A C E ↔ 3 * c = -2 * a)) ∧
      (∀ a b : ℝ, a + b ≠ 0 → (Balance a b A B F ↔ 3 * b = -1 * a)) ∧
      Balance 1 2 B C D ∧ Balance (-3) 2 A C E ∧ Balance (-3) 1 A B F ∧ (-3 + 1 + 2 : ℝ) = 0) ∧
    (let w : V := (-3 : ℝ) • A + B + (2 : ℝ) • C;
      w ≠ 0 ∧ (∀ O : V, (-3 : ℝ) • (A - O) + (B - O) + (2 : ℝ) • (C - O) = w) ∧
      (line[ℝ, A, D]).direction = Submodule.span ℝ {w} ∧
      (line[ℝ, B, E]).direction = Submodule.span ℝ {w} ∧
      (line[ℝ, C, F]).direction = Submodule.span ℝ {w}) := by
  have bD : Balance 1 2 B C D := ⟨by norm_num, by rw [hD]; module⟩
  have bE : Balance (-3) 2 A C E := ⟨by norm_num, by rw [hE]; module⟩
  have bF : Balance (-3) 1 A B F := ⟨by norm_num, by rw [hF]; module⟩
  have bE' : Balance 2 (-3) C A E := ⟨by norm_num, by rw [hE]; module⟩
  have d1 : ∀ X, ¬ (X ∈ line[ℝ, A, D] ∧ X ∈ line[ℝ, B, E]) := by
    rintro X ⟨h1, h2⟩
    obtain ⟨s, h1⟩ := mem_line'.1 h1
    obtain ⟨t, h2⟩ := mem_line'.1 h2
    obtain ⟨i, j, k⟩ := h.inj (x := 1 - s) (y := s / 3) (z := 2 * s / 3)
      (x' := 3 * t) (y' := 1 - t) (z' := -2 * t) (by ring) (by
        rw [h1, hD, hE] at h2
        linear_combination (norm := module) h2)
    linarith
  have d2 : ∀ X, ¬ (X ∈ line[ℝ, B, E] ∧ X ∈ line[ℝ, C, F]) := by
    rintro X ⟨h1, h2⟩
    obtain ⟨s, h1⟩ := mem_line'.1 h1
    obtain ⟨t, h2⟩ := mem_line'.1 h2
    obtain ⟨i, j, k⟩ := h.inj (x := 3 * s) (y := 1 - s) (z := -2 * s)
      (x' := 3 * t / 2) (y' := -t / 2) (z' := 1 - t) (by ring) (by
        rw [h1, hE, hF] at h2
        linear_combination (norm := module) h2)
    linarith
  have d3 : ∀ X, ¬ (X ∈ line[ℝ, A, D] ∧ X ∈ line[ℝ, C, F]) := by
    rintro X ⟨h1, h2⟩
    obtain ⟨s, h1⟩ := mem_line'.1 h1
    obtain ⟨t, h2⟩ := mem_line'.1 h2
    obtain ⟨i, j, k⟩ := h.inj (x := 1 - s) (y := s / 3) (z := 2 * s / 3)
      (x' := 3 * t / 2) (y' := -t / 2) (z' := 1 - t) (by ring) (by
        rw [h1, hD, hF] at h2
        linear_combination (norm := module) h2)
    linarith
  have dir : ∀ {P Q w : V} {c : ℝ}, c ≠ 0 → Q - P = c • w →
      (line[ℝ, P, Q]).direction = Submodule.span ℝ {w} := by
    intro P Q w c hc e
    rw [direction_line, vsub_eq_sub, e, Submodule.span_singleton_smul_eq (IsUnit.mk0 c hc)]
  have i1 : (line[ℝ, A, D]).direction = Submodule.span ℝ {(-3 : ℝ) • A + B + (2 : ℝ) • C} :=
    dir (c := 1 / 3) (by norm_num) (by rw [hD]; module)
  have i2 : (line[ℝ, B, E]).direction = Submodule.span ℝ {(-3 : ℝ) • A + B + (2 : ℝ) • C} :=
    dir (c := -1) (by norm_num) (by rw [hE]; module)
  have i3 : (line[ℝ, C, F]).direction = Submodule.span ℝ {(-3 : ℝ) • A + B + (2 : ℝ) • C} :=
    dir (c := -1 / 2) (by norm_num) (by rw [hF]; module)
  refine ⟨⟨.inl (by rw [i1, i2]), .inl (by rw [i2, i3]), .inl (by rw [i1, i3])⟩,
    ⟨fun e => d1 A ⟨left_mem_affineSpan_pair _ _ _, e ▸ left_mem_affineSpan_pair _ _ _⟩,
      fun e => d2 B ⟨left_mem_affineSpan_pair _ _ _, e ▸ left_mem_affineSpan_pair _ _ _⟩,
      fun e => d3 A ⟨left_mem_affineSpan_pair _ _ _, e ▸ left_mem_affineSpan_pair _ _ _⟩⟩,
    ⟨d1, d2, d3⟩, ⟨fun b c h0 => ?_, fun a c h0 => ?_, fun a b h0 => ?_, bD, bE, bF, by norm_num⟩,
    fun h0 => ?_, fun O => by module, i1, i2, i3⟩
  · rw [bD.iff h.rot.ne h0]
    constructor <;> intro e <;> linarith
  · rw [bE.iff h.rot.rot.ne.symm h0]
    constructor <;> intro e <;> linarith
  · rw [bF.iff h.ne h0]
    constructor <;> intro e <;> linarith
  · have := (h.zero (x := -3) (y := 1) (z := 2) (by norm_num) (by rw [one_smul]; exact h0)).2.1
    norm_num at this

/-- `shift-or-point`: the vector is `(6, 3)` and the point is `(10, 4)`, for every origin `O` from which
they are calculated. The point is reached from `A` by the vector. -/
theorem shift_or_point :
    let A : ℝ × ℝ := (4, 1)
    let B : ℝ × ℝ := (0, 0)
    let C : ℝ × ℝ := (3, 0)
    ((3 : ℝ) + -1 + -2 = 0 ∧ (4 : ℝ) + -1 + -2 = 1) ∧
    (3 : ℝ) • A - B - (2 : ℝ) • C = (6, 3) ∧ (4 : ℝ) • A - B - (2 : ℝ) • C = (10, 4) ∧
    (∀ O : ℝ × ℝ, (3 : ℝ) • (A - O) - (B - O) - (2 : ℝ) • (C - O) = (6, 3)) ∧
    (∀ O : ℝ × ℝ, O + ((4 : ℝ) • (A - O) - (B - O) - (2 : ℝ) • (C - O)) = (10, 4)) ∧
    A + (6, 3) = (10, 4) := by
  intro A B C
  have h1 : (3 : ℝ) • A - B - (2 : ℝ) • C = (6, 3) := by norm_num [A, B, C]
  have h2 : (4 : ℝ) • A - B - (2 : ℝ) • C = (10, 4) := by norm_num [A, B, C]
  exact ⟨by norm_num, h1, h2, fun O => by rw [← h1]; module, fun O => by rw [← h2]; module,
    by norm_num [A]⟩

/-- The rates of the market: `r i j` is positive for two different goods, `r j i` is `1 / r i j`, and the
product round any three different goods is `1`. -/
def Rates {ι : Type*} (r : ι → ι → ℝ) : Prop :=
  (∀ i j, i ≠ j → 0 < r i j) ∧ (∀ i j, i ≠ j → r j i = 1 / r i j) ∧
  ∀ i j k, i ≠ j → j ≠ k → k ≠ i → r i j * r j k * r k i = 1

/-- With the good `m` as money, the rates against `m` are prices. -/
theorem Rates.price {ι : Type*} {r : ι → ι → ℝ} (h : Rates r) (m : ι) : ∃ p : ι → ℝ, p m = 1 ∧
    (∀ i, i ≠ m → p i = r i m) ∧ (∀ i, 0 < p i) ∧ ∀ i j, i ≠ j → r i j = p i / p j := by
  classical
  obtain ⟨pos, inv, three⟩ := h
  obtain ⟨p, hm, hp⟩ : ∃ p : ι → ℝ, p m = 1 ∧ ∀ i, i ≠ m → p i = r i m :=
    ⟨fun i => if i = m then 1 else r i m, by simp, fun i hi => by simp [hi]⟩
  refine ⟨p, hm, hp, fun i => ?_, fun i j hij => ?_⟩
  · by_cases hi : i = m
    · rw [hi, hm]; exact one_pos
    · rw [hp i hi]; exact pos i m hi
  · by_cases hi : i = m
    · subst hi
      rw [hm, hp j hij.symm]
      exact inv j i hij.symm
    · by_cases hj : j = m
      · subst hj
        rw [hm, hp i hi, div_one]
      · rw [hp i hi, hp j hj]
        have h1 := three i j m hij hj (Ne.symm hi)
        have h2 := (pos j m hj).ne'
        have h3 := (pos i m hi).ne'
        rw [inv i m hi] at h1
        field_simp at h1 ⊢
        exact h1

/-- Round a closed walk of any length every price occurs as often above as below. -/
theorem Rates.walk {ι : Type*} {r : ι → ι → ℝ} (h : Rates r) (n : ℕ) (w : ℕ → ι) (hw : w n = w 0)
    (hne : ∀ t < n, w t ≠ w (t + 1)) : ∏ t ∈ Finset.range n, r (w t) (w (t + 1)) = 1 := by
  obtain ⟨p, -, -, pos, hp⟩ := h.price (w 0)
  have tel : ∀ k, ∏ t ∈ Finset.range k, p (w t) / p (w (t + 1)) = p (w 0) / p (w k) := by
    intro k
    induction k with
    | zero => rw [Finset.prod_range_zero, div_self (pos _).ne']
    | succ k ih => rw [Finset.prod_range_succ, ih, div_mul_div_cancel₀ (pos _).ne']
  rw [Finset.prod_congr rfl fun t ht => hp _ _ (hne t (Finset.mem_range.1 ht)), tel, hw,
    div_self (pos _).ne']

/-- `round-every-three`: `ι` is any set of goods, finite or not, and `r i j` is the rate for two
different goods `i`, `j`. If the product is `1` for every three different goods, then it is `1` for every
closed walk `w 0, w 1, …, w n = w 0` of any length in which each good is traded for another one, whether
it comes back to a good before the end or not. With any good `m` as money and the prices `r i m` (and
`1` for the money), each rate is a quotient of two prices. Conversely, rates that are quotients of
prices satisfy the conditions, so there are such rates. The last part is the question itself, for ten
goods: nobody comes home richer round a circle of more than three goods. -/
theorem round_every_three :
    (∀ (ι : Type*) (r : ι → ι → ℝ), Rates r →
      (∀ (n : ℕ) (w : ℕ → ι), w n = w 0 → (∀ t < n, w t ≠ w (t + 1)) →
        ∏ t ∈ Finset.range n, r (w t) (w (t + 1)) = 1) ∧
      ∀ m : ι, ∃ p : ι → ℝ, p m = 1 ∧ (∀ i, i ≠ m → p i = r i m) ∧ (∀ i, 0 < p i) ∧
        ∀ i j, i ≠ j → r i j = p i / p j) ∧
    (∀ (ι : Type*) (p : ι → ℝ), (∀ i, 0 < p i) → Rates fun i j => p i / p j) ∧
    ¬ ∃ r : Fin 10 → Fin 10 → ℝ, Rates r ∧ ∃ (n : ℕ) (w : ℕ → Fin 10), 3 < n ∧
      w n = w 0 ∧ (∀ t < n, w t ≠ w (t + 1)) ∧ 1 < ∏ t ∈ Finset.range n, r (w t) (w (t + 1)) := by
  refine ⟨fun ι r h => ⟨h.walk, h.price⟩, fun ι p pos => ⟨fun i j _ => div_pos (pos i) (pos j),
    fun i j _ => (one_div_div _ _).symm, fun i j k _ _ _ => ?_⟩, ?_⟩
  · have h1 := (pos i).ne'
    have h2 := (pos j).ne'
    have h3 := (pos k).ne'
    field_simp
  · rintro ⟨r, h, n, w, -, hw, hne, h1⟩
    exact h1.ne' (h.walk n w hw hne)

/-! ### Weights and areas -/

section Areas

open Arche.Lessons.Triangles.TriangleArea (area area_eq)
open Arche.Lessons.Triangles.Centres (det lineDist lineDist_eq triangle_iff det_rot)

/-- The point with the weights `x, y, z`: the areas of the triangles `PBC`, `PCA`, `PAB` are `|x|`, `|y|`
and `|z|` times the area of `ABC`. -/
theorem area_weights (A B C : ℂ) {x y z : ℝ} (hs : x + y + z = 1) :
    area (x • A + y • B + z • C) B C = |x| * area A B C ∧
    area (x • A + y • B + z • C) C A = |y| * area A B C ∧
    area (x • A + y • B + z • C) A B = |z| * area A B C := by
  obtain rfl : x = 1 - y - z := by linarith
  simp only [area_eq]
  refine ⟨?_, ?_, ?_⟩ <;> rw [← mul_div_assoc, ← abs_mul] <;> congr 2 <;> simp [det] <;> ring

/-- `three-areas`: `area` is the measure of the full triangle in the plane `ℂ`. If the area of `ABC` is
`60`, the three areas are `30`, `20` and `10`. In general the areas are the weights times the whole, for
weights that are not negative, and they have the whole area as their sum. The height of `P` above `BC` is
the weight of `A` times the height of `A`, and `B` and `C` have the height `0`. There is such a
triangle. -/
theorem three_areas :
    (∀ A B C P : ℂ, Tri A B C → area A B C = 60 →
      P = (1 / 2 : ℝ) • A + (1 / 3 : ℝ) • B + (1 / 6 : ℝ) • C →
      area P B C = 30 ∧ area P C A = 20 ∧ area P A B = 10) ∧
    (∀ (A B C : ℂ) (x y z : ℝ), 0 ≤ x → 0 ≤ y → 0 ≤ z → x + y + z = 1 →
      let P := x • A + y • B + z • C
      area P B C = x * area A B C ∧ area P C A = y * area A B C ∧ area P A B = z * area A B C ∧
      area P B C + area P C A + area P A B = area A B C ∧
      (Tri A B C → lineDist P B C = x * lineDist A B C ∧ lineDist B B C = 0 ∧
        lineDist C B C = 0)) ∧
    ∃ A B C : ℂ, Tri A B C ∧ area A B C = 60 := by
  have gen : ∀ (A B C : ℂ) (x y z : ℝ), 0 ≤ x → 0 ≤ y → 0 ≤ z → x + y + z = 1 →
      let P := x • A + y • B + z • C
      area P B C = x * area A B C ∧ area P C A = y * area A B C ∧ area P A B = z * area A B C ∧
      area P B C + area P C A + area P A B = area A B C ∧
      (Tri A B C → lineDist P B C = x * lineDist A B C ∧ lineDist B B C = 0 ∧
        lineDist C B C = 0) := by
    intro A B C x y z hx hy hz hs P
    obtain ⟨h1, h2, h3⟩ := area_weights A B C hs
    rw [abs_of_nonneg hx] at h1
    rw [abs_of_nonneg hy] at h2
    rw [abs_of_nonneg hz] at h3
    refine ⟨h1, h2, h3, by rw [h1, h2, h3, ← add_mul, ← add_mul, hs, one_mul], fun h => ?_⟩
    have n := h.rot.ne
    rw [lineDist_eq n, lineDist_eq n, lineDist_eq n, lineDist_eq n]
    refine ⟨?_, by simp [det], by simp [det]; ring_nf; simp⟩
    have h4 := h1
    rw [area_eq, area_eq, ← det_rot, ← det_rot A] at h4
    rw [← mul_div_assoc]
    congr 1
    linarith
  refine ⟨fun A B C P _ h60 hP => ?_, gen, 0, 12, 10 * Complex.I, triangle_iff.2 ?_, ?_⟩
  · obtain ⟨h1, h2, h3, -⟩ := gen A B C (1 / 2) (1 / 3) (1 / 6) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)
    rw [hP, h1, h2, h3, h60]
    norm_num
  · simp [det]
  · rw [area_eq]; norm_num [det]

theorem mem_hull {V : Type*} [AddCommGroup V] [Module ℝ V] {P Q R X : V} :
    X ∈ convexHull ℝ {P, Q, R} ↔
      ∃ x y z : ℝ, 0 ≤ x ∧ 0 ≤ y ∧ 0 ≤ z ∧ x + y + z = 1 ∧ X = x • P + y • Q + z • R := by
  constructor
  · intro h
    rw [convexHull_insert (by simp), convexHull_pair, convexJoin_singleton_left] at h
    simp only [Set.mem_iUnion, exists_prop] at h
    obtain ⟨y, ⟨p, q, hp, hq, hpq, rfl⟩, ⟨r, s, hr, hs, hrs, rfl⟩⟩ := h
    refine ⟨r, s * p, s * q, hr, mul_nonneg hs hp, mul_nonneg hs hq, ?_, by module⟩
    rw [add_assoc, ← mul_add, hpq, mul_one, hrs]
  · rintro ⟨x, y, z, hx, hy, hz, hs, rfl⟩
    have := (convex_convexHull ℝ {P, Q, R}).sum_mem (t := Finset.univ) (w := ![x, y, z])
      (z := ![P, Q, R]) (by simp [Fin.forall_fin_succ, hx, hy, hz])
      (by simpa [Fin.sum_univ_three] using hs) (by
        intro i _
        apply subset_convexHull
        fin_cases i <;> simp)
    simpa [Fin.sum_univ_three] using this

/-- The part `ABP` of the triangle, where `P` has the masses `1, 9, 3`. -/
theorem mem_part {V : Type*} [AddCommGroup V] [Module ℝ V] {A B C P : V} (h : Tri A B C)
    (hP : (13 : ℝ) • P = A + (9 : ℝ) • B + (3 : ℝ) • C) {a b c : ℝ} (hs : a + b + c = 1) :
    a • A + b • B + c • C ∈ convexHull ℝ {A, B, P} ↔ 0 ≤ c ∧ 3 * c ≤ b ∧ c ≤ 3 * a := by
  have eP : P = (1 / 13 : ℝ) • A + (9 / 13 : ℝ) • B + (3 / 13 : ℝ) • C := by
    have : P = (1 / 13 : ℝ) • (13 : ℝ) • P := by module
    rw [this, hP]; module
  rw [mem_hull]
  constructor
  · rintro ⟨x, y, z, hx, hy, hz, hs', e⟩
    obtain ⟨rfl, rfl, rfl⟩ := h.inj (x := a) (y := b) (z := c)
      (x' := x + z / 13) (y' := y + 9 * z / 13) (z' := 3 * z / 13)
      (by linarith) (by rw [e, eP]; module)
    refine ⟨?_, ?_, ?_⟩ <;> linarith
  · rintro ⟨h1, h2, h3⟩
    exact ⟨a - c / 3, b - 3 * c, 13 * c / 3, by linarith, by linarith, by linarith, by linarith,
      by rw [eP]; module⟩

/-- The part in the middle, between the points with the masses `1, 9, 3` and `3, 1, 9` and `9, 3, 1`. -/
theorem mem_middle {V : Type*} [AddCommGroup V] [Module ℝ V] {A B C P Q T : V} (h : Tri A B C)
    (hP : P = (1 / 13 : ℝ) • A + (9 / 13 : ℝ) • B + (3 / 13 : ℝ) • C)
    (hQ : Q = (3 / 13 : ℝ) • A + (1 / 13 : ℝ) • B + (9 / 13 : ℝ) • C)
    (hT : T = (9 / 13 : ℝ) • A + (3 / 13 : ℝ) • B + (1 / 13 : ℝ) • C) {a b c : ℝ}
    (hs : a + b + c = 1) :
    a • A + b • B + c • C ∈ convexHull ℝ {P, Q, T} ↔ b ≤ 3 * c ∧ c ≤ 3 * a ∧ a ≤ 3 * b := by
  rw [mem_hull]
  constructor
  · rintro ⟨x, y, z, hx, hy, hz, hs', e⟩
    obtain ⟨rfl, rfl, rfl⟩ := h.inj (x := a) (y := b) (z := c)
      (x' := x / 13 + 3 * y / 13 + 9 * z / 13)
      (y' := 9 * x / 13 + y / 13 + 3 * z / 13) (z' := 3 * x / 13 + 9 * y / 13 + z / 13)
      (by linarith) (by rw [e, hP, hQ, hT]; module)
    refine ⟨?_, ?_, ?_⟩ <;> linarith
  · rintro ⟨h1, h2, h3⟩
    exact ⟨(3 * b - a) / 2, (3 * c - b) / 2, (3 * a - c) / 2, by linarith, by linarith, by linarith,
      by linarith, by rw [hP, hQ, hT]; module⟩

/-- The common point of two of the lines, if both points are one quarter of the way along the side. -/
theorem common_quarter {V : Type*} [AddCommGroup V] [Module ℝ V] {A B C D E : V} (h : Tri A B C)
    (bD : Balance 3 1 B C D) (bE : Balance 3 1 C A E) (X : V) :
    X ∈ line[ℝ, A, D] ∧ X ∈ line[ℝ, B, E] ↔
      X = (1 / 13 : ℝ) • A + (9 / 13 : ℝ) • B + (3 / 13 : ℝ) • C := by
  constructor
  · rintro ⟨h1, h2⟩
    obtain ⟨x, y, z, hs, rfl⟩ := weights_of_mem bD h1
    have h3 := (h.cevian bD hs).1 h1
    have h4 := (h.rot.cevian (x := y) (y := z) (z := x) bE (by linarith)).1 (by
      convert h2 using 1; module)
    obtain rfl : x = 1 / 13 := by linarith
    obtain rfl : y = 9 / 13 := by linarith
    obtain rfl : z = 3 / 13 := by linarith
    rfl
  · rintro rfl
    refine ⟨(h.cevian bD (by norm_num)).2 (by norm_num), ?_⟩
    convert (h.rot.cevian (x := 9 / 13) (y := 3 / 13) (z := 1 / 13) bE (by norm_num)).2
      (by norm_num) using 1
    module

/-- `one-quarter`: the three lines meet in pairs in exactly one point each, and `P` has the masses
`1, 9, 3`. The triangle `ABP` has `3/13` of the area of `ABC`, and so have `BCQ` and `CAT`, where `Q` is on
`BE` and `CF` and `T` on `CF` and `AD`. The triangle `PQT` between the three lines has `4/13`. These four
triangles together are the triangle `ABC`, and what two of them have in common lies on the three lines,
so that their areas add up. -/
theorem one_quarter (A B C D E F : ℂ) (h : Tri A B C) (hD : D - B = (1 / 4 : ℝ) • (C - B))
    (hE : E - C = (1 / 4 : ℝ) • (A - C)) (hF : F - A = (1 / 4 : ℝ) • (B - A)) :
    ∃ P Q T : ℂ, (∀ X, X ∈ line[ℝ, A, D] ∧ X ∈ line[ℝ, B, E] ↔ X = P) ∧
      (∀ X, X ∈ line[ℝ, B, E] ∧ X ∈ line[ℝ, C, F] ↔ X = Q) ∧
      (∀ X, X ∈ line[ℝ, C, F] ∧ X ∈ line[ℝ, A, D] ↔ X = T) ∧
      (area A B P = 3 * (1 / 13 * area A B C) ∧ area P Q T = 4 * (1 / 13 * area A B C)) ∧
      ((∀ b c : ℝ, b + c ≠ 0 → (Balance b c B C D ↔ b = 3 * c)) ∧
        (∀ c a : ℝ, c + a ≠ 0 → (Balance c a C A E ↔ c = 3 * a)) ∧
        (13 : ℝ) • P = A + (9 : ℝ) • B + (3 : ℝ) • C) ∧
      (area B C Q = 3 / 13 * area A B C ∧ area C A T = 3 / 13 * area A B C ∧
        area P Q T = area A B C - area A B P - area B C Q - area C A T) ∧
      (let S : Fin 4 → Set ℂ := ![convexHull ℝ {A, B, P}, convexHull ℝ {B, C, Q},
          convexHull ℝ {C, A, T}, convexHull ℝ {P, Q, T}];
        convexHull ℝ {A, B, C} = ⋃ i, S i ∧
        ∀ i j, i ≠ j → S i ∩ S j ⊆ line[ℝ, A, D] ∪ line[ℝ, B, E] ∪ line[ℝ, C, F]) := by
  have bD : Balance 3 1 B C D :=
    ⟨by norm_num, by rw [sub_eq_iff_eq_add.1 hD]; module⟩
  have bE : Balance 3 1 C A E :=
    ⟨by norm_num, by rw [sub_eq_iff_eq_add.1 hE]; module⟩
  have bF : Balance 3 1 A B F :=
    ⟨by norm_num, by rw [sub_eq_iff_eq_add.1 hF]; module⟩
  obtain ⟨P, hP⟩ : ∃ P : ℂ, P = (1 / 13 : ℝ) • A + (9 / 13 : ℝ) • B + (3 / 13 : ℝ) • C := ⟨_, rfl⟩
  obtain ⟨Q, hQ⟩ : ∃ P : ℂ, P = (3 / 13 : ℝ) • A + (1 / 13 : ℝ) • B + (9 / 13 : ℝ) • C := ⟨_, rfl⟩
  obtain ⟨T, hT⟩ : ∃ P : ℂ, P = (9 / 13 : ℝ) • A + (3 / 13 : ℝ) • B + (1 / 13 : ℝ) • C := ⟨_, rfl⟩
  have hQ' : Q = (1 / 13 : ℝ) • B + (9 / 13 : ℝ) • C + (3 / 13 : ℝ) • A := by rw [hQ]; module
  have hT' : T = (1 / 13 : ℝ) • C + (9 / 13 : ℝ) • A + (3 / 13 : ℝ) • B := by rw [hT]; module
  have a1 : area A B P = 3 / 13 * area A B C := by
    have := (area_weights A B C (x := 1 / 13) (y := 9 / 13) (z := 3 / 13) (by norm_num)).2.2
    rw [← hP, abs_of_nonneg (by norm_num)] at this
    rw [← this, area_eq, area_eq, ← det_rot P]
  have a2 : area B C Q = 3 / 13 * area A B C := by
    have := (area_weights A B C (x := 3 / 13) (y := 1 / 13) (z := 9 / 13) (by norm_num)).1
    rw [← hQ, abs_of_nonneg (by norm_num)] at this
    rw [← this, area_eq, area_eq, ← det_rot Q]
  have a3 : area C A T = 3 / 13 * area A B C := by
    have := (area_weights A B C (x := 9 / 13) (y := 3 / 13) (z := 1 / 13) (by norm_num)).2.1
    rw [← hT, abs_of_nonneg (by norm_num)] at this
    rw [← this, area_eq, area_eq, ← det_rot T]
  have a4 : area P Q T = 4 / 13 * area A B C := by
    have e : det P Q T = 4 / 13 * det A B C := by
      rw [hP, hQ, hT]; simp [det]; ring
    rw [area_eq, area_eq, e, abs_mul, abs_of_nonneg (by norm_num)]
    ring
  refine ⟨P, Q, T, fun X => hP ▸ common_quarter h bD bE X,
    fun X => hQ' ▸ common_quarter h.rot bE bF X, fun X => hT' ▸ common_quarter h.rot.rot bF bD X,
    ⟨by rw [a1]; ring, by rw [a4]; ring⟩, ⟨fun b c h0 => ?_, fun c a h0 => ?_, by rw [hP]; module⟩,
    ⟨a2, a3, by rw [a1, a2, a3, a4]; ring⟩, ?_, ?_⟩
  · rw [bD.iff h.rot.ne h0]
    constructor <;> intro e <;> linarith
  · rw [bE.iff h.rot.rot.ne h0]
    constructor <;> intro e <;> linarith
  all_goals
    have m0 : ∀ a b c : ℝ, a + b + c = 1 → (a • A + b • B + c • C ∈ convexHull ℝ {A, B, P} ↔
        0 ≤ c ∧ 3 * c ≤ b ∧ c ≤ 3 * a) := fun a b c hs =>
      mem_part h (by rw [hP]; module) hs
    have m1 : ∀ a b c : ℝ, a + b + c = 1 → (a • A + b • B + c • C ∈ convexHull ℝ {B, C, Q} ↔
        0 ≤ a ∧ 3 * a ≤ c ∧ a ≤ 3 * b) := fun a b c hs => by
      rw [← mem_part h.rot (P := Q) (by rw [hQ]; module) (by linarith : b + c + a = 1),
        show b • B + c • C + a • A = a • A + b • B + c • C by module]
    have m2 : ∀ a b c : ℝ, a + b + c = 1 → (a • A + b • B + c • C ∈ convexHull ℝ {C, A, T} ↔
        0 ≤ b ∧ 3 * b ≤ a ∧ b ≤ 3 * c) := fun a b c hs => by
      rw [← mem_part h.rot.rot (P := T) (by rw [hT]; module) (by linarith : c + a + b = 1),
        show c • C + a • A + b • B = a • A + b • B + c • C by module]
    have m3 : ∀ a b c : ℝ, a + b + c = 1 → (a • A + b • B + c • C ∈ convexHull ℝ {P, Q, T} ↔
        b ≤ 3 * c ∧ c ≤ 3 * a ∧ a ≤ 3 * b) := fun a b c hs => mem_middle h hP hQ hT hs
    have iA : A ∈ convexHull ℝ {A, B, C} := subset_convexHull _ _ (by simp)
    have iB : B ∈ convexHull ℝ {A, B, C} := subset_convexHull _ _ (by simp)
    have iC : C ∈ convexHull ℝ {A, B, C} := subset_convexHull _ _ (by simp)
    have iP : P ∈ convexHull ℝ {A, B, C} :=
      mem_hull.2 ⟨_, _, _, by norm_num, by norm_num, by norm_num, by norm_num, hP⟩
    have iQ : Q ∈ convexHull ℝ {A, B, C} :=
      mem_hull.2 ⟨_, _, _, by norm_num, by norm_num, by norm_num, by norm_num, hQ⟩
    have iT : T ∈ convexHull ℝ {A, B, C} :=
      mem_hull.2 ⟨_, _, _, by norm_num, by norm_num, by norm_num, by norm_num, hT⟩
    have sub : ∀ {X Y Z : ℂ}, X ∈ convexHull ℝ {A, B, C} → Y ∈ convexHull ℝ {A, B, C} →
        Z ∈ convexHull ℝ {A, B, C} → convexHull ℝ {X, Y, Z} ⊆ convexHull ℝ {A, B, C} :=
      fun hX hY hZ => convexHull_min (Set.insert_subset hX (Set.insert_subset hY
        (Set.singleton_subset_iff.2 hZ))) (convex_convexHull _ _)
    have subs : ∀ i, (![convexHull ℝ {A, B, P}, convexHull ℝ {B, C, Q}, convexHull ℝ {C, A, T},
        convexHull ℝ {P, Q, T}] : Fin 4 → Set ℂ) i ⊆ convexHull ℝ {A, B, C} := by
      intro i
      fin_cases i
      exacts [sub iA iB iP, sub iB iC iQ, sub iC iA iT, sub iP iQ iT]
  · refine Set.Subset.antisymm (fun X hX => ?_) (Set.iUnion_subset subs)
    obtain ⟨a, b, c, ha, hb, hc, hs, rfl⟩ := mem_hull.1 hX
    rw [Set.mem_iUnion]
    by_cases k1 : b ≤ 3 * c
    · by_cases k3 : a ≤ 3 * b
      · by_cases k2 : c ≤ 3 * a
        · exact ⟨3, (m3 a b c hs).2 ⟨k1, k2, k3⟩⟩
        · exact ⟨1, (m1 a b c hs).2 ⟨ha, by linarith, k3⟩⟩
      · exact ⟨2, (m2 a b c hs).2 ⟨hb, by linarith, k1⟩⟩
    · by_cases k2 : c ≤ 3 * a
      · exact ⟨0, (m0 a b c hs).2 ⟨hc, by linarith, k2⟩⟩
      · exact ⟨1, (m1 a b c hs).2 ⟨ha, by linarith, by linarith⟩⟩
  · rintro i j hij X ⟨hi, hj⟩
    obtain ⟨a, b, c, ha, hb, hc, hs, rfl⟩ := mem_hull.1 (subs i hi)
    have reg : ∀ i, a • A + b • B + c • C ∈ (![convexHull ℝ {A, B, P}, convexHull ℝ {B, C, Q},
        convexHull ℝ {C, A, T}, convexHull ℝ {P, Q, T}] : Fin 4 → Set ℂ) i →
        (![3 * c ≤ b ∧ c ≤ 3 * a, 3 * a ≤ c ∧ a ≤ 3 * b, 3 * b ≤ a ∧ b ≤ 3 * c,
          b ≤ 3 * c ∧ c ≤ 3 * a ∧ a ≤ 3 * b] : Fin 4 → Prop) i := by
      intro i hi
      fin_cases i
      exacts [((m0 a b c hs).1 hi).2, ((m1 a b c hs).1 hi).2, ((m2 a b c hs).1 hi).2,
        (m3 a b c hs).1 hi]
    have ri := reg i hi
    have rj := reg j hj
    have key : (b = 3 * c ∨ c = 3 * a) ∨ a = 3 * b := by
      clear reg hi hj m0 m1 m2 m3
      fin_cases i <;> fin_cases j <;> first
        | exact absurd rfl hij
        | (simp only [Fin.mk_one, Fin.zero_eta, Fin.reduceFinMk, Matrix.cons_val] at ri rj
           first
            | exact .inl (.inl (by linarith [ri.1, ri.2, rj.1, rj.2]))
            | exact .inl (.inr (by linarith [ri.1, ri.2, rj.1, rj.2]))
            | exact .inr (by linarith [ri.1, ri.2, rj.1, rj.2]))
    refine key.imp (Or.imp (fun k => ?_) fun k => ?_) fun k => ?_
    · exact (h.cevian bD hs).2 (by linarith)
    · rw [show a • A + b • B + c • C = b • B + c • C + a • A by module]
      exact (h.rot.cevian bE (by linarith)).2 (by linarith)
    · rw [show a • A + b • B + c • C = c • C + a • A + b • B by module]
      exact (h.rot.rot.cevian bF (by linarith)).2 (by linarith)

end Areas

/-! ### Above and below -/

section Water

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- The line `l` crosses the side with the ends `X` and `Y` between its ends. -/
def Crosses (l : AffineSubspace ℝ V) (X Y : V) : Prop := ∃ P ∈ l, Sbtw ℝ X P Y

/-- The value at an average of two points. -/
theorem value (h : V →ᵃ[ℝ] ℝ) (X Y : V) (t : ℝ) :
    h ((1 - t) • X + t • Y) = (1 - t) * h X + t * h Y := by
  rw [← AffineMap.lineMap_apply_module, AffineMap.apply_lineMap, AffineMap.lineMap_apply_module,
    smul_eq_mul, smul_eq_mul]

/-- In a plane the zeros of an affine function that is not constant are a line. -/
theorem exists_zero_line (hd : HasDim ℝ V 2) (h : V →ᵃ[ℝ] ℝ) {P X : V} (hP : h P = 0)
    (hX : h X ≠ 0) : ∃ l : AffineSubspace ℝ V, IsLine l ∧ ∀ Y, Y ∈ l ↔ h Y = 0 := by
  have := hd.1
  have e : ∀ Y, h.linear (Y - P) = h Y := fun Y => by
    have := h.linear_apply_vsub Y P
    rwa [vsub_eq_sub, vsub_eq_sub, hP, sub_zero] at this
  refine ⟨AffineSubspace.mk' P (LinearMap.ker h.linear), ⟨⟨P, AffineSubspace.self_mem_mk' _ _⟩, ?_⟩,
    fun Y => ?_⟩
  · rw [AffineSubspace.direction_mk']
    have r := LinearMap.finrank_range_add_finrank_ker h.linear
    have s : LinearMap.range h.linear = ⊤ := LinearMap.range_eq_top.2 fun c =>
      ⟨(c / h X) • (X - P), by rw [map_smul, e, smul_eq_mul, div_mul_cancel₀ _ hX]⟩
    rw [s, finrank_top, Module.finrank_self, hd.2] at r
    omega
  · rw [AffineSubspace.mem_mk', LinearMap.mem_ker, vsub_eq_sub, e]

/-- In a plane every line is the set of the zeros of an affine function, its height. The shift `m`
raises every height by `1`. -/
theorem exists_height (hd : HasDim ℝ V 2) {l : AffineSubspace ℝ V} (hl : IsLine l) :
    ∃ (h : V →ᵃ[ℝ] ℝ) (m : V), (∀ Y, Y ∈ l ↔ h Y = 0) ∧ ∀ (X : V) (c : ℝ), h (X + c • m) = h X + c := by
  have := hd.1
  obtain ⟨⟨P, hP⟩, hdim⟩ := hl
  obtain ⟨f, f0, hf⟩ := Submodule.exists_le_ker_of_lt_top l.direction
    (lt_top_iff_ne_top.2 fun e => by rw [e, finrank_top, hd.2] at hdim; omega)
  obtain ⟨v, hv⟩ : ∃ v, f v ≠ 0 := by
    by_contra k
    push Not at k
    exact f0 (LinearMap.ext k)
  have r := LinearMap.finrank_range_add_finrank_ker f
  have s : LinearMap.range f = ⊤ := LinearMap.range_eq_top.2 fun c =>
    ⟨(c / f v) • v, by rw [map_smul, smul_eq_mul, div_mul_cancel₀ _ hv]⟩
  rw [s, finrank_top, Module.finrank_self, hd.2] at r
  have e : l.direction = LinearMap.ker f :=
    Submodule.eq_of_le_of_finrank_eq hf (by rw [hdim]; omega)
  refine ⟨f.toAffineMap - AffineMap.const ℝ V (f P), (1 / f v) • v, fun Y => ?_, fun X c => ?_⟩
  · rw [← AffineSubspace.vsub_right_mem_direction_iff_mem hP, e, LinearMap.mem_ker, vsub_eq_sub,
      map_sub]
    rfl
  · change f (X + c • (1 / f v) • v) - f P = f X - f P + c
    rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul, one_div_mul_cancel hv]
    ring

/-- A side is crossed between its ends exactly when these lie on different sides of the line. -/
theorem crosses_iff {l : AffineSubspace ℝ V} {X Y : V} (hX : X ∉ l) (hY : Y ∉ l) :
    Crosses l X Y ↔ l.SOppSide X Y := by
  constructor
  · rintro ⟨P, hP, hs⟩
    exact ⟨AffineSubspace.wOppSide_iff_exists_wbtw.2 ⟨P, hP, hs.1⟩, hX, hY⟩
  · rintro ⟨hw, -, -⟩
    obtain ⟨P, hP, hs⟩ := AffineSubspace.wOppSide_iff_exists_wbtw.1 hw
    exact ⟨P, hP, hs, fun e => hX (e ▸ hP), fun e => hY (e ▸ hP)⟩

/-- The heights tell the sides. -/
theorem sides {l : AffineSubspace ℝ V} {h : V →ᵃ[ℝ] ℝ} {m : V} (hl : ∀ Y, Y ∈ l ↔ h Y = 0)
    (hm : ∀ (X : V) (c : ℝ), h (X + c • m) = h X + c) {X Y : V} (hX : h X ≠ 0) (hY : h Y ≠ 0) :
    (l.SOppSide X Y ↔ h X * h Y < 0) ∧ (l.SSameSide X Y ↔ 0 < h X * h Y) := by
  have foot : ∀ Z : V, Z + (-h Z) • m ∈ l := fun Z => (hl _).2 (by rw [hm]; ring)
  have shift : ∀ Z : V, Z -ᵥ (Z + (-h Z) • m) = h Z • m := fun Z => by rw [vsub_eq_sub]; module
  have nX : X ∉ l := fun k => hX ((hl _).1 k)
  have nY : Y ∉ l := fun k => hY ((hl _).1 k)
  have opp : h X * h Y < 0 → l.SOppSide X Y := fun k =>
    AffineSubspace.sOppSide_of_vsub_eq_smul (foot X) (foot Y) (shift X) (shift Y) k.le nX nY
  have same : 0 < h X * h Y → l.SSameSide X Y := fun k =>
    AffineSubspace.sSameSide_of_vsub_eq_smul (foot X) (foot Y) (shift X) (shift Y) k.le nX nY
  rcases lt_or_gt_of_ne (mul_ne_zero hX hY) with k | k
  · exact ⟨⟨fun _ => k, opp⟩, ⟨fun q => absurd (opp k) q.1.not_sOppSide, fun q => absurd k q.not_gt⟩⟩
  · exact ⟨⟨fun q => absurd q (same k).1.not_sOppSide, fun q => absurd k q.not_gt⟩, ⟨fun _ => k, same⟩⟩

/-- `waterline`: `h` is any function on a real plane that respects averages and has the values `2`,
`-1`, `4` at the corners. There is exactly one such function. The points with `h = 0` are a line `l`; it
meets the line `AB` in exactly one point `F` and the line `CA` in exactly one point `E`, and the two
ratios are `2` and `-2`. `F` is between `A` and `B`; `A` and `C` are on the same side of `l`, and `E` is not
between them. In general, if the balance point of `a` in `X` and `b` in `Y` has the height `0`, then
`a h(X) + b h(Y) = 0`, and the ratio is `b / a = - h(X) / h(Y)`, where `h(X)` and `h(Y)` are not `0`. -/
theorem waterline (V : Type*) [AddCommGroup V] [Module ℝ V] (hd : HasDim ℝ V 2) (A B C : V)
    (tri : Tri A B C) :
    (∀ h : V → ℝ, IsAffine ℝ h → h A = 2 → h B = -1 → h C = 4 →
      ∃ (l : AffineSubspace ℝ V) (E F : V), IsLine l ∧ (∀ X, X ∈ l ↔ h X = 0) ∧
        (∀ X, X ∈ l ∧ X ∈ line[ℝ, A, B] ↔ X = F) ∧ (∀ X, X ∈ l ∧ X ∈ line[ℝ, C, A] ↔ X = E) ∧
        (∀ t : ℝ, IsRatio (F - A) (B - F) t ↔ t = 2) ∧
        (∀ t : ℝ, IsRatio (E - C) (A - E) t ↔ t = -2) ∧
        Sbtw ℝ A F B ∧ l.SSameSide A C ∧ ¬ Wbtw ℝ C E A) ∧
    (∃! h : V → ℝ, IsAffine ℝ h ∧ h A = 2 ∧ h B = -1 ∧ h C = 4) ∧
    ∀ h : V → ℝ, IsAffine ℝ h → ∀ (X Y P : V) (a b : ℝ), X ≠ Y → Balance a b X Y P → h P = 0 →
      a * h X + b * h Y = 0 ∧ (h X ≠ 0 → h Y ≠ 0 →
        b / a = -(h X / h Y) ∧ ∀ t : ℝ, IsRatio (P - X) (Y - P) t ↔ t = -(h X / h Y)) := by
  refine ⟨fun h hh hA hB hC => ?_, (ThreePoints.three_images hd tri _ _ _).1,
    fun h hh X Y P a b hXY hb hP => ?_⟩
  · obtain ⟨g, rfl⟩ := ThreePoints.isAffine_iff_exists.1 hh
    have zF : g ((1 - 2 / 3 : ℝ) • A + (2 / 3 : ℝ) • B) = 0 := by rw [value, hA, hB]; norm_num
    have zE : g ((1 - 2 : ℝ) • C + (2 : ℝ) • A) = 0 := by rw [value, hA, hC]; norm_num
    obtain ⟨l, hl, hz⟩ := exists_zero_line hd g zF (X := A) (by rw [hA]; norm_num)
    obtain ⟨g', m, hz', hm⟩ := exists_height hd hl
    have bF : Balance 1 2 A B ((1 - 2 / 3 : ℝ) • A + (2 / 3 : ℝ) • B) := ⟨by norm_num, by module⟩
    have bE : Balance (-1) 2 C A ((1 - 2 : ℝ) • C + (2 : ℝ) • A) := ⟨by norm_num, by module⟩
    have nA : A ∉ l := fun k => by have := (hz A).1 k; rw [hA] at this; norm_num at this
    have nC : C ∉ l := fun k => by have := (hz C).1 k; rw [hC] at this; norm_num at this
    have nB : B ∉ l := fun k => by have := (hz B).1 k; rw [hB] at this; norm_num at this
    refine ⟨l, _, _, hl, hz, fun X => ⟨?_, ?_⟩, fun X => ⟨?_, ?_⟩,
      fun t => (bF.ratio tri.ne one_ne_zero t).trans (by norm_num),
      fun t => (bE.ratio tri.rot.rot.ne (by norm_num) t).trans (by norm_num), ?_, ?_, ?_⟩
    · rintro ⟨h1, h2⟩
      obtain ⟨t, rfl⟩ := mem_line'.1 h2
      have := (hz _).1 h1
      rw [value, hA, hB] at this
      obtain rfl : t = 2 / 3 := by linarith
      rfl
    · rintro rfl
      exact ⟨(hz _).2 zF, mem_line'.2 ⟨_, rfl⟩⟩
    · rintro ⟨h1, h2⟩
      obtain ⟨t, rfl⟩ := mem_line'.1 h2
      have := (hz _).1 h1
      rw [value, hA, hC] at this
      obtain rfl : t = 2 := by linarith
      rfl
    · rintro rfl
      exact ⟨(hz _).2 zE, mem_line'.2 ⟨_, rfl⟩⟩
    · exact ⟨⟨2 / 3, by norm_num, AffineMap.lineMap_apply_module _ _ _⟩,
        fun e => nA (e ▸ (hz _).2 zF), fun e => nB (e ▸ (hz _).2 zF)⟩
    · by_contra k
      -- otherwise a point between `A` and `C` has the height `0`, but there `h` is positive
      have k1 : ¬ 0 < g' A * g' C := fun q =>
        k ((sides hz' hm (fun q => nA ((hz' _).2 q)) fun q => nC ((hz' _).2 q)).2.2 q)
      have k2 : l.SOppSide A C := (sides hz' hm (fun q => nA ((hz' _).2 q))
        fun q => nC ((hz' _).2 q)).1.2 (lt_of_le_of_ne (not_lt.1 k1)
          (mul_ne_zero (fun q => nA ((hz' _).2 q)) fun q => nC ((hz' _).2 q)))
      obtain ⟨P, hP, ⟨t, ⟨t0, t1⟩, rfl⟩⟩ := AffineSubspace.wOppSide_iff_exists_wbtw.1 k2.1
      have := (hz _).1 hP
      rw [AffineMap.lineMap_apply_module, value, hA, hC] at this
      linarith
    · rintro ⟨t, ⟨t0, t1⟩, e⟩
      have := congrArg g e
      rw [AffineMap.lineMap_apply_module, value, zE, hA, hC] at this
      linarith
  · obtain ⟨g, rfl⟩ := ThreePoints.isAffine_iff_exists.1 hh
    have h1 := hb.1
    have e : a * g X + b * g Y = 0 := by
      have e1 : P = (1 - b / (a + b)) • X + (b / (a + b)) • Y := by
        rw [show 1 - b / (a + b) = a / (a + b) by field_simp; ring]; exact hb.eq
      rw [e1, value] at hP
      field_simp at hP
      linear_combination hP
    refine ⟨e, fun hX hY => ?_⟩
    have a0 : a ≠ 0 := by
      rintro rfl
      rw [zero_mul, zero_add, mul_eq_zero, or_iff_left hY] at e
      exact h1 (by rw [e, add_zero])
    have q : b / a = -(g X / g Y) := by
      rw [← neg_div, div_eq_div_iff a0 hY]; linear_combination e
    exact ⟨q, fun t => q ▸ hb.ratio hXY a0 t⟩

/-- Three numbers that are not `0` have the same sign, or one of them is alone with its sign. -/
theorem signs (f : Fin 3 → ℝ) (hf : ∀ i, f i ≠ 0) : (∀ i j, 0 < f i * f j) ∨
    ∃ i, f i * f (i + 1) < 0 ∧ f i * f (i + 2) < 0 ∧ 0 < f (i + 1) * f (i + 2) := by
  by_cases k : ∃ i, f i * f (i + 1) < 0 ∧ f i * f (i + 2) < 0
  · obtain ⟨i, h1, h2⟩ := k
    refine .inr ⟨i, h1, h2, ?_⟩
    have := mul_pos_of_neg_of_neg h1 h2
    have p := mul_self_pos.2 (hf i)
    exact (mul_pos_iff_of_pos_left p).1 (by linarith : 0 < f i * f i * (f (i + 1) * f (i + 2)))
  · left
    push Not at k
    have h0 := k 0
    have h1 := k 1
    have h2 := k 2
    simp only [Fin.isValue, zero_add, Fin.reduceAdd] at h0 h1 h2
    have n0 := hf 0
    have n1 := hf 1
    have n2 := hf 2
    have neg : ∀ {x y : ℝ}, x < 0 → 0 < y → x * y < 0 := mul_neg_of_neg_of_pos
    have neg' : ∀ {x y : ℝ}, 0 < x → y < 0 → x * y < 0 := mul_neg_of_pos_of_neg
    have pos : (∀ i, 0 < f i) ∨ ∀ i, f i < 0 := by
      simp only [Fin.forall_fin_succ, Fin.succ_zero_eq_one,
        Fin.succ_one_eq_two, IsEmpty.forall_iff, and_true]
      rcases lt_or_gt_of_ne n0 with a | a <;> rcases lt_or_gt_of_ne n1 with b | b <;>
        rcases lt_or_gt_of_ne n2 with c | c <;> first
        | exact .inl ⟨a, b, c⟩
        | exact .inr ⟨a, b, c⟩
        | exact absurd (h0 (neg ‹_› ‹_›)) (neg ‹_› ‹_›).not_ge
        | exact absurd (h0 (neg' ‹_› ‹_›)) (neg' ‹_› ‹_›).not_ge
        | exact absurd (h1 (neg ‹_› ‹_›)) (neg ‹_› ‹_›).not_ge
        | exact absurd (h1 (neg' ‹_› ‹_›)) (neg' ‹_› ‹_›).not_ge
        | exact absurd (h2 (neg ‹_› ‹_›)) (neg ‹_› ‹_›).not_ge
        | exact absurd (h2 (neg' ‹_› ‹_›)) (neg' ‹_› ‹_›).not_ge
    rcases pos with p | p
    · exact fun i j => mul_pos (p i) (p j)
    · exact fun i j => mul_pos_of_neg_of_neg (p i) (p j)

/-- The corners `i` for which the line crosses the opposite side between its ends. -/
def crossed (l : AffineSubspace ℝ V) (T : Fin 3 → V) : Set (Fin 3) :=
  {i | Crosses l (T (i + 1)) (T (i + 2))}

/-- `how-many-sides`: for every triangle in a real plane, the numbers of sides that a line without a
corner crosses between their ends are exactly `0` and `2`. So the first option is right, and the other
three name other sets of numbers. A side is crossed exactly when its ends lie on different sides of the
line. For every such line either all three corners are on the same side, and no side is crossed, or one
corner `i` is alone on its side, and exactly the two sides at this corner are crossed. -/
theorem how_many_sides (V : Type*) [AddCommGroup V] [Module ℝ V] (hd : HasDim ℝ V 2)
    (T : Fin 3 → V) (tri : Tri (T 0) (T 1) (T 2)) :
    let numbers : Set ℕ :=
      {k | ∃ l : AffineSubspace ℝ V, IsLine l ∧ (∀ i, T i ∉ l) ∧ (crossed l T).ncard = k}
    (numbers = {0, 2} ∧ numbers ≠ {1, 2} ∧ numbers ≠ {2} ∧ numbers ≠ {0, 1, 2, 3}) ∧
    ∀ l : AffineSubspace ℝ V, IsLine l → (∀ i, T i ∉ l) →
      (∀ i j, Crosses l (T i) (T j) ↔ l.SOppSide (T i) (T j)) ∧
      ((∀ i j, l.SSameSide (T i) (T j)) ∧ crossed l T = ∅ ∨
        ∃ i, l.SOppSide (T i) (T (i + 1)) ∧ l.SOppSide (T i) (T (i + 2)) ∧
          l.SSameSide (T (i + 1)) (T (i + 2)) ∧ crossed l T = {i + 1, i + 2}) := by
  have main : ∀ l : AffineSubspace ℝ V, IsLine l → (∀ i, T i ∉ l) →
      ((∀ i j, l.SSameSide (T i) (T j)) ∧ crossed l T = ∅ ∨
        ∃ i, l.SOppSide (T i) (T (i + 1)) ∧ l.SOppSide (T i) (T (i + 2)) ∧
          l.SSameSide (T (i + 1)) (T (i + 2)) ∧ crossed l T = {i + 1, i + 2}) := by
    intro l hl hT
    obtain ⟨h, m, hz, hm⟩ := exists_height hd hl
    have n : ∀ i, h (T i) ≠ 0 := fun i k => hT i ((hz _).2 k)
    have opp := fun i j => (sides hz hm (n i) (n j)).1
    have same := fun i j => (sides hz hm (n i) (n j)).2
    have cr : ∀ i, i ∈ crossed l T ↔ h (T (i + 1)) * h (T (i + 2)) < 0 := fun i =>
      (crosses_iff (hT _) (hT _)).trans (opp _ _)
    rcases signs (fun i => h (T i)) n with k | ⟨i, k1, k2, k3⟩
    · refine .inl ⟨fun i j => (same i j).2 (k i j), Set.eq_empty_iff_forall_notMem.2 fun i hi => ?_⟩
      exact absurd ((cr i).1 hi) (k _ _).not_gt
    · refine .inr ⟨i, (opp _ _).2 k1, (opp _ _).2 k2, (same _ _).2 k3, Set.ext fun j => ?_⟩
      have a1 : ∀ i j : Fin 3, j = i ∨ j = i + 1 ∨ j = i + 2 := by decide
      have a2 : ∀ i : Fin 3, i + 1 + 1 = i + 2 ∧ i + 1 + 2 = i ∧ i + 2 + 1 = i ∧ i + 2 + 2 = i + 1 ∧
        i ≠ i + 1 ∧ i ≠ i + 2 := by decide
      obtain ⟨b1, b2, b3, b4, b5, b6⟩ := a2 i
      rw [cr, Set.mem_insert_iff, Set.mem_singleton_iff]
      rcases a1 i j with rfl | rfl | rfl
      · exact ⟨fun q => absurd q k3.not_gt, fun q => (q.elim b5 b6).elim⟩
      · rw [b1, b2, mul_comm]
        exact ⟨fun _ => .inl rfl, fun _ => k2⟩
      · rw [b3, b4]
        exact ⟨fun _ => .inr rfl, fun _ => k1⟩
  have ex : ∀ a b c : ℝ, a ≠ 0 → b ≠ 0 → c ≠ 0 → (∃ P : V, ∀ g : V →ᵃ[ℝ] ℝ, g (T 0) = a →
      g (T 1) = b → g (T 2) = c → g P = 0) → ∃ (l : AffineSubspace ℝ V) (g : V →ᵃ[ℝ] ℝ), IsLine l ∧
      (∀ i, T i ∉ l) ∧ (∀ Y, Y ∈ l ↔ g Y = 0) ∧ g (T 0) = a ∧ g (T 1) = b ∧ g (T 2) = c := by
    rintro a b c ha hb hc ⟨P, hP⟩
    obtain ⟨f, ⟨hf, h0, h1, h2⟩, -⟩ := (ThreePoints.three_images hd tri a b c).1
    obtain ⟨g, rfl⟩ := ThreePoints.isAffine_iff_exists.1 hf
    obtain ⟨l, hl, hz⟩ := exists_zero_line hd g (hP g h0 h1 h2) (X := T 0) (by rwa [h0])
    refine ⟨l, g, hl, fun i => ?_, hz, h0, h1, h2⟩
    rw [hz]
    fin_cases i
    exacts [h0 ▸ ha, h1 ▸ hb, h2 ▸ hc]
  have num : {k | ∃ l : AffineSubspace ℝ V, IsLine l ∧ (∀ i, T i ∉ l) ∧
      (crossed l T).ncard = k} = ({0, 2} : Set ℕ) := by
    have two : ∀ i : Fin 3, ({i + 1, i + 2} : Set (Fin 3)).ncard = 2 := fun i =>
      Set.ncard_pair (by revert i; decide)
    ext k
    constructor
    · rintro ⟨l, hl, hT, rfl⟩
      rcases main l hl hT with ⟨-, e⟩ | ⟨i, -, -, -, e⟩
      · rw [e, Set.ncard_empty]; exact .inl rfl
      · rw [e, two]; exact .inr rfl
    · rintro (rfl | rfl)
      · -- heights `1`, `1`, `2`
        obtain ⟨l, g, hl, hT, hz, h0, h1, h2⟩ := ex 1 1 2 (by norm_num) (by norm_num) (by norm_num)
          ⟨(1 - (-1) : ℝ) • T 0 + (-1 : ℝ) • T 2, fun g h0 _ h2 => by
            rw [value, h0, h2]; norm_num⟩
        refine ⟨l, hl, hT, ?_⟩
        rcases main l hl hT with ⟨-, e⟩ | ⟨i, h3, h4, -, -⟩
        · rw [e, Set.ncard_empty]
        · exfalso
          obtain ⟨P, hP, ⟨t, ⟨t0, t1⟩, rfl⟩⟩ := AffineSubspace.wOppSide_iff_exists_wbtw.1 h3.1
          have p : ∀ i, 0 < g (T i) := by
            intro i
            fin_cases i
            exacts [h0 ▸ one_pos, h1 ▸ one_pos, h2 ▸ two_pos]
          have q := (hz _).1 hP
          rw [AffineMap.lineMap_apply_module, value] at q
          nlinarith [p i, p (i + 1), mul_nonneg (sub_nonneg.2 t1) (p i).le,
            mul_nonneg t0 (p (i + 1)).le]
      · -- heights `1`, `-1`, `-1`
        obtain ⟨l, g, hl, hT, hz, h0, h1, h2⟩ := ex 1 (-1) (-1) (by norm_num) (by norm_num)
          (by norm_num) ⟨(1 - 1 / 2 : ℝ) • T 0 + (1 / 2 : ℝ) • T 1, fun g h0 h1 _ => by
            rw [value, h0, h1]; norm_num⟩
        refine ⟨l, hl, hT, ?_⟩
        rcases main l hl hT with ⟨h3, -⟩ | ⟨i, -, -, -, e⟩
        · exfalso
          refine (h3 0 1).1.not_sOppSide ⟨AffineSubspace.wOppSide_iff_exists_wbtw.2
            ⟨(1 - 1 / 2 : ℝ) • T 0 + (1 / 2 : ℝ) • T 1, (hz _).2 (by rw [value, h0, h1]; norm_num),
              1 / 2, by norm_num, AffineMap.lineMap_apply_module _ _ _⟩, hT 0, hT 1⟩
        · rw [e, two]
  intro numbers
  have num' : numbers = {0, 2} := num
  refine ⟨⟨num', ?_, ?_, ?_⟩, fun l hl hT => ⟨fun i j => crosses_iff (hT i) (hT j), main l hl hT⟩⟩ <;>
    rw [num'] <;> intro e
  · have := e.subset (.inl rfl); simp at this
  · have := e.subset (.inl rfl); simp at this
  · have := e.superset (.inr (.inl rfl)); simp at this

end Water

/-- `two-midpoints`: there is no such point `F`. The shift from `D` to `E` is half the shift from `B` to
`A`, and the line `DE` is parallel to `AB` and has no point in common with it. For every function `h`
that respects averages and is `0` in `D` and `E`, `h(A)` and `h(B)` are `-h(C)`; if `h(C)` is not `0`, no
point of `AB` has the height `0`. In a plane there is such a function with `h(C) = 1`. The first two ratios
are `1`, so the theorem of Menelaus asks for the ratio `-1`, and no point `F` has it. -/
theorem two_midpoints (V : Type*) [AddCommGroup V] [Module ℝ V] (A B C D E : V) (h : Tri A B C)
    (hD : D = midpoint ℝ B C) (hE : E = midpoint ℝ C A) :
    (¬ ∃ F ∈ line[ℝ, A, B], Collinear ℝ {D, E, F}) ∧
    (E - D = (1 / 2 : ℝ) • (A - B) ∧ Par line[ℝ, D, E] line[ℝ, A, B] ∧
      line[ℝ, D, E] ≠ line[ℝ, A, B] ∧ ∀ X ∈ line[ℝ, A, B], X ∉ line[ℝ, D, E]) ∧
    (∀ g : V → ℝ, IsAffine ℝ g → g D = 0 → g E = 0 → g B = -g C ∧ g A = -g C ∧
      (g C ≠ 0 → ∀ X ∈ line[ℝ, A, B], g X ≠ 0)) ∧
    (HasDim ℝ V 2 → ∃ g : V → ℝ, IsAffine ℝ g ∧ g D = 0 ∧ g E = 0 ∧ g C = 1) ∧
    (IsRatio (D - B) (C - D) (1 : ℝ) ∧ IsRatio (E - C) (A - E) (1 : ℝ) ∧
      ¬ ∃ F : V, IsRatio (F - A) (B - F) (-1 : ℝ)) := by
  have eD : D = (1 - 1 / 2 : ℝ) • B + (1 / 2 : ℝ) • C := by
    rw [hD, midpoint_eq_smul_add, invOf_eq_inv]; module
  have eE : E = (1 - 1 / 2 : ℝ) • C + (1 / 2 : ℝ) • A := by
    rw [hE, midpoint_eq_smul_add, invOf_eq_inv]; module
  have bD : Balance 1 1 B C D := ⟨by norm_num, by rw [eD]; module⟩
  have bE : Balance 1 1 C A E := ⟨by norm_num, by rw [eE]; module⟩
  have sh : E - D = (1 / 2 : ℝ) • (A - B) := by rw [eD, eE]; module
  have nDE : D ≠ E := fun e => by
    rw [e, sub_self, eq_comm, smul_eq_zero, sub_eq_zero] at sh
    exact sh.elim (by norm_num) h.ne
  have dis : ∀ X ∈ line[ℝ, A, B], X ∉ line[ℝ, D, E] := by
    intro X h1 h2
    obtain ⟨s, h1⟩ := mem_line'.1 h1
    obtain ⟨t, h2⟩ := mem_line'.1 h2
    have := (h.inj (x := 1 - s) (y := s) (z := 0) (x' := t / 2) (y' := (1 - t) / 2) (z' := 1 / 2)
      (by ring) (by
        rw [h1, eD, eE] at h2
        linear_combination (norm := module) h2)).2.2
    norm_num at this
  refine ⟨?_, ⟨sh, (par_iff nDE h.ne).2 ⟨-2, by norm_num, ?_⟩, fun e => ?_, dis⟩,
    fun g hg h1 h2 => ?_, fun hd => ?_, (bD.ratio h.rot.ne one_ne_zero _).2 (by norm_num),
    (bE.ratio h.rot.rot.ne one_ne_zero _).2 (by norm_num), ?_⟩
  · rintro ⟨F, hF, hc⟩
    exact dis F hF (hc.mem_affineSpan_of_mem_of_ne (by simp) (by simp) (by simp) nDE)
  · rw [vsub_eq_sub, vsub_eq_sub, sh]; module
  · have hA := left_mem_affineSpan_pair ℝ A B
    exact dis A hA (e ▸ hA)
  · obtain ⟨g, rfl⟩ := ThreePoints.isAffine_iff_exists.1 hg
    rw [eD, value] at h1
    rw [eE, value] at h2
    have k1 : g B = -g C := by linarith
    have k2 : g A = -g C := by linarith
    refine ⟨k1, k2, fun k X hX => ?_⟩
    obtain ⟨t, rfl⟩ := mem_line'.1 hX
    rw [value, k1, k2]
    intro e
    exact k (by linarith)
  · obtain ⟨g, ⟨hg, hA, hB, hC⟩, -⟩ := (ThreePoints.three_images hd h (-1 : ℝ) (-1 : ℝ) (1 : ℝ)).1
    refine ⟨g, hg, ?_, ?_, hC⟩ <;> obtain ⟨g, rfl⟩ := ThreePoints.isAffine_iff_exists.1 hg
    · rw [eD, value, hB, hC]; norm_num
    · rw [eE, value, hA, hC]; norm_num
  · rintro ⟨F, -, e⟩
    apply h.ne
    rw [← sub_eq_zero] at e ⊢
    rw [← neg_eq_zero, ← e]
    module

end Arche.Drills.Items.MassesAndWater
