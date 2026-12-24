import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Basic
import Mathlib.Tactic

namespace Arche.Lessons.Triangles.AreaProofs
variable {K : Type*} [Field K]

/-- The determinant of two vectors of the plane `K²`. -/
def det (u v : K × K) : K := u.1 * v.2 - u.2 * v.1

/-- The point `(1-t)X + tY`. -/
def pt (t : K) (X Y : K × K) : K × K := (1 - t) • X + t • Y

/-- The line through `X` and `Y`; it is used only for `X ≠ Y`. -/
def line (X Y : K × K) : Set (K × K) := {Z | ∃ t, Z = pt t X Y}

/-- The three points lie on one line. -/
def Collinear (X Y Z : K × K) : Prop :=
  ∃ P Q, P ≠ Q ∧ X ∈ line P Q ∧ Y ∈ line P Q ∧ Z ∈ line P Q

/-- The lines `XY` and `ZW` have the same direction. -/
def Parallel (X Y Z W : K × K) : Prop := ∃ k : K, k ≠ 0 ∧ W - Z = k • (Y - X)

/-- `[XYZ]`, over the real numbers twice the signed area. -/
def area (X Y Z : K × K) : K := det (Y - X) (Z - X)

lemma area_swap (X Y Z : K × K) : area X Z Y = -area X Y Z := by
  simp [area, det]; ring

lemma area_cycle (X Y Z : K × K) : area Y Z X = area X Y Z := by
  simp [area, det]; ring

lemma area_first (X Y : K × K) : area X Y X = 0 := by simp [area, det]

lemma area_last (X Y : K × K) : area X Y Y = 0 := by simp [area, det]; ring

lemma area_pt (t : K) (X Y Z W : K × K) :
    area X Y (pt t Z W) = (1 - t) * area X Y Z + t * area X Y W := by
  simp [area, det, pt]; ring

/-- The value `0` characterises the points of a line. -/
lemma mem_line {X Y : K × K} (h : X ≠ Y) (Z : K × K) : Z ∈ line X Y ↔ area X Y Z = 0 := by
  constructor
  · rintro ⟨t, rfl⟩
    simp [area, det, pt]; ring
  · intro e
    simp only [area, det, Prod.fst_sub, Prod.snd_sub] at e
    by_cases h1 : Y.1 - X.1 = 0
    · have h2 : Y.2 - X.2 ≠ 0 := fun h2 =>
        h (Prod.ext (sub_eq_zero.mp h1).symm (sub_eq_zero.mp h2).symm)
      have h3 : Z.1 - X.1 = 0 := by
        apply (mul_eq_zero.mp (_ : (Y.2 - X.2) * (Z.1 - X.1) = 0)).resolve_left h2
        linear_combination -e + (Z.2 - X.2) * h1
      refine ⟨(Z.2 - X.2) / (Y.2 - X.2), Prod.ext ?_ ?_⟩ <;> simp [pt]
      · linear_combination h3 - (Z.2 - X.2) / (Y.2 - X.2) * h1
      · field_simp; ring
    · refine ⟨(Z.1 - X.1) / (Y.1 - X.1), Prod.ext ?_ ?_⟩ <;> simp [pt] <;> field_simp
      · ring
      · linear_combination e

/-- `[XYZ] = 0` exactly when the points are on one line. -/
lemma collinear_iff (X Y Z : K × K) : Collinear X Y Z ↔ area X Y Z = 0 := by
  constructor
  · rintro ⟨P, Q, -, ⟨r, rfl⟩, ⟨s, rfl⟩, ⟨t, rfl⟩⟩
    simp [area, det, pt]; ring
  · intro e
    by_cases h : X = Y
    · subst h
      by_cases k : X = Z
      · subst k
        exact ⟨X, X + (1, 0), by simp [Prod.ext_iff], ⟨0, by simp [pt]⟩, ⟨0, by simp [pt]⟩,
          ⟨0, by simp [pt]⟩⟩
      · exact ⟨X, Z, k, ⟨0, by simp [pt]⟩, ⟨0, by simp [pt]⟩, ⟨1, by simp [pt]⟩⟩
    · exact ⟨X, Y, h, ⟨0, by simp [pt]⟩, ⟨1, by simp [pt]⟩, (mem_line h Z).mpr e⟩

/-- Two lines of the plane have a common point or are parallel. -/
lemma meet_or_parallel {X Y Z W : K × K} (h : X ≠ Y) (k : Z ≠ W) :
    (∃ P, P ∈ line X Y ∧ P ∈ line Z W) ∨ Parallel X Y Z W := by
  by_cases d : det (Y - X) (W - Z) = 0
  · right
    have : W - Z + X ∈ line X Y := (mem_line h _).mpr (by simpa [area] using d)
    obtain ⟨t, ht⟩ := this
    have e : W - Z = t • (Y - X) := by
      have : W - Z = pt t X Y - X := by rw [← ht]; abel
      rw [this, pt]; module
    refine ⟨t, ?_, e⟩
    rintro rfl
    rw [zero_smul] at e
    exact k (sub_eq_zero.mp e).symm
  · left
    let s := -area X Y Z / det (Y - X) (W - Z)
    refine ⟨pt s Z W, (mem_line h _).mpr ?_, s, rfl⟩
    have e : area X Y W = area X Y Z + det (Y - X) (W - Z) := by simp [area, det]; ring
    rw [area_pt, e]
    simp only [s]
    field_simp
    ring

lemma foot_ne {A B C : K × K} (tri : area A B C ≠ 0) (x : K) : A ≠ pt x B C := by
  intro h
  have := area_pt x B C B C
  rw [← h, area_cycle] at this
  apply tri
  rw [this, area_first, area_last]; ring

/-- Step 1 of Ceva, for one vertex: `P` is on `AD` exactly for `x[PCA] = (1-x)[PAB]`. -/
lemma on_cevian {A B C : K × K} (tri : area A B C ≠ 0) (x : K) (P : K × K) :
    P ∈ line A (pt x B C) ↔ x * area P C A = (1 - x) * area P A B := by
  have h : area A (pt x B C) P = (1 - x) * area P A B - x * area P C A := by
    rw [area_cycle P A, area_pt, area_swap P C A]; ring
  rw [mem_line (foot_ne tri x), h, sub_eq_zero, eq_comm]

/-- If two of the three equations hold, none of the three numbers is `0`. -/
lemma none_zero {x y u v w : K} (hx : x ≠ 0) (hy : y ≠ 0) (ix : 1 - x ≠ 0) (iy : 1 - y ≠ 0)
    (n : ¬ (u = 0 ∧ v = 0 ∧ w = 0)) (h : x * v = (1 - x) * w) (k : y * w = (1 - y) * u) :
    u ≠ 0 ∧ v ≠ 0 ∧ w ≠ 0 := by
  have vw : v = 0 ↔ w = 0 := by
    constructor <;> intro e <;> rw [e, mul_zero] at h
    · exact (mul_eq_zero.mp h.symm).resolve_left ix
    · exact (mul_eq_zero.mp h).resolve_left hx
  have wu : w = 0 ↔ u = 0 := by
    constructor <;> intro e <;> rw [e, mul_zero] at k
    · exact (mul_eq_zero.mp k.symm).resolve_left iy
    · exact (mul_eq_zero.mp k).resolve_left hy
  tauto

lemma ratio {x v w : K} (ix : 1 - x ≠ 0) (hv : v ≠ 0) :
    x * v = (1 - x) * w ↔ x / (1 - x) = w / v := by
  rw [div_eq_div_iff ix hv, mul_comm w]

/-- Two of the equations and the product give the third, and conversely. -/
lemma third {x y z u v w : K} (hx : x ≠ 0) (hy : y ≠ 0) (ix : 1 - x ≠ 0) (iy : 1 - y ≠ 0)
    (iz : 1 - z ≠ 0) (n : ¬ (u = 0 ∧ v = 0 ∧ w = 0))
    (h : x * v = (1 - x) * w) (k : y * w = (1 - y) * u) :
    x / (1 - x) * (y / (1 - y)) * (z / (1 - z)) = 1 ↔ z * u = (1 - z) * v := by
  obtain ⟨hu, hv, hw⟩ := none_zero hx hy ix iy n h k
  rw [(ratio ix hv).mp h, (ratio iy hw).mp k, ratio iz hu]
  have e : w / v * (u / w) = (v / u)⁻¹ := by field_simp
  rw [e, inv_mul_eq_one₀ (div_ne_zero hv hu), eq_comm]

/-- Steps 2 and 3: a common point of `AD` and `BE` is on `CF` exactly if the product is `1`. -/
lemma common {A B C P : K × K} (tri : area A B C ≠ 0) {x y z : K} (hx : x ≠ 0) (hy : y ≠ 0)
    (ix : 1 - x ≠ 0) (iy : 1 - y ≠ 0) (iz : 1 - z ≠ 0)
    (h : P ∈ line A (pt x B C)) (k : P ∈ line B (pt y C A)) :
    x / (1 - x) * (y / (1 - y)) * (z / (1 - z)) = 1 ↔ P ∈ line C (pt z A B) := by
  have t2 : area B C A ≠ 0 := by rwa [area_cycle]
  have t3 : area C A B ≠ 0 := by rwa [area_cycle]
  have sum : area P B C + area P C A + area P A B = area A B C := by
    simp [area, det]; ring
  rw [on_cevian tri] at h
  rw [on_cevian t2] at k
  rw [on_cevian t3]
  refine third hx hy ix iy iz ?_ h k
  rintro ⟨a, b, c⟩
  exact tri (by rw [← sum, a, b, c]; ring)

/-- Step 4, for one line: `AD` has the direction `e` exactly for `(1-x)w' = xv'`. -/
lemma direction {A B C e : K × K} (he : e ≠ 0) (tri : area A B C ≠ 0) (x : K) :
    (∃ k : K, k ≠ 0 ∧ pt x B C - A = k • e) ↔
      x * (det A e - det C e) = (1 - x) * (det B e - det A e) := by
  have h : det (pt x B C) e - det A e =
      (1 - x) * (det B e - det A e) - x * (det A e - det C e) := by
    simp [det, pt]; ring
  rw [eq_comm (a := x * _), ← sub_eq_zero, ← h]
  constructor
  · rintro ⟨k, -, hk⟩
    have : det (pt x B C) e - det A e = det (pt x B C - A) e := by simp [det]; ring
    rw [this, hk]; simp [det]; ring
  · intro g
    obtain ⟨k, hk⟩ := (mem_line (X := (0 : K × K)) (Y := e) he.symm (pt x B C - A)).mpr (by
      simp [area, det] at g ⊢; linear_combination -g)
    simp only [pt, smul_zero, zero_add] at hk
    refine ⟨k, ?_, hk⟩
    rintro rfl
    rw [zero_smul] at hk
    exact foot_ne tri x (sub_eq_zero.mp hk).symm

/-- Step 4: if `AD` and `BE` are parallel, `CF` is parallel to them exactly for product `1`. -/
lemma parallel {A B C : K × K} (tri : area A B C ≠ 0) {x y z : K} (hx : x ≠ 0) (hy : y ≠ 0)
    (ix : 1 - x ≠ 0) (iy : 1 - y ≠ 0) (iz : 1 - z ≠ 0)
    (h : Parallel A (pt x B C) B (pt y C A)) :
    x / (1 - x) * (y / (1 - y)) * (z / (1 - z)) = 1 ↔
      Parallel A (pt x B C) C (pt z A B) := by
  have t2 : area B C A ≠ 0 := by rwa [area_cycle]
  have t3 : area C A B ≠ 0 := by rwa [area_cycle]
  let e := pt x B C - A
  have he : e ≠ 0 := sub_ne_zero.mpr (foot_ne tri x).symm
  have p := (direction he tri x).mp ⟨1, one_ne_zero, (one_smul _ _).symm⟩
  have q := (direction he t2 y).mp h
  change _ ↔ ∃ k : K, k ≠ 0 ∧ pt z A B - C = k • e
  rw [direction he t3]
  refine third hx hy ix iy iz ?_ p q
  -- Otherwise `A, B, C` lie on one line of direction `e`.
  rintro ⟨a, b, -⟩
  have B0 : B - C + 0 ∈ line 0 e := (mem_line he.symm _).mpr (by
    simp [area, det] at a ⊢; linear_combination a)
  have A0 : A - C + 0 ∈ line 0 e := (mem_line he.symm _).mpr (by
    simp [area, det] at b ⊢; linear_combination -b)
  obtain ⟨s, hs⟩ := B0
  obtain ⟨t, ht⟩ := A0
  simp only [pt, smul_zero, zero_add, add_zero] at hs ht
  apply t3
  rw [area, hs, ht]
  simp [det]; ring

/-- geo.plane.ceva.proof-by-areas. The theorem of Ceva over every field. -/
theorem ceva (A B C : K × K) (tri : ¬ Collinear A B C) (x y z : K)
    (hx : x ≠ 0) (hy : y ≠ 0) (_hz : z ≠ 0) (ix : x ≠ 1) (iy : y ≠ 1) (iz : z ≠ 1) :
    let D := pt x B C
    let E := pt y C A
    let F := pt z A B
    ((∃ P, P ∈ line A D ∧ P ∈ line B E ∧ P ∈ line C F) ∨
      (Parallel A D B E ∧ Parallel B E C F ∧ Parallel A D C F)) ↔
    x / (1 - x) * (y / (1 - y)) * (z / (1 - z)) = 1 := by
  intro D E F
  rw [collinear_iff] at tri
  have t2 : area B C A ≠ 0 := by rwa [area_cycle]
  have X := sub_ne_zero.mpr ix.symm
  have Y := sub_ne_zero.mpr iy.symm
  have Z := sub_ne_zero.mpr iz.symm
  constructor
  · rintro (⟨P, a, b, c⟩ | ⟨a, -, c⟩)
    · exact (common tri hx hy X Y Z a b).mpr c
    · exact (parallel tri hx hy X Y Z a).mpr c
  · intro h
    rcases meet_or_parallel (foot_ne tri x) (foot_ne t2 y) with ⟨P, a, b⟩ | a
    · exact .inl ⟨P, a, b, (common tri hx hy X Y Z a b).mp h⟩
    · have c := (parallel tri hx hy X Y Z a).mp h
      refine .inr ⟨a, ?_, c⟩
      obtain ⟨k, hk, e⟩ := a
      obtain ⟨l, hl, f⟩ := c
      exact ⟨l / k, div_ne_zero hl hk, by
        rw [f, e, smul_smul, div_mul_cancel₀ _ hk]⟩

/-! ### Menelaus -/

/-- If a line contains `X` and the different point `pt x X Y`, it contains `Y`. -/
lemma through {P Q X Y : K × K} {x : K} (hx : x ≠ 0) (h : area P Q X = 0)
    (k : area P Q (pt x X Y) = 0) : area P Q Y = 0 := by
  rw [area_pt, h, mul_zero, zero_add] at k
  exact (mul_eq_zero.mp k).resolve_left hx

lemma through' {P Q X Y : K × K} {x : K} (hx : 1 - x ≠ 0) (h : area P Q Y = 0)
    (k : area P Q (pt x X Y) = 0) : area P Q X = 0 := by
  rw [area_pt, h, mul_zero, add_zero] at k
  exact (mul_eq_zero.mp k).resolve_left hx

/-- A line cannot contain all three vertices. -/
lemma not_all {A B C P Q : K × K} (tri : ¬ Collinear A B C) (n : P ≠ Q)
    (a : area P Q A = 0) (b : area P Q B = 0) (c : area P Q C = 0) : False :=
  tri ⟨P, Q, n, (mem_line n A).mpr a, (mem_line n B).mpr b, (mem_line n C).mpr c⟩

lemma signed_ratio {x b c : K} (ix : 1 - x ≠ 0) (hc : c ≠ 0) (h : (1 - x) * b + x * c = 0) :
    x / (1 - x) = -(b / c) := by
  rw [← neg_div, div_eq_div_iff ix hc]; linear_combination h

/-- geo.plane.menelaus.proof-by-areas. The theorem of Menelaus over every field. -/
theorem menelaus (A B C : K × K) (tri : ¬ Collinear A B C) (x y z : K)
    (hx : x ≠ 0) (hy : y ≠ 0) (hz : z ≠ 0) (ix : x ≠ 1) (iy : y ≠ 1) (iz : z ≠ 1) :
    Collinear (pt x B C) (pt y C A) (pt z A B) ↔
      x / (1 - x) * (y / (1 - y)) * (z / (1 - z)) = -1 := by
  have X := sub_ne_zero.mpr ix.symm
  have Y := sub_ne_zero.mpr iy.symm
  have Z := sub_ne_zero.mpr iz.symm
  constructor
  · -- Step 1. The values of `δ(X) = [PQX]` at the vertices are not zero.
    rintro ⟨P, Q, n, d, e, f⟩
    rw [mem_line n] at d e f
    have hB : area P Q B ≠ 0 := fun b =>
      not_all tri n (through' Z b f) b (through hx b d)
    have hC : area P Q C ≠ 0 := fun c =>
      not_all tri n (through hy c e) (through' X c d) c
    have hA : area P Q A ≠ 0 := fun a =>
      not_all tri n a (through hz a f) (through' Y a e)
    rw [area_pt] at d e f
    rw [signed_ratio X hC d, signed_ratio Y hA e, signed_ratio Z hB f]
    field_simp
  · -- Step 2. The line through `D` and `E` contains `F`.
    intro h
    have n : pt x B C ≠ pt y C A := by
      intro e
      apply tri
      rw [collinear_iff, ← area_cycle]
      have k : area B C (pt y C A) = 0 := by
        rw [← e, area_pt, area_first, area_last]; ring
      exact through hy (area_last B C) k
    have d := area_first (pt x B C) (pt y C A)
    have e := area_last (pt x B C) (pt y C A)
    refine ⟨_, _, n, (mem_line n _).mpr d, (mem_line n _).mpr e, (mem_line n _).mpr ?_⟩
    have d' := (area_pt x _ _ B C).symm.trans d
    have e' := (area_pt y _ _ C A).symm.trans e
    have hC : area (pt x B C) (pt y C A) C ≠ 0 := fun c =>
      not_all tri n (through hy c e) (through' X c d) c
    rw [area_pt]
    generalize pt x B C = P at *
    generalize pt y C A = Q at *
    have hA : area P Q A ≠ 0 := by
      intro a; rw [a, mul_zero, add_zero] at e'
      exact hC ((mul_eq_zero.mp e').resolve_left Y)
    have hB : area P Q B ≠ 0 := by
      intro b; rw [b, mul_zero, zero_add] at d'
      exact hC ((mul_eq_zero.mp d').resolve_left hx)
    rw [signed_ratio X hC d', signed_ratio Y hA e'] at h
    have r : -(area P Q B / area P Q C) * -(area P Q C / area P Q A) =
        area P Q B / area P Q A := by field_simp
    rw [r, div_mul_div_comm, div_eq_iff (mul_ne_zero hA Z)] at h
    linear_combination h

end Arche.Lessons.Triangles.AreaProofs
