import Arche.Lessons.LieRings.Filtration
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Algebra.Lie.OfAssociative
import Mathlib.Data.ZMod.Basic

namespace Arche.Lessons.LieRings.Triangular

open Filtration
open scoped commutatorElement DirectSum
noncomputable section
attribute [local instance] Classical.propDecidable LieRing.ofAssociativeRing

variable {K : Type*} [Field K] {n : ℕ}

/-- `𝔫_i`: the entries are `0` except at places `(r, s)` with `s - r ≥ i`. -/
def 𝔫 (K : Type*) [Field K] (n i : ℕ) : Submodule K (Matrix (Fin n) (Fin n) K) where
  carrier := {a | ∀ r s : Fin n, a r s ≠ 0 → (r : ℕ) + i ≤ s}
  add_mem' {a b} ha hb r s h := by
    by_contra hc
    have h1 : a r s = 0 := by by_contra m; exact hc (ha r s m)
    have h2 : b r s = 0 := by by_contra m; exact hc (hb r s m)
    exact h (by rw [Matrix.add_apply, h1, h2, add_zero])
  zero_mem' r s h := absurd rfl h
  smul_mem' c a ha r s h := ha r s fun m => h (by rw [Matrix.smul_apply, m, smul_zero])

theorem 𝔫_mono {i j : ℕ} (h : i ≤ j) : 𝔫 K n j ≤ 𝔫 K n i := fun a ha r s m => by
  have := ha r s m; omega

/-- `𝔫_i 𝔫_j ⊆ 𝔫_{i+j}`. -/
theorem 𝔫_mul {i j : ℕ} {a b : Matrix (Fin n) (Fin n) K} (ha : a ∈ 𝔫 K n i) (hb : b ∈ 𝔫 K n j) :
    a * b ∈ 𝔫 K n (i + j) := fun r s h => by
  rw [Matrix.mul_apply] at h
  obtain ⟨t, -, ht⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  have h1 := ha r t (left_ne_zero_of_mul ht)
  have h2 := hb t s (right_ne_zero_of_mul ht)
  omega

theorem 𝔫_top : 𝔫 K n n = ⊥ := by
  rw [eq_bot_iff]
  intro a ha
  rw [Submodule.mem_bot]
  ext r s
  by_contra h
  have := ha r s h
  have := s.2
  omega

theorem 𝔫_pow {i : ℕ} {a : Matrix (Fin n) (Fin n) K} (ha : a ∈ 𝔫 K n i) (k : ℕ) :
    a ^ (k + 1) ∈ 𝔫 K n ((k + 1) * i) := by
  induction k with
  | zero => simpa using ha
  | succ k ih =>
    rw [pow_succ]
    have := 𝔫_mul ih ha
    rwa [show (k + 1) * i + i = (k + 1 + 1) * i by ring] at this

/-- `(1 + a)⁻¹ ∈ 1 + 𝔫_i` for `a ∈ 𝔫_i` with `i ≥ 1`. -/
theorem inv_mem {i : ℕ} (hi : 1 ≤ i) {a : Matrix (Fin n) (Fin n) K} (ha : a ∈ 𝔫 K n i) :
    ∃ b ∈ 𝔫 K n i, (1 + a) * (1 + b) = 1 ∧ (1 + b) * (1 + a) = 1 := by
  have hz : (-a) ^ (n + 1) = 0 := by
    have := 𝔫_mono (show n ≤ (n + 1) * i by nlinarith) (𝔫_pow (neg_mem ha) n)
    rwa [𝔫_top, Submodule.mem_bot] at this
  have e : ∑ k ∈ Finset.range (n + 1), (-a) ^ k = 1 + ∑ k ∈ Finset.range n, (-a) ^ (k + 1) := by
    rw [Finset.sum_range_succ', pow_zero, add_comm]
  refine ⟨∑ k ∈ Finset.range n, (-a) ^ (k + 1), Submodule.sum_mem _ fun k _ =>
    𝔫_mono (by nlinarith) (𝔫_pow (neg_mem ha) k), ?_, ?_⟩
  · have := mul_neg_geom_sum (-a) (n + 1)
    rwa [hz, sub_zero, e, sub_neg_eq_add] at this
  · have := geom_sum_mul_neg (-a) (n + 1)
    rwa [hz, sub_zero, e, sub_neg_eq_add] at this

/-- The group `G` of the upper triangular matrices with ones on the diagonal: the invertible matrices
`1 + a` with `a ∈ 𝔫_1`. -/
def UT (K : Type*) [Field K] (n : ℕ) (i : ℕ+) : Subgroup (Matrix (Fin n) (Fin n) K)ˣ where
  carrier := {x | (x : Matrix (Fin n) (Fin n) K) - 1 ∈ 𝔫 K n i}
  mul_mem' {x y} hx hy := by
    have e : ((x * y : (Matrix (Fin n) (Fin n) K)ˣ) : Matrix (Fin n) (Fin n) K) - 1 =
      (x - 1) * (y - 1) + (x - 1) + (y - 1) := by push_cast; noncomm_ring
    change _ ∈ 𝔫 K n i
    rw [e]
    exact add_mem (add_mem (𝔫_mono (by omega) (𝔫_mul hx hy)) hx) hy
  one_mem' := by change _ ∈ 𝔫 K n i; rw [Units.val_one, sub_self]; exact zero_mem _
  inv_mem' {x} hx := by
    obtain ⟨b, hb, h1, -⟩ := inv_mem i.2 hx
    rw [add_sub_cancel] at h1
    have : ((x⁻¹ : (Matrix (Fin n) (Fin n) K)ˣ) : Matrix (Fin n) (Fin n) K) = 1 + b :=
      Units.inv_eq_of_mul_eq_one_right h1
    change _ ∈ 𝔫 K n i
    rw [this, add_sub_cancel_left]; exact hb

/-- The group `G`. -/
abbrev Grp (K : Type*) [Field K] (n : ℕ) : Type _ := UT K n 1

/-- The matrix `a` with `x = 1 + a`. -/
def nil (x : Grp K n) : Matrix (Fin n) (Fin n) K := ((x : (Matrix (Fin n) (Fin n) K)ˣ) : Matrix (Fin n) (Fin n) K) - 1

/-- The matrix `x`. -/
abbrev mat (x : Grp K n) : Matrix (Fin n) (Fin n) K := ((x : (Matrix (Fin n) (Fin n) K)ˣ) : Matrix (Fin n) (Fin n) K)

theorem mat_eq (x : Grp K n) : mat x = 1 + nil x := by rw [nil, add_sub_cancel]

/-- Every `1 + a` with `a ∈ 𝔫_1` is in `G`. -/
theorem exists_nil {a : Matrix (Fin n) (Fin n) K} (ha : a ∈ 𝔫 K n 1) : ∃ x : Grp K n, nil x = a := by
  obtain ⟨b, -, h1, h2⟩ := inv_mem le_rfl ha
  exact ⟨⟨⟨1 + a, 1 + b, h1, h2⟩, by change (1 + a) - 1 ∈ 𝔫 K n 1; rw [add_sub_cancel_left]; exact ha⟩,
    add_sub_cancel_left _ _⟩

/-- The elements of `G` are the upper triangular matrices with ones on the diagonal. -/
theorem range_mat (A : Matrix (Fin n) (Fin n) K) :
    (∃ x : Grp K n, mat x = A) ↔ (∀ r, A r r = 1) ∧ ∀ r s, s < r → A r s = 0 := by
  constructor
  · rintro ⟨x, rfl⟩
    have hx : nil x ∈ 𝔫 K n 1 := x.2
    refine ⟨fun r => ?_, fun r s h => ?_⟩
    · rw [mat_eq, Matrix.add_apply, Matrix.one_apply_eq, add_eq_left]
      by_contra m; have := hx r r m; omega
    · rw [mat_eq, Matrix.add_apply, Matrix.one_apply_ne h.ne', zero_add]
      by_contra m; have := hx r s m; have : (s : ℕ) < r := h; omega
  · rintro ⟨h1, h2⟩
    obtain ⟨x, hx⟩ := exists_nil (a := A - 1) fun r s m => by
      by_contra hc
      apply m
      rcases (show s ≤ r from by rw [Fin.le_def]; omega).eq_or_lt with e | l
      · rw [e, Matrix.sub_apply, h1, Matrix.one_apply_eq, sub_self]
      · rw [Matrix.sub_apply, h2 r s l, Matrix.one_apply_ne l.ne', sub_self]
    exact ⟨x, by rw [mat_eq, hx, add_sub_cancel]⟩

/-! ### The condition -/

theorem mat_mul (x y : Grp K n) : mat (x * y) = mat x * mat y := rfl
theorem mat_inv (x : Grp K n) : mat x * mat x⁻¹ = 1 := by rw [← mat_mul, mul_inv_cancel]; rfl

/-- `xy - yx = ab - ba` for `x = 1 + a` and `y = 1 + b`. -/
theorem sub_comm (x y : Grp K n) :
    mat x * mat y - mat y * mat x = nil x * nil y - nil y * nil x := by
  rw [mat_eq, mat_eq]; noncomm_ring

/-- `[x, y] = 1 + (ab - ba)(yx)⁻¹`. -/
theorem commutator_eq (x y : Grp K n) :
    mat ⁅x, y⁆ = 1 + (nil x * nil y - nil y * nil x) * mat (y * x)⁻¹ := by
  rw [← sub_comm, sub_mul, ← mat_mul, ← mat_mul, ← mat_mul, ← mat_mul, mul_inv_cancel]
  have : ⁅x, y⁆ = x * y * (y * x)⁻¹ := by rw [commutatorElement_def]; group
  rw [this]; change _ = 1 + (_ - 1); rw [add_sub_cancel]

theorem bracket_mem {i j : ℕ} {a b : Matrix (Fin n) (Fin n) K} (ha : a ∈ 𝔫 K n i) (hb : b ∈ 𝔫 K n j) :
    a * b - b * a ∈ 𝔫 K n (i + j) :=
  sub_mem (𝔫_mul ha hb) (by rw [add_comm]; exact 𝔫_mul hb ha)

/-- `[x, y] ∈ 1 + (ab - ba) + 𝔫_{i+j+1}`. -/
theorem commutator_mem {i j : ℕ} {x y : Grp K n} (hx : nil x ∈ 𝔫 K n i) (hy : nil y ∈ 𝔫 K n j) :
    nil ⁅x, y⁆ - (nil x * nil y - nil y * nil x) ∈ 𝔫 K n (i + j + 1) := by
  have h : nil (y * x)⁻¹ ∈ 𝔫 K n 1 := ((y * x)⁻¹ : Grp K n).2
  have := 𝔫_mul (bracket_mem hx hy) h
  convert this using 1
  change mat ⁅x, y⁆ - 1 - _ = _
  rw [commutator_eq, mat_eq (y * x)⁻¹]; noncomm_ring

/-- The series `G_i = 1 + 𝔫_i`, with `[G_i, G_j] ≤ G_{i+j}`. -/
def series (K : Type*) [Field K] (n : ℕ) : Series (Grp K n) where
  F i := (UT K n i).subgroupOf (UT K n 1)
  one := Subgroup.subgroupOf_self _
  anti i := fun x hx => 𝔫_mono (by push_cast; omega) (show nil x ∈ 𝔫 K n ((i + 1 : ℕ+) : ℕ) from hx)
  comm i j := by
    rw [Subgroup.commutator_le]
    intro x hx y hy
    have h1 := 𝔫_mono (Nat.le_succ _) (commutator_mem (i := i) (j := j) hx hy)
    have h2 := add_mem h1 (bracket_mem (a := nil x) (b := nil y) (i := i) (j := j) hx hy)
    rw [sub_add_cancel] at h2
    exact h2

theorem mem_F {i : ℕ+} {x : Grp K n} : x ∈ (series K n).F i ↔ nil x ∈ 𝔫 K n i := Iff.rfl

theorem nil_mul (x y : Grp K n) : nil (x * y) = nil x * nil y + (nil x + nil y) := by
  change mat x * mat y - 1 = _
  rw [mat_eq, mat_eq]; noncomm_ring

/-! ### The Lie ring -/

/-- `𝔫_{i+1}` as a subgroup of `𝔫_i`. -/
abbrev sub (K : Type*) [Field K] (n i : ℕ) : AddSubgroup (𝔫 K n i) :=
  ((𝔫 K n (i + 1)).toAddSubgroup).addSubgroupOf (𝔫 K n i).toAddSubgroup

/-- The matrices that live on the `i`-th diagonal above the main one. -/
def diag (K : Type*) [Field K] (n i : ℕ) : Submodule K (Matrix (Fin n) (Fin n) K) where
  carrier := {a | ∀ r s : Fin n, a r s ≠ 0 → (r : ℕ) + i = s}
  add_mem' {a b} ha hb r s h := by
    by_contra hc
    have h1 : a r s = 0 := by by_contra m; exact hc (ha r s m)
    have h2 : b r s = 0 := by by_contra m; exact hc (hb r s m)
    exact h (by rw [Matrix.add_apply, h1, h2, add_zero])
  zero_mem' r s h := absurd rfl h
  smul_mem' c a ha r s h := ha r s fun m => h (by rw [Matrix.smul_apply, m, smul_zero])

/-- The part of a matrix on the `i`-th diagonal. -/
def part (i : ℕ) : Matrix (Fin n) (Fin n) K →+ Matrix (Fin n) (Fin n) K where
  toFun a := Matrix.of fun r s => if (r : ℕ) + i = s then a r s else 0
  map_zero' := by ext r s; simp
  map_add' _ _ := by ext r s; simp only [Matrix.of_apply, Matrix.add_apply]; split_ifs <;> simp

theorem part_apply (i : ℕ) (a : Matrix (Fin n) (Fin n) K) (r s : Fin n) :
    part i a r s = if (r : ℕ) + i = s then a r s else 0 := rfl

theorem part_mem (i : ℕ) (a : Matrix (Fin n) (Fin n) K) : part i a ∈ diag K n i := fun r s h => by
  rw [part_apply] at h; by_contra m; simp [m] at h

theorem diag_le (i : ℕ) : diag K n i ≤ 𝔫 K n i := fun a ha r s h => (ha r s h).le

theorem part_diag {i : ℕ} {a : Matrix (Fin n) (Fin n) K} (ha : a ∈ diag K n i) : part i a = a := by
  ext r s; rw [part_apply]; split_ifs with h
  · rfl
  · by_contra m; exact h (ha r s (Ne.symm m))

theorem part_diag_ne {i j : ℕ} (hij : i ≠ j) {a : Matrix (Fin n) (Fin n) K} (ha : a ∈ diag K n i) :
    part j a = 0 := by
  ext r s; rw [part_apply, Matrix.zero_apply]; split_ifs with h
  · by_contra m; have := ha r s m; omega
  · rfl

/-- An element of `𝔫_i` lies in `𝔫_{i+1}` exactly if its part on the `i`-th diagonal is `0`. -/
theorem part_eq_zero {i : ℕ} {a : Matrix (Fin n) (Fin n) K} (ha : a ∈ 𝔫 K n i) :
    part i a = 0 ↔ a ∈ 𝔫 K n (i + 1) := by
  constructor
  · intro h r s m
    have h1 := ha r s m
    rcases h1.eq_or_lt with e | l
    · have := congrFun (congrFun h r) s
      rw [part_apply, ite_eq_left e] at this
      exact absurd this m
    · omega
  · intro h
    ext r s; rw [part_apply, Matrix.zero_apply]; split_ifs with e
    · by_contra m; have := h r s m; omega
    · rfl

/-- `1 + a ↦ a` on `G_i / G_{i+1}`, with values in the matrices on the `i`-th diagonal. -/
def toDiag (i : ℕ+) : (series K n).L i →+ Matrix (Fin n) (Fin n) K :=
  Series.lift (fun x => part i (nil (x : Grp K n)))
    (fun x y => by
      have : nil (x : Grp K n) * nil (y : Grp K n) ∈ 𝔫 K n (i + 1) :=
        𝔫_mono (by have := i.2; have : 1 ≤ (i : ℕ) := this; omega) (𝔫_mul x.2 y.2)
      rw [Subgroup.coe_mul, nil_mul, map_add,
        (part_eq_zero (𝔫_mono (Nat.le_succ _) this)).2 this, zero_add, map_add])
    (fun x hx => (part_eq_zero x.2).2 hx)

theorem toDiag_cls (i : ℕ+) (x : (series K n).F i) :
    toDiag i ((series K n).cls i x) = part i (nil (x : Grp K n)) := rfl

theorem toDiag_mem (i : ℕ+) (a : (series K n).L i) : toDiag i a ∈ diag K n i := by
  obtain ⟨x, rfl⟩ := Series.cls_surj a; exact part_mem _ _

theorem toDiag_injective (i : ℕ+) : Function.Injective (toDiag (K := K) (n := n) i) := by
  rw [injective_iff_map_eq_zero]
  intro a h
  obtain ⟨x, rfl⟩ := Series.cls_surj a
  exact Series.cls_eq_zero.2 ((part_eq_zero x.2).1 h)

/-- An element of `G_i` with a given matrix `a ∈ 𝔫_i`. -/
theorem exists_F {i : ℕ+} {a : Matrix (Fin n) (Fin n) K} (ha : a ∈ 𝔫 K n i) :
    ∃ x : (series K n).F i, nil (x : Grp K n) = a := by
  obtain ⟨x, hx⟩ := exists_nil (𝔫_mono i.2 ha)
  exact ⟨⟨x, by rw [mem_F, hx]; exact ha⟩, hx⟩

theorem toDiag_surjective (i : ℕ+) {a : Matrix (Fin n) (Fin n) K} (ha : a ∈ diag K n i) :
    ∃ b, toDiag i b = a := by
  obtain ⟨x, hx⟩ := exists_F (diag_le _ ha)
  exact ⟨(series K n).cls i x, by rw [toDiag_cls, hx, part_diag ha]⟩

/-- `1 + a ↦ a` induces an isomorphism `G_i/G_{i+1} ≅ 𝔫_i/𝔫_{i+1}`. -/
theorem factor_iso (i : ℕ+) : ∃ f : (series K n).L i ≃+ 𝔫 K n i ⧸ sub K n i,
    ∀ x : (series K n).F i, f ((series K n).cls i x) = QuotientAddGroup.mk ⟨nil (x : Grp K n), x.2⟩ := by
  let f : (series K n).L i →+ 𝔫 K n i ⧸ sub K n i :=
    Series.lift (fun x => QuotientAddGroup.mk ⟨nil (x : Grp K n), x.2⟩)
      (fun x y => by
        rw [← QuotientAddGroup.mk_add]
        refine QuotientAddGroup.eq.2 (AddSubgroup.mem_addSubgroupOf.2 ?_)
        have : nil (x : Grp K n) * nil (y : Grp K n) ∈ 𝔫 K n (i + 1) :=
          𝔫_mono (by have := i.2; have : 1 ≤ (i : ℕ) := this; omega) (𝔫_mul x.2 y.2)
        have e : -nil ((x : Grp K n) * (y : Grp K n)) + (nil (x : Grp K n) + nil (y : Grp K n)) =
            -(nil (x : Grp K n) * nil (y : Grp K n)) := by rw [nil_mul]; abel
        have h := neg_mem this
        rw [← e] at h
        exact h)
      (fun x hx => (QuotientAddGroup.eq_zero_iff _).2 hx)
  refine ⟨AddEquiv.ofBijective f ⟨?_, ?_⟩, fun x => rfl⟩
  · rw [injective_iff_map_eq_zero]
    intro a h
    obtain ⟨x, rfl⟩ := Series.cls_surj a
    exact Series.cls_eq_zero.2 ((QuotientAddGroup.eq_zero_iff _).1 h)
  · intro b
    obtain ⟨⟨a, ha⟩, rfl⟩ := QuotientAddGroup.mk_surjective b
    obtain ⟨x, hx⟩ := exists_F ha
    exact ⟨(series K n).cls i x, congrArg QuotientAddGroup.mk (Subtype.ext hx)⟩

/-- `L → Mat`, the sum of the maps on the factors. -/
def total : (series K n).Total →+ Matrix (Fin n) (Fin n) K := DirectSum.toAddMonoid toDiag

theorem total_of (i : ℕ+) (a : (series K n).L i) : total (DirectSum.of _ i a) = toDiag i a :=
  DirectSum.toAddMonoid_of _ _ _

/-- The bracket of the classes of `x` and `y` is the class of `ab - ba`. -/
theorem total_bracket (a b : (series K n).Total) :
    total (Series.B a b) = total a * total b - total b * total a := by
  induction a using Series.induction with
  | h0 => simp
  | ha a a' h h' => rw [map_add, AddMonoidHom.add_apply, map_add, h, h', map_add]; noncomm_ring
  | he i x hx =>
  induction b using Series.induction with
  | h0 => simp
  | ha a a' h h' => rw [map_add, map_add, h, h', map_add]; noncomm_ring
  | he j y hy =>
    rw [Series.B_e, Series.e, Series.e, Series.e, total_of, total_of, total_of, toDiag_cls,
      toDiag_cls, toDiag_cls]
    change part (i + j) (nil ⁅x, y⁆) = part i (nil x) * part j (nil y) - part j (nil y) * part i (nil x)
    have h1 := (part_eq_zero (𝔫_mono (Nat.le_succ _) (commutator_mem (i := i) (j := j) hx hy))).2
      (commutator_mem (i := i) (j := j) hx hy)
    rw [map_sub, sub_eq_zero] at h1
    rw [h1]
    -- the product of the leading parts is the leading part of the product
    have key {i j : ℕ} {a b : Matrix (Fin n) (Fin n) K} (ha : a ∈ 𝔫 K n i) (hb : b ∈ 𝔫 K n j) :
        part (i + j) (a * b) = part i a * part j b := by
      ext r s
      rw [part_apply, Matrix.mul_apply, Matrix.mul_apply]
      split_ifs with h
      · refine Finset.sum_congr rfl fun t _ => ?_
        rw [part_apply, part_apply]
        by_cases h1 : a r t = 0
        · simp [h1]
        by_cases h2 : b t s = 0
        · simp [h2]
        have e1 := ha r t h1
        have e2 := hb t s h2
        rw [ite_eq_left (by omega), ite_eq_left (by omega)]
      · symm
        refine Finset.sum_eq_zero fun t _ => ?_
        rw [part_apply, part_apply]
        by_cases h1 : (r : ℕ) + i = t
        · rw [ite_eq_right (c := (t : ℕ) + j = s) (by omega), mul_zero]
        · rw [ite_eq_right h1, zero_mul]
    have hx : nil x ∈ 𝔫 K n i := hx
    have hy : nil y ∈ 𝔫 K n j := hy
    rw [map_sub, key hx hy, add_comm (i : ℕ), key hy hx]

theorem part_total (i : ℕ+) (a : (series K n).Total) : part i (total a) = toDiag i (a i) := by
  induction a using DirectSum.induction_on with
  | zero => simp
  | add a b h k => rw [map_add, map_add, h, k, DirectSum.add_apply, map_add]
  | of j a =>
    rw [total_of]
    by_cases h : j = i
    · subst h; rw [DirectSum.of_eq_same, part_diag (toDiag_mem _ a)]
    · rw [DirectSum.of_eq_of_ne _ _ _ (Ne.symm h), map_zero,
        part_diag_ne (fun e => h (PNat.coe_injective e)) (toDiag_mem _ a)]

theorem total_injective : Function.Injective (total (K := K) (n := n)) := by
  rw [injective_iff_map_eq_zero]
  intro a h
  refine DFinsupp.ext fun i => toDiag_injective i ?_
  change toDiag i (a i) = toDiag i 0
  rw [← part_total, h, map_zero, map_zero]

/-- The image is the set of all strictly upper triangular matrices. -/
theorem range_total (a : Matrix (Fin n) (Fin n) K) : (∃ b, total b = a) ↔ a ∈ 𝔫 K n 1 := by
  constructor
  · rintro ⟨b, rfl⟩
    induction b using DirectSum.induction_on with
    | zero => rw [map_zero]; exact zero_mem _
    | add a b h k => rw [map_add]; exact add_mem h k
    | of i a => rw [total_of]; exact 𝔫_mono i.2 (diag_le _ (toDiag_mem i a))
  · intro ha
    have : a = ∑ k ∈ Finset.range n, part (k + 1) a := by
      ext r s
      rw [Matrix.sum_apply]
      simp only [part_apply]
      by_cases h : a r s = 0
      · simp [h]
      · have h1 := ha r s h
        have h2 := s.2
        rw [Finset.sum_eq_single ((s : ℕ) - r - 1)]
        · rw [ite_eq_left (by omega)]
        · intro k _ hk; rw [ite_eq_right (by omega)]
        · intro hk; exact absurd (Finset.mem_range.2 (by omega)) hk
    choose f hf using fun k : ℕ => toDiag_surjective (K := K) (n := n) k.succPNat (part_mem (k + 1) a)
    refine ⟨∑ k ∈ Finset.range n, DirectSum.of _ k.succPNat (f k), ?_⟩
    rw [map_sum]
    conv_rhs => rw [this]
    exact Finset.sum_congr rfl fun k _ => by rw [total_of, hf]

/-- The Lie ring of all strictly upper triangular matrices with the bracket `ab - ba`. -/
def strict (K : Type*) [Field K] (n : ℕ) : LieSubalgebra ℤ (Matrix (Fin n) (Fin n) K) :=
  { (𝔫 K n 1).toAddSubgroup.toIntSubmodule with
    lie_mem' := fun {a b} ha hb => by
      rw [Ring.lie_def]; exact 𝔫_mono (by omega) (bracket_mem (i := 1) (j := 1) ha hb) }

/-! ### `n = 3` -/

theorem card_three (p : ℕ) [Fact p.Prime] : Nat.card (Grp (ZMod p) 3) = p ^ 3 := by
  let f : Grp (ZMod p) 3 → ZMod p × ZMod p × ZMod p := fun x => (nil x 0 1, nil x 1 2, nil x 0 2)
  have hf : Function.Bijective f := by
    constructor
    · intro x y h
      have hx : nil x ∈ 𝔫 (ZMod p) 3 1 := x.2
      have hy : nil y ∈ 𝔫 (ZMod p) 3 1 := y.2
      simp only [f, Prod.mk.injEq] at h
      have : nil x = nil y := by
        ext r s
        by_cases l : (r : ℕ) + 1 ≤ s
        · fin_cases r <;> fin_cases s <;> simp at l ⊢
          exacts [h.1, h.2.2, h.2.1]
        · have h1 : nil x r s = 0 := by by_contra m; exact l (hx r s m)
          have h2 : nil y r s = 0 := by by_contra m; exact l (hy r s m)
          rw [h1, h2]
      refine Subtype.ext (Units.ext ?_)
      change mat x = mat y
      rw [mat_eq, mat_eq, this]
    · rintro ⟨a, b, c⟩
      obtain ⟨x, hx⟩ := exists_nil (K := ZMod p) (n := 3) (a := !![0, a, c; 0, 0, b; 0, 0, 0])
        (by intro r s h; fin_cases r <;> fin_cases s <;> simp at h ⊢)
      exact ⟨x, by simp [f, hx]⟩
  rw [Nat.card_congr (Equiv.ofBijective f hf), Nat.card_prod, Nat.card_prod, Nat.card_zmod]; ring

/-- The matrix unit `e_{rs}`. -/
abbrev E (p : ℕ) (r s : Fin 3) : Matrix (Fin 3) (Fin 3) (ZMod p) := Matrix.single r s 1

/-- **`grp.nilpotent.eg-lie-ring-of-triangular-matrices`.** -/
theorem example_triangular (K : Type*) [Field K] (n : ℕ) (_ : 2 ≤ n) :
    -- the group and the series
    (∀ A : Matrix (Fin n) (Fin n) K, (∃ x : Grp K n, mat x = A) ↔
      (∀ r, A r r = 1) ∧ ∀ r s, s < r → A r s = 0) ∧
    (∀ (i : ℕ+) (x : Grp K n), x ∈ (series K n).F i ↔ ∃ a ∈ 𝔫 K n i, mat x = 1 + a) ∧
    (∀ i j : ℕ, ∀ a ∈ 𝔫 K n i, ∀ b ∈ 𝔫 K n j, a * b ∈ 𝔫 K n (i + j)) ∧
    -- the condition
    (∀ (i j : ℕ+) (x y : Grp K n) (a b : Matrix (Fin n) (Fin n) K), a ∈ 𝔫 K n i → b ∈ 𝔫 K n j →
      mat x = 1 + a → mat y = 1 + b →
      mat x * mat y - mat y * mat x = a * b - b * a ∧
      ⁅x, y⁆ = x * y * (y * x)⁻¹ ∧ mat ⁅x, y⁆ = 1 + (a * b - b * a) * mat (y * x)⁻¹ ∧
      ∃ c ∈ 𝔫 K n (i + j + 1), mat ⁅x, y⁆ = 1 + (a * b - b * a) + c) ∧
    (∀ i j, ⁅(series K n).F i, (series K n).F j⁆ ≤ (series K n).F (i + j)) ∧
    -- the factors
    (∀ i : ℕ+, ∃ f : (series K n).L i ≃+ 𝔫 K n i ⧸ sub K n i, ∀ x : (series K n).F i,
      f ((series K n).cls i x) = QuotientAddGroup.mk ⟨nil (x : Grp K n), x.2⟩) ∧
    -- the Lie ring: `L_i` corresponds to the `i`-th diagonal, and the bracket to `ab - ba`
    (letI := (series K n).lieRing;
      ∃ Φ : (series K n).Total ≃ₗ⁅ℤ⁆ strict K n,
        (∀ (i : ℕ+) (x : (series K n).F i),
          (Φ (DirectSum.of _ i ((series K n).cls i x)) : Matrix (Fin n) (Fin n) K) =
            part i (nil (x : Grp K n))) ∧
        ∀ (i : ℕ+) (a : Matrix (Fin n) (Fin n) K), a ∈ diag K n i ↔
          ∃ b, (Φ (DirectSum.of _ i b) : Matrix (Fin n) (Fin n) K) = a) ∧
    -- the case `n = 3`, `K = 𝔽_p`
    ∀ (p : ℕ) [Fact p.Prime], Nat.card (Grp (ZMod p) 3) = p ^ 3 ∧
      (LinearIndependent (ZMod p) ![E p 0 1, E p 1 2] ∧
        Submodule.span (ZMod p) {E p 0 1, E p 1 2} = diag (ZMod p) 3 1) ∧
      (E p 0 2 ≠ 0 ∧ Submodule.span (ZMod p) {E p 0 2} = diag (ZMod p) 3 2) ∧
      (∀ i ≥ 3, diag (ZMod p) 3 i = ⊥) ∧
      E p 0 1 * E p 1 2 - E p 1 2 * E p 0 1 = E p 0 2 := by
  refine ⟨range_mat, fun i x => ?_, fun i j a ha b hb => 𝔫_mul ha hb, fun i j x y a b ha hb ex ey => ?_,
    (series K n).comm, factor_iso, ?_, fun p _ => ⟨card_three p, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_⟩⟩
  · constructor
    · exact fun h => ⟨nil x, h, mat_eq x⟩
    · rintro ⟨a, ha, e⟩
      rw [mem_F, nil]; change mat x - 1 ∈ _; rw [e, add_sub_cancel_left]; exact ha
  · have hx : nil x = a := by change mat x - 1 = a; rw [ex, add_sub_cancel_left]
    have hy : nil y = b := by change mat y - 1 = b; rw [ey, add_sub_cancel_left]
    subst hx; subst hy
    refine ⟨sub_comm x y, by rw [commutatorElement_def]; group, commutator_eq x y, _,
      commutator_mem ha hb, ?_⟩
    rw [mat_eq ⁅x, y⁆]; abel
  · let _ := (series K n).lieRing
    let g : (series K n).Total →+ strict K n :=
      { toFun := fun a => ⟨total a, (range_total _).1 ⟨a, rfl⟩⟩
        map_zero' := Subtype.ext (map_zero _), map_add' := fun a b => Subtype.ext (map_add _ _ _) }
    have hg : Function.Bijective g := ⟨fun a b h => total_injective (congrArg Subtype.val h),
      fun a => by obtain ⟨b, hb⟩ := (range_total _).2 a.2; exact ⟨b, Subtype.ext hb⟩⟩
    let Φ : (series K n).Total ≃ₗ⁅ℤ⁆ strict K n :=
      { (AddEquiv.ofBijective g hg).toIntLinearEquiv with
        map_lie' := fun {a b} => Subtype.ext (total_bracket a b) }
    have h (i : ℕ+) (b) : (Φ (DirectSum.of _ i b) : Matrix (Fin n) (Fin n) K) = toDiag i b :=
      total_of i b
    refine ⟨Φ, fun i x => h i _, fun i a => ⟨fun ha => ?_, ?_⟩⟩
    · obtain ⟨b, hb⟩ := toDiag_surjective i ha
      exact ⟨b, (h i b).trans hb⟩
    · rintro ⟨b, rfl⟩; rw [h]; exact toDiag_mem i b
  · rw [LinearIndependent.pair_iff]
    intro s t h
    have h1 := congrFun (congrFun h 0) 1
    have h2 := congrFun (congrFun h 1) 2
    simp at h1 h2
    exact ⟨h1, h2⟩
  · refine le_antisymm (Submodule.span_le.2 ?_) fun a ha => ?_
    · rintro _ (rfl | rfl) <;> intro r s h <;> fin_cases r <;> fin_cases s <;>
        simp at h ⊢
    · have : a = a 0 1 • E p 0 1 + a 1 2 • E p 1 2 := by
        ext r s
        by_cases l : (r : ℕ) + 1 = s
        · fin_cases r <;> fin_cases s <;> simp at l ⊢
        · have : a r s = 0 := by by_contra m; exact l (ha r s m)
          rw [this]
          fin_cases r <;> fin_cases s <;> simp at l ⊢
      rw [this]
      exact Submodule.mem_span_pair.2 ⟨_, _, rfl⟩
  · intro h
    have := congrFun (congrFun h 0) 2
    simp at this
  · refine le_antisymm (Submodule.span_le.2 ?_) fun a ha => ?_
    · rintro _ rfl; intro r s h; fin_cases r <;> fin_cases s <;> simp at h ⊢
    · have : a = a 0 2 • E p 0 2 := by
        ext r s
        by_cases l : (r : ℕ) + 2 = s
        · fin_cases r <;> fin_cases s <;> simp at l ⊢
        · have : a r s = 0 := by by_contra m; exact l (ha r s m)
          rw [this]
          fin_cases r <;> fin_cases s <;> simp at l ⊢
      rw [this]
      exact Submodule.mem_span_singleton.2 ⟨_, rfl⟩
  · intro i hi
    rw [eq_bot_iff]
    intro a ha
    rw [Submodule.mem_bot]
    ext r s
    by_contra m
    have := ha r s m
    have := s.2
    omega
  · simp [E]

end
end Arche.Lessons.LieRings.Triangular
