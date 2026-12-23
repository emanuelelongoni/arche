import Arche.Lessons.TropicalGeometry.PlaneCurve
import Mathlib.Topology.Order.Lattice

open Topology Filter Set
namespace Arche.Lessons.TropicalGeometry.Lines
open PlaneCurve

/-- The tropical polynomial with the terms `a + x`, `b + y` and `c`. -/
def poly (a b c : ℝ) : Poly where
  A := {(1, 0), (0, 1), (0, 0)}
  ne := ⟨(1, 0), by simp⟩
  a u := if u = (1, 0) then a else if u = (0, 1) then b else c

/-- The tropical line `L(a, b, c)`: the minimum of `a + x`, `b + y`, `c` is attained at least
twice. -/
def L (a b c : ℝ) : Set (ℝ × ℝ) := (poly a b c).curve

/-- The vertex `(c - a, c - b)`. -/
def vertex (a b c : ℝ) : ℝ × ℝ := (c - a, c - b)

/-- The ray that begins at `v` and has the direction `d`. -/
def ray (v d : ℝ × ℝ) : Set (ℝ × ℝ) := {p | ∃ t : ℝ, 0 ≤ t ∧ p = v + t • d}

/-- `Q - P` is a multiple of `(1, 0)`, `(0, 1)` or `(1, 1)`. -/
def Special (P Q : ℝ × ℝ) : Prop :=
  ∃ t : ℝ, Q - P = t • (1, 0) ∨ Q - P = t • (0, 1) ∨ Q - P = t • (1, 1)

/-- A tropical line. -/
def IsLine (M : Set (ℝ × ℝ)) : Prop := ∃ a b c, M = L a b c

/-- The minimum of three numbers is attained at least twice: `z_i = z_j ≤ z_k` for some
numbering. -/
def Twice (x y z : ℝ) : Prop := (y = z ∧ y ≤ x) ∨ (x = z ∧ x ≤ y) ∨ (x = y ∧ x ≤ z)

lemma mem_L {a b c : ℝ} {p : ℝ × ℝ} : p ∈ L a b c ↔ Twice (a + p.1) (b + p.2) c := by
  have v1 : (poly a b c).val (1, 0) p = a + p.1 := by simp [Poly.val, poly, dot, pt]
  have v2 : (poly a b c).val (0, 1) p = b + p.2 := by simp [Poly.val, poly, dot, pt]
  have v3 : (poly a b c).val (0, 0) p = c := by simp [Poly.val, poly, dot, pt]
  have m : ∀ u, u ∈ (poly a b c).minSet p ↔ (u = (1, 0) ∨ u = (0, 1) ∨ u = (0, 0)) ∧
      (poly a b c).val u p ≤ a + p.1 ∧ (poly a b c).val u p ≤ b + p.2 ∧
        (poly a b c).val u p ≤ c := by
    intro u
    rw [Poly.mem_minSet, show (poly a b c).A = {(1, 0), (0, 1), (0, 0)} from rfl]
    simp only [Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq, v1, v2, v3]
  rw [L, Poly.mem_curve]
  constructor
  · rintro ⟨u, hu, v, hv, n⟩
    rw [m] at hu hv
    obtain ⟨hu, a1, a2, a3⟩ := hu
    obtain ⟨hv, b1, b2, b3⟩ := hv
    unfold Twice
    rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl <;>
      first
      | exact absurd rfl n
      | (simp only [v1, v2, v3] at *
         first
         | exact Or.inl ⟨by linarith, by linarith⟩
         | exact Or.inr (Or.inl ⟨by linarith, by linarith⟩)
         | exact Or.inr (Or.inr ⟨by linarith, by linarith⟩))
  · rintro (⟨h, k⟩ | ⟨h, k⟩ | ⟨h, k⟩)
    · exact ⟨(0, 1), (m _).2 ⟨by simp, by rw [v2]; exact ⟨k, le_rfl, h.le⟩⟩, (0, 0),
        (m _).2 ⟨by simp, by rw [v3]; exact ⟨h ▸ k, h.ge, le_rfl⟩⟩, by simp⟩
    · exact ⟨(1, 0), (m _).2 ⟨by simp, by rw [v1]; exact ⟨le_rfl, k, h.le⟩⟩, (0, 0),
        (m _).2 ⟨by simp, by rw [v3]; exact ⟨h.ge, h ▸ k, le_rfl⟩⟩, by simp⟩
    · exact ⟨(1, 0), (m _).2 ⟨by simp, by rw [v1]; exact ⟨le_rfl, h.le, k⟩⟩, (0, 1),
        (m _).2 ⟨by simp, by rw [v2]; exact ⟨h.ge, le_rfl, h ▸ k⟩⟩, by simp⟩

/-- A common shift changes nothing. -/
lemma Twice.shift {x y z : ℝ} (s : ℝ) : Twice (x + s) (y + s) (z + s) ↔ Twice x y z := by
  simp only [Twice, add_left_inj, add_le_add_iff_right]

/-- The three coordinates can be permuted. -/
lemma t213 {x y z : ℝ} : Twice x y z ↔ Twice y x z := by unfold Twice; grind
lemma t132 {x y z : ℝ} : Twice x y z ↔ Twice x z y := by unfold Twice; grind
lemma t231 {x y z : ℝ} : Twice x y z ↔ Twice y z x := by unfold Twice; grind
lemma t312 {x y z : ℝ} : Twice x y z ↔ Twice z x y := by unfold Twice; grind
lemma t321 {x y z : ℝ} : Twice x y z ↔ Twice z y x := by unfold Twice; grind

/-- In the coordinates `z = (x, y, 0)` the line belongs to its vertex `q`. -/
lemma mem_iff_vertex {a b c : ℝ} {p : ℝ × ℝ} :
    p ∈ L a b c ↔ Twice (p.1 - (vertex a b c).1) (p.2 - (vertex a b c).2) 0 := by
  rw [mem_L, ← Twice.shift (-c)]
  simp only [vertex]
  rw [show a + p.1 + -c = p.1 - (c - a) by ring, show b + p.2 + -c = p.2 - (c - b) by ring,
    add_neg_cancel]

lemma vertex_surj (v : ℝ × ℝ) : vertex (-v.1) (-v.2) 0 = v := by simp [vertex]

/-- Two points are special exactly if two of the three differences are equal. -/
lemma special_iff {P Q : ℝ × ℝ} :
    Special P Q ↔ Q.2 - P.2 = 0 ∨ Q.1 - P.1 = 0 ∨ Q.1 - P.1 = Q.2 - P.2 := by
  constructor
  · rintro ⟨t, h | h | h⟩
    · left; simpa using congrArg Prod.snd h
    · right; left; simpa using congrArg Prod.fst h
    · right; right
      have a := congrArg Prod.fst h
      have b := congrArg Prod.snd h
      simp only [Prod.fst_sub, Prod.snd_sub, Prod.smul_fst, Prod.smul_snd] at a b
      rw [a, b]
  · rintro (h | h | h)
    · exact ⟨Q.1 - P.1, Or.inl (by ext <;> simp [h])⟩
    · exact ⟨Q.2 - P.2, Or.inr (Or.inl (by ext <;> simp [h]))⟩
    · exact ⟨Q.1 - P.1, Or.inr (Or.inr (by ext <;> simp [h]))⟩

/-- Step 1: the three rays. -/
lemma rays (a b c : ℝ) : L a b c = ray (vertex a b c) (1, 0) ∪ ray (vertex a b c) (0, 1) ∪
    ray (vertex a b c) (-1, -1) := by
  ext p
  rw [mem_iff_vertex]
  simp only [mem_union, ray, mem_ofPred_eq, Twice, Prod.ext_iff, Prod.fst_add, Prod.snd_add,
    Prod.smul_mk, smul_eq_mul, mul_one, mul_zero, add_zero, mul_neg]
  constructor
  · rintro (⟨h, k⟩ | ⟨h, k⟩ | ⟨h, k⟩)
    · exact Or.inl (Or.inl ⟨p.1 - (vertex a b c).1, by linarith, by ring, by linarith⟩)
    · exact Or.inl (Or.inr ⟨p.2 - (vertex a b c).2, by linarith, by linarith, by ring⟩)
    · exact Or.inr ⟨-(p.1 - (vertex a b c).1), by linarith, by ring, by linarith⟩
  · rintro ((⟨t, h, k, l⟩ | ⟨t, h, k, l⟩) | ⟨t, h, k, l⟩)
    · exact Or.inl ⟨by linarith, by linarith⟩
    · exact Or.inr (Or.inl ⟨by linarith, by linarith⟩)
    · exact Or.inr (Or.inr ⟨by linarith, by linarith⟩)

/-- Step 2 in three coordinates, with `q_m < q_l < q_k`: the common points of the lines with the
vertices `0` and `q` are, up to a common shift, `z_m = z_l = 0`, `z_k = q_k - q_l`. -/
lemma general {zm zl zk qm ql qk : ℝ} (h : qm < ql) (h' : ql < qk) :
    Twice zm zl zk ∧ Twice (zm - qm) (zl - ql) (zk - qk) ↔ zm = zl ∧ zk - zl = qk - ql := by
  constructor
  · rintro ⟨a, b⟩
    rcases a with ⟨a, a'⟩ | ⟨a, a'⟩ | ⟨a, a'⟩ <;> rcases b with ⟨b, b'⟩ | ⟨b, b'⟩ | ⟨b, b'⟩ <;>
      first
      | (exfalso; linarith)
      | exact ⟨by linarith, by linarith⟩
  · rintro ⟨a, b⟩
    exact ⟨Or.inr (Or.inr ⟨a, by linarith⟩), Or.inl ⟨by linarith, by linarith⟩⟩

/-- Step 3 in three coordinates, with `q_i = q_j = r` and `q_h = s ≠ r`. -/
lemma specialPair {zi zj zh r s : ℝ} (n : s ≠ r) :
    Twice zi zj zh ∧ Twice (zi - r) (zj - r) (zh - s) ↔ zi = zj ∧ max 0 (s - r) ≤ zh - zi := by
  rw [max_le_iff]
  constructor
  · rintro ⟨a, b⟩
    rcases a with ⟨a, a'⟩ | ⟨a, a'⟩ | ⟨a, a'⟩ <;> rcases b with ⟨b, b'⟩ | ⟨b, b'⟩ | ⟨b, b'⟩ <;>
      first
      | exact ⟨by linarith, by linarith, by linarith⟩
      | exact absurd (by linarith) n
  · rintro ⟨a, b, c⟩
    exact ⟨Or.inr (Or.inr ⟨a, by linarith⟩), Or.inr (Or.inr ⟨by linarith, by linarith⟩)⟩

/-- Membership in both lines, after the translation of the first vertex to `0`. -/
lemma mem_both {a b c a' b' c' : ℝ} {p : ℝ × ℝ} : p ∈ L a b c ∩ L a' b' c' ↔
    Twice (p.1 - (vertex a b c).1) (p.2 - (vertex a b c).2) 0 ∧
    Twice (p.1 - (vertex a b c).1 - ((vertex a' b' c').1 - (vertex a b c).1))
      (p.2 - (vertex a b c).2 - ((vertex a' b' c').2 - (vertex a b c).2)) (0 - 0) := by
  rw [mem_inter_iff, mem_iff_vertex, mem_iff_vertex]
  simp only [sub_sub_sub_cancel_right, sub_zero]

/-- Step 2: two lines whose vertices are not special have exactly one common point. -/
lemma one_point {a b c a' b' c' : ℝ} (h : ¬ Special (vertex a b c) (vertex a' b' c')) :
    ∃! p, p ∈ L a b c ∩ L a' b' c' := by
  rw [special_iff] at h
  push Not at h
  simp only [mem_both]
  set v := vertex a b c
  set q₁ := (vertex a' b' c').1 - v.1
  set q₂ := (vertex a' b' c').2 - v.2
  obtain ⟨h2, h1, h3⟩ := h
  have fin : ∀ x y : ℝ, (∀ p : ℝ × ℝ, Twice (p.1 - v.1) (p.2 - v.2) 0 ∧
      Twice (p.1 - v.1 - q₁) (p.2 - v.2 - q₂) (0 - 0) ↔ p.1 - v.1 = x ∧ p.2 - v.2 = y) →
      ∃! p : ℝ × ℝ, Twice (p.1 - v.1) (p.2 - v.2) 0 ∧
        Twice (p.1 - v.1 - q₁) (p.2 - v.2 - q₂) (0 - 0) := by
    intro x y k
    refine ⟨(v.1 + x, v.2 + y), (k _).2 ⟨by simp, by simp⟩, fun p hp => ?_⟩
    obtain ⟨e, e'⟩ := (k p).1 hp
    exact Prod.ext (by simp only; linarith) (by simp only; linarith)
  -- the six orders of the numbers `q₁`, `q₂`, `0`
  rcases lt_or_gt_of_ne h1 with k1 | k1 <;> rcases lt_or_gt_of_ne h2 with k2 | k2
  · rcases lt_or_gt_of_ne h3 with k3 | k3
    · refine fin q₂ q₂ fun p => ?_
      rw [general k3 k2]; constructor <;> rintro ⟨x, y⟩ <;> constructor <;> linarith
    · refine fin q₁ q₁ fun p => ?_
      rw [and_congr t213 t213, general k3 k1]
      constructor <;> rintro ⟨x, y⟩ <;> constructor <;> linarith
  · refine fin 0 q₂ fun p => ?_
    rw [and_congr t132 t132, general k1 k2]
    constructor <;> rintro ⟨x, y⟩ <;> constructor <;> linarith
  · refine fin q₁ 0 fun p => ?_
    rw [and_congr t231 t231, general k2 k1]
    constructor <;> rintro ⟨x, y⟩ <;> constructor <;> linarith
  · rcases lt_or_gt_of_ne h3 with k3 | k3
    · refine fin 0 (q₂ - q₁) fun p => ?_
      rw [and_congr t312 t312, general k1 k3]
      constructor <;> rintro ⟨x, y⟩ <;> constructor <;> linarith
    · refine fin (q₁ - q₂) 0 fun p => ?_
      rw [and_congr t321 t321, general k2 k3]
      constructor <;> rintro ⟨x, y⟩ <;> constructor <;> linarith

/-- Step 3: if the vertices are special and different, the common points form a ray. -/
lemma common_ray {a b c a' b' c' : ℝ} (n : vertex a b c ≠ vertex a' b' c')
    (h : Special (vertex a b c) (vertex a' b' c')) :
    ∃ v d : ℝ × ℝ, d ≠ 0 ∧ L a b c ∩ L a' b' c' = ray v d := by
  rw [special_iff] at h
  have n' : ¬ ((vertex a' b' c').1 - (vertex a b c).1 = 0 ∧
      (vertex a' b' c').2 - (vertex a b c).2 = 0) := fun e =>
    n (Prod.ext (sub_eq_zero.1 e.1).symm (sub_eq_zero.1 e.2).symm)
  simp only [Set.ext_iff, mem_both]
  set v := vertex a b c
  set q₁ := (vertex a' b' c').1 - v.1
  set q₂ := (vertex a' b' c').2 - v.2
  simp only [ray, mem_ofPred_eq, Prod.ext_iff, Prod.fst_add, Prod.snd_add, Prod.smul_fst,
    Prod.smul_snd, smul_eq_mul]
  rcases h with h | h | h
  · have m : q₁ ≠ 0 := fun e => n' ⟨e, h⟩
    refine ⟨(v.1 + max 0 (q₁ - 0), v.2), (1, 0), by simp, fun p => ?_⟩
    rw [h, and_congr t231 t231, specialPair m]
    constructor
    · rintro ⟨x, y⟩
      exact ⟨p.1 - v.1 - max 0 (q₁ - 0), by linarith, by ring, by simp only; linarith⟩
    · rintro ⟨t, x, y, z⟩
      simp only at y z
      exact ⟨by linarith, by linarith⟩
  · have m : q₂ ≠ 0 := fun e => n' ⟨h, e⟩
    refine ⟨(v.1, v.2 + max 0 (q₂ - 0)), (0, 1), by simp, fun p => ?_⟩
    rw [h, and_congr t132 t132, specialPair m]
    constructor
    · rintro ⟨x, y⟩
      exact ⟨p.2 - v.2 - max 0 (q₂ - 0), by linarith, by simp only; linarith, by ring⟩
    · rintro ⟨t, x, y, z⟩
      simp only at y z
      exact ⟨by linarith, by linarith⟩
  · have m : 0 ≠ q₂ := fun e => n' ⟨h.trans e.symm, e.symm⟩
    refine ⟨(v.1 - max 0 (0 - q₂), v.2 - max 0 (0 - q₂)), (-1, -1), by simp, fun p => ?_⟩
    rw [h, specialPair m]
    constructor
    · rintro ⟨x, y⟩
      exact ⟨-(p.1 - v.1) - max 0 (0 - q₂), by linarith, by ring, by simp only; linarith⟩
    · rintro ⟨t, x, y, z⟩
      simp only at y z
      exact ⟨by linarith, by linarith⟩

/-- Step 4: `P` lies on the line with the vertex `p` exactly if `-p` lies on the line with the
vertex `-P`. -/
lemma dual {a b c : ℝ} {P : ℝ × ℝ} : P ∈ L a b c ↔ -vertex a b c ∈ L P.1 P.2 0 := by
  rw [mem_iff_vertex, mem_L]
  simp only [Prod.fst_neg, Prod.snd_neg, sub_eq_add_neg]

/-- A line is determined by its vertex. -/
lemma eq_of_vertex {a b c a' b' c' : ℝ} (h : vertex a b c = vertex a' b' c') :
    L a b c = L a' b' c' := by
  ext p; rw [mem_iff_vertex, mem_iff_vertex, h]

/-- Different vertices belong to different lines. -/
lemma vertex_eq {a b c a' b' c' : ℝ} (h : L a b c = L a' b' c') :
    vertex a b c = vertex a' b' c' := by
  set v := vertex a b c with hv
  set v' := vertex a' b' c' with hv'
  have t0 : 0 ≤ |v.1 - v'.1| + |v.2 - v'.2| + 1 := by positivity
  set t := |v.1 - v'.1| + |v.2 - v'.2| + 1 with ht
  have b1 := neg_abs_le (v.1 - v'.1)
  have b2 := neg_abs_le (v.2 - v'.2)
  have c1 := abs_nonneg (v.1 - v'.1)
  have c2 := abs_nonneg (v.2 - v'.2)
  have d1 := le_abs_self (v.1 - v'.1)
  have d2 := le_abs_self (v.2 - v'.2)
  have p1 : v + t • (1, 0) ∈ L a' b' c' := by
    rw [← h, rays]; exact Or.inl (Or.inl ⟨t, t0, rfl⟩)
  have p2 : v + t • (0, 1) ∈ L a' b' c' := by
    rw [← h, rays]; exact Or.inl (Or.inr ⟨t, t0, rfl⟩)
  rw [mem_iff_vertex, ← hv'] at p1 p2
  simp only [Twice, Prod.fst_add, Prod.snd_add, Prod.smul_mk, smul_eq_mul, mul_one, mul_zero,
    add_zero] at p1 p2
  refine Prod.ext ?_ ?_
  · rcases p2 with ⟨x, y⟩ | ⟨x, y⟩ | ⟨x, y⟩ <;> linarith
  · rcases p1 with ⟨x, y⟩ | ⟨x, y⟩ | ⟨x, y⟩ <;> linarith

lemma vertex_neg (P : ℝ × ℝ) : vertex P.1 P.2 0 = -P := by ext <;> simp [vertex]

lemma special_neg {P Q : ℝ × ℝ} : Special (vertex P.1 P.2 0) (vertex Q.1 Q.2 0) ↔ Special P Q := by
  rw [vertex_neg, vertex_neg, special_iff, special_iff]
  simp only [Prod.fst_neg, Prod.snd_neg]
  constructor <;> rintro (h | h | h)
  · exact Or.inl (by linarith)
  · exact Or.inr (Or.inl (by linarith))
  · exact Or.inr (Or.inr (by linarith))
  · exact Or.inl (by linarith)
  · exact Or.inr (Or.inl (by linarith))
  · exact Or.inr (Or.inr (by linarith))

/-- Step 4, points that are not special. -/
lemma unique_line {P Q : ℝ × ℝ} (h : ¬ Special P Q) :
    ∃! M, IsLine M ∧ P ∈ M ∧ Q ∈ M := by
  obtain ⟨q, hq, uq⟩ := one_point (mt special_neg.1 h)
  have e : -vertex q.1 q.2 0 = q := by rw [vertex_neg, neg_neg]
  refine ⟨L q.1 q.2 0, ⟨⟨_, _, _, rfl⟩, dual.2 (e.symm ▸ hq.1), dual.2 (e.symm ▸ hq.2)⟩, ?_⟩
  rintro _ ⟨⟨a, b, c, rfl⟩, hP, hQ⟩
  have := uq _ ⟨dual.1 hP, dual.1 hQ⟩
  exact eq_of_vertex (by rw [vertex_neg, ← this, neg_neg])

/-- Step 4, special points. -/
lemma many_lines {P Q : ℝ × ℝ} (n : P ≠ Q) (h : Special P Q) :
    {M | IsLine M ∧ P ∈ M ∧ Q ∈ M}.Infinite := by
  obtain ⟨v, d, hd, e⟩ := common_ray (a := P.1) (b := P.2) (c := 0) (a' := Q.1) (b' := Q.2)
    (c' := 0) (by rw [vertex_neg, vertex_neg]; exact fun e => n (neg_injective e))
    (special_neg.2 h)
  -- the points of a ray give infinitely many lines
  refine Set.infinite_of_injective_forall_mem (α := ℕ)
    (f := fun k => L (v + (k : ℝ) • d).1 (v + (k : ℝ) • d).2 0) (fun k l kl => ?_) fun k => ?_
  · have := vertex_eq kl
    rw [vertex_neg, vertex_neg] at this
    have := add_left_cancel (neg_injective this)
    exact_mod_cast smul_left_injective ℝ hd this
  · have m : v + (k : ℝ) • d ∈ ray v d := ⟨k, by positivity, rfl⟩
    rw [← e] at m
    refine ⟨⟨_, _, _, rfl⟩, dual.2 ?_, dual.2 ?_⟩ <;> rw [vertex_neg, neg_neg]
    exacts [m.1, m.2]

/-- The line `L_{PQ}`. -/
def join (P Q : ℝ × ℝ) : Set (ℝ × ℝ) :=
  L (min P.2 Q.2) (min P.1 Q.1) (min (P.1 + Q.2) (Q.1 + P.2))

/-- The vertex of `L_{PQ}`. -/
def joinVertex (P Q : ℝ × ℝ) : ℝ × ℝ :=
  vertex (min P.2 Q.2) (min P.1 Q.1) (min (P.1 + Q.2) (Q.1 + P.2))

/-- Step 5: the smallest of the numbers `α, β, γ` appears in two of the three minima. -/
lemma left_mem (P Q : ℝ × ℝ) : P ∈ join P Q := by
  rw [join, mem_L, min_add, min_add, add_comm P.2 P.1, add_comm Q.2 P.1]
  generalize P.1 + P.2 = α
  generalize P.1 + Q.2 = β
  generalize Q.1 + P.2 = γ
  unfold Twice
  rcases le_total α β with h | h <;> rcases le_total α γ with k | k <;>
    rcases le_total β γ with l | l <;> simp only [min_eq_left, min_eq_right, h, k, l] <;> grind

lemma right_mem (P Q : ℝ × ℝ) : Q ∈ join P Q := by
  have := left_mem Q P
  rwa [join, min_comm Q.2, min_comm Q.1, min_comm (Q.1 + P.2)] at this

/-- geo.tropical.lines.proof. -/
theorem lines :
    (∀ a b c t : ℝ, L (a + t) (b + t) (c + t) = L a b c) ∧
    (∀ a b c : ℝ, L a b c = ray (vertex a b c) (1, 0) ∪ ray (vertex a b c) (0, 1) ∪
      ray (vertex a b c) (-1, -1)) ∧
    (∀ a b c a' b' c' : ℝ, vertex a b c ≠ vertex a' b' c' →
      (¬ Special (vertex a b c) (vertex a' b' c') → ∃ p, L a b c ∩ L a' b' c' = {p}) ∧
      (Special (vertex a b c) (vertex a' b' c') →
        ∃ v d : ℝ × ℝ, d ≠ 0 ∧ L a b c ∩ L a' b' c' = ray v d)) ∧
    (∀ P Q : ℝ × ℝ, P ≠ Q →
      (¬ Special P Q → ∃! M, IsLine M ∧ P ∈ M ∧ Q ∈ M) ∧
      (Special P Q → {M | IsLine M ∧ P ∈ M ∧ Q ∈ M}.Infinite)) ∧
    (∀ P Q : ℝ × ℝ, P ∈ join P Q ∧ Q ∈ join P Q) ∧
    ∀ (P Q : ℝ × ℝ) (p q : ℕ → ℝ × ℝ), Tendsto p atTop (𝓝 P) → Tendsto q atTop (𝓝 Q) →
      (∀ k, ¬ Special (p k) (q k)) → ∀ a b c : ℕ → ℝ,
      (∀ k, p k ∈ L (a k) (b k) (c k) ∧ q k ∈ L (a k) (b k) (c k)) →
      Tendsto (fun k => vertex (a k) (b k) (c k)) atTop (𝓝 (joinVertex P Q)) := by
  refine ⟨fun a b c t => eq_of_vertex (by simp [vertex]), rays, fun a b c a' b' c' n =>
    ⟨fun h => ?_, common_ray n⟩, fun P Q n => ⟨unique_line, many_lines n⟩,
    fun P Q => ⟨left_mem P Q, right_mem P Q⟩, fun P Q p q hp hq hs a b c h => ?_⟩
  · obtain ⟨p, hp, u⟩ := one_point h
    exact ⟨p, Set.eq_singleton_iff_unique_mem.2 ⟨hp, u⟩⟩
  · have e : ∀ k, vertex (a k) (b k) (c k) = joinVertex (p k) (q k) := fun k =>
      vertex_eq ((unique_line (hs k)).unique ⟨⟨_, _, _, rfl⟩, h k⟩
        ⟨⟨_, _, _, rfl⟩, left_mem _ _, right_mem _ _⟩)
    simp only [e]
    have cont : Continuous fun x : (ℝ × ℝ) × (ℝ × ℝ) => joinVertex x.1 x.2 := by
      unfold joinVertex vertex; fun_prop
    exact (cont.tendsto (P, Q)).comp (hp.prodMk_nhds hq)

end Arche.Lessons.TropicalGeometry.Lines
