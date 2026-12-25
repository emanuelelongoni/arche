import Mathlib.Topology.Algebra.ConstMulAction
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Order.ProjIcc
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Tactic

/-!
# Orbits of the homeomorphisms of the line and of an interval

Certifies `x.top.nearness.moving-points.solution`. The group `X ≃ₜ X` acts on `X` by `f • x = f x`.
-/

namespace Arche.Lessons.First.W4Topology.MovingPoints

open Set MulAction

/-- The interval `[0,1]`. -/
abbrev I : Type := Icc (0 : ℝ) 1

/-- Step 1: the shift by `q - p`. -/
def shift (p q : ℝ) : ℝ ≃ₜ ℝ where
  toFun x := x + (q - p)
  invFun x := x - (q - p)
  left_inv x := by simp
  right_inv x := by simp
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

lemma orbit_line (p : ℝ) : orbit (ℝ ≃ₜ ℝ) p = univ :=
  eq_univ_of_forall fun q => ⟨shift p q, by change p + (q - p) = q; ring⟩

/-- A continuous injective map of `[0,1]` to itself is strictly monotone. -/
lemma monotone_or (f : I ≃ₜ I) : StrictMono f ∨ StrictAnti f := by
  let F : ℝ → ℝ := fun x => f (projIcc 0 1 zero_le_one x)
  have hF : ∀ x : I, F x = f x := fun x => by simp [F]
  have hc : Continuous F := continuous_subtypeVal.comp (f.continuous.comp continuous_projIcc)
  have hi : InjOn F (Icc 0 1) := fun x hx y hy e => by
    rw [hF ⟨x, hx⟩, hF ⟨y, hy⟩] at e
    exact congrArg Subtype.val (f.injective (Subtype.ext e))
  rcases hc.continuousOn.strictMonoOn_of_injOn_Icc' zero_le_one hi with h | h
  · refine Or.inl fun x y hxy => ?_
    have := h x.2 y.2 hxy
    rwa [hF, hF] at this
  · refine Or.inr fun x y hxy => ?_
    have := h x.2 y.2 hxy
    rwa [hF, hF] at this

/-- Step 2: a homeomorphism fixes the two ends or exchanges them. -/
lemma ends (f : I ≃ₜ I) : (f 0 = 0 ∧ f 1 = 1) ∨ (f 0 = 1 ∧ f 1 = 0) := by
  obtain ⟨a, ha⟩ := f.surjective 0
  obtain ⟨b, hb⟩ := f.surjective 1
  have h0 : ∀ x : I, 0 ≤ x := fun x => x.2.1
  have h1 : ∀ x : I, x ≤ 1 := fun x => x.2.2
  rcases monotone_or f with h | h
  · exact Or.inl ⟨le_antisymm ((h.monotone (h0 a)).trans_eq ha) (h0 _),
      le_antisymm (h1 _) (hb.symm.trans_le (h.monotone (h1 b)))⟩
  · exact Or.inr ⟨le_antisymm (h1 _) (hb.symm.trans_le (h.antitone (h0 b))),
      le_antisymm ((h.antitone (h1 a)).trans_eq ha) (h0 _)⟩

/-- Step 2: so `{0,1}` is mapped to itself, and nothing else is mapped into it. -/
lemma mem_ends (f : I ≃ₜ I) (x : I) : f x ∈ ({0, 1} : Set I) ↔ x ∈ ({0, 1} : Set I) := by
  simp only [mem_insert_iff, mem_singleton_iff]
  rcases ends f with ⟨a, b⟩ | ⟨a, b⟩
  · nth_rw 1 [← a, ← b]
    rw [f.injective.eq_iff, f.injective.eq_iff]
  · nth_rw 1 [← a, ← b]
    rw [f.injective.eq_iff, f.injective.eq_iff, or_comm]

/-- Step 3: the reflection. -/
def flip : I ≃ₜ I where
  toFun x := ⟨1 - x, by linarith [x.2.2], by linarith [x.2.1]⟩
  invFun x := ⟨1 - x, by linarith [x.2.2], by linarith [x.2.1]⟩
  left_inv x := Subtype.ext (by simp)
  right_inv x := Subtype.ext (by simp)
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

/-- Step 4: the two formulas. -/
noncomputable def bend (p q x : ℝ) : ℝ :=
  if x ≤ p then q / p * x else 1 - (1 - q) / (1 - p) * (1 - x)

section
variable {p q : ℝ} (hp : p ∈ Ioo (0 : ℝ) 1) (hq : q ∈ Ioo (0 : ℝ) 1)
include hp hq

omit hq in
lemma bend_self : bend p q p = q := by
  have := hp.1.ne'
  rw [bend, ite_eq_left le_rfl]
  field_simp

omit hq in
/-- Both formulas give `q` at `p`, so the function is continuous. -/
lemma continuous_bend : Continuous (bend p q) := by
  refine Continuous.if_le (by fun_prop) (by fun_prop) continuous_id continuous_const ?_
  rintro x rfl
  have h0 := hp.1.ne'
  have h1 : 1 - x ≠ 0 := (sub_pos.2 hp.2).ne'
  field_simp
  ring

/-- It maps `[0,p]` into `[0,q]`. -/
lemma bend_left {x : ℝ} (h0 : 0 ≤ x) (hx : x ≤ p) : 0 ≤ bend p q x ∧ bend p q x ≤ q := by
  have hp0 := hp.1
  have hq0 := hq.1
  rw [bend, ite_eq_left hx]
  refine ⟨by positivity, ?_⟩
  rw [div_mul_eq_mul_div, div_le_iff₀ hp0]
  gcongr

/-- It maps `(p,1]` into `(q,1]`. -/
lemma bend_right {x : ℝ} (hx : p < x) (h1 : x ≤ 1) : q < bend p q x ∧ bend p q x ≤ 1 := by
  have hp1 : 0 < 1 - p := sub_pos.2 hp.2
  have hq1 : 0 < 1 - q := sub_pos.2 hq.2
  have hx1 : 0 ≤ 1 - x := sub_nonneg.2 h1
  rw [bend, ite_eq_right hx.not_ge]
  constructor
  · have : (1 - q) / (1 - p) * (1 - x) < 1 - q := by
      rw [div_mul_eq_mul_div, div_lt_iff₀ hp1]
      gcongr
    linarith
  · have : 0 ≤ (1 - q) / (1 - p) * (1 - x) := by positivity
    linarith

lemma bend_mem {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) : bend p q x ∈ Icc (0 : ℝ) 1 := by
  rcases le_or_gt x p with h | h
  · have := bend_left hp hq hx.1 h
    exact ⟨this.1, this.2.trans hq.2.le⟩
  · have := bend_right hp hq h hx.2
    exact ⟨(hq.1.trans this.1).le, this.2⟩

/-- The formulas with `p` and `q` exchanged give the inverse. -/
lemma bend_bend {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) : bend q p (bend p q x) = x := by
  have hp0 := hp.1.ne'
  have hq0 := hq.1.ne'
  have hp1 : 1 - p ≠ 0 := (sub_pos.2 hp.2).ne'
  have hq1 : 1 - q ≠ 0 := (sub_pos.2 hq.2).ne'
  rcases le_or_gt x p with h | h
  · rw [bend, ite_eq_left (bend_left hp hq hx.1 h).2, bend, ite_eq_left h]
    field_simp
  · rw [bend, ite_eq_right (bend_right hp hq h hx.2).1.not_ge, bend, ite_eq_right h.not_ge]
    field_simp
    ring

end

/-- Step 4: the homeomorphism of `[0,1]` that takes `p` to `q`. -/
noncomputable def bendHomeo {p q : ℝ} (hp : p ∈ Ioo (0 : ℝ) 1) (hq : q ∈ Ioo (0 : ℝ) 1) :
    I ≃ₜ I where
  toFun x := ⟨bend p q x, bend_mem hp hq x.2⟩
  invFun x := ⟨bend q p x, bend_mem hq hp x.2⟩
  left_inv x := Subtype.ext (bend_bend hp hq x.2)
  right_inv x := Subtype.ext (bend_bend hq hp x.2)
  continuous_toFun := ((continuous_bend hp).comp continuous_subtypeVal).subtype_mk _
  continuous_invFun := ((continuous_bend hq).comp continuous_subtypeVal).subtype_mk _

/-- The points of `[0,1]` that are not ends. -/
def inner : Set I := {x | 0 < (x : ℝ) ∧ (x : ℝ) < 1}

lemma not_end_iff (x : I) : x ∉ ({0, 1} : Set I) ↔ x ∈ inner := by
  have h0 : x = 0 ↔ (x : ℝ) = 0 := Subtype.ext_iff
  have h1 : x = 1 ↔ (x : ℝ) = 1 := Subtype.ext_iff
  simp only [mem_insert_iff, mem_singleton_iff, not_or, h0, h1, inner, mem_ofPred_eq]
  exact ⟨fun h => ⟨lt_of_le_of_ne x.2.1 (Ne.symm h.1), lt_of_le_of_ne x.2.2 h.2⟩,
    fun h => ⟨h.1.ne', h.2.ne⟩⟩

lemma orbit_end {p : I} (hp : p ∈ ({0, 1} : Set I)) : orbit (I ≃ₜ I) p = {0, 1} := by
  have f0 : flip 0 = 1 := Subtype.ext (by simp [flip])
  have f1 : flip 1 = 0 := Subtype.ext (by simp [flip])
  ext q
  constructor
  · rintro ⟨f, rfl⟩
    exact (mem_ends f p).2 hp
  · intro hq
    rcases hp with rfl | rfl <;> rcases hq with rfl | rfl
    · exact mem_orbit_self _
    · exact ⟨flip, f0⟩
    · exact ⟨flip, f1⟩
    · exact mem_orbit_self _

lemma orbit_inner {p : I} (hp : p ∈ inner) : orbit (I ≃ₜ I) p = inner := by
  ext q
  constructor
  · rintro ⟨f, rfl⟩
    exact (not_end_iff _).1 fun h => (not_end_iff p).2 hp ((mem_ends f p).1 h)
  · intro hq
    exact ⟨bendHomeo hp hq, Subtype.ext (bend_self hp)⟩

/-- Certifies `x.top.nearness.moving-points.solution`: the line is one orbit, and the orbits of
`[0,1]` are `{0,1}` and `(0,1)`, which are different. -/
theorem moving_points :
    (∀ p : ℝ, orbit (ℝ ≃ₜ ℝ) p = univ) ∧
    (∀ p ∈ ({0, 1} : Set I), orbit (I ≃ₜ I) p = {0, 1}) ∧
    (∀ p ∈ inner, orbit (I ≃ₜ I) p = inner) ∧
    range (fun p : I => orbit (I ≃ₜ I) p) = {{0, 1}, inner} ∧ ({0, 1} : Set I) ≠ inner := by
  refine ⟨orbit_line, fun _ => orbit_end, fun _ => orbit_inner, ?_, fun h => ?_⟩
  · ext S
    constructor
    · rintro ⟨p, rfl⟩
      by_cases hp : p ∈ ({0, 1} : Set I)
      · exact Or.inl (orbit_end hp)
      · exact Or.inr (orbit_inner ((not_end_iff p).1 hp))
    · rintro (rfl | rfl)
      · exact ⟨0, orbit_end (Or.inl rfl)⟩
      · exact ⟨⟨1 / 2, by norm_num, by norm_num⟩, orbit_inner ⟨by norm_num, by norm_num⟩⟩
  · have : (0 : I) ∈ inner := h ▸ Or.inl rfl
    exact lt_irrefl _ this.1

end Arche.Lessons.First.W4Topology.MovingPoints
