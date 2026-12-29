import Mathlib

/-! Round rings, part (a). The common power gives a quadratic on each common
line. In the coplanar case choose the line perpendicular to the difference
of the centres, on which even the linear terms would be equal. -/

namespace Arche.Lessons.Astra.TopKnotsBoxesAndNails1.Power

open Module Submodule

abbrev E := EuclideanSpace ℝ (Fin 3)

/-- The plane through the centre has direction the kernel of a nonzero form. -/
structure Circle where
  c : E
  f : E →ₗ[ℝ] ℝ
  nonzero : f ≠ 0
  r : ℝ
  pos : 0 < r

def Circle.plane (A : Circle) : Set E := {x | x - A.c ∈ A.f.ker}

def Circle.ring (A : Circle) : Set E := {x | x ∈ A.plane ∧ ‖x - A.c‖ = A.r}

def Circle.shrink (A : Circle) (s : ℝ) : Set E :=
  {x | x ∈ A.plane ∧ ‖x - A.c‖ = Real.sqrt (A.r ^ 2 - s)}

/-- A common line with a unit direction, parametrized by signed distance,
and the complete sets of parameters at which it meets the rings. -/
def Linked (A B : Circle) : Prop :=
  Disjoint A.ring B.ring ∧ A.plane ≠ B.plane ∧
  ∃ x u : E, ‖u‖ = 1 ∧ A.plane ∩ B.plane = Set.range (fun t : ℝ => x + t • u) ∧
    ∃ a b c d : ℝ,
      (∀ t : ℝ, x + t • u ∈ A.ring ↔ t = a ∨ t = b) ∧
      (∀ t : ℝ, x + t • u ∈ B.ring ↔ t = c ∨ t = d) ∧
      ((a < c ∧ c < b ∧ b < d) ∨ (c < a ∧ a < d ∧ d < b))

private lemma dim (A : Circle) : finrank ℝ A.f.ker = 2 := by
  have h := Module.Dual.finrank_ker_add_one_of_ne_zero A.nonzero
  rw [finrank_euclideanSpace_fin] at h
  omega

private lemma unit (V : Submodule ℝ E) (h : 0 < finrank ℝ V) :
    ∃ u ∈ V, ‖u‖ = 1 := by
  obtain ⟨v, hv, hn⟩ := exists_mem_ne_zero_of_ne_bot (p := V)
    (fun e => h.ne' (Submodule.finrank_eq_zero.mpr e))
  refine ⟨‖v‖⁻¹ • v, V.smul_mem _ hv, ?_⟩
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity), inv_mul_cancel₀ (norm_ne_zero_iff.mpr hn)]

private lemma direction (A : Circle) {x : E} (hx : x ∈ A.plane) (y : E) :
    y ∈ A.plane ↔ y - x ∈ A.f.ker := by
  change y - A.c ∈ A.f.ker ↔ _
  constructor
  · intro h
    simpa using A.f.ker.sub_mem h (show x - A.c ∈ A.f.ker from hx)
  · intro h
    simpa using A.f.ker.add_mem h (show x - A.c ∈ A.f.ker from hx)

private lemma quadratic (A : Circle) {x u : E} {s : ℝ} (hs : s ≤ A.r ^ 2)
    (hx : x ∈ A.shrink s) (hu : u ∈ A.f.ker) (hn : ‖u‖ = 1) (t : ℝ) :
    x + t • u ∈ A.ring ↔ t ^ 2 + 2 * inner ℝ (x - A.c) u * t - s = 0 := by
  have hp : x + t • u ∈ A.plane := by
    rw [direction A hx.1, add_sub_cancel_left]
    exact A.f.ker.smul_mem t hu
  have h : ‖x - A.c‖ ^ 2 = A.r ^ 2 - s := by
    rw [hx.2, Real.sq_sqrt (sub_nonneg.mpr hs)]
  have eq : ‖x + t • u - A.c‖ ^ 2 =
      A.r ^ 2 + (t ^ 2 + 2 * inner ℝ (x - A.c) u * t - s) := by
    rw [add_sub_right_comm, norm_add_sq_real, h, real_inner_smul_right, norm_smul, hn,
      mul_one, Real.norm_eq_abs, sq_abs]
    ring
  change _ ∧ _ ↔ _
  rw [and_iff_right hp]
  constructor
  · intro e; rw [e] at eq; linarith
  · intro e; rw [e, add_zero] at eq
    nlinarith [norm_nonneg (x + t • u - A.c), A.pos]

private lemma roots (p : ℝ) {s : ℝ} (hs : 0 < s) :
    ∃ a b : ℝ, 0 < a ∧ 0 < b ∧ a * b = s ∧
      ∀ t : ℝ, t ^ 2 + 2 * p * t - s = 0 ↔ t = -a ∨ t = b := by
  let v := Real.sqrt (p ^ 2 + s)
  have hv : |p| < v := (Real.lt_sqrt (abs_nonneg p)).mpr (by rw [sq_abs]; linarith)
  have hv2 : v ^ 2 = p ^ 2 + s := Real.sq_sqrt (by positivity)
  refine ⟨v + p, v - p, by linarith [neg_le_abs p], by linarith [le_abs_self p],
    by nlinarith, fun t => ?_⟩
  have e : t ^ 2 + 2 * p * t - s = (t - -(v + p)) * (t - (v - p)) := by
    nlinarith
  rw [e, mul_eq_zero, sub_eq_zero, sub_eq_zero]

/-- A two-dimensional intersection would admit a unit direction orthogonal
to the difference of the centres. Both rings would meet the line at exactly
the same two points in that direction, contrary to disjointness. -/
private lemma dimension (A B : Circle) {s : ℝ} {x : E} (hs : 0 < s)
    (ha : s ≤ A.r ^ 2) (hb : s ≤ B.r ^ 2) (hx : x ∈ A.shrink s)
    (hy : x ∈ B.shrink s) (hd : Disjoint A.ring B.ring) :
    finrank ℝ (A.f.ker ⊓ B.f.ker : Submodule ℝ E) = 1 := by
  let V := A.f.ker ⊓ B.f.ker
  have low : 1 ≤ finrank ℝ V := by
    have h := finrank_sup_add_finrank_inf_eq A.f.ker B.f.ker
    have le := (A.f.ker ⊔ B.f.ker : Submodule ℝ E).finrank_le
    rw [finrank_euclideanSpace_fin] at le
    rw [dim A, dim B] at h
    change 1 ≤ finrank ℝ (A.f.ker ⊓ B.f.ker : Submodule ℝ E)
    omega
  refine le_antisymm ?_ low
  change finrank ℝ V ≤ 1
  by_contra! h
  let f := innerₗ E (x - A.c) - innerₗ E (x - B.c)
  have hpos : 0 < finrank ℝ (V ⊓ f.ker : Submodule ℝ E) := by
    have e := finrank_sup_add_finrank_inf_eq V f.ker
    have le := (V ⊔ f.ker : Submodule ℝ E).finrank_le
    have h' := f.finrank_range_add_finrank_ker
    have le' := f.range.finrank_le
    rw [Module.finrank_self] at le'
    omega
  obtain ⟨u, ⟨hu, hu'⟩, hn⟩ := unit _ hpos
  have he : inner ℝ (x - A.c) u = inner ℝ (x - B.c) u :=
    sub_eq_zero.mp (show f u = 0 from hu')
  obtain ⟨a, b, _, _, _, root⟩ := roots (inner ℝ (x - A.c) u) hs
  have z := (root b).mpr (Or.inr rfl)
  apply Set.disjoint_left.mp hd ((quadratic A ha hx hu.1 hn b).mpr z)
  rw [quadratic B hb hy hu.2 hn, ← he]
  exact z

private lemma reversed {a b c d : ℝ} (hab : a * b = c * d) (hac : a < c)
    (ha : 0 < a) (hd : 0 < d) : d < b := by
  apply lt_of_mul_lt_mul_left _ ha.le
  rw [hab]
  exact mul_lt_mul_of_pos_right hac hd

/-- Part (a), including a meeting at a collapsed circle. -/
theorem linked_of_meet (A B : Circle) (hd : Disjoint A.ring B.ring)
    (s : ℝ) (hs : 0 ≤ s) (hle : s ≤ min (A.r ^ 2) (B.r ^ 2))
    (meet : (A.shrink s ∩ B.shrink s).Nonempty) : Linked A B := by
  obtain ⟨x, hx, hy⟩ := meet
  obtain ⟨ha, hb⟩ := le_min_iff.mp hle
  have hp : 0 < s := by
    refine hs.lt_of_ne fun e => ?_
    subst s
    exact Set.disjoint_left.mp hd
      (show x ∈ A.ring from ⟨hx.1, by rw [hx.2, sub_zero, Real.sqrt_sq A.pos.le]⟩)
      ⟨hy.1, by rw [hy.2, sub_zero, Real.sqrt_sq B.pos.le]⟩
  let V := A.f.ker ⊓ B.f.ker
  have hdim : finrank ℝ V = 1 := dimension A B hp ha hb hx hy hd
  have ne : A.plane ≠ B.plane := by
    intro e
    have ke : A.f.ker ≤ B.f.ker := by
      intro v hv
      have hv' : x + v ∈ A.plane := by rw [direction A hx.1, add_sub_cancel_left]; exact hv
      rw [e, direction B hy.1, add_sub_cancel_left] at hv'
      exact hv'
    have : V = A.f.ker := inf_eq_left.mpr ke
    rw [this, dim A] at hdim
    contradiction
  obtain ⟨u, hu, hn⟩ := unit V (by omega)
  have line : A.plane ∩ B.plane = Set.range (fun t : ℝ => x + t • u) := by
    have nz : u ≠ 0 := by intro e; simp [e] at hn
    have span : ℝ ∙ u = V := Submodule.eq_of_le_of_finrank_le
      (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hu)) (by rw [hdim, finrank_span_singleton nz])
    ext y
    rw [Set.mem_inter_iff, direction A hx.1, direction B hy.1]
    change y - x ∈ V ↔ ∃ t : ℝ, x + t • u = y
    rw [← span, Submodule.mem_span_singleton]
    exact exists_congr fun t => by rw [eq_sub_iff_add_eq, add_comm]
  obtain ⟨a, b, pa, pb, ab, za⟩ := roots (inner ℝ (x - A.c) u) hp
  obtain ⟨c, d, pc, pd, cd, zc⟩ := roots (inner ℝ (x - B.c) u) hp
  have aa (t : ℝ) := (quadratic A ha hx hu.1 hn t).trans (za t)
  have bb (t : ℝ) := (quadratic B hb hy hu.2 hn t).trans (zc t)
  refine ⟨hd, ne, x, u, hn, line, -a, b, -c, d, aa, bb, ?_⟩
  rcases lt_trichotomy a c with h | h | h
  · exact Or.inr ⟨neg_lt_neg h, by linarith, reversed (ab.trans cd.symm) h pa pd⟩
  · exact (Set.disjoint_left.mp hd ((aa (-a)).mpr (.inl rfl))
      ((bb (-a)).mpr (.inl (by rw [h])))).elim
  · exact Or.inl ⟨neg_lt_neg h, by linarith, reversed (cd.trans ab.symm) h pc pb⟩

end Arche.Lessons.Astra.TopKnotsBoxesAndNails1.Power
