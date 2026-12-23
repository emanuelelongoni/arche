import Arche.Lessons.Convex.Extreme
import Arche.Lessons.Polytopes.Shared

open Set Module
namespace Arche.Lessons.Polytopes.TwoDescriptions
open Shared

section Shadows
variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- A number between finitely many lower and finitely many upper bounds. -/
private lemma between {ι κ : Type*} [Finite ι] [Finite κ] (l : ι → ℝ) (u : κ → ℝ)
    (h : ∀ i j, l i ≤ u j) : ∃ t, (∀ i, l i ≤ t) ∧ ∀ j, t ≤ u j := by
  cases isEmpty_or_nonempty ι
  · obtain ⟨t, ht⟩ := (finite_range u).bddBelow
    exact ⟨t, isEmptyElim, fun j => ht ⟨j, rfl⟩⟩
  · obtain ⟨i, hi⟩ := Finite.exists_max l
    exact ⟨l i, hi, h i⟩

/-- Step 1. The projection that forgets the last coordinate `t`. The new inequalities are the old
ones without `t`, and one inequality for each pair of a lower and an upper bound. -/
lemma shadow {Q : Set (E × ℝ)} (hQ : IsPolyhedron Q) : IsPolyhedron (Prod.fst '' Q) := by
  obtain ⟨m, a, b, rfl⟩ := hQ
  let s : Fin m → ℝ := fun i => a i (0, 1)
  let l : Fin m → E →ₗ[ℝ] ℝ := fun i => a i ∘ₗ LinearMap.inl ℝ E ℝ
  have split (i) (x : E) (t : ℝ) : a i (x, t) = l i x + t * s i := by
    have : (x, t) = (x, (0:ℝ)) + t • ((0:E), (1:ℝ)) := by simp
    rw [this, map_add, map_smul]
    rfl
  let L := {i // s i < 0}
  let U := {i // 0 < s i}
  let Z := {i // s i = 0}
  convert isPolyhedron_poly (ι := Z ⊕ L × U)
    (Sum.elim (fun i => l i) fun p => (-s p.1)⁻¹ • l p.1 + (s p.2)⁻¹ • l p.2)
    (Sum.elim (fun i => b i) fun p => (-s p.1)⁻¹ * b p.1 + (s p.2)⁻¹ * b p.2) using 1
  -- The three forms after the division by the absolute value of the coefficient.
  have low (i : L) (x : E) (t : ℝ) :
      a i (x, t) ≤ b i ↔ (-s i)⁻¹ * l i x - (-s i)⁻¹ * b i ≤ t := by
    have p : 0 < -s i := neg_pos.mpr i.2
    rw [split, ← mul_sub, inv_mul_le_iff₀ p]
    constructor <;> intro h <;> linarith
  have up (i : U) (x : E) (t : ℝ) :
      a i (x, t) ≤ b i ↔ t ≤ (s i)⁻¹ * b i - (s i)⁻¹ * l i x := by
    have p : 0 < s i := i.2
    rw [split, ← mul_sub, le_inv_mul_iff₀ p]
    constructor <;> intro h <;> linarith
  ext x
  constructor
  · rintro ⟨⟨y, t⟩, h, rfl⟩ (i | ⟨i, j⟩)
    · have := h i
      rwa [split, i.2, mul_zero, add_zero] at this
    · have h1 := (low i y t).mp (h i)
      have h2 := (up j y t).mp (h j)
      change (-s i)⁻¹ * l i y + (s j)⁻¹ * l j y ≤ _
      change _ ≤ (-s i)⁻¹ * b i + (s j)⁻¹ * b j
      linarith
  · intro h
    obtain ⟨t, h1, h2⟩ := between (fun i : L => (-s i)⁻¹ * l i x - (-s i)⁻¹ * b i)
      (fun j : U => (s j)⁻¹ * b j - (s j)⁻¹ * l j x) (fun i j => by
        have k : (-s i)⁻¹ * l i x + (s j)⁻¹ * l j x ≤ (-s i)⁻¹ * b i + (s j)⁻¹ * b j :=
          h (.inr (i, j))
        linarith)
    refine ⟨(x, t), fun i => ?_, rfl⟩
    rcases lt_trichotomy (s i) 0 with p | p | p
    · exact (low ⟨i, p⟩ x t).mpr (h1 ⟨i, p⟩)
    · rw [split, p, mul_zero, add_zero]
      exact h (.inl ⟨i, p⟩)
    · exact (up ⟨i, p⟩ x t).mpr (h2 ⟨i, p⟩)

/-- Step 2, the `k` projections. -/
lemma shadows (k : ℕ) {Q : Set (E × (Fin k → ℝ))} (hQ : IsPolyhedron Q) :
    IsPolyhedron (Prod.fst '' Q) := by
  induction k with
  | zero =>
    obtain ⟨m, a, b, rfl⟩ := hQ
    refine ⟨m, fun i => a i ∘ₗ LinearMap.inl ℝ E _, b, ?_⟩
    ext x
    constructor
    · rintro ⟨⟨y, t⟩, h, rfl⟩ i
      rw [Subsingleton.elim t 0] at h
      exact h i
    · exact fun h => ⟨(x, 0), h, rfl⟩
  | succ k ih =>
    obtain ⟨m, a, b, rfl⟩ := hQ
    let T : (E × (Fin k → ℝ)) × ℝ →ₗ[ℝ] E × (Fin (k + 1) → ℝ) :=
      { toFun := fun z => (z.1.1, Fin.cons z.2 z.1.2)
        map_add' := by
          intro y z
          refine Prod.ext rfl (funext fun i => ?_)
          refine Fin.cases ?_ (fun j => ?_) i <;> simp
        map_smul' := by
          intro r z
          refine Prod.ext rfl (funext fun i => ?_)
          refine Fin.cases ?_ (fun j => ?_) i <;> simp }
    convert ih (shadow (isPolyhedron_poly (fun i => a i ∘ₗ T) b)) using 1
    ext x
    constructor
    · rintro ⟨⟨y, t⟩, h, rfl⟩
      refine ⟨(y, Fin.tail t), ⟨((y, Fin.tail t), t 0), fun i => ?_, rfl⟩, rfl⟩
      change a i (y, Fin.cons (t 0) (Fin.tail t)) ≤ b i
      rw [Fin.cons_self_tail]
      exact h i
    · rintro ⟨_, ⟨⟨⟨y, t⟩, r⟩, h, rfl⟩, rfl⟩
      exact ⟨(y, Fin.cons r t), h, rfl⟩

/-- Step 2. The hull of finitely many points is the projection of the set of the pairs `(x, t)`
with `x = ∑ tᵢ pᵢ`, `tᵢ ≥ 0` and `∑ tᵢ = 1`. An equation is a pair of inequalities. -/
lemma hull_isPolyhedron [FiniteDimensional ℝ E] {P : Set E} (h : IsPolytope P) :
    IsPolyhedron P := by
  classical
  obtain ⟨S, fin, rfl⟩ := h
  obtain ⟨S, rfl⟩ := fin.exists_finset_coe
  let k := S.card
  let p : Fin k → E := fun i => S.equivFin.symm i
  let B := finBasis ℝ E
  -- the coordinate `j` of `x - ∑ tᵢ pᵢ`, and `∑ tᵢ`
  let d (j : Fin (finrank ℝ E)) : E × (Fin k → ℝ) →ₗ[ℝ] ℝ :=
    B.coord j ∘ₗ (LinearMap.fst ℝ E _ - Fintype.linearCombination ℝ p ∘ₗ LinearMap.snd ℝ E _)
  let s : E × (Fin k → ℝ) →ₗ[ℝ] ℝ := (∑ i, LinearMap.proj i) ∘ₗ LinearMap.snd ℝ E _
  let c (i : Fin k) : E × (Fin k → ℝ) →ₗ[ℝ] ℝ := LinearMap.proj i ∘ₗ LinearMap.snd ℝ E _
  have sval (z : E × (Fin k → ℝ)) : s z = ∑ i, z.2 i := by simp [s]
  convert shadows k (isPolyhedron_poly
    (Sum.elim d (Sum.elim (fun j => -d j) (Sum.elim (fun i => -c i) ![s, -s])))
    (Sum.elim 0 (Sum.elim 0 (Sum.elim 0 ![1, -1])))) using 1
  ext x
  rw [Finset.mem_convexHull']
  constructor
  · rintro ⟨w, pos, one, eq⟩
    have e1 : ∑ i, w (p i) = 1 := by
      rw [← one, ← Finset.sum_coe_sort S]
      exact Equiv.sum_comp S.equivFin.symm fun y : S => w y
    have e2 : ∑ i, w (p i) • p i = x := by
      rw [← eq, ← Finset.sum_coe_sort S]
      exact Equiv.sum_comp S.equivFin.symm fun y : S => w y • (y : E)
    have zero (j) : d j (x, fun i => w (p i)) = 0 := by
      simp [d, Fintype.linearCombination_apply, e2]
    refine ⟨(x, fun i => w (p i)), ?_, rfl⟩
    rintro (j | j | i | i)
    · exact (zero j).le
    · exact (neg_eq_zero.mpr (zero j)).le
    · exact neg_nonpos.mpr (pos _ (S.equivFin.symm i).2)
    · have o : s (x, fun i => w (p i)) = 1 := (sval _).trans e1
      fin_cases i
      · exact o.le
      · exact (neg_le_neg_iff.mpr o.ge)
  · rintro ⟨⟨y, t⟩, h, rfl⟩
    have e1 : ∑ i, t i = 1 := (sval (y, t)).symm.trans
      (le_antisymm (h (.inr (.inr (.inr 0)))) (neg_le_neg_iff.mp (h (.inr (.inr (.inr 1))))))
    have e2 : y - ∑ i, t i • p i = 0 := by
      apply B.ext_elem
      intro j
      have h1 : d j (y, t) ≤ 0 := h (.inl j)
      have h2 : -d j (y, t) ≤ 0 := h (.inr (.inl j))
      have h3 : d j (y, t) = 0 := le_antisymm h1 (neg_nonpos.mp h2)
      simpa [d, Fintype.linearCombination_apply] using h3
    have pos (i) : 0 ≤ t i := neg_nonpos.mp (h (.inr (.inr (.inl i))))
    refine ⟨fun y => if hy : y ∈ S then t (S.equivFin ⟨y, hy⟩) else 0, fun y hy => ?_, ?_, ?_⟩
    · dsimp only
      rw [dite_eq_left hy]
      exact pos _
    · rw [← e1, ← Finset.sum_coe_sort S, ← Equiv.sum_comp S.equivFin t]
      exact Finset.sum_congr rfl fun y _ => by simp
    · rw [sub_eq_zero.mp e2, ← Finset.sum_coe_sort S, ← Equiv.sum_comp S.equivFin]
      exact Finset.sum_congr rfl fun y _ => by simp [p]

end Shadows

section Corners
variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- Step 3, the perturbation. At an extreme point only the vector `0` is perpendicular to all
`a i` with `i ∈ I(e)`. -/
lemma dirs_vertex {ι : Type*} [Finite ι] {a : ι → E →ₗ[ℝ] ℝ} {b : ι → ℝ} {e : E}
    (he : e ∈ (poly a b).extremePoints ℝ) : dirs a (tight a b e) = ⊥ := by
  rw [eq_bot_iff]
  intro v hv
  obtain ⟨ε, pos, h⟩ := step_dirs he.1 hv
  have p := h ε (abs_of_pos pos).le
  have m := h (-ε) (by rw [abs_neg, abs_of_pos pos])
  have k := he.2 p.1 m.1 ⟨1/2, 1/2, by norm_num, by norm_num, by norm_num, by module⟩
  rw [add_eq_left] at k
  exact (smul_eq_zero.mp k).resolve_left pos.ne'

/-- So `e` is the only solution of its equations. -/
lemma vertex_unique {ι : Type*} [Finite ι] {a : ι → E →ₗ[ℝ] ℝ} {b : ι → ℝ} {e x : E}
    (he : e ∈ (poly a b).extremePoints ℝ) (hx : ∀ i ∈ tight a b e, a i x = b i) : x = e := by
  have : x - e ∈ dirs a (tight a b e) := fun i hi => by
    rw [map_sub, hx i hi, show a i e = b i from hi, sub_self]
  rw [dirs_vertex he] at this
  exact sub_eq_zero.mp this

/-- There are at most as many extreme points as sets of indices. -/
lemma finite_vertices {P : Set E} (h : IsPolyhedron P) : (P.extremePoints ℝ).Finite := by
  obtain ⟨m, a, b, rfl⟩ := h
  refine Finite.of_finite_image (f := tight a b) (toFinite _) fun e he f hf eq => ?_
  exact vertex_unique hf fun i hi => by rw [← eq] at hi; exact hi

end Corners

section Main
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

lemma isClosed_poly {ι : Type*} (a : ι → E →ₗ[ℝ] ℝ) (b : ι → ℝ) : IsClosed (poly a b) := by
  rw [poly, ofPred_forall]
  exact isClosed_iInter fun i =>
    isClosed_le (a i).continuous_of_finiteDimensional continuous_const

omit [FiniteDimensional ℝ E] in
/-- In a convex set the points that are no proper means of two points are the extreme points. -/
private lemma corner_extreme {P : Set E} (cv : Convex ℝ P) {e : E}
    (he : e ∈ Convex.Extreme.corners P) : e ∈ P.extremePoints ℝ := by
  obtain ⟨mem, mid⟩ := he
  refine mem_extremePoints_iff_left.mpr ⟨mem, ?_⟩
  rintro x hx y hy ⟨s, t, hs, ht, one, rfl⟩
  have pos : 0 < min s t := lt_min hs ht
  have h1 : (s + min s t) • x + (t - min s t) • y ∈ P :=
    cv hx hy (by positivity) (sub_nonneg.mpr (min_le_right _ _)) (by linarith)
  have h2 : (s - min s t) • x + (t + min s t) • y ∈ P :=
    cv hx hy (sub_nonneg.mpr (min_le_left _ _)) (by positivity) (by linarith)
  have h := (mid _ h1 _ h2 (by module)).1
  have z : min s t • (x - y) = 0 := by
    rw [← sub_eq_zero] at h
    rw [← h]
    module
  have xy : x = y := sub_eq_zero.mp ((smul_eq_zero.mp z).resolve_left pos.ne')
  rw [← xy, ← add_smul, one, one_smul]

/-- Step 3. A bounded intersection of half spaces is the hull of its extreme points. -/
lemma eq_hull {P : Set E} (h : IsPolyhedron P) (bd : Bornology.IsBounded P) :
    P = convexHull ℝ (P.extremePoints ℝ) := by
  have closed : IsClosed P := by
    obtain ⟨m, a, b, rfl⟩ := h
    exact isClosed_poly a b
  have cv : Convex ℝ P := by
    obtain ⟨m, a, b, rfl⟩ := h
    exact convex_poly
  refine Subset.antisymm ?_ (convexHull_min (fun _ h => h.1) cv)
  have eq := Convex.Extreme.extreme (Metric.isCompact_of_isClosed_isBounded closed bd) cv
  exact eq.subset.trans (convexHull_mono fun e he => corner_extreme cv he)

/-- geo.polytopes.two-descriptions.proof -/
theorem twoDescriptions (P : Set E) :
    (IsPolytope P ↔ Bornology.IsBounded P ∧ IsPolyhedron P) ∧
    (IsPolytope P → (P.extremePoints ℝ).Finite ∧ P = convexHull ℝ (P.extremePoints ℝ)) := by
  have ab (h : IsPolytope P) : Bornology.IsBounded P ∧ IsPolyhedron P := by
    refine ⟨?_, hull_isPolyhedron h⟩
    obtain ⟨S, fin, rfl⟩ := h
    exact isBounded_convexHull.mpr fin.isBounded
  exact ⟨⟨ab, fun h => ⟨_, finite_vertices h.2, eq_hull h.2 h.1⟩⟩,
    fun h => ⟨finite_vertices (ab h).2, eq_hull (ab h).2 (ab h).1⟩⟩

end Main

end Arche.Lessons.Polytopes.TwoDescriptions
