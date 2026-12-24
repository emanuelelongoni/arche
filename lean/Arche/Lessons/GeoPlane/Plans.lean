import Arche.Lessons.GeoPlane.Gluing
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import Mathlib.Topology.Connected.Basic

/-! Domains made of copies of the triangle with the corners `(0,0)`, `(1,0)`, `(0,1)`, given by a
table of numbers. The geometric conditions become linear inequalities. -/

noncomputable section
namespace Arche.Lessons.GeoPlane.Plans
open Set Shared Gluing Filter
open scoped Topology

def pt (p q : ℝ) : E := !₂[p, q]
@[simp] lemma pt_zero (p q : ℝ) : pt p q 0 = p := rfl
@[simp] lemma pt_one (p q : ℝ) : pt p q 1 = q := rfl
lemma ext2 {x y : E} (h0 : x 0 = y 0) (h1 : x 1 = y 1) : x = y := by
  ext i; fin_cases i
  · exact h0
  · exact h1

/-- The isometry `(p, q) ↦ (a p + b q + e, c p + d q + f)`. -/
structure Row where
  (a b c d e f : ℝ)

/-- The matrix is orthogonal. -/
def Row.Good (r : Row) : Prop := r.a^2+r.c^2 = 1 ∧ r.b^2+r.d^2 = 1 ∧ r.a*r.b+r.c*r.d = 0

/-- The barycentric coordinates of the point that is carried to `(p, q)`. -/
def Row.co (r : Row) (t : Fin 3) (p q : ℝ) : ℝ :=
  ![1 - (r.a*(p-r.e)+r.c*(q-r.f)) - (r.b*(p-r.e)+r.d*(q-r.f)),
    r.a*(p-r.e)+r.c*(q-r.f), r.b*(p-r.e)+r.d*(q-r.f)] t

lemma Row.Good.dual {r : Row} (h : r.Good) :
    r.a^2+r.b^2 = 1 ∧ r.c^2+r.d^2 = 1 ∧ r.a*r.c+r.b*r.d = 0 := by
  obtain ⟨h1, h2, h3⟩ := h
  have det : (r.a*r.d-r.b*r.c)^2 = 1 := by
    have : (r.a*r.d-r.b*r.c)^2 = (r.a^2+r.c^2)*(r.b^2+r.d^2) - (r.a*r.b+r.c*r.d)^2 := by ring
    rw [this, h1, h2, h3]; norm_num
  have e1 : r.d = (r.a*r.d-r.b*r.c)*r.a := by linear_combination (-r.d)*h1 + r.c*h3
  have e2 : r.b = -(r.a*r.d-r.b*r.c)*r.c := by linear_combination (-r.b)*h1 + r.a*h3
  have b2 := congrArg (·^2) e2
  have d2 := congrArg (·^2) e1
  beta_reduce at b2 d2
  refine ⟨?_, ?_, ?_⟩
  · linear_combination b2 + r.c^2*det + h1
  · linear_combination d2 + r.a^2*det + h1
  · linear_combination r.d*e2 - (r.a*r.d-r.b*r.c)*r.c*e1 - r.a*r.c*det

def Row.lin (r : Row) (h : r.Good) : E ≃ₗᵢ[ℝ] E where
  toFun x := pt (r.a*x 0+r.b*x 1) (r.c*x 0+r.d*x 1)
  invFun y := pt (r.a*y 0+r.c*y 1) (r.b*y 0+r.d*y 1)
  map_add' x y := ext2 (by simp; ring) (by simp; ring)
  map_smul' c x := ext2 (by simp; ring) (by simp; ring)
  left_inv x := ext2
    (by simp only [pt_zero, pt_one]; linear_combination (x 0)*h.1 + (x 1)*h.2.2)
    (by simp only [pt_zero, pt_one]; linear_combination (x 1)*h.2.1 + (x 0)*h.2.2)
  right_inv y := ext2
    (by simp only [pt_zero, pt_one]; linear_combination (y 0)*h.dual.1 + (y 1)*h.dual.2.2)
    (by simp only [pt_zero, pt_one]; linear_combination (y 1)*h.dual.2.1 + (y 0)*h.dual.2.2)
  norm_map' x := by
    change ‖pt (r.a*x 0+r.b*x 1) (r.c*x 0+r.d*x 1)‖ = ‖x‖
    rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
    congr 1
    simp only [Fin.sum_univ_two, pt_zero, pt_one, Real.norm_eq_abs, sq_abs]
    linear_combination (x 0)^2*h.1 + (x 1)^2*h.2.1 + 2*(x 0)*(x 1)*h.2.2

def Row.iso (r : Row) (h : r.Good) : E ≃ᵃⁱ[ℝ] E :=
  (r.lin h).toAffineIsometryEquiv.trans (AffineIsometryEquiv.constVAdd ℝ E (pt r.e r.f))

lemma Row.iso_apply (r : Row) (h : r.Good) (x : E) :
    r.iso h x = pt (r.a*x 0+r.b*x 1+r.e) (r.c*x 0+r.d*x 1+r.f) := by
  change pt r.e r.f + pt (r.a*x 0+r.b*x 1) (r.c*x 0+r.d*x 1) = _
  exact ext2 (by simp; ring) (by simp; ring)

lemma base_ind : AffineIndependent ℝ ![pt 0 0, pt 1 0, pt 0 1] := by
  rw [affineIndependent_iff_of_fintype]
  intro w h0 h1
  rw [Finset.weightedVSub_eq_linear_combination _ h0] at h1
  rw [Fin.sum_univ_three] at h0 h1
  have e1 : w 1 = 0 := by simpa using congrArg (fun v : E => v 0) h1
  have e2 : w 2 = 0 := by simpa using congrArg (fun v : E => v 1) h1
  intro i; fin_cases i
  · change w 0 = 0; linarith
  · exact e1
  · exact e2

/-- The triangle `Δ`. -/
def base : AffineBasis (Fin 3) ℝ E where
  toFun := ![pt 0 0, pt 1 0, pt 0 1]
  ind' := base_ind
  tot' := base_ind.affineSpan_eq_top_iff_card_eq_finrank_add_one.mpr (by simp)

lemma base_coord (t : Fin 3) (x : E) : base.coord t x = ![1 - x 0 - x 1, x 0, x 1] t := by
  have h1 := base.linear_combination_coord_eq_self x
  have h2 := base.sum_coord_apply_eq_one x
  rw [Fin.sum_univ_three] at h1 h2
  have b0 : base 0 = pt 0 0 := rfl
  have b1 : base 1 = pt 1 0 := rfl
  have b2 : base 2 = pt 0 1 := rfl
  rw [b0, b1, b2] at h1
  have e0 : base.coord 1 x = x 0 := by simpa using congrArg (fun v : E => v 0) h1
  have e1 : base.coord 2 x = x 1 := by simpa using congrArg (fun v : E => v 1) h1
  fin_cases t
  · change base.coord 0 x = 1 - x 0 - x 1; linarith
  · exact e0
  · exact e1

lemma coord_symm (r : Row) (h : r.Good) (t : Fin 3) (y : E) :
    base.coord t ((r.iso h).symm y) = r.co t (y 0) (y 1) := by
  obtain ⟨x, rfl⟩ := (r.iso h).surjective y
  rw [(r.iso h).symm_apply_apply, base_coord, r.iso_apply]
  have e0 : r.a*((r.a*x 0+r.b*x 1+r.e)-r.e)+r.c*((r.c*x 0+r.d*x 1+r.f)-r.f) = x 0 := by
    linear_combination (x 0)*h.1 + (x 1)*h.2.2
  have e1 : r.b*((r.a*x 0+r.b*x 1+r.e)-r.e)+r.d*((r.c*x 0+r.d*x 1+r.f)-r.f) = x 1 := by
    linear_combination (x 1)*h.2.1 + (x 0)*h.2.2
  simp only [Row.co, pt_zero, pt_one, e0, e1]

lemma mem_image (r : Row) (h : r.Good) (S : Set E) (y : E) :
    y ∈ r.iso h '' S ↔ (r.iso h).symm y ∈ S := by
  constructor
  · rintro ⟨x, hx, rfl⟩; rwa [(r.iso h).symm_apply_apply]
  · exact fun hy => ⟨_, hy, (r.iso h).apply_symm_apply y⟩

lemma mem_tri (r : Row) (h : r.Good) (y : E) :
    y ∈ r.iso h '' tri base ↔ ∀ t, 0 ≤ r.co t (y 0) (y 1) := by
  rw [mem_image, tri_coord]; simp only [← coord_symm r h]; rfl

lemma mem_int (r : Row) (h : r.Good) (y : E) :
    y ∈ r.iso h '' interior (tri base) ↔ ∀ t, 0 < r.co t (y 0) (y 1) := by
  rw [mem_image, int_coord]; simp only [← coord_symm r h]; rfl

lemma co_cont (r : Row) (t : Fin 3) : Continuous fun y : E => r.co t (y 0) (y 1) := by
  fin_cases t <;> simp [Row.co] <;> fun_prop

/-- The table `r` of isometries, the rule `π`, and for every side that is not glued a direction `w`
that leads out of the domain. -/
structure Plan {n : ℕ} (r : Fin n → Row) (π : Fin 3 → Fin n → Fin n)
    (w : Fin 3 → Fin n → ℝ × ℝ) : Prop where
  good : ∀ i, (r i).Good
  apart : ∀ i j, i ≠ j → ∀ p q, (∀ t, 0 < (r i).co t p q) → (∀ t, 0 < (r j).co t p q) → False
  invol : ∀ s i, π s (π s i) = i
  mirror : ∀ s i, π s i ≠ i → ∀ p q, (r (π s i)).co s p q = - (r i).co s p q ∧
    ((r i).co s p q = 0 → ∀ t, (r (π s i)).co t p q = (r i).co t p q)
  out : ∀ s i, π s i = i → ∀ p q, (r i).co s p q = 0 → (∀ t, 0 ≤ (r i).co t p q) →
    ∀ τ, 0 < τ → τ < 1/8 → ∀ j, (∀ t, 0 ≤ (r j).co t (p+τ*(w s i).1) (q+τ*(w s i).2)) → False

variable {n : ℕ} {r : Fin n → Row} {π : Fin 3 → Fin n → Fin n} {w : Fin 3 → Fin n → ℝ × ℝ}

/-- The two triangles at a glued side, without the outer sides. -/
def kite (r : Fin n → Row) (π : Fin 3 → Fin n → Fin n) (s : Fin 3) (i : Fin n) : Set E :=
  {y | ∀ t ≠ s, 0 < (r i).co t (y 0) (y 1) ∧ 0 < (r (π s i)).co t (y 0) (y 1)}

lemma kite_open (s : Fin 3) (i : Fin n) : IsOpen (kite r π s i) := by
  have : kite r π s i = ⋂ t : Fin 3, {y : E | t ≠ s → 0 < (r i).co t (y 0) (y 1) ∧
      0 < (r (π s i)).co t (y 0) (y 1)} := by ext y; simp [kite]
  rw [this]
  refine isOpen_iInter_of_finite fun t => ?_
  by_cases h : t = s
  · simp [h]
  · simp only [ne_eq, h, not_false_eq_true, forall_const]
    exact (isOpen_lt continuous_const (co_cont _ t)).and
      (isOpen_lt continuous_const (co_cont _ t))

variable (P : Plan r π w)
include P

lemma kite_sub {s : Fin 3} {i : Fin n} (h : π s i ≠ i) :
    kite r π s i ⊆ interior (⋃ j, (r j).iso (P.good j) '' tri base) := by
  refine interior_maximal (fun y hy => ?_) (kite_open s i)
  rcases le_or_gt 0 ((r i).co s (y 0) (y 1)) with c | c
  · refine mem_iUnion.mpr ⟨i, (mem_tri _ _ _).mpr fun t => ?_⟩
    by_cases e : t = s
    · rwa [e]
    · exact (hy t e).1.le
  · refine mem_iUnion.mpr ⟨π s i, (mem_tri _ _ _).mpr fun t => ?_⟩
    by_cases e : t = s
    · rw [e, (P.mirror s i h _ _).1]; linarith
    · exact (hy t e).2.le

lemma side_co {s : Fin 3} {i : Fin n} {x : E} (hx : x ∈ side base s) :
    (r i).co s ((r i).iso (P.good i) x 0) ((r i).iso (P.good i) x 1) = 0 ∧
    ∀ t, 0 ≤ (r i).co t ((r i).iso (P.good i) x 0) ((r i).iso (P.good i) x 1) := by
  simp only [← coord_symm _ (P.good i), (AffineIsometryEquiv.symm_apply_apply)]
  exact ⟨hx.2, by have := hx.1; rwa [tri_coord] at this⟩

lemma openSide_kite {s : Fin 3} {i : Fin n} (h : π s i ≠ i) :
    (r i).iso (P.good i) '' openSide base s ⊆ kite r π s i := by
  rintro _ ⟨x, hx, rfl⟩ t ts
  have z := (side_co P (i := i) (openSide_side hx)).1
  rw [(P.mirror s i h _ _).2 z t]
  have := hx.2 t ts
  rw [← (r i).iso (P.good i) |>.symm_apply_apply x, coord_symm] at this
  exact ⟨this, this⟩

/-- A plan gives a domain. -/
def Plan.drum : Drum base n where
  g i := (r i).iso (P.good i)
  π := π
  disj i j ij := by
    rw [image_int, image_int, disjoint_left]
    intro y h1 h2
    exact P.apart i j ij _ _ ((mem_int _ _ _).mp h1) ((mem_int _ _ _).mp h2)
  invol := P.invol
  glued s i h := by
    refine ⟨fun x hx => ?_, (openSide_kite P h).trans (kite_sub P h)⟩
    apply ((r (π s i)).iso (P.good _)).symm.injective
    rw [AffineIsometryEquiv.symm_apply_apply]
    refine base.ext_elem fun t => ?_
    rw [coord_symm, (P.mirror s i h _ _).2 (side_co P hx).1 t, ← coord_symm _ (P.good i),
      AffineIsometryEquiv.symm_apply_apply]
  free s i h := by
    rintro _ ⟨x, hx, rfl⟩
    rw [isOpen_interior.frontier_eq]
    constructor
    · have : x ∈ closure (interior (tri base)) := by rw [tri_closure]; exact hx.1
      refine closure_mono ?_ (image_closure_subset_closure_image
        ((r i).iso (P.good i)).continuous (mem_image_of_mem _ this))
      rw [← image_int]
      exact interior_mono (subset_iUnion (fun j => (r j).iso (P.good j) '' tri base) i)
    · intro k
      set y := (r i).iso (P.good i) x with hy
      have c : Tendsto (fun τ : ℝ => y + τ • pt (w s i).1 (w s i).2) (𝓝[>] 0) (𝓝 y) := by
        have : Continuous (fun τ : ℝ => y + τ • pt (w s i).1 (w s i).2) := by fun_prop
        have := this.tendsto 0
        rw [zero_smul, add_zero] at this
        exact this.mono_left nhdsWithin_le_nhds
      have ev := c.eventually (mem_interior_iff_mem_nhds.mp k)
      obtain ⟨τ, h1, h2⟩ := (ev.and (Ioo_mem_nhdsGT (show (0:ℝ) < 1/8 by norm_num))).exists
      obtain ⟨j, hj⟩ := mem_iUnion.mp h1
      have sc := side_co P (i := i) hx
      refine P.out s i h _ _ sc.1 sc.2 τ h2.1 h2.2 j ?_
      have := (mem_tri _ _ _).mp hj
      simpa using this

lemma mem_drum_tri {i : Fin n} {y : E} :
    y ∈ P.drum.g i '' tri base ↔ ∀ t, 0 ≤ (r i).co t (y 0) (y 1) := mem_tri _ _ _

/-- If every corner lies on a side that is not glued, the border consists of these sides, and the
domain is the union of the kites. -/
lemma parts (corner : ∀ i t, ∃ j s, π s j = j ∧
      P.drum.g i (base t) ∈ P.drum.g j '' side base s) {x : E}
    (hx : x ∈ ⋃ j, P.drum.g j '' tri base) :
    (∃ i, x ∈ P.drum.g i '' interior (tri base)) ∨
    (∃ s i, π s i ≠ i ∧ x ∈ kite r π s i) ∨
    (∃ s i, π s i = i ∧ x ∈ P.drum.g i '' side base s) := by
  by_cases hc : x ∈ corners P.drum
  · obtain ⟨i, t, rfl⟩ := mem_iUnion.mp hc
    obtain ⟨j, s, h, k⟩ := corner i t
    exact Or.inr (Or.inr ⟨s, j, h, k⟩)
  · obtain ⟨i, y, hy, rfl⟩ := mem_iUnion.mp hx
    by_cases hi : y ∈ interior (tri base)
    · exact Or.inl ⟨i, y, hi, rfl⟩
    · obtain ⟨s, hs⟩ := on_side P.drum hy hc hi
      by_cases h : π s i = i
      · exact Or.inr (Or.inr ⟨s, i, h, y, openSide_side hs, rfl⟩)
      · exact Or.inr (Or.inl ⟨s, i, h, openSide_kite P h ⟨y, hs, rfl⟩⟩)

theorem border (corner : ∀ i t, ∃ j s, π s j = j ∧
      P.drum.g i (base t) ∈ P.drum.g j '' side base s) :
    frontier P.drum.dom = ⋃ (s : Fin 3) (i : Fin n) (_ : π s i = i),
      P.drum.g i '' side base s := by
  apply Subset.antisymm
  · intro x hx
    have o := (dom_open P.drum).frontier_eq.subset hx
    have u : x ∈ ⋃ j, P.drum.g j '' tri base :=
      closure_minimal interior_subset (union_compact P.drum).isClosed o.1
    rcases parts P corner u with ⟨i, h⟩ | ⟨s, i, h, k⟩ | ⟨s, i, h, k⟩
    · exact absurd (int_dom P.drum i h) o.2
    · exact absurd (kite_sub P h k) o.2
    · simp only [mem_iUnion]; exact ⟨s, i, h, k⟩
  · intro x hx
    simp only [mem_iUnion] at hx
    obtain ⟨s, i, h, k⟩ := hx
    exact P.drum.free s i h k

omit P in
lemma co_affine (r : Row) (t : Fin 3) (p q p' q' α β : ℝ) (h : α + β = 1) :
    r.co t (α*p+β*p') (α*q+β*q') = α * r.co t p q + β * r.co t p' q' := by
  obtain rfl : β = 1 - α := by linarith
  fin_cases t <;> simp [Row.co] <;> ring

omit P in
lemma kite_convex (s : Fin 3) (i : Fin n) : Convex ℝ (kite r π s i) := by
  intro x hx y hy α β hα hβ h t ts
  have pos : ∀ {u v : ℝ}, 0 < u → 0 < v → 0 < α*u+β*v := fun {u v} hu hv => by
    rcases hα.eq_or_lt with e | e
    · have : β = 1 := by linarith
      rw [← e, this]; linarith
    · have := mul_pos e hu
      have := mul_nonneg hβ hv.le
      linarith
  have e0 : (α • x + β • y) 0 = α*x 0+β*y 0 := by simp
  have e1 : (α • x + β • y) 1 = α*x 1+β*y 1 := by simp
  rw [e0, e1, co_affine _ _ _ _ _ _ _ _ h, co_affine _ _ _ _ _ _ _ _ h]
  exact ⟨pos (hx t ts).1 (hy t ts).1, pos (hx t ts).2 (hy t ts).2⟩

/-- A chain of kites that contains all the glued sides and all triangles shows that the domain is
connected. -/
theorem connected (corner : ∀ i t, ∃ j s, π s j = j ∧
      P.drum.g i (base t) ∈ P.drum.g j '' side base s)
    (wide : ∀ s i, π s i ≠ i → ∀ p q, (∀ t, 0 < (r i).co t p q) → ∀ t ≠ s,
      0 < (r (π s i)).co t p q)
    {m : ℕ} (c : Fin (m+1) → Fin 3 × Fin n) (glue : ∀ k, π (c k).1 (c k).2 ≠ (c k).2)
    (all : ∀ s i, π s i ≠ i → ∃ k, c k = (s, i) ∨ c k = (s, π s i))
    (every : ∀ i : Fin n, ∃ s, π s i ≠ i)
    (chain : ∀ k : Fin m, ∃ i s s', (c k.castSucc = (s, i) ∨ c k.castSucc = (s, π s i)) ∧
      (c k.succ = (s', i) ∨ c k.succ = (s', π s' i))) :
    IsConnected P.drum.dom := by
  have swap : ∀ s i, kite r π s (π s i) = kite r π s i := by
    intro s i; ext y; simp only [kite, P.invol]
    exact forall₂_congr fun _ _ => and_comm
  have has : ∀ s i, π s i ≠ i → P.drum.g i '' interior (tri base) ⊆ kite r π s i := by
    intro s i h y hy t ts
    have := (mem_int _ _ _).mp hy
    exact ⟨this t, wide s i h _ _ this t ts⟩
  have has' : ∀ {k s i}, (c k = (s, i) ∨ c k = (s, π s i)) →
      π s i ≠ i ∧ kite r π (c k).1 (c k).2 = kite r π s i := by
    intro k s i h
    have g := glue k
    rcases h with h | h
    · rw [h] at g ⊢; exact ⟨g, rfl⟩
    · rw [h] at g ⊢
      refine ⟨fun e => g ?_, swap s i⟩
      change π s (π s i) = π s i
      rw [e, e]
  have eq : P.drum.dom = ⋃ k, kite r π (c k).1 (c k).2 := by
    apply Subset.antisymm
    · intro x hx
      have key : ∀ s i, π s i ≠ i → x ∈ kite r π s i → x ∈ ⋃ k, kite r π (c k).1 (c k).2 := by
        intro s i h k
        obtain ⟨j, hj⟩ := all s i h
        exact mem_iUnion.mpr ⟨j, by rw [(has' hj).2]; exact k⟩
      rcases parts P corner (interior_subset hx) with ⟨i, h⟩ | ⟨s, i, h, k⟩ | ⟨s, i, h, k⟩
      · obtain ⟨s, hs⟩ := every i
        exact key s i hs (has s i hs h)
      · exact key s i h k
      · exact absurd (P.drum.free s i h k) fun f =>
          (dom_open P.drum).inter_frontier_eq.subset ⟨hx, f⟩
    · exact iUnion_subset fun k => kite_sub P (glue k)
  have ne : ∀ i, (P.drum.g i '' interior (tri base)).Nonempty := fun i =>
    (show (interior (tri base)).Nonempty from ⟨_, base.centroid_mem_interior_convexHull⟩).image _
  have pre : ∀ k : ℕ, ∀ hk : k < m+1,
      IsPreconnected (⋃ j : {j : Fin (m+1) // j.val ≤ k}, kite r π (c j).1 (c j).2) := by
    intro k
    induction k with
    | zero =>
      intro hk
      have : (⋃ j : {j : Fin (m+1) // j.val ≤ 0}, kite r π (c j).1 (c j).2) =
          kite r π (c 0).1 (c 0).2 := by
        ext x; simp only [mem_iUnion, Subtype.exists]
        constructor
        · rintro ⟨j, hj, h⟩
          obtain rfl : j = 0 := Fin.ext (Nat.le_zero.mp hj)
          exact h
        · exact fun h => ⟨0, le_rfl, h⟩
      rw [this]; exact (kite_convex _ _).isPreconnected
    | succ k ih =>
      intro hk
      have : (⋃ j : {j : Fin (m+1) // j.val ≤ k+1}, kite r π (c j).1 (c j).2) =
          (⋃ j : {j : Fin (m+1) // j.val ≤ k}, kite r π (c j).1 (c j).2) ∪
            kite r π (c ⟨k+1, hk⟩).1 (c ⟨k+1, hk⟩).2 := by
        ext x; simp only [mem_iUnion, Subtype.exists, mem_union]
        constructor
        · rintro ⟨j, hj, h⟩
          rcases Nat.le_succ_iff.mp hj with h' | h'
          · exact Or.inl ⟨j, h', h⟩
          · obtain rfl : j = ⟨k+1, hk⟩ := Fin.ext h'
            exact Or.inr h
        · rintro (⟨j, hj, h⟩ | h)
          · exact ⟨j, Nat.le_succ_of_le hj, h⟩
          · exact ⟨_, le_rfl, h⟩
      rw [this]
      obtain ⟨i, s, s', h1, h2⟩ := chain ⟨k, by omega⟩
      obtain ⟨x, hx⟩ := ne i
      refine (ih (by omega)).union x ?_ ?_ (kite_convex _ _).isPreconnected
      · refine mem_iUnion.mpr ⟨⟨(⟨k, by omega⟩ : Fin m).castSucc, le_refl k⟩, ?_⟩
        rw [(has' h1).2]; exact has s i (has' h1).1 hx
      · have := (has' h2).2
        change kite r π (c ⟨k+1, hk⟩).1 (c ⟨k+1, hk⟩).2 = _ at this
        rw [this]; exact has s' i (has' h2).1 hx
  refine ⟨?_, ?_⟩
  · obtain ⟨x, hx⟩ := ne (c 0).2
    exact ⟨x, int_dom P.drum _ hx⟩
  · have := pre m (Nat.lt_succ_self m)
    rw [eq]
    convert this using 1
    ext x; simp only [mem_iUnion, Subtype.exists]
    exact ⟨fun ⟨j, h⟩ => ⟨j, Nat.lt_succ_iff.mp j.2, h⟩, fun ⟨j, _, h⟩ => ⟨j, h⟩⟩

end Arche.Lessons.GeoPlane.Plans
