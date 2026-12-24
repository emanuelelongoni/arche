import Arche.Lessons.GeoPlane.Plans

/-! The two domains of geo.drums.false-hear.witness. Each is made of seven triangles, is
connected, and is bounded by a simple closed polygon. The numbers `0,…,6` stand for `1,…,7`. -/

noncomputable section
namespace Arche.Lessons.GeoPlane.SevenTriangles
open Set Shared Gluing Plans

/-- `Ω` is bounded by the simple closed polygon with the corners `q 0, …, q (m-1)`: two different
sides have no common point, except that neighbours share their common corner. -/
def BoundedByPolygon (Ω : Set E) : Prop :=
  ∃ (m : ℕ) (_ : 2 < m) (q : ZMod m → E), Function.Injective q ∧
    (∀ k l, k ≠ l → ∀ x ∈ segment ℝ (q k) (q (k+1)), x ∈ segment ℝ (q l) (q (l+1)) →
      (l = k+1 ∧ x = q l) ∨ (k = l+1 ∧ x = q k)) ∧
    frontier Ω = ⋃ k, segment ℝ (q k) (q (k+1))

lemma mem_seg {p q p' q' : ℝ} {x : E} (h : x ∈ segment ℝ (pt p q) (pt p' q')) :
    ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧ x 0 = p + t*(p'-p) ∧ x 1 = q + t*(q'-q) := by
  rw [segment_eq_image'] at h
  obtain ⟨t, ht, rfl⟩ := h
  exact ⟨t, ht.1, ht.2, by simp, by simp⟩

/-- The ends of the side opposite to the corner `s`. -/
def ends : Fin 3 → Fin 3 × Fin 3 := ![(1, 2), (0, 2), (0, 1)]

lemma side_eq (s : Fin 3) : side base s = segment ℝ (base (ends s).1) (base (ends s).2) := by
  have b0 : base 0 = pt 0 0 := rfl
  have b1 : base 1 = pt 1 0 := rfl
  have b2 : base 2 = pt 0 1 := rfl
  ext x
  constructor
  · rintro ⟨h, z⟩
    rw [tri_coord] at h
    have a0 := h 0
    have a1 := h 1
    have a2 := h 2
    rw [base_coord] at a0 a1 a2 z
    rw [segment_eq_image']
    fin_cases s <;> simp at a0 a1 a2 z
    · exact ⟨x 1, ⟨a2, by linarith⟩, ext2 (by simp [ends, b1, b2]; linarith) (by simp [ends, b1, b2])⟩
    · exact ⟨x 1, ⟨a2, by linarith⟩, ext2 (by simp [ends, b0, b2]; linarith) (by simp [ends, b0, b2])⟩
    · exact ⟨x 0, ⟨a1, by linarith⟩, ext2 (by simp [ends, b0, b1]) (by simp [ends, b0, b1]; linarith)⟩
  · intro h
    have h' : ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧ x = base (ends s).1 + t • (base (ends s).2 - base (ends s).1) := by
      rw [segment_eq_image'] at h
      obtain ⟨t, ht, rfl⟩ := h
      exact ⟨t, ht.1, ht.2, rfl⟩
    obtain ⟨t, h0, h1, rfl⟩ := h'
    refine ⟨?_, ?_⟩
    · rw [tri_coord]; intro r
      rw [base_coord]
      fin_cases s <;> fin_cases r <;> simp [ends, b0, b1, b2] <;> linarith
    · rw [base_coord]
      fin_cases s <;> simp [ends, b0, b1, b2]

/-- The corners of the triangle in the row `r`. -/
def vert (r : Row) (t : Fin 3) : E :=
  ![pt r.e r.f, pt (r.a+r.e) (r.c+r.f), pt (r.b+r.e) (r.d+r.f)] t

lemma iso_vert (r : Row) (h : r.Good) (t : Fin 3) : r.iso h (base t) = vert r t := by
  rw [r.iso_apply]
  fin_cases t
  · change pt (r.a*(0:ℝ)+r.b*(0:ℝ)+r.e) (r.c*(0:ℝ)+r.d*(0:ℝ)+r.f) = pt _ _; simp
  · change pt (r.a*(1:ℝ)+r.b*(0:ℝ)+r.e) (r.c*(1:ℝ)+r.d*(0:ℝ)+r.f) = pt _ _; simp
  · change pt (r.a*(0:ℝ)+r.b*(1:ℝ)+r.e) (r.c*(0:ℝ)+r.d*(1:ℝ)+r.f) = pt _ _; simp

lemma image_side (r : Row) (h : r.Good) (s : Fin 3) :
    r.iso h '' side base s = segment ℝ (vert r (ends s).1) (vert r (ends s).2) := by
  rw [side_eq, ← iso_vert r h, ← iso_vert r h]
  exact image_segment ℝ (r.iso h).toAffineEquiv.toAffineMap _ _

lemma mem_side (r : Row) (h : r.Good) (s : Fin 3) (y : E) :
    y ∈ r.iso h '' side base s ↔ (∀ t, 0 ≤ r.co t (y 0) (y 1)) ∧ r.co s (y 0) (y 1) = 0 := by
  rw [Plans.mem_image, ← coord_symm r h, ← mem_tri r h, Plans.mem_image]; rfl

/-- The successor in the cyclic order. -/
def nxt : Fin 9 → Fin 9 := ![1, 2, 3, 4, 5, 6, 7, 8, 0]
lemma nxt_eq : ∀ k : ZMod 9, k + 1 = nxt k :=
  fun k => (by decide : ∀ k : Fin 9, k + 1 = nxt k) k

def rD : Fin 7 → Row := ![⟨1, 0, 0, 1, 0, 0⟩, ⟨0, 1, -1, 0, -1, 1⟩, ⟨-1, 0, 0, 1, 0, 0⟩, ⟨1, 0, 0, -1, 0, 0⟩, ⟨0, -1, 1, 0, -1, 1⟩, ⟨1, 0, 0, 1, -2, 0⟩, ⟨0, -1, -1, 0, -1, 1⟩]
def πD : Fin 3 → Fin 7 → Fin 7 := ![![0, 2, 1, 3, 4, 6, 5], ![2, 1, 0, 3, 6, 5, 4], ![3, 6, 2, 0, 4, 5, 1]]
def wD : Fin 3 → Fin 7 → ℝ × ℝ := ![![(0, 1), (0, 0), (0, 0), (0, -1), (-1, 0), (0, 0), (0, 0)], ![(0, 0), (1, 1), (0, 0), (-1, -1), (0, 0), (-1, 0), (0, 0)], ![(0, 0), (0, 0), (-1, -1), (0, 0), (1, 1), (0, -1), (0, 0)]]

lemma planD : Plan rD πD wD where
  good i := by fin_cases i <;> simp [Row.Good, rD]
  invol := by decide
  apart i j ij p q h1 h2 := by
    rw [Fin.forall_fin_succ, Fin.forall_fin_succ, Fin.forall_fin_one] at h1 h2
    obtain ⟨a0, a1, a2⟩ := h1
    obtain ⟨b0, b1, b2⟩ := h2
    fin_cases i <;> fin_cases j <;>
      first
      | exact absurd rfl ij
      | (simp [Row.co, rD] at a0 a1 a2 b0 b1 b2; linarith)
  mirror s i h p q := by
    fin_cases s <;> fin_cases i <;>
      first
      | exact absurd (by decide) h
      | (refine ⟨by simp [Row.co, rD, πD]; try ring, fun z t => ?_⟩
         simp [Row.co, rD] at z
         fin_cases t <;> simp [Row.co, rD, πD] <;> linarith)
  out s i h p q z a τ h0 h1 j c := by
    rw [Fin.forall_fin_succ, Fin.forall_fin_succ, Fin.forall_fin_one] at a c
    obtain ⟨a0, a1, a2⟩ := a
    obtain ⟨c0, c1, c2⟩ := c
    fin_cases s <;> fin_cases i <;>
      first
      | exact absurd h (by decide)
      | (simp [Row.co, rD] at z a0 a1 a2
         fin_cases j <;> simp [Row.co, rD, wD] at c0 c1 c2 <;> linarith)
def rD' : Fin 7 → Row := ![⟨1, 0, 0, 1, 0, 0⟩, ⟨0, -1, 1, 0, 1, 1⟩, ⟨0, -1, -1, 0, 1, 1⟩, ⟨0, 1, -1, 0, 1, 1⟩, ⟨0, 1, 1, 0, -1, -1⟩, ⟨1, 0, 0, -1, 0, 0⟩, ⟨-1, 0, 0, -1, 0, 0⟩]
def πD' : Fin 3 → Fin 7 → Fin 7 := ![![2, 1, 0, 3, 6, 5, 4], ![0, 2, 1, 3, 4, 6, 5], ![5, 1, 3, 2, 4, 0, 6]]
def wD' : Fin 3 → Fin 7 → ℝ × ℝ := ![![(0, 0), (-1, 0), (0, 0), (0, -1), (0, 0), (0, -1), (0, 0)], ![(-1, 1), (0, 0), (0, 0), (1, 1), (0, -1), (0, 0), (0, 0)], ![(0, 0), (1, 1), (0, 0), (0, 0), (-1, 0), (0, 0), (-1, 1)]]

lemma planD' : Plan rD' πD' wD' where
  good i := by fin_cases i <;> simp [Row.Good, rD']
  invol := by decide
  apart i j ij p q h1 h2 := by
    rw [Fin.forall_fin_succ, Fin.forall_fin_succ, Fin.forall_fin_one] at h1 h2
    obtain ⟨a0, a1, a2⟩ := h1
    obtain ⟨b0, b1, b2⟩ := h2
    fin_cases i <;> fin_cases j <;>
      first
      | exact absurd rfl ij
      | (simp [Row.co, rD'] at a0 a1 a2 b0 b1 b2; linarith)
  mirror s i h p q := by
    fin_cases s <;> fin_cases i <;>
      first
      | exact absurd (by decide) h
      | (refine ⟨by simp [Row.co, rD', πD']; try ring, fun z t => ?_⟩
         simp [Row.co, rD'] at z
         fin_cases t <;> simp [Row.co, rD', πD'] <;> linarith)
  out s i h p q z a τ h0 h1 j c := by
    rw [Fin.forall_fin_succ, Fin.forall_fin_succ, Fin.forall_fin_one] at a c
    obtain ⟨a0, a1, a2⟩ := a
    obtain ⟨c0, c1, c2⟩ := c
    fin_cases s <;> fin_cases i <;>
      first
      | exact absurd h (by decide)
      | (simp [Row.co, rD'] at z a0 a1 a2
         fin_cases j <;> simp [Row.co, rD', wD'] at c0 c1 c2 <;> linarith)

/-- The corners of the polygon. -/
def qD : Fin 9 → E := ![pt (1) (0), pt (0) (1), pt (-1) (1), pt (-1) (2), pt (-2) (1), pt (-2) (0), pt (-1) (0), pt (0) (0), pt (0) (-1)]

lemma cornerD (i : Fin 7) (t : Fin 3) : ∃ j s, πD s j = j ∧
    planD.drum.g i (base t) ∈ planD.drum.g j '' side base s := by
  refine ⟨(![![2, 0, 0], ![1, 2, 0], ![2, 2, 0], ![2, 0, 3], ![1, 4, 4], ![5, 2, 4], ![1, 2, 4]] : Fin 7 → Fin 3 → Fin 7) i t,
    (![![2, 0, 0], ![1, 2, 0], ![2, 2, 0], ![2, 0, 0], ![1, 0, 0], ![1, 2, 0], ![1, 2, 0]] : Fin 7 → Fin 3 → Fin 3) i t, ?_, ?_⟩
  · revert i t; decide
  · refine (mem_side _ (planD.good _) _ _).mpr ?_
    rw [show planD.drum.g i (base t) = vert (rD i) t from iso_vert _ _ _]
    fin_cases i <;> fin_cases t <;> refine ⟨fun u => ?_, ?_⟩ <;> try fin_cases u
    all_goals norm_num [Row.co, rD, vert]

lemma connectedD : IsConnected planD.drum.dom := by
  refine connected planD cornerD ?_ (m := 5) ![(2, 0), (1, 0), (0, 1), (2, 1), (1, 4), (0, 5)] (by decide) (by decide)
    (by decide) (by decide)
  intro s i h p q a t ts
  rw [Fin.forall_fin_succ, Fin.forall_fin_succ, Fin.forall_fin_one] at a
  obtain ⟨a0, a1, a2⟩ := a
  fin_cases s <;> fin_cases i <;>
    first
    | exact absurd (by decide) h
    | (simp [Row.co, rD] at a0 a1 a2
       fin_cases t <;>
         first
         | exact absurd rfl ts
         | (simp [Row.co, rD, πD]; linarith))

lemma frontierD : frontier planD.drum.dom = ⋃ k, segment ℝ (qD k) (qD (nxt k)) := by
  rw [border planD cornerD]
  have im : ∀ s i, planD.drum.g i '' side base s =
      segment ℝ (vert (rD i) (ends s).1) (vert (rD i) (ends s).2) :=
    fun s i => image_side _ _ _
  apply Subset.antisymm
  · refine iUnion_subset fun s => iUnion_subset fun i => iUnion_subset fun h => ?_
    rw [im]
    refine Subset.trans ?_ (subset_iUnion _
      ((![![0, 0, 0, 8, 3, 0, 0], ![0, 1, 0, 7, 0, 4, 0], ![0, 0, 6, 0, 2, 5, 0]] : Fin 3 → Fin 7 → Fin 9) s i))
    fin_cases s <;> fin_cases i <;>
      first
      | exact absurd h (by decide)
      | (norm_num [qD, nxt, rD, vert, ends]; done)
      | (rw [segment_symm]; norm_num [qD, nxt, rD, vert, ends]; done)
  · refine iUnion_subset fun k => ?_
    have t : ∀ s i, πD s i = i → segment ℝ (vert (rD i) (ends s).1) (vert (rD i) (ends s).2) ⊆
        ⋃ (s : Fin 3) (i : Fin 7) (_ : πD s i = i), planD.drum.g i '' side base s := by
      intro s i h
      rw [← im]
      exact subset_iUnion_of_subset s (subset_iUnion_of_subset i (subset_iUnion_of_subset h
        subset_rfl))
    refine Subset.trans ?_ (t ((![0, 1, 2, 0, 1, 2, 2, 1, 0] : Fin 9 → Fin 3) k)
      ((![0, 1, 4, 4, 5, 5, 2, 3, 3] : Fin 9 → Fin 7) k) (by revert k; decide))
    fin_cases k <;>
      first
      | (norm_num [qD, nxt, rD, vert, ends]; done)
      | (rw [segment_symm]; norm_num [qD, nxt, rD, vert, ends]; done)

theorem polygonD : BoundedByPolygon planD.drum.dom := by
  refine ⟨9, by norm_num, qD, ?_, ?_, ?_⟩
  · intro k l h
    have h0 := congrArg (fun v : E => v 0) h
    have h1 := congrArg (fun v : E => v 1) h
    change Fin 9 at k l
    fin_cases k <;> fin_cases l <;> first | rfl | (exfalso; simp [qD] at h0 h1; done) |
      (exfalso; simp [qD] at h0 h1; linarith)
  · intro k l kl x hx hy
    rw [nxt_eq] at hx hy ⊢
    rw [nxt_eq]
    change Fin 9 at k l
    fin_cases k <;> fin_cases l <;>
      first
      | exact absurd rfl kl
      | (obtain ⟨t, t0, t1, a, b⟩ := mem_seg hx
         obtain ⟨u, u0, u1, c, d⟩ := mem_seg hy
         norm_num at a b c d
         first
         | (exfalso; linarith)
         | exact Or.inl ⟨rfl, ext2 (by simp [qD]; linarith) (by simp [qD]; linarith)⟩
         | exact Or.inr ⟨rfl, ext2 (by simp [qD]; linarith) (by simp [qD]; linarith)⟩)
  · rw [frontierD]
    exact iUnion_congr fun k => congrArg (fun j => segment ℝ (qD k) (qD j)) (nxt_eq k).symm

/-- The corners of the polygon. -/
def qD' : Fin 9 → E := ![pt (1) (0), pt (2) (1), pt (1) (1), pt (1) (2), pt (0) (1), pt (0) (0), pt (-1) (0), pt (-1) (-1), pt (0) (-1)]

lemma cornerD' (i : Fin 7) (t : Fin 3) : ∃ j s, πD' s j = j ∧
    planD'.drum.g i (base t) ∈ planD'.drum.g j '' side base s := by
  refine ⟨(![![0, 3, 0], ![1, 1, 0], ![1, 3, 0], ![1, 3, 3], ![4, 4, 4], ![0, 3, 4], ![0, 4, 4]] : Fin 7 → Fin 3 → Fin 7) i t,
    (![![1, 0, 1], ![2, 0, 1], ![2, 0, 1], ![2, 0, 0], ![1, 2, 1], ![1, 0, 1], ![1, 2, 1]] : Fin 7 → Fin 3 → Fin 3) i t, ?_, ?_⟩
  · revert i t; decide
  · refine (mem_side _ (planD'.good _) _ _).mpr ?_
    rw [show planD'.drum.g i (base t) = vert (rD' i) t from iso_vert _ _ _]
    fin_cases i <;> fin_cases t <;> refine ⟨fun u => ?_, ?_⟩ <;> try fin_cases u
    all_goals norm_num [Row.co, rD', vert]

lemma connectedD' : IsConnected planD'.drum.dom := by
  refine connected planD' cornerD' ?_ (m := 5) ![(2, 2), (1, 1), (0, 0), (2, 0), (1, 5), (0, 4)] (by decide) (by decide)
    (by decide) (by decide)
  intro s i h p q a t ts
  rw [Fin.forall_fin_succ, Fin.forall_fin_succ, Fin.forall_fin_one] at a
  obtain ⟨a0, a1, a2⟩ := a
  fin_cases s <;> fin_cases i <;>
    first
    | exact absurd (by decide) h
    | (simp [Row.co, rD'] at a0 a1 a2
       fin_cases t <;>
         first
         | exact absurd rfl ts
         | (simp [Row.co, rD', πD']; linarith))

lemma frontierD' : frontier planD'.drum.dom = ⋃ k, segment ℝ (qD' k) (qD' (nxt k)) := by
  rw [border planD' cornerD']
  have im : ∀ s i, planD'.drum.g i '' side base s =
      segment ℝ (vert (rD' i) (ends s).1) (vert (rD' i) (ends s).2) :=
    fun s i => image_side _ _ _
  apply Subset.antisymm
  · refine iUnion_subset fun s => iUnion_subset fun i => iUnion_subset fun h => ?_
    rw [im]
    refine Subset.trans ?_ (subset_iUnion _
      ((![![0, 3, 0, 0, 0, 8, 0], ![4, 0, 0, 1, 7, 0, 0], ![0, 2, 0, 0, 6, 0, 5]] : Fin 3 → Fin 7 → Fin 9) s i))
    fin_cases s <;> fin_cases i <;>
      first
      | exact absurd h (by decide)
      | (norm_num [qD', nxt, rD', vert, ends]; done)
      | (rw [segment_symm]; norm_num [qD', nxt, rD', vert, ends]; done)
  · refine iUnion_subset fun k => ?_
    have t : ∀ s i, πD' s i = i → segment ℝ (vert (rD' i) (ends s).1) (vert (rD' i) (ends s).2) ⊆
        ⋃ (s : Fin 3) (i : Fin 7) (_ : πD' s i = i), planD'.drum.g i '' side base s := by
      intro s i h
      rw [← im]
      exact subset_iUnion_of_subset s (subset_iUnion_of_subset i (subset_iUnion_of_subset h
        subset_rfl))
    refine Subset.trans ?_ (t ((![0, 1, 2, 0, 1, 2, 2, 1, 0] : Fin 9 → Fin 3) k)
      ((![3, 3, 1, 1, 0, 6, 4, 4, 5] : Fin 9 → Fin 7) k) (by revert k; decide))
    fin_cases k <;>
      first
      | (norm_num [qD', nxt, rD', vert, ends]; done)
      | (rw [segment_symm]; norm_num [qD', nxt, rD', vert, ends]; done)

theorem polygonD' : BoundedByPolygon planD'.drum.dom := by
  refine ⟨9, by norm_num, qD', ?_, ?_, ?_⟩
  · intro k l h
    have h0 := congrArg (fun v : E => v 0) h
    have h1 := congrArg (fun v : E => v 1) h
    change Fin 9 at k l
    fin_cases k <;> fin_cases l <;> first | rfl | (exfalso; simp [qD'] at h0 h1; done) |
      (exfalso; simp [qD'] at h0 h1; linarith)
  · intro k l kl x hx hy
    rw [nxt_eq] at hx hy ⊢
    rw [nxt_eq]
    change Fin 9 at k l
    fin_cases k <;> fin_cases l <;>
      first
      | exact absurd rfl kl
      | (obtain ⟨t, t0, t1, a, b⟩ := mem_seg hx
         obtain ⟨u, u0, u1, c, d⟩ := mem_seg hy
         norm_num at a b c d
         first
         | (exfalso; linarith)
         | exact Or.inl ⟨rfl, ext2 (by simp [qD']; linarith) (by simp [qD']; linarith)⟩
         | exact Or.inr ⟨rfl, ext2 (by simp [qD']; linarith) (by simp [qD']; linarith)⟩)
  · rw [frontierD']
    exact iUnion_congr fun k => congrArg (fun j => segment ℝ (qD' k) (qD' j)) (nxt_eq k).symm

end Arche.Lessons.GeoPlane.SevenTriangles
