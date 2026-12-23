import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Prod
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic

/-! Triangulations of a convex polygon by diagonals, for `Objects.lean` and `Ears.lean`. -/

namespace Arche.Lessons.LatticePaths.Shared
open Finset
open scoped Classical

/-! ### Definitions -/

/-- Two chords of a convex polygon, given by their end points `a < b` in the order of the
boundary, cross if exactly one end point of the second lies strictly between those of the first
and the other one lies strictly outside. -/
def Cross (c d : ℕ × ℕ) : Prop :=
  (c.1 < d.1 ∧ d.1 < c.2 ∧ c.2 < d.2) ∨ (d.1 < c.1 ∧ c.1 < d.2 ∧ d.2 < c.2)

/-- The sides of the polygon with the vertices `0,…,m-1`. -/
def sides (m : ℕ) : Finset (ℕ × ℕ) :=
  {c ∈ range m ×ˢ range m | c.1 < c.2 ∧ (c.2 = c.1+1 ∨ (c.1 = 0 ∧ c.2 = m-1))}

/-- The diagonals of the polygon with the vertices `0,…,m-1`. -/
def diagonals (m : ℕ) : Finset (ℕ × ℕ) :=
  {c ∈ range m ×ˢ range m | c.1 < c.2 ∧ ¬ (c.2 = c.1+1 ∨ (c.1 = 0 ∧ c.2 = m-1))}

/-- A set of diagonals divides the polygon into triangles: the diagonals do not cross, and no
further diagonal can be added without a crossing. -/
structure IsTriangulation (m : ℕ) (T : Finset (ℕ × ℕ)) : Prop where
  sub : T ⊆ diagonals m
  apart : ∀ c ∈ T, ∀ d ∈ T, ¬ Cross c d
  maximal : ∀ c ∈ diagonals m, (∀ d ∈ T, ¬ Cross c d) → c ∈ T

/-- The triangulations of the polygon with `m` vertices. -/
noncomputable def triangulations (m : ℕ) : Finset (Finset (ℕ × ℕ)) :=
  {T ∈ (diagonals m).powerset | IsTriangulation m T}

/-! ### Triangulations with the sides, of the polygon with the vertices `p,…,q` -/

/-- All sides and diagonals of the polygon with the vertices `p,…,q`. -/
def chords (p q : ℕ) : Finset (ℕ × ℕ) := {c ∈ Icc p q ×ˢ Icc p q | c.1 < c.2}

lemma mem_chords {p q a b : ℕ} : (a, b) ∈ chords p q ↔ p ≤ a ∧ a < b ∧ b ≤ q := by
  simp only [chords, mem_filter, mem_product, mem_Icc]; omega

/-- A triangulation together with all sides. -/
structure Full (p q : ℕ) (M : Finset (ℕ × ℕ)) : Prop where
  sub : M ⊆ chords p q
  apart : ∀ c ∈ M, ∀ d ∈ M, ¬ Cross c d
  maximal : ∀ c ∈ chords p q, (∀ d ∈ M, ¬ Cross c d) → c ∈ M

noncomputable def fulls (p q : ℕ) : Finset (Finset (ℕ × ℕ)) := {M ∈ (chords p q).powerset | Full p q M}

lemma mem_fulls {p q : ℕ} {M : Finset (ℕ × ℕ)} : M ∈ fulls p q ↔ Full p q M := by
  rw [fulls, mem_filter, mem_powerset]
  exact ⟨fun h => h.2, fun h => ⟨h.sub, h⟩⟩

lemma mem_triangulations {m : ℕ} {T : Finset (ℕ × ℕ)} :
    T ∈ triangulations m ↔ IsTriangulation m T := by
  rw [triangulations, mem_filter, mem_powerset]
  exact ⟨fun h => h.2, fun h => ⟨h.sub, h⟩⟩

lemma mem_sides {m a b : ℕ} :
    (a, b) ∈ sides m ↔ a < b ∧ b < m ∧ (b = a+1 ∨ (a = 0 ∧ b = m-1)) := by
  simp only [sides, mem_filter, mem_product, mem_range]; omega

lemma mem_diagonals {m a b : ℕ} :
    (a, b) ∈ diagonals m ↔ a < b ∧ b < m ∧ ¬ (b = a+1 ∨ (a = 0 ∧ b = m-1)) := by
  simp only [diagonals, mem_filter, mem_product, mem_range]; omega

/-- A side crosses nothing. -/
lemma side_apart {m : ℕ} {c d : ℕ × ℕ} (hc : c ∈ sides m) (hd : d ∈ sides m ∨ d ∈ diagonals m) :
    ¬ Cross c d ∧ ¬ Cross d c := by
  obtain ⟨a, b⟩ := c
  obtain ⟨a', b'⟩ := d
  rw [mem_sides] at hc
  rw [mem_sides, mem_diagonals] at hd
  simp only [Cross]
  omega

/-- Adding the sides is a bijection of the triangulations of the polygon to the full ones. -/
theorem with_sides (m : ℕ) (P : Finset (ℕ × ℕ) → Prop) [DecidablePred P] :
    #{T ∈ triangulations m | P (T ∪ sides m)} = #{M ∈ fulls 0 (m-1) | P M} := by
  have split (c : ℕ × ℕ) : c ∈ chords 0 (m-1) ↔ c ∈ diagonals m ∨ c ∈ sides m := by
    obtain ⟨a, b⟩ := c
    rw [mem_chords, mem_diagonals, mem_sides]; omega
  have disj (c : ℕ × ℕ) : c ∈ diagonals m → c ∉ sides m := by
    obtain ⟨a, b⟩ := c
    rw [mem_diagonals, mem_sides]; omega
  have back {M : Finset (ℕ × ℕ)} (h : Full 0 (m-1) M) : M ∩ diagonals m ∪ sides m = M := by
    ext c
    rw [mem_union, mem_inter]
    constructor
    · rintro (h' | h')
      · exact h'.1
      · exact h.maximal c ((split c).mpr (.inr h')) fun d hd =>
          (side_apart h' ((split d).mp (h.sub hd)).symm).1
    · exact fun h' => ((split c).mp (h.sub h')).imp (fun x => ⟨h', x⟩) id
  refine card_bij' (fun T _ => T ∪ sides m) (fun M _ => M ∩ diagonals m) ?_ ?_ ?_ ?_
  · intro T hT
    rw [mem_filter, mem_triangulations] at hT
    rw [mem_filter, mem_fulls]
    obtain ⟨h, p⟩ := hT
    refine ⟨⟨fun c hc => ?_, fun c hc d hd => ?_, fun c hc a => ?_⟩, p⟩
    · exact (split c).mpr ((mem_union.mp hc).imp (fun x => h.sub x) id)
    · rcases mem_union.mp hc with hc | hc <;> rcases mem_union.mp hd with hd | hd
      · exact h.apart c hc d hd
      · exact (side_apart hd (.inr (h.sub hc))).2
      · exact (side_apart hc (.inr (h.sub hd))).1
      · exact (side_apart hc (.inl hd)).1
    · rcases (split c).mp hc with hc | hc
      · exact mem_union_left _ (h.maximal c hc fun d hd => a d (mem_union_left _ hd))
      · exact mem_union_right _ hc
  · intro M hM
    rw [mem_filter, mem_fulls] at hM
    rw [mem_filter, mem_triangulations, back hM.1]
    refine ⟨⟨inter_subset_right, fun c hc d hd => hM.1.apart c (mem_inter.mp hc).1 d
      (mem_inter.mp hd).1, fun c hc a => mem_inter.mpr ⟨?_, hc⟩⟩, hM.2⟩
    refine hM.1.maximal c ((split c).mpr (.inl hc)) fun d hd => ?_
    rcases (split d).mp (hM.1.sub hd) with h | h
    · exact a d (mem_inter.mpr ⟨hd, h⟩)
    · exact (side_apart h (.inr hc)).2
  · intro T hT
    have h := (mem_triangulations.mp (mem_filter.mp hT).1).sub
    ext c
    rw [mem_inter, mem_union]
    constructor
    · rintro ⟨h' | h', d⟩
      · exact h'
      · exact absurd h' (disj c d)
    · exact fun h' => ⟨.inl h', h h'⟩
  · intro M hM
    exact back (mem_fulls.mp (mem_filter.mp hM).1)

/-! ### The triangle at the side `pq` -/

variable {p q r : ℕ} {M A B : Finset (ℕ × ℕ)}

lemma Full.bound (h : Full p q M) {a b : ℕ} (m : (a, b) ∈ M) : p ≤ a ∧ a < b ∧ b ≤ q :=
  mem_chords.mp (h.sub m)

lemma Full.side (h : Full p q M) {i : ℕ} (hi : p ≤ i) (hi' : i < q) : (i, i+1) ∈ M :=
  h.maximal _ (mem_chords.mpr (by omega)) fun d hd => by
    have := h.bound (a := d.1) (b := d.2) hd
    simp only [Cross]; omega

lemma Full.base (h : Full p q M) (hpq : p < q) : (p, q) ∈ M :=
  h.maximal _ (mem_chords.mpr (by omega)) fun d hd => by
    have := h.bound (a := d.1) (b := d.2) hd
    simp only [Cross]; omega

/-- The side `pq` belongs to a triangle. Its third vertex is the last neighbour of `p` before
`q`. -/
lemma Full.exists_apex (h : Full p q M) (hpq : p+1 < q) :
    ∃ r, p < r ∧ r < q ∧ (p, r) ∈ M ∧ (r, q) ∈ M := by
  let N := {r ∈ Ioo p q | (p, r) ∈ M}
  have ne : N.Nonempty :=
    ⟨p+1, mem_filter.mpr ⟨mem_Ioo.mpr (by omega), h.side le_rfl (by omega)⟩⟩
  obtain ⟨r, hr, last⟩ := exists_max_image N id ne
  rw [mem_filter, mem_Ioo] at hr
  refine ⟨r, hr.1.1, hr.1.2, hr.2, h.maximal _ (mem_chords.mpr (by omega)) ?_⟩
  rintro ⟨i, j⟩ hd c
  have b := h.bound hd
  have apart := h.apart _ hr.2 _ hd
  simp only [Cross] at c apart
  have e : i = p := by omega
  subst e
  have := last j (mem_filter.mpr ⟨mem_Ioo.mpr (by omega), hd⟩)
  simp only [id] at this
  omega

/-- The side `pq` belongs to only one triangle. -/
lemma Full.apex_unique (h : Full p q M) {r r' : ℕ} (hr : (p, r) ∈ M ∧ (r, q) ∈ M)
    (hr' : (p, r') ∈ M ∧ (r', q) ∈ M) : r = r' := by
  have a := h.apart _ hr.1 _ hr'.2
  have b := h.apart _ hr'.1 _ hr.2
  have := h.bound hr.1
  have := h.bound hr.2
  have := h.bound hr'.1
  have := h.bound hr'.2
  simp only [Cross] at a b
  omega

/-- Join triangulations of the two polygons beside the triangle at the side `pq`. -/
def glue (p q : ℕ) (A B : Finset (ℕ × ℕ)) : Finset (ℕ × ℕ) := insert (p, q) (A ∪ B)

lemma mem_glue {c : ℕ × ℕ} : c ∈ glue p q A B ↔ c = (p, q) ∨ c ∈ A ∨ c ∈ B := by
  rw [glue, mem_insert, mem_union]

lemma glue_full (hr : p < r) (hr' : r < q) (hA : Full p r A) (hB : Full r q B) :
    Full p q (glue p q A B) := by
  have place {a b : ℕ} (h : (a, b) ∈ glue p q A B) :
      (a = p ∧ b = q) ∨ ((a, b) ∈ A ∧ p ≤ a ∧ a < b ∧ b ≤ r) ∨
        ((a, b) ∈ B ∧ r ≤ a ∧ a < b ∧ b ≤ q) := by
    rcases mem_glue.mp h with h | h | h
    · simp only [Prod.mk.injEq] at h; exact .inl h
    · exact .inr (.inl ⟨h, hA.bound h⟩)
    · exact .inr (.inr ⟨h, hB.bound h⟩)
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨a, b⟩ h
    have := place h
    exact mem_chords.mpr (by omega)
  · rintro ⟨a, b⟩ h ⟨a', b'⟩ h'
    rcases place h with x | ⟨x, y⟩ | ⟨x, y⟩ <;> rcases place h' with x' | ⟨x', y'⟩ | ⟨x', y'⟩
    · simp only [Cross]; omega
    · simp only [Cross]; omega
    · simp only [Cross]; omega
    · simp only [Cross]; omega
    · exact hA.apart _ x _ x'
    · simp only [Cross]; omega
    · simp only [Cross]; omega
    · simp only [Cross]; omega
    · exact hB.apart _ x _ x'
  · rintro ⟨a, b⟩ h w
    rw [mem_chords] at h
    have s := w _ (mem_glue.mpr (.inr (.inl (hA.base hr))))
    have t := w _ (mem_glue.mpr (.inr (.inr (hB.base hr'))))
    simp only [Cross] at s t
    rw [mem_glue]
    by_cases e : a = p ∧ b = q
    · exact .inl (by rw [e.1, e.2])
    by_cases l : b ≤ r
    · exact .inr (.inl (hA.maximal _ (mem_chords.mpr (by omega)) fun d hd =>
        w d (mem_glue.mpr (.inr (.inl hd)))))
    · exact .inr (.inr (hB.maximal _ (mem_chords.mpr (by omega)) fun d hd =>
        w d (mem_glue.mpr (.inr (.inr hd)))))

/-- The part of a triangulation in the polygon with the vertices `a,…,b`. -/
def part (a b : ℕ) (M : Finset (ℕ × ℕ)) : Finset (ℕ × ℕ) := M ∩ chords a b

lemma part_glue (hr : p < r) (hr' : r < q) (hA : Full p r A) (hB : Full r q B) :
    part p r (glue p q A B) = A ∧ part r q (glue p q A B) = B := by
  constructor <;> ext ⟨a, b⟩ <;> rw [part, mem_inter, mem_glue, mem_chords, Prod.mk.injEq]
  · constructor
    · rintro ⟨h | h | h, s⟩
      · omega
      · exact h
      · have := hB.bound h; omega
    · exact fun h => ⟨.inr (.inl h), hA.bound h⟩
  · constructor
    · rintro ⟨h | h | h, s⟩
      · omega
      · have := hA.bound h; omega
      · exact h
    · exact fun h => ⟨.inr (.inr h), hB.bound h⟩

/-- A triangulation is divided by the triangle at the side `pq`. -/
lemma Full.split (h : Full p q M) (hr : p < r) (hr' : r < q) (l : (p, r) ∈ M) (l' : (r, q) ∈ M) :
    Full p r (part p r M) ∧ Full r q (part r q M) ∧ glue p q (part p r M) (part r q M) = M := by
  -- Each chord except `pq` lies on one side of the triangle.
  have place {a b : ℕ} (m : (a, b) ∈ M) : (a = p ∧ b = q) ∨ b ≤ r ∨ r ≤ a := by
    have x := h.apart _ l _ m
    have y := h.apart _ l' _ m
    have := h.bound m
    simp only [Cross] at x y
    omega
  refine ⟨⟨inter_subset_right, fun c hc d hd => h.apart c (mem_inter.mp hc).1 d (mem_inter.mp hd).1,
    ?_⟩, ⟨inter_subset_right, fun c hc d hd => h.apart c (mem_inter.mp hc).1 d (mem_inter.mp hd).1,
    ?_⟩, ?_⟩
  · rintro ⟨a, b⟩ hc w
    have hc' := mem_chords.mp hc
    refine mem_inter.mpr ⟨h.maximal _ (mem_chords.mpr (by omega)) ?_, hc⟩
    rintro ⟨a', b'⟩ hd
    have := h.bound hd
    rcases place hd with s | s | s
    · simp only [Cross]; omega
    · exact w _ (mem_inter.mpr ⟨hd, mem_chords.mpr (by omega)⟩)
    · simp only [Cross]; omega
  · rintro ⟨a, b⟩ hc w
    have hc' := mem_chords.mp hc
    refine mem_inter.mpr ⟨h.maximal _ (mem_chords.mpr (by omega)) ?_, hc⟩
    rintro ⟨a', b'⟩ hd
    have := h.bound hd
    rcases place hd with s | s | s
    · simp only [Cross]; omega
    · simp only [Cross]; omega
    · exact w _ (mem_inter.mpr ⟨hd, mem_chords.mpr (by omega)⟩)
  · ext ⟨a, b⟩
    rw [mem_glue, part, part, mem_inter, mem_inter, mem_chords, mem_chords]
    constructor
    · rintro (e | e | e)
      · rw [e]; exact h.base (by omega)
      · exact e.1
      · exact e.1
    · intro m
      have := h.bound m
      rcases place m with s | s | s
      · exact .inl (by rw [s.1, s.2])
      · exact .inr (.inl ⟨m, by omega⟩)
      · exact .inr (.inr ⟨m, by omega⟩)

/-- Cut the triangulations with a property `P` at the triangle at the side `pq`. -/
theorem card_cut (hpq : p+1 < q) (P : Finset (ℕ × ℕ) → Prop) [DecidablePred P] :
    #{M ∈ fulls p q | P M} =
      ∑ r ∈ Ioo p q, #{x ∈ fulls p r ×ˢ fulls r q | P (glue p q x.1 x.2)} := by
  rw [← card_sigma]
  symm
  refine card_bij (fun y _ => glue p q y.2.1 y.2.2) ?_ ?_ ?_
  · rintro ⟨r, A, B⟩ h
    simp only [mem_sigma, mem_filter, mem_product, mem_fulls, mem_Ioo] at h ⊢
    exact ⟨glue_full h.1.1 h.1.2 h.2.1.1 h.2.1.2, h.2.2⟩
  · rintro ⟨r, A, B⟩ h ⟨r', A', B'⟩ h' e
    simp only [mem_sigma, mem_filter, mem_product, mem_fulls, mem_Ioo] at h h' e
    have F := glue_full h.1.1 h.1.2 h.2.1.1 h.2.1.2
    have R : r = r' := by
      refine F.apex_unique ⟨mem_glue.mpr (.inr (.inl (h.2.1.1.base h.1.1))),
        mem_glue.mpr (.inr (.inr (h.2.1.2.base h.1.2)))⟩ ?_
      rw [e]
      exact ⟨mem_glue.mpr (.inr (.inl (h'.2.1.1.base h'.1.1))),
        mem_glue.mpr (.inr (.inr (h'.2.1.2.base h'.1.2)))⟩
    subst R
    have s := part_glue h.1.1 h.1.2 h.2.1.1 h.2.1.2
    have s' := part_glue h'.1.1 h'.1.2 h'.2.1.1 h'.2.1.2
    rw [e] at s
    rw [← s.1, ← s.2, s'.1, s'.2]
  · intro M hM
    rw [mem_filter, mem_fulls] at hM
    obtain ⟨r, h₁, h₂, l, l'⟩ := hM.1.exists_apex hpq
    obtain ⟨a, b, e⟩ := hM.1.split h₁ h₂ l l'
    refine ⟨⟨r, part p r M, part r q M⟩, ?_, e⟩
    simp only [mem_sigma, mem_filter, mem_product, mem_fulls, mem_Ioo, e]
    exact ⟨⟨h₁, h₂⟩, ⟨a, b⟩, hM.2⟩

/-- The polygon with two vertices is a segment. -/
lemma fulls_segment (p : ℕ) : fulls p (p+1) = {{(p, p+1)}} := by
  have only {a b : ℕ} (h : (a, b) ∈ chords p (p+1)) : (a, b) = (p, p+1) := by
    rw [mem_chords] at h
    rw [Prod.mk.injEq]; omega
  ext M
  rw [mem_fulls, mem_singleton]
  constructor
  · intro h
    ext ⟨a, b⟩
    rw [mem_singleton]
    exact ⟨fun m => only (h.sub m), fun m => m ▸ h.base (by omega)⟩
  · rintro rfl
    refine ⟨fun c hc => ?_, fun c hc d hd => ?_, fun c hc _ => mem_singleton.mpr (only hc)⟩
    · rw [mem_singleton.mp hc]; exact mem_chords.mpr (by omega)
    · rw [mem_singleton.mp hc, mem_singleton.mp hd]; simp only [Cross]; omega

/-! ### The triangles -/

/-- The triangles of a triangulation. The triangle with the vertices `i < j < k` is given by its
sides `(i,j)` and `(j,k)`. -/
def triangles (M : Finset (ℕ × ℕ)) : Finset ((ℕ × ℕ) × (ℕ × ℕ)) :=
  {t ∈ M ×ˢ M | t.1.2 = t.2.1 ∧ (t.1.1, t.2.2) ∈ M}

lemma mem_triangles {i j j' k : ℕ} :
    ((i, j), (j', k)) ∈ triangles M ↔ j = j' ∧ (i, j) ∈ M ∧ (j, k) ∈ M ∧ (i, k) ∈ M := by
  simp only [triangles, mem_filter, mem_product]
  constructor
  · rintro ⟨⟨a, b⟩, rfl, c⟩; exact ⟨rfl, a, b, c⟩
  · rintro ⟨rfl, a, b, c⟩; exact ⟨⟨a, b⟩, rfl, c⟩

/-- The triangles are the triangle at the side `pq` and those of the two parts. -/
lemma triangles_glue (hr : p < r) (hr' : r < q) (hA : Full p r A) (hB : Full r q B) :
    ((p, r), (r, q)) ∉ triangles A ∪ triangles B ∧ Disjoint (triangles A) (triangles B) ∧
    triangles (glue p q A B) = insert ((p, r), (r, q)) (triangles A ∪ triangles B) := by
  have F := glue_full hr hr' hA hB
  obtain ⟨eA, eB⟩ := part_glue hr hr' hA hB
  have apex : (p, r) ∈ glue p q A B ∧ (r, q) ∈ glue p q A B :=
    ⟨mem_glue.mpr (.inr (.inl (hA.base hr))), mem_glue.mpr (.inr (.inr (hB.base hr')))⟩
  refine ⟨?_, ?_, ?_⟩
  · rw [mem_union, mem_triangles, mem_triangles]
    rintro (h | h)
    · have := hA.bound h.2.2.1; omega
    · have := hB.bound h.2.1; omega
  · rw [disjoint_left]
    rintro ⟨⟨i, j⟩, ⟨j', k⟩⟩ h h'
    rw [mem_triangles] at h h'
    have := hA.bound h.2.1
    have := hB.bound h'.2.1
    omega
  · ext ⟨⟨i, j⟩, ⟨j', k⟩⟩
    rw [mem_insert, mem_union, mem_triangles, mem_triangles, mem_triangles]
    constructor
    · rintro ⟨rfl, a, b, c⟩
      have ha := F.bound a
      have hb := F.bound b
      rcases mem_glue.mp c with c' | c' | c'
      · rw [Prod.mk.injEq] at c'
        obtain ⟨rfl, rfl⟩ := c'
        rw [F.apex_unique ⟨a, b⟩ apex]
        exact .inl rfl
      · have hc := hA.bound c'
        refine .inr (.inl ⟨rfl, ?_, ?_, c'⟩) <;> rw [← eA, part, mem_inter, mem_chords]
        · exact ⟨a, by omega⟩
        · exact ⟨b, by omega⟩
      · have hc := hB.bound c'
        refine .inr (.inr ⟨rfl, ?_, ?_, c'⟩) <;> rw [← eB, part, mem_inter, mem_chords]
        · exact ⟨a, by omega⟩
        · exact ⟨b, by omega⟩
    · rintro (h | ⟨e, a, b, c⟩ | ⟨e, a, b, c⟩)
      · simp only [Prod.mk.injEq] at h
        obtain ⟨⟨rfl, rfl⟩, rfl, rfl⟩ := h
        exact ⟨rfl, apex.1, apex.2, mem_glue.mpr (.inl rfl)⟩
      · exact ⟨e, mem_glue.mpr (.inr (.inl a)), mem_glue.mpr (.inr (.inl b)),
          mem_glue.mpr (.inr (.inl c))⟩
      · exact ⟨e, mem_glue.mpr (.inr (.inr a)), mem_glue.mpr (.inr (.inr b)),
          mem_glue.mpr (.inr (.inr c))⟩

lemma triangles_segment (p : ℕ) : triangles {(p, p+1)} = ∅ := by
  rw [eq_empty_iff_forall_notMem]
  rintro ⟨⟨i, j⟩, ⟨j', k⟩⟩ h
  simp only [mem_triangles, mem_singleton, Prod.mk.injEq] at h
  omega

/-- A triangulation of the polygon with the vertices `p,…,q` has `q-p-1` triangles. -/
theorem card_triangles (n : ℕ) : ∀ p q M, q = p+n+1 → Full p q M → #(triangles M) = n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rintro p q M rfl h
    rcases n with _ | n
    · have := mem_fulls.mpr h
      rw [add_zero, fulls_segment, mem_singleton] at this
      rw [this, triangles_segment, card_empty]
    · obtain ⟨r, h₁, h₂, l, l'⟩ := h.exists_apex (by omega)
      obtain ⟨a, b, e⟩ := h.split h₁ h₂ l l'
      obtain ⟨no, disj, t⟩ := triangles_glue h₁ h₂ a b
      rw [e] at t
      rw [t, card_insert_of_notMem no, card_union_of_disjoint disj,
        ih (r-p-1) (by omega) p r _ (by omega) a,
        ih (p+(n+1)+1-r-1) (by omega) r (p+(n+1)+1) _ (by omega) b]
      omega

/-- A triangulation of the polygon with the vertices `p,…,q` has `2(q-p)-1` sides and
diagonals. -/
theorem card_full (n : ℕ) : ∀ p q M, q = p+n+1 → Full p q M → #M = 2*n+1 := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rintro p q M rfl h
    rcases n with _ | n
    · have := mem_fulls.mpr h
      rw [add_zero, fulls_segment, mem_singleton] at this
      rw [this, card_singleton]
    · obtain ⟨r, h₁, h₂, l, l'⟩ := h.exists_apex (by omega)
      obtain ⟨a, b, e⟩ := h.split h₁ h₂ l l'
      have disj : Disjoint (part p r M) (part r (p+(n+1)+1) M) := by
        rw [disjoint_left]
        rintro ⟨i, j⟩ hd hd'
        have := a.bound hd
        have := b.bound hd'
        omega
      have no : (p, p+(n+1)+1) ∉ part p r M ∪ part r (p+(n+1)+1) M := by
        rw [mem_union]
        rintro (hd | hd)
        · have := a.bound hd; omega
        · have := b.bound hd; omega
      rw [← e, glue, card_insert_of_notMem no, card_union_of_disjoint disj,
        ih (r-p-1) (by omega) p r _ (by omega) a,
        ih (p+(n+1)+1-r-1) (by omega) r (p+(n+1)+1) _ (by omega) b]
      omega

lemma card_sides {m : ℕ} (hm : 3 ≤ m) : #(sides m) = m := by
  have : sides m = insert (0, m-1) ((range (m-1)).image fun i => (i, i+1)) := by
    ext ⟨a, b⟩
    simp only [mem_sides, mem_insert, mem_image, mem_range, Prod.mk.injEq]
    constructor
    · rintro ⟨h, h', e | e⟩
      · exact .inr ⟨a, by omega, rfl, e.symm⟩
      · exact .inl e
    · rintro (e | ⟨i, hi, rfl, rfl⟩) <;> omega
  rw [this, card_insert_of_notMem, card_image_of_injective, card_range]
  · omega
  · intro i j e; simpa using congrArg Prod.fst e
  · simp only [mem_image, mem_range, Prod.mk.injEq]; omega

/-- A set of diagonals with `IsTriangulation` really divides the polygon with `m ≥ 3` vertices
into triangles: it has `m-3` diagonals, and together with the sides they form `m-2` triangles. -/
theorem IsTriangulation.numbers {m : ℕ} (hm : 3 ≤ m) {T : Finset (ℕ × ℕ)}
    (h : IsTriangulation m T) : #T = m-3 ∧ #(triangles (T ∪ sides m)) = m-2 := by
  have F : Full 0 (m-1) (T ∪ sides m) := by
    have mem : T ∈ ({T' ∈ triangulations m | T' ∪ sides m = T ∪ sides m} : Finset _) :=
      mem_filter.mpr ⟨mem_triangulations.mpr h, rfl⟩
    have pos := (card_pos.mpr ⟨T, mem⟩).trans_eq (with_sides m fun M => M = T ∪ sides m)
    obtain ⟨M, hM⟩ := card_pos.mp pos
    rw [mem_filter, mem_fulls] at hM
    exact hM.2 ▸ hM.1
  have disj : Disjoint T (sides m) := by
    rw [disjoint_left]
    rintro ⟨a, b⟩ hd hd'
    have := mem_diagonals.mp (h.sub hd)
    have := mem_sides.mp hd'
    omega
  have c := card_full (m-2) 0 (m-1) _ (by omega) F
  rw [card_union_of_disjoint disj, card_sides hm] at c
  exact ⟨by omega, card_triangles (m-2) 0 (m-1) _ (by omega) F⟩

end Arche.Lessons.LatticePaths.Shared
