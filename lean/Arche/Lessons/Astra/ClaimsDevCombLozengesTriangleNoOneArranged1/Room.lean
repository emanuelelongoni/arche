import Arche.Lessons.Tilings.Lozenges

open Arche.Lessons.Tilings.Lozenges Arche.Lessons.Tilings.Lozenges.Tri

namespace Arche.Lessons.Astra.ClaimsDevCombLozengesTriangleNoOneArranged1.Room

noncomputable section

open scoped Classical

/-!
The source grid point (t,x) has coordinates (t−n,x−t+n) here. Its upright,
falling and rising directions are eb, −ec and ea respectively.

In each array the two index increments translate the tile along its two unit
sides. For the floor they are ea and −ec, for the west wall ea and eb, for
the east wall −ec and eb. Thus each array fills a rhombus of side n.
-/

def sheet (n : ℕ) (f : ℤ → ℤ → Finset Tri) : Finset (Finset Tri) :=
  ((Finset.Ico (0 : ℤ) n) ×ˢ (Finset.Ico (0 : ℤ) n)).image fun p => f p.1 p.2

def floorTiles (n : ℕ) := sheet n fun i j => lozB (i + j + 1 - n) ((n : ℤ) - 1 - j)
def west (n : ℕ) := sheet n fun i j => lozC (i - n) (n + j)
def east (n : ℕ) := sheet n fun i j => lozA i (n - i + j)

def room (n : ℕ) := east n ∪ (floorTiles n ∪ west n)

def region (n : ℕ) (e : ℤ × ℤ) (S : Finset (Finset Tri)) : Prop :=
  S = (room n).filter (Kind e) ∧ S.card = n ^ 2

variable {n : ℕ} {d : Finset Tri} {i j : ℤ}

private def A (n : ℕ) (i j : ℤ) := 0 ≤ i ∧ i < n ∧ n ≤ i + j ∧ i + j < 2 * n
private def B (n : ℕ) (i j : ℤ) := 0 ≤ j ∧ j < n ∧ 0 ≤ i + j ∧ i + j < n
private def C (n : ℕ) (i j : ℤ) := -(n : ℤ) ≤ i ∧ i < 0 ∧ n ≤ j ∧ j < 2 * n

private lemma mem_east : d ∈ east n ↔ ∃ i j, A n i j ∧ d = lozA i j := by
  simp only [east, sheet, Finset.mem_image, Finset.mem_product, Finset.mem_Ico]
  constructor
  · rintro ⟨⟨p, q⟩, h, rfl⟩
    exact ⟨_, _, by dsimp [A]; dsimp at h; omega, rfl⟩
  · rintro ⟨i, j, h, rfl⟩
    refine ⟨(i, i + j - n), ?_, ?_⟩
    · dsimp; unfold A at h; omega
    · dsimp; congr 1; omega

private lemma mem_floor : d ∈ floorTiles n ↔ ∃ i j, B n i j ∧ d = lozB i j := by
  simp only [floorTiles, sheet, Finset.mem_image, Finset.mem_product, Finset.mem_Ico]
  constructor
  · rintro ⟨⟨p, q⟩, h, rfl⟩
    exact ⟨_, _, by dsimp [B]; dsimp at h; omega, rfl⟩
  · rintro ⟨i, j, h, rfl⟩
    refine ⟨(i + j, (n : ℤ) - 1 - j), ?_, ?_⟩
    · dsimp; unfold B at h; omega
    · dsimp; congr 1 <;> omega

private lemma mem_west : d ∈ west n ↔ ∃ i j, C n i j ∧ d = lozC i j := by
  simp only [west, sheet, Finset.mem_image, Finset.mem_product, Finset.mem_Ico]
  constructor
  · rintro ⟨⟨p, q⟩, h, rfl⟩
    exact ⟨_, _, by dsimp [C]; dsimp at h; omega, rfl⟩
  · rintro ⟨i, j, h, rfl⟩
    refine ⟨(i + n, j - n), ?_, ?_⟩
    · dsimp; unfold C at h; omega
    · dsimp; congr 1 <;> omega

private lemma mem_room :
    d ∈ room n ↔ (∃ i j, A n i j ∧ d = lozA i j) ∨
      (∃ i j, B n i j ∧ d = lozB i j) ∨ (∃ i j, C n i j ∧ d = lozC i j) := by
  simp only [room, Finset.mem_union, mem_east, mem_floor, mem_west]

private lemma cover_up :
    d ∈ room n ∧ up i j ∈ d ↔
      (A n i j ∧ d = lozA i j) ∨ (B n i j ∧ d = lozB i j) ∨ (C n i j ∧ d = lozC i j) := by
  rw [mem_room]
  constructor
  · rintro ⟨(⟨x, y, h, e⟩ | ⟨x, y, h, e⟩ | ⟨x, y, h, e⟩), m⟩
    · obtain ⟨rfl, rfl⟩ := (lozA_eq e i j).1.mp m
      exact .inl ⟨h, e⟩
    · obtain ⟨rfl, rfl⟩ := (lozB_eq e i j).1.mp m
      exact .inr (.inl ⟨h, e⟩)
    · obtain ⟨rfl, rfl⟩ := (lozC_eq e i j).1.mp m
      exact .inr (.inr ⟨h, e⟩)
  · rintro (⟨h, rfl⟩ | ⟨h, rfl⟩ | ⟨h, rfl⟩)
    · exact ⟨.inl ⟨_, _, h, rfl⟩, by simp [lozA]⟩
    · exact ⟨.inr (.inl ⟨_, _, h, rfl⟩), by simp [lozB]⟩
    · exact ⟨.inr (.inr ⟨_, _, h, rfl⟩), by simp [lozC]⟩

private lemma cover_down :
    d ∈ room n ∧ down i j ∈ d ↔
      (A n i (j + 1) ∧ d = lozA i (j + 1)) ∨
      (B n (i + 1) j ∧ d = lozB (i + 1) j) ∨ (C n i j ∧ d = lozC i j) := by
  rw [mem_room]
  constructor
  · rintro ⟨(⟨x, y, h, e⟩ | ⟨x, y, h, e⟩ | ⟨x, y, h, e⟩), m⟩
    · obtain ⟨rfl, rfl⟩ := (lozA_eq e i j).2.mp m
      rw [sub_add_cancel]
      exact .inl ⟨h, e⟩
    · obtain ⟨rfl, rfl⟩ := (lozB_eq e i j).2.mp m
      rw [sub_add_cancel]
      exact .inr (.inl ⟨h, e⟩)
    · obtain ⟨rfl, rfl⟩ := (lozC_eq e i j).2.mp m
      exact .inr (.inr ⟨h, e⟩)
  · rintro (⟨h, rfl⟩ | ⟨h, rfl⟩ | ⟨h, rfl⟩)
    · exact ⟨.inl ⟨_, _, h, rfl⟩, by simp [lozA]⟩
    · exact ⟨.inr (.inl ⟨_, _, h, rfl⟩), by simp [lozB]⟩
    · exact ⟨.inr (.inr ⟨_, _, h, rfl⟩), by simp [lozC]⟩

private lemma exactly_one {p q r : Prop} {a b c : Finset Tri}
    (ex : p ∨ q ∨ r) (pq : ¬(p ∧ q)) (pr : ¬(p ∧ r)) (qr : ¬(q ∧ r)) :
    ∃! d, (p ∧ d = a) ∨ (q ∧ d = b) ∨ (r ∧ d = c) := by
  rcases ex with hp | hq | hr
  · simp [hp, show ¬q by tauto, show ¬r by tauto]
  · simp [hq, show ¬p by tauto, show ¬r by tauto]
  · simp [hr, show ¬p by tauto, show ¬q by tauto]

/-- At each inside triangle exactly one of the three placement tests succeeds. -/
theorem tiled (n : ℕ) : IsTiling n n n (room n) := by
  constructor
  · intro d hd
    rcases mem_room.mp hd with ⟨i, j, _, e⟩ | ⟨i, j, _, e⟩ | ⟨i, j, _, e⟩
    · exact .inl ((kindA d).mpr ⟨i, j, e⟩)
    · exact .inr (.inl ((kindB d).mpr ⟨i, j, e⟩))
    · exact .inr (.inr ((kindC d).mpr ⟨i, j, e⟩))
  · rintro d hd (⟨i, j⟩ | ⟨i, j⟩) m
    · have h := cover_up.mp ⟨hd, m⟩
      rw [inside_up]
      unfold A B C at h
      omega
    · have h := cover_down.mp ⟨hd, m⟩
      rw [inside_down]
      unfold A B C at h
      omega
  · rintro (⟨i, j⟩ | ⟨i, j⟩) h
    · rw [inside_up] at h
      simp only [cover_up]
      apply exactly_one <;> simp only [A, B, C] <;> omega
    · rw [inside_down] at h
      simp only [cover_down]
      apply exactly_one <;> simp only [A, B, C] <;> omega

private lemma tileA : lozA i j ∈ room n ↔ A n i j := by
  have k := kinds_apart i j i j
  simpa only [show up i j ∈ lozA i j by simp [lozA], and_true, k.1, k.2.1, and_false,
    or_false, eq_self] using (cover_up (d := lozA i j) (n := n) (i := i) (j := j))

private lemma tileB : lozB i j ∈ room n ↔ B n i j := by
  have k := kinds_apart i j i j
  simpa only [show up i j ∈ lozB i j by simp [lozB], and_true, k.1.symm, k.2.2, and_false,
    or_false, false_or, eq_self] using (cover_up (d := lozB i j) (n := n) (i := i) (j := j))

private lemma tileC : lozC i j ∈ room n ↔ C n i j := by
  have k := kinds_apart i j i j
  simpa only [show up i j ∈ lozC i j by simp [lozC], and_true, k.2.1.symm, k.2.2.symm,
    and_false, false_or, eq_self] using (cover_up (d := lozC i j) (n := n) (i := i) (j := j))

private lemma three_regions (hn : 1 ≤ n) :
    region n eb (floorTiles n) ∧ region n ec (west n) ∧ region n ea (east n) := by
  have floor_eq : floorTiles n = (room n).filter (Kind eb) := by
    ext d
    rw [mem_floor, Finset.mem_filter, kindB]
    constructor
    · rintro ⟨i, j, h, rfl⟩
      exact ⟨tileB.mpr h, i, j, rfl⟩
    · rintro ⟨h, i, j, rfl⟩
      exact ⟨i, j, tileB.mp h, rfl⟩
  have west_eq : west n = (room n).filter (Kind ec) := by
    ext d
    rw [mem_west, Finset.mem_filter, kindC]
    constructor
    · rintro ⟨i, j, h, rfl⟩
      exact ⟨tileC.mpr h, i, j, rfl⟩
    · rintro ⟨h, i, j, rfl⟩
      exact ⟨i, j, tileC.mp h, rfl⟩
  have east_eq : east n = (room n).filter (Kind ea) := by
    ext d
    rw [mem_east, Finset.mem_filter, kindA]
    constructor
    · rintro ⟨i, j, h, rfl⟩
      exact ⟨tileA.mpr h, i, j, rfl⟩
    · rintro ⟨h, i, j, rfl⟩
      exact ⟨i, j, tileA.mp h, rfl⟩
  obtain ⟨hc, ha, hb⟩ := certificate n n n hn hn hn (room n) (tiled n)
  exact ⟨⟨floor_eq, by rw [floor_eq, hb, pow_two]⟩,
    ⟨west_eq, by rw [west_eq, hc, pow_two]⟩, ⟨east_eq, by rw [east_eq, ha, pow_two]⟩⟩

/-- Each walker rises through the first n columns and descends through the
last n in the drawing. The integer position then stays constant. -/
theorem walkers (n : ℕ) :
    ∀ i < n, ∀ t ≤ 2 * n, (t : ℤ) + sb n (room n) i t = i + (min t n : ℕ) := by
  intro i hi t
  induction t with
  | zero => intro _; simp [sb, strip]
  | succ t ih =>
    intro ht
    have prev := ih (by omega)
    have test : lozC (-(n : ℤ) + t) ((n : ℤ) + sb n (room n) i t) ∈ room n ↔ t < n := by
      rw [tileC]
      unfold C
      omega
    unfold sb at prev test ⊢
    rw [strip]
    by_cases h : t < n
    · rw [ite_eq_left (test.mpr h)]
      omega
    · rw [ite_eq_right (mt test.mp h)]
      omega

def point (n : ℕ) (t x : ℤ) : ℤ × ℤ := (t - n, x - t + n)

def onEdge (p q : ℤ × ℤ) (s : Tri) : Prop := p ∈ corners s ∧ q ∈ corners s

/-- At the left endpoint (lower endpoint for upright segments), test the
actual common side of the two triangles. Directions are in source coordinates. -/
def short (n : ℕ) (e : ℤ × ℤ) (t x : ℤ) : Prop :=
  ∃ s r, s ≠ r ∧ {s, r} ∈ room n ∧
    onEdge (point n t x) (point n (t + e.1) (x + e.2)) s ∧
    onEdge (point n t x) (point n (t + e.1) (x + e.2)) r

private lemma two_triangles {a b : Tri} {e : ℤ × ℤ} {t x : ℤ} (ne : a ≠ b)
    (test : ∀ s, onEdge (point n t x) (point n (t + e.1) (x + e.2)) s ↔ s = a ∨ s = b) :
    short n e t x ↔ {a, b} ∈ room n := by
  simp only [short, test]
  constructor
  · rintro ⟨s, r, h, m, hs, hr⟩
    rcases hs with e | e <;> rcases hr with f | f <;> subst s r
    · contradiction
    · exact m
    · rwa [Finset.pair_comm]
    · contradiction
  · exact fun m => ⟨a, b, ne, m, .inl rfl, .inr rfl⟩

private lemma rising {t x : ℤ} : short n (1, 1) t x ↔ A n (t - n) (x - t + n) := by
  rw [← tileA, lozA]
  refine two_triangles (by simp) ?_
  rintro (⟨i, j⟩ | ⟨i, j⟩) <;> simp [onEdge, point, corners] <;> omega

private lemma upright {t x : ℤ} : short n (0, 1) t x ↔ B n (t - n) (x - t + n) := by
  rw [← tileB, lozB]
  refine two_triangles (by simp) ?_
  rintro (⟨i, j⟩ | ⟨i, j⟩) <;> simp [onEdge, point, corners] <;> omega

/-- The left endpoint belongs to the top left of lozC's unit cell. -/
private lemma falling {t x : ℤ} : short n (1, 0) t x ↔ C n (t - n) (x - t + n - 1) := by
  rw [← tileC, lozC]
  refine two_triangles (by simp) ?_
  rintro (⟨i, j⟩ | ⟨i, j⟩) <;> simp [onEdge, point, corners] <;> omega

/-!
With t,x measured from the centre (n,n), the Cartesian components are
√3 t/2 and x−t/2. Compare four times the squared distance with 3n², four
times the squared inradius. We exclude the missing directions even on the
boundary, and use strict inequalities for the witnesses.
-/

def radius4 (n : ℕ) (t x : ℤ) := 3 * (t - n)^2 + (2 * (x - n) - (t - n))^2

def exterior (n : ℕ) (t x : ℤ) : Prop :=
  InHexagon n n n (point n t x) ∧ 3 * (n : ℤ)^2 ≤ radius4 n t x

def strictExterior (n : ℕ) (t x : ℤ) : Prop :=
  0 < t ∧ t < 2 * n ∧ 0 < x ∧ x < 2 * n ∧ -(n : ℤ) < x - t ∧ x - t < n ∧
    3 * (n : ℤ)^2 < radius4 n t x

/-!
The rays from the centre to the six side midpoints cut the exterior into its
six corner pieces. Indeed each such segment lies in the inscribed disc, ending
at the tangency point. The lines of these rays are 2t−x=n, 2x−t=n and t+x=2n.
At each named vertex we take the two closed half-planes between its adjacent
midpoint rays. Intersecting with the exterior includes the entire corner piece.
-/

/-- Corner (0,0), between the upright and falling sides. -/
def southwest (n : ℕ) (t x : ℤ) := 2 * t ≤ n + x ∧ 2 * x ≤ n + t

/-- Corner (n,2n), between the rising and falling sides. -/
def top (n : ℕ) (t x : ℤ) := 2 * n ≤ t + x ∧ 2 * t ≤ n + x

/-- Corner (2n,n), between the upright and rising sides. -/
def southeast (n : ℕ) (t x : ℤ) := 2 * n ≤ t + x ∧ 2 * x ≤ n + t

/-- The other three corners (0,n), (2n,2n) and (n,0) use the opposite sectors. -/
def northwest (n : ℕ) (t x : ℤ) := t + x ≤ 2 * n ∧ n + t ≤ 2 * x
def northeast (n : ℕ) (t x : ℤ) := n + x ≤ 2 * t ∧ n + t ≤ 2 * x
def bottom (n : ℕ) (t x : ℤ) := t + x ≤ 2 * n ∧ n + x ≤ 2 * t

def present (n : ℕ) (sector : ℤ → ℤ → Prop) (a : ℤ × ℤ) : Prop :=
  ∃ t x, strictExterior n t x ∧ sector t x ∧ short n a t x

/-- The nonincident direction c is absent throughout the piece. Both incident
directions a and b actually occur at points strictly inside the piece. -/
def wrong (n : ℕ) (sector : ℤ → ℤ → Prop) (a b c : ℤ × ℤ) : Prop :=
  c ≠ a ∧ c ≠ b ∧
    (∀ t x, exterior n t x → sector t x → ¬ short n c t x) ∧
    present n sector a ∧ present n sector b

private lemma not_centre {t x : ℤ} (hn : 12 ≤ n) (h : exterior n t x) :
    t ≠ n ∨ x ≠ n := by
  by_contra! h0
  have hh := h.2
  rw [radius4, h0.1, h0.2] at hh
  have pos : 0 < (n : ℤ) := by omega
  nlinarith

private lemma far (hn : 12 ≤ n) :
    3 * (n : ℤ)^2 < 4 * ((n : ℤ)^2 - 3 * n + 3) := by
  have h : 0 ≤ (n : ℤ) - 12 := by omega
  nlinarith [sq_nonneg ((n : ℤ) - 12)]

private lemma sw_wrong (hn : 12 ≤ n) : wrong n (southwest n) (0, 1) (1, 0) (1, 1) := by
  refine ⟨by decide, by decide, ?_, ⟨2, 1, ?_⟩, ⟨1, 2, ?_⟩⟩
  · intro t x h s
    have := not_centre hn h
    unfold southwest at s
    rw [rising]
    unfold A
    omega
  · rw [upright]
    unfold strictExterior southwest B radius4
    repeat' first | constructor | omega | nlinarith only [far hn]
  · rw [falling]
    unfold strictExterior southwest C radius4
    repeat' first | constructor | omega | nlinarith only [far hn]

private lemma top_wrong (hn : 12 ≤ n) : wrong n (top n) (1, 1) (1, 0) (0, 1) := by
  refine ⟨by decide, by decide, ?_, ⟨n, 2 * n - 1, ?_⟩, ⟨n - 1, 2 * n - 2, ?_⟩⟩
  · intro t x h s
    have := not_centre hn h
    unfold top at s
    rw [upright]
    unfold B
    omega
  · rw [rising]
    unfold strictExterior top A radius4
    repeat' first | constructor | omega | nlinarith [far hn]
  · rw [falling]
    unfold strictExterior top C radius4
    repeat' first | constructor | omega | nlinarith [far hn]

private lemma se_wrong (hn : 12 ≤ n) : wrong n (southeast n) (0, 1) (1, 1) (1, 0) := by
  refine ⟨by decide, by decide, ?_, ⟨2 * n - 2, n - 1, ?_⟩, ⟨2 * n - 1, n, ?_⟩⟩
  · intro t x h s
    have := not_centre hn h
    unfold southeast at s
    rw [falling]
    unfold C
    omega
  · rw [upright]
    unfold strictExterior southeast B radius4
    repeat' first | constructor | omega | nlinarith [far hn]
  · rw [rising]
    unfold strictExterior southeast A radius4
    repeat' first | constructor | omega | nlinarith [far hn]

private lemma other_corners (hn : 12 ≤ n) :
    present n (northwest n) (1, 0) ∧
    present n (northeast n) (1, 1) ∧
    present n (bottom n) (0, 1) := by
  refine ⟨⟨1, n, ?_⟩, ⟨2 * n - 1, 2 * n - 1, ?_⟩, ⟨n, 1, ?_⟩⟩
  · rw [falling]
    unfold strictExterior northwest C radius4
    repeat' first | constructor | omega | nlinarith [far hn]
  · rw [rising]
    unfold strictExterior northeast A radius4
    repeat' first | constructor | omega | nlinarith [far hn]
  · rw [upright]
    unfold strictExterior bottom B radius4
    repeat' first | constructor | omega | nlinarith [far hn]

/-- The same tiling works at every scale. At exactly three corners the
direction parallel to neither adjacent side is missing for all n ≥ 12. -/
theorem empty_room (n : ℕ) (hn : 1 ≤ n) :
    IsTiling n n n (room n) ∧
    region n eb (floorTiles n) ∧ region n ec (west n) ∧ region n ea (east n) ∧
    (∀ i < n, ∀ t ≤ 2 * n, (t : ℤ) + sb n (room n) i t = i + (min t n : ℕ)) ∧
    (12 ≤ n →
      wrong n (southwest n) (0, 1) (1, 0) (1, 1) ∧
      wrong n (top n) (1, 1) (1, 0) (0, 1) ∧
      wrong n (southeast n) (0, 1) (1, 1) (1, 0) ∧
      present n (northwest n) (1, 0) ∧
      present n (northeast n) (1, 1) ∧
      present n (bottom n) (0, 1)) := by
  obtain ⟨a, b, c⟩ := three_regions hn
  exact ⟨tiled n, a, b, c, walkers n,
    fun h => ⟨sw_wrong h, top_wrong h, se_wrong h, other_corners h⟩⟩

end

end Arche.Lessons.Astra.ClaimsDevCombLozengesTriangleNoOneArranged1.Room
