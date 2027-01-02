import Mathlib

/-! Drawing one line after another through a convex open subset of the plane: how many regions
does each line add? This is the first step, and the count in the second step, of
comb.moves.regions.proof. The points on a circle enter in `Regions.lean`. -/

namespace Arche.Lessons.Next.N7Moves.RegionsCut
open Finset

/-- The plane. -/
abbrev V := ℝ × ℝ

/-- An affine function on the plane. Its zeros are a line, its signs the two sides. -/
structure Aff (l : V → ℝ) : Prop where
  cont : Continuous l
  aff : ∀ (x y : V) (t : ℝ), l (x + t • (y - x)) = l x + t * (l y - l x)

variable {ι : Type*} [DecidableEq ι]

section OneLine

/-- Between two points without a zero the sign changes exactly if there is a zero between them. -/
lemma change {a b s t : ℝ} (hst : s < t) (hs : a + s * (b - a) ≠ 0) (ht : a + t * (b - a) ≠ 0) :
    ¬(0 < a + s * (b - a) ↔ 0 < a + t * (b - a)) ↔ ∃ z, s < z ∧ z < t ∧ a + z * (b - a) = 0 := by
  constructor
  · intro h
    have d : b - a ≠ 0 := by
      intro d; rw [d] at h; simp at h
    refine ⟨-a / (b - a), ?_, ?_, by field_simp; ring⟩ <;>
    · rcases lt_or_gt_of_ne d with d | d
      · first | rw [lt_div_iff_of_neg d] | rw [div_lt_iff_of_neg d]
        rcases lt_or_gt_of_ne hs with p | p <;> rcases lt_or_gt_of_ne ht with q | q
        · exact (h ⟨fun k => by linarith, fun k => by linarith⟩).elim
        · nlinarith
        · nlinarith
        · exact (h ⟨fun _ => q, fun _ => p⟩).elim
      · first | rw [lt_div_iff₀ d] | rw [div_lt_iff₀ d]
        rcases lt_or_gt_of_ne hs with p | p <;> rcases lt_or_gt_of_ne ht with q | q
        · exact (h ⟨fun k => by linarith, fun k => by linarith⟩).elim
        · nlinarith
        · nlinarith
        · exact (h ⟨fun _ => q, fun _ => p⟩).elim
  · rintro ⟨z, h1, h2, h⟩ k
    have e1 : a + s * (b - a) = (s - z) * (b - a) := by linear_combination h
    have e2 : a + t * (b - a) = (t - z) * (b - a) := by linear_combination h
    rw [e1, e2] at k
    rw [e1] at hs
    have d : b - a ≠ 0 := right_ne_zero_of_mul hs
    rcases lt_or_gt_of_ne d with d | d
    · have := k.mp (mul_pos_of_neg_of_neg (by linarith) d)
      nlinarith
    · have := k.mpr (mul_pos (by linarith) d)
      nlinarith

variable (I : Finset ι) (α β : ι → ℝ)

/-- The parameters in `(0, 1)` at which one of the affine functions is `0`. -/
def zeros : Set ℝ := {t | 0 < t ∧ t < 1 ∧ ∃ i ∈ I, α i + t * (β i - α i) = 0}

/-- The patterns of signs that occur on `(0, 1)` away from the zeros. -/
def pieces : Set (Finset ι) := {P | ∃ t, 0 < t ∧ t < 1 ∧ (∀ i ∈ I, α i + t * (β i - α i) ≠ 0) ∧
  P = I.filter fun i => 0 < α i + t * (β i - α i)}

omit [DecidableEq ι] in
/-- `c` points divide the segment into `c + 1` open pieces, and different pieces have different
patterns of signs. -/
lemma pieces_card (h : ∀ i ∈ I, ¬(α i = 0 ∧ β i = 0)) :
    (zeros I α β).Finite ∧ (pieces I α β).ncard = (zeros I α β).ncard + 1 := by
  classical
  have fin : (zeros I α β).Finite := by
    refine (I.image fun i => -α i / (β i - α i)).finite_toSet.subset ?_
    rintro t ⟨-, -, i, hi, e⟩
    refine mem_coe.mpr (mem_image.mpr ⟨i, hi, ?_⟩)
    have d : β i - α i ≠ 0 := by
      intro d; rw [d] at e; exact h i hi ⟨by linarith, by linarith⟩
    rw [div_eq_iff d]; linarith
  refine ⟨fin, ?_⟩
  let Z := fin.toFinset
  have hZ (t) : t ∈ Z ↔ t ∈ zeros I α β := fin.mem_toFinset
  -- the left ends of the pieces
  let W := insert 0 Z
  have hW (w) (hw : w ∈ W) : 0 ≤ w ∧ w < 1 := by
    rcases mem_insert.mp hw with rfl | hw
    · exact ⟨le_rfl, one_pos⟩
    · have := (hZ w).mp hw; exact ⟨this.1.le, this.2.1⟩
  -- a point `t w` directly to the right of `w`
  have right : ∀ w ∈ W, ∃ t, w < t ∧ t < 1 ∧ ∀ z ∈ Z, w < z → t < z := by
    intro w hw
    have ne : ((insert 1 Z).filter (w < ·)).Nonempty :=
      ⟨1, mem_filter.mpr ⟨mem_insert_self _ _, (hW w hw).2⟩⟩
    have m := mem_filter.mp (min'_mem _ ne)
    have l := min'_le ((insert 1 Z).filter (w < ·))
    set u := ((insert 1 Z).filter (w < ·)).min' ne
    have u1 := l 1 (mem_filter.mpr ⟨mem_insert_self _ _, (hW w hw).2⟩)
    refine ⟨(w + u) / 2, by linarith [m.2], by linarith [(hW w hw).2], fun z hz hwz => ?_⟩
    have := l z (mem_filter.mpr ⟨mem_insert_of_mem hz, hwz⟩)
    linarith [m.2]
  choose! t t1 t2 t3 using right
  have off (w) (hw : w ∈ W) : t w ∉ Z := fun k => (t3 w hw _ k (t1 w hw)).false
  have nz (s : ℝ) (h0 : 0 < s) (h1 : s < 1) (hs : s ∉ Z) (i) (hi : i ∈ I) :
      α i + s * (β i - α i) ≠ 0 := fun e => hs ((hZ s).mpr ⟨h0, h1, i, hi, e⟩)
  have tpos (w) (hw : w ∈ W) : 0 < t w := (hW w hw).1.trans_lt (t1 w hw)
  let φ : ℝ → Finset ι := fun w => I.filter fun i => 0 < α i + t w * (β i - α i)
  have im : pieces I α β = φ '' (W : Set ℝ) := by
    ext P
    constructor
    · rintro ⟨s, s0, s1, hs, rfl⟩
      have sZ : s ∉ Z := fun k => by
        obtain ⟨-, -, i, hi, e⟩ := (hZ s).mp k
        exact hs i hi e
      -- the left end of the piece that contains `s`
      have ne : (W.filter (· < s)).Nonempty := ⟨0, mem_filter.mpr ⟨mem_insert_self _ _, s0⟩⟩
      have m := mem_filter.mp (max'_mem _ ne)
      have l := le_max' (W.filter (· < s))
      set w := (W.filter (· < s)).max' ne
      refine ⟨w, m.1, filter_congr fun i hi => ?_⟩
      have a := nz _ (tpos w m.1) (t2 w m.1) (off w m.1) i hi
      have b := hs i hi
      rcases lt_trichotomy (t w) s with k | k | k
      · by_contra n
        obtain ⟨z, z1, z2, e⟩ := (change k a b).mp n
        have zZ : z ∈ Z := (hZ z).mpr ⟨(tpos w m.1).trans z1, z2.trans s1, i, hi, e⟩
        have := l z (mem_filter.mpr ⟨mem_insert_of_mem zZ, z2⟩)
        linarith [t1 w m.1]
      · rw [k]
      · by_contra n
        obtain ⟨z, z1, z2, e⟩ := (change k b a).mp fun h => n h.symm
        have zZ : z ∈ Z := (hZ z).mpr ⟨s0.trans z1, z2.trans (t2 w m.1), i, hi, e⟩
        linarith [t3 w m.1 z zZ (m.2.trans z1)]
    · rintro ⟨w, hw, rfl⟩
      exact ⟨t w, tpos w hw, t2 w hw, nz _ (tpos w hw) (t2 w hw) (off w hw), rfl⟩
  have inj : Set.InjOn φ (W : Set ℝ) := by
    have lt : ∀ w ∈ W, ∀ w' ∈ W, w < w' → φ w ≠ φ w' := by
      intro w hw w' hw' l e
      have zZ : w' ∈ Z := (mem_insert.mp hw').resolve_left (by linarith [(hW w hw).1])
      obtain ⟨-, -, i, hi, z⟩ := (hZ w').mp zZ
      have a := t3 w hw w' zZ l
      have b := t1 w' hw'
      refine (change (a.trans b) (nz _ (tpos w hw) (t2 w hw) (off w hw) i hi)
        (nz _ (tpos w' hw') (t2 w' hw') (off w' hw') i hi)).mpr ⟨w', a, b, z⟩ ?_
      have := congrArg (i ∈ ·) e
      simpa [φ, hi] using this
    intro w hw w' hw' e
    rcases lt_trichotomy w w' with k | k | k
    · exact (lt w hw w' hw' k e).elim
    · exact k
    · exact (lt w' hw' w hw k e.symm).elim
  have zero : (0 : ℝ) ∉ Z := fun k => ((hZ 0).mp k).1.false
  rw [im, inj.ncard_image, Set.ncard_coe_finset, card_insert_of_notMem zero,
    Set.ncard_eq_toFinset_card _ fin]

end OneLine

section Plane
open scoped Classical

variable (D : Set V) (l : ι → V → ℝ)

/-- The points of `D` that lie on none of the lines with an index in `I`. -/
def off (I : Finset ι) : Set V := {x | x ∈ D ∧ ∀ i ∈ I, l i x ≠ 0}

/-- The side of each line on which a point lies. -/
noncomputable def pattern (I : Finset ι) (x : V) : Finset ι := I.filter fun i => 0 < l i x

/-- The regions, each named by its sides. -/
noncomputable def regions (I : Finset ι) : Set (Finset ι) := pattern l I '' off D l I

variable {D l}

omit [DecidableEq ι] in
lemma pattern_eq {I : Finset ι} {x y : V} :
    pattern l I x = pattern l I y ↔ ∀ i ∈ I, (0 < l i x ↔ 0 < l i y) := by
  simp only [pattern, Finset.ext_iff, mem_filter, and_congr_right_iff]

omit [DecidableEq ι] in
lemma regions_finite (I : Finset ι) : (regions D l I).Finite :=
  I.powerset.finite_toSet.subset <| by
    rintro _ ⟨x, -, rfl⟩
    exact mem_coe.mpr (mem_powerset.mpr (filter_subset _ _))

omit [DecidableEq ι] in
/-- A region is convex. -/
lemma region_convex (hD : Convex ℝ D) (hl : ∀ i, Aff (l i)) {I : Finset ι} {x y : V}
    (hx : x ∈ off D l I) (hy : y ∈ off D l I) (e : pattern l I x = pattern l I y)
    {t : ℝ} (t0 : 0 ≤ t) (t1 : t ≤ 1) :
    x + t • (y - x) ∈ off D l I ∧ pattern l I (x + t • (y - x)) = pattern l I x := by
  have key : ∀ i ∈ I, l i (x + t • (y - x)) ≠ 0 ∧ (0 < l i (x + t • (y - x)) ↔ 0 < l i x) := by
    intro i hi
    have k := pattern_eq.mp e i hi
    rw [(hl i).aff]
    rcases lt_or_gt_of_ne (hx.2 i hi) with p | p
    · have q : l i y < 0 := lt_of_le_of_ne (not_lt.mp fun h => (k.mpr h).not_gt p) (hy.2 i hi)
      have : l i x + t * (l i y - l i x) < 0 := by
        rcases t0.eq_or_lt with rfl | t0
        · simpa using p
        · nlinarith [mul_neg_of_pos_of_neg t0 q]
      exact ⟨this.ne, fun h => by linarith, fun h => by linarith⟩
    · have q := k.mp p
      have : 0 < l i x + t * (l i y - l i x) := by
        rcases t0.eq_or_lt with rfl | t0
        · simpa using p
        · nlinarith [mul_pos t0 q]
      exact ⟨this.ne', fun _ => p, fun _ => this⟩
  exact ⟨⟨hD.add_smul_sub_mem hx.1 hy.1 ⟨t0, t1⟩, fun i hi => (key i hi).1⟩,
    pattern_eq.mpr fun i hi => (key i hi).2⟩

omit [DecidableEq ι] in
/-- A region is open: if a line meets it, there are points of the region on both sides. -/
lemma region_open (hD : IsOpen D) (hl : ∀ i, Aff (l i)) {I : Finset ι} {j : ι} {x v : V}
    (hx : x ∈ off D l I) (h0 : l j x = 0) (hv : l j v ≠ 0) :
    (∃ y ∈ off D l I, pattern l I y = pattern l I x ∧ 0 < l j y) ∧
    ∃ y ∈ off D l I, pattern l I y = pattern l I x ∧ l j y < 0 := by
  have c : Continuous fun t : ℝ => x + t • (v - x) := by fun_prop
  have at0 : x + (0 : ℝ) • (v - x) = x := by simp
  have ev : ∀ᶠ t in nhds (0 : ℝ), x + t • (v - x) ∈ D ∧
      ∀ i ∈ I, 0 < l i x * l i (x + t • (v - x)) := by
    refine (c.continuousAt.eventually_mem (by rw [at0]; exact hD.mem_nhds hx.1)).and ?_
    rw [Filter.eventually_all_finset]
    intro i hi
    have g : Continuous fun t : ℝ => l i x * l i (x + t • (v - x)) :=
      continuous_const.mul ((hl i).cont.comp c)
    refine g.continuousAt.eventually_const_lt ?_
    change 0 < l i x * l i (x + (0 : ℝ) • (v - x))
    rw [at0]
    exact mul_self_pos.mpr (hx.2 i hi)
  obtain ⟨ε, ε0, hε⟩ := Metric.eventually_nhds_iff.mp ev
  have good (t : ℝ) (ht : |t| < ε) : x + t • (v - x) ∈ off D l I ∧
      pattern l I (x + t • (v - x)) = pattern l I x ∧ l j (x + t • (v - x)) = t * l j v := by
    have k := hε (y := t) (by rwa [Real.dist_eq, sub_zero])
    refine ⟨⟨k.1, fun i hi e => ?_⟩, pattern_eq.mpr fun i hi => ?_, ?_⟩
    · have := k.2 i hi; rw [e, mul_zero] at this; exact this.false
    · have := k.2 i hi
      exact ⟨fun h => pos_of_mul_pos_left this h.le, fun h => pos_of_mul_pos_right this h.le⟩
    · rw [(hl j).aff, h0]; ring
  have p := good (ε / 2) (by rw [abs_of_pos (by linarith)]; linarith)
  have m := good (-(ε / 2)) (by rw [abs_neg, abs_of_pos (by linarith)]; linarith)
  rcases lt_or_gt_of_ne hv with hv | hv
  · exact ⟨⟨_, m.1, m.2.1, by rw [m.2.2]; nlinarith⟩, ⟨_, p.1, p.2.1, by rw [p.2.2]; nlinarith⟩⟩
  · exact ⟨⟨_, p.1, p.2.1, by rw [p.2.2]; nlinarith⟩, ⟨_, m.1, m.2.1, by rw [m.2.2]; nlinarith⟩⟩

/-- The part of the line of `j` in `D` is the open segment from `a` to `b`. -/
def IsChord (D : Set V) (f : V → ℝ) (a b : V) : Prop :=
  a ≠ b ∧ ∀ x, (x ∈ D ∧ f x = 0) ↔ ∃ t : ℝ, 0 < t ∧ t < 1 ∧ x = a + t • (b - a)

/-- The points at which the new chord `j` meets the earlier chords. -/
def newPoints (D : Set V) (l : ι → V → ℝ) (I : Finset ι) (j : ι) : Set V :=
  {x | x ∈ D ∧ l j x = 0 ∧ ∃ i ∈ I, l i x = 0}

/-- Step 1. A new chord that meets the earlier chords in `c` different points inside increases
the number of regions by `c + 1`. -/
lemma step1 (hD : Convex ℝ D) (hO : IsOpen D) (hl : ∀ i, Aff (l i)) {I : Finset ι} {j : ι}
    (hj : j ∉ I) {a b : V} (hab : IsChord D (l j) a b) (hv : ∃ v, l j v ≠ 0)
    (hne : ∀ i ∈ I, ¬(l i a = 0 ∧ l i b = 0)) :
    (newPoints D l I j).Finite ∧
    (regions D l (insert j I)).ncard =
      (regions D l I).ncard + ((newPoints D l I j).ncard + 1) := by
  obtain ⟨v, hv⟩ := hv
  -- the old regions that the new chord meets
  let M : Set (Finset ι) := {P | ∃ x ∈ off D l I, l j x = 0 ∧ pattern l I x = P}
  -- The number of these regions is `c + 1`.
  have onChord (i : ι) (t : ℝ) : l i (a + t • (b - a)) = l i a + t * (l i b - l i a) :=
    (hl i).aff a b t
  have inj : Function.Injective fun t : ℝ => a + t • (b - a) := by
    intro s t e
    have e := add_left_cancel e
    exact smul_left_injective ℝ (sub_ne_zero.mpr hab.1.symm) e
  have np : newPoints D l I j =
      (fun t : ℝ => a + t • (b - a)) '' zeros I (fun i => l i a) (fun i => l i b) := by
    ext x
    constructor
    · rintro ⟨hx, h0, i, hi, e⟩
      obtain ⟨t, t0, t1, rfl⟩ := (hab.2 x).mp ⟨hx, h0⟩
      exact ⟨t, ⟨t0, t1, i, hi, by rw [← onChord]; exact e⟩, rfl⟩
    · rintro ⟨t, ⟨t0, t1, i, hi, e⟩, rfl⟩
      have := (hab.2 _).mpr ⟨t, t0, t1, rfl⟩
      exact ⟨this.1, this.2, i, hi, (onChord i t).trans e⟩
  have hM : M = pieces I (fun i => l i a) (fun i => l i b) := by
    ext P
    constructor
    · rintro ⟨x, hx, h0, rfl⟩
      obtain ⟨t, t0, t1, rfl⟩ := (hab.2 x).mp ⟨hx.1, h0⟩
      refine ⟨t, t0, t1, fun i hi => by rw [← onChord]; exact hx.2 i hi, ?_⟩
      simp only [pattern, onChord]
    · rintro ⟨t, t0, t1, h, rfl⟩
      have := (hab.2 _).mpr ⟨t, t0, t1, rfl⟩
      refine ⟨_, ⟨this.1, fun i hi => by rw [onChord]; exact h i hi⟩, this.2, ?_⟩
      simp only [pattern, onChord]
  obtain ⟨fz, cz⟩ := pieces_card I (fun i => l i a) (fun i => l i b) hne
  have cM : M.ncard = (newPoints D l I j).ncard + 1 := by
    rw [hM, cz, np, Set.ncard_image_of_injective _ inj]
  refine ⟨np ▸ fz.image _, ?_⟩
  -- The new regions on the two sides of the new chord.
  let Sn : Set (Finset ι) := {P | ∃ x ∈ off D l I, l j x < 0 ∧ pattern l I x = P}
  let Sp : Set (Finset ι) := {P | ∃ x ∈ off D l I, 0 < l j x ∧ pattern l I x = P}
  have new : regions D l (insert j I) = Sn ∪ insert j '' Sp := by
    have pat (x) : pattern l (insert j I) x =
        if 0 < l j x then insert j (pattern l I x) else pattern l I x := by
      rw [pattern, filter_insert]; rfl
    ext P
    constructor
    · rintro ⟨x, hx, rfl⟩
      have hx' : x ∈ off D l I := ⟨hx.1, fun i hi => hx.2 i (mem_insert_of_mem hi)⟩
      rcases lt_or_gt_of_ne (hx.2 j (mem_insert_self _ _)) with k | k
      · left; rw [pat, ite_eq_right k.not_gt]; exact ⟨x, hx', k, rfl⟩
      · right; rw [pat, ite_eq_left k]; exact ⟨_, ⟨x, hx', k, rfl⟩, rfl⟩
    · have mem (x) (hx : x ∈ off D l I) (h : l j x ≠ 0) : x ∈ off D l (insert j I) := by
        refine ⟨hx.1, fun i hi => ?_⟩
        rcases mem_insert.mp hi with rfl | hi
        exacts [h, hx.2 i hi]
      rintro (⟨x, hx, k, rfl⟩ | ⟨_, ⟨x, hx, k, rfl⟩, rfl⟩)
      · exact ⟨x, mem x hx k.ne, by rw [pat, ite_eq_right k.not_gt]⟩
      · exact ⟨x, mem x hx k.ne', by rw [pat, ite_eq_left k]⟩
  have sub : ∀ P ∈ regions D l I, j ∉ P := by
    rintro _ ⟨x, -, rfl⟩ h
    exact hj (mem_filter.mp h).1
  have s1 : Sn ⊆ regions D l I := by rintro _ ⟨x, hx, -, rfl⟩; exact ⟨x, hx, rfl⟩
  have s2 : Sp ⊆ regions D l I := by rintro _ ⟨x, hx, -, rfl⟩; exact ⟨x, hx, rfl⟩
  have f1 := (regions_finite I).subset s1
  have f2 := (regions_finite I).subset s2
  have dis : Disjoint Sn (insert j '' Sp) := by
    rw [Set.disjoint_left]
    rintro _ h ⟨Q, -, rfl⟩
    exact sub _ (s1 h) (mem_insert_self _ _)
  have injI : Set.InjOn (insert j) Sp := by
    intro P hP Q hQ e
    have := congrArg (fun R : Finset ι => R.erase j) e
    simpa [erase_insert (sub _ (s2 hP)), erase_insert (sub _ (s2 hQ))] using this
  -- Every old region has a point on one of the sides.
  have un : Sn ∪ Sp = regions D l I := by
    refine (Set.union_subset s1 s2).antisymm ?_
    rintro _ ⟨x, hx, rfl⟩
    rcases lt_trichotomy (l j x) 0 with k | k | k
    · exact Or.inl ⟨x, hx, k, rfl⟩
    · obtain ⟨y, hy, e, k⟩ := (region_open hO hl hx k hv).1
      exact Or.inr ⟨y, hy, k, e⟩
    · exact Or.inr ⟨x, hx, k, rfl⟩
  -- It has points on both sides exactly if the new chord meets it.
  have both : Sn ∩ Sp = M := by
    ext P
    constructor
    · rintro ⟨⟨x, hx, kx, rfl⟩, ⟨y, hy, ky, e⟩⟩
      have d : 0 < l j y - l j x := by linarith
      have t0 : 0 ≤ -l j x / (l j y - l j x) := div_nonneg (by linarith) d.le
      have t1 : -l j x / (l j y - l j x) ≤ 1 := by rw [div_le_one d]; linarith
      have r := region_convex hD hl hx hy e.symm t0 t1
      refine ⟨_, r.1, ?_, r.2⟩
      rw [(hl j).aff, div_mul_cancel₀ _ d.ne']; ring
    · rintro ⟨x, hx, k, rfl⟩
      obtain ⟨⟨y, hy, ey, ky⟩, ⟨z, hz, ez, kz⟩⟩ := region_open hO hl hx k hv
      exact ⟨⟨z, hz, kz, ez⟩, ⟨y, hy, ky, ey⟩⟩
  rw [new, Set.ncard_union_eq dis f1 (f2.image _), injI.ncard_image,
    ← Set.ncard_union_add_ncard_inter Sn Sp f1 f2, un, both, cM]

/-- The points of `D` in which two of the chords meet. -/
def meetings (D : Set V) (l : ι → V → ℝ) (I : Finset ι) : Set V :=
  {x | x ∈ D ∧ ∃ i ∈ I, ∃ j ∈ I, i ≠ j ∧ l i x = 0 ∧ l j x = 0}

/-- Step 2, the count. Without chords there is one region. Draw one chord after another. If no
three chords meet in one point, each meeting point is counted once, for the later one of its
chords. -/
lemma count (hD : Convex ℝ D) (hO : IsOpen D) (hN : D.Nonempty) (hl : ∀ i, Aff (l i))
    (I : Finset ι) (a b : ι → V) (hab : ∀ j ∈ I, IsChord D (l j) (a j) (b j))
    (hv : ∀ j ∈ I, ∃ v, l j v ≠ 0)
    (hne : ∀ j ∈ I, ∀ i ∈ I, i ≠ j → ¬(l i (a j) = 0 ∧ l i (b j) = 0))
    (h3 : ∀ x ∈ D, ∀ i ∈ I, ∀ j ∈ I, ∀ k ∈ I, i ≠ j → i ≠ k → j ≠ k →
      ¬(l i x = 0 ∧ l j x = 0 ∧ l k x = 0)) :
    (meetings D l I).Finite ∧
    (regions D l I).ncard = 1 + #I + (meetings D l I).ncard := by
  induction I using Finset.induction_on with
  | empty =>
    obtain ⟨x, hx⟩ := hN
    have m : meetings D l (∅ : Finset ι) = ∅ := by
      ext x; simp [meetings]
    have r : regions D l (∅ : Finset ι) = {∅} := by
      ext P
      constructor
      · rintro ⟨x, -, rfl⟩; rfl
      · rintro rfl; exact ⟨x, ⟨hx, by simp⟩, rfl⟩
    rw [m, r]; simp
  | insert j I hj ih =>
    have up {i} (hi : i ∈ I) : i ∈ insert j I := mem_insert_of_mem hi
    have me := mem_insert_self j I
    obtain ⟨f, e⟩ := ih (fun i hi => hab i (up hi)) (fun i hi => hv i (up hi))
      (fun i hi k hk => hne i (up hi) k (up hk))
      (fun x hx i hi m hm k hk => h3 x hx i (up hi) m (up hm) k (up hk))
    obtain ⟨g, s⟩ := step1 hD hO hl hj (hab j me) (hv j me)
      (fun i hi => hne j me i (up hi) fun k => hj (k ▸ hi))
    have un : meetings D l (insert j I) = meetings D l I ∪ newPoints D l I j := by
      ext x
      constructor
      · rintro ⟨hx, i, hi, k, hk, n, ei, ek⟩
        rcases mem_insert.mp hi with hi | hi <;> rcases mem_insert.mp hk with hk | hk
        · exact (n (hi.trans hk.symm)).elim
        · exact Or.inr ⟨hx, hi ▸ ei, k, hk, ek⟩
        · exact Or.inr ⟨hx, hk ▸ ek, i, hi, ei⟩
        · exact Or.inl ⟨hx, i, hi, k, hk, n, ei, ek⟩
      · rintro (⟨hx, i, hi, k, hk, r⟩ | ⟨hx, e, i, hi, r⟩)
        · exact ⟨hx, i, up hi, k, up hk, r⟩
        · exact ⟨hx, i, up hi, j, me, fun k => hj (k ▸ hi), r, e⟩
    have dis : Disjoint (meetings D l I) (newPoints D l I j) := by
      rw [Set.disjoint_left]
      rintro x ⟨hx, i, hi, k, hk, n, ei, ek⟩ ⟨-, e, -⟩
      exact h3 x hx i (up hi) k (up hk) j me n (fun h => hj (h ▸ hi)) (fun h => hj (h ▸ hk))
        ⟨ei, ek, e⟩
    refine ⟨un ▸ f.union g, ?_⟩
    rw [s, e, un, Set.ncard_union_eq dis f g, card_insert_of_notMem hj]
    ring

end Plane

end Arche.Lessons.Next.N7Moves.RegionsCut
