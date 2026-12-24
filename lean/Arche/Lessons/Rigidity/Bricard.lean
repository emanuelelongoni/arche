import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic

namespace Arche.Lessons.Rigidity.Bricard
open Set Filter Topology

abbrev Space := EuclideanSpace ℝ (Fin 3)

noncomputable def r (t : ℝ) : ℝ := √(9 - t ^ 2)
noncomputable def s (t : ℝ) : ℝ := √(4 - t ^ 2)
noncomputable def c (t : ℝ) : ℝ := 3 * √(1 - 1 / t ^ 2)

noncomputable def A (t : ℝ) : Space := !₂[(r t + s t) / 2, 0, t / 2 - r t * s t / (2 * t)]
noncomputable def B (t : ℝ) : Space := !₂[(r t - s t) / 2, 0, -(t / 2) - r t * s t / (2 * t)]
noncomputable def C (t : ℝ) : Space := !₂[0, c t, 0]

/-- The map that changes the signs of the first two coordinates. -/
def turn (x : Space) : Space := !₂[-x 0, -x 1, x 2]

/-- The six corners. The first entry names the pair (`0`, `1`, `2` for `A`, `B`, `C`),
the second one is `true` for the corners with a dash. -/
noncomputable def corner (t : ℝ) : Fin 3 × Bool → Space
  | (0, false) => A t
  | (1, false) => B t
  | (2, false) => C t
  | (0, true) => turn (A t)
  | (1, true) => turn (B t)
  | (2, true) => turn (C t)

/-- The edges: all pairs of corners except the three pairs `AA'`, `BB'`, `CC'`. -/
def edges : Finset (Sym2 (Fin 3 × Bool)) :=
  (Finset.univ.filter fun p : (Fin 3 × Bool) × (Fin 3 × Bool) => p.1.1 ≠ p.2.1).image
    fun p => s(p.1, p.2)

lemma distSq (x y : Space) :
    dist x y ^ 2 = (x 0 - y 0) ^ 2 + (x 1 - y 1) ^ 2 + (x 2 - y 2) ^ 2 := by
  rw [EuclideanSpace.dist_eq, Real.sq_sqrt (by positivity)]
  simp [Fin.sum_univ_three, Real.dist_eq, sq_abs]

lemma distOfSq {x y : Space} {l : ℝ} (hl : 0 ≤ l)
    (h : (x 0 - y 0) ^ 2 + (x 1 - y 1) ^ 2 + (x 2 - y 2) ^ 2 = l ^ 2) : dist x y = l := by
  rw [← distSq] at h
  exact (sq_eq_sq₀ dist_nonneg hl).mp h

/-- The turn keeps distances. -/
lemma turnDist (x y : Space) : dist (turn x) (turn y) = dist x y := by
  apply distOfSq dist_nonneg
  rw [distSq]; simp [turn]; ring

lemma turnTurn (x : Space) : turn (turn x) = x := by
  ext i; fin_cases i <;> simp [turn]

section
variable {t : ℝ} (h1 : 1 < t) (h2 : t < 2)
include h1 h2

lemma rSq : r t ^ 2 = 9 - t ^ 2 := Real.sq_sqrt (by nlinarith)
lemma sSq : s t ^ 2 = 4 - t ^ 2 := Real.sq_sqrt (by nlinarith)
omit h2 in
lemma cSq : c t ^ 2 = 9 - 9 / t ^ 2 := by
  have : 1 / t ^ 2 ≤ 1 := by rw [div_le_one (by positivity)]; nlinarith
  rw [c, mul_pow, Real.sq_sqrt (by linarith)]; ring
lemma sPos : 0 < s t := Real.sqrt_pos.mpr (by nlinarith)
lemma sLtR : s t < r t := Real.sqrt_lt_sqrt (by nlinarith) (by linarith)
omit h2 in
lemma cPos : 0 < c t := by
  have : 1 / t ^ 2 < 1 := by rw [div_lt_one (by positivity)]; nlinarith
  exact mul_pos (by norm_num) (Real.sqrt_pos.mpr (by linarith))

/-- Step 1, the edge `AB`. -/
lemma distAB : dist (A t) (B t) = 2 := by
  apply distOfSq (by norm_num)
  have := sSq h1 h2
  simp [A, B]; linear_combination this

/-- Step 1, the edge `AB'`. -/
lemma distAB' : dist (A t) (turn (B t)) = 3 := by
  apply distOfSq (by norm_num)
  have := rSq h1 h2
  simp [A, B, turn]; linear_combination this

/-- Step 2: the points `A` and `B` have the squared distance `9/t²` from the origin. -/
lemma onCircle : ((r t + s t) / 2) ^ 2 + (t / 2 - r t * s t / (2 * t)) ^ 2 = 9 / t ^ 2 ∧
    ((r t - s t) / 2) ^ 2 + (-(t / 2) - r t * s t / (2 * t)) ^ 2 = 9 / t ^ 2 := by
  have hr := rSq h1 h2
  have hs := sSq h1 h2
  have t0 : t ≠ 0 := by linarith
  have rs : r t ^ 2 * s t ^ 2 = 36 - 13 * t ^ 2 + t ^ 4 := by rw [hr, hs]; ring
  have sum : (r t ^ 2 + s t ^ 2 + t ^ 2 + r t ^ 2 * s t ^ 2 / t ^ 2) / 4 = 9 / t ^ 2 := by
    rw [rs, hr, hs]; field_simp; ring
  constructor <;> rw [← sum] <;> field_simp <;> ring

omit h2 in
/-- Step 2: a point `(0, ±c, 0)` has the distance `3` from each point of the circle. -/
lemma distC {x : Space} (x1 : x 1 = 0) (hx : x 0 ^ 2 + x 2 ^ 2 = 9 / t ^ 2) :
    dist x (C t) = 3 ∧ dist x (turn (C t)) = 3 := by
  have hc := cSq h1
  constructor <;> apply distOfSq (by norm_num) <;> simp [C, turn, x1] <;>
    linear_combination hx + hc

lemma distances :
    dist (A t) (B t) = 2 ∧ dist (A t) (turn (B t)) = 3 ∧
    dist (A t) (C t) = 3 ∧ dist (A t) (turn (C t)) = 3 ∧
    dist (B t) (C t) = 3 ∧ dist (B t) (turn (C t)) = 3 := by
  obtain ⟨ha, hb⟩ := onCircle h1 h2
  have a := distC h1 (x := A t) (by simp [A]) (by simpa [A] using ha)
  have b := distC h1 (x := B t) (by simp [B]) (by simpa [B] using hb)
  exact ⟨distAB h1 h2, distAB' h1 h2, a.1, a.2, b.1, b.2⟩

/-- Step 3: the distance `AA'` is `r + s`. -/
lemma distAA' : dist (A t) (turn (A t)) = r t + s t := by
  have := sPos h1 h2
  have := sLtR h1 h2
  apply distOfSq (by linarith)
  simp [A, turn]

/-- Step 4: the corners are different. -/
lemma cornerInjective : Function.Injective (corner t) := by
  have hs := sPos h1 h2
  have hr := sLtR h1 h2
  have hc := cPos h1
  rintro ⟨i, e⟩ ⟨j, f⟩ h
  have x := congrArg (fun p : Space => p 0) h
  have y := congrArg (fun p : Space => p 1) h
  fin_cases i <;> fin_cases j <;> cases e <;> cases f <;>
    first
    | rfl
    | (exfalso; simp [corner, A, B, C, turn] at x y; linarith)

/-- Step 4: the edges `AB'` and `A'B` cross at `X`, and only there. -/
lemma crossing : ∃ X, X ∈ openSegment ℝ (A t) (turn (B t)) ∧
    X ∈ openSegment ℝ (turn (A t)) (B t) ∧
    segment ℝ (A t) (turn (B t)) ∩ segment ℝ (turn (A t)) (B t) = {X} := by
  have hs := sPos h1 h2
  have hr := sLtR h1 h2
  have t0 : t ≠ 0 := by linarith
  obtain ⟨a, ha⟩ : ∃ a, a = (r t + s t) / 2 := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b, b = (r t - s t) / 2 := ⟨_, rfl⟩
  have b0 : 0 < b := by linarith
  have a0 : 0 < a := by linarith
  have ab : a + b ≠ 0 := by positivity
  let X := (b / (a + b)) • A t + (a / (a + b)) • turn (B t)
  -- `X` has the first coordinate `0`, so the turn does not change it
  have fixed : turn X = X := by
    ext i; fin_cases i <;> simp [X, turn, A, B, ← ha, ← hb]
    field_simp
  have other : X = (b / (a + b)) • turn (A t) + (a / (a + b)) • B t := by
    rw [← fixed]
    ext i; fin_cases i <;> simp [X, turn]
    all_goals ring
  have w : b / (a + b) + a / (a + b) = 1 := by field_simp; ring
  have m1 : X ∈ openSegment ℝ (A t) (turn (B t)) :=
    ⟨_, _, by positivity, by positivity, w, rfl⟩
  have m2 : X ∈ openSegment ℝ (turn (A t)) (B t) :=
    ⟨_, _, by positivity, by positivity, w, other.symm⟩
  refine ⟨X, m1, m2, Subset.antisymm ?_ (singleton_subset_iff.mpr
    ⟨openSegment_subset_segment _ _ _ m1, openSegment_subset_segment _ _ _ m2⟩)⟩
  rintro y ⟨⟨p, q, _, _, pq, hy⟩, ⟨p', q', _, _, pq', hy'⟩⟩
  have e := hy.trans hy'.symm
  have e0 := congrArg (fun p : Space => p 0) e
  have e2 := congrArg (fun p : Space => p 2) e
  simp [turn, A, B, ← ha, ← hb] at e0 e2
  have q1 : q = 1 - p := by linarith
  have q1' : q' = 1 - p' := by linarith
  subst q1 q1'
  have pp : p = p' := by
    have : (p - p') * t = 0 := by linear_combination e2
    rcases mul_eq_zero.mp this with h | h
    · linarith
    · exact absurd h t0
  subst pp
  have hp : p = b / (a + b) := by rw [eq_div_iff ab]; linarith
  have hq : 1 - p = a / (a + b) := by rw [hp]; field_simp; ring
  rw [mem_singleton_iff, ← hy, hq, hp]
end

/-- Each corner moves continuously for `1 < t < 2`. -/
lemma cornerContinuousOn (v : Fin 3 × Bool) : ContinuousOn (fun t => corner t v) (Ioo 1 2) := by
  have t0 : ∀ t ∈ Ioo (1 : ℝ) 2, t ≠ 0 := fun t ht => by linarith [ht.1]
  have t2 : ∀ t ∈ Ioo (1 : ℝ) 2, 2 * t ≠ 0 := fun t ht => mul_ne_zero two_ne_zero (t0 t ht)
  have sq0 : ∀ t ∈ Ioo (1 : ℝ) 2, t ^ 2 ≠ 0 := fun t ht => pow_ne_zero 2 (t0 t ht)
  have hr : Continuous r := by unfold r; fun_prop
  have hs : Continuous s := by unfold s; fun_prop
  have hc : ContinuousOn c (Ioo 1 2) := by unfold c; fun_prop (disch := assumption)
  have ht : Continuous turn := by unfold turn; fun_prop
  have hA : ContinuousOn A (Ioo 1 2) := by
    refine (PiLp.continuous_toLp 2 _).comp_continuousOn (continuousOn_pi.mpr fun i => ?_)
    fin_cases i <;> simp <;> fun_prop (disch := assumption)
  have hB : ContinuousOn B (Ioo 1 2) := by
    refine (PiLp.continuous_toLp 2 _).comp_continuousOn (continuousOn_pi.mpr fun i => ?_)
    fin_cases i <;> simp <;> fun_prop (disch := assumption)
  have hC : ContinuousOn C (Ioo 1 2) := by
    refine (PiLp.continuous_toLp 2 _).comp_continuousOn (continuousOn_pi.mpr fun i => ?_)
    fin_cases i <;> simp <;> fun_prop (disch := assumption)
  obtain ⟨i, e⟩ := v
  fin_cases i <;> cases e
  exacts [hA, ht.comp_continuousOn hA, hB, ht.comp_continuousOn hB, hC, ht.comp_continuousOn hC]

/-- Step 3: the distance `AA'` decreases strictly, with the limits `√8 + √3` and `√5`. -/
lemma shape : StrictAntiOn (fun t => dist (A t) (turn (A t))) (Ioo 1 2) ∧
    Tendsto (fun t => dist (A t) (turn (A t))) (𝓝[Ioo 1 2] 1) (𝓝 (√8 + √3)) ∧
    Tendsto (fun t => dist (A t) (turn (A t))) (𝓝[Ioo 1 2] 2) (𝓝 √5) := by
  have cont : Continuous fun t => r t + s t := by unfold r s; fun_prop
  have eq : EqOn (fun t => dist (A t) (turn (A t))) (fun t => r t + s t) (Ioo 1 2) :=
    fun t ht => distAA' ht.1 ht.2
  refine ⟨?_, ?_, ?_⟩
  · intro x hx y hy xy
    simp only [distAA' hx.1 hx.2, distAA' hy.1 hy.2]
    have sq : x ^ 2 < y ^ 2 := by nlinarith [hx.1]
    exact add_lt_add (Real.sqrt_lt_sqrt (by nlinarith [hy.1, hy.2]) (by linarith))
      (Real.sqrt_lt_sqrt (by nlinarith [hy.1, hy.2]) (by linarith))
  · have := (cont.tendsto 1).mono_left (nhdsWithin_le_nhds (s := Ioo 1 2))
    refine (this.congr' (eventually_nhdsWithin_of_forall fun t ht => (eq ht).symm)).trans
      (le_of_eq (congrArg 𝓝 ?_))
    norm_num [r, s]
  · have := (cont.tendsto 2).mono_left (nhdsWithin_le_nhds (s := Ioo 1 2))
    refine (this.congr' (eventually_nhdsWithin_of_forall fun t ht => (eq ht).symm)).trans
      (le_of_eq (congrArg 𝓝 ?_))
    norm_num [r, s]

/-- geo.rigidity.bricard.proof. The first four parts are (a): there are twelve edges, two of
them have the length `2` and the other ten the length `3`, and a face with the corners
`A` or `A'`, `B` or `B'`, `C` or `C'` has the sides `2, 3, 3` or `3, 3, 3`, four times each.
Then follow the continuity of the motion of each corner, (b) and (c). -/
theorem bricard :
    edges.card = 12 ∧
    (∀ v w, s(v, w) ∈ edges ↔ v.1 ≠ w.1) ∧
    (∀ t, 1 < t → t < 2 → ∀ v w, s(v, w) ∈ edges → dist (corner t v) (corner t w) =
      if s(v, w) = s((0, false), (1, false)) ∨ s(v, w) = s((0, true), (1, true))
      then 2 else 3) ∧
    (∀ t, 1 < t → t < 2 → ∀ e f g,
      dist (corner t (0, e)) (corner t (1, f)) = (if e = f then 2 else 3) ∧
      dist (corner t (0, e)) (corner t (2, g)) = 3 ∧
      dist (corner t (1, f)) (corner t (2, g)) = 3) ∧
    ((Finset.univ.filter fun p : Bool × Bool × Bool => p.1 = p.2.1).card = 4 ∧
      (Finset.univ.filter fun p : Bool × Bool × Bool => p.1 ≠ p.2.1).card = 4) ∧
    (∀ v, ContinuousOn (fun t => corner t v) (Ioo 1 2)) ∧
    (StrictAntiOn (fun t => dist (corner t (0, false)) (corner t (0, true))) (Ioo 1 2) ∧
      Tendsto (fun t => dist (corner t (0, false)) (corner t (0, true)))
        (𝓝[Ioo 1 2] 1) (𝓝 (√8 + √3)) ∧
      Tendsto (fun t => dist (corner t (0, false)) (corner t (0, true)))
        (𝓝[Ioo 1 2] 2) (𝓝 √5)) ∧
    (∀ t, 1 < t → t < 2 → Function.Injective (corner t) ∧
      ∃ X, X ∈ openSegment ℝ (corner t (0, false)) (corner t (1, true)) ∧
        X ∈ openSegment ℝ (corner t (0, true)) (corner t (1, false)) ∧
        segment ℝ (corner t (0, false)) (corner t (1, true)) ∩
          segment ℝ (corner t (0, true)) (corner t (1, false)) = {X}) := by
  have mem : ∀ v w, s(v, w) ∈ edges ↔ v.1 ≠ w.1 := by decide
  have faces : ∀ t, 1 < t → t < 2 → ∀ e f g,
      dist (corner t (0, e)) (corner t (1, f)) = (if e = f then 2 else 3) ∧
      dist (corner t (0, e)) (corner t (2, g)) = 3 ∧
      dist (corner t (1, f)) (corner t (2, g)) = 3 := by
    intro t h1 h2 e f g
    obtain ⟨d1, d2, d3, d4, d5, d6⟩ := distances h1 h2
    -- the turn exchanges the corners with and without a dash
    have flip (x y : Space) : dist (turn x) y = dist x (turn y) := by
      rw [← turnDist, turnTurn]
    cases e <;> cases f <;> cases g <;>
      simp [corner, flip, turnTurn, d1, d2, d3, d4, d5, d6]
  refine ⟨by decide, mem, ?_, faces, ⟨by decide, by decide⟩, cornerContinuousOn, shape,
    fun t h1 h2 => ⟨cornerInjective h1 h2, crossing h1 h2⟩⟩
  intro t h1 h2 v w h
  have ne := (mem v w).mp h
  have key := faces t h1 h2
  obtain ⟨i, e⟩ := v
  obtain ⟨j, f⟩ := w
  fin_cases i <;> fin_cases j <;> try exact absurd rfl ne
  · have := (key e f f).1; cases e <;> cases f <;> simpa using this
  · simpa using (key e e f).2.1
  · have := (key f e e).1; rw [dist_comm] at this; cases e <;> cases f <;> simpa using this
  · simpa using (key e e f).2.2
  · have := (key f f e).2.1; rw [dist_comm] at this; simpa using this
  · have := (key f f e).2.2; rw [dist_comm] at this; simpa using this

end Arche.Lessons.Rigidity.Bricard
