import Arche.Lessons.Rigidity.Triangles

namespace Arche.Lessons.Rigidity.BolyaiGerwien
open Set MeasureTheory Dissection Rectangles Triangles

/-- The area of a rectangle. -/
lemma areaRect (s : ℝ) : volume (rect 1 s) = ENNReal.ofReal s := by
  have eq : rect 1 s = (WithLp.ofLp : Plane → Fin 2 → ℝ) ⁻¹' Icc ![0, 0] ![1, s] := by
    ext x
    rw [memRect]
    simp [Pi.le_def, Fin.forall_fin_two]
    tauto
  rw [eq, (PiLp.volume_preserving_ofLp (Fin 2)).measure_preimage
    measurableSet_Icc.nullMeasurableSet, Real.volume_Icc_pi]
  simp

/-- The rectangle of width `1` between the heights `u` and `u + s`. -/
lemma memSlab {u s : ℝ} {x : Plane} : x ∈ shift 0 u '' rect 1 s ↔
    0 ≤ x 0 ∧ x 0 ≤ 1 ∧ u ≤ x 1 ∧ x 1 ≤ u + s := by
  rw [rect, memShift]
  simp [add_comm]

/-- Put rectangles of width `1` on top of each other. -/
lemma stack {k : ℕ} (hk : 0 < k) {T : Fin k → Set Plane} {s : Fin k → ℝ} (hs : ∀ i, 0 < s i)
    (h : ∀ i, Equidec (T i) (rect 1 (s i))) (no : ∀ i j, i ≠ j → NonOverlap (T i) (T j)) :
    Equidec (⋃ i, T i) (rect 1 (∑ i, s i)) := by
  -- the height at which the `i`-th rectangle begins
  let t : ℕ → ℝ := fun i => if h : i < k then s ⟨i, h⟩ else 1
  let u : ℕ → ℝ := fun i => ∑ j ∈ Finset.range i, t j
  have t0 : ∀ i, 0 < t i := fun i => by
    simp only [t]; split_ifs with h
    exacts [hs _, one_pos]
  have ts (i : Fin k) : t i = s i := by simp [t]
  have us (i : ℕ) : u (i + 1) = u i + t i := Finset.sum_range_succ _ _
  have mono : Monotone u := monotone_nat_of_le_succ fun i => by linarith [us i, t0 i]
  have top : u k = ∑ i, s i := by
    simp only [u, ← Fin.sum_univ_eq_sum_range, ts]
  have cov : ∀ n, 0 < n → ∀ y, 0 ≤ y → y ≤ u n → ∃ i < n, u i ≤ y ∧ y ≤ u (i + 1) := by
    intro n hn
    induction n, hn using Nat.le_induction with
    | base => exact fun y h1 h2 => ⟨0, one_pos, by simpa [u] using h1, h2⟩
    | succ n _ ih =>
      intro y h1 h2
      rcases le_total y (u n) with a | a
      · obtain ⟨i, hi, h⟩ := ih y h1 a
        exact ⟨i, by omega, h⟩
      · exact ⟨n, by omega, a, h2⟩
  have eq : rect 1 (∑ i, s i) = ⋃ i : Fin k, shift 0 (u i) '' rect 1 (s i) := by
    ext x
    simp only [mem_iUnion, memSlab, memRect]
    constructor
    · rintro ⟨h1, h2, h3, h4⟩
      obtain ⟨i, hi, a, b⟩ := cov k hk (x 1) h3 (top ▸ h4)
      exact ⟨⟨i, hi⟩, h1, h2, a, by rw [← ts, ← us]; exact b⟩
    · rintro ⟨i, h1, h2, h3, h4⟩
      have a : 0 ≤ u i := by simpa [u] using mono (Nat.zero_le i)
      have b := mono (Nat.succ_le_of_lt i.2)
      rw [Nat.succ_eq_add_one, us, ts, top] at b
      exact ⟨h1, h2, by linarith, by linarith⟩
  have sep : ∀ i j : Fin k, i < j →
      NonOverlap (shift 0 (u i) '' rect 1 (s i)) (shift 0 (u j) '' rect 1 (s j)) := by
    intro i j ij
    refine apart 0 1 (u j) (by simp) (fun x hx => ?_) (fun x hx => ?_)
    · have a := mono (Nat.succ_le_of_lt (Fin.lt_def.mp ij))
      rw [Nat.succ_eq_add_one, us, ts] at a
      linarith [(memSlab.mp hx).2.2.2]
    · linarith [(memSlab.mp hx).2.2.1]
  rw [eq]
  refine Dissection.union (fun i => Dissection.trans (h i)
    (congruent (rectPiece one_pos (hs i)) _)) no fun i j ij => ?_
  rcases lt_or_gt_of_ne ij with h | h
  exacts [sep i j h, (sep j i h).symm]

/-- Step 4: a nonempty polygonal set with the area `S` is equidecomposable with
`[0, 1] × [0, S]`. -/
lemma toWidthOne {P : Set Plane} (hP : IsPolygonal P) (ne : P.Nonempty) :
    ∃ S, 0 < S ∧ volume P = ENNReal.ofReal S ∧ Equidec P (rect 1 S) := by
  -- `P` is a union of triangles, no two of which overlap
  obtain ⟨m, p, hp, no, rfl⟩ := hP
  obtain ⟨ι, f, T, hT, no, u⟩ := Divided.sigma (fun i => pieceDivided (hp i)) no
  obtain ⟨k, ⟨e⟩⟩ := Finite.exists_equiv_fin ι
  choose s hs h using fun i => triangleRect (hT i).1
  have u' : ⋃ i, T i = ⋃ i, T (e.symm i) := (e.symm.surjective.iUnion_comp T).symm
  rw [u, u'] at ne ⊢
  obtain ⟨x, hx⟩ := ne
  obtain ⟨i, -⟩ := mem_iUnion.mp hx
  have hk : 0 < k := i.pos
  have st := stack hk (fun i => hs (e.symm i)) (fun i => h (e.symm i))
    fun i j ij => no _ _ (by simpa)
  have pos : 0 < ∑ i, s (e.symm i) := Finset.sum_pos (fun i _ => hs _) ⟨i, Finset.mem_univ _⟩
  exact ⟨_, pos, (areaEq st).trans (areaRect _), st⟩

/-- geo.rigidity.bolyai-gerwien.proof. -/
theorem bolyaiGerwien {P Q : Set Plane} (hP : IsPolygonal P) (hQ : IsPolygonal Q)
    (neP : P.Nonempty) (neQ : Q.Nonempty) : Equidec P Q ↔ volume P = volume Q := by
  refine ⟨areaEq, fun h => ?_⟩
  obtain ⟨S, S0, a, hS⟩ := toWidthOne hP neP
  obtain ⟨S', S0', a', hS'⟩ := toWidthOne hQ neQ
  rw [a, a', ENNReal.ofReal_eq_ofReal_iff S0.le S0'.le] at h
  subst h
  exact Dissection.trans hS (Dissection.symm hS')

end Arche.Lessons.Rigidity.BolyaiGerwien
