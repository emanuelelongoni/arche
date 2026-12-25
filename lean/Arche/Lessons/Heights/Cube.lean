import Arche.Lessons.Heights.Shared
import Arche.Lessons.Heights.Tree

/-!
# Six walks around a cube

The solution of `x.comb.heights.cube`. The corners are the points of `{0, 1}³`. The six faces are
walked around counterclockwise as seen from outside, which `outward` checks with a cross product.
-/

namespace Arche.Lessons.Heights.Cube

open Arche.Lessons.Heights.Basic Arche.Lessons.Heights.Shared

variable {A : Type*} [AddCommGroup A]

/-- The corners of the cube, by their three coordinates. -/
abbrev Corner := Fin 2 × Fin 2 × Fin 2

/-- The corners and edges of the cube: neighbours differ in exactly one coordinate. -/
def cube : SimpleGraph Corner where
  Adj u v := (u.1 ≠ v.1 ∧ u.2.1 = v.2.1 ∧ u.2.2 = v.2.2) ∨
    (u.1 = v.1 ∧ u.2.1 ≠ v.2.1 ∧ u.2.2 = v.2.2) ∨ (u.1 = v.1 ∧ u.2.1 = v.2.1 ∧ u.2.2 ≠ v.2.2)
  symm := ⟨by decide⟩
  loopless := ⟨by decide⟩

instance : DecidableRel cube.Adj := fun u v => by unfold cube; infer_instance

/-- The corners `0, 1, 2, 3` around the bottom, counterclockwise as seen from above. -/
abbrev bot : Fin 4 → Corner := ![(0, 0, 0), (1, 0, 0), (1, 1, 0), (0, 1, 0)]

/-- The corners `0', 1', 2', 3'` above them. -/
abbrev top : Fin 4 → Corner := ![(0, 0, 1), (1, 0, 1), (1, 1, 1), (0, 1, 1)]

/-- The four corners of each face in the order of the walk: the bottom, the top, and the four side
faces. -/
def face : Fin 6 → Fin 4 → Corner :=
  ![![bot 0, bot 3, bot 2, bot 1], ![top 0, top 1, top 2, top 3],
    ![bot 0, bot 1, top 1, top 0], ![bot 1, bot 2, top 2, top 1],
    ![bot 2, bot 3, top 3, top 2], ![bot 3, bot 0, top 0, top 3]]

lemma sides : ∀ f, cube.Adj (face f 0) (face f 1) ∧ cube.Adj (face f 1) (face f 2) ∧
    cube.Adj (face f 2) (face f 3) ∧ cube.Adj (face f 3) (face f 0) := by decide

/-- The walk once around a face. -/
def round (f : Fin 6) : cube.Walk (face f 0) (face f 0) :=
  .cons (sides f).1 (.cons (sides f).2.1 (.cons (sides f).2.2.1 (.cons (sides f).2.2.2 .nil)))

/-- The coordinates as integers. -/
def pos (u : Corner) : Fin 3 → ℤ := ![(u.1 : ℕ), (u.2.1 : ℕ), (u.2.2 : ℕ)]

/-- The cross product of the first two steps around a face. -/
def normal (f : Fin 6) : Fin 3 → ℤ :=
  let a := fun i => pos (face f 1) i - pos (face f 0) i
  let b := fun i => pos (face f 2) i - pos (face f 1) i
  ![a 1 * b 2 - a 2 * b 1, a 2 * b 0 - a 0 * b 2, a 0 * b 1 - a 1 * b 0]

/-- The six walks go around the six faces counterclockwise as seen from outside: the cross product
of the first two steps points out of the cube, that is, among all corners exactly those of the face
are farthest in this direction. The six directions are different. -/
theorem outward : (∀ f u, (∃ i, u = face f i) ↔
      ∀ v, ∑ i, normal f i * pos v i ≤ ∑ i, normal f i * pos u i) ∧
    ∀ f g, normal f = normal g → f = g := by decide

/-- Step 1: the six sums add up to `0`, since each edge is taken once in each direction. -/
lemma six {d : Corner → Corner → A} (hd : IsDiff cube d) : ∑ f, sum d (round f) = 0 := by
  have b : ∀ u v, cube.Adj u v → d v u = -d u v := hd
  simp only [Fin.sum_univ_six, round, sum_cons, sum_nil]
  simp only [face, Matrix.cons_val]
  rw [b (0, 0, 0) (0, 1, 0) (by decide), b (0, 1, 0) (1, 1, 0) (by decide),
    b (1, 1, 0) (1, 0, 0) (by decide), b (1, 0, 0) (0, 0, 0) (by decide),
    b (0, 0, 1) (1, 0, 1) (by decide), b (1, 0, 1) (1, 1, 1) (by decide),
    b (1, 1, 1) (0, 1, 1) (by decide), b (0, 1, 1) (0, 0, 1) (by decide),
    b (0, 0, 0) (0, 0, 1) (by decide), b (1, 0, 0) (1, 0, 1) (by decide),
    b (1, 1, 0) (1, 1, 1) (by decide), b (0, 1, 0) (0, 1, 1) (by decide)]
  abel

/-- Step 2, the heights: along the bottom, and then upwards. -/
def height (d : Corner → Corner → A) (u : Corner) : A :=
  let h : Fin 2 → Fin 2 → A := ![![0, d (bot 0) (bot 1) + d (bot 1) (bot 2) + d (bot 2) (bot 3)],
    ![d (bot 0) (bot 1), d (bot 0) (bot 1) + d (bot 1) (bot 2)]]
  if u.2.2 = 0 then h u.1 u.2.1 else h u.1 u.2.1 + d (u.1, u.2.1, 0) (u.1, u.2.1, 1)

/-- The twelve edges, each in one direction: around the bottom, around the top, and upwards. -/
def Forward (u v : Corner) : Prop :=
  ∃ i, (u = bot i ∧ v = bot (i + 1)) ∨ (u = top i ∧ v = top (i + 1)) ∨ (u = bot i ∧ v = top i)

instance (u v : Corner) : Decidable (Forward u v) := by unfold Forward; infer_instance

lemma forward_or_back : ∀ u v, cube.Adj u v → Forward u v ∨ Forward v u := by decide

/-- Step 2: if five of the sums are `0`, then `d` comes from heights. -/
lemma five {d : Corner → Corner → A} (hd : IsDiff cube d) (g : Fin 6)
    (H : ∀ f, f ≠ g → sum d (round f) = 0) : FromHeights cube d := by
  -- all six are `0`
  have all : ∀ f, sum d (round f) = 0 := by
    intro f
    by_cases h : f = g
    · have := six hd
      rw [Finset.sum_eq_single g (fun f _ hf => H f hf) (by simp)] at this
      rwa [h]
    · exact H f h
  have b : ∀ u v, cube.Adj u v → d v u = -d u v := hd
  -- the four edges of the bottom
  have e0 : d (bot 0) (bot 1) = height d (bot 1) - height d (bot 0) := by simp [height]
  have e1 : d (bot 1) (bot 2) = height d (bot 2) - height d (bot 1) := by simp [height]
  have e2 : d (bot 2) (bot 3) = height d (bot 3) - height d (bot 2) := by simp [height]
  have e3 : d (bot 3) (bot 0) = height d (bot 0) - height d (bot 3) := by
    have s := all 0
    simp only [round, sum_cons, sum_nil] at s
    change d (bot 0) (bot 3) + (d (bot 3) (bot 2) + (d (bot 2) (bot 1) + (d (bot 1) (bot 0) + 0)))
      = 0 at s
    rw [b (bot 3) (bot 0) (by decide), b (bot 2) (bot 3) (by decide),
      b (bot 1) (bot 2) (by decide), b (bot 0) (bot 1) (by decide), e0, e1, e2] at s
    rw [← sub_eq_zero, ← neg_eq_zero, ← s]
    abel
  -- the vertical edges
  have v : ∀ i, d (bot i) (top i) = height d (top i) - height d (bot i) := by
    intro i
    fin_cases i <;> simp [height]
  -- the upper edges, by the side faces
  have side : ∀ i j, cube.Adj (bot j) (top j) → cube.Adj (bot i) (top i) →
      cube.Adj (top i) (top j) → d (bot i) (bot j) = height d (bot j) - height d (bot i) →
      d (bot i) (bot j) + (d (bot j) (top j) + (d (top j) (top i) + (d (top i) (bot i) + 0))) = 0 →
      d (top i) (top j) = height d (top j) - height d (top i) := by
    intro i j _ hi t e s
    rw [b _ _ t, b _ _ hi, e, v i, v j] at s
    rw [← sub_eq_zero, ← neg_eq_zero, ← s]
    abel
  have t0 := side 0 1 (by decide) (by decide) (by decide) e0 (all 2)
  have t1 := side 1 2 (by decide) (by decide) (by decide) e1 (all 3)
  have t2 := side 2 3 (by decide) (by decide) (by decide) e2 (all 4)
  have t3 := side 3 0 (by decide) (by decide) (by decide) e3 (all 5)
  refine ⟨height d, ?_⟩
  -- all edges, in one direction or the other
  have right : ∀ u v, Forward u v → d u v = height d v - height d u := by
    rintro u w ⟨i, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
    · fin_cases i
      exacts [e0, e1, e2, e3]
    · fin_cases i
      exacts [t0, t1, t2, t3]
    · exact v i
  intro u w e
  rcases forward_or_back u w e with h | h
  · exact right u w h
  · rw [b _ _ e.symm, right w u h, neg_sub]

/-- The integer differences that are `1` from `a` to `b`, `-1` back, and `0` elsewhere. -/
def edge (a b u v : Corner) : ℤ :=
  if u = a ∧ v = b then 1 else if u = b ∧ v = a then -1 else 0

/-- Step 4: for each face `F'` other than the bottom `F`, integer differences with the sum `1` around
`F'`, `-1` around `F` and `0` around the four others. A side face shares an edge with `F`. For the
top the front face `F''` shares an edge with both. -/
def pair : Fin 5 → Corner → Corner → ℤ :=
  ![fun u v => edge (top 0) (top 1) u v + edge (bot 0) (bot 1) u v,
    edge (bot 0) (bot 1), edge (bot 1) (bot 2), edge (bot 2) (bot 3), edge (bot 3) (bot 0)]

lemma pair_isDiff : ∀ g, IsDiff cube (pair g) := by unfold IsDiff; decide

lemma pair_round : ∀ g f, sum (pair g) (round f) =
    if f = g.succ then 1 else if f = 0 then -1 else 0 := by decide

/-- Step 4: which sums occur. -/
lemma occur (s : Fin 6 → A) :
    (∃ d : Corner → Corner → A, IsDiff cube d ∧ ∀ f, sum d (round f) = s f) ↔ ∑ f, s f = 0 := by
  constructor
  · rintro ⟨d, hd, h⟩
    simpa only [h] using six hd
  · intro h
    refine ⟨fun u v => ∑ g : Fin 5, pair g u v • s g.succ, ?_, fun f => ?_⟩
    · intro u v e
      simp only [pair_isDiff _ u v e, neg_smul, Finset.sum_neg_distrib]
    · rw [sum_finset Finset.univ fun g u v => pair g u v • s g.succ]
      simp only [sum_smul, pair_round]
      rw [Fin.sum_univ_succ] at h
      cases f using Fin.cases with
      | zero =>
        simp only [(Fin.succ_ne_zero _).symm, ite_false, ite_true, neg_smul, one_smul,
          Finset.sum_neg_distrib]
        exact (eq_neg_of_add_eq_zero_left h).symm
      | succ f => simp [Fin.succ_ne_zero, ite_smul]

lemma connected : cube.Connected := by
  have h : ∀ u, cube.Reachable (0, 0, 0) u := by
    have s : ∀ u v, cube.Adj u v → cube.Reachable (0, 0, 0) u → cube.Reachable (0, 0, 0) v :=
      fun u v e r => r.trans e.reachable
    have b : ∀ i, cube.Reachable (0, 0, 0) (bot i) := by
      have b1 := s (bot 0) (bot 1) (by decide) (.refl _)
      have b2 := s (bot 1) (bot 2) (by decide) b1
      have b3 := s (bot 0) (bot 3) (by decide) (.refl _)
      intro i
      fin_cases i
      exacts [.refl _, b1, b2, b3]
    have c : ∀ u : Corner, ∃ i, u = bot i ∨ cube.Adj (bot i) u := by decide
    intro u
    obtain ⟨i, rfl | e⟩ := c u
    exacts [b i, s _ _ e (b i)]
  exact ⟨fun u v => (h u).symm.trans (h v)⟩

lemma corners : Nat.card Corner = 8 := by simp [Nat.card_eq_fintype_card]

lemma edges : Nat.card cube.edgeSet = 12 := by
  rw [Nat.card_eq_fintype_card, ← SimpleGraph.edgeFinset_card]
  decide

/-- `x.comb.heights.cube.solution`: (a) the six sums add up to `0`, (b) five of them decide and four
closed walks never do, (c) the sums that occur are those that add up to `0`. -/
theorem cube_solution (A : Type*) [AddCommGroup A] :
    (Nat.card Corner = 8 ∧ Nat.card cube.edgeSet = 12) ∧
    (∀ d : Corner → Corner → A, IsDiff cube d → ∑ f, sum d (round f) = 0) ∧
    ((∀ d : Corner → Corner → A, IsDiff cube d → ∀ g : Fin 6,
        (∀ f, f ≠ g → sum d (round f) = 0) → FromHeights cube d) ∧
      (Nontrivial A → ∀ (o : Fin 4 → Corner) (W : ∀ j, cube.Walk (o j) (o j)),
        ∃ d : Corner → Corner → A, IsDiff cube d ∧ (∀ j, sum d (W j) = 0) ∧
          ¬ FromHeights cube d)) ∧
    (∀ s : Fin 6 → A, (∃ d : Corner → Corner → A, IsDiff cube d ∧ ∀ f, sum d (round f) = s f) ↔
      ∑ f, s f = 0) := by
  refine ⟨⟨corners, edges⟩, fun d hd => six hd, ⟨fun d hd => five hd, ?_⟩, occur⟩
  intro _ o W
  exact Tree.fewer cube connected A (by rw [corners, edges]; norm_num) o W

end Arche.Lessons.Heights.Cube
