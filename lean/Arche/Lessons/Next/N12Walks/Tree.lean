import Arche.Lessons.Next.N12Walks.GraphWalk
import Arche.Lessons.Next.N12Walks.Tilted
import Mathlib.Combinatorics.SimpleGraph.Acyclic

/-!
# The walk in a tree

At every vertex but `a` one neighbour is nearer to `a` and all others are farther away. So the
distance from `a` moves like a walk on the line with an unfair coin.
-/

set_option autoImplicit false

noncomputable section
namespace Arche.Lessons.Next.N12Walks.Tree
open MeasureTheory Set Filter Topology GraphWalk

variable {V : Type*} {T : SimpleGraph V}

/-! ## Step 1: the distance -/

/-- There is one path between two vertices, so its length is the distance. -/
lemma path_length (hT : T.IsTree) {x y : V} (p : T.Walk x y) (hp : p.IsPath) :
    p.length = T.dist x y := by
  obtain ⟨q, hq, e⟩ := (hT.connected x y).exists_path_of_dist
  rw [← e, (hT.existsUnique_path x y).unique hp hq]

/-- One neighbour `z` of `x ≠ a` is nearer to `a` by `1`, and the others are farther away by `1`. -/
lemma neighbours (hT : T.IsTree) {x a : V} (ne : x ≠ a) :
    ∃ z, T.Adj x z ∧ T.dist z a + 1 = T.dist x a ∧
      ∀ y, T.Adj x y → y ≠ z → T.dist y a = T.dist x a + 1 := by
  classical
  obtain ⟨p, hp, e⟩ := (hT.connected x a).exists_path_of_dist
  cases p with
  | nil => exact absurd rfl ne
  | @cons _ z _ xz q =>
    -- the path begins with the neighbour `z`
    have hq := ((SimpleGraph.Walk.cons_isPath_iff xz q).1 hp).1
    refine ⟨z, xz, by rw [← path_length hT q hq, ← e, SimpleGraph.Walk.length_cons], ?_⟩
    intro y xy yz
    -- the path from another neighbour `y` goes through `x`
    have out : y ∉ (SimpleGraph.Walk.cons xz q).support := by
      rw [SimpleGraph.Walk.support_cons, List.mem_cons, not_or]
      refine ⟨xy.ne', fun hy => yz ?_⟩
      have one : (SimpleGraph.Walk.cons xz (q.takeUntil y hy)).IsPath := by
        rw [SimpleGraph.Walk.cons_isPath_iff] at hp ⊢
        exact ⟨hq.takeUntil hy, fun h => hp.2 (q.support_takeUntil_subset_support hy h)⟩
      have two := path_length hT _ one
      rw [SimpleGraph.dist_eq_one_iff_adj.2 xy, SimpleGraph.Walk.length_cons] at two
      exact (SimpleGraph.Walk.eq_of_length_eq_zero (p := q.takeUntil y hy) (by omega)).symm
    rw [← e, ← path_length hT _ ((SimpleGraph.Walk.cons_isPath_iff xy.symm _).2 ⟨hp, out⟩),
      SimpleGraph.Walk.length_cons]

variable [LF T] {d : ℕ} {a : V}

/-- A sum over the neighbours of `x ≠ a` of a function of the distance. -/
lemma sum_neighbours (hT : T.IsTree) (reg : ∀ v, deg T v = d) {x : V} (ne : x ≠ a) (f : ℕ → ℝ) :
    ∑ y ∈ nb T x, f (T.dist y a) =
      f (T.dist x a - 1) + ((d : ℝ) - 1) * f (T.dist x a + 1) := by
  classical
  obtain ⟨z, xz, near, far⟩ := neighbours hT ne
  have hz : z ∈ nb T x := mem_nb.2 xz
  rw [← Finset.add_sum_erase _ _ hz, Finset.sum_congr rfl (g := fun _ => f (T.dist x a + 1))
    fun y hy => by
      rw [far y (mem_nb.1 (Finset.mem_of_mem_erase hy)) (Finset.ne_of_mem_erase hy)]]
  have c : (nb T x).card = d := reg x
  have pos : 1 ≤ d := c ▸ Finset.card_pos.2 ⟨z, hz⟩
  rw [Finset.sum_const, Finset.card_erase_of_mem hz, c, nsmul_eq_mul, Nat.cast_sub pos,
    Nat.cast_one, ← near, Nat.add_sub_cancel]

/-- A connected graph with finitely many neighbours at each vertex is countable; here for a tree,
by the distance. -/
lemma countable (hT : T.IsTree) : Countable V := by
  obtain ⟨a⟩ := hT.connected.nonempty
  have fin (n : ℕ) : {y | T.dist y a = n}.Finite := by
    induction n with
    | zero =>
      refine (finite_singleton a).subset fun y hy => ?_
      exact (hT.connected y a).dist_eq_zero_iff.1 hy
    | succ n ih =>
      refine (ih.biUnion fun x _ => (nb T x).finite_toSet).subset fun y hy => ?_
      have hy' : T.dist y a = n + 1 := hy
      have ne : y ≠ a := by rintro rfl; simp at hy'
      obtain ⟨z, yz, near, -⟩ := neighbours hT ne
      exact mem_biUnion (show T.dist z a = n by omega) (by simpa using yz.symm)
  refine countable_univ_iff.1 ((countable_iUnion fun n => (fin n).countable).mono fun y _ => ?_)
  exact mem_iUnion.2 ⟨T.dist y a, rfl⟩

section walk
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : ℕ → Ω → V}

/-- After every course `x 0, …, x k` of the walk with `x k ≠ a`, the distance grows by `1` with the
chance `(d-1)/d` and becomes smaller by `1` with the chance `1/d`. -/
theorem distance_step (hT : T.IsTree) (reg : ∀ v, deg T v = d) (hd : 0 < d) (h : IsWalk T a P X)
    (x : ℕ → V) (k : ℕ) (ne : x k ≠ a) :
    P.real {ω | (∀ i ≤ k, X i ω = x i) ∧ T.dist (X (k + 1) ω) a = T.dist (x k) a + 1} =
        P.real {ω | ∀ i ≤ k, X i ω = x i} * (((d : ℝ) - 1) / d) ∧
      P.real {ω | (∀ i ≤ k, X i ω = x i) ∧ T.dist (X (k + 1) ω) a + 1 = T.dist (x k) a} =
        P.real {ω | ∀ i ≤ k, X i ω = x i} * (1 / d) := by
  classical
  have := countable hT
  have := h.prob
  have pos (v : V) : 0 < deg T v := reg v ▸ hd
  have near : 0 < T.dist (x k) a := (hT.connected _ _).pos_dist_of_ne ne
  -- the chance that the new distance has a property `Q`
  have key (Q : ℕ → Prop) : P.real {ω | (∀ i ≤ k, X i ω = x i) ∧ Q (T.dist (X (k + 1) ω) a)} =
      P.real {ω | ∀ i ≤ k, X i ω = x i} * (((if Q (T.dist (x k) a - 1) then 1 else 0) +
        ((d : ℝ) - 1) * if Q (T.dist (x k) a + 1) then 1 else 0) / d) := by
    have m : MeasurableSet {ω | Q (T.dist (X (k + 1) ω) a)} := h.meas_in (k + 1) {v | Q (T.dist v a)}
    have s := h.split pos x k m
    change P.real {ω | (∀ i ≤ k, X i ω = x i) ∧ Q (T.dist (X (k + 1) ω) a)} = _ at s
    rw [s, ← sum_neighbours hT reg ne fun n => if Q n then 1 else 0, Finset.sum_div,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun y hy => ?_
    have st := h.step k x y (mem_nb.1 hy)
    rw [reg] at st
    rw [pre_update]
    split_ifs with c
    · rw [mul_one_div, ← st]
      congr 1; ext ω
      exact ⟨fun u => u.1, fun u => ⟨u, by
        have e : X (k + 1) ω = y := u.2
        simpa only [mem_ofPred_eq, e] using c⟩⟩
    · rw [zero_div, mul_zero, measureReal_eq_zero_iff, ← nonpos_iff_eq_zero, ← measure_empty (μ := P)]
      refine measure_mono fun ω hω => c ?_
      have e : X (k + 1) ω = y := hω.1.2
      have q : Q (T.dist (X (k + 1) ω) a) := hω.2
      rwa [e] at q
  constructor
  · rw [key fun n => n = T.dist (x k) a + 1, ite_eq_right (by omega), ite_eq_left rfl]; ring
  · rw [key fun n => n + 1 = T.dist (x k) a, ite_eq_left (by omega), ite_eq_right (by omega)]; ring

end walk

/-! ## Step 2: the way home -/

/-- The chance to be at `a` within `n` steps is the one of the walk on the line, which starts at the
distance and goes up with the chance `(d-1)/d`. -/
lemma same_chance (hT : T.IsTree) (reg : ∀ v, deg T v = d) (hd : 2 ≤ d) (n : ℕ) (x : V) :
    w T {a} ∅ n x = Line.g (((d : ℝ) - 1) / d) 0 ∅ n (T.dist x a) := by
  have d2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have h0 : 0 ≤ ((d : ℝ) - 1) / d := div_nonneg (by linarith) (by linarith)
  have h1 : ((d : ℝ) - 1) / d ≤ 1 := (div_le_one (by linarith)).2 (by linarith)
  induction n generalizing x with
  | zero =>
    by_cases e : x = a
    · subst e; simp [w, Line.g_here h0 h1]
    · have : (T.dist x a : ℤ) ≠ 0 := by exact_mod_cast ((hT.connected _ _).pos_dist_of_ne e).ne'
      simp [w, e, Line.g_zero _ _ this]
  | succ n ih =>
    by_cases e : x = a
    · subst e; simp [w, Line.g_here h0 h1]
    · have pos := (hT.connected _ _).pos_dist_of_ne e
      have ne : (T.dist x a : ℤ) ≠ 0 := by exact_mod_cast pos.ne'
      rw [Line.g_succ h0 h1 ne (notMem_empty _)]
      simp only [w, mem_empty_iff_false, mem_singleton_iff, e, ite_false, ih]
      rw [sum_neighbours hT reg e fun k => Line.g (((d : ℝ) - 1) / d) 0 ∅ n k, reg]
      push_cast [Nat.cast_sub pos]
      field_simp
      ring

/-- `prob.walks.tree.proof`. `T` is a tree in which every vertex has exactly `d ≥ 2` neighbours, and
`X 0, X 1, …` is a walk from `a`. It returns to `a` with the chance `1/(d-1)`. Such walks exist. -/
theorem tree (T : SimpleGraph V) [LF T] (hT : T.IsTree) (d : ℕ) (hd : 2 ≤ d)
    (reg : ∀ v, (T.neighborSet v).ncard = d) (a : V) :
    (∀ {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (X : ℕ → Ω → V), IsWalk T a P X →
      P.real {ω | ∃ n, 1 ≤ n ∧ X n ω = a} = 1 / ((d : ℝ) - 1)) ∧
    ∃ (_ : MeasurableSpace (ℕ → V)) (P : Measure (ℕ → V)), IsWalk T a P fun n ω => ω n := by
  have reg' (v : V) : deg T v = d := by
    rw [← reg v, ncard_eq_toFinset_card _ (LF.fin v)]; rfl
  have := countable hT
  have d2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have h0 : 0 < ((d : ℝ) - 1) / d := div_pos (by linarith) (by linarith)
  have h1 : ((d : ℝ) - 1) / d < 1 := (div_lt_one (by linarith)).2 (by linarith)
  have pos (v : V) : 0 < deg T v := by rw [reg' v]; omega
  refine ⟨fun P X h => ?_, exists_walk T pos a⟩
  -- after the first step the distance is `1`
  have one (y : V) (hy : y ∈ nb T a) : W T {a} ∅ y = 1 / ((d : ℝ) - 1) := by
    have lim := Line.g_limit h0.le h1.le 0 ∅ 1
    have dy : T.dist y a = 1 := SimpleGraph.dist_eq_one_iff_adj.2 (mem_nb.1 hy).symm
    rw [tendsto_nhds_unique (w_lim y) (lim.congr fun n => by rw [same_chance hT reg' hd, dy]; rfl),
      Tilted.down h0 h1]
    have q : (1 - ((d : ℝ) - 1) / d) / (((d : ℝ) - 1) / d) = 1 / ((d : ℝ) - 1) := by
      have : (d : ℝ) - 1 ≠ 0 := by linarith
      field_simp; ring
    rw [q, min_eq_right ((div_le_one (by linarith)).2 (by linarith))]
  have r := h.returns_eq pos
  rw [Finset.sum_congr rfl one, Finset.sum_const, nsmul_eq_mul] at r
  change P.real (returns X a) = _
  rw [r]
  change (deg T a : ℝ) * _ / deg T a = _
  rw [mul_div_cancel_left₀ _ (by exact_mod_cast (pos a).ne')]

end Arche.Lessons.Next.N12Walks.Tree
