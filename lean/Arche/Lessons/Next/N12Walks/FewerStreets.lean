import Arche.Lessons.Next.N12Walks.Escape
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Subgraph

/-!
# Closing streets does not help to lose a walker

The walk is that of `Next/N12Walks/GraphWalk.lean`. The border at the distance `n` is replaced by the
set `far G a n` of all vertices at a distance of at least `n`: the walk meets this set first at the
distance `n`, and the graph of the vertices at a distance of at most `n` is not needed.
-/

set_option autoImplicit false

noncomputable section
namespace Arche.Lessons.Next.N12Walks.FewerStreets
open MeasureTheory Set Filter Topology GraphWalk Escape

variable {V : Type*} {G : SimpleGraph V} [LF G]

instance (H : G.Subgraph) : LF H.coe := ⟨fun x =>
  Set.Finite.of_finite_image ((LF.fin (G := G) (x : V)).subset (by
    rintro _ ⟨y, hy, rfl⟩; exact H.adj_sub hy)) Subtype.val_injective.injOn⟩

/-- The vertices at a distance of at least `n` from `a`. -/
def far (G : SimpleGraph V) (a : V) (n : ℕ) : Set V := {x | n ≤ G.dist a x}

omit [LF G] in
lemma dist_step (conn : G.Connected) (a : V) {x y : V} (h : G.Adj x y) :
    G.dist a y ≤ G.dist a x + 1 := by
  have := conn.dist_triangle (u := a) (v := x) (w := y)
  rwa [SimpleGraph.dist_eq_one_iff_adj.2 h] at this

omit [LF G] in
/-- Every vertex other than `a` has a neighbour that is nearer to `a`. -/
lemma closer (conn : G.Connected) {a x : V} (h : x ≠ a) :
    ∃ y, G.Adj x y ∧ G.dist a y + 1 = G.dist a x := by
  obtain ⟨p, hp⟩ := conn.exists_walk_length_eq_dist x a
  cases p with
  | nil => exact absurd rfl h
  | @cons _ y _ adj p =>
    refine ⟨y, adj, le_antisymm ?_ (dist_step conn a adj.symm)⟩
    rw [SimpleGraph.dist_comm (u := a) (v := x), ← hp, SimpleGraph.Walk.length_cons,
      SimpleGraph.dist_comm]
    exact Nat.succ_le_succ (SimpleGraph.dist_le p)

/-- Only finitely many vertices have a distance of less than `n` from `a`. -/
lemma near_finite (conn : G.Connected) (a : V) (n : ℕ) : (far G a n)ᶜ.Finite := by
  have e : (far G a n)ᶜ = {x | G.dist a x < n} := by ext; simp [far]
  rw [e]
  clear e
  induction n with
  | zero => simp
  | succ n ih =>
    refine ((Set.finite_singleton a).union
      (ih.biUnion fun x _ => (nb G x).finite_toSet)).subset fun x hx => ?_
    by_cases h : x = a
    · exact Or.inl h
    · obtain ⟨y, adj, hy⟩ := closer conn h
      have : G.dist a x < n + 1 := hx
      exact Or.inr (mem_iUnion₂.2 ⟨y, by change G.dist a y < n; omega, mem_nb.2 adj.symm⟩)

lemma countable (conn : G.Connected) (a : V) : Countable V := by
  refine countable_univ_iff.1 (Set.Countable.mono (s₂ := ⋃ n, (far G a n)ᶜ) (fun x _ => ?_)
    (countable_iUnion fun n => (near_finite conn a n).countable))
  exact mem_iUnion.2 ⟨G.dist a x + 1, by simp [far]⟩

section walk
variable {a : V} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : ℕ → Ω → V}

/-- The chance to reach a distance of at least `n` before a return to `a`. -/
def e (G : SimpleGraph V) (a : V) (P : Measure Ω) (X : ℕ → Ω → V) (n : ℕ) : ℝ :=
  P.real {ω | ∃ m, 1 ≤ m ∧ X m ω ∈ far G a n ∧ ∀ i, 1 ≤ i → i ≤ m → X i ω ∉ ({a} : Set V)}

omit [LF G] in
lemma not_far (a : V) (n : ℕ) : a ∉ far G a (n + 1) := by simp [far]

/-- Step 1. The chances to get far away before a return decrease to the chance of no return. -/
lemma escape_limit [Nontrivial V] (conn : G.Connected) (walk : IsWalk G a P X) :
    Antitone (e G a P X) ∧
    Tendsto (fun n => e G a P X (n + 1)) atTop (𝓝 (1 - P.real (returns X a))) := by
  have := countable conn a
  have := walk.prob
  have pos := deg_pos conn
  set E : ℕ → Set Ω := fun n =>
    {ω | ∃ m, 1 ≤ m ∧ X m ω ∈ far G a n ∧ ∀ i, 1 ≤ i → i ≤ m → X i ω ∉ ({a} : Set V)} with hE
  have anti : Antitone E := fun n n' h ω ⟨m, h1, h2, h3⟩ => ⟨m, h1, h.trans h2, h3⟩
  have mE (n : ℕ) : MeasurableSet (E n) := by
    rw [hE]; simp only [after_eq]; exact walk.meas_reach _ _ 1
  have mR : MeasurableSet (returns X a) := by
    have : returns X a = Reach X {a} ∅ 1 := by rw [← after_eq]; simp [returns]
    rw [this]; exact walk.meas_reach _ _ 1
  refine ⟨fun n n' h => measureReal_mono (anti h), ?_⟩
  -- the border is reached or a return happens
  have one (n : ℕ) : ∀ᵐ ω ∂P, ω ∈ E (n + 1) ∨ ω ∈ returns X a := by
    let R : Set Ω := {ω | ∃ m, 1 ≤ m ∧ X m ω ∈ ({a} : Set V) ∧
      ∀ i, 1 ≤ i → i ≤ m → X i ω ∉ far G a (n + 1)}
    have mR' : MeasurableSet R := by unfold R; rw [after_eq]; exact walk.meas_reach _ _ 1
    have dis : Disjoint (E (n + 1)) R := by
      refine disjoint_left.2 ?_
      rintro ω ⟨m, h1, h2, h3⟩ ⟨m', h1', h2', h3'⟩
      rcases le_total m m' with h | h
      · exact h3' m h1 h h2
      · exact h3 m' h1' h h2'
    have s : P.real (E (n + 1) ∪ R) = 1 := by
      have d : (deg G a : ℝ) ≠ 0 := by exact_mod_cast (pos a).ne'
      rw [measureReal_union dis mR']
      have h1 : P.real (E (n + 1)) = _ := walk.after pos (far G a (n + 1)) {a}
      have h2 : P.real R = _ := walk.after pos {a} (far G a (n + 1))
      rw [h1, h2, ← add_div, ← Finset.sum_add_distrib, Finset.sum_congr rfl fun y _ =>
        W_add conn (disjoint_singleton_right.2 (not_far a n))
          ((near_finite conn a (n + 1)).subset (compl_subset_compl.2 subset_union_left))
          ⟨a, Or.inr rfl⟩ y]
      simpa [deg] using div_self d
    have s' : ∀ᵐ ω ∂P, ω ∈ E (n + 1) ∪ R := by
      have z : P.real (E (n + 1) ∪ R)ᶜ = 0 := by
        rw [probReal_compl_eq_one_sub ((mE _).union mR'), s, sub_self]
      exact (measureReal_eq_zero_iff).1 z
    filter_upwards [s'] with ω hω
    exact hω.imp id fun ⟨m, h1, h2, _⟩ => ⟨m, h1, h2⟩
  -- a walker who returns at the time `t` has not been at the distance `t + 1` before
  have other : ∀ᵐ ω ∂P, ω ∈ returns X a → ∃ n, ω ∉ E (n + 1) := by
    filter_upwards [walk.start, walk.adj pos] with ω h0 hadj
    rintro ⟨t, ht, hta⟩
    have slow (i : ℕ) : G.dist a (X i ω) ≤ i := by
      induction i with
      | zero => simp [h0]
      | succ i ih => exact (dist_step conn a (hadj i)).trans (Nat.succ_le_succ ih)
    refine ⟨t, ?_⟩
    rintro ⟨m, _, h2, h3⟩
    have : t + 1 ≤ G.dist a (X m ω) := h2
    exact h3 t ht (by have := slow m; omega) hta
  have same : P.real (⋂ n, E (n + 1)) = 1 - P.real (returns X a) := by
    rw [← probReal_compl_eq_one_sub mR]
    refine measureReal_congr ?_
    filter_upwards [ae_all_iff.2 one, other] with ω h1 h2
    refine ⟨fun h hr => ?_, fun h => mem_iInter.2 fun n => (h1 n).resolve_right h⟩
    obtain ⟨n, hn⟩ := h2 hr
    exact hn (mem_iInter.1 h n)
  rw [← same]
  exact (ENNReal.tendsto_toReal (measure_ne_top P _)).comp (tendsto_measure_iInter_atTop
    (fun n => (mE _).nullMeasurableSet) (fun n n' h => anti (Nat.succ_le_succ h))
    ⟨0, measure_ne_top P _⟩)

/-- By the theorem on the escape, `deg a * e n` is the least energy of the functions that are `1` at
`a` and `0` from the distance `n` on. -/
lemma least [Nontrivial V] (conn : G.Connected) (walk : IsWalk G a P X) (n : ℕ) :
    (∃ f : V → ℝ, f a = 1 ∧ f.support.Finite ∧ energy G f = deg G a * e G a P X (n + 1)) ∧
    ∀ f : V → ℝ, f a = 1 → (∀ x ∈ far G a (n + 1), f x = 0) →
      deg G a * e G a P X (n + 1) ≤ energy G f := by
  have := countable conn a
  have pos := deg_pos conn
  have d : (deg G a : ℝ) ≠ 0 := by exact_mod_cast (pos a).ne'
  have fin := near_finite conn a (n + 1)
  obtain ⟨value, least⟩ := leastEnergy conn (not_far a n) fin
  have : e G a P X (n + 1) = (∑ y ∈ nb G a, W G (far G a (n + 1)) {a} y) / deg G a :=
    walk.after pos (far G a (n + 1)) {a}
  rw [this, mul_div_cancel₀ _ d, ← value]
  refine ⟨⟨_, W_A rfl (not_far a n), fin.subset fun x hx hf => hx (W_B hf), rfl⟩, least⟩

/-- Step 2, part (a), for a connected graph with at least two vertices. -/
theorem infimum [Nontrivial V] (conn : G.Connected) (walk : IsWalk G a P X) :
    IsGLB {E | ∃ f : V → ℝ, f a = 1 ∧ f.support.Finite ∧ energy G f = E}
      (deg G a * (1 - P.real (returns X a))) := by
  obtain ⟨anti, lim⟩ := escape_limit conn walk
  constructor
  · rintro _ ⟨f, fa, fin, rfl⟩
    -- `f` is `0` from some distance on
    obtain ⟨n, hn⟩ : ∃ n, ∀ x ∈ far G a (n + 1), f x = 0 := by
      obtain ⟨n, hn⟩ := (fin.image (G.dist a)).bddAbove
      refine ⟨n, fun x hx => ?_⟩
      by_contra h
      have := hn ⟨x, h, rfl⟩
      have : n + 1 ≤ G.dist a x := hx
      omega
    refine le_trans ?_ ((least conn walk n).2 f fa hn)
    exact mul_le_mul_of_nonneg_left
      (Antitone.le_of_tendsto (fun k k' h => anti (Nat.succ_le_succ h)) lim n) (by positivity)
  · intro c hc
    exact ge_of_tendsto' (lim.const_mul _) fun n => hc (least conn walk n).1

end walk

/-- A finite number of edges contribute to the energy of a function that is `0` outside a finite
set. -/
lemma square_finite {f : V → ℝ} (fin : f.support.Finite) :
    (G.edgeSet ∩ (square f).support).Finite := by
  refine (fin.biUnion fun x _ => (nb G x).finite_toSet.image fun y => s(x, y)).subset ?_
  rintro e ⟨he, hs⟩
  induction e with | _ x y => ?_
  have adj : G.Adj x y := he
  by_cases hx : f x = 0
  · have hy : f y ≠ 0 := fun hy => hs (by simp [square, hx, hy])
    exact mem_iUnion₂.2 ⟨y, hy, x, mem_nb.2 adj.symm, Sym2.eq_swap⟩
  · exact mem_iUnion₂.2 ⟨x, hx, y, mem_nb.2 adj, rfl⟩

lemma square_nonneg (f : V → ℝ) (e : Sym2 V) : 0 ≤ square f e := by
  induction e with | _ x y => exact sq_nonneg _

/-- A subgraph has fewer edges, or the same. -/
lemma energy_restrict (H : G.Subgraph) {f : V → ℝ} (fin : f.support.Finite) :
    energy H.coe (fun x : H.verts => f x) ≤ energy G f := by
  have inj : Function.Injective (Sym2.map (Subtype.val : H.verts → V)) :=
    Sym2.map.injective Subtype.val_injective
  have sub : Sym2.map (Subtype.val : H.verts → V) '' H.coe.edgeSet ⊆ G.edgeSet := by
    rintro _ ⟨e, he, rfl⟩
    induction e with | _ x y => exact H.adj_sub he
  have e : energy H.coe (fun x : H.verts => f x) =
      ∑ᶠ e ∈ Sym2.map (Subtype.val : H.verts → V) '' H.coe.edgeSet, square f e := by
    rw [finsum_mem_image inj.injOn]
    refine finsum_mem_congr rfl fun e _ => ?_
    induction e with | _ x y => rfl
  have F := square_finite (G := G) fin
  have F' := F.subset (inter_subset_inter_left (square f).support sub)
  rw [e, energy, ← finsum_mem_inter_support, ← finsum_mem_inter_support (square f) G.edgeSet,
    finsum_mem_eq_finite_toFinset_sum _ F, finsum_mem_eq_finite_toFinset_sum _ F']
  exact Finset.sum_le_sum_of_subset_of_nonneg
    (Finite.toFinset_subset_toFinset.2 (inter_subset_inter_left _ sub))
    fun e _ _ => square_nonneg f e

/-- `prob.walks.fewer-streets.proof`. Let `G` be an infinite connected graph in which every vertex
has only finitely many neighbours, and `X` a walk from `a`. (a) The number of neighbours of `a` times
the chance never to return is the infimum of the energies of the functions `f` with `f a = 1` that
are `0` outside a finite set. (b) For a walk `Y` from `a` on a connected subgraph `H` with at least
one edge this number is at most as large. So if a return is certain on `G`, it is certain on `H`. -/
theorem fewer_streets.{u, v, v'} {V : Type u} [Infinite V] {G : SimpleGraph V} [LF G]
    (conn : G.Connected) {a : V} {Ω : Type v} [MeasurableSpace Ω] {P : Measure Ω} {X : ℕ → Ω → V}
    (walk : IsWalk G a P X) :
    IsGLB {E | ∃ f : V → ℝ, f a = 1 ∧ f.support.Finite ∧ energy G f = E}
      (deg G a * (1 - P.real (returns X a))) ∧
    ∀ (H : G.Subgraph) (ha : a ∈ H.verts), H.Connected → H.edgeSet.Nonempty →
      ∀ {Ω' : Type v'} [MeasurableSpace Ω'] {Q : Measure Ω'} {Y : ℕ → Ω' → H.verts},
        IsWalk H.coe ⟨a, ha⟩ Q Y →
        deg H.coe ⟨a, ha⟩ * (1 - Q.real (returns Y ⟨a, ha⟩)) ≤
          deg G a * (1 - P.real (returns X a)) ∧
        (P.real (returns X a) = 1 → Q.real (returns Y ⟨a, ha⟩) = 1) := by
  have glb := infimum conn walk
  refine ⟨glb, fun H ha hconn hedge Ω' _ Q Y walk' => ?_⟩
  -- Step 3
  have nt : Nontrivial H.verts := by
    obtain ⟨e, he⟩ := hedge
    induction e with | _ x y => ?_
    have adj : H.Adj x y := he
    exact ⟨⟨x, H.edge_vert adj⟩, ⟨y, H.edge_vert adj.symm⟩, fun h =>
      (H.adj_sub adj).ne (congrArg Subtype.val h)⟩
  have le : deg H.coe ⟨a, ha⟩ * (1 - Q.real (returns Y ⟨a, ha⟩)) ≤
      deg G a * (1 - P.real (returns X a)) := by
    refine glb.2 ?_
    rintro _ ⟨f, fa, fin, rfl⟩
    exact ((infimum hconn.coe walk').1 ⟨fun x => f x, fa,
      Set.Finite.of_finite_image (fin.subset (by rintro _ ⟨x, hx, rfl⟩; exact hx))
        Subtype.val_injective.injOn, rfl⟩).trans (energy_restrict H fin)
  refine ⟨le, fun h => ?_⟩
  have := walk'.prob
  have d : (1 : ℝ) ≤ deg H.coe ⟨a, ha⟩ := by exact_mod_cast deg_pos hconn.coe ⟨a, ha⟩
  have p : Q.real (returns Y ⟨a, ha⟩) ≤ 1 := measureReal_le_one
  rw [h] at le
  nlinarith

end Arche.Lessons.Next.N12Walks.FewerStreets
