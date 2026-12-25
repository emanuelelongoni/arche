import Arche.Lessons.GraphMinors.Wagner
import Arche.Lessons.GraphMinors.HadwigerFour

/-! Certificate for comb.minors.levels.proof: a graph without the minor `K_m` can be coloured with
`2 ^ (m - 2)` colours, level by level of the distance from a vertex. -/

namespace Arche.Lessons.GraphMinors.Levels
open SimpleGraph SharedB
universe u
variable {V : Type u} {G : SimpleGraph V}

/-- The complete graph with `m` vertices. -/
abbrev K (m : ℕ) : SimpleGraph (Fin m) := ⊤

/-- The colours `Fin n` can be given to the vertices such that neighbours differ. -/
def Colours (G : SimpleGraph V) (n : ℕ) : Prop := ∃ c : V → Fin n, ∀ a b, G.Adj a b → c a ≠ c b

/-- The set of vertices at the distance `i` from `v`. -/
def level (G : SimpleGraph V) (v : V) (i : ℕ) : Set V := {w | G.dist v w = i}

/-- In a connected graph a vertex at the distance `i + 1` has a neighbour at the distance `i`. -/
lemma nearer (hG : G.Connected) {v w : V} {i : ℕ} (h : G.dist v w = i + 1) :
    ∃ u, G.Adj u w ∧ G.dist v u = i := by
  obtain ⟨p, hp⟩ := hG.exists_walk_length_eq_dist w v
  rw [dist_comm, h] at hp
  cases p with
  | nil => simp at hp
  | @cons _ u _ e q =>
    refine ⟨u, e.symm, ?_⟩
    have h1 : G.dist u v ≤ q.length := dist_le q
    have h2 := hG.dist_triangle (u := v) (v := u) (w := w)
    rw [dist_eq_one_iff_adj.mpr e.symm] at h2
    rw [Walk.length_cons] at hp
    rw [dist_comm] at h1
    omega

/-- The vertices nearer than `i + 1` form a connected set. -/
lemma nearer_connected (hG : G.Connected) (v : V) (i : ℕ) :
    (G.induce {w | G.dist v w < i + 1}).Connected := by
  have key : ∀ n w, G.dist v w = n → n < i + 1 →
      Joined G.Adj {w | G.dist v w < i + 1} v w := by
    intro n
    induction n with
    | zero =>
      intro w hw _
      rw [← hG.dist_eq_zero_iff.mp hw]
      exact .refl (by simp)
    | succ n ih =>
      intro w hw hn
      obtain ⟨u, hu, du⟩ := nearer hG hw
      exact (ih u du (by omega)).step hu (by simpa [hw] using hn)
  refine SharedB.connected_iff.mpr ⟨⟨v, by simp⟩, fun a ha b hb => ?_⟩
  exact ((key _ a rfl ha).symm fun _ _ h => h.symm).trans (key _ b rfl hb)

/-- Step 1. `K_m` is not a minor of the graph on one level, because everything nearer is one more
branch set. -/
lemma step1 {m : ℕ} (hm : 2 ≤ m) (hG : G.Connected) (h : ¬ IsMinor (K (m + 1)) G) (v : V) (i : ℕ) :
    ¬ IsMinor (K m) (G.induce (level G v i)) := by
  rintro ⟨B, h1, h2, h3⟩
  have ne : ∀ j, (B j).Nonempty := fun j => (SharedB.connected_iff.mp (h1 j)).1
  cases i with
  | zero =>
    -- one vertex cannot lie in two disjoint branch sets
    obtain ⟨a, ha⟩ := ne ⟨0, by omega⟩
    obtain ⟨b, hb⟩ := ne ⟨1, by omega⟩
    have e : a = b := Subtype.ext
      ((hG.dist_eq_zero_iff.mp a.2).symm.trans (hG.dist_eq_zero_iff.mp b.2))
    exact Set.disjoint_left.mp (h2 ⟨0, by omega⟩ ⟨1, by omega⟩ (by simp)) ha (e ▸ hb)
  | succ i =>
    apply h
    have away : ∀ j, Disjoint {w | G.dist v w < i + 1} (Subtype.val '' B j) := by
      intro j
      refine Set.disjoint_left.mpr ?_
      rintro _ hw ⟨a, -, rfl⟩
      have : G.dist v a = i + 1 := a.2
      simp [this] at hw
    have touch : ∀ j, ∃ a ∈ {w | G.dist v w < i + 1}, ∃ b ∈ Subtype.val '' B j, G.Adj a b := by
      intro j
      obtain ⟨b, hb⟩ := ne j
      obtain ⟨u, hu, du⟩ := nearer hG b.2
      exact ⟨u, by simp [du], b, ⟨b, hb, rfl⟩, hu⟩
    refine ⟨Fin.cons {w | G.dist v w < i + 1} fun j => Subtype.val '' B j, ?_, ?_, ?_⟩
    · refine Fin.cases (nearer_connected hG v i) fun j => ?_
      rw [Fin.cons_succ]
      obtain ⟨hne, hj⟩ := SharedB.connected_iff.mp (h1 j)
      refine SharedB.connected_iff.mpr ⟨hne.image _, ?_⟩
      rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩
      exact (hj a ha b hb).induct
        (P := fun b => Joined G.Adj (Subtype.val '' B j) a b)
        (.refl ⟨a, ha, rfl⟩) fun x y ih _ hxy hy => ih.step hxy ⟨y, hy, rfl⟩
    · refine Fin.cases (Fin.cases (fun h => absurd rfl h) fun k _ => ?_) fun j =>
        Fin.cases (fun _ => ?_) fun k hjk => ?_
      · simpa using away k
      · simpa using (away j).symm
      · simpa only [Fin.cons_succ] using
          (Set.disjoint_image_iff Subtype.val_injective).mpr (h2 j k fun e => hjk (e ▸ rfl))
    · refine Fin.cases (Fin.cases (fun h => absurd rfl h.ne) fun k _ => ?_) fun j =>
        Fin.cases (fun _ => ?_) fun k hjk => ?_
      · simpa only [Fin.cons_succ, Fin.cons_zero] using touch k
      · obtain ⟨a, ha, b, hb, e⟩ := touch j
        simpa only [Fin.cons_succ, Fin.cons_zero] using ⟨b, hb, a, ha, e.symm⟩
      · obtain ⟨a, ha, b, hb, e⟩ := h3 j k fun e => hjk.ne (e ▸ rfl)
        simpa only [Fin.cons_succ] using
          ⟨a.1, ⟨a, ha, rfl⟩, b.1, ⟨b, hb, rfl⟩, (e : G.Adj a b)⟩

/-- Step 2. If every level can be coloured with `n` colours, a connected graph can be coloured with
`2 * n` colours: one set of colours for the even levels and one for the odd ones. -/
lemma step2 {n : ℕ} (hG : G.Connected) (v : V)
    (h : ∀ i, Colours (G.induce (level G v i)) n) : Colours G (2 * n) := by
  choose c hc using h
  refine ⟨fun w => finProdFinEquiv
    (⟨G.dist v w % 2, Nat.mod_lt _ two_pos⟩, c (G.dist v w) ⟨w, rfl⟩), fun a b hab e => ?_⟩
  have e := finProdFinEquiv.injective e
  simp only [Prod.mk.injEq, Fin.mk.injEq] at e
  have d1 := hG.dist_triangle (u := v) (v := a) (w := b)
  have d2 := hG.dist_triangle (u := v) (v := b) (w := a)
  rw [dist_eq_one_iff_adj.mpr hab] at d1
  rw [dist_eq_one_iff_adj.mpr hab.symm] at d2
  have same : G.dist v a = G.dist v b := by omega
  have move : ∀ i (hi : G.dist v b = i), c (G.dist v b) ⟨b, rfl⟩ = c i ⟨b, hi⟩ := by
    rintro _ rfl; rfl
  rw [move _ same.symm] at e
  exact hc _ ⟨a, rfl⟩ ⟨b, same.symm⟩ hab e.2

/-- The components of a graph may be coloured separately. -/
lemma components {n : ℕ} (h : ∀ C : G.ConnectedComponent, Colours (G.induce C.supp) n) :
    Colours G n := by
  choose c hc using h
  refine ⟨fun w => c (G.connectedComponentMk w) ⟨w, rfl⟩, fun a b hab => ?_⟩
  have same : G.connectedComponentMk b = G.connectedComponentMk a :=
    (ConnectedComponent.connectedComponentMk_eq_of_adj hab).symm
  have move : ∀ C (hC : G.connectedComponentMk b = C),
      c (G.connectedComponentMk b) ⟨b, rfl⟩ = c C ⟨b, hC⟩ := by
    rintro _ rfl; rfl
  exact fun e => hc _ ⟨a, rfl⟩ ⟨b, same⟩ hab (e.trans (move _ same))

/-- The theorem, by induction on `m`. -/
lemma colouring (k : ℕ) : ∀ (V : Type u) (G : SimpleGraph V), ¬ IsMinor (K (k + 2)) G →
    Colours G (2 ^ k) := by
  induction k with
  | zero =>
    intro V G h
    refine ⟨fun _ => 0, fun a b hab => (h ?_).elim⟩
    -- the two ends of an edge are branch sets of `K₂`
    refine HasSubdiv.isMinor (hasSubdiv_of_hom ![a, b] ?_ ?_)
    · intro i j; fin_cases i <;> fin_cases j <;> simp [hab.ne, hab.ne.symm]
    · intro i j; fin_cases i <;> fin_cases j <;> simp [hab, hab.symm]
  | succ k ih =>
    intro V G h
    refine components fun C => ?_
    have hC : (G.induce C.supp).Connected := C.connected_toSimpleGraph
    have h' : ¬ IsMinor (K (k + 2 + 1)) (G.induce C.supp) := fun m =>
      h (HadwigerFour.minor_of_injective Subtype.val Subtype.val_injective (fun _ _ h => h) m)
    obtain ⟨v⟩ := hC.nonempty
    rw [pow_succ']
    exact step2 hC v fun i => ih _ _ (step1 (by omega) hC h' v i)

/-- A graph with fewer than `m` vertices does not have the minor `K_m`. -/
lemma few {m n : ℕ} (h : n < m) (G : SimpleGraph (Fin n)) : ¬ IsMinor (K m) G := by
  rintro ⟨B, h1, h2, -⟩
  choose f hf using fun j => (SharedB.connected_iff.mp (h1 j)).1
  have inj : Function.Injective f := fun i j e => by
    by_contra ne
    exact Set.disjoint_left.mp (h2 i j ne) (hf i) (e ▸ hf j)
  have := Fintype.card_le_of_injective f inj
  simp at this
  omega

/-- comb.minors.levels.proof. Let `m ≥ 2`, and let `K_m` not be a minor of the finite graph `G`.
Then `G` can be coloured with `2 ^ (m - 2)` colours. For `m = 2` and `m = 3` some graph needs that
many. For `m = 4` three colours are enough, and planar graphs get eight colours from `m = 5`. -/
theorem levels :
    (∀ (V : Type u) [Finite V] (G : SimpleGraph V) (m : ℕ), 2 ≤ m → ¬ IsMinor (K m) G →
      Colours G (2 ^ (m - 2))) ∧
    (∀ m, m = 2 ∨ m = 3 → ∃ (n : ℕ) (G : SimpleGraph (Fin n)), ¬ IsMinor (K m) G ∧
      ∀ k < 2 ^ (m - 2), ¬ Colours G k) ∧
    (∀ (V : Type u) [Finite V] (G : SimpleGraph V), ¬ IsMinor (K 4) G → Colours G 3) ∧
    (∀ (V : Type u) [Finite V] (G : SimpleGraph V), Planar G →
      ¬ IsMinor (K 5) G ∧ Colours G 8) := by
  have main : ∀ (V : Type u) [Finite V] (G : SimpleGraph V) (m : ℕ), 2 ≤ m →
      ¬ IsMinor (K m) G → Colours G (2 ^ (m - 2)) := by
    intro V _ G m hm h
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hm
    exact colouring k V G h
  refine ⟨main, ?_, ?_, ?_⟩
  · rintro m (rfl | rfl)
    · refine ⟨1, ⊤, few (by norm_num) _, ?_⟩
      rintro k hk ⟨c, -⟩
      have := (c 0).2
      omega
    · refine ⟨2, ⊤, few (by norm_num) _, ?_⟩
      rintro k hk ⟨c, hc⟩
      have h0 := (c 0).2
      have h1 := (c 1).2
      exact hc 0 1 (by simp) (Fin.ext (by omega))
  · intro V _ G h
    rcases isEmpty_or_nonempty V with e | e
    · exact ⟨fun v => (e.false v).elim, fun v => (e.false v).elim⟩
    · exact (HadwigerFour.hadwiger_four G h).2
  · intro V _ G h
    have h5 := ((Wagner.wagner G).mp h).1
    exact ⟨h5, main V G 5 (by norm_num) h5⟩

end Arche.Lessons.GraphMinors.Levels
