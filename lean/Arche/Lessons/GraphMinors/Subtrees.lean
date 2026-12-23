import Arche.Lessons.GraphMinors.Chordal
import Arche.Lessons.GraphMinors.Grid
import Mathlib.Combinatorics.SimpleGraph.CycleGraph

/-! Chordal graphs are the graphs that describe which subtrees of a tree meet. -/

namespace Arche.Lessons.GraphMinors.Subtrees
open SimpleGraph SharedB Chordal

variable {V ι : Type*} {G : SimpleGraph V} {T : SimpleGraph ι}

/-- `m` is the vertex of the subtree `S` that is nearest to the root `r`: from each `s` in `S` the
path to `r` passes `m`, its part up to `m` lies in `S`, and the vertices after `m` are nearer to
`r` than `m`. -/
def Top (T : SimpleGraph ι) (r : ι) (S : Set ι) (m : ι) : Prop :=
  m ∈ S ∧ ∀ s ∈ S, ∃ (p : T.Walk s m) (q : T.Walk m r), (p.append q).IsPath ∧
    (∀ z ∈ p.support, z ∈ S) ∧ ∀ z ∈ q.support, z ≠ m → T.dist z r < T.dist m r

lemma exists_top [Finite ι] (hT : T.IsTree) (r : ι) {S : Set ι} (hS : (T.induce S).Connected) :
    ∃ m, Top T r S m := by
  obtain ⟨hne, hj⟩ := connected_iff.mp hS
  obtain ⟨m, hm, hmin⟩ := Set.exists_min_image S (fun z => T.dist z r) (Set.toFinite _) hne
  refine ⟨m, hm, fun s hs => ?_⟩
  obtain ⟨p, hp, hpS⟩ := (hj s hs m hm).path
  obtain ⟨q, hq, hlen⟩ := hT.connected.exists_path_of_dist m r
  have hnear : ∀ z ∈ q.support, z ≠ m → T.dist z r < T.dist m r := by
    intro z hz hzm
    obtain ⟨q₁, q₂, rfl⟩ := Walk.mem_support_iff_exists_append.mp hz
    have h1 := dist_le q₂
    rw [Walk.length_append] at hlen
    cases q₁ with
    | nil => exact absurd rfl hzm
    | cons h q => rw [Walk.length_cons] at hlen; omega
  refine ⟨p, q, (Walk.isPath_append p q).mpr ⟨hp, hq.tail, fun z h1 h2 => ?_⟩, hpS, hnear⟩
  -- no vertex occurs twice
  have hzm : z ≠ m := by
    rintro rfl
    have := hq.support_nodup
    rw [← Walk.cons_tail_support] at this
    exact (List.nodup_cons.mp this).1 h2
  exact (hmin z (hpS z h1)).not_gt (hnear z (List.mem_of_mem_tail h2) hzm)

/-- Step 1. If two subtrees meet, the one that begins farther from the root begins inside of the
other one. -/
lemma step1 (hT : T.IsTree) {r : ι} {S S' : Set ι} {m m' : ι} (h : Top T r S m)
    (h' : Top T r S' m') (hmeet : (S ∩ S').Nonempty) (hd : T.dist m' r ≤ T.dist m r) : m ∈ S' := by
  obtain ⟨s, hs, hs'⟩ := hmeet
  obtain ⟨p, q, hp, -, -⟩ := h.2 s hs
  obtain ⟨p', q', hp', h1, h2⟩ := h'.2 s hs'
  have he : p.append q = p'.append q' := (hT.existsUnique_path s r).unique hp hp'
  have hm : m ∈ (p'.append q').support := by
    rw [← he, Walk.mem_support_append_iff]; exact Or.inl p.end_mem_support
  rcases (Walk.mem_support_append_iff _ _).mp hm with hm | hm
  · exact h1 m hm
  · by_cases hmm : m = m'
    · exact hmm ▸ h'.1
    · exact absurd (h2 m hm hmm) hd.not_gt

/-- Step 2. Finitely many subtrees that meet in pairs have a common vertex. -/
lemma step2 [Finite ι] {κ : Type*} [Finite κ] (hT : T.IsTree) (S : κ → Set ι)
    (hS : ∀ i, (T.induce (S i)).Connected) (hmeet : ∀ i j, i ≠ j → (S i ∩ S j).Nonempty) :
    ∃ t, ∀ i, t ∈ S i := by
  obtain ⟨r⟩ := hT.connected.nonempty
  rcases isEmpty_or_nonempty κ with _ | _
  · exact ⟨r, fun i => isEmptyElim i⟩
  choose m hm using fun i => exists_top hT r (hS i)
  obtain ⟨i, hi⟩ := Finite.exists_max fun i => T.dist (m i) r
  refine ⟨m i, fun j => ?_⟩
  by_cases hij : i = j
  · exact hij ▸ (hm i).1
  · exact step1 hT (hm i) (hm j) (hmeet i j hij) (hi j)

/-- The tree `T` with the subtrees `S v` describes the subgraph of `G` induced by `A`. -/
structure Describes (G : SimpleGraph V) (A : Set V) (T : SimpleGraph ι) (S : V → Set ι) :
    Prop where
  tree : T.IsTree
  subtree : ∀ v ∈ A, (T.induce (S v)).Connected
  adj : ∀ u ∈ A, ∀ v ∈ A, u ≠ v → (G.Adj u v ↔ (S u ∩ S v).Nonempty)

/-- `T` with a new vertex `none` and an edge from it to `t`. -/
def addLeaf (T : SimpleGraph ι) (t : ι) : SimpleGraph (Option ι) where
  Adj a b := (∃ x y, a = some x ∧ b = some y ∧ T.Adj x y) ∨ (a = none ∧ b = some t) ∨
    (a = some t ∧ b = none)
  symm := ⟨by
    rintro a b (⟨x, y, h1, h2, h⟩ | h | h)
    · exact Or.inl ⟨y, x, h2, h1, h.symm⟩
    · exact Or.inr (Or.inr h.symm)
    · exact Or.inr (Or.inl h.symm)⟩
  loopless := ⟨by
    rintro a (⟨x, y, h1, h2, h⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩)
    · exact h.ne (Option.some.inj (h1.symm.trans h2))
    · simp [h1] at h2
    · simp [h1] at h2⟩

lemma joined_some {t : ι} {S : Set ι} {S' : Set (Option ι)} (hS : ∀ x ∈ S, some x ∈ S') {a b : ι}
    (h : Joined T.Adj S a b) : Joined (addLeaf T t).Adj S' (some a) (some b) :=
  h.induct (P := fun b => Joined (addLeaf T t).Adj S' (some a) (some b)) (.refl (hS a h.1))
    fun x y ih _ hxy hy => ih.step (Or.inl ⟨x, y, rfl, rfl, hxy⟩) (hS y hy)

/-- A subtree that contains `t` remains connected if the new vertex is added. -/
lemma connected_add {t : ι} {S : Set ι} (hS : (T.induce S).Connected) {S' : Set (Option ι)}
    (h1 : ∀ x, some x ∈ S' ↔ x ∈ S) (h2 : none ∈ S' → t ∈ S) :
    ((addLeaf T t).induce S').Connected := by
  obtain ⟨⟨a, ha⟩, hj⟩ := connected_iff.mp hS
  have key : ∀ b ∈ S', Joined (addLeaf T t).Adj S' (some a) b := by
    rintro (_ | b) hb
    · exact (joined_some (fun x hx => (h1 x).mpr hx) (hj a ha t (h2 hb))).step
        (Or.inr (Or.inr ⟨rfl, rfl⟩)) hb
    · exact joined_some (fun x hx => (h1 x).mpr hx) (hj a ha b ((h1 b).mp hb))
  exact connected_iff.mpr ⟨⟨some a, (h1 a).mpr ha⟩, fun b hb c hc =>
    ((key b hb).symm fun _ _ e => e.symm).trans (key c hc)⟩

lemma addLeaf_tree [Finite ι] (hT : T.IsTree) (t : ι) : (addLeaf T t).IsTree := by
  have hc : (addLeaf T t).Connected := by
    have h : ((addLeaf T t).induce Set.univ).Connected :=
      connected_add (S := Set.univ) (connected_iff.mpr
        ⟨⟨t, trivial⟩, fun a _ b _ => (connected_univ_iff.mp hT.connected).2 a b⟩)
        (fun _ => by simp) fun _ => trivial
    exact connected_univ_iff.mpr ⟨⟨none⟩, fun a b => (connected_iff.mp h).2 a trivial b trivial⟩
  rw [isTree_iff_connected_and_card]
  refine ⟨hc, ?_⟩
  have he : (addLeaf T t).edgeSet = insert s(none, some t) (Sym2.map some '' T.edgeSet) := by
    ext e
    induction e with | _ a b =>
    constructor
    · rintro (⟨x, y, rfl, rfl, h⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
      · exact Or.inr ⟨s(x, y), h, rfl⟩
      · exact Or.inl rfl
      · exact Or.inl Sym2.eq_swap
    · rintro (h | ⟨e, h, he⟩)
      · rcases Sym2.eq_iff.mp h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact Or.inr (Or.inl ⟨rfl, rfl⟩)
        · exact Or.inr (Or.inr ⟨rfl, rfl⟩)
      · induction e with | _ x y =>
        rw [← he]
        exact Or.inl ⟨x, y, rfl, rfl, h⟩
  have hn : s(none, some t) ∉ Sym2.map some '' T.edgeSet := by
    rintro ⟨e, -, he⟩
    induction e with | _ x y => simp at he
  rw [Nat.card_coe_set_eq, he, Set.ncard_insert_of_notMem hn (Set.toFinite _),
    Set.ncard_image_of_injective _ (Sym2.map.injective (Option.some_injective _)),
    hT.ncard_edgeSet_add_one, Finite.card_option]

/-- Step 3. A chordal graph is described by subtrees of a tree. -/
lemma step3 [Finite V] (hG : HasSimplicial G) (n : ℕ) : ∀ A : Set V, A.ncard = n + 1 →
    ∃ (ι : Type) (_ : Finite ι) (T : SimpleGraph ι) (S : V → Set ι), Describes G A T S := by
  classical
  induction n with
  | zero =>
    -- one vertex
    intro A hA
    obtain ⟨v, rfl⟩ := Set.ncard_eq_one.mp hA
    refine ⟨Unit, inferInstance, ⊥, fun _ => Set.univ, .of_subsingleton, fun _ _ => ?_, ?_⟩
    · exact connected_iff.mpr ⟨⟨(), trivial⟩, fun _ _ _ _ => .refl trivial⟩
    · rintro _ rfl _ rfl h; exact absurd rfl h
  | succ n ih =>
    intro A hA
    obtain ⟨⟨v, hv⟩, hs⟩ := hG A (Set.nonempty_of_ncard_ne_zero (by omega))
    rw [simpIn_iff] at hs
    -- a description of the graph without the simplicial vertex `v`
    obtain ⟨ι, _, T, S, h⟩ := ih (A \ {v}) (by
      have := Set.ncard_sdiff_singleton_add_one hv (Set.toFinite A); omega)
    -- the subtrees of the neighbours of `v` have a common vertex `t`
    obtain ⟨t, ht⟩ := step2 (κ := {u // u ∈ A \ {v} ∧ G.Adj v u}) h.tree (fun u => S u)
      (fun u => h.subtree u u.2.1) fun a b hab => (h.adj a a.2.1 b b.2.1
        fun e => hab (Subtype.ext e)).mp (hs.2 ⟨a.2.1.1, a.2.2⟩ ⟨b.2.1.1, b.2.2⟩
          fun e => hab (Subtype.ext e))
    let S' : V → Set (Option ι) := fun u =>
      if u = v then {none} else {z | (∃ x ∈ S u, z = some x) ∨ (z = none ∧ G.Adj v u)}
    have hSv : S' v = {none} := by simp [S']
    have hSu : ∀ u, u ≠ v → S' u = {z | (∃ x ∈ S u, z = some x) ∨ (z = none ∧ G.Adj v u)} :=
      fun u hu => by simp [S', hu]
    have hvu : ∀ u ∈ A, u ≠ v → (G.Adj v u ↔ (S' v ∩ S' u).Nonempty) := by
      intro u _ hu
      rw [hSv, hSu u hu]
      constructor
      · exact fun h => ⟨none, rfl, Or.inr ⟨rfl, h⟩⟩
      · rintro ⟨z, rfl, ⟨x, -, h⟩ | h⟩
        · simp at h
        · exact h.2
    refine ⟨Option ι, inferInstance, addLeaf T t, S', addLeaf_tree h.tree t, fun u hu => ?_,
      fun u hu w hw huw => ?_⟩
    · by_cases huv : u = v
      · rw [huv, hSv]
        exact connected_iff.mpr ⟨⟨none, rfl⟩, by rintro _ rfl _ rfl; exact .refl rfl⟩
      · rw [hSu u huv]
        exact connected_add (h.subtree u ⟨hu, huv⟩) (fun x => by simp)
          fun hn => ht ⟨u, ⟨hu, huv⟩, by simpa using hn⟩
    · by_cases huv : u = v
      · subst huv; exact hvu w hw huw.symm
      by_cases hwv : w = v
      · subst hwv; rw [G.adj_comm, Set.inter_comm]; exact hvu u hu huv
      have hold := h.adj u ⟨hu, huv⟩ w ⟨hw, hwv⟩ huw
      rw [hSu u huv, hSu w hwv]
      constructor
      · intro hadj
        obtain ⟨x, hx, hx'⟩ := hold.mp hadj
        exact ⟨some x, Or.inl ⟨x, hx, rfl⟩, Or.inl ⟨x, hx', rfl⟩⟩
      · rintro ⟨z, ⟨x, hx, rfl⟩ | ⟨rfl, h1⟩, ⟨y, hy, he⟩ | ⟨he, h2⟩⟩
        · exact hold.mpr ⟨x, hx, Option.some.inj he ▸ hy⟩
        · simp at he
        · simp at he
        · -- two subtrees that get the new vertex have met before
          exact hs.2 ⟨hu, h1⟩ ⟨hw, h2⟩ huw

/-- Step 4. A graph that is described by subtrees of a tree has a simplicial vertex in each
nonempty induced subgraph, so it is chordal. -/
lemma step4 [Finite V] [Finite ι] {S : V → Set ι} (h : Describes G Set.univ T S) :
    IsChordal G := by
  refine (chordal G).1.mpr fun A hA => ?_
  obtain ⟨r⟩ := h.tree.connected.nonempty
  choose m hm using fun v => exists_top h.tree r (h.subtree v trivial)
  obtain ⟨v, hv, hmax⟩ := Set.exists_max_image A (fun v => T.dist (m v) r) (Set.toFinite _) hA
  -- the subtree of every neighbour of `v` contains `m v`
  have key : ∀ u ∈ A, G.Adj v u → m v ∈ S u := fun u hu huv =>
    step1 h.tree (hm v) (hm u) ((h.adj v trivial u trivial huv.ne).mp huv) (hmax u hu)
  exact ⟨⟨v, hv⟩, (simpIn_iff _).mpr ⟨hv, fun a ha b hb hab => (h.adj a trivial b trivial hab).mpr
    ⟨m v, key a ha.1 ha.2, key b hb.1 hb.2⟩⟩⟩

/-- comb.minors.subtrees.proof. A finite graph with at least one vertex is chordal if and only if
there are a finite tree `T` and subtrees `S v` such that different vertices are neighbours exactly
if their subtrees meet. Examples: a graph that describes which of finitely many intervals of a path
meet is chordal, and the cycle of length 4 is not chordal. -/
theorem subtrees [Finite V] [Nonempty V] (G : SimpleGraph V) :
    (IsChordal G ↔ ∃ (ι : Type) (_ : Finite ι) (T : SimpleGraph ι) (S : V → Set ι), T.IsTree ∧
      (∀ v, (T.induce (S v)).Connected) ∧ ∀ u v, u ≠ v → (G.Adj u v ↔ (S u ∩ S v).Nonempty)) ∧
    (∀ (n : ℕ) (a b : V → Fin n), (∀ v, a v ≤ b v) →
      (∀ u v, u ≠ v → (G.Adj u v ↔ (Set.Icc (a u) (b u) ∩ Set.Icc (a v) (b v)).Nonempty)) →
      IsChordal G) ∧
    ¬ IsChordal (cycleGraph 4) := by
  refine ⟨⟨fun hG => ?_, ?_⟩, fun n a b hab h => ?_, fun h => ?_⟩
  · obtain ⟨ι, hι, T, S, h⟩ := step3 ((chordal G).1.mp hG) (Nat.card V - 1) Set.univ
      (by rw [Set.ncard_univ]; have := Nat.card_pos (α := V); omega)
    exact ⟨ι, hι, T, S, h.tree, fun v => h.subtree v trivial, fun u v => h.adj u trivial v trivial⟩
  · rintro ⟨ι, hι, T, S, h1, h2, h3⟩
    exact step4 ⟨h1, fun v _ => h2 v, fun u _ v _ => h3 u v⟩
  · obtain ⟨v⟩ := ‹Nonempty V›
    refine step4 (T := pathGraph n) (S := fun v => Set.Icc (a v) (b v))
      ⟨isTree_pathGraph.mpr (by have := (a v).2; omega), fun v _ => ?_, fun u _ v _ => h u v⟩
    exact Grid.interval ⟨a v, le_rfl, hab v⟩ fun x hx y hy c h1 h2 =>
      ⟨hx.1.trans h1, h2.trans hy.2⟩
  · -- a simplicial vertex would have two neighbours that are neighbours of each other
    obtain ⟨⟨v, _⟩, hv⟩ := (chordal _).1.mp h Set.univ ⟨0, trivial⟩
    have hc : ∀ v : Fin 4, (cycleGraph 4).Adj v (v + 1) ∧ (cycleGraph 4).Adj v (v - 1) ∧
        v + 1 ≠ v - 1 ∧ ¬ (cycleGraph 4).Adj (v + 1) (v - 1) := by decide
    obtain ⟨h1, h2, h3, h4⟩ := hc v
    exact h4 (((simpIn_iff _).mp hv).2 ⟨trivial, h1⟩ ⟨trivial, h2⟩ h3)

end Arche.Lessons.GraphMinors.Subtrees
