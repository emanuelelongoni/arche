import Arche.Lessons.GraphMinors.SharedB

/-! Tree decompositions: neighbouring bags separate, and a bag meets every set of a bramble. -/

namespace Arche.Lessons.GraphMinors.Brambles
open SimpleGraph SharedB

variable {V ι : Type*} {G : SimpleGraph V} {T : SimpleGraph ι} {bag : ι → Finset V}

/-- A tree decomposition of `G`: a tree `T` with a bag for each node, such that every vertex and
every edge is in a bag, and the nodes whose bags contain a given vertex form a connected set. -/
structure TreeDecomposition (G : SimpleGraph V) (T : SimpleGraph ι) (bag : ι → Finset V) : Prop where
  tree : T.IsTree
  vertex : ∀ v, ∃ t, v ∈ bag t
  edge : ∀ u v, G.Adj u v → ∃ t, u ∈ bag t ∧ v ∈ bag t
  connected : ∀ v, (T.induce {t | v ∈ bag t}).Connected

/-- The largest number of elements of a bag minus 1. -/
def width [Fintype ι] (bag : ι → Finset V) : ℕ := (Finset.univ.sup fun t => (bag t).card) - 1

/-- `w` is the width of a tree decomposition of `G` along a finite tree. -/
def IsWidth (G : SimpleGraph V) (w : ℕ) : Prop :=
  ∃ (n : ℕ) (T : SimpleGraph (Fin n)) (bag : Fin n → Finset V),
    TreeDecomposition G T bag ∧ width bag = w

/-- The tree-width: the least width of a tree decomposition. -/
noncomputable def treeWidth (G : SimpleGraph V) : ℕ := sInf {w | IsWidth G w}

/-- Two sets of vertices touch: they have a common vertex, or an edge leads from one to the
other. -/
def Touch (G : SimpleGraph V) (A B : Set V) : Prop :=
  (A ∩ B).Nonempty ∨ ∃ a ∈ A, ∃ b ∈ B, G.Adj a b

/-- The component of `t` in `T` without the edge `st`. -/
def side (T : SimpleGraph ι) (s t : ι) : Set ι := {r | (T.deleteEdges {s(s, t)}).Reachable t r}

/-- The union of all bags on the side of `t`. -/
def bags (T : SimpleGraph ι) (bag : ι → Finset V) (s t : ι) : Set V :=
  {v | ∃ r ∈ side T s t, v ∈ bag r}

lemma side_step {s t a b : ι} (ha : a ∈ side T s t) (h : T.Adj a b) (hne : s(a, b) ≠ s(s, t)) :
    b ∈ side T s t :=
  Reachable.trans ha (Adj.reachable (by rw [deleteEdges_adj]; exact ⟨h, hne⟩))

lemma sides_cover (hT : T.Connected) (s t r : ι) : r ∈ side T t s ∨ r ∈ side T s t := by
  refine ((connected_univ_iff.mp hT).2 s r).induct (P := fun r => r ∈ side T t s ∨ r ∈ side T s t)
    (Or.inl (Reachable.refl _)) fun a b ih _ hab _ => ?_
  by_cases he : s(a, b) = s(s, t)
  · rcases Sym2.eq_iff.mp he with ⟨-, rfl⟩ | ⟨-, rfl⟩
    · exact Or.inr (Reachable.refl _)
    · exact Or.inl (Reachable.refl _)
  · rcases ih with ih | ih
    · exact Or.inl (side_step ih hab (by rwa [Sym2.eq_swap (a := t)]))
    · exact Or.inr (side_step ih hab he)

lemma sides_disjoint (hT : T.IsAcyclic) {s t r : ι} (h : T.Adj s t) (h1 : r ∈ side T t s)
    (h2 : r ∈ side T s t) : False := by
  have h3 := isAcyclic_iff_forall_adj_isBridge.mp hT h
  rw [isBridge_iff] at h3
  unfold side at h1 h2
  rw [Sym2.eq_swap] at h1
  exact h3 (Reachable.trans h1 (Reachable.symm h2))

/-- Every path in `T` from one side to the other passes the edge. -/
lemma cross (hT : T.IsTree) {s t a b : ι} {S : Set ι} (h : T.Adj s t) (ha : a ∈ side T t s)
    (hb : b ∈ side T s t) (hj : Joined T.Adj S a b) : s ∈ S ∧ t ∈ S := by
  by_contra hn
  refine sides_disjoint hT.isAcyclic h (hj.induct (P := (· ∈ side T t s)) ha ?_) hb
  intro x y hx hxS hxy hyS
  refine side_step hx hxy fun e => hn ?_
  rcases Sym2.eq_iff.mp e with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact ⟨hyS, hxS⟩
  · exact ⟨hxS, hyS⟩

/-- Step 1. Part (a) holds. -/
lemma step1 (h : TreeDecomposition G T bag) {s t : ι} (hst : T.Adj s t) :
    bags T bag t s ∩ bags T bag s t = ((bag s : Set V) ∩ bag t) ∧
    ∀ u ∈ bags T bag t s, ∀ v ∈ bags T bag s t, ∀ p : G.Walk u v,
      ∃ x ∈ p.support, x ∈ bag s ∧ x ∈ bag t := by
  have h1 : bags T bag t s ∩ bags T bag s t = ((bag s : Set V) ∩ bag t) := by
    ext v
    constructor
    · rintro ⟨⟨a, ha, hva⟩, b, hb, hvb⟩
      exact cross h.tree hst ha hb ((connected_iff.mp (h.connected v)).2 a hva b hvb)
    · rintro ⟨hs, ht⟩
      exact ⟨⟨s, Reachable.refl _, hs⟩, t, Reachable.refl _, ht⟩
  refine ⟨h1, fun u hu v hv p => ?_⟩
  by_contra! hno
  -- no vertex of the path is in both unions
  have hno' : ∀ x ∈ p.support, ¬ (x ∈ bags T bag t s ∧ x ∈ bags T bag s t) := fun x hx hx' => by
    have : x ∈ ((bag s : Set V) ∩ bag t) := h1 ▸ hx'
    exact hno x hx this.1 this.2
  -- an edge of the path leads from the first union to the second
  obtain ⟨d, hd, hd1, hd2⟩ := p.exists_boundary_dart (bags T bag t s) hu
    fun h => hno' v p.end_mem_support ⟨h, hv⟩
  obtain ⟨r, hr1, hr2⟩ := h.edge _ _ d.adj
  rcases sides_cover h.tree.connected s t r with hr | hr
  · exact hd2 ⟨r, hr, hr2⟩
  · exact hno' _ (p.dart_fst_mem_support_of_mem_darts hd) ⟨hd1, r, hr, hr1⟩

/-- The nodes whose bags meet `B`. -/
def nodes (bag : ι → Finset V) (B : Set V) : Set ι := {t | ∃ v ∈ B, v ∈ bag t}

/-- Step 2. The set of all nodes whose bags meet a connected set is connected. -/
lemma step2 (h : TreeDecomposition G T bag) {B : Set V} (hB : (G.induce B).Connected) :
    (T.induce (nodes bag B)).Connected := by
  obtain ⟨⟨u, hu⟩, hj⟩ := connected_iff.mp hB
  refine connected_iff.mpr ⟨(h.vertex u).imp fun t ht => ⟨u, hu, ht⟩, ?_⟩
  -- the nodes of one vertex are joined
  have hone : ∀ v ∈ B, ∀ a b, v ∈ bag a → v ∈ bag b → Joined T.Adj (nodes bag B) a b :=
    fun v hv a b ha hb => ((connected_iff.mp (h.connected v)).2 a ha b hb).mono (fun _ _ k => k)
      fun t ht => ⟨v, hv, ht⟩
  rintro a ⟨x, hx, hxa⟩ b ⟨y, hy, hyb⟩
  refine (hj x hx y hy).induct (P := fun y => ∀ b, y ∈ bag b → Joined T.Adj (nodes bag B) a b)
    (fun b hb => hone x hx a b hxa hb) ?_ b hyb
  intro z w ih hz hzw hw b hb
  obtain ⟨r, hr1, hr2⟩ := h.edge z w hzw
  exact (ih r hr1).trans (hone w hw r b hr2 hb)

/-- A connected set of nodes that does not contain `t` lies on the side of a neighbour of `t`. -/
lemma arrow (hT : T.IsTree) {S : Set ι} (hS : (T.induce S).Connected) {t : ι} (ht : t ∉ S) :
    ∃ t', T.Adj t t' ∧ S ⊆ side T t t' := by
  obtain ⟨⟨a, ha⟩, hj⟩ := connected_iff.mp hS
  obtain ⟨p, hp⟩ := (hT.connected.preconnected t a).exists_isPath
  cases p with
  | nil => exact absurd ha ht
  | @cons _ t' _ h p =>
    obtain ⟨-, hn⟩ := (Walk.cons_isPath_iff _ _).mp hp
    have hstay : ∀ {b c}, b ∈ side T t t' → T.Adj b c → b ≠ t → c ≠ t → c ∈ side T t t' := by
      intro b c hb hbc h1 h2
      refine side_step hb hbc fun e => ?_
      rcases Sym2.eq_iff.mp e with ⟨h, -⟩ | ⟨-, h⟩
      · exact h1 h
      · exact h2 h
    have h1 : a ∈ side T t t' := (joined_of_walk (S := {t}ᶜ) p fun x hx e => hn (e ▸ hx)).induct
      (P := (· ∈ side T t t')) (Reachable.refl _) fun b c hb h1 hbc h2 => hstay hb hbc h1 h2
    exact ⟨t', h, fun b hb => (hj a ha b hb).induct (P := (· ∈ side T t t')) h1
      fun b c hb h1 hbc h2 => hstay hb hbc (fun e => ht (e ▸ h1)) fun e => ht (e ▸ h2)⟩

/-- Step 3. Part (b) holds. -/
lemma step3 [Finite ι] (h : TreeDecomposition G T bag) (F : Set (Set V))
    (hF : ∀ B ∈ F, (G.induce B).Connected) (hT : ∀ A ∈ F, ∀ B ∈ F, Touch G A B) :
    ∃ t, ∀ B ∈ F, ∃ v ∈ B, v ∈ bag t := by
  classical
  have := Fintype.ofFinite ι
  by_contra! hno
  choose B hBF hB using hno
  -- each node `t` points to a neighbour `f t`
  have h1 : ∀ t, ∃ t', T.Adj t t' ∧ nodes bag (B t) ⊆ side T t t' := fun t =>
    arrow h.tree (step2 h (hF _ (hBF t))) fun ⟨v, hv, hvt⟩ => hB t v hv hvt
  choose f hf hside using h1
  -- there are fewer edges than nodes, so an edge is assigned to two nodes
  have hcard := h.tree.card_edgeFinset
  obtain ⟨t, -, s, -, hts, he⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to
    (s := (Finset.univ : Finset ι)) (t := T.edgeFinset) (f := fun t => s(t, f t))
    (by rw [Finset.card_univ]; omega) fun t _ => by simpa using hf t
  obtain ⟨h2, h3⟩ : t = f s ∧ f t = s := by
    rcases Sym2.eq_iff.mp he with ⟨h, -⟩ | h
    · exact absurd h hts
    · exact h
  have ht : nodes bag (B t) ⊆ side T t s := h3 ▸ hside t
  have hs : nodes bag (B s) ⊆ side T s t := by have := hside s; rwa [← h2] at this
  have hst : T.Adj s t := h2 ▸ hf s
  -- but the two sets touch
  obtain ⟨r, hr1, hr2⟩ : ∃ r, r ∈ nodes bag (B t) ∧ r ∈ nodes bag (B s) := by
    rcases hT _ (hBF t) _ (hBF s) with ⟨v, hv1, hv2⟩ | ⟨a, ha, b, hb, hab⟩
    · obtain ⟨r, hr⟩ := h.vertex v
      exact ⟨r, ⟨v, hv1, hr⟩, v, hv2, hr⟩
    · obtain ⟨r, hr1, hr2⟩ := h.edge a b hab
      exact ⟨r, ⟨a, ha, hr1⟩, b, hb, hr2⟩
  exact sides_disjoint h.tree.isAcyclic hst (ht hr1) (hs hr2)

/-- One bag with all vertices is a tree decomposition. -/
lemma exists_width [Fintype V] (G : SimpleGraph V) : ∃ w, IsWidth G w := by
  refine ⟨_, 1, ⊥, fun _ => Finset.univ, ⟨.of_subsingleton, fun v => ⟨0, by simp⟩,
    fun u v _ => ⟨0, by simp⟩, fun v => ?_⟩, rfl⟩
  exact connected_iff.mpr ⟨⟨0, by simp⟩, fun a _ b _ => Subsingleton.elim a b ▸ .refl (by simp)⟩

/-- A lower bound for the width of each tree decomposition is one for the tree-width. -/
lemma le_treeWidth [Finite V] {m : ℕ} (h : ∀ w, IsWidth G w → m ≤ w) : m ≤ treeWidth G := by
  have := Fintype.ofFinite V
  exact h _ (Nat.sInf_mem (s := {w | IsWidth G w}) (exists_width G))

/-- comb.minors.brambles.proof. Let `T` with the bags be a tree decomposition of `G`. (a) For an
edge `st` of `T` the unions of the bags on the two sides have the intersection `bag s ∩ bag t`, and
every path from one union to the other contains a vertex of it. (b) Some bag meets every set of a
family of connected sets any two of which touch. So the tree-width is at least `m - 1` if no set
with fewer than `m` vertices meets all sets of the family. -/
theorem brambles {V : Type*} [Finite V] (G : SimpleGraph V) :
    (∀ {ι : Type*} [Finite ι] (T : SimpleGraph ι) (bag : ι → Finset V),
      TreeDecomposition G T bag →
      (∀ s t, T.Adj s t → bags T bag t s ∩ bags T bag s t = ((bag s : Set V) ∩ bag t) ∧
        ∀ u ∈ bags T bag t s, ∀ v ∈ bags T bag s t, ∀ p : G.Walk u v, p.IsPath →
          ∃ x ∈ p.support, x ∈ bag s ∧ x ∈ bag t) ∧
      ∀ F : Set (Set V), (∀ B ∈ F, (G.induce B).Connected) →
        (∀ A ∈ F, ∀ B ∈ F, Touch G A B) → ∃ t, ∀ B ∈ F, ∃ v ∈ B, v ∈ bag t) ∧
    ∀ F : Set (Set V), (∀ B ∈ F, (G.induce B).Connected) → (∀ A ∈ F, ∀ B ∈ F, Touch G A B) →
      ∀ m : ℕ, (∀ X : Finset V, X.card < m → ∃ B ∈ F, ∀ v ∈ B, v ∉ X) → m - 1 ≤ treeWidth G := by
  refine ⟨fun T bag h => ⟨fun s t hst => ⟨(step1 h hst).1, fun u hu v hv p _ =>
    (step1 h hst).2 u hu v hv p⟩, step3 h⟩, fun F hF hT m hm => le_treeWidth ?_⟩
  rintro w ⟨n, T, bag, h, rfl⟩
  obtain ⟨t, ht⟩ := step3 h F hF hT
  have h1 : m ≤ (bag t).card := by
    by_contra! hlt
    obtain ⟨B, hB, hv⟩ := hm _ hlt
    obtain ⟨v, hvB, hvt⟩ := ht B hB
    exact hv v hvB hvt
  exact Nat.sub_le_sub_right (h1.trans
    (Finset.le_sup (f := fun t => (bag t).card) (Finset.mem_univ t))) 1

end Arche.Lessons.GraphMinors.Brambles
