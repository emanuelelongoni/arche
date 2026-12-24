import Mathlib.GroupTheory.GroupAction.Quotient
import Mathlib.Order.Zorn
import Mathlib.Tactic

/-! Graphs with oriented edges, trees, the graph of the orbits, and step 1 of
grp.trees.structure.proof: a maximal subtree of the graph of the orbits can be lifted. -/
namespace Arche.Lessons.TreeActions.Graphs

/-- A graph has oriented edges `e` with an origin `o e`, and each edge has a reverse edge. The end
`t e` is the origin of the reverse edge. -/
structure SGraph (V E : Type*) where
  o : E → V
  rev : E → E
  rev_rev : ∀ e, rev (rev e) = e
  rev_ne : ∀ e, rev e ≠ e

namespace SGraph
variable {V E : Type*} (X : SGraph V E)

def t (e : E) : V := X.o (X.rev e)
@[simp] lemma t_rev (e : E) : X.t (X.rev e) = X.o e := by rw [t, X.rev_rev]
@[simp] lemma o_rev (e : E) : X.o (X.rev e) = X.t e := rfl

/-- The list of edges is a path from `u` to `v`. -/
def IsPath : V → List E → V → Prop
  | u, [], v => u = v
  | u, e :: l, v => X.o e = u ∧ IsPath (X.t e) l v

/-- The path nowhere turns back. -/
abbrev Reduced (l : List E) : Prop := l.IsChain fun e f => f ≠ X.rev e

/-- A subgraph. -/
@[ext] structure Sub where
  verts : Set V
  edges : Set E
  o_mem : ∀ e ∈ edges, X.o e ∈ verts
  rev_mem : ∀ e ∈ edges, X.rev e ∈ edges

variable {X}
/-- A subgraph is a tree if it is not empty and connected, and if each closed path that is not empty
turns back somewhere. -/
structure Sub.IsTree (S : X.Sub) : Prop where
  nonempty : S.verts.Nonempty
  connected : ∀ u ∈ S.verts, ∀ v ∈ S.verts, ∃ l, (∀ e ∈ l, e ∈ S.edges) ∧ X.IsPath u l v
  turns : ∀ u l, l ≠ [] → (∀ e ∈ l, e ∈ S.edges) → X.IsPath u l u → ¬ X.Reduced l

variable (X)
/-- The whole graph as a subgraph. -/
def whole : X.Sub := ⟨Set.univ, Set.univ, fun _ _ => trivial, fun _ _ => trivial⟩
def IsTree : Prop := X.whole.IsTree
variable {X}

lemma isPath_append {l l' : List E} {u v : V} :
    X.IsPath u (l ++ l') v ↔ ∃ w, X.IsPath u l w ∧ X.IsPath w l' v := by
  induction l generalizing u with
  | nil => simp [IsPath]
  | cons e l ih => simp [IsPath, ih, and_assoc]

lemma turning (l : List E) : ¬ X.Reduced l → ∃ l₁ e l₂, l = l₁ ++ e :: X.rev e :: l₂ := by
  induction l with
  | nil => exact fun h => absurd List.isChain_nil h
  | cons e l ih =>
    intro h
    rcases l with _ | ⟨f, l⟩
    · exact absurd (List.isChain_singleton _) h
    by_cases hf : f = X.rev e
    · subst hf; exact ⟨[], e, l, rfl⟩
    · obtain ⟨l₁, e', l₂, h'⟩ := ih fun hl => h (List.isChain_cons_cons.mpr ⟨hf, hl⟩)
      exact ⟨e :: l₁, e', l₂, by rw [h']; rfl⟩

/-- Each path can be replaced by one that nowhere turns back. -/
lemma reduce {u v : V} (n : ℕ) : ∀ l : List E, l.length ≤ n → X.IsPath u l v →
    ∃ l', (∀ e ∈ l', e ∈ l) ∧ X.IsPath u l' v ∧ X.Reduced l' := by
  induction n with
  | zero =>
    intro l hl h
    obtain rfl := List.length_eq_zero_iff.mp (Nat.le_zero.mp hl)
    exact ⟨[], by simp, h, List.isChain_nil⟩
  | succ n ih =>
    intro l hl h
    by_cases hr : X.Reduced l
    · exact ⟨l, fun _ h => h, h, hr⟩
    obtain ⟨l₁, e, l₂, rfl⟩ := turning l hr
    obtain ⟨w, h1, h2, -, h3⟩ := isPath_append.mp h
    rw [t_rev, h2] at h3
    obtain ⟨l', h4, h5, h6⟩ := ih (l₁ ++ l₂) (by simp at hl ⊢; omega) (isPath_append.mpr ⟨w, h1, h3⟩)
    exact ⟨l', fun e he => by have := h4 e he; simp at this ⊢; tauto, h5, h6⟩

lemma path_end_mem (S : X.Sub) : ∀ (l : List E) (u v : V), u ∈ S.verts → (∀ e ∈ l, e ∈ S.edges) →
    X.IsPath u l v → v ∈ S.verts
  | [], u, v, hu, _, h => by obtain rfl : u = v := h; exact hu
  | e :: l, u, v, _, he, h => path_end_mem S l _ v (S.o_mem _ (S.rev_mem e (he e (by simp))))
      (fun f hf => he f (by simp [hf])) h.2

lemma isPath_reverse : ∀ (l : List E) (u v : V), X.IsPath u l v →
    X.IsPath v (l.map X.rev).reverse u
  | [], _, _, h => Eq.symm h
  | e :: l, u, v, h => by
    rw [List.map_cons, List.reverse_cons]
    exact isPath_append.mpr ⟨_, isPath_reverse l _ v h.2, rfl, by simpa [IsPath] using h.1⟩
end SGraph

open MulAction SGraph
variable {G V E : Type*} [Group G] [MulAction G V] [MulAction G E]

/-- The group acts on the graph, and no element carries an edge to its reverse. -/
structure Acts (G : Type*) {V E : Type*} [Group G] [MulAction G V] [MulAction G E]
    (X : SGraph V E) : Prop where
  o_smul : ∀ (g : G) e, X.o (g • e) = g • X.o e
  rev_smul : ∀ (g : G) e, X.rev (g • e) = g • X.rev e
  no_inversion : ∀ (g : G) e, g • e ≠ X.rev e

variable {X : SGraph V E} (A : Acts G X)

include A in
lemma Acts.t_smul (g : G) (e : E) : X.t (g • e) = g • X.t e := by
  simp only [SGraph.t, A.rev_smul, A.o_smul]

abbrev Orb (G V : Type*) [Group G] [MulAction G V] := orbitRel.Quotient G V
abbrev orb (G : Type*) {V : Type*} [Group G] [MulAction G V] (v : V) : Orb G V := Quotient.mk _ v

lemma orb_eq {u v : V} : orb G u = orb G v ↔ ∃ g : G, g • v = u := Quotient.eq
@[simp] lemma orb_smul (g : G) (v : V) : orb G (g • v) = orb G v := orb_eq.mpr ⟨g, rfl⟩

/-- The graph of the orbits. -/
def quot : SGraph (Orb G V) (Orb G E) where
  o := Quotient.lift (fun e => orb G (X.o e)) (by
    rintro _ e ⟨g, rfl⟩; exact orb_eq.mpr ⟨g, (A.o_smul g e).symm⟩)
  rev := Quotient.lift (fun e => orb G (X.rev e)) (by
    rintro _ e ⟨g, rfl⟩; exact orb_eq.mpr ⟨g, (A.rev_smul g e).symm⟩)
  rev_rev := by rintro ⟨e⟩; exact congrArg (orb G) (X.rev_rev e)
  rev_ne := by
    rintro ⟨e⟩ h
    obtain ⟨g, hg⟩ := orb_eq.mp h
    exact A.no_inversion g e hg

@[simp] lemma quot_o (e : E) : (quot A).o (orb G e) = orb G (X.o e) := rfl
@[simp] lemma quot_rev (e : E) : (quot A).rev (orb G e) = orb G (X.rev e) := rfl
@[simp] lemma quot_t (e : E) : (quot A).t (orb G e) = orb G (X.t e) := rfl

lemma orb_path (l : List E) (u v : V) (h : X.IsPath u l v) :
    (quot A).IsPath (orb G u) (l.map (orb G)) (orb G v) := by
  induction l generalizing u with
  | nil => exact congrArg _ h
  | cons e l ih => exact ⟨congrArg _ h.1, ih _ h.2⟩

/-- An edge over `e` that starts at a given vertex over `o e`. -/
lemma edge_at (e : Orb G E) (v : V) (h : (quot A).o e = orb G v) :
    ∃ f, orb G f = e ∧ X.o f = v := by
  obtain ⟨f, rfl⟩ := Quotient.exists_rep e
  obtain ⟨g, hg⟩ := orb_eq.mp h
  exact ⟨g⁻¹ • f, orb_smul _ _, by rw [A.o_smul, ← hg, inv_smul_smul]⟩

/-! ### Step 1 -/
/-- The subtree of `X` is mapped injectively into `T`. -/
structure Partial (T : (quot A).Sub) (S : X.Sub) : Prop where
  tree : S.IsTree
  inj_verts : Set.InjOn (orb G) S.verts
  inj_edges : Set.InjOn (orb G) S.edges
  maps : ∀ e ∈ S.edges, orb G e ∈ T.edges

/-- The subtree of `X` is mapped bijectively onto `T`. -/
structure Lifts (T : (quot A).Sub) (S : X.Sub) : Prop where
  tree : S.IsTree
  verts : Set.BijOn (orb G) S.verts T.verts
  edges : Set.BijOn (orb G) S.edges T.edges

variable {A}

lemma sub_tree (hX : X.IsTree) (S : X.Sub) (h : S.verts.Nonempty)
    (hc : ∀ u ∈ S.verts, ∀ v ∈ S.verts, ∃ l, (∀ e ∈ l, e ∈ S.edges) ∧ X.IsPath u l v) : S.IsTree :=
  ⟨h, hc, fun u l hl _ hp => hX.turns u l hl (fun _ _ => trivial) hp⟩

instance : PartialOrder X.Sub where
  le S S' := S.verts ⊆ S'.verts ∧ S.edges ⊆ S'.edges
  le_refl _ := ⟨subset_rfl, subset_rfl⟩
  le_trans _ _ _ h h' := ⟨h.1.trans h'.1, h.2.trans h'.2⟩
  le_antisymm _ _ h h' := Sub.ext (h.1.antisymm h'.1) (h.2.antisymm h'.2)

/-- There is a maximal subtree of `X` that is mapped injectively into `T`. -/
lemma exists_maximal (hX : X.IsTree) (T : (quot A).Sub) :
    ∃ S : X.Sub, Partial A T S ∧ ∀ S', Partial A T S' → S ≤ S' → S' = S := by
  obtain ⟨v₀, -⟩ := hX.nonempty
  let S₀ : X.Sub := ⟨{v₀}, ∅, by simp, by simp⟩
  have h₀ : Partial A T S₀ := by
    refine ⟨sub_tree hX _ ⟨v₀, rfl⟩ ?_, by simp [S₀], by simp [S₀], by simp [S₀]⟩
    intro u hu v hv
    exact ⟨[], by simp, (Set.mem_singleton_iff.mp hu).trans (Set.mem_singleton_iff.mp hv).symm⟩
  obtain ⟨S, -, hS⟩ := zorn_le_nonempty₀ {S : X.Sub | Partial A T S} (by
    intro c hc chain S₁ hS₁
    -- the union of a chain is again such a subtree
    let U : X.Sub := ⟨⋃ S ∈ c, S.verts, ⋃ S ∈ c, S.edges, by
        simp only [Set.mem_iUnion]; rintro e ⟨S, hS, he⟩; exact ⟨S, hS, S.o_mem e he⟩, by
        simp only [Set.mem_iUnion]; rintro e ⟨S, hS, he⟩; exact ⟨S, hS, S.rev_mem e he⟩⟩
    have common {S S'} (h : S ∈ c) (h' : S' ∈ c) : ∃ S'' ∈ c, S ≤ S'' ∧ S' ≤ S'' := by
      rcases chain.total h h' with hl | hl
      · exact ⟨S', h', hl, le_rfl⟩
      · exact ⟨S, h, le_rfl, hl⟩
    refine ⟨U, ⟨sub_tree hX U ?_ ?_, ?_, ?_, ?_⟩, fun S hS => ⟨?_, ?_⟩⟩
    · obtain ⟨v, hv⟩ := (hc hS₁).tree.nonempty
      exact ⟨v, Set.mem_biUnion hS₁ hv⟩
    · simp only [U, Set.mem_iUnion]
      rintro u ⟨S, hS, hu⟩ v ⟨S', hS', hv⟩
      obtain ⟨S'', h'', h1, h2⟩ := common hS hS'
      obtain ⟨l, hl, hp⟩ := (hc h'').tree.connected u (h1.1 hu) v (h2.1 hv)
      exact ⟨l, fun e he => ⟨S'', h'', hl e he⟩, hp⟩
    · simp only [U, Set.InjOn, Set.mem_iUnion]
      rintro u ⟨S, hS, hu⟩ v ⟨S', hS', hv⟩
      obtain ⟨S'', h'', h1, h2⟩ := common hS hS'
      exact (hc h'').inj_verts (h1.1 hu) (h2.1 hv)
    · simp only [U, Set.InjOn, Set.mem_iUnion]
      rintro u ⟨S, hS, hu⟩ v ⟨S', hS', hv⟩
      obtain ⟨S'', h'', h1, h2⟩ := common hS hS'
      exact (hc h'').inj_edges (h1.2 hu) (h2.2 hv)
    · simp only [U, Set.mem_iUnion]
      rintro e ⟨S, hS, he⟩
      exact (hc hS).maps e he
    · exact Set.subset_biUnion_of_mem (u := fun S : X.Sub => S.verts) hS
    · exact Set.subset_biUnion_of_mem (u := fun S : X.Sub => S.edges) hS) S₀ h₀
  exact ⟨S, hS.1, fun S' h' hle => le_antisymm (hS.2 h' hle) hle⟩

/-- If all vertices of `T` are in the image of the subtree, all edges are, because a tree has only
one path between two vertices. -/
lemma edges_onto {T : (quot A).Sub} (hT : T.IsTree) {S : X.Sub} (hS : Partial A T S)
    (e : Orb G E) (he : e ∈ T.edges) (h1 : (quot A).o e ∈ orb G '' S.verts)
    (h2 : (quot A).t e ∈ orb G '' S.verts) : e ∈ orb G '' S.edges := by
  by_contra hne
  obtain ⟨u, hu, eu⟩ := h1
  obtain ⟨v, hv, ev⟩ := h2
  obtain ⟨l, hl, hp⟩ := hS.tree.connected v hv u hu
  obtain ⟨l', hl', hp', hr⟩ := reduce l.length l le_rfl hp
  have hl'' : ∀ f ∈ l', f ∈ S.edges := fun f hf => hl f (hl' f hf)
  refine hT.turns ((quot A).o e) (e :: l'.map (orb G)) (by simp) ?_ ?_ ?_
  · intro f hf
    rcases List.mem_cons.mp hf with rfl | hf
    · exact he
    · obtain ⟨f, hf', rfl⟩ := List.mem_map.mp hf; exact hS.maps f (hl'' f hf')
  · refine ⟨rfl, ?_⟩
    rw [← eu, ← ev]; exact orb_path A l' v u hp'
  · refine List.isChain_cons.mpr ⟨?_, ?_⟩
    · intro f hf h
      obtain ⟨f, hf', rfl⟩ := List.mem_map.mp (List.mem_of_mem_head? hf)
      apply hne
      refine ⟨X.rev f, S.rev_mem f (hl'' f hf'), ?_⟩
      rw [← quot_rev A, h, (quot A).rev_rev]
    · refine (List.isChain_map _).mpr ?_
      refine hr.imp_of_mem_imp fun a b ha hb hab h => hab ?_
      rw [quot_rev] at h
      exact hS.inj_edges (hl'' b hb) (S.rev_mem a (hl'' a ha)) h

/-- A path that leaves a set has an edge that leaves it. -/
lemma leaving (Y : SGraph V E) (B : Set V) (l : List E) : ∀ u v, Y.IsPath u l v → u ∈ B → v ∉ B →
    ∃ e ∈ l, Y.o e ∈ B ∧ Y.t e ∉ B := by
  induction l with
  | nil => rintro u v rfl h h'; exact absurd h h'
  | cons e l ih =>
    rintro u v ⟨rfl, hp⟩ hu hv
    by_cases h : Y.t e ∈ B
    · obtain ⟨f, hf, h⟩ := ih _ v hp h hv
      exact ⟨f, by simp [hf], h⟩
    · exact ⟨e, by simp, hu, h⟩

/-- A maximal subtree of `X` that is mapped injectively into a connected subgraph with all vertices
contains a vertex of each orbit. -/
lemma exists_onto (hX : X.IsTree) {T : (quot A).Sub} (hT' : T.verts = Set.univ)
    (hT : ∀ u ∈ T.verts, ∀ v ∈ T.verts, ∃ l, (∀ e ∈ l, e ∈ T.edges) ∧ (quot A).IsPath u l v) :
    ∃ S : X.Sub, Partial A T S ∧ ∀ v, v ∈ orb G '' S.verts := by
  obtain ⟨S, hS, hmax⟩ := exists_maximal hX T
  have down (f : E) (hf : f ∈ S.edges) : (quot A).t (orb G f) ∈ orb G '' S.verts :=
    ⟨X.t f, S.o_mem _ (S.rev_mem f hf), rfl⟩
  have down' (f : E) (hf : f ∈ S.edges) : (quot A).o (orb G f) ∈ orb G '' S.verts :=
    ⟨X.o f, S.o_mem f hf, rfl⟩
  refine ⟨S, hS, ?_⟩
  by_contra hne
  push Not at hne
  obtain ⟨v, hv⟩ := hne
  obtain ⟨u₀, hu₀⟩ := hS.tree.nonempty
  obtain ⟨l, hl, hp⟩ := hT (orb G u₀) (by rw [hT']; trivial) v
    (by rw [hT']; trivial)
  obtain ⟨e, he, ⟨u, hu, eu⟩, h2⟩ := leaving (quot A) (orb G '' S.verts) l _ v hp ⟨u₀, hu₀, rfl⟩ hv
  obtain ⟨f, rfl, hf⟩ := edge_at A e u eu.symm
  -- add the edge `f` and its end
  let S' : X.Sub := ⟨insert (X.t f) S.verts, S.edges ∪ {f, X.rev f}, by
    rintro e (he | rfl | rfl)
    · exact Or.inr (S.o_mem e he)
    · exact Or.inr (hf ▸ hu)
    · exact Or.inl rfl, by
    rintro e (he | rfl | rfl)
    · exact Or.inl (S.rev_mem e he)
    · exact Or.inr (Or.inr rfl)
    · exact Or.inr (Or.inl (X.rev_rev _))⟩
  have n1 : ∀ g ∈ S.edges, orb G g ≠ orb G f := fun g hg h => h2 (h ▸ down g hg)
  have n2 : ∀ g ∈ S.edges, orb G g ≠ orb G (X.rev f) := by
    intro g hg h
    apply h2
    have := down' g hg
    rw [h, quot_o] at this
    exact this
  have n3 : orb G f ≠ orb G (X.rev f) := fun h => (quot A).rev_ne (orb G f) h.symm
  have hS' : Partial A T S' := by
    refine ⟨sub_tree hX S' ⟨u, Or.inr hu⟩ ?_, ?_, ?_, ?_⟩
    · have back : ∀ w ∈ S'.verts, ∃ l, (∀ e ∈ l, e ∈ S'.edges) ∧ X.IsPath w l u := by
        rintro w (rfl | hw)
        · exact ⟨[X.rev f], by simp [S'], rfl, by rw [t_rev]; exact hf⟩
        · obtain ⟨l, hl, hp⟩ := hS.tree.connected w hw u hu
          exact ⟨l, fun e he => Or.inl (hl e he), hp⟩
      intro w hw w' hw'
      obtain ⟨l, hl, hp⟩ := back w hw
      obtain ⟨l', hl', hp'⟩ := back w' hw'
      refine ⟨l ++ (l'.map X.rev).reverse, ?_, isPath_append.mpr ⟨u, hp, isPath_reverse _ _ _ hp'⟩⟩
      intro e he
      rcases List.mem_append.mp he with he | he
      · exact hl e he
      · simp only [List.mem_reverse, List.mem_map] at he
        obtain ⟨e, he', rfl⟩ := he
        exact S'.rev_mem e (hl' e he')
    · refine (Set.injOn_insert fun h => h2 ⟨_, h, rfl⟩).mpr ⟨hS.inj_verts, h2⟩
    · rintro g (hg | rfl | rfl) g' (hg' | rfl | rfl) h
      · exact hS.inj_edges hg hg' h
      · exact absurd h (n1 g hg)
      · exact absurd h (n2 g hg)
      · exact absurd h.symm (n1 g' hg')
      · rfl
      · exact absurd h n3
      · exact absurd h.symm (n2 g' hg')
      · exact absurd h.symm n3
      · rfl
    · rintro g (hg | rfl | rfl)
      · exact hS.maps g hg
      · exact hl _ he
      · exact T.rev_mem _ (hl _ he)
  have := hmax S' hS' ⟨Set.subset_insert _ _, Set.subset_union_left⟩
  exact h2 ⟨X.t f, this ▸ Set.mem_insert _ _, rfl⟩

/-- Step 1. There is a subtree of `X` that is mapped bijectively onto `T`. -/
theorem lift_tree (hX : X.IsTree) {T : (quot A).Sub} (hT : T.IsTree) (hT' : T.verts = Set.univ) :
    ∃ S : X.Sub, Lifts A T S := by
  obtain ⟨S, hS, onto⟩ := exists_onto hX hT' hT.connected
  exact ⟨S, hS.tree, ⟨fun _ _ => by rw [hT']; trivial, hS.inj_verts, fun v _ => onto v⟩,
    ⟨hS.maps, hS.inj_edges, fun e he => edges_onto hT hS e he (onto _) (onto _)⟩⟩

/-- The graph of the orbits has a maximal subtree. -/
theorem exists_maximal_subtree (A : Acts G X) (hX : X.IsTree) :
    ∃ T : (quot A).Sub, T.IsTree ∧ T.verts = Set.univ := by
  obtain ⟨S, hS, onto⟩ := exists_onto (A := A) (T := (quot A).whole) hX rfl (by
    rintro ⟨u⟩ - ⟨v⟩ -
    obtain ⟨l, -, hp⟩ := hX.connected u trivial v trivial
    exact ⟨_, fun _ _ => trivial, orb_path A l u v hp⟩)
  let T : (quot A).Sub := ⟨Set.univ, orb G '' S.edges, fun _ _ => trivial, by
    rintro _ ⟨e, he, rfl⟩; exact ⟨X.rev e, S.rev_mem e he, rfl⟩⟩
  -- a path in the image is the image of a path in the subtree
  have up (l : List (Orb G E)) : ∀ u ∈ S.verts, ∀ v ∈ S.verts, (∀ e ∈ l, e ∈ T.edges) →
      (quot A).IsPath (orb G u) l (orb G v) →
      ∃ l', l = l'.map (orb G) ∧ (∀ e ∈ l', e ∈ S.edges) ∧ X.IsPath u l' v := by
    induction l with
    | nil => intro u hu v hv _ h; exact ⟨[], rfl, by simp, hS.inj_verts hu hv h⟩
    | cons e l ih =>
      rintro u hu v hv hl ⟨h1, h2⟩
      obtain ⟨f, hf, rfl⟩ := hl e List.mem_cons_self
      obtain ⟨l', rfl, h3, h4⟩ := ih (X.t f) (S.o_mem _ (S.rev_mem f hf)) v hv
        (fun e he => hl e (List.mem_cons_of_mem _ he)) h2
      exact ⟨f :: l', rfl, by simpa using ⟨hf, h3⟩, hS.inj_verts (S.o_mem f hf) hu h1, h4⟩
  refine ⟨T, ⟨⟨orb G hX.nonempty.some, trivial⟩, ?_, ?_⟩, rfl⟩
  · intro u _ v _
    obtain ⟨u, hu, rfl⟩ := onto u
    obtain ⟨v, hv, rfl⟩ := onto v
    obtain ⟨l, hl, hp⟩ := hS.tree.connected u hu v hv
    refine ⟨_, ?_, orb_path A l u v hp⟩
    intro e he
    obtain ⟨e, he', rfl⟩ := List.mem_map.mp he
    exact ⟨e, hl e he', rfl⟩
  · intro u l hl h hp hr
    obtain ⟨u, hu, rfl⟩ := onto u
    obtain ⟨l, rfl, h1, h2⟩ := up l u hu u hu h hp
    refine hS.tree.turns u l (by simpa using hl) h1 h2 ?_
    refine ((List.isChain_map _).mp hr).imp fun a b hab h => hab ?_
    rw [h, quot_rev]

end Arche.Lessons.TreeActions.Graphs
