import Arche.Lessons.TypesOfModels.Fraisse
import Mathlib.ModelTheory.Graph
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Combinatorics.SimpleGraph.Clique

namespace Arche.Lessons.TypesOfModels.Amalgamation
open FirstOrder FirstOrder.Language FirstOrder.Language.Structure CategoryTheory Fraisse

/-- The language of graphs, with one relation of two places. -/
abbrev Lg : FirstOrder.Language := Language.graph

instance : IsEmpty (Lg.Relations 0) := ⟨fun r => nomatch r⟩
instance : Subsingleton (Σ n, Lg.Relations n) := ⟨by rintro ⟨_, ⟨⟩⟩ ⟨_, ⟨⟩⟩; rfl⟩

/-- A graph as a structure. -/
def obj {V : Type} (G : SimpleGraph V) : Bundled.{0} Lg.Structure := ⟨V, G.structure⟩

/-- The class of the finite graphs with a property. -/
def family (P : ∀ V : Type, SimpleGraph V → Prop) : Set (Bundled.{0} Lg.Structure) :=
  {A | Finite A ∧ ∃ G : SimpleGraph A, G.structure = A.str ∧ P A G}

lemma family.out {P : ∀ V : Type, SimpleGraph V → Prop} {A : Bundled.{0} Lg.Structure}
    (h : A ∈ family P) : ∃ (V : Type) (G : SimpleGraph V), A = obj G ∧ Finite V ∧ P V G := by
  obtain ⟨V, S⟩ := A
  obtain ⟨f, G, e, h⟩ := h
  change G.structure = S at e
  exact ⟨V, G, congrArg (fun s => (⟨V, s⟩ : Bundled.{0} Lg.Structure)) e.symm, f, h⟩

variable {V W : Type} {G : SimpleGraph V} {H : SimpleGraph W}

lemma adj_iff (e : obj G ↪[Lg] obj H) (x y : V) : H.Adj (e x) (e y) ↔ G.Adj x y :=
  e.map_rel adj ![x, y]

/-- Embeddings of structures are embeddings of graphs as induced subgraphs. -/
def down (e : obj G ↪[Lg] obj H) : G ↪g H := ⟨⟨e, e.injective⟩, fun {x y} => adj_iff e x y⟩

def up (e : G ↪g H) : obj G ↪[Lg] obj H where
  toFun := e
  inj' := e.injective
  map_fun' := fun f => isEmptyElim f
  map_rel' := by rintro _ ⟨⟩ x; exact e.map_adj_iff

/-- A structure that embeds in a graph is an induced subgraph. -/
lemma pull (A : Bundled.{0} Lg.Structure) (e : A ↪[Lg] obj H) :
    ∃ G : SimpleGraph A, G.structure = A.str ∧ Nonempty (G ↪g H) := by
  refine ⟨H.comap e, ?_, ⟨⟨⟨e, e.injective⟩, Iff.rfl⟩⟩⟩
  ext n f x
  · exact isEmptyElim f
  · cases f
    exact e.map_rel adj x

/-- A property of graphs that passes to induced subgraphs, holds for the empty graph and allows
amalgamation gives a class as in the theorem. -/
lemma graphClass {P : ∀ V : Type, SimpleGraph V → Prop}
    (her : ∀ {V W : Type} {G : SimpleGraph V} {H : SimpleGraph W}, G ↪g H → P W H → P V G)
    (bot : P Empty ⊥) (am : Amalgamation (family P)) : Class (family P) where
  nonempty := ⟨obj (⊥ : SimpleGraph Empty), inferInstanceAs (Finite Empty), ⊥, rfl, bot⟩
  finite := fun _ h => h.1
  iso := by
    intro A hA B ⟨e⟩
    obtain ⟨A, G, rfl, fA, hG⟩ := family.out hA
    obtain ⟨G', h, ⟨i⟩⟩ := pull B e.symm.toEmbedding
    exact ⟨Finite.of_equiv A e.toEquiv, G', h, her i hG⟩
  countable := by
    refine (Set.countable_range fun x : Σ n, SimpleGraph (Fin n) =>
      (Quotient.mk' (obj x.2) : Quotient _)).mono ?_
    rintro _ ⟨_, hA, rfl⟩
    obtain ⟨A, G, rfl, fA, _⟩ := family.out hA
    obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin A
    refine ⟨⟨n, G.comap e.symm⟩, Quotient.sound ⟨⟨e.symm, fun f => isEmptyElim f, ?_⟩⟩⟩
    rintro _ ⟨⟩ x
    exact Iff.rfl
  sub := by
    intro B hB A
    obtain ⟨B, G, rfl, fB, hG⟩ := family.out hB
    have : Finite (obj G) := fB
    obtain ⟨G', h, ⟨i⟩⟩ := pull (H := G) ⟨A, inferInstance⟩ A.subtype
    exact ⟨inferInstance, G', h, her i hG⟩
  amalgamation := am

/-! Graphs without triangles. -/

abbrev Free (V : Type) (G : SimpleGraph V) : Prop := G.CliqueFree 3

lemma free_iff : Free V G ↔ ∀ x y z, G.Adj x y → G.Adj x z → G.Adj y z → False := by
  classical
  constructor
  · intro h x y z a b c
    exact h {x, y, z} (SimpleGraph.is3Clique_triple_iff.mpr ⟨a, b, c⟩)
  · intro h s hs
    obtain ⟨x, y, z, a, b, c, _⟩ := SimpleGraph.is3Clique_iff.mp hs
    exact h x y z a b c

/-- The union of `B` and `C` with exactly `A` in common and no further edges: `p` and `q` are
the inclusions of `B` and `C`, and the edges are those of `B` and those of `C`. -/
lemma union {A B C : Type} {G : SimpleGraph A} {H : SimpleGraph B} {J : SimpleGraph C}
    (f : G ↪g H) (g : G ↪g J) : ∃ (D : Type) (K : SimpleGraph D) (p : H ↪g K) (q : J ↪g K),
      (∀ a, p (f a) = q (g a)) ∧ (∀ d, (∃ b, p b = d) ∨ ∃ c, q c = d) ∧
      (∀ b c, p b = q c → ∃ a, f a = b ∧ g a = c) ∧
      ∀ x y, K.Adj x y → (∃ b b', p b = x ∧ p b' = y) ∨ ∃ c c', q c = x ∧ q c' = y := by
  classical
  let D := B ⊕ {c : C // ∀ a, g a ≠ c}
  let q : C → D := fun c => if h : ∃ a, g a = c then .inl (f h.choose) else
    .inr ⟨c, fun a e => h ⟨a, e⟩⟩
  have q1 (a) : q (g a) = .inl (f a) := by
    have h : ∃ a', g a' = g a := ⟨a, rfl⟩
    simp only [q, dite_eq_left h, g.injective h.choose_spec]
  have q2 (c) (b : B) (e : Sum.inl b = q c) : ∃ a, f a = b ∧ g a = c := by
    by_cases h : ∃ a, g a = c
    · obtain ⟨a, rfl⟩ := h
      rw [q1] at e
      exact ⟨a, (Sum.inl.inj e).symm, rfl⟩
    · simp [q, dite_eq_right h] at e
  have qi : Function.Injective q := by
    intro c c' e
    by_cases h : ∃ a, g a = c
    · obtain ⟨a, rfl⟩ := h
      rw [q1] at e
      obtain ⟨a', i, rfl⟩ := q2 _ _ e
      rw [f.injective i]
    · by_cases h' : ∃ a, g a = c'
      · obtain ⟨a, rfl⟩ := h'
        rw [q1] at e
        obtain ⟨a', _, rfl⟩ := q2 _ _ e.symm
        exact (h ⟨a', rfl⟩).elim
      · have h1 : q c = .inr ⟨c, fun a e => h ⟨a, e⟩⟩ := dite_eq_right h
        have h2 : q c' = .inr ⟨c', fun a e => h' ⟨a, e⟩⟩ := dite_eq_right h'
        rw [h1, h2] at e
        exact congrArg Subtype.val (Sum.inr.inj e)
  let K : SimpleGraph D := H.map Sum.inl ⊔ J.map q
  have adj (x y) : K.Adj x y ↔ (∃ b b', H.Adj b b' ∧ Sum.inl b = x ∧ Sum.inl b' = y) ∨
      ∃ c c', J.Adj c c' ∧ q c = x ∧ q c' = y := by
    exact or_congr (SimpleGraph.map_adj ⟨Sum.inl, Sum.inl_injective⟩ H x y)
      (SimpleGraph.map_adj ⟨q, qi⟩ J x y)
  have pp (b b') : K.Adj (.inl b) (.inl b') ↔ H.Adj b b' := by
    rw [adj]
    refine ⟨?_, fun h => .inl ⟨b, b', h, rfl, rfl⟩⟩
    rintro (⟨_, _, h, i, j⟩ | ⟨c, c', h, i, j⟩)
    · cases i; cases j; exact h
    · obtain ⟨a, rfl, rfl⟩ := q2 _ _ i.symm
      obtain ⟨a', rfl, rfl⟩ := q2 _ _ j.symm
      exact f.map_adj_iff.mpr (g.map_adj_iff.mp h)
  have qq (c c') : K.Adj (q c) (q c') ↔ J.Adj c c' := by
    rw [adj]
    refine ⟨?_, fun h => .inr ⟨c, c', h, rfl, rfl⟩⟩
    rintro (⟨b, b', h, i, j⟩ | ⟨_, _, h, i, j⟩)
    · obtain ⟨a, rfl, rfl⟩ := q2 _ _ i
      obtain ⟨a', rfl, rfl⟩ := q2 _ _ j
      exact g.map_adj_iff.mpr (f.map_adj_iff.mp h)
    · rw [← qi i, ← qi j]; exact h
  refine ⟨D, K, ⟨⟨Sum.inl, Sum.inl_injective⟩, pp _ _⟩, ⟨⟨q, qi⟩, qq _ _⟩,
    fun a => (q1 a).symm, ?_, fun b c e => q2 c b e, ?_⟩
  · rintro (b | ⟨c, hc⟩)
    · exact .inl ⟨b, rfl⟩
    · refine .inr ⟨c, ?_⟩
      have h : ¬ ∃ a, g a = c := fun ⟨a, e⟩ => hc a e
      exact dite_eq_right h
  · intro x y h
    rcases (adj x y).mp h with ⟨b, b', _, i, j⟩ | ⟨c, c', _, i, j⟩
    · exact .inl ⟨b, b', i, j⟩
    · exact .inr ⟨c, c', i, j⟩

/-- A triangle in the union would have one vertex in `B \ A` and one in `C \ A`, and these are
not joined. -/
theorem triangleFree : Amalgamation (family Free) := by
  intro A B C f g hA hB hC
  obtain ⟨A, G, rfl, _, _⟩ := family.out hA
  obtain ⟨B, H, rfl, fB, hH⟩ := family.out hB
  obtain ⟨C, J, rfl, fC, hJ⟩ := family.out hC
  obtain ⟨D, K, p, q, sq, cov, _, edge⟩ := union (down f) (down g)
  have : Finite D := Finite.of_surjective (Sum.elim p q) (by
    intro d
    rcases cov d with ⟨b, h⟩ | ⟨c, h⟩
    · exact ⟨.inl b, h⟩
    · exact ⟨.inr c, h⟩)
  refine ⟨obj K, up p, up q, ⟨this, K, rfl, free_iff.mpr ?_⟩, by ext a; exact sq a⟩
  intro x y z xy xz yz
  -- One of the vertices is not in `B`, and one of them is not in `C`.
  have notB : ∃ v, (v = x ∨ v = y ∨ v = z) ∧ ¬ ∃ b, p b = v := by
    by_contra! h
    obtain ⟨a, rfl⟩ := h x (by simp)
    obtain ⟨b, rfl⟩ := h y (by simp)
    obtain ⟨c, rfl⟩ := h z (by simp)
    rw [p.map_adj_iff] at xy xz yz
    exact free_iff.mp hH a b c xy xz yz
  have notC : ∃ v, (v = x ∨ v = y ∨ v = z) ∧ ¬ ∃ c, q c = v := by
    by_contra! h
    obtain ⟨a, rfl⟩ := h x (by simp)
    obtain ⟨b, rfl⟩ := h y (by simp)
    obtain ⟨c, rfl⟩ := h z (by simp)
    rw [q.map_adj_iff] at xy xz yz
    exact free_iff.mp hJ a b c xy xz yz
  obtain ⟨v, hv, nv⟩ := notB
  obtain ⟨w, hw, nw⟩ := notC
  have ne : v ≠ w := by
    rintro rfl
    exact (cov v).elim nv nw
  have vw : K.Adj v w := by
    rcases hv with rfl | rfl | rfl <;> rcases hw with rfl | rfl | rfl <;>
      first | exact (ne rfl).elim | assumption | (apply SimpleGraph.Adj.symm; assumption)
  rcases edge v w vw with ⟨b, _, h, _⟩ | ⟨_, c, _, h⟩
  · exact nv ⟨b, h⟩
  · exact nw ⟨c, h⟩

lemma freeClass : Class (family Free) :=
  graphClass (fun e h => free_iff.mpr fun x y z a b c => free_iff.mp h _ _ _
    (e.map_adj_iff.mpr a) (e.map_adj_iff.mpr b) (e.map_adj_iff.mpr c)) (by
    rw [free_iff]; exact fun x => x.elim) triangleFree

/-- A structure whose finite substructures are graphs with the property `P` is a graph, and it has
the properties that can be read off from its finite parts. -/
lemma isGraph {P : ∀ V : Type, SimpleGraph V → Prop} {F : Type} [S : Lg.Structure F]
    (h : Inside (family P) F) : ∃ G : SimpleGraph F, G.structure = S := by
  have part (x y : F) : ∃ (T : Type) (K : SimpleGraph T) (e : T → F) (a b : T),
      e a = x ∧ e b = y ∧ ∀ u v, K.Adj u v ↔ RelMap (L := Lg) adj ![e u, e v] := by
    let s : Lg.Substructure F := Substructure.closure Lg {x, y}
    have fs : s.FG := Substructure.fg_closure (Set.toFinite _)
    obtain ⟨_, K, hK, _⟩ := h s fs.finite
    refine ⟨s, K, Subtype.val, ⟨x, Substructure.subset_closure (by simp)⟩,
      ⟨y, Substructure.subset_closure (by simp)⟩, rfl, rfl, fun u v => ?_⟩
    have e1 : K.Adj u v ↔ @RelMap Lg s K.structure 2 adj ![u, v] := Iff.rfl
    rw [e1, hK]
    have := s.subtype.map_rel adj ![u, v]
    rw [← this]
    refine iff_of_eq (congrArg _ ?_)
    ext i; fin_cases i <;> rfl
  refine ⟨⟨fun x y => RelMap (L := Lg) adj ![x, y], ⟨fun x y r => ?_⟩, ⟨fun x r => ?_⟩⟩, ?_⟩
  · obtain ⟨T, K, e, a, b, rfl, rfl, k⟩ := part x y
    exact (k _ _).mp ((k _ _).mpr r).symm
  · obtain ⟨T, K, e, a, b, rfl, _, k⟩ := part x x
    exact K.loopless.irrefl _ ((k a a).mpr r)
  · ext n f x
    · exact isEmptyElim f
    · cases f
      change RelMap (L := Lg) adj ![x 0, x 1] ↔ RelMap (L := Lg) adj x
      refine iff_of_eq (congrArg _ ?_)
      ext i; fin_cases i <;> rfl

/-- The limit has no triangles, since a triangle is a finite part. -/
lemma limitFree (h : Limit (family Free) (obj G)) : Free V G := by
  rw [free_iff]
  intro (x : obj G) (y : obj G) (z : obj G) xy xz yz
  let s : Lg.Substructure (obj G) := Substructure.closure Lg {x, y, z}
  have fs : s.FG := Substructure.fg_closure (Set.toFinite _)
  obtain ⟨T, K, eq, _, hK⟩ := family.out (h.inside s fs.finite)
  have key : ∀ A : Bundled.{0} Lg.Structure, A = obj K → ∀ e : A ↪[Lg] obj G,
      ∀ a b c, e a = x → e b = y → e c = z → False := by
    rintro _ rfl e a b c rfl rfl rfl
    exact free_iff.mp hK a b c ((adj_iff e _ _).mp xy) ((adj_iff e _ _).mp xz)
      ((adj_iff e _ _).mp yz)
  exact key _ eq s.subtype ⟨x, Substructure.subset_closure (by simp)⟩
    ⟨y, Substructure.subset_closure (by simp)⟩ ⟨z, Substructure.subset_closure (by simp)⟩
    rfl rfl rfl

/-- One new vertex, joined to the vertices with the property `Q`. -/
def cone (G : SimpleGraph V) (Q : V → Prop) : SimpleGraph (Option V) where
  Adj a b := match a, b with
    | some a, some b => G.Adj a b
    | some a, none => Q a
    | none, some b => Q b
    | none, none => False
  symm := ⟨by rintro (_ | a) (_ | b) h <;> first | exact h | exact G.symm.symm _ _ h⟩
  loopless := ⟨by rintro (_ | a) h; exacts [h, G.loopless.irrefl _ h]⟩

/-- The vertex joined to all of `U` and to none of `W`. -/
theorem point (h : Limit (family Free) (obj G)) (U W : Finset V) (dis : Disjoint U W)
    (ind : ∀ u ∈ U, ∀ u' ∈ U, ¬ G.Adj u u') :
    ∃ x, x ∉ U ∧ x ∉ W ∧ (∀ u ∈ U, G.Adj u x) ∧ ∀ w ∈ W, ¬ G.Adj w x := by
  classical
  let S : Set V := ↑(U ∪ W)
  let A : SimpleGraph S := G.induce S
  let B := cone A fun a => a.1 ∈ U
  have hA : Free S A := free_iff.mpr fun x y z => free_iff.mp (limitFree h) x y z
  have hB : Free (Option S) B := by
    rw [free_iff]
    rintro (_ | x) (_ | y) (_ | z) xy xz yz
    · exact xy
    · exact xy
    · exact xz
    · exact ind _ xy _ xz yz
    · exact yz
    · exact ind _ xy _ yz xz
    · exact ind _ xz _ yz xy
    · exact free_iff.mp hA x y z xy xz yz
  obtain ⟨e, he⟩ := h.extends freeClass.finite (obj A) ⟨inferInstanceAs (Finite S), A, rfl, hA⟩
    (obj B) ⟨inferInstanceAs (Finite (Option S)), B, rfl, hB⟩
    (up ⟨⟨some, Option.some_injective _⟩, Iff.rfl⟩) (up (SimpleGraph.Embedding.induce S))
  have old (v : V) (hv : v ∈ S) : e (some (⟨v, hv⟩ : S)) = v := he ⟨v, hv⟩
  have new (v : V) (hv : v ∈ S) : e none ≠ v := by
    intro k
    have := e.injective (k.trans (old v hv).symm)
    cases this
  have adj (v : V) (hv : v ∈ S) : G.Adj v (e none) ↔ v ∈ U := by
    have := adj_iff e (some (⟨v, hv⟩ : S)) none
    rw [old v hv] at this
    exact this
  have hU (u) (hu : u ∈ U) : u ∈ S := by simp [S, hu]
  have hW (w) (hw : w ∈ W) : w ∈ S := by simp [S, hw]
  exact ⟨e none, fun m => new _ (hU _ m) rfl, fun m => new _ (hW _ m) rfl,
    fun u m => (adj u (hU u m)).mpr m,
    fun w m k => Finset.disjoint_right.mp dis m ((adj w (hW w m)).mp k)⟩

/-- All countable graphs without triangles are induced subgraphs of the limit: one vertex after
the other is added by the extension property. -/
theorem universal [Countable V] (h : Limit (family Free) (obj H)) (hG : Free V G) :
    Nonempty (G ↪g H) := by
  have : Countable (obj G) := inferInstanceAs (Countable V)
  have inside : Inside (family Free) (obj G) := by
    intro S hS
    obtain ⟨G', e, ⟨i⟩⟩ := pull (H := G) ⟨S, inferInstance⟩ S.subtype
    exact ⟨hS, G', e, free_iff.mpr fun x y z a b c => free_iff.mp hG _ _ _
      (i.map_adj_iff.mpr a) (i.map_adj_iff.mpr b) (i.map_adj_iff.mpr c)⟩
  have em (F : Bundled.{0} Lg.Structure) : IsEmpty (⊥ : Lg.Substructure F) := by
    constructor
    rintro ⟨x, hx⟩
    have : x ∈ ((⊥ : Lg.Substructure F) : Set F) := hx
    rw [← Substructure.closure_empty, Substructure.closure_eq_of_isRelational] at this
    exact this
  have := em (obj G)
  let start : Lg.FGEquiv (obj G) (obj H) :=
    ⟨⟨⊥, _, (emptyMap (⊥ : Lg.Substructure (obj G)) (obj H)).equivRange⟩, Substructure.fg_bot⟩
  obtain ⟨e, _⟩ := embedding_from_cg cg_of_countable start
    (onePoint inside (h.extends freeClass.finite))
  exact ⟨down e⟩

/-- The first half of the example: Henson's graph. -/
theorem henson :
    Class (family Free) ∧
    (∃ (V : Type) (H : SimpleGraph V), Countable V ∧ Limit (family Free) (obj H)) ∧
    ∀ (V : Type) (H : SimpleGraph V), Countable V → Limit (family Free) (obj H) →
      Free V H ∧
      (∀ U W : Finset V, Disjoint U W → (∀ u ∈ U, ∀ u' ∈ U, ¬ H.Adj u u') →
        ∃ x, x ∉ U ∧ x ∉ W ∧ (∀ u ∈ U, H.Adj u x) ∧ ∀ w ∈ W, ¬ H.Adj w x) ∧
      (∀ (W : Type) (G : SimpleGraph W), Countable W → Free W G → Nonempty (G ↪g H)) ∧
      Infinite V ∧
      ∀ M : Bundled.{0} Lg.Structure, Countable M → M ⊨ Lg.completeTheory (obj H) →
        Nonempty (M ≃[Lg] obj H) := by
  refine ⟨freeClass, ?_, fun V H cV h => ⟨limitFree h, point h,
    fun W G cW hG => universal h hG, ?_, fun M cM hM => ?_⟩⟩
  · obtain ⟨⟨F, S⟩, cF, hF⟩ := existence freeClass
    obtain ⟨G, e⟩ := isGraph hF.inside
    refine ⟨F, G, cF, ?_⟩
    have : (⟨F, S⟩ : Bundled.{0} Lg.Structure) = obj G :=
      congrArg (fun s => (⟨F, s⟩ : Bundled.{0} Lg.Structure)) e.symm
    have key : ∀ A : Bundled.{0} Lg.Structure, A = obj G → Limit (family Free) A →
        Limit (family Free) (obj G) := by rintro _ rfl h; exact h
    exact key _ this hF
  · obtain ⟨e⟩ := universal (G := (⊥ : SimpleGraph ℕ)) h (free_iff.mpr fun _ _ _ a => a.elim)
    exact Infinite.of_injective e e.injective
  · have : Countable (obj H) := cV
    exact categorical freeClass h hM

/-! Graphs without cycles. -/

abbrev Forest (V : Type) (G : SimpleGraph V) : Prop := G.IsAcyclic

/-- The two vertices `a` and `b`, not joined. -/
abbrev two : SimpleGraph (Fin 2) := ⊥
/-- The path `a, c, b`. -/
abbrev short : SimpleGraph (Fin 3) := SimpleGraph.pathGraph 3
/-- The path `a, d, e, b`. -/
abbrev long : SimpleGraph (Fin 4) := SimpleGraph.pathGraph 4

/-- `a` and `b` are the ends of the path `a, c, b`. -/
def intoShort : two ↪g short := ⟨⟨![0, 2], by decide⟩, by
  intro x y; fin_cases x <;> fin_cases y <;> simp [SimpleGraph.pathGraph_adj]⟩
/-- `a` and `b` are the ends of the path `a, d, e, b`. -/
def intoLong : two ↪g long := ⟨⟨![0, 3], by decide⟩, by
  intro x y; fin_cases x <;> fin_cases y <;> simp [SimpleGraph.pathGraph_adj]⟩

lemma pathShort (p : short ↪g G) : ∃ w : G.Walk (p 0) (p 2), w.IsPath ∧ w.length = 2 := by
  have a : G.Adj (p 0) (p 1) := p.map_adj_iff.mpr (by simp [SimpleGraph.pathGraph_adj])
  have b : G.Adj (p 1) (p 2) := p.map_adj_iff.mpr (by simp [SimpleGraph.pathGraph_adj])
  exact ⟨.cons a (.cons b .nil), by simp [p.injective.eq_iff], rfl⟩

lemma pathLong (p : long ↪g G) : ∃ w : G.Walk (p 0) (p 3), w.IsPath ∧ w.length = 3 := by
  have a : G.Adj (p 0) (p 1) := p.map_adj_iff.mpr (by simp [SimpleGraph.pathGraph_adj])
  have b : G.Adj (p 1) (p 2) := p.map_adj_iff.mpr (by simp [SimpleGraph.pathGraph_adj])
  have c : G.Adj (p 2) (p 3) := p.map_adj_iff.mpr (by simp [SimpleGraph.pathGraph_adj])
  exact ⟨.cons a (.cons b (.cons c .nil)), by simp [p.injective.eq_iff], rfl⟩

/-- Two different paths from `a` to `b`, because they have different lengths. -/
theorem cycle (p : short ↪g G) (q : long ↪g G) (a : p 0 = q 0) (b : p 2 = q 3) :
    ¬ G.IsAcyclic := by
  intro h
  obtain ⟨v, hv, lv⟩ := pathShort p
  obtain ⟨w, hw, lw⟩ := pathLong q
  have := congrArg (fun r => r.1.length)
    ((h.subsingleton_path _ _).elim ⟨v, hv⟩ ⟨w.copy a.symm b.symm, by simpa using hw⟩)
  simp [lv, lw] at this

lemma distance (h : G.IsAcyclic) {x y : V} (w : G.Walk x y) (hw : w.IsPath) :
    G.dist x y = w.length := by
  obtain ⟨v, hv, l⟩ := w.reachable.exists_path_of_dist
  rw [← l]
  exact congrArg (fun r => r.1.length) ((h.subsingleton_path _ _).elim ⟨v, hv⟩ ⟨w, hw⟩)

/-- The second half of the example. Amalgamation fails for `a, b` in the two paths, and there is
no graph as in part (a) of the theorem, by its converse. The distance of `a` and `b` is 2 in one
path and 3 in the other one. -/
theorem forests :
    (∀ (D : Type) (K : SimpleGraph D) (p : short ↪g K) (q : long ↪g K),
      (∀ v, p (intoShort v) = q (intoLong v)) → ¬ K.IsAcyclic) ∧
    ¬ Amalgamation (family Forest) ∧
    (¬ ∃ (V : Type) (H : SimpleGraph V), Countable V ∧ Limit (family Forest) (obj H)) ∧
    short.dist (intoShort 0) (intoShort 1) = 2 ∧ long.dist (intoLong 0) (intoLong 1) = 3 := by
  have first : ∀ (D : Type) (K : SimpleGraph D) (p : short ↪g K) (q : long ↪g K),
      (∀ v, p (intoShort v) = q (intoLong v)) → ¬ K.IsAcyclic :=
    fun D K p q h => cycle p q (h 0) (h 1)
  have fails : ¬ Amalgamation (family Forest) := by
    intro am
    obtain ⟨D, p, q, hD, e⟩ := am (obj two) (obj short) (obj long) (up intoShort) (up intoLong)
      ⟨inferInstanceAs (Finite (Fin 2)), two, rfl, SimpleGraph.isAcyclic_bot⟩
      ⟨inferInstanceAs (Finite (Fin 3)), short, rfl, SimpleGraph.isAcyclic_pathGraph 3⟩
      ⟨inferInstanceAs (Finite (Fin 4)), long, rfl, SimpleGraph.isAcyclic_pathGraph 4⟩
    obtain ⟨D, K, rfl, _, hK⟩ := family.out hD
    exact first D K (down p) (down q) (fun v => DFunLike.congr_fun e v) hK
  refine ⟨first, fails, ?_, ?_, ?_⟩
  · rintro ⟨V, H, _, h⟩
    exact fails (h.amalgamation fun _ m => m.1)
  · obtain ⟨w, hw, l⟩ := pathShort (SimpleGraph.Embedding.refl (G := short))
    exact (distance (SimpleGraph.isAcyclic_pathGraph 3) w hw).trans l
  · obtain ⟨w, hw, l⟩ := pathLong (SimpleGraph.Embedding.refl (G := long))
    exact (distance (SimpleGraph.isAcyclic_pathGraph 4) w hw).trans l

/-- logic.types.eg-amalgamation, both halves. -/
theorem gluing :
    (Class (family Free) ∧
    (∃ (V : Type) (H : SimpleGraph V), Countable V ∧ Limit (family Free) (obj H)) ∧
    ∀ (V : Type) (H : SimpleGraph V), Countable V → Limit (family Free) (obj H) →
      Free V H ∧
      (∀ U W : Finset V, Disjoint U W → (∀ u ∈ U, ∀ u' ∈ U, ¬ H.Adj u u') →
        ∃ x, x ∉ U ∧ x ∉ W ∧ (∀ u ∈ U, H.Adj u x) ∧ ∀ w ∈ W, ¬ H.Adj w x) ∧
      (∀ (W : Type) (G : SimpleGraph W), Countable W → Free W G → Nonempty (G ↪g H)) ∧
      Infinite V ∧
      ∀ M : Bundled.{0} Lg.Structure, Countable M → M ⊨ Lg.completeTheory (obj H) →
        Nonempty (M ≃[Lg] obj H)) ∧
    (∀ (D : Type) (K : SimpleGraph D) (p : short ↪g K) (q : long ↪g K),
      (∀ v, p (intoShort v) = q (intoLong v)) → ¬ K.IsAcyclic) ∧
    ¬ Amalgamation (family Forest) ∧
    (¬ ∃ (V : Type) (H : SimpleGraph V), Countable V ∧ Limit (family Forest) (obj H)) ∧
    short.dist (intoShort 0) (intoShort 1) = 2 ∧ long.dist (intoLong 0) (intoLong 1) = 3 :=
  ⟨henson, forests⟩

end Arche.Lessons.TypesOfModels.Amalgamation
