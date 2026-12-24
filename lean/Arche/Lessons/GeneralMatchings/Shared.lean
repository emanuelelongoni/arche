import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Combinatorics.SimpleGraph.Metric
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Algebra.BigOperators.Ring.Nat
import Mathlib.Data.Set.Card
import Mathlib.Tactic

/-!
Common definitions and lemmas for matchings in finite graphs.

A set of edges of `G` is written as a graph `M ≤ G` on the same vertices; `isMatching_iff_edges`
says that `IsMatching` is the usual condition on the set of edges. The graph `G[U]` is written as
`on G U`, a graph on all vertices in which those outside `U` have no edges; `oddComp_induce` and
`perfect_comap` pass to Mathlib's induced graphs.
-/

namespace Arche.Lessons.GeneralMatchings.Shared
open SimpleGraph

variable {V : Type*} {G M N H : SimpleGraph V} {U K L : Set V} {x y z : V}

/-! ### Definitions -/

/-- The edges of `M` belong to `G`, and no two of them have a common end. -/
structure IsMatching (G M : SimpleGraph V) : Prop where
  le : M ≤ G
  unique : ∀ ⦃x y z⦄, M.Adj x y → M.Adj x z → y = z

/-- `M` covers `x`. The vertices that `M` does not cover are those that it misses. -/
def Covers (M : SimpleGraph V) (x : V) : Prop := ∃ y, M.Adj x y

/-- The number of edges. -/
noncomputable def size (M : SimpleGraph V) : ℕ := M.edgeSet.ncard

def IsMaximum (G M : SimpleGraph V) : Prop :=
  IsMatching G M ∧ ∀ N, IsMatching G N → size N ≤ size M

def IsPerfect (G M : SimpleGraph V) : Prop := IsMatching G M ∧ ∀ x, Covers M x

/-- The largest number of edges of a matching. -/
noncomputable def nu (G : SimpleGraph V) : ℕ := sSup {k | ∃ M, IsMatching G M ∧ size M = k}

noncomputable def deficiency (G : SimpleGraph V) : ℕ := Nat.card V - 2 * nu G

/-- The number of components with an odd number of vertices. -/
noncomputable def oddComp (G : SimpleGraph V) : ℕ :=
  {c : G.ConnectedComponent | Odd c.supp.ncard}.ncard

/-- Without any vertex there is a perfect matching. -/
def FactorCritical (G : SimpleGraph V) : Prop :=
  ∀ v, ∃ M, IsPerfect (G.induce ({v}ᶜ : Set V)) M

/-- The edges of `G` with both ends in `U`. -/
def on (G : SimpleGraph V) (U : Set V) : SimpleGraph V where
  Adj x y := G.Adj x y ∧ x ∈ U ∧ y ∈ U
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.2, h.2.1⟩⟩
  loopless := ⟨fun _ h => h.1.ne rfl⟩

@[simp] lemma on_adj : (on G U).Adj x y ↔ G.Adj x y ∧ x ∈ U ∧ y ∈ U := Iff.rfl

/-- The set of vertices of the component of `x` in `G[U]`, for `x ∈ U`. -/
def IsPiece (G : SimpleGraph V) (U K : Set V) : Prop :=
  ∃ x ∈ U, K = {y | (on G U).Reachable x y}

def oddPieces (G : SimpleGraph V) (U : Set V) : Set (Set V) := {K | IsPiece G U K ∧ Odd K.ncard}

/-- The vertices of `U` that `M` misses. -/
def missed (M : SimpleGraph V) (U : Set V) : Set V := {x ∈ U | ¬ Covers M x}

/-! ### Matchings -/

/-- The definition by pairs of vertices agrees with the one by sets of edges. -/
lemma isMatching_iff_edges : IsMatching G M ↔ M.edgeSet ⊆ G.edgeSet ∧
    ∀ e ∈ M.edgeSet, ∀ f ∈ M.edgeSet, ∀ x, x ∈ e → x ∈ f → e = f := by
  constructor
  · refine fun h => ⟨edgeSet_mono h.le, fun e he f hf x hxe hxf => ?_⟩
    obtain ⟨y, rfl⟩ := hxe
    obtain ⟨z, rfl⟩ := hxf
    rw [h.unique ((mem_edgeSet M).1 he) ((mem_edgeSet M).1 hf)]
  · refine fun h => ⟨edgeSet_subset_edgeSet.1 h.1, fun x y z hy hz => ?_⟩
    have := h.2 s(x, y) hy s(x, z) hz x (by simp) (by simp)
    simp only [Sym2.eq_iff, true_and] at this
    exact this.elim id fun h => h.2.trans h.1

lemma IsMatching.mono (h : IsMatching G M) (hN : N ≤ M) : IsMatching G N :=
  ⟨hN.trans h.le, fun _ _ _ a b => h.unique (hN a) (hN b)⟩

lemma IsMatching.toOn (h : IsMatching G M) (hU : ∀ x, Covers M x → x ∈ U) :
    IsMatching (on G U) M :=
  ⟨fun _ _ a => ⟨h.le a, hU _ ⟨_, a⟩, hU _ ⟨_, a.symm⟩⟩, h.unique⟩

lemma IsMatching.ofOn (h : IsMatching (on G U) M) : IsMatching G M :=
  ⟨fun _ _ a => (h.le a).1, h.unique⟩

lemma IsMatching.covers_mem (h : IsMatching (on G U) M) (hx : Covers M x) : x ∈ U :=
  (h.le hx.choose_spec).2.1

lemma IsMatching.restrict (h : IsMatching G M) (U : Set V) : IsMatching (on G U) (on M U) :=
  ⟨fun _ _ a => ⟨h.le a.1, a.2⟩, fun _ _ _ a b => h.unique a.1 b.1⟩

lemma on_univ : on G Set.univ = G := by ext; simp

lemma on_on : on (on G U) K = on G (U ∩ K) := by ext; simp; tauto

section Finite
variable [Finite V]

/-- Each edge has two ends. -/
lemma two_size (h : IsMatching G M) : {x | Covers M x}.ncard = 2 * size M := by
  classical
  have := Fintype.ofFinite V
  have h1 : ∀ x, M.degree x = if Covers M x then 1 else 0 := by
    intro x
    split_ifs with hx
    · obtain ⟨y, hy⟩ := hx
      rw [← card_neighborFinset_eq_degree, Finset.card_eq_one]
      exact ⟨y, by ext z; simpa using ⟨fun a => h.unique a hy, fun e => e ▸ hy⟩⟩
    · rw [← card_neighborFinset_eq_degree, Finset.card_eq_zero]
      ext z; simpa using fun a => hx ⟨z, a⟩
  have h2 := M.sum_degrees_eq_twice_card_edges
  rw [Finset.sum_congr rfl fun x _ => h1 x, Finset.sum_boole] at h2
  rw [size, Set.ncard_eq_toFinset_card', Set.ncard_eq_toFinset_card']
  simpa [edgeFinset] using h2

lemma missed_add (h : IsMatching (on G U) M) : (missed M U).ncard + 2 * size M = U.ncard := by
  rw [← two_size h, ← Set.ncard_union_eq]
  · congr 1; ext x
    simp only [missed, Set.mem_union, Set.mem_ofPred_eq]
    have := h.covers_mem (x := x)
    tauto
  · rw [Set.disjoint_left]; exact fun x a b => a.2 b

lemma bddAbove_size (G : SimpleGraph V) : BddAbove {k | ∃ M, IsMatching G M ∧ size M = k} :=
  ((Set.toFinite {M | IsMatching G M}).image size).bddAbove

lemma size_le_nu (h : IsMatching G M) : size M ≤ nu G :=
  le_csSup (bddAbove_size G) ⟨M, h, rfl⟩

omit [Finite V] in
lemma isMatching_bot (G : SimpleGraph V) : IsMatching G ⊥ :=
  ⟨bot_le, fun _ _ _ h => h.elim⟩

lemma exists_maximum (G : SimpleGraph V) : ∃ M, IsMaximum G M ∧ size M = nu G := by
  obtain ⟨M, h, e⟩ := Nat.sSup_mem (s := {k | ∃ M, IsMatching G M ∧ size M = k})
    ⟨_, ⊥, isMatching_bot G, rfl⟩ (bddAbove_size G)
  exact ⟨M, ⟨h, fun N hN => (size_le_nu hN).trans e.ge⟩, e⟩

lemma isMaximum_iff : IsMaximum G M ↔ IsMatching G M ∧ size M = nu G := by
  refine ⟨fun h => ⟨h.1, (size_le_nu h.1).antisymm ?_⟩, fun h => ⟨h.1, fun N hN => ?_⟩⟩
  · obtain ⟨N, hN, e⟩ := exists_maximum G
    exact e ▸ h.2 N hN.1
  · exact h.2 ▸ size_le_nu hN

lemma missed_maximum (h : IsMaximum (on G U) M) :
    (missed M U).ncard + 2 * nu (on G U) = U.ncard := by
  rw [← (isMaximum_iff.1 h).2]; exact missed_add h.1

/-- Every maximum matching misses `deficiency G` vertices. -/
lemma missed_deficiency (h : IsMaximum G M) :
    (missed M Set.univ).ncard = deficiency G ∧ deficiency G + 2 * nu G = Nat.card V := by
  have := missed_maximum (U := Set.univ) (by rwa [on_univ])
  rw [on_univ, Set.ncard_univ] at this
  unfold deficiency; omega

lemma perfect_iff_deficiency : (∃ M, IsPerfect G M) ↔ deficiency G = 0 := by
  constructor
  · rintro ⟨M, h, hc⟩
    have h1 := two_size h
    rw [show {x | Covers M x} = Set.univ by ext; simp [hc], Set.ncard_univ] at h1
    have := size_le_nu h
    unfold deficiency; omega
  · intro h
    obtain ⟨M, hM, -⟩ := exists_maximum G
    refine ⟨M, hM.1, fun x => by_contra fun hx => ?_⟩
    have h1 := (missed_deficiency hM).1
    rw [h, Set.ncard_eq_zero] at h1
    exact (h1 ▸ (⟨trivial, hx⟩ : x ∈ missed M Set.univ) : x ∈ (∅ : Set V))

end Finite

/-! ### Adding an edge, exchanging a piece -/

lemma sup_edge_adj (hxy : x ≠ y) {a b : V} :
    (M ⊔ edge x y).Adj a b ↔ M.Adj a b ∨ (a = x ∧ b = y) ∨ (a = y ∧ b = x) := by
  rw [sup_adj, edge_adj]
  constructor
  · tauto
  · rintro (h | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · exact .inl h
    · exact .inr ⟨.inl ⟨rfl, rfl⟩, hxy⟩
    · exact .inr ⟨.inr ⟨rfl, rfl⟩, hxy.symm⟩

/-- An edge between two missed vertices can be added. -/
lemma add_edge (h : IsMatching G M) (hG : G.Adj x y) (hx : ¬ Covers M x) (hy : ¬ Covers M y) :
    IsMatching G (M ⊔ edge x y) ∧
      ∀ a, Covers (M ⊔ edge x y) a ↔ Covers M a ∨ a = x ∨ a = y := by
  have e := fun a b => sup_edge_adj (M := M) hG.ne (a := a) (b := b)
  refine ⟨⟨fun a b hab => ?_, fun a b c hb hc => ?_⟩, fun a => ?_⟩
  · rcases (e a b).1 hab with h' | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    exacts [h.le h', hG, hG.symm]
  · have hne := hG.ne
    rcases (e a b).1 hb with h1 | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    rcases (e a c).1 hc with h2 | ⟨h2, h3⟩ | ⟨h2, h3⟩
    all_goals first
      | exact h.unique h1 h2
      | (subst h2; first | exact (hx ⟨_, h1⟩).elim | exact (hy ⟨_, h1⟩).elim
                         | exact h3.symm)
      | exact (hx ⟨_, h2⟩).elim
      | exact (hy ⟨_, h2⟩).elim
      | exact h3.symm
  · unfold Covers
    simp only [e, exists_or]
    simp

lemma size_add_edge [Finite V] (h : IsMatching G M) (hG : G.Adj x y) (hx : ¬ Covers M x)
    (hy : ¬ Covers M y) : size (M ⊔ edge x y) = size M + 1 := by
  obtain ⟨h1, h2⟩ := add_edge h hG hx hy
  have h3 := two_size h1
  rw [show {a | Covers (M ⊔ edge x y) a} = {a | Covers M a} ∪ {x, y} by
    ext a; simp [h2, or_comm, or_assoc], Set.ncard_union_eq, two_size h, Set.ncard_pair hG.ne] at h3
  · omega
  · rw [Set.disjoint_right]; rintro a (rfl | rfl); exacts [hx, hy]

/-- A maximum matching does not miss two neighbours. -/
lemma not_missed_adj [Finite V] (h : IsMaximum G M) (hG : G.Adj x y) (hx : ¬ Covers M x) :
    Covers M y := by
  by_contra hy
  have := h.2 _ (add_edge h.1 hG hx hy).1
  rw [size_add_edge h.1 hG hx hy] at this
  omega

/-- `M` without the edge `xy`. -/
def drop (M : SimpleGraph V) (x y : V) : SimpleGraph V := on M {x, y}ᶜ

lemma drop_matching (h : IsMatching G M) : IsMatching G (drop M x y) :=
  h.mono fun _ _ a => a.1

lemma drop_adj (h : IsMatching G M) (hxy : M.Adj x y) {a b : V} :
    (drop M x y).Adj a b ↔ M.Adj a b ∧ a ≠ x ∧ a ≠ y := by
  simp only [drop, on_adj, Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
  refine and_congr_right fun hab => ⟨And.left, fun ha => ⟨ha, ?_, ?_⟩⟩
  · rintro rfl; exact ha.2 (h.unique hab.symm hxy)
  · rintro rfl; exact ha.1 (h.unique hab.symm hxy.symm)

lemma drop_covers (h : IsMatching G M) (hxy : M.Adj x y) {a : V} :
    Covers (drop M x y) a ↔ Covers M a ∧ a ≠ x ∧ a ≠ y := by
  unfold Covers; simp [drop_adj h hxy]

lemma drop_size [Finite V] (h : IsMatching G M) (hxy : M.Adj x y) :
    size (drop M x y) + 1 = size M := by
  have h1 := two_size (drop_matching (x := x) (y := y) h)
  have h2 := two_size h
  have e : {a | Covers M a} = {a | Covers (drop M x y) a} ∪ {x, y} := by
    ext a
    simp only [Set.mem_ofPred_eq, Set.mem_union, drop_covers h hxy, Set.mem_insert_iff,
      Set.mem_singleton_iff]
    constructor
    · tauto
    · rintro (h1 | rfl | rfl)
      exacts [h1.1, ⟨_, hxy⟩, ⟨_, hxy.symm⟩]
  rw [e, Set.ncard_union_eq, h1, Set.ncard_pair hxy.ne] at h2
  · omega
  · rw [Set.disjoint_right]
    rintro a (rfl | rfl) (ha : Covers _ _)
    exacts [((drop_covers h hxy).1 ha).2.1 rfl, ((drop_covers h hxy).1 ha).2.2 rfl]

/-- If every maximum matching of `G[U]` covers `v`, then `ν` drops by one when `v` is removed. -/
lemma nu_remove [Finite V] {v : V} (hv : ∀ M, IsMaximum (on G U) M → Covers M v) :
    nu (on G (U \ {v})) + 1 = nu (on G U) := by
  have hle : on G (U \ {v}) ≤ on G U := fun a b h => ⟨h.1, h.2.1.1, h.2.2.1⟩
  obtain ⟨M, hM, e⟩ := exists_maximum (on G U)
  obtain ⟨w, hw⟩ := hv M hM
  -- Without its edge at `v` it is a matching of `G - v`.
  have h1 : IsMatching (on G (U \ {v})) (drop M v w) := by
    have h2 := (drop_matching (x := v) (y := w) hM.1).ofOn
    refine h2.toOn fun a ha => ?_
    have := (drop_covers hM.1 hw).1 ha
    exact ⟨hM.1.covers_mem this.1, this.2.1⟩
  have h2 := drop_size hM.1 hw
  have h3 := size_le_nu h1
  obtain ⟨N, hN, e'⟩ := exists_maximum (on G (U \ {v}))
  have h4 : IsMatching (on G U) N := ⟨hN.1.le.trans hle, hN.1.unique⟩
  have h5 := size_le_nu h4
  -- A matching of `G - v` with `ν(G)` edges would be a maximum matching that misses `v`.
  have h6 : size N ≠ nu (on G U) := fun e => by
    obtain ⟨y, hy⟩ := hv N (isMaximum_iff.2 ⟨h4, e⟩)
    exact (hN.1.le hy).2.1.2 rfl
  omega

/-- `M △ C`, where `C` consists of the edges of `M △ N` with both ends in `K`. -/
def swap (M N : SimpleGraph V) (K : Set V) : SimpleGraph V := symmDiff M (on (symmDiff M N) K)

lemma diff_adj : (symmDiff M N).Adj x y ↔ (M.Adj x y ∧ ¬ N.Adj x y) ∨ (N.Adj x y ∧ ¬ M.Adj x y) := by
  simp [symmDiff, sup_adj, sdiff_adj]

lemma ne_of_diff (h : (symmDiff M N).Adj x y) : ¬ (M.Adj x y ↔ N.Adj x y) := by
  rcases diff_adj.1 h with h | h
  exacts [fun e => h.2 (e.1 h.1), fun e => h.2 (e.2 h.1)]

/-- No edge of `H` leaves `K`. -/
def Closed (H : SimpleGraph V) (K : Set V) : Prop := ∀ ⦃x y⦄, H.Adj x y → x ∈ K → y ∈ K

lemma swap_adj (hK : Closed (symmDiff M N) K) :
    ((swap M N K).Adj x y ↔ (x ∈ K ∧ N.Adj x y) ∨ (x ∉ K ∧ M.Adj x y)) := by
  have h1 := @hK x y
  have h2 := @hK y x
  rw [diff_adj] at h1 h2
  rw [M.adj_comm y x, N.adj_comm y x] at h2
  unfold swap
  rw [diff_adj, on_adj, diff_adj]
  tauto

lemma swap_covers (hK : Closed (symmDiff M N) K) :
    Covers (swap M N K) x ↔ (x ∈ K ∧ Covers N x) ∨ (x ∉ K ∧ Covers M x) := by
  unfold Covers
  simp only [swap_adj hK]
  by_cases hx : x ∈ K <;> simp [hx]

lemma swap_matching (hM : IsMatching G M) (hN : IsMatching G N) (hK : Closed (symmDiff M N) K) :
    IsMatching G (swap M N K) := by
  refine ⟨fun x y h => ?_, fun x y z h h' => ?_⟩
  · rcases (swap_adj hK).1 h with h | h
    exacts [hN.le h.2, hM.le h.2]
  · rcases (swap_adj hK).1 h with h | h <;> rcases (swap_adj hK).1 h' with h' | h'
    exacts [hN.unique h.2 h'.2, (h'.1 h.1).elim, (h.1 h'.1).elim, hM.unique h.2 h'.2]

/-- The numbers of edges, counted by the ends in `K`. -/
lemma swap_size [Finite V] (hM : IsMatching G M) (hN : IsMatching G N)
    (hK : Closed (symmDiff M N) K) :
    2 * size (swap M N K) + {x ∈ K | Covers M x}.ncard = 2 * size M + {x ∈ K | Covers N x}.ncard := by
  have e : ∀ S : Set V, S.ncard = (S ∩ K).ncard + (S \ K).ncard := fun S =>
    (Set.ncard_inter_add_ncard_sdiff_eq_ncard S K).symm
  rw [← two_size hM, ← two_size (swap_matching hM hN hK), e {x | Covers M x},
    e {x | Covers (swap M N K) x}]
  have a1 : {x | Covers (swap M N K) x} ∩ K = {x ∈ K | Covers N x} := by
    ext x; simp only [swap_covers hK, Set.mem_inter_iff, Set.mem_ofPred_eq]; tauto
  have a2 : {x | Covers (swap M N K) x} \ K = {x | Covers M x} \ K := by
    ext x; simp only [swap_covers hK, Set.mem_sdiff, Set.mem_ofPred_eq]; tauto
  have a3 : {x | Covers M x} ∩ K = {x ∈ K | Covers M x} := by
    ext x; simp only [Set.mem_inter_iff, Set.mem_ofPred_eq]; tauto
  rw [a1, a2, a3]; omega

/-- A maximum matching of `G[U]` is as large as possible in each part that no edge leaves. -/
lemma local_max [Finite V] (hM : IsMaximum (on G U) M) (hKU : K ⊆ U) (hK : Closed (on G U) K) :
    IsMaximum (on G K) (on M K) := by
  refine ⟨hM.1.ofOn.restrict K, fun N hN => ?_⟩
  have hN' : IsMatching (on G U) N :=
    ⟨fun a b h => ⟨(hN.le h).1, hKU (hN.le h).2.1, hKU (hN.le h).2.2⟩, hN.unique⟩
  have hc : Closed (symmDiff M N) K := fun a b h ha => by
    rcases diff_adj.1 h with h | h
    exacts [hK (hM.1.le h.1) ha, (hN.le h.1).2.2]
  have h1 := swap_size hM.1 hN' hc
  have h2 := hM.2 _ (swap_matching hM.1 hN' hc)
  have h3 := two_size hN
  have h4 := two_size (hM.1.restrict K)
  rw [show {x | Covers N x} = {x ∈ K | Covers N x} from
    Set.ext fun x => ⟨fun h => ⟨hN.covers_mem h, h⟩, And.right⟩] at h3
  rw [show {x | Covers (on M K) x} = {x ∈ K | Covers M x} from Set.ext fun x =>
    ⟨fun ⟨y, h⟩ => ⟨h.2.1, y, h.1⟩, fun ⟨hx, y, h⟩ => ⟨y, h, hx, hK (hM.1.le h) hx⟩⟩] at h4
  omega

lemma missed_local (hM : IsMatching (on G U) M) (hKU : K ⊆ U) (hK : Closed (on G U) K) :
    missed (on M K) K = missed M U ∩ K := by
  ext x
  constructor
  · exact fun ⟨hx, h⟩ => ⟨⟨hKU hx, fun ⟨y, hy⟩ => h ⟨y, hy, hx, hK (hM.le hy) hx⟩⟩, hx⟩
  · exact fun ⟨⟨_, h⟩, hx⟩ => ⟨hx, fun ⟨y, hy⟩ => h ⟨y, hy.1⟩⟩

/-! ### Components -/

lemma reachable_closed (hK : Closed H K) (hx : x ∈ K) (h : H.Reachable x y) : y ∈ K := by
  obtain ⟨p⟩ := h
  induction p with
  | nil => exact hx
  | cons a _ ih => exact ih (hK a hx)

lemma IsPiece.subset (h : IsPiece G U K) : K ⊆ U := by
  obtain ⟨x, hx, rfl⟩ := h
  exact fun y hy => reachable_closed (H := on G U) (fun _ _ a _ => a.2.2) hx hy

lemma IsPiece.closed (h : IsPiece G U K) : Closed (on G U) K := by
  obtain ⟨x, hx, rfl⟩ := h
  exact fun y z a hy => hy.trans a.reachable

lemma IsPiece.nonempty (h : IsPiece G U K) : K.Nonempty := by
  obtain ⟨x, hx, rfl⟩ := h
  exact ⟨x, Reachable.refl _⟩

lemma IsPiece.reachable (h : IsPiece G U K) (hx : x ∈ K) (hy : y ∈ K) :
    (on G U).Reachable x y := by
  obtain ⟨a, ha, rfl⟩ := h
  exact hx.symm.trans hy

lemma IsPiece.eq_of_mem (h : IsPiece G U K) (h' : IsPiece G U L) (hx : x ∈ K) (hy : x ∈ L) :
    K = L := by
  ext y
  exact ⟨fun hK => reachable_closed h'.closed hy (h.reachable hx hK),
    fun hL => reachable_closed h.closed hx (h'.reachable hy hL)⟩

/-- The component that contains `x`. -/
def piece (G : SimpleGraph V) (U : Set V) (x : V) : Set V := {y | (on G U).Reachable x y}

lemma mem_piece : x ∈ piece G U x := Reachable.refl _

lemma isPiece_piece (hx : x ∈ U) : IsPiece G U (piece G U x) := ⟨x, hx, rfl⟩

/-- A nonempty connected set that no edge leaves is a component. -/
lemma isPiece_of (h1 : K ⊆ U) (h2 : K.Nonempty) (h3 : Closed (on G U) K)
    (h4 : ∀ x ∈ K, ∀ y ∈ K, (on G U).Reachable x y) : IsPiece G U K := by
  obtain ⟨x, hx⟩ := h2
  exact ⟨x, h1 hx, Set.ext fun y => ⟨h4 x hx y, reachable_closed h3 hx⟩⟩

/-- If no edge of `G[U]` leaves `K`, the components of `G[U ∩ K]` are those of `G[U]` in `K`. -/
lemma isPiece_inter (hK : Closed (on G U) K) :
    IsPiece G (U ∩ K) L ↔ IsPiece G U L ∧ L ⊆ K := by
  have key : ∀ x ∈ K, ∀ y, (on G U).Reachable x y ↔ (on G (U ∩ K)).Reachable x y := by
    refine fun x hx y => ⟨fun h => ?_, fun h => h.mono ?_⟩
    swap
    · exact fun a b (h : (on G (U ∩ K)).Adj a b) => ⟨h.1, h.2.1.1, h.2.2.1⟩
    have := reachable_closed (H := on G U) (K := {y | y ∈ K ∧ (on G (U ∩ K)).Reachable x y})
      (fun a b hab ha => ⟨hK hab ha.1, ha.2.trans (Adj.reachable
        ⟨hab.1, ⟨hab.2.1, ha.1⟩, hab.2.2, hK hab ha.1⟩)⟩) ⟨hx, Reachable.refl _⟩ h
    exact this.2
  constructor
  · intro h
    refine ⟨?_, fun a ha => (h.subset ha).2⟩
    obtain ⟨x, hx, rfl⟩ := h
    exact ⟨x, hx.1, Set.ext fun y => (key x hx.2 y).symm⟩
  · rintro ⟨⟨x, hx, rfl⟩, h⟩
    have hxK : x ∈ K := h (Reachable.refl x)
    exact ⟨x, ⟨hx, hxK⟩, Set.ext fun y => key x hxK y⟩

/-- Among the vertices of an odd set, not all have their partners in the set. -/
lemma exists_out [Finite V] (h : IsMatching G M) (hodd : Odd K.ncard) (hc : ∀ x ∈ K, Covers M x) :
    ∃ x ∈ K, ∃ y ∉ K, M.Adj x y := by
  by_contra! hno
  have h1 := two_size (h.restrict K)
  rw [show {x | Covers (on M K) x} = K from Set.ext fun x =>
    ⟨fun ⟨y, hy⟩ => hy.2.1, fun hx => (hc x hx).imp fun y hy =>
      ⟨hy, hx, by_contra fun hyK => hno x hx y hyK hy⟩⟩] at h1
  rw [h1] at hodd
  exact (Nat.not_odd_iff_even.2 (even_two_mul _)) hodd

section Count
variable [Finite V]

/-- A set is counted by the components. -/
lemma sum_pieces (G : SimpleGraph V) {X : Set V} (hX : X ⊆ U) :
    ∑ K ∈ (Set.toFinite {K | IsPiece G U K}).toFinset, (X ∩ K).ncard = X.ncard := by
  classical
  have := Fintype.ofFinite V
  rw [Set.ncard_eq_toFinset_card' X, Finset.card_eq_sum_card_fiberwise (f := piece G U)
    (t := (Set.toFinite {K | IsPiece G U K}).toFinset)]
  · refine Finset.sum_congr rfl fun K hK => ?_
    have hK : IsPiece G U K := by simpa using hK
    rw [Set.ncard_eq_toFinset_card']
    congr 1; ext x
    simp only [Set.mem_toFinset, Set.mem_inter_iff, Finset.mem_filter]
    refine and_congr_right fun hx => ⟨fun h => (isPiece_piece (hX hx)).eq_of_mem hK mem_piece h,
      fun h => h ▸ mem_piece⟩
  · intro x hx
    simpa using isPiece_piece (hX (by simpa using hx))

/-- The number of vertices and the number of odd components are both even or both odd. -/
lemma odd_parity (G : SimpleGraph V) (U : Set V) : U.ncard % 2 = (oddPieces G U).ncard % 2 := by
  classical
  have h : ∑ K ∈ (Set.toFinite {K | IsPiece G U K}).toFinset, K.ncard = U.ncard := by
    rw [← sum_pieces G (Set.Subset.refl U)]
    refine Finset.sum_congr rfl fun K hK => ?_
    have hK : IsPiece G U K := by simpa using hK
    rw [Set.inter_eq_self_of_subset_right hK.subset]
  have h1 := Finset.odd_sum_iff_odd_card_odd (s := (Set.toFinite {K | IsPiece G U K}).toFinset)
    (fun K : Set V => K.ncard)
  rw [h, show (Finset.filter (fun K : Set V => Odd K.ncard)
    (Set.toFinite {K | IsPiece G U K}).toFinset).card = (oddPieces G U).ncard by
      rw [← Set.ncard_coe_finset]; congr 1; ext K; simp [oddPieces]] at h1
  rw [Nat.odd_iff, Nat.odd_iff] at h1
  omega

end Count

/-! ### Graphs on other vertices -/

section Comap
variable {W : Type*} {f : W → V}

lemma reachable_comap (hf : Function.Injective f) {U : Set W} {a b : W} :
    (on (G.comap f) U).Reachable a b ↔ (on G (f '' U)).Reachable (f a) (f b) := by
  constructor
  · intro h
    exact reachable_closed (H := on (G.comap f) U) (K := {b | (on G (f '' U)).Reachable (f a) (f b)})
      (fun x y hxy hx => Reachable.trans hx (Adj.reachable (G := on G (f '' U))
        ⟨hxy.1, ⟨x, hxy.2.1, rfl⟩, ⟨y, hxy.2.2, rfl⟩⟩)) (Reachable.refl _) h
  · intro h
    obtain ⟨c, hc, e⟩ := reachable_closed (H := on G (f '' U))
      (K := {y | ∃ c, (on (G.comap f) U).Reachable a c ∧ f c = y})
      (by
        rintro x y ⟨h1, ⟨x', hx, rfl⟩, ⟨y', hy, rfl⟩⟩ ⟨c, hc, e⟩
        obtain rfl := hf e
        exact ⟨y', hc.trans (Adj.reachable ⟨h1, hx, hy⟩), rfl⟩) ⟨a, Reachable.refl _, rfl⟩ h
    exact hf e ▸ hc

lemma isPiece_image (hf : Function.Injective f) {U : Set W} {L : Set V} :
    IsPiece G (f '' U) L ↔ ∃ K, IsPiece (G.comap f) U K ∧ f '' K = L := by
  have key : ∀ a ∈ U, f '' {b | (on (G.comap f) U).Reachable a b} =
      {y | (on G (f '' U)).Reachable (f a) y} := by
    intro a ha
    ext y
    constructor
    · rintro ⟨b, hb, rfl⟩; exact (reachable_comap hf).1 hb
    · intro (hy : (on G (f '' U)).Reachable (f a) y)
      obtain ⟨b, -, rfl⟩ := (isPiece_piece (G := G) (Set.mem_image_of_mem f ha)).subset hy
      exact ⟨b, (reachable_comap hf).2 hy, rfl⟩
  constructor
  · rintro ⟨_, ⟨a, ha, rfl⟩, rfl⟩
    exact ⟨_, ⟨a, ha, rfl⟩, key a ha⟩
  · rintro ⟨_, ⟨a, ha, rfl⟩, rfl⟩
    exact ⟨f a, ⟨a, ha, rfl⟩, key a ha⟩

lemma oddPieces_image (hf : Function.Injective f) {U : Set W} :
    (oddPieces G (f '' U)).ncard = (oddPieces (G.comap f) U).ncard := by
  rw [← Set.ncard_image_of_injective _ hf.image_injective]
  congr 1; ext L
  simp only [oddPieces, Set.mem_ofPred_eq, isPiece_image hf, Set.mem_image]
  constructor
  · rintro ⟨⟨K, hK, rfl⟩, h⟩
    exact ⟨K, ⟨hK, by rwa [Set.ncard_image_of_injective _ hf] at h⟩, rfl⟩
  · rintro ⟨K, ⟨hK, h⟩, rfl⟩
    exact ⟨⟨K, hK, rfl⟩, by rwa [Set.ncard_image_of_injective _ hf]⟩

/-- The components of the induced graph `G[U]` are the sets `K` with `IsPiece G U K`. -/
lemma bij_pieces (G : SimpleGraph V) (U : Set V) :
    Set.BijOn (fun c : (G.induce U).ConnectedComponent => Subtype.val '' c.supp)
      Set.univ {K | IsPiece G U K} := by
  have h0 : IsPiece G U = IsPiece G (Subtype.val '' (Set.univ : Set U)) := by simp
  refine ⟨fun c _ => ?_, fun c _ c' _ h => ?_, fun K hK => ?_⟩
  · obtain ⟨a, rfl⟩ := c.exists_rep
    simp only [Set.mem_ofPred_eq, h0, isPiece_image Subtype.val_injective]
    refine ⟨_, ⟨a, trivial, rfl⟩, ?_⟩
    rw [on_univ]; congr 1; ext b
    exact ⟨fun h => ConnectedComponent.sound (Reachable.symm h),
      fun h => (ConnectedComponent.exact h).symm⟩
  · exact ConnectedComponent.supp_injective (Subtype.val_injective.image_injective h)
  · simp only [Set.mem_ofPred_eq, h0, isPiece_image Subtype.val_injective] at hK
    obtain ⟨_, ⟨a, -, rfl⟩, rfl⟩ := hK
    refine ⟨(G.induce U).connectedComponentMk a, trivial, ?_⟩
    rw [on_univ]; dsimp only; congr 1; ext b
    exact ⟨fun h => (ConnectedComponent.exact h).symm,
      fun h => ConnectedComponent.sound (Reachable.symm h)⟩

/-- `o(G[U])`, counted by sets of vertices. -/
lemma oddComp_induce (G : SimpleGraph V) (U : Set V) :
    oddComp (G.induce U) = (oddPieces G U).ncard := by
  have h := bij_pieces G U
  rw [oddComp, ← (h.injOn.mono (Set.subset_univ _)).ncard_image]
  congr 1; ext L
  simp only [oddPieces, Set.mem_ofPred_eq, Set.mem_image]
  constructor
  · rintro ⟨c, hc, rfl⟩
    exact ⟨h.mapsTo trivial, by rwa [Set.ncard_image_of_injective _ Subtype.val_injective]⟩
  · rintro ⟨hL, ho⟩
    obtain ⟨c, -, rfl⟩ := h.surjOn hL
    exact ⟨c, by rwa [Set.ncard_image_of_injective _ Subtype.val_injective] at ho, rfl⟩

lemma matching_comap (hf : Function.Injective f) (h : IsMatching G M) :
    IsMatching (G.comap f) (M.comap f) :=
  ⟨fun _ _ a => h.le a, fun _ _ _ a b => hf (h.unique a b)⟩

/-- A matching that covers the vertices of `f` alone is a perfect matching of the graph there. -/
lemma perfect_comap (hf : Function.Injective f) (h : IsMatching G M)
    (hc : ∀ x, Covers M x ↔ x ∈ Set.range f) : IsPerfect (G.comap f) (M.comap f) := by
  refine ⟨matching_comap hf h, fun a => ?_⟩
  obtain ⟨y, hy⟩ := (hc (f a)).2 ⟨a, rfl⟩
  obtain ⟨b, rfl⟩ := (hc y).1 ⟨_, hy.symm⟩
  exact ⟨b, hy⟩

end Comap

end Arche.Lessons.GeneralMatchings.Shared
