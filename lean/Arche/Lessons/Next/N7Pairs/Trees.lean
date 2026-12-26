import Arche.Lessons.GeneralMatchings.Shared
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Tactic

/-! Perfect matchings of trees: the partner of `v` lies in the only odd component of `T - v`. -/

namespace Arche.Lessons.Next.N7Pairs.Trees
open SimpleGraph Arche.Lessons.GeneralMatchings.Shared

variable {V : Type*} {T M N : SimpleGraph V} {K L : Set V} {v w x y : V}

/-! ### Step 1 -/

/-- In a component of `T - v` that does not contain the partner of `v` all vertices have their
partners in the same component. So it is even. -/
lemma partner_mem [Finite V] (hM : IsPerfect T M) (hw : M.Adj v w) (hK : IsPiece T {v}ᶜ K)
    (ho : Odd K.ncard) : w ∈ K := by
  by_contra hn
  obtain ⟨x, hx, y, hy, h⟩ := exists_out hM.1 ho fun x _ => hM.2 x
  refine hy (hK.closed ⟨hM.1.le h, hK.subset hx, fun e => hn ?_⟩ hx)
  obtain rfl := Set.mem_singleton_iff.1 e
  exact hM.1.unique hw h.symm ▸ hx

/-- Exactly one component of `T - v` is odd. -/
lemma one_odd [Finite V] (hM : IsPerfect T M) (v : V) : (oddPieces T {v}ᶜ).ncard = 1 := by
  obtain ⟨w, hw⟩ := hM.2 v
  -- The number of vertices of `T` is even, so that of `T - v` is odd.
  have h1 := two_size hM.1
  rw [show {x | Covers M x} = Set.univ from Set.eq_univ_of_forall hM.2, Set.ncard_univ] at h1
  have h2 := Set.ncard_add_ncard_compl ({v} : Set V)
  rw [Set.ncard_singleton] at h2
  have h3 := odd_parity T {v}ᶜ
  have h4 : (oddPieces T {v}ᶜ).ncard ≤ 1 := (Set.ncard_le_one (Set.toFinite _)).2 fun K hK L hL =>
    hK.1.eq_of_mem hL.1 (partner_mem hM hw hK.1 hK.2) (partner_mem hM hw hL.1 hL.2)
  omega

/-! ### Step 2 -/

/-- Two neighbours of `v` in one component of `T - v` would give a cycle in `T`. -/
lemma one_neighbour (hT : T.IsAcyclic) (hK : IsPiece T {v}ᶜ K) (hx : x ∈ K) (hy : y ∈ K)
    (hvx : T.Adj v x) (hvy : T.Adj v y) : x = y := by
  by_contra hne
  refine isBridge_iff.1 (isAcyclic_iff_forall_adj_isBridge.1 hT hvx) ?_
  have h1 : (T \ fromEdgeSet {s(v, x)}).Adj v y := by
    simp [hvy, hvy.ne, Ne.symm hne, hvx.ne]
  refine h1.reachable.trans (Reachable.mono ?_ (hK.reachable hy hx))
  intro a b h
  have ha : a ≠ v := h.2.1
  have hb : b ≠ v := h.2.2
  simp [h.1, ha, hb]

/-- Each component of `T - v` contains a neighbour of `v`. -/
lemma exists_neighbour (hT : T.Connected) (hK : IsPiece T {v}ᶜ K) : ∃ w ∈ K, T.Adj v w := by
  by_contra! hno
  obtain ⟨x, hx⟩ := hK.nonempty
  refine hK.subset (reachable_closed (H := T) (K := K) (fun a b hab ha => ?_) hx
    (hT.preconnected x v)) rfl
  exact hK.closed ⟨hab, hK.subset ha, fun e => hno a ha (Set.mem_singleton_iff.1 e ▸ hab.symm)⟩ ha

/-- Let `w` be the neighbour of `v` in the component `K` of `T - v`. Without the edge `vw` the tree
falls into `K` and the rest, and the rest is the component of `T - w` that contains `v`. -/
lemma rest (hT : T.IsTree) (hK : IsPiece T {v}ᶜ K) (hw : w ∈ K) (hvw : T.Adj v w) :
    IsPiece T {w}ᶜ Kᶜ := by
  have hv : v ∈ Kᶜ := fun h => hK.subset h rfl
  have hvw' : v ∈ ({w}ᶜ : Set V) := hvw.ne
  -- The only edge between `K` and the rest is `vw`.
  have only : ∀ a b, T.Adj a b → a ∈ K → b ∉ K → b = v ∧ a = w := by
    intro a b hab ha hb
    have e : b = v := by
      by_contra e
      exact hb (hK.closed ⟨hab, hK.subset ha, e⟩ ha)
    subst e
    exact ⟨rfl, one_neighbour hT.isAcyclic hK ha hw hab.symm hvw⟩
  -- The rest is connected.
  have conn : ∀ x ∈ Kᶜ, (on T {w}ᶜ).Reachable v x := by
    intro x hx
    have := reachable_closed (H := T) (K := K ∪ piece T {w}ᶜ v) (fun a b hab ha => ?_)
      (.inr mem_piece) (hT.connected.preconnected v x)
    · exact this.resolve_left hx
    rcases ha with ha | ha
    · by_cases hb : b ∈ K
      · exact .inl hb
      · exact .inr ((only a b hab ha hb).1 ▸ mem_piece)
    · by_cases hb : b = w
      · exact .inl (hb ▸ hw)
      · exact .inr ((isPiece_piece hvw').closed ⟨hab, (isPiece_piece hvw').subset ha, hb⟩ ha)
  refine isPiece_of (fun x hx e => hx (Set.mem_singleton_iff.1 e ▸ hw)) ⟨v, hv⟩ ?_
    fun x hx y hy => (conn x hx).symm.trans (conn y hy)
  intro a b hab ha hb
  exact hab.2.2 (only b a hab.1.symm hb ha).2

/-- The condition is sufficient. -/
lemma sufficient [Finite V] (hT : T.IsTree) (h : ∀ v, (oddPieces T {v}ᶜ).ncard = 1) :
    ∃ M, IsPerfect T M := by
  choose K hK using fun v => Set.ncard_eq_one.1 (h v)
  have hK' : ∀ v, IsPiece T {v}ᶜ (K v) ∧ Odd (K v).ncard := fun v => by
    have : K v ∈ oddPieces T {v}ᶜ := hK v ▸ rfl
    exact this
  -- `f v` is the neighbour of `v` in the odd component of `T - v`.
  choose f hf hvf using fun v => exists_neighbour hT.connected (hK' v).1
  have ff : ∀ v, f (f v) = v := by
    intro v
    -- The number of vertices of `T` is even.
    have h1 := odd_parity T {v}ᶜ
    rw [h v] at h1
    have h2 := Set.ncard_add_ncard_compl ({v} : Set V)
    rw [Set.ncard_singleton] at h2
    -- So the rest is odd too.
    have h3 := Set.ncard_add_ncard_compl (K v)
    have h4 := Nat.odd_iff.1 (hK' v).2
    have h5 := rest hT (hK' v).1 (hf v) (hvf v)
    have h6 : (K v)ᶜ ∈ oddPieces T {f v}ᶜ := ⟨h5, Nat.odd_iff.2 (by omega)⟩
    rw [hK (f v)] at h6
    have h7 : v ∈ K (f v) := by
      rw [← Set.mem_singleton_iff.1 h6]; exact fun h => (hK' v).1.subset h rfl
    exact one_neighbour hT.isAcyclic (hK' (f v)).1 (hf _) h7 (hvf _) (hvf v).symm
  let M : SimpleGraph V :=
    { Adj := fun x y => y = f x
      symm := ⟨fun x y h => by rw [h, ff]⟩
      loopless := ⟨fun x h => (hvf x).ne h⟩ }
  exact ⟨M, ⟨fun x y (h : y = f x) => h ▸ hvf x, fun x y z (h : y = f x) (h' : z = f x) =>
    h.trans h'.symm⟩, fun x => ⟨f x, rfl⟩⟩

/-! ### Step 3 -/

/-- The partner of `v` is the neighbour of `v` in the only odd component of `T - v`. -/
lemma unique_le [Finite V] (hT : T.IsTree) (hM : IsPerfect T M) (hN : IsPerfect T N) : M ≤ N := by
  intro v w h
  obtain ⟨w', h'⟩ := hN.2 v
  obtain ⟨K, hK⟩ := Set.ncard_eq_one.1 (one_odd hM v)
  have hK : K ∈ oddPieces T {v}ᶜ := hK ▸ rfl
  have := one_neighbour hT.isAcyclic hK.1 (partner_mem hM h hK.1 hK.2)
    (partner_mem hN h' hK.1 hK.2) (hM.1.le h) (hN.1.le h')
  exact this ▸ h'

/-- **`x.comb.pairs.trees.solution`**. A finite tree has a perfect matching exactly if for every
vertex `v` exactly one component of `T - v` has an odd number of vertices, and it has at most one
perfect matching. (A tree has at least one vertex by definition.) -/
theorem trees [Finite V] (T : SimpleGraph V) (hT : T.IsTree) :
    ((∃ M, IsPerfect T M) ↔ ∀ v, ∃! c : (T.induce ({v}ᶜ : Set V)).ConnectedComponent,
      Odd c.supp.ncard) ∧
    ∀ M N, IsPerfect T M → IsPerfect T N → M = N := by
  have e : ∀ v, (∃! c : (T.induce ({v}ᶜ : Set V)).ConnectedComponent, Odd c.supp.ncard) ↔
      (oddPieces T {v}ᶜ).ncard = 1 := by
    intro v
    rw [← oddComp_induce, oddComp, Set.ncard_eq_one]
    simp only [Set.eq_singleton_iff_unique_mem, Set.mem_ofPred_eq, ExistsUnique]
  simp only [e]
  exact ⟨⟨fun ⟨_, hM⟩ v => one_odd hM v, sufficient hT⟩,
    fun M N hM hN => le_antisymm (unique_le hT hM hN) (unique_le hT hN hM)⟩

end Arche.Lessons.Next.N7Pairs.Trees
