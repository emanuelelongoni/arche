import Mathlib.Combinatorics.SimpleGraph.Matching
import Mathlib.Combinatorics.SimpleGraph.Connectivity.EdgeConnectivity
import Mathlib.Order.Partition.Finpartition
import Mathlib.Tactic

/-! Two refuted claims: Hall's condition in one graph, and triangles that are glued to themselves. -/

namespace Arche.Lessons.Next.N7Pairs.Refuted
open Finset SimpleGraph

/-! ### Hall's condition in one graph -/

section Hall
variable {V : Type*} {G : SimpleGraph V}

/-- For every set `S` of vertices at least `|S|` vertices have a neighbour in `S`. -/
def Condition [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] : Prop :=
  ∀ S : Finset V, #S ≤ #{y | ∃ x ∈ S, G.Adj y x}

/-- If a permutation moves every vertex along an edge, the condition holds: the images of the
members of `S` are neighbours. -/
lemma condition_of_perm [Fintype V] [DecidableEq V] [DecidableRel G.Adj] (σ : Equiv.Perm V)
    (h : ∀ x, G.Adj x (σ x)) : Condition G := by
  intro S
  rw [← card_image_of_injective S σ.injective]
  refine card_le_card fun y hy => ?_
  obtain ⟨x, hx, rfl⟩ := mem_image.1 hy
  exact mem_filter.2 ⟨mem_univ _, x, hx, (h x).symm⟩

/-- Three vertices cannot be paired. -/
lemma three : ∀ p : Fin 3 → Fin 3, ¬ ∀ j, p j ≠ j ∧ p (p j) = j := by decide

/-- In a perfect matching three vertices do not have all their partners among themselves. -/
lemma not_paired {M : G.Subgraph} (hM : M.IsPerfectMatching) (c : Fin 3 → V)
    (hc : Function.Injective c) (h : ∀ j y, M.Adj (c j) y → ∃ k, y = c k) : False := by
  rw [Subgraph.isPerfectMatching_iff] at hM
  have h' : ∀ j, ∃ k, M.Adj (c j) (c k) := by
    intro j
    obtain ⟨y, hy, -⟩ := hM (c j)
    obtain ⟨k, rfl⟩ := h j y hy
    exact ⟨k, hy⟩
  choose p hp using h'
  refine three p fun j => ⟨fun e => (hp j).ne (by rw [e]), hc ?_⟩
  exact (hM (c (p j))).unique (hp _) (hp j).symm

/-- Two triangles without an edge between them. The vertex `(i, j)` is the vertex `j` of the
triangle `i`. -/
def two : SimpleGraph (Fin 2 × Fin 3) where
  Adj x y := x.1 = y.1 ∧ x.2 ≠ y.2
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h => h.2 rfl⟩

instance : DecidableRel two.Adj := fun _ _ => inferInstanceAs (Decidable (_ ∧ _))

/-- Each vertex goes to the next one in its triangle. -/
def round : Equiv.Perm (Fin 2 × Fin 3) := (Equiv.refl _).prodCongr (Equiv.addRight 1)

lemma round_adj : ∀ x, two.Adj x (round x) := by decide

/-- Each edge lies in one triangle, and so a perfect matching would pair a triangle in itself. -/
lemma two_no (M : two.Subgraph) : ¬ M.IsPerfectMatching := fun hM =>
  not_paired hM (fun j => (0, j)) (fun _ _ h => (Prod.ext_iff.1 h).2) fun _ y h =>
    ⟨y.2, Prod.ext (M.adj_sub h).1.symm rfl⟩

/-- The vertices of the second graph: those of the two triangles, and `u` and `v`. -/
inductive Eight
  | tri (i : Fin 2) (j : Fin 3)
  | u
  | v
  deriving DecidableEq, Fintype

open Eight

/-- Who is joined: inside the triangles, `v` and `u`, and `v` and the vertex `0` of each
triangle. -/
def link : Eight → Eight → Bool
  | tri i j, tri i' j' => i = i' ∧ j ≠ j'
  | tri _ j, v => j = 0
  | v, tri _ j => j = 0
  | u, v => true
  | v, u => true
  | _, _ => false

/-- The connected graph with 8 vertices. -/
def eight : SimpleGraph Eight where
  Adj x y := link x y
  symm := ⟨by decide +kernel⟩
  loopless := ⟨by decide +kernel⟩

instance : DecidableRel eight.Adj := fun x y => inferInstanceAs (Decidable (link x y = true))

/-- Go round both triangles, and exchange `u` and `v`. -/
def turn : Equiv.Perm Eight where
  toFun | tri i j => tri i (j + 1) | u => v | v => u
  invFun | tri i j => tri i (j - 1) | u => v | v => u
  left_inv := by rintro (_ | _ | _) <;> simp
  right_inv := by rintro (_ | _ | _) <;> simp

lemma turn_adj : ∀ x, eight.Adj x (turn x) := by decide +kernel

lemma eight_connected : eight.Connected := by
  have h : ∀ x, eight.Reachable v x := by
    have h0 : ∀ i, eight.Adj v (tri i 0) := by decide +kernel
    rintro (⟨i, j⟩ | _ | _)
    · by_cases hj : j = 0
      · exact hj ▸ (h0 i).reachable
      · refine (h0 i).reachable.trans (Adj.reachable ?_)
        change link _ _ = true
        simpa [link] using Ne.symm hj
    · exact Adj.reachable (by decide +kernel)
    · exact Reachable.refl _
  have : Nonempty Eight := ⟨v⟩
  exact ⟨fun a b => (h a).symm.trans (h b)⟩

lemma u_only : ∀ y, eight.Adj u y ↔ y = v := by decide +kernel

lemma tri_adj : ∀ i j y, eight.Adj (tri i j) y → y = v ∨ ∃ k, y = tri i k := by decide +kernel

/-- In a perfect matching `u` has the partner `v`, and then a triangle is paired in itself. -/
lemma eight_no (M : eight.Subgraph) : ¬ M.IsPerfectMatching := by
  intro hM
  have h := Subgraph.isPerfectMatching_iff.1 hM
  have huv : M.Adj u v := by
    obtain ⟨y, hy, -⟩ := h u
    exact (u_only y).1 (M.adj_sub hy) ▸ hy
  refine not_paired hM (tri 0) (fun _ _ e => (Eight.tri.inj e).2) fun j y hy => ?_
  refine (tri_adj 0 j y (M.adj_sub hy)).resolve_left ?_
  rintro rfl
  exact Eight.noConfusion ((h v).unique hy.symm huv.symm)

/-- **`comb.pairs.false-one-group.witness`**. Two separate triangles (6 vertices) and the connected
graph `eight` (8 vertices, `u` is joined only to `v`) have a permutation along edges, which is not
an exchange in pairs, so they fulfil the condition; they have no perfect matching. So the claim is
false, also for connected graphs. -/
theorem falseOneGroup :
    (Fintype.card (Fin 2 × Fin 3) = 6 ∧ (∀ x, two.Adj x (round x)) ∧
      (∃ x, round (round x) ≠ x) ∧ Condition two ∧ ¬ ∃ M : two.Subgraph, M.IsPerfectMatching) ∧
    (Fintype.card Eight = 8 ∧ eight.Connected ∧ (∀ y, eight.Adj u y ↔ y = v) ∧
      (∀ x, eight.Adj x (turn x)) ∧ (∃ x, turn (turn x) ≠ x) ∧ Condition eight ∧
      ¬ ∃ M : eight.Subgraph, M.IsPerfectMatching) ∧
    (¬ ∀ (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
      Even (Fintype.card V) → Condition G → ∃ M : G.Subgraph, M.IsPerfectMatching) ∧
    ¬ ∀ (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj], G.Connected →
      Even (Fintype.card V) → Condition G → ∃ M : G.Subgraph, M.IsPerfectMatching := by
  have a := condition_of_perm round round_adj
  have b := condition_of_perm turn turn_adj
  have a' : ¬ ∃ M : two.Subgraph, M.IsPerfectMatching := fun ⟨M, hM⟩ => two_no M hM
  have b' : ¬ ∃ M : eight.Subgraph, M.IsPerfectMatching := fun ⟨M, hM⟩ => eight_no M hM
  exact ⟨⟨by decide, round_adj, by decide, a, a'⟩,
    ⟨by decide +kernel, eight_connected, u_only, turn_adj, by decide +kernel, b, b'⟩,
    fun h => a' (h _ two (by decide) a),
    fun h => b' (h _ eight eight_connected (by decide +kernel) b)⟩

end Hall

/-! ### Glued triangles

The triangles are the elements of a finite set `T`. Each has the corners `0, 1, 2`, and its side `k`
goes from the corner `k + 1` to the corner `k + 2`, opposite the corner `k`. So `(t, k)` stands for
a side of `t`, and also for a corner. -/

section Glued
variable {T : Type*}

/-- The sides are divided into pairs: `g` gives each side the one to which it is glued. -/
structure IsGluing (g : T × Fin 3 → T × Fin 3) : Prop where
  back : ∀ s, g (g s) = s
  ne : ∀ s, g s ≠ s

/-- Different triangles such that a side of the one is glued to a side of the other. -/
def Near (g : T × Fin 3 → T × Fin 3) (t t' : T) : Prop := t ≠ t' ∧ ∃ k k', g (t, k) = (t', k')

/-- The triangles are divided into pairs of neighbours. -/
def IsPairing [Fintype T] [DecidableEq T] (g : T × Fin 3 → T × Fin 3)
    (P : Finpartition (univ : Finset T)) : Prop :=
  ∀ K ∈ P.parts, ∃ t t', Near g t t' ∧ K = {t, t'}

/-- The graph of the triangles. -/
def graph (g : T × Fin 3 → T × Fin 3) (hg : IsGluing g) : SimpleGraph T where
  Adj := Near g
  symm := ⟨fun _ _ ⟨h, k, k', e⟩ => ⟨h.symm, k', k, by rw [← e, hg.back]⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

/-- Two corners are put on each other when a side `s` is glued to the side `g s` in the opposite
direction: the beginning of `s` comes to the end of `g s`, and the end to the beginning. -/
def Meet (g : T × Fin 3 → T × Fin 3) (a b : T × Fin 3) : Prop :=
  ∃ s, (a = (s.1, s.2 + 1) ∧ b = ((g s).1, (g s).2 + 2)) ∨
    (a = (s.1, s.2 + 2) ∧ b = ((g s).1, (g s).2 + 1))

/-- The four triangles: `0` is `D`, and `i.succ` is `T_i`. The side `i` of `D` is glued to the side
`0` of `T_i`, and the sides `1` and `2` of `T_i` are glued to each other. -/
def cones (s : Fin 4 × Fin 3) : Fin 4 × Fin 3 :=
  Fin.cases (s.2.succ, 0) (fun i => if s.2 = 0 then (0, i) else (i.succ, -s.2)) s.1

lemma cones_gluing : IsGluing cones := ⟨by decide +kernel, by decide +kernel⟩

/-- Each `T_i` has only `D` as a neighbour. -/
lemma cones_near : ∀ (i : Fin 3) (t : Fin 4), Near cones i.succ t ↔ t = 0 := by
  unfold Near; decide +kernel

/-- `D` would have to be in one pair with each `T_i`. -/
lemma cones_no (P : Finpartition (univ : Finset (Fin 4))) : ¬ IsPairing cones P := by
  intro hP
  have key : ∀ i : Fin 3, ({i.succ, 0} : Finset (Fin 4)) ∈ P.parts := by
    intro i
    obtain ⟨K, hK, hi⟩ := P.exists_mem (mem_univ i.succ)
    obtain ⟨t, t', h, rfl⟩ := hP K hK
    rcases mem_insert.1 hi with rfl | hi
    · exact (cones_near i t').1 h ▸ hK
    · obtain rfl := mem_singleton.1 hi
      have h' : Near cones i.succ t := (graph cones cones_gluing).adj_symm h
      rw [pair_comm]
      exact (cones_near i t).1 h' ▸ hK
  have h := P.eq_of_mem_parts (key 0) (key 1) (a := 0) (by decide) (by decide)
  exact absurd h (by decide)

/-- The edge between `T_i` and `D` is a bridge. -/
lemma cones_bridge (i : Fin 3) : (graph cones cones_gluing).IsBridge s(i.succ, 0) := by
  rw [isBridge_iff]
  rintro ⟨w⟩
  -- Without this edge `T_i` has no neighbour.
  cases w with
  | cons h _ =>
    rw [deleteEdges_adj] at h
    obtain rfl := (cones_near i _).1 h.1
    exact h.2 rfl

/-- To count the classes of the equivalence that `r` generates: `f` is constant on them, and each
`a` is in the class of the member `m (f a)`. -/
lemma card_classes {α : Type*} {n : ℕ} {r : α → α → Prop} (f : α → Fin n) (m : Fin n → α)
    (h1 : ∀ a b, r a b → f a = f b) (h2 : ∀ i, f (m i) = i)
    (h3 : ∀ a, Quot.mk r (m (f a)) = Quot.mk r a) : Nat.card (Quot r) = n := by
  have e : Quot r ≃ Fin n :=
    { toFun := Quot.lift f h1
      invFun := fun i => Quot.mk r (m i)
      left_inv := by rintro ⟨a⟩; exact h3 a
      right_inv := h2 }
  rw [Nat.card_congr e, Nat.card_fin]

/-- There are 4 corners: the tips of the cones, and one more, in which all others lie. -/
lemma cones_corners : Nat.card (Quot (Meet cones)) = 4 := by
  -- The two ends of the side `0` of `T_i` come together, and they lie at the ends of a side of `D`.
  have a : ∀ i : Fin 3, Quot.mk (Meet cones) (i.succ, 1) = Quot.mk _ (i.succ, 2) := fun i =>
    Quot.sound ⟨(i.succ, 2), .inr (by revert i; decide +kernel)⟩
  have b : ∀ i : Fin 3, Quot.mk (Meet cones) (i.succ, 1) = Quot.mk _ (0, i + 2) := fun i =>
    Quot.sound ⟨(i.succ, 0), .inl (by revert i; decide +kernel)⟩
  have c : ∀ i : Fin 3, Quot.mk (Meet cones) (i.succ, 2) = Quot.mk _ (0, i + 1) := fun i =>
    Quot.sound ⟨(i.succ, 0), .inr (by revert i; decide +kernel)⟩
  have d : ∀ i : Fin 3, Quot.mk (Meet cones) (0, i + 2) = Quot.mk _ (0, i + 1) := fun i =>
    (b i).symm.trans ((a i).trans (c i))
  have d1 : Quot.mk (Meet cones) (0, 0) = Quot.mk _ (0, 2) := d 1
  have d2 : Quot.mk (Meet cones) (0, 1) = Quot.mk _ (0, 0) := d 2
  have e : ∀ k : Fin 3, Quot.mk (Meet cones) (0, 0) = Quot.mk _ (0, k) := by
    intro k; fin_cases k
    exacts [rfl, d2.symm, d1]
  refine card_classes (fun s => if s.2 = 0 then s.1 else 0) (fun i => (i, 0)) ?_ (fun _ => rfl) ?_
  · unfold Meet; decide +kernel
  · rintro ⟨t, k⟩
    refine Fin.cases ?_ (fun i => ?_) t
    · by_cases hk : k = 0
      · simp [hk]
      · simpa [hk] using e k
    · fin_cases k
      · rfl
      · exact (e _).trans (b i).symm
      · exact (e _).trans (c i).symm

/-- The number of a side after the gluing: `0, 1, 2` for those of `D`, `3, 4, 5` for the others. -/
def number (s : Fin 4 × Fin 3) : Fin 6 :=
  Fin.cases (Fin.castAdd 3 s.2) (fun i => if s.2 = 0 then Fin.castAdd 3 i else Fin.natAdd 3 i) s.1

/-- There are 6 sides after the gluing. -/
lemma cones_sides : Nat.card (Quot fun s s' => cones s = s') = 6 := by
  let m : Fin 6 → Fin 4 × Fin 3 := ![(0, 0), (0, 1), (0, 2), (1, 1), (2, 1), (3, 1)]
  refine card_classes number m (by decide +kernel) (by decide +kernel) fun a => ?_
  have h : ∀ a, m (number a) = a ∨ cones (m (number a)) = a := by decide +kernel
  rcases h a with h | h
  · rw [h]
  · exact Quot.sound h

/-- **`comb.pairs.false-glued.witness`**. The gluing `cones` of `D = 0` and `T_i = i.succ`: it uses
all 12 sides once, two sides of each `T_i` are glued to each other and the third one to the `i`-th
side of `D`. Each `T_i` has only `D` as a neighbour, by one side, and this edge is a bridge. There
is no division into pairs of neighbours, so the general claim is false. If all sides are glued in
opposite directions, there are 4 corners, 6 sides and 4 triangles. -/
theorem falseGlued :
    (IsGluing cones ∧ Fintype.card (Fin 4 × Fin 3) = 12 ∧
      ∀ i : Fin 3, cones (i.succ, 1) = (i.succ, 2) ∧ cones (i.succ, 0) = (0, i)) ∧
    (∀ (i : Fin 3) (t : Fin 4), Near cones i.succ t ↔ t = 0) ∧
    (∀ (i k : Fin 3), (cones (i.succ, k)).1 = 0 ↔ k = 0) ∧
    (∀ i : Fin 3, (graph cones cones_gluing).IsBridge s(i.succ, 0)) ∧
    (¬ ∃ P, IsPairing cones P) ∧
    (¬ ∀ (T : Type) [Fintype T] [DecidableEq T] (g : T × Fin 3 → T × Fin 3), IsGluing g →
      ∃ P, IsPairing g P) ∧
    Nat.card (Quot (Meet cones)) = 4 ∧ Nat.card (Quot fun s s' => cones s = s') = 6 ∧
      Fintype.card (Fin 4) = 4 := by
  have h : ¬ ∃ P, IsPairing cones P := fun ⟨P, hP⟩ => cones_no P hP
  exact ⟨⟨cones_gluing, by decide, by decide +kernel⟩, cones_near, by decide +kernel, cones_bridge,
    h, fun H => h (H _ cones cones_gluing), cones_corners, cones_sides, by decide⟩

end Glued

end Arche.Lessons.Next.N7Pairs.Refuted
