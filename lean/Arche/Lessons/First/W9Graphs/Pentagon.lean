import Mathlib.Combinatorics.SimpleGraph.CycleGraph
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.Powerset
import Mathlib.Tactic

/-!
# The pentagon and its complement

The diagonals of a pentagon form a pentagon. There are `1024` graphs with five given vertices, and
`12` of them are pentagons. The vertices `1, …, 5` of the text are `0, …, 4` here.
-/

namespace Arche.Lessons.First.W9Graphs.Pentagon

open Finset SimpleGraph

/-- The cycle with five vertices. -/
abbrev C5 : SimpleGraph (Fin 5) := cycleGraph 5

/-! ### The complement -/

/-- There are ten pairs of vertices. -/
theorem card_pairs : #{e : Sym2 (Fin 5) | ¬ e.IsDiag} = 10 := by decide

/-- Five of them are edges. -/
theorem edges : C5.edgeFinset = {s(0, 1), s(1, 2), s(2, 3), s(3, 4), s(4, 0)} := by decide

/-- The other five are the diagonals `13`, `35`, `52`, `24`, `41`, and they form the complement. -/
theorem diagonals : C5ᶜ.edgeFinset = {s(0, 2), s(2, 4), s(4, 1), s(1, 3), s(3, 0)} := by decide

/-- The map `1 ↦ 1`, `2 ↦ 3`, `3 ↦ 5`, `4 ↦ 2`, `5 ↦ 4`. -/
def star : Equiv.Perm (Fin 5) where
  toFun := ![0, 2, 4, 1, 3]
  invFun := ![0, 3, 1, 4, 2]
  left_inv := by decide
  right_inv := by decide

/-- It is an isomorphism from the pentagon to its complement. -/
def starIso : C5 ≃g C5ᶜ where
  toEquiv := star
  map_rel_iff' := by decide

/-! ### The number of graphs -/

/-- The pairs of different vertices. -/
abbrev Pair (V : Type*) := {e : Sym2 V // ¬ e.IsDiag}

/-- A graph is given by the set of its edges. -/
def graphEquiv (V : Type*) : SimpleGraph V ≃ Set (Pair V) where
  toFun G := {e | e.1 ∈ G.edgeSet}
  invFun S := fromEdgeSet {e | ∃ h : ¬ e.IsDiag, ⟨e, h⟩ ∈ S}
  left_inv G := by
    ext x y
    simp only [fromEdgeSet_adj, Set.mem_ofPred_eq, mem_edgeSet, Sym2.mk_isDiag_iff]
    exact ⟨fun h => h.1.2, fun h => ⟨⟨h.ne, h⟩, h.ne⟩⟩
  right_inv S := by
    ext ⟨e, he⟩
    induction e with | _ x y =>
    simp only [Set.mem_ofPred_eq, mem_edgeSet, fromEdgeSet_adj]
    exact ⟨fun h => h.1.2, fun h => ⟨⟨he, h⟩, he⟩⟩

/-- There are `2 ^ 10 = 1024` graphs with the vertices `1, …, 5`. -/
theorem card_graphs : Nat.card (SimpleGraph (Fin 5)) = 1024 := by
  have ten : Fintype.card (Pair (Fin 5)) = 10 := by
    rw [Fintype.card_subtype]; exact card_pairs
  rw [Nat.card_congr (graphEquiv (Fin 5)), Nat.card_eq_fintype_card, Fintype.card_set, ten]
  norm_num

/-! ### The number of pentagons -/

/-- The graph of the closed walk `σ 1, σ 2, σ 3, σ 4, σ 5, σ 1`. -/
def walkGraph (σ : Equiv.Perm (Fin 5)) : SimpleGraph (Fin 5) := C5.comap σ.symm

/-- In it `σ i` and `σ j` are neighbours exactly if `i` and `j` are neighbours in the cycle. -/
theorem walkGraph_adj (σ : Equiv.Perm (Fin 5)) (i j : Fin 5) :
    (walkGraph σ).Adj (σ i) (σ j) ↔ C5.Adj i j := by simp [walkGraph]

/-- The graphs isomorphic to the pentagon are the graphs of the orders of the vertices. -/
theorem iso_iff (G : SimpleGraph (Fin 5)) :
    Nonempty (G ≃g C5) ↔ ∃ σ, walkGraph σ = G := by
  constructor
  · rintro ⟨e⟩
    refine ⟨e.toEquiv.symm, ?_⟩
    ext x y
    exact e.map_adj_iff
  · rintro ⟨σ, rfl⟩
    exact ⟨⟨σ.symm, Iff.rfl⟩⟩

/-- The order that begins at the place `t.1` and goes forward or backward. -/
def shift (t : Fin 5 × Bool) : Equiv.Perm (Fin 5) :=
  if t.2 then Equiv.addLeft t.1 else Equiv.subLeft t.1

/-- The ten choices of a beginning and a direction are different orders. -/
theorem shift_injective : Function.Injective shift := by
  have h : ∀ s t : Fin 5 × Bool, shift s 0 = shift t 0 → shift s 1 = shift t 1 → s = t := by
    decide
  exact fun s t e => h s t (by rw [e]) (by rw [e])

/-- Each of them walks around the pentagon. -/
theorem shift_adj : ∀ (t : Fin 5 × Bool) (i j : Fin 5),
    C5.Adj (shift t i) (shift t j) ↔ C5.Adj i j := by decide

/-- A walk around the pentagon through different vertices goes on in the direction in which it
begins. -/
theorem goes_on : ∀ a b c : Fin 5, C5.Adj a b → C5.Adj b c → a ≠ c → c - b = b - a := by decide

/-- Every order that walks around the pentagon is one of the ten. -/
theorem eq_shift (τ : Equiv.Perm (Fin 5)) (h : ∀ i j, C5.Adj i j → C5.Adj (τ i) (τ j)) :
    ∃ t, shift t = τ := by
  have step (i j k : Fin 5) (hij : C5.Adj i j) (hjk : C5.Adj j k) (ne : i ≠ k) :
      τ k = τ j + (τ j - τ i) := by
    rw [← goes_on _ _ _ (h i j hij) (h j k hjk) (τ.injective.ne ne)]; abel
  have h2 := step 0 1 2 (by decide) (by decide) (by decide)
  have h3 := step 1 2 3 (by decide) (by decide) (by decide)
  have h4 := step 2 3 4 (by decide) (by decide) (by decide)
  rw [h2] at h3 h4
  rw [h3] at h4
  have values : ∀ a b : Fin 5, C5.Adj a b → ∃ t : Fin 5 × Bool, shift t 0 = a ∧ shift t 1 = b ∧
      shift t 2 = b + (b - a) ∧ shift t 3 = b + (b - a) + (b + (b - a) - b) ∧
      shift t 4 = b + (b - a) + (b + (b - a) - b) +
        (b + (b - a) + (b + (b - a) - b) - (b + (b - a))) := by decide
  obtain ⟨t, t0, t1, t2, t3, t4⟩ := values _ _ (h 0 1 (by decide))
  refine ⟨t, Equiv.ext fun i => ?_⟩
  fin_cases i
  exacts [t0, t1, t2.trans h2.symm, t3.trans h3.symm, t4.trans h4.symm]

/-- The orders that give the same cycle as `σ` are `σ` after the ten walks around it. -/
theorem same_cycle (σ : Equiv.Perm (Fin 5)) :
    ({ρ | walkGraph ρ = walkGraph σ} : Set (Equiv.Perm (Fin 5))) =
      Set.range fun t => (shift t).trans σ := by
  ext ρ
  simp only [Set.mem_ofPred_eq, Set.mem_range]
  constructor
  · intro e
    obtain ⟨t, ht⟩ := eq_shift (ρ.trans σ.symm) fun i j a => by
      rw [← walkGraph_adj ρ, e] at a
      exact a
    exact ⟨t, by rw [ht]; ext i; simp⟩
  · rintro ⟨t, rfl⟩
    ext x y
    obtain ⟨i, rfl⟩ := ((shift t).trans σ).surjective x
    obtain ⟨j, rfl⟩ := ((shift t).trans σ).surjective y
    rw [walkGraph_adj, Equiv.trans_apply, Equiv.trans_apply, walkGraph_adj, shift_adj]

/-- If every value in `t` is taken `k` times on `s`, then `s` has `k` times as many elements. -/
theorem card_of_fibres {α β : Type*} [DecidableEq β] {s : Finset α} {t : Finset β} {n k m : ℕ}
    (f : α → β) (maps : ∀ a ∈ s, f a ∈ t) (fibre : ∀ b ∈ t, #{a ∈ s | f a = b} = k)
    (hs : #s = n) (hk : 0 < k) (hn : n = m * k) : #t = m := by
  have count := card_eq_sum_card_fiberwise (f := f) (s := s) (t := t) maps
  rw [sum_congr rfl fibre, sum_const, smul_eq_mul, hs, hn] at count
  exact (Nat.eq_of_mul_eq_mul_right hk count).symm

open scoped Classical in
/-- The graphs with the vertices `1, …, 5` that are isomorphic to the pentagon. -/
noncomputable def pentagons : Finset (SimpleGraph (Fin 5)) := {G | Nonempty (G ≃g C5)}

theorem mem_pentagons {G : SimpleGraph (Fin 5)} : G ∈ pentagons ↔ Nonempty (G ≃g C5) := by
  simp [pentagons]

/-- The `120` orders give each pentagon ten times, so there are twelve. -/
theorem card_pentagons : #pentagons = 12 := by
  classical
  have orders : #(univ : Finset (Equiv.Perm (Fin 5))) = 120 := by
    rw [card_univ, Fintype.card_perm, Fintype.card_fin]; simp [Nat.factorial]
  have fibre : ∀ G ∈ pentagons, #{ρ : Equiv.Perm (Fin 5) | walkGraph ρ = G} = 10 := by
    intro G hG
    obtain ⟨σ, rfl⟩ := (iso_iff G).mp (mem_pentagons.mp hG)
    have inj : Function.Injective fun t => (shift t).trans σ := fun s t e =>
      shift_injective (Equiv.ext fun i => σ.injective (congrArg (· i) e))
    have eq : ({ρ | walkGraph ρ = walkGraph σ} : Finset (Equiv.Perm (Fin 5))) =
        univ.image fun t => (shift t).trans σ := by
      apply coe_injective
      simpa using same_cycle σ
    rw [eq, card_image_of_injective _ inj]
    simp
  exact card_of_fibres walkGraph (fun σ _ => mem_pentagons.mpr ((iso_iff _).mpr ⟨σ, rfl⟩)) fibre
    orders (by norm_num) (by norm_num)

/-- The complement of a pentagon is a pentagon. -/
theorem compl_mem {G : SimpleGraph (Fin 5)} (h : G ∈ pentagons) : Gᶜ ∈ pentagons := by
  classical
  obtain ⟨e⟩ := mem_pentagons.mp h
  have ec : Gᶜ ≃g C5ᶜ := ⟨e.toEquiv, fun {x y} => by
    simpa [compl_adj] using fun _ => not_congr (e.map_adj_iff (v := x) (w := y))⟩
  exact mem_pentagons.mpr ⟨ec.trans starIso.symm⟩

/-- A graph with two vertices or more is not its own complement. -/
theorem compl_ne (G : SimpleGraph (Fin 5)) : Gᶜ ≠ G := fun e => by
  have := congrArg (fun H : SimpleGraph (Fin 5) => H.Adj 0 1) e
  simp [compl_adj] at this

open scoped Classical in
/-- The pairs `{G, Gᶜ}` of a pentagon and its complement. -/
noncomputable def couples : Finset (Finset (SimpleGraph (Fin 5))) :=
  pentagons.image fun G => {G, Gᶜ}

/-- The twelve pentagons form six pairs of a graph and its complement. -/
theorem card_couples : #couples = 6 := by
  classical
  have fibre : ∀ P ∈ couples, #{G ∈ pentagons | ({G, Gᶜ} : Finset _) = P} = 2 := by
    intro P hP
    obtain ⟨G, hG, rfl⟩ := mem_image.mp hP
    have eq : ({H ∈ pentagons | ({H, Hᶜ} : Finset _) = {G, Gᶜ}}) = {G, Gᶜ} := by
      ext H
      simp only [mem_filter, mem_insert, mem_singleton]
      constructor
      · rintro ⟨-, e⟩
        have : H ∈ ({G, Gᶜ} : Finset _) := e ▸ mem_insert_self _ _
        simpa using this
      · rintro (rfl | rfl)
        · exact ⟨hG, rfl⟩
        · exact ⟨compl_mem hG, by rw [compl_compl, pair_comm]⟩
    rw [eq, card_pair (compl_ne G).symm]
  exact card_of_fibres (fun G => ({G, Gᶜ} : Finset _)) (fun G hG => mem_image_of_mem _ hG) fibre
    card_pentagons (by norm_num) (by norm_num)

/-- comb.walks.eg-pentagon. Of the ten pairs of vertices five are edges of the pentagon, and the
other five are the diagonals, which are the edges of the complement; the given map is an isomorphism
to it. There are `1024` graphs with these five vertices. Twelve are isomorphic to the pentagon, and
they form six pairs of a graph and its complement. -/
theorem pentagon :
    (#{e : Sym2 (Fin 5) | ¬ e.IsDiag} = 10 ∧ #C5.edgeFinset = 5 ∧
      C5ᶜ.edgeFinset = {s(0, 2), s(2, 4), s(4, 1), s(1, 3), s(3, 0)}) ∧
    (∃ e : C5 ≃g C5ᶜ, e 0 = 0 ∧ e 1 = 2 ∧ e 2 = 4 ∧ e 3 = 1 ∧ e 4 = 3) ∧
    Nat.card (SimpleGraph (Fin 5)) = 1024 ∧
    Nat.card {G : SimpleGraph (Fin 5) // Nonempty (G ≃g C5)} = 12 ∧
    (∀ G ∈ pentagons, Gᶜ ∈ pentagons ∧ Gᶜ ≠ G) ∧ #couples = 6 := by
  classical
  refine ⟨⟨card_pairs, by rw [edges]; rfl, diagonals⟩, ⟨starIso, rfl, rfl, rfl, rfl, rfl⟩,
    card_graphs, ?_, fun G hG => ⟨compl_mem hG, compl_ne G⟩, card_couples⟩
  rw [← card_pentagons, ← Nat.card_eq_finsetCard]
  exact Nat.card_congr (Equiv.subtypeEquivRight fun _ => mem_pentagons.symm)

end Arche.Lessons.First.W9Graphs.Pentagon
