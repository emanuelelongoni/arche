import Arche.Lessons.Heights.Loops
import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
import Mathlib.Data.ZMod.Basic

/-!
# Friends, enemies and two camps

The solution `x.comb.heights.camps.solution`. The people are the vertices of a graph `G`, and an edge
joins those who know each other. A case `c` says for every edge whether the two are enemies (`true`)
or friends (`false`). A division `L` says for every person whether the camp is the right one (`true`)
or the left one (`false`).
-/

namespace Arche.Lessons.Heights.Camps

open Arche.Lessons.Heights.Basic SimpleGraph

variable {V : Type*} {G : SimpleGraph V}

/-- The division `L` fits the case `c`: two friends are in the same camp, two enemies are in
different camps. -/
def Fits (c : G.edgeSet → Bool) (L : V → Bool) : Prop :=
  ∀ x y (e : G.Adj x y), (c ⟨s(x, y), e⟩ = false → L x = L y) ∧ (c ⟨s(x, y), e⟩ = true → L x ≠ L y)

/-- The number of pairs of enemies on a walk. -/
def enemies (c : G.edgeSet → Bool) : {x y : V} → G.Walk x y → ℕ
  | _, _, .nil => 0
  | x, _, .cons (v := v) e p => (if c ⟨s(x, v), e⟩ = true then 1 else 0) + enemies c p

open Classical in
/-- It is the number of edges in the list of the edges of the walk that belong to enemies. -/
theorem enemies_eq (c : G.edgeSet → Bool) {x y : V} (p : G.Walk x y) :
    enemies c p = p.edges.countP (fun e => decide (∃ h : e ∈ G.edgeSet, c ⟨e, h⟩ = true)) := by
  induction p with
  | nil => rfl
  | @cons a b _ e p ih =>
    have he : s(a, b) ∈ G.edgeSet := e
    rw [enemies, ih, Walk.edges_cons, List.countP_cons, add_comm]
    simp [he]

/-- The element `0` or `1` of the group with two elements. -/
def el (b : Bool) : ZMod 2 := if b = true then 1 else 0

theorem el_inj : Function.Injective el := by unfold Function.Injective; decide

theorem el_surj (a : ZMod 2) : ∃ b, el b = a := by revert a; decide

open Classical in
/-- The differences: `0` for friends and `1` for enemies. -/
noncomputable def diff (c : G.edgeSet → Bool) (x y : V) : ZMod 2 :=
  if e : G.Adj x y then el (c ⟨s(x, y), e⟩) else 0

theorem diff_adj (c : G.edgeSet → Bool) {x y : V} (e : G.Adj x y) :
    diff c x y = el (c ⟨s(x, y), e⟩) := dite_eq_left e

/-- Since `-1 = 1` in this group, these are differences. -/
theorem diff_isDiff (c : G.edgeSet → Bool) : IsDiff G (diff c) := by
  intro x y e
  rw [diff_adj c e, diff_adj c e.symm, ZMod.neg_eq_self_mod_two]
  congr 2
  exact Subtype.ext Sym2.eq_swap

/-- The division fits if and only if the camps, as `0` and `1`, are heights. -/
theorem fits_iff (c : G.edgeSet → Bool) (L : V → Bool) :
    Fits c L ↔ ∀ x y, G.Adj x y → diff c x y = el (L y) - el (L x) := by
  have table : ∀ b l r : Bool, ((b = false → l = r) ∧ (b = true → l ≠ r)) ↔
      el b = el r - el l := by decide
  refine forall₂_congr fun x y => forall_congr' fun e => ?_
  rw [diff_adj c e, table]

/-- So a fitting division exists if and only if the differences come from heights. -/
theorem exists_fits_iff (c : G.edgeSet → Bool) : (∃ L, Fits c L) ↔ FromHeights G (diff c) := by
  constructor
  · rintro ⟨L, hL⟩
    exact ⟨fun x => el (L x), (fits_iff c L).1 hL⟩
  · rintro ⟨h, hh⟩
    choose L hL using fun x => el_surj (h x)
    exact ⟨L, (fits_iff c L).2 fun x y e => by rw [hL, hL, hh x y e]⟩

/-- The sum along a walk is the number of pairs of enemies modulo `2`. -/
theorem sum_diff (c : G.edgeSet → Bool) {x y : V} (p : G.Walk x y) :
    sum (diff c) p = (enemies c p : ZMod 2) := by
  induction p with
  | nil => simp [enemies]
  | cons e p ih => rw [sum_cons, ih, diff_adj c e, enemies, el]; push_cast; rfl

/-- Step 1, part (a): a fitting division exists if and only if the number of pairs of enemies is even
on every cycle. -/
theorem partA (c : G.edgeSet → Bool) :
    (∃ L, Fits c L) ↔ ∀ (x : V) (p : G.Walk x x), p.IsCycle → Even (enemies c p) := by
  rw [exists_fits_iff, Loops.fromHeights_iff_cycles (diff_isDiff c)]
  refine forall₃_congr fun x p _ => ?_
  rw [sum_diff, ZMod.natCast_eq_zero_iff_even]

/-- If all are enemies, the number of pairs of enemies on a walk is its length. -/
theorem enemies_all {x y : V} (p : G.Walk x y) : enemies (fun _ => true) p = p.length := by
  induction p with
  | nil => rfl
  | cons e p ih => rw [enemies, ih, Walk.length_cons, ite_eq_left rfl, add_comm]

/-- Step 2, part (b): the vertices can be coloured with two colours such that neighbours have
different colours if and only if there is no cycle of odd length. -/
theorem partB (G : SimpleGraph V) :
    G.Colorable 2 ↔ ¬ ∃ (x : V) (p : G.Walk x x), p.IsCycle ∧ Odd p.length := by
  have h1 : G.Colorable 2 ↔ ∃ L : V → Bool, Fits (G := G) (fun _ => true) L := by
    constructor
    · rintro ⟨C⟩
      refine ⟨fun x => decide (C x = 0), fun x y e => ⟨fun h => by simp at h, fun _ h => ?_⟩⟩
      have := C.valid e
      have two : ∀ a b : Fin 2, decide (a = 0) = decide (b = 0) → a = b := by decide
      exact this (two _ _ h)
    · rintro ⟨L, hL⟩
      refine ⟨Coloring.mk (fun x => if L x then 1 else 0) fun {x y} e h => ?_⟩
      have two : ∀ a b : Bool, (if a then (1 : Fin 2) else 0) = (if b then 1 else 0) → a = b := by
        decide
      exact (hL x y e).2 rfl (two _ _ h)
  rw [h1, partA]
  simp only [enemies_all, not_exists, not_and, Nat.not_odd_iff_even]

/-- If a division fits and the graph is connected, there is exactly one fitting division for each
camp of a chosen person `o`. -/
theorem unique_fit (hG : G.Connected) {c : G.edgeSet → Bool} (H : ∃ L, Fits c L) (o : V)
    (b : Bool) : ∃! L, Fits c L ∧ L o = b := by
  obtain ⟨h, ⟨hh, ho⟩, uniq⟩ := Loops.step5 ((exists_fits_iff c).1 H) hG o (el b)
  choose L hL using fun x => el_surj (h x)
  refine ⟨L, ⟨(fits_iff c L).2 fun x y e => by rw [hL, hL, hh x y e], el_inj (by rw [hL, ho])⟩, ?_⟩
  rintro L' ⟨hf, hb⟩
  have := uniq (fun x => el (L' x)) ⟨(fits_iff c L').1 hf, congrArg el hb⟩
  funext x
  exact el_inj ((congrFun this x).trans (hL x).symm)

/-- So there are exactly two. -/
theorem two_fits (hG : G.Connected) {c : G.edgeSet → Bool} (H : ∃ L, Fits c L) :
    Nat.card {L : V → Bool // Fits c L} = 2 := by
  obtain ⟨o⟩ := hG.nonempty
  have : Function.Bijective fun L : {L : V → Bool // Fits c L} => L.1 o := by
    constructor
    · intro L L' h
      exact Subtype.ext ((unique_fit hG H o (L'.1 o)).unique ⟨L.2, h⟩ ⟨L'.2, rfl⟩)
    · intro b
      obtain ⟨L, ⟨hf, hb⟩, -⟩ := unique_fit hG H o b
      exact ⟨⟨L, hf⟩, hb⟩
  rw [Nat.card_eq_of_bijective _ this, Nat.card_eq_fintype_card, Fintype.card_bool]

/-- Each division fits in exactly one case. -/
theorem one_case (L : V → Bool) : ∃! c : G.edgeSet → Bool, Fits c L := by
  have ex : ∀ e : G.edgeSet, ∃ b : Bool, ∀ x y, e.1 = s(x, y) → (b = true ↔ L x ≠ L y) := by
    rintro ⟨e, he⟩
    induction e with
    | _ x y =>
      refine ⟨decide (L x ≠ L y), fun a b h => ?_⟩
      rcases Sym2.eq_iff.1 h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact decide_eq_true_iff
      · exact decide_eq_true_iff.trans ne_comm
  choose c hc using ex
  refine ⟨c, fun x y e => ?_, fun c' h' => ?_⟩
  · have := hc ⟨s(x, y), e⟩ x y rfl
    refine ⟨fun h => ?_, this.1⟩
    by_contra hne
    rw [this.2 hne] at h
    cases h
  · funext ⟨e, he⟩
    induction e with
    | _ x y =>
      have h1 := hc ⟨s(x, y), he⟩ x y rfl
      have h2 := h' x y he
      rw [Bool.eq_iff_iff, h1]
      refine ⟨h2.2, fun hne => ?_⟩
      by_contra hf
      exact hne (h2.1 (Bool.eq_false_iff.2 hf))

/-- Step 3, part (c): on a connected graph with `n` vertices and `m` edges there are `2 ^ m` cases, a
fitting division exists in exactly `2 ^ (n - 1)` of them, and then there are exactly two. -/
theorem partC [Finite V] (hG : G.Connected) :
    Nat.card (G.edgeSet → Bool) = 2 ^ Nat.card G.edgeSet ∧
    Nat.card {c : G.edgeSet → Bool // ∃ L, Fits c L} = 2 ^ (Nat.card V - 1) ∧
    ∀ c : G.edgeSet → Bool, (∃ L, Fits c L) → Nat.card {L : V → Bool // Fits c L} = 2 := by
  classical
  refine ⟨by simp [Nat.card_fun], ?_, fun c H => two_fits hG H⟩
  have := hG.nonempty
  -- the pairs of a case and a fitting division are counted in two ways
  let pairs := Σ c : {c : G.edgeSet → Bool // ∃ L, Fits c L}, {L : V → Bool // Fits c.1 L}
  have h1 : Nat.card pairs = Nat.card {c : G.edgeSet → Bool // ∃ L, Fits c L} * 2 := by
    have := Fintype.ofFinite {c : G.edgeSet → Bool // ∃ L, Fits c L}
    rw [Nat.card_sigma, Finset.sum_congr rfl fun c _ => two_fits hG c.2]
    simp
  have h2 : Nat.card pairs = 2 ^ Nat.card V := by
    have : Function.Bijective fun q : pairs => q.2.1 := by
      constructor
      · rintro ⟨⟨c, hc⟩, ⟨L, hL⟩⟩ ⟨⟨c', hc'⟩, ⟨L', hL'⟩⟩ (h : L = L')
        subst h
        obtain rfl := (one_case L).unique hL hL'
        rfl
      · intro L
        obtain ⟨c, hc, -⟩ := one_case (G := G) L
        exact ⟨⟨⟨c, L, hc⟩, ⟨L, hc⟩⟩, rfl⟩
    rw [Nat.card_eq_of_bijective _ this, Nat.card_fun, Nat.card_eq_fintype_card (α := Bool),
      Fintype.card_bool]
  have hn : 0 < Nat.card V := Nat.card_pos
  rw [h1, ← Nat.sub_add_cancel hn, pow_succ] at h2
  exact Nat.eq_of_mul_eq_mul_right two_pos h2

/-- `x.comb.heights.camps.solution`: parts (a), (b) and (c). -/
theorem camps (G : SimpleGraph V) [Finite V] :
    (∀ c : G.edgeSet → Bool, (∃ L, Fits c L) ↔
      ∀ (x : V) (p : G.Walk x x), p.IsCycle → Even (enemies c p)) ∧
    (G.Colorable 2 ↔ ¬ ∃ (x : V) (p : G.Walk x x), p.IsCycle ∧ Odd p.length) ∧
    (G.Connected →
      Nat.card (G.edgeSet → Bool) = 2 ^ Nat.card G.edgeSet ∧
      Nat.card {c : G.edgeSet → Bool // ∃ L, Fits c L} = 2 ^ (Nat.card V - 1) ∧
      ∀ c : G.edgeSet → Bool, (∃ L, Fits c L) → Nat.card {L : V → Bool // Fits c L} = 2) :=
  ⟨partA, partB G, partC⟩

end Arche.Lessons.Heights.Camps
