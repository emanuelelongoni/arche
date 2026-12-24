import Arche.Lessons.Graphs.Eulerian

/-!
Distances, tours and shortcuts: Steps 1 and 2 of `comb.approx.metric-tour.proof`. A tour contains a
tree, and a connected family of pairs with even degrees gives a tour that is not longer.
-/

namespace Arche.Lessons.Approximate.Shortcuts
open Finset

variable {X : Type*}

/-- Distances of different cities, with the triangle inequality for three different cities. The
value `d x x` has no meaning and is never used. -/
structure Distances (X : Type*) where
  d : X → X → ℕ
  symm : ∀ x y, d x y = d y x
  pos : ∀ x y, x ≠ y → 0 < d x y
  triangle : ∀ x y z, x ≠ y → y ≠ z → x ≠ z → d x z ≤ d x y + d y z

/-- The length `d(x₁,x₂) + d(x₂,x₃) + ⋯` of a way through the cities of a list. -/
def way (d : X → X → ℕ) : List X → ℕ
  | x :: y :: l => d x y + way d (y :: l)
  | _ => 0

/-- The length of a closed way: from the last city one returns to the first. -/
def loop (d : X → X → ℕ) : List X → ℕ
  | [] => 0
  | x :: l => way d (x :: (l ++ [x]))

/-- A tour lists every city exactly once. -/
def IsTour (l : List X) : Prop := l.Nodup ∧ ∀ x, x ∈ l

namespace Distances
variable (D : Distances X)

/-- The distance of the two cities of a pair. -/
def len : Sym2 X → ℕ := Sym2.lift ⟨D.d, D.symm⟩

@[simp] lemma len_mk (x y : X) : D.len s(x, y) = D.d x y := rfl

variable [DecidableEq X]

/-- The distance, with the value `0` if both cities are the same. -/
def e (x y : X) : ℕ := if x = y then 0 else D.d x y

lemma e_triangle (x y z : X) : D.e x z ≤ D.e x y + D.e y z := by
  unfold e
  by_cases h1 : x = z
  · simp [h1]
  by_cases h2 : x = y
  · subst h2; simp
  by_cases h3 : y = z
  · subst h3; simp
  simpa [h1, h2, h3] using D.triangle x y z h2 h3 h1

lemma e_le_len {x y : X} {p : Sym2 X} (hx : x ∈ p) (hy : y ∈ p) : D.e x y ≤ D.len p := by
  induction p using Sym2.inductionOn with
  | _ a b =>
    unfold e
    split_ifs with h
    · exact Nat.zero_le _
    · rw [Sym2.mem_iff] at hx hy
      rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
      · exact absurd rfl h
      · simp
      · simp [D.symm]
      · exact absurd rfl h

/-- On a way that never stays at a city the two distances agree. -/
lemma way_e (l : List X) : ∀ a b, (a :: l).Nodup → b ∉ l → (l = [] → a ≠ b) →
    way D.e (a :: (l ++ [b])) = way D.d (a :: (l ++ [b])) := by
  induction l with
  | nil => intro a b _ _ h; simp [way, e, h rfl]
  | cons c l ih =>
    intro a b hn hb _
    rw [List.nodup_cons, List.mem_cons, not_or] at hn
    rw [List.mem_cons, not_or] at hb
    simp only [List.cons_append, way, ih c b hn.2 hb.2 fun _ => Ne.symm hb.1]
    simp [e, hn.1.1]

lemma loop_e {l : List X} (hn : l.Nodup) (h2 : 2 ≤ l.length) : loop D.e l = loop D.d l := by
  rcases l with _ | ⟨a, l⟩
  · simp at h2
  · refine D.way_e l a a hn (List.nodup_cons.mp hn).1 ?_
    rintro rfl; simp at h2

end Distances

section Ways
variable {c : X → X → ℕ}

lemma way_append (p : List X) (x : X) (q : List X) :
    way c (p ++ x :: q) = way c (p ++ [x]) + way c (x :: q) := by
  induction p with
  | nil => simp [way]
  | cons a p ih =>
    rcases p with _ | ⟨b, p⟩
    · simp [way]
    · simp only [List.cons_append, way] at ih ⊢; rw [ih, add_assoc]

/-- Shortcuts: leaving out cities between two fixed ends does not make a way longer. -/
lemma way_sublist (tri : ∀ x y z, c x z ≤ c x y + c y z) {s l : List X} (h : s.Sublist l) :
    ∀ a b, way c (a :: (s ++ [b])) ≤ way c (a :: (l ++ [b])) := by
  induction h with
  | slnil => intro a b; exact le_rfl
  | @cons s l x _ ih =>
    intro a b
    refine le_trans ?_ (Nat.add_le_add_left (ih x b) (c a x))
    rcases s with _ | ⟨y, s⟩
    · simpa [way] using tri a x b
    · simp only [List.cons_append, way]
      have := tri a x y; omega
  | cons_cons x _ ih =>
    intro a b
    exact Nat.add_le_add_left (ih x b) (c a x)

/-- The same for closed ways, where the first city may be left out too. -/
lemma loop_sublist (tri : ∀ x y z, c x z ≤ c x y + c y z) {s l : List X} (h : s.Sublist l) :
    loop c s ≤ loop c l := by
  rcases s with _ | ⟨o, s⟩
  · exact Nat.zero_le _
  obtain ⟨r₁, r₂, rfl, ho, hs⟩ := List.cons_sublist_iff.mp h
  obtain ⟨l₁, l₂, rfl⟩ := List.append_of_mem ho
  have hs : s.Sublist (l₂ ++ r₂) := hs.trans (List.sublist_append_right _ _)
  rw [show l₁ ++ o :: l₂ ++ r₂ = l₁ ++ o :: (l₂ ++ r₂) by simp]
  generalize l₂ ++ r₂ = q at hs ⊢
  rcases l₁ with _ | ⟨a, l₁⟩
  · simpa [loop] using way_sublist tri hs o o
  · -- go round, starting at `o`
    have h1 := way_sublist tri (hs.trans (List.sublist_append_left q (a :: l₁))) o o
    have h2 := way_append (c := c) (o :: q) a (l₁ ++ [o])
    have h3 := way_append (c := c) (a :: l₁) o (q ++ [a])
    simp only [loop, List.cons_append, List.append_assoc] at h1 h2 h3 ⊢
    omega

end Ways

lemma sum_toFinset_le {α : Type*} [DecidableEq α] (f : α → ℕ) (l : List α) :
    ∑ x ∈ l.toFinset, f x ≤ (l.map f).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.toFinset_cons, List.map_cons, List.sum_cons]
    by_cases h : a ∈ l.toFinset
    · rw [insert_eq_of_mem h]; omega
    · rw [sum_insert h]; omega

/-! ### Step 1: a tour contains a tree -/

/-- The steps of a way, as pairs of cities. -/
def steps : List X → List (Sym2 X)
  | x :: y :: l => s(x, y) :: steps (y :: l)
  | _ => []

lemma steps_len (D : Distances X) : ∀ l : List X, ((steps l).map D.len).sum = way D.d l
  | [] => rfl
  | [_] => rfl
  | x :: y :: l => by simp [steps, way, steps_len D (y :: l)]

lemma steps_length : ∀ (a : X) (l : List X), (steps (a :: l)).length = l.length
  | _, [] => rfl
  | a, b :: l => by simp [steps, steps_length b l]

lemma steps_reach {G : SimpleGraph X} : ∀ (a : X) (l : List X), (a :: l).Nodup →
    (∀ p ∈ steps (a :: l), p ∈ G.edgeSet) → ∀ y ∈ a :: l, G.Reachable a y
  | a, [], _, _, y, hy => by simp at hy; subst hy; exact .refl _
  | a, b :: l, hn, h, y, hy => by
    rcases List.mem_cons.mp hy with rfl | hy
    · exact .refl _
    · have ab : G.Adj a b := h s(a, b) (by simp [steps])
      exact ab.reachable.trans
        (steps_reach b l (List.nodup_cons.mp hn).2 (fun p hp => h p (by simp [steps, hp])) y hy)

section Fin
variable [Fintype X] [DecidableEq X]

/-- The sum of the distances of the edges of a graph. -/
def Distances.weight (D : Distances X) (T : SimpleGraph X) [DecidableRel T.Adj] : ℕ :=
  ∑ p ∈ T.edgeFinset, D.len p

/-- Step 1. If one leaves out the last step of a tour, a tree remains. -/
lemma step1 (D : Distances X) {l : List X} (hl : IsTour l) [Nonempty X] :
    ∃ (T : SimpleGraph X) (_ : DecidableRel T.Adj), T.IsTree ∧ D.weight T ≤ loop D.d l := by
  classical
  obtain ⟨a, l, rfl⟩ : ∃ a m, l = a :: m := by
    rcases l with _ | ⟨a, m⟩
    · exact absurd (hl.2 (Classical.arbitrary X)) (by simp)
    · exact ⟨a, m, rfl⟩
  obtain ⟨T, eT⟩ : ∃ T, T = SimpleGraph.fromEdgeSet {p | p ∈ steps (a :: l)} := ⟨_, rfl⟩
  have nondiag : ∀ (a : X) (l : List X), (a :: l).Nodup → ∀ p ∈ steps (a :: l), ¬ p.IsDiag := by
    intro a l
    induction l generalizing a with
    | nil => simp [steps]
    | cons b l ih =>
      intro hn p hp
      rw [steps, List.mem_cons] at hp
      rcases hp with rfl | hp
      · intro h; simp at h; simp [h] at hn
      · exact ih b (List.nodup_cons.mp hn).2 p hp
  have edges : ∀ p, p ∈ T.edgeSet ↔ p ∈ steps (a :: l) := by
    intro p
    rw [eT, SimpleGraph.edgeSet_fromEdgeSet, Set.mem_sdiff]
    exact ⟨fun h => h.1, fun h => ⟨h, nondiag a l hl.1 p h⟩⟩
  have sub : T.edgeFinset = (steps (a :: l)).toFinset := by
    ext p; rw [SimpleGraph.mem_edgeFinset, edges, List.mem_toFinset]
  have conn : T.Connected := by
    have r := steps_reach (G := T) a l hl.1 fun p hp => (edges p).mpr hp
    exact ⟨fun x y => (r x (hl.2 x)).symm.trans (r y (hl.2 y))⟩
  have card : Nat.card X = l.length + 1 := by
    rw [Nat.card_eq_fintype_card, ← card_univ, ← List.length_cons (a := a),
      ← List.toFinset_card_of_nodup hl.1]
    congr 1; ext x; simpa using hl.2 x
  refine ⟨T, inferInstance, ?_, ?_⟩
  · rw [SimpleGraph.isTree_iff_connected_and_card]
    refine ⟨conn, le_antisymm ?_ conn.card_vert_le_card_edgeSet_add_one⟩
    rw [card, Nat.card_eq_fintype_card, ← SimpleGraph.edgeFinset_card, sub]
    have := List.toFinset_card_le (steps (a :: l))
    rw [steps_length] at this; omega
  · calc D.weight T ≤ way D.d (a :: l) := by
          have : D.weight T = ∑ p ∈ (steps (a :: l)).toFinset, D.len p :=
            sum_congr (by ext p; rw [SimpleGraph.mem_edgeFinset, edges, List.mem_toFinset])
              fun _ _ => rfl
          rw [this, ← steps_len]; exact sum_toFinset_le _ _
      _ ≤ loop D.d (a :: l) := by
          rcases List.eq_nil_or_concat l with rfl | ⟨m, b, rfl⟩
          · simp [way]
          · have := way_append (c := D.d) (a :: m) b [a]
            simp only [loop, List.concat_eq_append, List.cons_append, List.append_assoc,
              List.nil_append] at this ⊢
            omega

/-! ### Step 2: a closed walk through all members of `F`, and shortcuts -/

section Walk
variable {κ : Type*} [Fintype κ] [DecidableEq κ] (F : κ → Sym2 X)

/-- For each member of `F` there is a new vertex, joined to the two cities of the pair. -/
def middle : SimpleGraph (X ⊕ κ) where
  Adj
    | .inl x, .inr k => x ∈ F k
    | .inr k, .inl x => x ∈ F k
    | _, _ => False
  symm := ⟨by rintro (x | k) (y | j) h <;> exact h⟩
  loopless := ⟨by rintro (x | k) h <;> exact h⟩

instance : DecidableRel (middle F).Adj := by
  rintro (x | k) (y | j) <;> unfold middle <;> dsimp only <;> infer_instance

omit [Fintype X] [Fintype κ] [DecidableEq κ] [DecidableEq X] in
lemma middle_adj {x : X} {k : κ} : (middle F).Adj (.inl x) (.inr k) ↔ x ∈ F k := Iff.rfl

lemma degree_new {k : κ} (h : ¬ (F k).IsDiag) : (middle F).degree (.inr k) = 2 := by
  obtain ⟨a, b, e⟩ : ∃ a b, F k = s(a, b) := by
    induction h : F k using Sym2.inductionOn with
    | _ a b => exact ⟨a, b, rfl⟩
  have ab : a ≠ b := by rintro rfl; exact h (by simp [e])
  have : (middle F).neighborFinset (.inr k) = {.inl a, .inl b} := by
    ext v
    rw [SimpleGraph.mem_neighborFinset]
    rcases v with x | j
    · change x ∈ F k ↔ _
      simp [e]
    · change False ↔ _
      simp
  rw [← SimpleGraph.card_neighborFinset_eq_degree, this, card_pair (by simpa using ab)]

omit [DecidableEq κ] in
lemma degree_city (x : X) : (middle F).degree (.inl x) = #{k | x ∈ F k} := by
  have : (middle F).neighborFinset (.inl x) = ({k | x ∈ F k} : Finset κ).map .inr := by
    ext v
    rw [SimpleGraph.mem_neighborFinset]
    rcases v with y | j
    · change False ↔ _
      simp
    · change x ∈ F j ↔ _
      simp
  rw [← SimpleGraph.card_neighborFinset_eq_degree, this, card_map]

omit [Fintype X] [DecidableEq X] [Fintype κ] [DecidableEq κ] in
lemma middle_connected (hF : (SimpleGraph.fromEdgeSet (Set.range F)).Connected) :
    (middle F).Connected := by
  have cities : ∀ x y, (middle F).Reachable (.inl x) (.inl y) := by
    intro x y
    obtain ⟨p⟩ := hF.preconnected x y
    induction p with
    | nil => exact .refl _
    | @cons u v w h _ ih =>
      obtain ⟨⟨k, hk⟩, -⟩ := (SimpleGraph.fromEdgeSet_adj _).mp h
      have a : (middle F).Adj (.inl u) (.inr k) := by rw [middle_adj, hk]; simp
      have b : (middle F).Adj (.inl v) (.inr k) := by rw [middle_adj, hk]; simp
      exact a.reachable.trans (b.symm.reachable.trans ih)
  obtain ⟨z⟩ := hF.nonempty
  have all : ∀ v, (middle F).Reachable v (.inl z) := by
    rintro (x | k)
    · exact cities x z
    · obtain ⟨x, hx⟩ : ∃ x, x ∈ F k := ⟨_, Sym2.out_fst_mem (F k)⟩
      have b : (middle F).Adj (.inl x) (.inr k) := hx
      exact b.symm.reachable.trans (cities x z)
  have : Nonempty (X ⊕ κ) := ⟨.inl z⟩
  exact ⟨fun u v => (all u).trans (all v).symm⟩

variable (D : Distances X)

/-- Each of the two edges at a new vertex costs the distance of its pair. So everything is counted
twice. -/
def half (p : Sym2 (X ⊕ κ)) : ℕ := ∑ k, if .inr k ∈ p then D.len (F k) else 0

omit [Fintype X] in
lemma half_mk (x : X) (k : κ) :
    half F D s(.inl x, .inr k) = D.len (F k) := by simp [half]

/-- A walk that uses every edge exactly once costs `2 d(F)`. -/
lemma total (hF : ∀ k, ¬ (F k).IsDiag) {u v} {p : (middle F).Walk u v} (hp : p.IsEulerian) :
    (p.edges.map (half F D)).sum = 2 * ∑ k, D.len (F k) := by
  have e : p.edges.toFinset = (middle F).edgeFinset := by
    ext q; rw [List.mem_toFinset, hp.mem_edges_iff, SimpleGraph.mem_edgeFinset]
  rw [← List.sum_toFinset _ hp.isTrail.edges_nodup, e]
  unfold half
  rw [sum_comm, mul_sum]
  refine sum_congr rfl fun k _ => ?_
  rw [← sum_filter, ← SimpleGraph.incidenceFinset_eq_filter, sum_const,
    SimpleGraph.card_incidenceFinset_eq_degree, degree_new F (hF k), smul_eq_mul]

omit [Fintype X] in
/-- The cities on a walk, in the order in which they are visited, with their distances. -/
lemma visited {u v} (p : (middle F).Walk u v) (b : X) (hv : v = .inl b) :
    (∀ x, u = .inl x → ∃ m, 2 * way D.e (x :: m) ≤ (p.edges.map (half F D)).sum ∧
      (x :: m).getLast? = some b ∧ ∀ y, .inl y ∈ p.support → y ∈ x :: m) ∧
    ∀ k, u = .inr k → ∀ x ∈ F k, ∃ m,
      2 * way D.e (x :: m) ≤ (p.edges.map (half F D)).sum + D.len (F k) ∧
      (x :: m).getLast? = some b ∧ ∀ y, .inl y ∈ p.support → y ∈ x :: m := by
  induction p with
  | nil =>
    subst hv
    refine ⟨fun x hx => ⟨[], by simp [way], by simpa using hx.symm, ?_⟩, by simp⟩
    intro y hy; obtain rfl := Sum.inl_injective hx; simpa using hy
  | @cons u w v h q ih =>
    obtain ⟨ih1, ih2⟩ := ih hv
    rcases u with x | k <;> rcases w with z | j
    · exact h.elim
    · refine ⟨fun x' hx => ?_, by simp⟩
      obtain rfl := Sum.inl_injective hx
      obtain ⟨m, h1, h2, h3⟩ := ih2 j rfl x h
      refine ⟨m, ?_, h2, fun y hy => ?_⟩
      · rw [SimpleGraph.Walk.edges_cons, List.map_cons, List.sum_cons, half_mk]; omega
      · rw [SimpleGraph.Walk.support_cons, List.mem_cons] at hy
        rcases hy with hy | hy
        · obtain rfl := Sum.inl_injective hy; simp
        · exact h3 y hy
    · refine ⟨by simp, fun k' hk x hx => ?_⟩
      obtain rfl := Sum.inr_injective hk
      have hz : z ∈ F k := h
      obtain ⟨m, h1, h2, h3⟩ := ih1 z rfl
      refine ⟨z :: m, ?_, by simpa using h2, fun y hy => ?_⟩
      · have := D.e_le_len hx hz
        rw [SimpleGraph.Walk.edges_cons, List.map_cons, List.sum_cons, Sym2.eq_swap, half_mk, way]
        omega
      · rw [SimpleGraph.Walk.support_cons, List.mem_cons] at hy
        rcases hy with hy | hy
        · simp at hy
        · exact List.mem_cons_of_mem _ (h3 y hy)
    · exact h.elim

end Walk

/-- The cities of a list in the order in which they appear for the first time. -/
def firsts : List X → List X
  | [] => []
  | a :: l => a :: (firsts l).filter (· ≠ a)

omit [Fintype X] in
lemma firsts_sublist : ∀ l : List X, (firsts l).Sublist l
  | [] => .slnil
  | a :: l => (List.filter_sublist.trans (firsts_sublist l)).cons_cons a

omit [Fintype X] in
lemma mem_firsts {x : X} : ∀ {l : List X}, x ∈ firsts l ↔ x ∈ l
  | [] => Iff.rfl
  | a :: l => by simp [firsts, mem_firsts (l := l)]; tauto

omit [Fintype X] in
lemma firsts_nodup : ∀ l : List X, (firsts l).Nodup
  | [] => List.nodup_nil
  | a :: l => List.nodup_cons.mpr ⟨by simp, (firsts_nodup l).filter _⟩

omit [DecidableEq X] in
lemma tour_length {l : List X} (hl : IsTour l) : l.length = Fintype.card X := by
  classical
  rw [← List.toFinset_card_of_nodup hl.1, ← card_univ]
  congr 1; ext x; simpa using hl.2 x

/-- Step 2. `F` is a family of pairs of different cities, along which one can go from each city to
each other one, and each city belongs to an even number of members of `F`. -/
lemma step2 (h2 : 2 ≤ Fintype.card X) (D : Distances X) {κ : Type*} [Fintype κ] [DecidableEq κ]
    (F : κ → Sym2 X) (hF : ∀ k, ¬ (F k).IsDiag)
    (conn : (SimpleGraph.fromEdgeSet (Set.range F)).Connected)
    (even : ∀ x, Even #{k | x ∈ F k}) :
    ∃ l, IsTour l ∧ loop D.d l ≤ ∑ k, D.len (F k) := by
  have ev : ∀ v, Even ((middle F).degree v) := by
    rintro (x | k)
    · rw [degree_city]; exact even x
    · rw [degree_new F (hF k)]; exact even_two
  obtain ⟨a, p, hp⟩ := (Graphs.Eulerian.circuit (middle_connected F conn)).mpr ev
  -- start the closed walk at a city
  obtain ⟨z⟩ := conn.nonempty
  have hz : .inl z ∈ p.support :=
    hp.mem_support_of_preconnected (middle_connected F conn).preconnected
  obtain ⟨q, hq⟩ : ∃ q : (middle F).Walk (.inl z) (.inl z), q.IsEulerian :=
    ⟨p.rotate _ hz, hp.rotate hz⟩
  obtain ⟨m, cost, last, all⟩ := (visited F D q z rfl).1 z rfl
  rw [total F D hF hq] at cost
  have all : ∀ y, y ∈ z :: m := fun y =>
    all y (hq.mem_support_of_preconnected (middle_connected F conn).preconnected)
  -- the walk returns to `z`
  obtain ⟨m, rfl⟩ : ∃ m', m = m' ++ [z] := by
    rcases List.eq_nil_or_concat m with rfl | ⟨m', b, rfl⟩
    · have : Fintype.card X ≤ 1 := Fintype.card_le_one_iff.mpr fun x y => by
        have hx := all x; have hy := all y
        simp at hx hy; rw [hx, hy]
      omega
    · refine ⟨m', ?_⟩
      rw [List.concat_eq_append, ← List.cons_append, List.getLast?_append] at last
      simp at last; simp [last]
  have tour : IsTour (firsts (z :: m)) := by
    refine ⟨firsts_nodup _, fun x => mem_firsts.mpr ?_⟩
    have := all x; simp at this ⊢; tauto
  refine ⟨_, tour, ?_⟩
  rw [← D.loop_e tour.1 (by rw [tour_length tour]; exact h2)]
  have short := loop_sublist D.e_triangle (firsts_sublist (z :: m))
  have : loop D.e (z :: m) = way D.e (z :: (m ++ [z])) := rfl
  omega

end Fin
end Arche.Lessons.Approximate.Shortcuts
