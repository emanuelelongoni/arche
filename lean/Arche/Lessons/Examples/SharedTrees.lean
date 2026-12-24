import Arche.Lessons.Examples.Shared
import Mathlib.Combinatorics.SimpleGraph.Acyclic

/-!
# Rooted trees as a species

Shared by the certificates of `comb.species.eg-equations` and `comb.species.eg-unlabelled-trees`.
A rooted tree is a connected graph without cycles together with a vertex. It is described by the map
that sends each vertex to its neighbour in the direction of the root (`Parent`), and the decomposition
`A ≅ X · (E ∘ A)` is read off from this map.
-/
namespace Arche.Lessons.Examples.SharedTrees
open Shared Shared.Species
open scoped Classical
noncomputable section

/-- `A`: the rooted trees on `U`. -/
def A : Species where
  S U _ := {t : SimpleGraph U × U // t.1.IsTree}
  fin U _ := inferInstance
  map σ t := ⟨(t.1.1.map σ.toEmbedding, σ t.1.2),
    (SimpleGraph.Iso.map σ t.1.1).isTree_iff.mp t.2⟩
  map_id t := by
    apply Subtype.ext
    refine Prod.ext ?_ rfl
    exact SimpleGraph.map_id t.1.1
  map_comp σ τ t := by
    apply Subtype.ext
    refine Prod.ext ?_ rfl
    exact (SimpleGraph.map_map t.1.1 σ τ).symm

/-- `p` leads every vertex to the root `r`. -/
def Leads {U : Type} (p : U → U) (r : U) : Prop := p r = r ∧ ∀ u, ∃ n, p^[n] u = r

section Leads
variable {U : Type} {p q : U → U} {r : U}

lemma Leads.fixed (h : Leads p r) {u : U} (hu : p u = u) : u = r := by
  obtain ⟨n, hn⟩ := h.2 u
  rwa [Function.iterate_fixed hu] at hn

lemma Leads.unique {r' : U} (h : Leads p r) (h' : Leads p r') : r = r' := h'.fixed h.1

/-- Induction from the root upwards. -/
lemma Leads.ind (h : Leads p r) {P : U → Prop} (h0 : P r) (h1 : ∀ u, u ≠ r → P (p u) → P u) (u : U) :
    P u := by
  obtain ⟨n, hn⟩ := h.2 u
  induction n generalizing u with
  | zero => rw [show u = r from hn]; exact h0
  | succ n ih =>
    by_cases e : u = r
    · rw [e]; exact h0
    · exact h1 u e (ih (p u) hn)

lemma Leads.conj {V : Type} (h : Leads p r) (σ : U ≃ V) :
    Leads (fun v => σ (p (σ.symm v))) (σ r) := by
  refine ⟨by simp [h.1], fun v => ?_⟩
  obtain ⟨n, hn⟩ := h.2 (σ.symm v)
  refine ⟨n, ?_⟩
  have : Function.Semiconj σ p (fun v => σ (p (σ.symm v))) := fun u => by simp
  rw [← hn, (this.iterate_right n).eq, Equiv.apply_symm_apply]
end Leads

/-- The species of the maps that lead to a root. -/
def Parent : Species where
  S U _ := {p : U → U // ∃ r, Leads p r}
  fin _ _ := inferInstance
  map σ p := ⟨fun v => σ (p.1 (σ.symm v)), p.2.elim fun r h => ⟨σ r, h.conj σ⟩⟩
  map_id _ := rfl
  map_comp _ _ _ := rfl

section Graph
variable {U : Type} [Finite U]

/-- The graph with the edges `{u, p u}`. -/
def graph (p : U → U) : SimpleGraph U where
  Adj u v := u ≠ v ∧ (p u = v ∨ p v = u)
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

omit [Finite U] in
lemma graph_connected {p : U → U} {r : U} (h : Leads p r) : (graph p).Connected := by
  have key (u : U) : (graph p).Reachable u r := by
    refine h.ind (P := fun u => (graph p).Reachable u r) (.refl r) (fun u hu ih => ?_) u
    exact (SimpleGraph.Adj.reachable (show (graph p).Adj u (p u) from
      ⟨fun e => hu (h.fixed e.symm), .inl rfl⟩)).trans ih
  have : Nonempty U := ⟨r⟩
  exact ⟨fun u v => (key u).trans (key v).symm⟩

/-- The graph is connected and has at most `|U| - 1` edges, one for each `u ≠ r`. -/
lemma graph_tree {p : U → U} {r : U} (h : Leads p r) : (graph p).IsTree := by
  have hc := graph_connected h
  rw [SimpleGraph.isTree_iff_connected_and_card]
  refine ⟨hc, le_antisymm ?_ hc.card_vert_le_card_edgeSet_add_one⟩
  let f : {u // u ≠ r} → (graph p).edgeSet := fun u =>
    ⟨s(u.1, p u.1), fun e => u.2 (h.fixed e.symm), .inl rfl⟩
  have sur : Function.Surjective f := by
    rintro ⟨e, he⟩
    induction e with
    | mk u v =>
      obtain ⟨ne, a | a⟩ : u ≠ v ∧ (p u = v ∨ p v = u) := he
      · refine ⟨⟨u, fun e => ne ?_⟩, Subtype.ext (by simp [f, a])⟩
        rw [e, h.1] at a; exact e.trans a
      · refine ⟨⟨v, fun e => ne ?_⟩, Subtype.ext (by simp [f, a, Sym2.eq_swap])⟩
        rw [e, h.1] at a; exact (e.trans a).symm
  have h1 := Nat.card_le_card_of_surjective f sur
  have h2 : Nat.card {u // u ≠ r} + 1 = Nat.card U := by
    let := Fintype.ofFinite U
    have : 0 < Fintype.card U := Fintype.card_pos_iff.mpr ⟨r⟩
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_subtype_compl,
      Fintype.card_subtype_eq]
    omega
  omega

omit [Finite U] in
/-- The graph and the root determine the map: otherwise the path to the root of one map would be
followed backwards by the other one. -/
lemma graph_inj {p q : U → U} {r : U} (hp : Leads p r) (hq : Leads q r) (e : graph p = graph q) :
    p = q := by
  have step (u : U) (hu : u ≠ r) : q u = p u ∨ q (p u) = u := by
    have : (graph q).Adj u (p u) := e ▸ ⟨fun e => hu (hp.fixed e.symm), .inl rfl⟩
    exact this.2
  have back : ∀ u, u ≠ r → q (p u) ≠ u := by
    refine fun u => hp.ind (P := fun u => u ≠ r → q (p u) ≠ u) (fun h => absurd rfl h)
      (fun u hu ih _ k => ?_) u
    have hv : p u ≠ r := fun z => hu (by rw [z, hq.1] at k; exact k.symm)
    rcases step (p u) hv with a | a
    · -- a cycle `u, p u, u` of `p`
      rw [k] at a
      have : ∀ n, p^[n] u = u ∨ p^[n] u = p u := by
        intro n
        induction n with
        | zero => exact .inl rfl
        | succ n ih =>
          rw [Function.iterate_succ_apply']
          rcases ih with ih | ih <;> rw [ih]
          · exact .inr rfl
          · exact .inl a.symm
      obtain ⟨n, hn⟩ := hp.2 u
      rcases this n with b | b
      · exact hu (b.symm.trans hn)
      · exact hv (b.symm.trans hn)
    · exact ih hv a
  funext u
  by_cases hu : u = r
  · rw [hu, hp.1, hq.1]
  · exact ((step u hu).resolve_right (back u hu)).symm

omit [Finite U] in
/-- Every rooted tree comes from a map: a neighbour that is nearer to the root. -/
lemma graph_surj {T : SimpleGraph U} (hT : T.IsTree) (r : U) : ∃ p, Leads p r ∧ graph p = T := by
  have near (u : U) (hu : u ≠ r) : ∃ v, T.Adj u v ∧ T.dist v r + 1 = T.dist u r := by
    obtain ⟨w, hw⟩ := hT.connected.exists_walk_length_eq_dist u r
    cases w with
    | nil => exact absurd rfl hu
    | cons a w =>
      refine ⟨_, a, le_antisymm ?_ ?_⟩
      · rw [← hw, SimpleGraph.Walk.length_cons]
        exact Nat.succ_le_succ (SimpleGraph.dist_le w)
      · obtain ⟨w', hw'⟩ := hT.connected.exists_walk_length_eq_dist _ r
        have := SimpleGraph.dist_le (.cons a w')
        rwa [SimpleGraph.Walk.length_cons, hw'] at this
  choose! f hf using near
  let p : U → U := fun u => if u = r then r else f u
  have hp : Leads p r := by
    refine ⟨by simp [p], ?_⟩
    have : ∀ n u, T.dist u r = n → p^[n] u = r := by
      intro n
      induction n with
      | zero => exact fun u hu => hT.connected.dist_eq_zero_iff.mp hu
      | succ n ih =>
        intro u hu
        have ne : u ≠ r := by rintro rfl; simp at hu
        refine ih _ ?_
        have := (hf u ne).2
        simp only [p, ne, ↓reduceIte]
        omega
    exact fun u => ⟨_, this _ u rfl⟩
  have le : graph p ≤ T := by
    have aux (u : U) (h : u ≠ p u) : T.Adj u (p u) := by
      have ne : u ≠ r := by rintro rfl; simp [p] at h
      simp only [p, ne, ↓reduceIte]
      exact (hf u ne).1
    rintro u v ⟨ne, rfl | rfl⟩
    · exact aux u ne
    · exact (aux v ne.symm).symm
  exact ⟨p, hp, le_antisymm le
    ((SimpleGraph.isTree_iff_minimal_connected.mp hT).2 (graph_connected hp) le)⟩
end Graph

/-- The root. -/
def root {U : Type} [Finite U] (p : Parent.S U) : U := p.2.choose
lemma root_spec {U : Type} [Finite U] (p : Parent.S U) : Leads p.1 (root p) := p.2.choose_spec
lemma root_eq {U : Type} [Finite U] (p : Parent.S U) {r : U} (h : Leads p.1 r) : root p = r :=
  (root_spec p).unique h

/-- The two descriptions of rooted trees agree. -/
def parents : Iso Parent A := Iso.ofBijective
  (fun U _ p => ⟨(graph p.1, root p), graph_tree (root_spec p)⟩)
  (by
    intro U V _ _ σ p
    apply Subtype.ext
    refine Prod.ext ?_ (root_eq _ ((root_spec p).conj σ))
    change graph (fun v => σ (p.1 (σ.symm v))) = (graph p.1).map σ.toEmbedding
    ext u v
    obtain ⟨u, rfl⟩ := σ.surjective u
    obtain ⟨v, rfl⟩ := σ.surjective v
    rw [show (SimpleGraph.map σ.toEmbedding (graph p.1)).Adj (σ u) (σ v) ↔ _ from
      SimpleGraph.map_adj_apply]
    simp [graph])
  (by
    intro U _ p q h
    have h1 := congrArg Subtype.val h
    have h2 : root p = root q := congrArg Prod.snd h1
    exact Subtype.ext (graph_inj (root_spec p) (h2 ▸ root_spec q) (congrArg Prod.fst h1)))
  (by
    rintro U _ ⟨⟨T, r⟩, hT⟩
    obtain ⟨p, hp, h⟩ := graph_surj hT r
    exact ⟨⟨p, r, hp⟩, Subtype.ext (Prod.ext h (root_eq ⟨p, r, hp⟩ hp))⟩)

/-! ### A rooted tree is a root together with a set of rooted trees on the other points -/

section Decompose
variable {U V : Type} [Finite U] [Finite V]

/-- The parent of `w` in its own block. -/
def ev (y : CompS E Parent U) (w : U) : U := ((y.b (Quotient.mk y.r w)).1 ⟨w, rfl⟩).1

lemma ev_block (y : CompS E Parent U) (c : Quotient y.r) (w : {u // Quotient.mk y.r u = c}) :
    ev y w.1 = ((y.b c).1 w).1 := by
  obtain ⟨w, rfl⟩ := w; rfl

lemma ev_rel (y : CompS E Parent U) (w : U) : y.r (ev y w) w :=
  Quotient.exact ((y.b (Quotient.mk y.r w)).1 ⟨w, rfl⟩).2

lemma ev_map (σ : U ≃ V) (y : CompS E Parent U) (w : U) : ev (y.map σ) (σ w) = σ (ev y w) := by
  have h := y.map_b σ (Quotient.mk y.r w)
  change _ = (y.map σ).b (Quotient.mk _ (σ w)) at h
  unfold ev
  rw [← h]
  change σ ((y.b (Quotient.mk y.r w)).1 ⟨σ.symm (σ w), _⟩).1 = _
  congr 3
  simp

/-- In each block the maps lead to a fixed point. -/
lemma ev_ind (y : CompS E Parent U) {P : U → Prop} (h0 : ∀ w, ev y w = w → P w)
    (h1 : ∀ w, ev y w ≠ w → P (ev y w) → P w) (w : U) : P w := by
  obtain ⟨r, hr⟩ := (y.b (Quotient.mk y.r w)).2
  refine hr.ind (P := fun v => P v.1) (h0 _ ?_) (fun v hv ih => ?_) ⟨w, rfl⟩
  · rw [ev_block, hr.1]
  · rw [← ev_block] at ih
    refine h1 _ (fun e => hv (hr.fixed (Subtype.ext ?_))) ih
    rw [← ev_block, e]

/-- Two points are in the same block if their paths meet. -/
lemma ev_meet (y : CompS E Parent U) {w w' : U} (h : y.r w w') :
    ∃ z, ev y z = z ∧ (∃ n, (ev y)^[n] w = z) ∧ ∃ n, (ev y)^[n] w' = z := by
  obtain ⟨r, hr⟩ := (y.b (Quotient.mk y.r w')).2
  have it (v : {u // Quotient.mk y.r u = Quotient.mk y.r w'}) (n : ℕ) :
      (ev y)^[n] v.1 = ((y.b (Quotient.mk y.r w')).1^[n] v).1 := by
    induction n generalizing v with
    | zero => rfl
    | succ n ih => rw [Function.iterate_succ_apply, Function.iterate_succ_apply, ev_block, ih]
  refine ⟨r.1, by rw [ev_block, hr.1], ?_, ?_⟩
  · obtain ⟨n, hn⟩ := hr.2 ⟨w, Quotient.sound h⟩
    exact ⟨n, (it ⟨w, _⟩ n).trans (congrArg Subtype.val hn)⟩
  · obtain ⟨n, hn⟩ := hr.2 ⟨w', rfl⟩
    exact ⟨n, (it ⟨w', _⟩ n).trans (congrArg Subtype.val hn)⟩

lemma ev_iter (y : CompS E Parent U) (w : U) (n : ℕ) : y.r ((ev y)^[n] w) w := by
  induction n with
  | zero => exact y.r.refl _
  | succ n ih => rw [Function.iterate_succ_apply']; exact y.r.trans (ev_rel y _) ih

/-- The blocks and the trees on them are determined by the parents. -/
lemma ev_inj {y z : CompS E Parent U} (h : ev y = ev z) : y = z := by
  have hr : y.r = z.r := by
    have aux {y z : CompS E Parent U} (h : ev y = ev z) {w w' : U} (k : y.r w w') : z.r w w' := by
      obtain ⟨v, -, ⟨n, hn⟩, ⟨m, hm⟩⟩ := ev_meet y k
      rw [h] at hn hm
      have h1 := ev_iter z w n
      have h2 := ev_iter z w' m
      rw [hn] at h1; rw [hm] at h2
      exact z.r.trans (z.r.symm h1) h2
    ext w w'; exact ⟨aux h, aux h.symm⟩
  have hb := fun c w => (ev_block y c w).symm.trans (congrFun h w.1)
  obtain ⟨r, a, b⟩ := y
  obtain ⟨r', a', b'⟩ := z
  obtain rfl : r = r' := hr
  congr 1
  · exact Subsingleton.elim (α := (one _).S _) _ _
  funext c
  apply Subtype.ext
  funext w
  exact Subtype.ext ((hb c w).trans (ev_block ⟨r, a', b'⟩ c w))

/-- The new root. -/
def top (x : ProdS X (comp E Parent) U) : U := (Nat.card_eq_one_iff_unique.mp x.a.2).2.some.1
lemma top_mem (x : ProdS X (comp E Parent) U) : top x ∈ x.s :=
  (Nat.card_eq_one_iff_unique.mp x.a.2).2.some.2
lemma top_eq (x : ProdS X (comp E Parent) U) {u : U} (h : u ∈ x.s) : u = top x := by
  have := (Nat.card_eq_one_iff_unique.mp x.a.2).1
  exact congrArg Subtype.val (Subsingleton.elim (⟨u, h⟩ : {u // u ∈ x.s}) ⟨top x, top_mem x⟩)

/-- Join the roots of the blocks to the new root. -/
def join (x : ProdS X (comp E Parent) U) (u : U) : U :=
  if m : u ∈ x.s then u else if ev x.b ⟨u, m⟩ = ⟨u, m⟩ then top x else (ev x.b ⟨u, m⟩).1

lemma join_mem (x : ProdS X (comp E Parent) U) {u : U} (m : u ∈ x.s) : join x u = u := by
  simp [join, m]
lemma join_root (x : ProdS X (comp E Parent) U) (w : {u // u ∉ x.s}) (h : ev x.b w = w) :
    join x w.1 = top x := by
  unfold join; rw [dite_eq_right w.2, ite_eq_left h]
lemma join_ev (x : ProdS X (comp E Parent) U) (w : {u // u ∉ x.s}) (h : ev x.b w ≠ w) :
    join x w.1 = (ev x.b w).1 := by
  unfold join; rw [dite_eq_right w.2, ite_eq_right h]

lemma join_leads (x : ProdS X (comp E Parent) U) : Leads (join x) (top x) := by
  refine ⟨join_mem x (top_mem x), fun u => ?_⟩
  by_cases m : u ∈ x.s
  · exact ⟨0, top_eq x m⟩
  · refine ev_ind (y := x.b) (P := fun w => ∃ n, (join x)^[n] w.1 = top x) (fun w h => ?_)
      (fun w h ⟨n, hn⟩ => ⟨n + 1, ?_⟩) ⟨u, m⟩
    · exact ⟨1, join_root x w h⟩
    · rw [Function.iterate_succ_apply, join_ev x w h, hn]

lemma join_iff (x : ProdS X (comp E Parent) U) (u : U) : u ∈ x.s ↔ join x u = u := by
  refine ⟨join_mem x, fun h => ?_⟩
  rw [(join_leads x).fixed h]; exact top_mem x

/-- The parent in the block, read off from the joined tree. -/
lemma ev_join (x : ProdS X (comp E Parent) U) (w : {u // u ∉ x.s}) :
    (ev x.b w).1 = if join x w.1 ∈ x.s then w.1 else join x w.1 := by
  by_cases h : ev x.b w = w
  · rw [join_root x w h, ite_eq_left (top_mem x), h]
  · rw [join_ev x w h, ite_eq_right (ev x.b w).2]

lemma join_map (σ : U ≃ V) (x : ProdS X (comp E Parent) U) (u : U) :
    join (x.map σ) (σ u) = σ (join x u) := by
  have ms (u : U) : σ u ∈ (x.map σ).s ↔ u ∈ x.s := by simp [ProdS.map]
  have ht : top (x.map σ) = σ (top x) := (top_eq _ ((ms _).mpr (top_mem x))).symm
  by_cases m : u ∈ x.s
  · rw [join_mem x m, join_mem _ ((ms u).mpr m)]
  · let w : {u // u ∉ x.s} := ⟨u, m⟩
    let τ : {u // u ∉ x.s} ≃ {v // v ∉ (x.map σ).s} := σ.subtypeEquiv fun u => not_congr (ms u).symm
    have h : ev (x.map σ).b (τ w) = τ (ev x.b w) := ev_map τ x.b w
    change join (x.map σ) (τ w).1 = σ (join x w.1)
    by_cases k : ev x.b w = w
    · rw [join_root x w k, join_root _ _ (by rw [h, k]), ht]
    · rw [join_ev x w k, join_ev _ _ (by rw [h]; exact fun e => k (τ.injective e)), h]; rfl

/-- Every map that leads to a root arises by joining. -/
lemma join_surj {p : U → U} {r : U} (hp : Leads p r) : ∃ x, join x = p := by
  -- the last point before the root
  let n (u : U) := Nat.find (hp.2 u)
  let t (u : U) : U := p^[n u - 1] u
  have n1 (u : U) (h : u ≠ r) (k : p u = r) : n u = 1 := by
    refine (Nat.find_eq_iff _).mpr ⟨k, fun m hm => ?_⟩
    obtain rfl : m = 0 := by omega
    exact h
  have ns (u : U) (h : u ≠ r) : n u = n (p u) + 1 := by
    refine (Nat.find_eq_iff _).mpr ⟨?_, fun m hm => ?_⟩
    · rw [Function.iterate_succ_apply]; exact Nat.find_spec (hp.2 (p u))
    · cases m with
      | zero => exact h
      | succ m =>
        rw [Function.iterate_succ_apply]
        exact Nat.find_min (hp.2 (p u)) (show m < n (p u) by omega)
  have t1 (u : U) (h : u ≠ r) (k : p u = r) : t u = u := by simp only [t, n1 u h k]; rfl
  have t2 (u : U) (h : u ≠ r) (k : p u ≠ r) : t (p u) = t u := by
    have : 1 ≤ n (p u) := by rw [ns (p u) k]; omega
    simp only [t]
    rw [ns u h, ← Function.iterate_succ_apply, show (n (p u) - 1).succ = n (p u) + 1 - 1 by omega]
  let R : Setoid {u // u ∉ ({r} : Set U)} := Setoid.ker fun u => t u.1
  let step (w : {u // u ∉ ({r} : Set U)}) : {u // u ∉ ({r} : Set U)} :=
    if h : p w.1 = r then w else ⟨p w.1, h⟩
  have sR (w) : Quotient.mk R (step w) = Quotient.mk R w := by
    refine Quotient.sound ?_
    change t (step w).1 = t w.1
    simp only [step]
    split_ifs with h
    · rfl
    · exact t2 w.1 w.2 h
  let b (c : Quotient R) : Parent.S {w // Quotient.mk R w = c} :=
    ⟨fun w => ⟨step w.1, (sR w.1).trans w.2⟩, by
      have key : ∀ u, ∀ hu : u ≠ r, ∃ z : {u // u ∉ ({r} : Set U)}, p z.1 = r ∧ t u = z.1 := by
        refine fun u => hp.ind (P := fun u => ∀ hu : u ≠ r, ∃ z : {u // u ∉ ({r} : Set U)},
          p z.1 = r ∧ t u = z.1) (fun h => absurd rfl h) (fun u hu ih _ => ?_) u
        by_cases k : p u = r
        · exact ⟨⟨u, hu⟩, k, t1 u hu k⟩
        · obtain ⟨z, h1, h2⟩ := ih k
          exact ⟨z, h1, (t2 u hu k).symm.trans h2⟩
      obtain ⟨w0, rfl⟩ := Quotient.mk_surjective c
      obtain ⟨z, hz, hz'⟩ := key w0.1 w0.2
      have zc : Quotient.mk R z = Quotient.mk R w0 :=
        Quotient.sound (show t z.1 = t w0.1 by rw [t1 z.1 z.2 hz, hz'])
      refine ⟨⟨z, zc⟩, Subtype.ext (by simp [step, hz]), ?_⟩
      let sc : {w // Quotient.mk R w = Quotient.mk R w0} → {w // Quotient.mk R w = Quotient.mk R w0} :=
        fun w => ⟨step w.1, (sR w.1).trans w.2⟩
      have reach : ∀ u, ∀ hu : u ∉ ({r} : Set U), ∀ hc : Quotient.mk R ⟨u, hu⟩ = Quotient.mk R w0,
          ∃ n, sc^[n] ⟨⟨u, hu⟩, hc⟩ = ⟨z, zc⟩ := by
        refine fun u => hp.ind (P := fun u => ∀ hu : u ∉ ({r} : Set U),
          ∀ hc : Quotient.mk R ⟨u, hu⟩ = Quotient.mk R w0, ∃ n, sc^[n] ⟨⟨u, hu⟩, hc⟩ = ⟨z, zc⟩) (fun h => absurd rfl h)
          (fun u hu ih _ hc => ?_) u
        by_cases k : p u = r
        · refine ⟨0, Subtype.ext (Subtype.ext ?_)⟩
          have : t u = t w0.1 := Quotient.exact hc
          rw [t1 u hu k, hz'] at this
          exact this
        · have e : step ⟨u, hu⟩ = ⟨p u, k⟩ := by simp only [step, dite_eq_right k]
          obtain ⟨n, hn⟩ := ih k (by rw [← e, sR]; exact hc)
          refine ⟨n + 1, ?_⟩
          rw [Function.iterate_succ_apply, ← hn]
          congr 1
          exact Subtype.ext e
      exact fun w => reach w.1.1 w.1.2 w.2⟩
  let x : ProdS X (comp E Parent) U := ⟨{r}, ⟨(), by simp⟩, (⟨R, ⟨(), trivial⟩, b⟩ : CompS E Parent _)⟩
  have ht : top x = r := top_mem x
  refine ⟨x, funext fun u => ?_⟩
  by_cases m : u = r
  · rw [join_mem x (show u ∈ x.s from m), m, hp.1]
  · have e : ev x.b ⟨u, m⟩ = step ⟨u, m⟩ := rfl
    change join x (⟨u, m⟩ : {u // u ∉ x.s}).1 = p u
    by_cases k : p u = r
    · have h : step ⟨u, m⟩ = ⟨u, m⟩ := by simp only [step, dite_eq_left k]
      rw [join_root x _ (e.trans h), ht, k]
    · have h : step ⟨u, m⟩ = ⟨p u, k⟩ := by simp only [step, dite_eq_right k]
      have ne : p u ≠ u := fun z => m (hp.fixed z)
      rw [join_ev x _ (by rw [e, h]; exact fun z => ne (congrArg Subtype.val z)), e, h]

end Decompose

/-- `Parent ≅ X · (E ∘ Parent)`. -/
def decompose : Iso Parent (prod X (comp E Parent)) := Iso.symm <| Iso.ofBijective
  (fun U _ x => ⟨join x, top x, join_leads x⟩)
  (by
    intro U V _ _ σ x
    apply Subtype.ext
    funext v
    obtain ⟨u, rfl⟩ := σ.surjective v
    change join (x.map σ) (σ u) = σ (join x (σ.symm (σ u)))
    exact (join_map σ x u).trans (by rw [Equiv.symm_apply_apply]))
  (by
    intro U _ (x : ProdS X (comp E Parent) U) (y : ProdS X (comp E Parent) U) h
    have h : join x = join y := congrArg Subtype.val h
    have hs : x.s = y.s := by ext u; rw [join_iff, join_iff, h]
    have hb := ev_join x
    have hc := ev_join y
    rw [h] at hb
    obtain ⟨s, a, b⟩ := x
    obtain ⟨s', a', b'⟩ := y
    obtain rfl : s = s' := hs
    congr 1
    · exact Subsingleton.elim (α := (one _).S _) _ _
    exact ev_inj (funext fun w => Subtype.ext ((hb w).trans (hc w).symm)))
  (by
    rintro U _ ⟨p, r, hp⟩
    obtain ⟨x, hx⟩ := join_surj hp
    exact ⟨x, Subtype.ext hx⟩)

/-- `A ≅ X · (E ∘ A)`. -/
def rootedTrees : Iso A (prod X (comp E A)) :=
  parents.symm.trans (decompose.trans (Iso.prodRight (Iso.compRight parents)))

lemma num_A : A.num 0 = 0 := by
  have : IsEmpty (A.S (Fin 0)) := ⟨fun t => t.1.2.elim0⟩
  exact Nat.card_of_isEmpty

/-- `A(x) = x e^{A(x)}`. -/
lemma egs_A : A.egs = PowerSeries.X * (PowerSeries.exp ℚ).subst A.egs := by
  conv_lhs => rw [rootedTrees.egs_eq, egs_prod, egs_X, egs_comp num_A, egs_E]

end
end Arche.Lessons.Examples.SharedTrees
