import Mathlib
open SimpleGraph Finset
namespace Arche.Lessons.Graphs.Tree
open Walk
variable {V : Type*} [Fintype V] {G : SimpleGraph V} {x y : V}
noncomputable abbrev c (G : SimpleGraph V) := Nat.card G.ConnectedComponent

-- A function constant on each retained edge is constant along retained walks.
omit [Fintype V] in
lemma along {α : Type*} (f : V → α) (h : ∀ a b, G.Adj a b → f a = f b)
    (r : G.Reachable x y) : f x = f y := by
  obtain ⟨p⟩ := r
  induction p with
  | nil => rfl
  | cons e _ ih => exact (h _ _ e).trans ih

-- A surviving path closes up with the removed edge. Conversely the tail of
-- a cycle avoids its first edge and still joins that edge's endpoints.
omit [Fintype V] in
lemma bridges : G.IsAcyclic ↔ ∀ ⦃a b⦄, G.Adj a b → G.IsBridge s(a,b) := by
  classical
  constructor
  · intro ac a b e
    rw [isBridge_iff,reachable_deleteEdges_iff_exists_walk]
    rintro ⟨p,miss⟩
    exact ac (.cons e.symm p.toPath) ((cons_isCycle_iff ..).mpr
      ⟨p.toPath.isPath,by rw [Sym2.eq_swap]; exact fun m => miss (p.edges_toPath_subset_edges m)⟩)
  intro all a p hp
  cases p with
  | nil => simp at hp
  | cons e t =>
    have miss := ((cons_isCycle_iff ..).mp hp).2
    exact isBridge_iff.mp (all e.symm) (reachable_deleteEdges_iff_exists_walk.mpr
      ⟨t,by rwa [Sym2.eq_swap]⟩)

lemma deletion (e : G.Adj x y) :
    let H := G.deleteEdges {s(x,y)}
    (H.Reachable x y → c H = c G) ∧ (¬H.Reachable x y → c H = c G + 1) := by
  classical
  intro H
  let k := H.connectedComponentMk
  let fold (a : H.ConnectedComponent) := if a = k y then k x else a
  have step (a b) (h : G.Adj a b) : fold (k a) = fold (k b) := by
    by_cases eq : s(a,b) = s(x,y)
    · rcases Sym2.eq_iff.mp eq with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> simp [fold]
    exact congrArg fold (ConnectedComponent.sound
      (show H.Adj a b from deleteEdges_adj.mpr ⟨h,eq⟩).reachable)
  let f (z : G.ConnectedComponent) := fold (k z.out)
  have fx (a) : f (G.connectedComponentMk a) = fold (k a) :=
    along (fun i => fold (k i)) step (ConnectedComponent.exact (G.connectedComponentMk a).out_eq)
  have low : c G ≤ c H := ConnectedComponent.card_le_card_of_le (G.deleteEdges_le _)
  constructor
  · intro r
    have sur : Function.Surjective f := by
      intro z
      refine ⟨G.connectedComponentMk z.out,?_⟩
      rw [fx]
      have zo : k z.out = z := z.out_eq
      have ex : k x = k y := ConnectedComponent.sound r
      simp [fold,zo,ex]; exact Eq.symm
    exact le_antisymm (Nat.card_le_card_of_surjective f sur) low
  intro nr
  have hi : c H ≤ c G + 1 := by
    let g : Option G.ConnectedComponent → H.ConnectedComponent := (Option.elim · (k y) f)
    have sur : Function.Surjective g := by
      intro z
      by_cases ez : z = k y
      · exact ⟨none,ez.symm⟩
      refine ⟨some (G.connectedComponentMk z.out),?_⟩
      change f _ = z
      have zo : k z.out = z := z.out_eq
      rw [fx]; simp [fold,zo,ez]
    simpa [c] using Nat.card_le_card_of_surjective g sur
  have lo : c G < c H := by
    let i : H ≤ G := G.deleteEdges_le _
    let φ := ConnectedComponent.map (Hom.ofLE i)
    have bad : ¬ Function.Injective φ := fun inj =>
      nr (ConnectedComponent.exact (inj (a₁ := k x) (a₂ := k y)
        (show G.connectedComponentMk x = G.connectedComponentMk y from
          ConnectedComponent.sound e.reachable)))
    let := Fintype.ofFinite H.ConnectedComponent
    let := Fintype.ofFinite G.ConnectedComponent
    simpa [c,Nat.card_eq_fintype_card] using
      Fintype.card_lt_of_surjective_not_injective φ (ConnectedComponent.surjective_map_ofLE i) bad
  omega

lemma fewer (e : G.Adj x y) :
    (G.deleteEdges {s(x,y)}).edgeSet.ncard + 1 = G.edgeSet.ncard := by
  rw [edgeSet_deleteEdges]
  exact Set.ncard_sdiff_singleton_add_one (G.mem_edgeSet.mpr e) (Set.toFinite _)

/-- comb.graphs.tree.proof (a) - delete a cycle edge first whenever possible. -/
theorem count (G : SimpleGraph V) :
    Fintype.card V ≤ c G + G.edgeSet.ncard ∧
    (c G + G.edgeSet.ncard = Fintype.card V ↔ G.IsAcyclic) := by
  classical
  by_cases ac : G.IsAcyclic
  · by_cases edge : ∃ x y, G.Adj x y
    · obtain ⟨x,y,e⟩ := edge
      have less := fewer e
      have inc := (deletion e).2 (isBridge_iff.mp (bridges.mp ac e))
      have ih := (count (G.deleteEdges {s(x,y)})).2.mpr (ac.anti (G.deleteEdges_le _))
      exact ⟨by omega,iff_of_true (by omega) ac⟩
    have bot : G = ⊥ := by ext a b; simp; exact fun h => edge ⟨a,b,h⟩
    subst G
    have b : c (⊥ : SimpleGraph V) = Fintype.card V := by
      rw [c,← Nat.card_eq_fintype_card]
      symm
      exact Nat.card_congr (Equiv.ofBijective (⊥ : SimpleGraph V).connectedComponentMk
        ⟨fun _ _ h => reachable_bot.mp (ConnectedComponent.exact h),fun z => ⟨z.out,z.out_eq⟩⟩)
    rw [b]; simp [ac]
  rw [bridges] at ac
  push Not at ac
  obtain ⟨x,y,e,nb⟩ := ac
  have less := fewer e
  have same := (deletion e).1 (not_not.mp (mt isBridge_iff.mpr nb))
  have ih := (count (G.deleteEdges {s(x,y)})).1
  exact ⟨by omega,iff_of_false (by omega) (fun h => nb (bridges.mp h e))⟩
termination_by G.edgeSet.ncard
decreasing_by all_goals omega
omit [Fintype V] in
lemma unique (ac : G.IsAcyclic) (p q : G.Walk x y) (hp : p.IsPath) (hq : q.IsPath) :
    p = q := by
  classical
  induction p with
  | nil =>
    cases q with
    | nil => rfl
    | cons h q => exact False.elim (((cons_isPath_iff ..).mp hq).2 (by simp))
  | @cons a b z e p ih =>
    have bridge := bridges.mp ac e
    have mem : s(a,b) ∈ q.edges := by
      by_contra miss
      have tail := ((isTrail_cons ..).mp hp.isTrail).2
      exact isBridge_iff.mp bridge (reachable_deleteEdges_iff_exists_walk.mpr
        ⟨q.append p.reverse, by simp [miss,tail]⟩)
    cases q with
    | nil => simp at mem
    | @cons _ d _ f q =>
      have q' := (cons_isPath_iff ..).mp hq
      have first : s(a,b) = s(a,d) := (List.mem_cons.mp mem).resolve_right
        (fun m => q'.2 (q.fst_mem_support_of_mem_edges m))
      have bd : b = d := by simp at first; grind
      subst d
      rw [ih q ((cons_isPath_iff ..).mp hp).1 q'.1]

/-- comb.graphs.tree.proof (b) - component equality and the first differing edge. -/
theorem equivalent [Nonempty V] (G : SimpleGraph V) :
    (G.IsTree ↔ G.Connected ∧ G.edgeSet.ncard = Fintype.card V - 1) ∧
    (G.IsTree ↔ G.IsAcyclic ∧ G.edgeSet.ncard = Fintype.card V - 1) ∧
    (G.IsTree ↔ ∀ x y, ∃! p : G.Walk x y, p.IsPath) := by
  classical
  have cc : c G = 1 ↔ G.Connected := card_connectedComponent_eq_one_iff
  have ac := (count G).2
  have pos := Fintype.card_pos (α := V)
  have size (h : G.IsTree) : G.edgeSet.ncard = Fintype.card V - 1 := by
    have := cc.mpr h.connected
    have := ac.mpr h.isAcyclic
    omega
  refine ⟨⟨fun h => ⟨h.connected,size h⟩,fun ⟨h,m⟩ => ⟨h,ac.mp ?_⟩⟩,
    ⟨fun h => ⟨h.isAcyclic,size h⟩,fun ⟨h,m⟩ => ⟨cc.mp ?_,h⟩⟩,?_⟩
  · have := cc.mpr h; omega
  · have := ac.mpr h; omega
  constructor
  · intro tree x y
    obtain ⟨p,hp⟩ := tree.connected.exists_isPath x y
    exact ⟨p,hp,fun q hq => unique tree.isAcyclic q p hq hp⟩
  intro one
  refine ⟨{ preconnected := fun x y => ⟨(one x y).choose⟩, nonempty := inferInstance },
    bridges.mpr ?_⟩
  intro a b e
  apply isBridge_iff.mpr
  intro reach
  obtain ⟨p,miss⟩ := reachable_deleteEdges_iff_exists_walk.mp reach
  have eq := (one a b).unique p.toPath.isPath (Walk.IsPath.of_adj e)
  apply miss
  apply p.edges_toPath_subset_edges
  rw [eq]; simp

/-- comb.graphs.tree.proof (c) - the degree sum forbids at most one leaf. -/
theorem leaves [DecidableRel G.Adj] (tree : G.IsTree) (hn : 2 ≤ Fintype.card V) :
    ∃ x y, x ≠ y ∧ G.degree x = 1 ∧ G.degree y = 1 := by
  classical
  let := Fintype.one_lt_card_iff_nontrivial.mp hn
  have pos := tree.connected.preconnected.degree_pos_of_nontrivial
  have m := ((equivalent G).1.mp tree).2
  rw [← Nat.card_coe_set_eq, Nat.card_eq_fintype_card,← edgeFinset_card] at m
  have sum := G.sum_degrees_eq_twice_card_edges
  by_contra! no
  obtain ⟨x,_,least⟩ := exists_min_image (univ : Finset V) (fun v => G.degree v) univ_nonempty
  have b : ∑ _ ∈ univ.erase x, 2 ≤ ∑ v ∈ univ.erase x, G.degree v := by
    apply sum_le_sum
    intro y hy
    have := least y (mem_univ _)
    have px := pos x
    have := no x y (mem_erase.mp hy).1.symm
    omega
  rw [sum_const,card_erase_of_mem (mem_univ x),card_univ,smul_eq_mul] at b
  rw [← sum_erase_add _ _ (mem_univ x)] at sum
  have := pos x
  omega

/-- comb.graphs.tree.proof (d) - keep deleting cycle edges until none remain. -/
theorem spanning (G : SimpleGraph V) (hc : G.Connected) : ∃ T ≤ G, T.IsTree := by
  by_cases ac : G.IsAcyclic
  · exact ⟨G,le_rfl,hc,ac⟩
  rw [bridges] at ac
  push Not at ac
  obtain ⟨x,y,e,nb⟩ := ac
  have less := fewer e
  have same := (deletion e).1 (not_not.mp (mt isBridge_iff.mpr nb))
  have conn := card_connectedComponent_eq_one_iff.mp
    (same.trans (card_connectedComponent_eq_one_iff.mpr hc))
  obtain ⟨T,le,t⟩ := spanning _ conn
  exact ⟨T,le.trans (G.deleteEdges_le _),t⟩
termination_by G.edgeSet.ncard
decreasing_by omega
/-- comb.graphs.tree.proof - all four parts, with subtraction cleared in (a). -/
theorem tree (G : SimpleGraph V) [DecidableRel G.Adj] [Nonempty V] :
    (Fintype.card V ≤ c G + G.edgeSet.ncard ∧
      (c G + G.edgeSet.ncard = Fintype.card V ↔ G.IsAcyclic)) ∧
    ((G.IsTree ↔ G.Connected ∧ G.edgeSet.ncard = Fintype.card V - 1) ∧
      (G.IsTree ↔ G.IsAcyclic ∧ G.edgeSet.ncard = Fintype.card V - 1) ∧
      (G.IsTree ↔ ∀ x y, ∃! p : G.Walk x y, p.IsPath)) ∧
    (G.IsTree → 2 ≤ Fintype.card V → ∃ x y, x ≠ y ∧ G.degree x = 1 ∧ G.degree y = 1) ∧
    (G.Connected → ∃ T ≤ G, T.IsTree) :=
  ⟨count G,equivalent G,leaves,spanning G⟩

end Arche.Lessons.Graphs.Tree
