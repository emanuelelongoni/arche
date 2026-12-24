import Arche.Lessons.GraphMinors.Shared

open SimpleGraph Relation
namespace Arche.Lessons.GraphMinors.Lift
universe u v
variable {V : Type u} {W : Type v} {G : SimpleGraph V} {H : SimpleGraph W} {x y : V}

/-! ### The contracted graph on the old vertices -/

/-- `G/xy`, drawn on the vertices of `G`: the vertex `y` stays without neighbours. -/
def merged (G : SimpleGraph V) (x y : V) : SimpleGraph V where
  Adj a b := a ≠ b ∧ a ≠ y ∧ b ≠ y ∧ (G.Adj a b ∨ (a = x ∧ G.Adj y b) ∨ (b = x ∧ G.Adj a y))
  symm := ⟨fun a b h => ⟨h.1.symm, h.2.2.1, h.2.1, by
    rcases h.2.2.2 with h | ⟨h, k⟩ | ⟨h, k⟩
    · exact Or.inl h.symm
    · exact Or.inr (Or.inr ⟨h, k.symm⟩)
    · exact Or.inr (Or.inl ⟨h, k.symm⟩)⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

lemma merged_x {u : V} (h : (merged G x y).Adj x u) : G.Adj x u ∨ G.Adj y u := by
  rcases h.2.2.2 with e | ⟨_, e⟩ | ⟨e, _⟩
  exacts [Or.inl e, Or.inr e, absurd e.symm h.1]

lemma merged_swap [DecidableEq V] (ne : x ≠ y) (a b : V) (h : (merged G x y).Adj a b) :
    (merged G y x).Adj (Equiv.swap x y a) (Equiv.swap x y b) := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  refine ⟨fun e => h1 ((Equiv.swap x y).injective e), ?_, ?_, ?_⟩
  · rw [Ne, Equiv.swap_apply_eq_iff, Equiv.swap_apply_left]; exact h2
  · rw [Ne, Equiv.swap_apply_eq_iff, Equiv.swap_apply_left]; exact h3
  · by_cases ha : a = x
    · subst ha
      have hb : b ≠ a := h1.symm
      rw [Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne hb h3]
      rcases h4 with e | ⟨_, e⟩ | ⟨e, _⟩
      exacts [Or.inr (Or.inl ⟨rfl, e⟩), Or.inl e, absurd e hb]
    · rw [Equiv.swap_apply_of_ne_of_ne ha h2]
      by_cases hb : b = x
      · subst hb
        rw [Equiv.swap_apply_left]
        rcases h4 with e | ⟨e, _⟩ | ⟨_, e⟩
        exacts [Or.inr (Or.inr ⟨rfl, e⟩), absurd e ha, Or.inl e]
      · rw [Equiv.swap_apply_of_ne_of_ne hb h3]
        rcases h4 with e | ⟨e, _⟩ | ⟨e, _⟩
        exacts [Or.inl e, absurd e ha, absurd e hb]

/-- A list of neighbours in `G/xy` that does not meet the new vertex is one in `G`. -/
lemma chain_free {l : List V} (c : l.IsChain (merged G x y).Adj) (hx : x ∉ l) :
    l.IsChain G.Adj := by
  refine List.IsChain.imp_of_mem_imp (fun a b ha hb h => ?_) c
  rcases h.2.2.2 with e | ⟨e, _⟩ | ⟨e, _⟩
  · exact e
  · exact absurd (e ▸ ha) hx
  · exact absurd (e ▸ hb) hx

lemma y_notMem {b : W → V} {L : W → W → List V} (S : IsSubdiv H (merged G x y) b L) {h k : W}
    (e : H.Adj h k) : y ∉ L h k := by
  intro hy
  obtain ⟨A, B, q⟩ := List.append_of_mem hy
  have c := S.chain h k e
  rw [full, q] at c
  have c' := (List.isChain_cons_split (l₁ := A) (c := y) (l₂ := B ++ [b k])).1 (by simpa using c)
  obtain ⟨v, _, hv⟩ := chain_last c'.1
  exact hv.2.2.1 rfl

/-! ### Step 2 -/

/-- Step 2, where `v_e` is not a branch vertex. If it is an inner vertex of a path between `u` and
`w`, it is replaced there by `x`, by `y`, by `x, y` or by `y, x`. -/
lemma open_inner {b : W → V} {L : W → W → List V} (exy : G.Adj x y)
    (S : IsSubdiv H (merged G x y) b L) (hx : ∀ h, b h ≠ x) (hy : ∀ h, b h ≠ y) :
    HasSubdiv H G := by
  by_cases occ : ∃ h k, H.Adj h k ∧ x ∈ L h k
  swap
  · refine ⟨b, L, S.inj, S.symm, fun h k e => chain_free (S.chain h k e) ?_, S.nodup, S.inner,
      S.disj⟩
    simp only [full, List.mem_cons, List.mem_append, List.not_mem_nil, or_false, not_or]
    exact ⟨(hx h).symm, fun h' => occ ⟨h, k, e, h'⟩, (hx k).symm⟩
  obtain ⟨h, k, e, hxL⟩ := occ
  obtain ⟨A, B, q⟩ := List.append_of_mem hxL
  have c := S.chain h k e
  have nd := S.nodup h k e
  have hyL := y_notMem S e
  have inn := S.inner h k e
  have ds := S.disj h k
  rw [q] at nd hyL inn ds
  rw [full, q] at c
  obtain ⟨c1, c2⟩ := (List.isChain_cons_split (l₁ := A) (c := x) (l₂ := B ++ [b k])).1
    (by simpa using c)
  -- the vertices before and after `v_e`
  obtain ⟨A', u, hA⟩ : ∃ A' u, b h :: A = A' ++ [u] :=
    ⟨_, _, (List.dropLast_append_getLast (List.cons_ne_nil (b h) A)).symm⟩
  obtain ⟨w, B', hB⟩ : ∃ w B', B ++ [b k] = w :: B' := by
    rcases B with _ | ⟨w, B⟩
    exacts [⟨_, _, rfl⟩, ⟨w, B ++ [b k], rfl⟩]
  simp only [List.nodup_append, List.nodup_cons, List.mem_cons, List.mem_append, not_or] at nd hyL
  obtain ⟨nA, ⟨xB, nB⟩, nAB⟩ := nd
  have xA : x ∉ A := fun h => nAB _ h x (Or.inl rfl) rfl
  rw [← List.cons_append, hA] at c1
  rw [hB] at c2
  have ux : (merged G x y).Adj u x := by
    have : (A' ++ u :: [x]).IsChain (merged G x y).Adj := by simpa using c1
    simpa using (List.isChain_split.1 this).2
  have xw := (List.isChain_cons_cons.1 c2).1
  have g1 : (A' ++ [u]).IsChain G.Adj := chain_free c1.left_of_append (by
    rw [← hA]; simp [(hx h).symm, xA])
  have g2 : (w :: B').IsChain G.Adj := chain_free (List.isChain_cons_cons.1 c2).2 (by
    rw [← hB]; simp [(hx k).symm, xB])
  have build : ∀ Z : List V, Z.Nodup → (∀ v ∈ Z, v = x ∨ v = y) →
      (u :: (Z ++ [w])).IsChain G.Adj → HasSubdiv H G := by
    intro Z nZ hZ cZ
    refine (S.modify (G' := G) e (A ++ (Z ++ B)) ?_ ?_ ?_ ?_ ?_).elim fun L' S' => ⟨b, L', S'.1⟩
    · simp only [List.nodup_append, List.mem_append]
      refine ⟨nA, ⟨nZ, nB, ?_⟩, ?_⟩
      · rintro v hv _ hv' rfl
        rcases hZ v hv with rfl | rfl
        exacts [xB hv', hyL.2.2 hv']
      · rintro v hv _ (hv' | hv') rfl
        · rcases hZ v hv' with rfl | rfl
          exacts [xA hv, hyL.1 hv]
        · exact nAB _ hv _ (Or.inr hv') rfl
    · intro j hj
      have := inn j
      simp only [List.mem_append, List.mem_cons, not_or] at hj this
      rcases hj with hj | hj | hj
      · exact this.1 hj
      · exact (hZ _ hj).elim (hx j) (hy j)
      · exact this.2.2 hj
    · intro h' k' e' d v hv hv'
      have this : v ∈ A ++ x :: B → v ∈ L h' k' → False := fun p q => ds h' k' e e' d p q
      simp only [List.mem_append, List.mem_cons] at hv this
      rcases hv with hv | hv | hv
      · exact this (Or.inl hv) hv'
      · rcases hZ v hv with rfl | rfl
        · exact this (Or.inr (Or.inl rfl)) hv'
        · exact y_notMem S e' hv'
      · exact this (Or.inr (Or.inr hv)) hv'
    · have : b h :: (A ++ (Z ++ B) ++ [b k]) = A' ++ (u :: (Z ++ w :: B')) := by
        rw [← hB, ← List.singleton_append (x := u), ← List.append_assoc A', ← hA]; simp
      rw [this, List.isChain_split]
      refine ⟨g1, ?_⟩
      rw [List.isChain_cons_split]
      exact ⟨cZ, g2⟩
    · intro h' k' e' d
      refine chain_free (S.chain h' k' e') ?_
      simp only [full, List.mem_cons, List.mem_append, List.not_mem_nil, or_false, not_or]
      refine ⟨(hx h').symm, fun hv' => ?_, (hx k').symm⟩
      exact ds h' k' e e' d (a := x) (by simp) hv'
  have ne := exy.ne
  rcases merged_x ux.symm with e1 | e1 <;> rcases merged_x xw with e2 | e2
  · exact build [x] (by simp) (by simp) (by simp [e1.symm, e2])
  · exact build [x, y] (by simp [ne]) (by simp) (by simp [e1.symm, e2, exy])
  · exact build [y, x] (by simp [ne.symm]) (by simp) (by simp [e1.symm, e2, exy.symm])
  · exact build [y] (by simp) (by simp) (by simp [e1.symm, e2])

/-- The paths that do not begin or end at the branch vertex `v_e` are paths of `G`. -/
lemma chain_away {b : W → V} {L : W → W → List V} (S : IsSubdiv H (merged G x y) b L) {o : W}
    (ho : b o = x) {h k : W} (e : H.Adj h k) (h1 : h ≠ o) (h2 : k ≠ o) :
    (full b L h k).IsChain G.Adj := by
  refine chain_free (S.chain h k e) ?_
  simp only [full, List.mem_cons, List.mem_append, List.not_mem_nil, or_false, not_or]
  exact ⟨fun h => h1 (S.inj (h.symm.trans ho.symm)), ho ▸ S.inner _ _ e o,
    fun h => h2 (S.inj (h.symm.trans ho.symm))⟩

/-- A path that begins at `v_e`, without its first vertex. -/
lemma chain_tail {b : W → V} {L : W → W → List V} (S : IsSubdiv H (merged G x y) b L) {o : W}
    (ho : b o = x) {k : W} (e : H.Adj o k) : (L o k ++ [b k]).IsChain G.Adj := by
  refine chain_free (List.IsChain.tail (S.chain o k e)) ?_
  simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, not_or]
  exact ⟨ho ▸ S.inner _ _ e o, fun h => e.ne (S.inj (ho.trans h))⟩

lemma chain_first {b : W → V} {L : W → W → List V} {o k : W} {z : V}
    (c : (L o k ++ [b k]).IsChain G.Adj) (h : G.Adj z (first b L o k)) :
    (z :: (L o k ++ [b k])).IsChain G.Adj := by
  rw [← List.cons_head_tail (l := L o k ++ [b k]) (by simp)] at c ⊢
  exact List.isChain_cons_cons.2 ⟨h, c⟩

/-- Step 2, where `v_e` is a branch vertex: `x` is chosen for all neighbours except at most one,
which is reached by way of `y`. -/
lemma open_branch {b : W → V} {L : W → W → List V} (exy : G.Adj x y)
    (S : IsSubdiv H (merged G x y) b L) (hy : ∀ h, b h ≠ y) {o : W} (ho : b o = x) (j : W)
    (all : ∀ k, H.Adj o k → k ≠ j → G.Adj x (first b L o k)) : HasSubdiv H G := by
  have others : ∀ h k, H.Adj h k → (h = o → k ≠ j ∨ G.Adj x (first b L o k)) →
      (k = o → h ≠ j ∨ G.Adj x (first b L o h)) → (full b L h k).IsChain G.Adj := by
    intro h k e h1 h2
    by_cases q : h = o
    · subst q
      have := chain_first (chain_tail S ho e) ((h1 rfl).elim (all k e) id)
      rwa [← ho] at this
    · by_cases q' : k = o
      · subst q'
        have := chain_first (chain_tail S ho e.symm) ((h2 rfl).elim (all h e.symm) id)
        rw [← ho] at this
        exact chain_rev (S.symm _ _ e.symm) this
      · exact chain_away S ho e q q'
  by_cases good : H.Adj o j → G.Adj x (first b L o j)
  · refine ⟨b, L, S.inj, S.symm, fun h k e => others h k e ?_ ?_, S.nodup, S.inner, S.disj⟩
    · rintro rfl; by_cases q : k = j
      exacts [Or.inr (q ▸ good (q ▸ e)), Or.inl q]
    · rintro rfl; by_cases q : h = j
      exacts [Or.inr (q ▸ good (q ▸ e.symm)), Or.inl q]
  push Not at good
  obtain ⟨e, bad⟩ := good
  have fy : G.Adj y (first b L o j) := (merged_x (ho ▸ S.first_adj e)).resolve_left bad
  refine (S.modify (G' := G) e (y :: L o j) ?_ ?_ ?_ ?_ ?_).elim fun L' S' => ⟨b, L', S'.1⟩
  · exact List.nodup_cons.2 ⟨y_notMem S e, S.nodup _ _ e⟩
  · intro i hi
    rcases List.mem_cons.1 hi with hi | hi
    exacts [hy i hi, S.inner _ _ e i hi]
  · intro h' k' e' d v hv hv'
    rcases List.mem_cons.1 hv with rfl | hv
    exacts [y_notMem S e' hv', S.disj _ _ _ _ e e' d hv hv']
  · rw [ho]
    exact List.isChain_cons_cons.2 ⟨exy, chain_first (chain_tail S ho e) fy⟩
  · intro h' k' e' d
    rw [sym_ne] at d
    refine others h' k' e' ?_ ?_
    · rintro rfl; exact Or.inl fun q => d.1 ⟨rfl, q.symm⟩
    · rintro rfl; exact Or.inl fun q => d.2 ⟨rfl, q.symm⟩

/-- The same with `x` and `y` exchanged. -/
lemma open_branch' {b : W → V} {L : W → W → List V} (exy : G.Adj x y)
    (S : IsSubdiv H (merged G x y) b L) (hy : ∀ h, b h ≠ y) {o : W} (ho : b o = x) (j : W)
    (all : ∀ k, H.Adj o k → k ≠ j → G.Adj y (first b L o k)) : HasSubdiv H G := by
  classical
  have T := S.map (Equiv.swap x y) (Equiv.swap x y).injective (merged_swap exy.ne)
  refine open_branch exy.symm T ?_ (o := o) (by simp [ho]) j fun k e ne => ?_
  · intro h
    simp only [Function.comp, Ne, Equiv.swap_apply_eq_iff, Equiv.swap_apply_left]
    exact hy h
  · have f : first (Equiv.swap x y ∘ b) (fun h k => (L h k).map (Equiv.swap x y)) o k =
        Equiv.swap x y (first b L o k) := by
      unfold first
      have q : (L o k).map (Equiv.swap x y) ++ [Equiv.swap x y (b k)] =
        (L o k ++ [b k]).map (Equiv.swap x y) := by simp
      simp only [Function.comp, q, List.head_map]
    have a : (merged G x y).Adj x (first b L o k) := ho ▸ S.first_adj e
    rw [f, Equiv.swap_apply_of_ne_of_ne a.1.symm a.2.2.1]
    exact all k e ne

/-- Among the neighbours of `v_e` in a subdivision, `x` can be chosen for all except at most one,
or `y`, or at least two need `x` and two others need `y`. -/
lemma choose {b : W → V} {L : W → W → List V} (S : IsSubdiv H (merged G x y) b L) {o : W}
    (ho : b o = x) :
    (∃ j, ∀ k, H.Adj o k → k ≠ j → G.Adj x (first b L o k)) ∨
    (∃ j, ∀ k, H.Adj o k → k ≠ j → G.Adj y (first b L o k)) ∨
    ∃ k1 k2 l1 l2, [k1, k2, l1, l2].Nodup ∧
      (H.Adj o k1 ∧ G.Adj x (first b L o k1)) ∧ (H.Adj o k2 ∧ G.Adj x (first b L o k2)) ∧
      (H.Adj o l1 ∧ G.Adj y (first b L o l1)) ∧ (H.Adj o l2 ∧ G.Adj y (first b L o l2)) := by
  have either : ∀ k, H.Adj o k → G.Adj x (first b L o k) ∨ G.Adj y (first b L o k) :=
    fun k e => merged_x (ho ▸ S.first_adj e)
  have two : ∀ z, (¬ ∃ j, ∀ k, H.Adj o k → k ≠ j → G.Adj z (first b L o k)) →
      ∃ k1 k2, k1 ≠ k2 ∧ (H.Adj o k1 ∧ ¬ G.Adj z (first b L o k1)) ∧
        (H.Adj o k2 ∧ ¬ G.Adj z (first b L o k2)) := by
    intro z hz
    push Not at hz
    obtain ⟨k1, e1, _, h1⟩ := hz o
    obtain ⟨k2, e2, n2, h2⟩ := hz k1
    exact ⟨k1, k2, n2.symm, ⟨e1, h1⟩, ⟨e2, h2⟩⟩
  by_cases h1 : ∃ j, ∀ k, H.Adj o k → k ≠ j → G.Adj x (first b L o k)
  · exact Or.inl h1
  by_cases h2 : ∃ j, ∀ k, H.Adj o k → k ≠ j → G.Adj y (first b L o k)
  · exact Or.inr (Or.inl h2)
  obtain ⟨l1, l2, nl, ⟨a1, b1⟩, ⟨a2, b2⟩⟩ := two x h1
  obtain ⟨k1, k2, nk, ⟨c1, d1⟩, ⟨c2, d2⟩⟩ := two y h2
  have f1 := (either _ a1).resolve_left b1
  have f2 := (either _ a2).resolve_left b2
  have g1 := (either _ c1).resolve_right d1
  have g2 := (either _ c2).resolve_right d2
  refine Or.inr (Or.inr ⟨k1, k2, l1, l2, ?_, ⟨c1, g1⟩, ⟨c2, g2⟩, ⟨a1, f1⟩, ⟨a2, f2⟩⟩)
  have n1 : k1 ≠ l1 := fun h => d1 (h ▸ f1)
  have n2 : k1 ≠ l2 := fun h => d1 (h ▸ f2)
  have n3 : k2 ≠ l1 := fun h => d2 (h ▸ f1)
  have n4 : k2 ≠ l2 := fun h => d2 (h ▸ f2)
  simp [nk, nl, n1, n2, n3, n4]

/-- Step 2: a graph whose vertices have at most three neighbours. -/
lemma step2 [Finite W] (deg : ∀ h, (H.neighborSet h).ncard ≤ 3) (exy : G.Adj x y)
    {b : W → V} {L : W → W → List V}
    (S : IsSubdiv H (merged G x y) b L) (hy : ∀ h, b h ≠ y) : HasSubdiv H G := by
  by_cases hx : ∃ o, b o = x
  swap
  · push Not at hx; exact open_inner exy S hx hy
  obtain ⟨o, ho⟩ := hx
  rcases choose S ho with ⟨j, h⟩ | ⟨j, h⟩ | ⟨k1, k2, l1, l2, nd, h1, h2, h3, h4⟩
  · exact open_branch exy S hy ho j h
  · exact open_branch' exy S hy ho j h
  · exfalso
    classical
    have sub : (([k1, k2, l1, l2].toFinset : Finset W) : Set W) ⊆ H.neighborSet o := by
      intro z hz
      simp only [List.coe_toFinset, List.mem_cons, List.not_mem_nil, or_false,
        Set.mem_ofPred_eq] at hz
      rcases hz with rfl | rfl | rfl | rfl
      exacts [h1.1, h2.1, h3.1, h4.1]
    have := Set.ncard_le_ncard sub (Set.toFinite _)
    rw [Set.ncard_coe_finset, List.toFinset_card_of_nodup nd] at this
    have := deg o
    simp at *
    omega

/-! ### Step 3 -/

/-- Step 3: from a subdivision of `K5` in `G/xy`. If two of the four paths at `v_e` need `x` and two
need `y`, then `{x, b₃, b₄}` and `{y, b₁, b₂}` are the groups of a subdivision of `K33`. -/
lemma step3 (exy : G.Adj x y) {b : Fin 5 → V} {L : Fin 5 → Fin 5 → List V}
    (S : IsSubdiv K5 (merged G x y) b L) (hy : ∀ h, b h ≠ y) :
    HasSubdiv K5 G ∨ HasSubdiv K33 G := by
  by_cases hx : ∃ o, b o = x
  swap
  · push Not at hx; exact Or.inl (open_inner exy S hx hy)
  obtain ⟨o, ho⟩ := hx
  rcases choose S ho with ⟨j, h⟩ | ⟨j, h⟩ | ⟨k1, k2, l1, l2, nd, h1, h2, h3, h4⟩
  · exact Or.inl (open_branch exy S hy ho j h)
  · exact Or.inl (open_branch' exy S hy ho j h)
  right
  have n0 := h1.1.ne; have n1 := h2.1.ne; have n2 := h3.1.ne; have n3 := h4.1.ne
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, not_false_eq_true,
    List.nodup_nil, and_true] at nd
  obtain ⟨⟨m1, m2, m3⟩, ⟨m4, m5⟩, m6⟩ := nd
  let f : Fin 3 → Fin 5 := ![o, l1, l2]
  let g : Fin 3 → Fin 5 := ![o, k1, k2]
  let P : Fin 3 → Fin 3 → List V := fun i j => if i = 0 ∧ j = 0 then [] else L (f i) (g j)
  let c : Fin 3 ⊕ Fin 3 → V := Sum.elim ![x, b l1, b l2] ![y, b k1, b k2]
  let M : Fin 3 ⊕ Fin 3 → Fin 3 ⊕ Fin 3 → List V
    | .inl i, .inr j => P i j
    | .inr j, .inl i => (P i j).reverse
    | _, _ => []
  have fg : ∀ i j, ¬ (i = 0 ∧ j = 0) → K5.Adj (f i) (g j) := by
    intro i j; fin_cases i <;> fin_cases j <;> simp [f, g, *, Ne.symm, eq_comm]
  have cb : ∀ q, c q = y ∨ ∃ i, c q = b i := by
    rintro (i | i) <;> fin_cases i <;> simp [c, ← ho]
  have Pch : ∀ i j, (c (.inl i) :: (P i j ++ [c (.inr j)])).IsChain G.Adj := by
    have r : ∀ i k, i ≠ o → k ≠ o → i ≠ k → (b i :: (L i k ++ [b k])).IsChain G.Adj :=
      fun i k h1 h2 h3 => chain_away S ho (h := i) (k := k) h3 h1 h2
    have s : ∀ k, K5.Adj o k → G.Adj x (first b L o k) → (x :: (L o k ++ [b k])).IsChain G.Adj :=
      fun k e h => chain_first (chain_tail S ho e) h
    have t : ∀ k, K5.Adj o k → G.Adj y (first b L o k) → (b k :: (L k o ++ [y])).IsChain G.Adj := by
      intro k e h
      have := chain_first (chain_tail S ho e) h
      have := List.isChain_reverse.2 (this.imp fun _ _ h => h.symm)
      rw [S.symm _ _ e]
      simpa using this
    intro i j
    fin_cases i <;> fin_cases j
    · simpa [c, P] using exy
    · exact s _ h1.1 h1.2
    · exact s _ h2.1 h2.2
    · exact t _ h3.1 h3.2
    · exact r _ _ (Ne.symm n2) (Ne.symm n0) (Ne.symm m2)
    · exact r _ _ (Ne.symm n2) (Ne.symm n1) (Ne.symm m4)
    · exact t _ h4.1 h4.2
    · exact r _ _ (Ne.symm n3) (Ne.symm n0) (Ne.symm m3)
    · exact r _ _ (Ne.symm n3) (Ne.symm n1) (Ne.symm m5)
  have Pnd : ∀ i j, (P i j).Nodup := by
    intro i j; simp only [P]; split_ifs with h
    · simp
    · exact S.nodup _ _ (fg i j h)
  have Pin : ∀ i j q, c q ∉ P i j := by
    intro i j q; simp only [P]; split_ifs with h
    · simp
    · rcases cb q with e | ⟨k, e⟩ <;> rw [e]
      exacts [y_notMem S (fg i j h), S.inner _ _ (fg i j h) k]
  have Pdis : ∀ i j i' j', ¬ (i = i' ∧ j = j') → (P i j).Disjoint (P i' j') := by
    intro i j i' j' d
    by_cases h : i = 0 ∧ j = 0
    · simp [P, h]
    by_cases h' : i' = 0 ∧ j' = 0
    · simp [P, h']
    simp only [P, h, h', ite_false]
    refine S.disj _ _ _ _ (fg i j h) (fg i' j' h') ?_
    revert d h h'
    fin_cases i <;> fin_cases j <;> fin_cases i' <;> fin_cases j' <;>
      simp [f, g, *, Ne.symm, eq_comm]
  refine ⟨c, M, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have i2 := S.inj
    have nx : ∀ k, k ≠ o → b k ≠ x := fun k h q => h (i2 (q.trans ho.symm))
    have hy' : ∀ k, y ≠ b k := fun k => (hy k).symm
    have nx' : ∀ k, k ≠ o → x ≠ b k := fun k h => (nx k h).symm
    rintro (i | i) (j | j) <;> fin_cases i <;> fin_cases j <;>
      simp [c, i2.eq_iff, *, Ne.symm, exy.ne, exy.ne.symm, eq_comm]
  · rintro (i | i) (j | j) e <;> simp [M] at e ⊢
  · rintro (i | i) (j | j) e
    · simp at e
    · exact Pch i j
    · have := List.isChain_reverse.2 ((Pch j i).imp fun _ _ h => h.symm)
      simpa [full, M] using this
    · simp at e
  · rintro (i | i) (j | j) e <;> simp [M, Pnd]
  · rintro (i | i) (j | j) e q <;> simp [M, Pin]
  · rintro (i | i) (j | j) (i' | i') (j' | j') e e' d <;> simp at e e' <;>
      simp only [M, List.disjoint_reverse_left, List.disjoint_reverse_right] <;>
      apply Pdis <;> rintro ⟨rfl, rfl⟩ <;> simp [Sym2.eq_swap] at d

/-! ### Step 1 -/

/-- A subdivision in `G/xy`, seen on the vertices of `G`. -/
lemma to_merged (S : HasSubdiv H (contract G x y)) :
    ∃ b L, IsSubdiv H (merged G x y) b L ∧ ∀ h, b h ≠ y := by
  obtain ⟨b, L, S⟩ := S
  exact ⟨_, _, S.map Subtype.val Subtype.val_injective
    (fun a b h => ⟨fun e => h.1 (Subtype.ext e), a.2, b.2, h.2⟩), fun h => (b h).2⟩

open Classical in
/-- The map from the vertices of `G` to those of `G/xy`. -/
noncomputable def proj (ne : x ≠ y) (v : V) : {v // v ≠ y} := if h : v = y then ⟨x, ne⟩ else ⟨v, h⟩

lemma proj_adj (ne : x ≠ y) {a b : V} (h : G.Adj a b) :
    proj ne a = proj ne b ∨ (contract G x y).Adj (proj ne a) (proj ne b) := by
  by_cases q : proj ne a = proj ne b
  · exact Or.inl q
  refine Or.inr ⟨q, ?_⟩
  unfold proj at q ⊢
  by_cases ha : a = y <;> by_cases hb : b = y
  · simp [ha, hb] at q
  · subst ha; simp [hb, h]
  · subst hb; simp [ha, h]
  · simp [ha, hb, h]

/-- Branch sets stay branch sets if an edge inside of one of them is contracted. -/
lemma contract_minor (ne : x ≠ y) {B : W → Set V} (con : ∀ h, (G.induce (B h)).Connected)
    (dis : ∀ h k, h ≠ k → Disjoint (B h) (B k))
    (edge : ∀ h k, H.Adj h k → ∃ a ∈ B h, ∃ b ∈ B k, G.Adj a b)
    {o : W} (hx : x ∈ B o) (hy : y ∈ B o) : IsMinor H (contract G x y) := by
  have same : ∀ h v, (proj ne v).1 ∈ B h ↔ v ∈ B h := by
    intro h v
    unfold proj
    split_ifs with q
    · subst q
      have : ∀ z ∈ B o, z ∈ B h → h = o := fun z h1 h2 => by
        by_contra n; exact Set.disjoint_left.1 (dis h o n) h2 h1
      exact ⟨fun h' => this _ hx h' ▸ hy, fun h' => this _ hy h' ▸ hx⟩
    · rfl
  have pv : ∀ v : {v // v ≠ y}, proj ne v.1 = v := fun v => by simp [proj, v.2]
  refine ⟨fun h => {v | v.1 ∈ B h}, fun h => connected_iff.2 ⟨?_, ?_⟩, ?_, ?_⟩
  · obtain ⟨v, hv⟩ := (connected_iff.1 (con h)).1
    exact ⟨proj ne v, (same h v).2 hv⟩
  · intro a ha b hb
    have := (connected_iff.1 (con h)).2 _ ha _ hb
    have key : ∀ b, Link G (B h) a.1 b →
        Link (contract G x y) {v | v.1 ∈ B h} a (proj ne b) := by
      intro b l
      induction l with
      | refl => rw [pv]; exact .refl
      | @tail c d _ s ih =>
        rcases proj_adj ne s.1 with q | q
        · rwa [← q]
        · exact ih.tail ⟨q, (same h c).2 s.2.1, (same h d).2 s.2.2⟩
    have := key _ this
    rwa [pv] at this
  · intro h k n
    rw [Set.disjoint_left]
    exact fun v h1 h2 => Set.disjoint_left.1 (dis h k n) h1 h2
  · intro h k e
    obtain ⟨a, ha, b, hb, ab⟩ := edge h k e
    refine ⟨_, (same h a).2 ha, _, (same k b).2 hb, (proj_adj ne ab).resolve_left fun q => ?_⟩
    have := (same h a).2 ha
    rw [q] at this
    exact Set.disjoint_left.1 (dis h k e.ne) this ((same k b).2 hb)

/-- Step 1: induction on the number of vertices. It is enough to open one contracted edge. -/
lemma step1 (Q : ∀ V : Type u, SimpleGraph V → Prop)
    (sub : ∀ (V : Type u) (G : SimpleGraph V) (f : W → V), Function.Injective f →
      (∀ a b, H.Adj a b → G.Adj (f a) (f b)) → Q V G)
    (opening : ∀ (V : Type u) [Finite V] (G : SimpleGraph V) (x y : V), G.Adj x y →
      Q _ (contract G x y) → Q V G) :
    ∀ (n : ℕ) (V : Type u) [Finite V] (G : SimpleGraph V), Nat.card V = n → IsMinor H G → Q V G := by
  intro n
  induction n with
  | zero =>
    intro V _ G hn ⟨B, con, _, _⟩
    have : IsEmpty V := by
      rcases Nat.card_eq_zero.1 hn with h | h
      exacts [h, absurd h (by simpa using ‹Finite V›)]
    exact sub V G (fun h => isEmptyElim (connected_iff.1 (con h)).1.some)
      (fun h => isEmptyElim (connected_iff.1 (con h)).1.some)
      (fun h => isEmptyElim (connected_iff.1 (con h)).1.some)
  | succ n ih =>
    intro V _ G hn ⟨B, con, dis, edge⟩
    classical
    by_cases big : ∃ o, ∃ a ∈ B o, ∃ b ∈ B o, a ≠ b
    · -- some branch set contains two vertices, so it contains an edge
      obtain ⟨o, a, ha, b, hb, nab⟩ := big
      have l := (connected_iff.1 (con o)).2 a ha b hb
      obtain ⟨x, hx, y, _, e, h1, h2⟩ := l.exit (A := {a}) rfl (Ne.symm nab)
      refine opening V G x y e (ih _ (contract G x y) ?_ (contract_minor e.ne con dis edge h1 h2))
      have := Nat.card_congr (Equiv.optionSubtypeNe y)
      rw [Finite.card_option] at this
      omega
    · push Not at big
      have ne := fun h => (connected_iff.1 (con h)).1
      refine sub V G (fun h => (ne h).some) (fun h k q => ?_) (fun h k e => ?_)
      · by_contra n
        exact Set.disjoint_left.1 (dis h k n) (ne h).some_mem (by
          change (ne h).some = (ne k).some at q
          rw [q]; exact (ne k).some_mem)
      · obtain ⟨a, ha, b, hb, e⟩ := edge h k e
        rwa [big h _ (ne h).some_mem a ha, big k _ (ne k).some_mem b hb]

lemma K33_degree (h : Fin 3 ⊕ Fin 3) : (K33.neighborSet h).ncard ≤ 3 := by
  rcases h with i | i
  · have : K33.neighborSet (.inl i) = Set.range Sum.inr := by ext (k | k) <;> simp
    rw [this, ← Set.image_univ, Set.ncard_image_of_injective _ Sum.inr_injective]; simp
  · have : K33.neighborSet (.inr i) = Set.range Sum.inl := by ext (k | k) <;> simp
    rw [this, ← Set.image_univ, Set.ncard_image_of_injective _ Sum.inl_injective]; simp

/-- comb.minors.lift.proof. (a) A minor whose vertices have at most three neighbours is present as
a subdivision. (b) A minor `K5` gives a subdivision of `K5` or of `K33`. -/
theorem lift [Finite V] :
    (∀ (W : Type v) [Finite W] (H : SimpleGraph W), (∀ h, (H.neighborSet h).ncard ≤ 3) →
      IsMinor H G → HasSubdiv H G) ∧
    (IsMinor K5 G → HasSubdiv K5 G ∨ HasSubdiv K33 G) := by
  constructor
  · intro W _ H deg m
    refine step1 (H := H) (fun V G => HasSubdiv H G) (fun V G f i h => hasSubdiv_of_hom f i h) ?_
      _ V G rfl m
    intro V _ G x y e S
    obtain ⟨b, L, S, hy⟩ := to_merged S
    exact step2 deg e S hy
  · intro m
    refine step1 (H := K5) (fun V G => HasSubdiv K5 G ∨ HasSubdiv K33 G)
      (fun V G f i h => Or.inl (hasSubdiv_of_hom f i h)) ?_ _ V G rfl m
    rintro V _ G x y e (S | S) <;> obtain ⟨b, L, S, hy⟩ := to_merged S
    · exact step3 e S hy
    · exact Or.inr (step2 K33_degree e S hy)

end Arche.Lessons.GraphMinors.Lift
