import Arche.Lessons.GraphMinors.Defs

/-! Auxiliary lemmas on connected sets and on subdivisions. -/

open SimpleGraph Relation
namespace Arche.Lessons.GraphMinors
universe u v w
variable {V : Type u} {W : Type v} {V' : Type w} {G : SimpleGraph V} {H : SimpleGraph W}

/-! ### Paths inside a set of vertices -/

def Step (G : SimpleGraph V) (S : Set V) (a b : V) : Prop := G.Adj a b ∧ a ∈ S ∧ b ∈ S

/-- `a` and `b` are joined by a path inside `S`. -/
def Link (G : SimpleGraph V) (S : Set V) : V → V → Prop := ReflTransGen (Step G S)

lemma Link.symm {S : Set V} {a b : V} (h : Link G S a b) : Link G S b a := by
  induction h with
  | refl => exact .refl
  | tail _ s ih => exact .head ⟨s.1.symm, s.2.2, s.2.1⟩ ih

lemma Link.mono {G' : SimpleGraph V} {S T : Set V} {a b : V} (h : Link G S a b)
    (hG : ∀ a ∈ S, ∀ b ∈ S, G.Adj a b → G'.Adj a b) (hS : S ⊆ T) : Link G' T a b :=
  h.lift id fun _ _ h => ⟨hG _ h.2.1 _ h.2.2 h.1, hS h.2.1, hS h.2.2⟩

lemma Link.mem {S : Set V} {a b : V} (h : Link G S a b) (ha : a ∈ S) : b ∈ S := by
  induction h with
  | refl => exact ha
  | tail _ s _ => exact s.2.2

lemma link_iff {S : Set V} {a b : V} (ha : a ∈ S) (hb : b ∈ S) :
    Link G S a b ↔ (G.induce S).Reachable ⟨a, ha⟩ ⟨b, hb⟩ := by
  constructor
  · intro h
    have key : ∀ b, Link G S a b → ∀ hb, (G.induce S).Reachable ⟨a, ha⟩ ⟨b, hb⟩ := by
      intro b h
      induction h with
      | refl => exact fun _ => Reachable.refl _
      | @tail c d _ s ih =>
        exact fun hd => (ih s.2.1).trans (Adj.reachable (by simpa using s.1))
    exact key b h hb
  · intro h
    rw [reachable_iff_reflTransGen] at h
    exact h.lift Subtype.val fun u v e => ⟨by simpa using e, u.2, v.2⟩

lemma connected_iff {S : Set V} : (G.induce S).Connected ↔
    S.Nonempty ∧ ∀ a ∈ S, ∀ b ∈ S, Link G S a b := by
  rw [SimpleGraph.connected_iff]
  constructor
  · rintro ⟨h, ⟨x⟩⟩
    exact ⟨⟨x, x.2⟩, fun a ha b hb => (link_iff ha hb).2 (h _ _)⟩
  · rintro ⟨⟨x, hx⟩, h⟩
    exact ⟨fun a b => (link_iff a.2 b.2).1 (h _ a.2 _ b.2), ⟨⟨x, hx⟩⟩⟩

lemma not_separates {X : Set V} : ¬ Separates G X ↔
    ∀ a ∉ X, ∀ b ∉ X, Link G Xᶜ a b := by
  rw [Separates, not_not]
  exact ⟨fun h a ha b hb => (link_iff (S := Xᶜ) ha hb).2 (h _ _),
    fun h a b => (link_iff a.2 b.2).1 (h _ a.2 _ b.2)⟩

/-- On the way out of a set there is an edge that leaves it. -/
lemma Link.exit {S A : Set V} {a b : V} (h : Link G S a b) (ha : a ∈ A) (hb : b ∉ A) :
    ∃ u ∈ A, ∃ v ∉ A, G.Adj u v ∧ u ∈ S ∧ v ∈ S := by
  induction h using ReflTransGen.head_induction_on with
  | refl => exact absurd ha hb
  | @head a c s _ ih =>
    by_cases hc : c ∈ A
    · exact ih hc
    · exact ⟨a, ha, c, hc, s⟩

/-- A list without repetition that runs through `S` from `a` to `b`. -/
lemma Link.path {S : Set V} {a b : V} (h : Link G S a b) (hb : b ∈ S) :
    ∃ R : List V, R.Nodup ∧ (∀ v ∈ R, v ∈ S) ∧
      ∀ x y, G.Adj x a → G.Adj b y → (x :: (R ++ [y])).IsChain G.Adj := by
  induction h using ReflTransGen.head_induction_on with
  | refl => exact ⟨[b], by simp, by simpa using hb, fun x y h k => by simp [h, k]⟩
  | @head a c s _ ih =>
    obtain ⟨R, nd, inS, ch⟩ := ih
    by_cases ha : a ∈ R
    · obtain ⟨A, B, rfl⟩ := List.append_of_mem ha
      refine ⟨a :: B, (List.nodup_append.1 nd).2.1, fun v hv => inS v (by simp at hv ⊢; tauto),
        fun x y hx hy => ?_⟩
      have := ch a y s.1 hy
      have := (List.isChain_cons_split (l₁ := A) (c := a) (l₂ := B ++ [y])).1 (by simpa using this)
      simpa [hx] using this.2
    · refine ⟨a :: R, by simp [ha, nd], fun v hv => ?_, fun x y hx hy => ?_⟩
      · rcases List.mem_cons.1 hv with rfl | hv
        · exact s.2.1
        · exact inS v hv
      · have := ch a y s.1 hy
        simpa [hx] using this

lemma chain_link {S : Set V} : ∀ {l : List V} {a : V}, (a :: l).IsChain G.Adj →
    (∀ v ∈ a :: l, v ∈ S) → ∀ v ∈ a :: l, Link G S a v
  | [], a, _, _, v, hv => by simp at hv; subst hv; exact .refl
  | c :: l, a, ch, inS, v, hv => by
    rcases List.mem_cons.1 hv with rfl | hv
    · exact .refl
    · rw [List.isChain_cons_cons] at ch
      exact .head ⟨ch.1, inS _ (by simp), inS _ (by simp)⟩
        (chain_link ch.2 (fun v hv => inS v (by simp at hv ⊢; tauto)) v hv)

lemma chain_last : ∀ {l : List V} {a z : V}, (a :: (l ++ [z])).IsChain G.Adj →
    ∃ v ∈ a :: l, G.Adj v z
  | [], a, z, h => ⟨a, by simp, by simpa using h⟩
  | c :: l, a, z, h => by
    obtain ⟨v, hv, e⟩ := chain_last (List.isChain_cons_cons.1 h).2
    exact ⟨v, by simp at hv ⊢; tauto, e⟩

/-! ### Subdivisions -/

lemma sym_ne {h k h' k' : W} : s(h, k) ≠ s(h', k') ↔ ¬ (h = h' ∧ k = k') ∧ ¬ (h = k' ∧ k = h') := by
  simp

lemma full_rev {b : W → V} {L : W → W → List V} {h k : W} (e : L k h = (L h k).reverse) :
    full b L k h = (full b L h k).reverse := by simp [full, e]

lemma chain_rev {b : W → V} {L : W → W → List V} {h k : W} (e : L k h = (L h k).reverse)
    (c : (full b L h k).IsChain G.Adj) : (full b L k h).IsChain G.Adj := by
  rw [full_rev e, List.isChain_reverse]
  exact c.imp fun _ _ h => h.symm

/-- The path of one edge is replaced by another one. -/
lemma IsSubdiv.modify {G' : SimpleGraph V} {b : W → V} {L : W → W → List V}
    (S : IsSubdiv H G b L) {h k : W} (e : H.Adj h k) (M : List V) (nd : M.Nodup)
    (inn : ∀ j, b j ∉ M)
    (dis : ∀ h' k', H.Adj h' k' → s(h, k) ≠ s(h', k') → M.Disjoint (L h' k'))
    (c : (b h :: (M ++ [b k])).IsChain G'.Adj)
    (oth : ∀ h' k', H.Adj h' k' → s(h, k) ≠ s(h', k') → (full b L h' k').IsChain G'.Adj) :
    ∃ L', IsSubdiv H G' b L' ∧ L' h k = M ∧
      ∀ h' k', s(h, k) ≠ s(h', k') → L' h' k' = L h' k' := by
  classical
  let L' : W → W → List V := fun i j =>
    if i = h ∧ j = k then M else if i = k ∧ j = h then M.reverse else L i j
  have ne := e.ne
  have l1 : L' h k = M := by simp [L']
  have l2 : L' k h = M.reverse := by simp [L', ne.symm]
  have l3 : ∀ h' k', s(h, k) ≠ s(h', k') → L' h' k' = L h' k' := by
    intro h' k' d
    rw [sym_ne] at d
    simp only [L']
    rw [ite_eq_right (by tauto), ite_eq_right (by tauto)]
  have cs : ∀ h' k', (h' = h ∧ k' = k) ∨ (h' = k ∧ k' = h) ∨ s(h, k) ≠ s(h', k') := by
    intro h' k'; rw [sym_ne]; tauto
  refine ⟨L', ⟨S.inj, ?_, ?_, ?_, ?_, ?_⟩, l1, l3⟩
  · intro i j hij
    rcases cs i j with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | d
    · rw [l1, l2]
    · rw [l1, l2, List.reverse_reverse]
    · rw [l3 _ _ d, l3 _ _ (by rwa [Sym2.eq_swap (a := j)]), S.symm _ _ hij]
  · intro i j hij
    have c1 : (full b L' h k).IsChain G'.Adj := by simpa [full, l1] using c
    rcases cs i j with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | d
    · exact c1
    · exact chain_rev (by rw [l1, l2]) c1
    · rw [full, l3 _ _ d]; exact oth _ _ hij d
  · intro i j hij
    rcases cs i j with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | d
    · rwa [l1]
    · rwa [l2, List.nodup_reverse]
    · rw [l3 _ _ d]; exact S.nodup _ _ hij
  · intro i j hij q
    rcases cs i j with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | d
    · rw [l1]; exact inn q
    · rw [l2, List.mem_reverse]; exact inn q
    · rw [l3 _ _ d]; exact S.inner _ _ hij q
  · intro i j i' j' h1 h2 d v hv hv'
    have mm : ∀ i j, s(h, k) = s(i, j) → v ∈ L' i j → v ∈ M := by
      intro i j q hv
      rcases cs i j with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | d
      · rwa [l1] at hv
      · rwa [l2, List.mem_reverse] at hv
      · exact absurd q d
    by_cases q : s(h, k) = s(i, j)
    · have q' : s(h, k) ≠ s(i', j') := fun q' => d (q.symm.trans q')
      rw [l3 _ _ q'] at hv'
      exact dis _ _ h2 q' (mm _ _ q hv) hv'
    · rw [l3 _ _ q] at hv
      by_cases q' : s(h, k) = s(i', j')
      · exact dis _ _ h1 q (mm _ _ q' hv') hv
      · rw [l3 _ _ q'] at hv'
        exact S.disj _ _ _ _ h1 h2 d hv hv'

/-- Subdivisions are carried along by injective maps that respect the edges. -/
lemma IsSubdiv.map {G' : SimpleGraph V'} {b : W → V} {L : W → W → List V}
    (S : IsSubdiv H G b L) (f : V → V') (inj : Function.Injective f)
    (hom : ∀ a b, G.Adj a b → G'.Adj (f a) (f b)) :
    IsSubdiv H G' (f ∘ b) (fun h k => (L h k).map f) := by
  refine ⟨inj.comp S.inj, ?_, ?_, ?_, ?_, ?_⟩
  · intro h k e; simp [S.symm h k e]
  · intro h k e
    have := List.isChain_map_of_isChain f hom (S.chain h k e)
    simpa [full] using this
  · intro h k e; exact (S.nodup h k e).map inj
  · intro h k e j; simpa [inj.eq_iff] using S.inner h k e j
  · intro h k h' k' e e' d v hv hv'
    obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hv
    obtain ⟨a', ha', q⟩ := List.mem_map.1 hv'
    rw [inj q] at ha'
    exact S.disj _ _ _ _ e e' d ha ha'

lemma HasSubdiv.map {G' : SimpleGraph V'} (S : HasSubdiv H G) (f : V → V')
    (inj : Function.Injective f) (hom : ∀ a b, G.Adj a b → G'.Adj (f a) (f b)) :
    HasSubdiv H G' := by
  obtain ⟨b, L, S⟩ := S
  exact ⟨_, _, S.map f inj hom⟩

/-- A copy of `H` as a subgraph is a subdivision whose paths are edges. -/
lemma hasSubdiv_of_hom (f : W → V) (inj : Function.Injective f)
    (hom : ∀ a b, H.Adj a b → G.Adj (f a) (f b)) : HasSubdiv H G :=
  ⟨f, fun _ _ => [], inj, by simp, by simpa [full] using hom, by simp, by simp, by simp⟩

/-- The first vertex after `b h` on the path to `b k`. -/
def first (b : W → V) (L : W → W → List V) (h k : W) : V := (L h k ++ [b k]).head (by simp)

lemma full_first (b : W → V) (L : W → W → List V) (h k : W) :
    full b L h k = b h :: first b L h k :: (L h k ++ [b k]).tail := by
  simp only [full, first, List.cons_head_tail]

/-- The paths that begin at one branch vertex begin with different edges. -/
lemma IsSubdiv.first_inj {b : W → V} {L : W → W → List V} (S : IsSubdiv H G b L) {h k k' : W}
    (e : H.Adj h k) (e' : H.Adj h k') (q : first b L h k = first b L h k') : k = k' := by
  by_contra ne
  have d : s(h, k) ≠ s(h, k') := by simp [ne]; intro h1 h2; exact ne (h2.trans h1)
  have dd := S.disj _ _ _ _ e e' d
  have i1 := S.inner _ _ e k'
  have i2 := S.inner _ _ e' k
  unfold first at q
  rcases h1 : L h k with _ | ⟨a, A⟩ <;> rcases h2 : L h k' with _ | ⟨a', A'⟩ <;>
    simp only [h1, h2, List.nil_append, List.cons_append, List.head_cons] at q dd i1 i2
  · exact ne (S.inj q)
  · exact i2 (by simp [q])
  · exact i1 (by simp [q])
  · exact dd (a := a) (by simp) (by simp [q])

lemma IsSubdiv.first_adj {b : W → V} {L : W → W → List V} (S : IsSubdiv H G b L) {h k : W}
    (e : H.Adj h k) : G.Adj (b h) (first b L h k) := by
  have := S.chain h k e
  rw [full_first, List.isChain_cons_cons] at this
  exact this.1

/-- A branch vertex has at least as many neighbours as the vertex that it represents. -/
lemma IsSubdiv.degree [Finite V] {b : W → V} {L : W → W → List V} (S : IsSubdiv H G b L) (h : W) :
    (H.neighborSet h).ncard ≤ (G.neighborSet (b h)).ncard :=
  Set.ncard_le_ncard_of_injOn (first b L h) (fun _ e => S.first_adj e)
    (fun _ e _ e' q => S.first_inj e e' q) (Set.toFinite _)

/-- The branch vertices of a subdivision of `K5` have at least four neighbours. -/
lemma IsSubdiv.four [Finite V] {b : Fin 5 → V} {L : Fin 5 → Fin 5 → List V}
    (S : IsSubdiv K5 G b L) (h : Fin 5) : 4 ≤ (G.neighborSet (b h)).ncard := by
  have e : K5.neighborSet h = {h}ᶜ := by ext k; simp [eq_comm]
  have := S.degree h
  rw [e, Set.ncard_compl] at this
  simpa using this

/-- The last part of the atom comb.minors.minor: a subdivision gives a minor. -/
theorem HasSubdiv.isMinor (S : HasSubdiv H G) : IsMinor H G := by
  obtain ⟨b, L, S⟩ := S
  -- choose one end of each edge
  let o : W → W → Prop := WellOrderingRel
  have o1 : ∀ h k, o h k → ¬ o k h := fun h k h1 h2 => asymm h1 h2
  have o2 : ∀ h k, h ≠ k → o h k ∨ o k h := fun h k ne => by
    rcases trichotomous_of (WellOrderingRel (α := W)) h k with h | h | h
    exacts [Or.inl h, absurd h ne, Or.inr h]
  let B : W → Set V := fun h => {v | v = b h ∨ ∃ k, H.Adj h k ∧ o h k ∧ v ∈ L h k}
  have sub : ∀ h k, H.Adj h k → o h k → ∀ v ∈ b h :: L h k, v ∈ B h := by
    intro h k e q v hv
    rcases List.mem_cons.1 hv with rfl | hv
    · exact Or.inl rfl
    · exact Or.inr ⟨k, e, q, hv⟩
  have edge : ∀ h k, H.Adj h k → o h k → ∃ a ∈ B h, ∃ c ∈ B k, G.Adj a c := by
    intro h k e q
    obtain ⟨v, hv, a⟩ := chain_last (S.chain h k e)
    exact ⟨v, sub h k e q v hv, b k, Or.inl rfl, a⟩
  refine ⟨B, fun h => connected_iff.2 ⟨⟨b h, Or.inl rfl⟩, ?_⟩, ?_, ?_⟩
  · have base : ∀ v ∈ B h, Link G (B h) (b h) v := by
      rintro v (rfl | ⟨k, e, q, hv⟩)
      · exact .refl
      · have c := S.chain h k e
        rw [full, ← List.cons_append] at c
        exact chain_link c.left_of_append (sub h k e q) v (List.mem_cons_of_mem _ hv)
    exact fun x hx y hy => (base x hx).symm.trans (base y hy)
  · intro h k ne
    rw [Set.disjoint_left]
    rintro v (rfl | ⟨k1, e1, q1, h1⟩) (h2 | ⟨k2, e2, q2, h2⟩)
    · exact ne (S.inj h2)
    · exact S.inner _ _ e2 _ h2
    · subst h2; exact S.inner _ _ e1 _ h1
    · refine S.disj _ _ _ _ e1 e2 ?_ h1 h2
      rw [sym_ne]
      refine ⟨fun h => ne h.1, ?_⟩
      rintro ⟨rfl, rfl⟩
      exact o1 _ _ q1 q2
  · intro h k e
    rcases o2 h k e.ne with q | q
    · exact edge h k e q
    · obtain ⟨a, ha, c, hc, e⟩ := edge k h e.symm q
      exact ⟨c, hc, a, ha, e.symm⟩

end Arche.Lessons.GraphMinors
