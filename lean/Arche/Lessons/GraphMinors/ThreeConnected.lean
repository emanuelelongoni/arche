import Arche.Lessons.GraphMinors.Shared

open SimpleGraph Relation
namespace Arche.Lessons.GraphMinors.ThreeConnected
universe u
variable {V : Type u} {G : SimpleGraph V} {x y : V}

/-- The component of `a` in `G` without `X`. -/
def comp (G : SimpleGraph V) (X : Set V) (a : V) : Set V := {v | Link G Xᶜ a v}

lemma comp_out {X : Set V} {a v : V} (ha : a ∉ X) (h : v ∈ comp G X a) : v ∉ X :=
  Link.mem (S := Xᶜ) h ha

lemma comp_adj {X : Set V} {a v w : V} (ha : a ∉ X) (h : v ∈ comp G X a) (e : G.Adj v w)
    (hw : w ∉ X) : w ∈ comp G X a := ReflTransGen.tail h ⟨e, comp_out ha h, hw⟩

lemma card_contract [Finite V] (y : V) : Nat.card {v // v ≠ y} + 1 = Nat.card V := by
  classical
  have := Nat.card_congr (Equiv.optionSubtypeNe y)
  rwa [Finite.card_option] at this

/-- If `T` does not contain the new vertex and does not separate `G`, it does not separate `G/xy`:
to contract an edge joins no less than before. -/
lemma link_contract {T : Set {v // v ≠ y}} (ne : x ≠ y) (hx : (⟨x, ne⟩ : {v // v ≠ y}) ∉ T)
    {a : {v // v ≠ y}} {b : V} (h : Link G (Subtype.val '' T)ᶜ a b) :
    ∀ hb : b ≠ y, Link (contract G x y) Tᶜ a ⟨b, hb⟩ := by
  classical
  -- a path passes to the contracted graph, where `y` becomes `x`
  have key : (b = y → Link (contract G x y) Tᶜ a ⟨x, ne⟩) ∧
      ∀ hb : b ≠ y, Link (contract G x y) Tᶜ a ⟨b, hb⟩ := by
    induction h with
    | refl => exact ⟨fun h => absurd h a.2, fun _ => .refl⟩
    | @tail c d _ s ih =>
      have mem : ∀ v (hv : v ≠ y), v ∈ (Subtype.val '' T)ᶜ → (⟨v, hv⟩ : {v // v ≠ y}) ∈ Tᶜ :=
        fun v hv h h' => h ⟨_, h', rfl⟩
      by_cases hc : c = y
      · subst hc
        refine ⟨fun h => ih.1 rfl, fun hd => ?_⟩
        by_cases q : d = x
        · subst q; exact ih.1 rfl
        · exact (ih.1 rfl).tail ⟨⟨fun e => q (congrArg Subtype.val e).symm,
            Or.inr (Or.inl ⟨rfl, s.1⟩)⟩, hx, mem d hd s.2.2⟩
      · have l := ih.2 hc
        refine ⟨?_, fun hd => ?_⟩
        · rintro rfl
          by_cases q : c = x
          · subst q; exact l
          · exact l.tail ⟨⟨fun e => q (congrArg Subtype.val e), Or.inr (Or.inr ⟨rfl, s.1⟩)⟩,
              mem c hc s.2.1, hx⟩
        · exact l.tail ⟨⟨fun e => s.1.ne (congrArg Subtype.val e), Or.inl s.1⟩,
            mem c hc s.2.1, mem d hd s.2.2⟩
  exact key.2

open Classical in
/-- Step 1. If `G/xy` is not 3-connected, there is a vertex `z` such that `{x, y, z}` separates `G`,
and each of `x, y, z` has a neighbour in every component of the rest. -/
lemma step1 [Finite V] (con : ThreeConnected G) (five : 5 ≤ Nat.card V) (e : G.Adj x y)
    (bad : ¬ ThreeConnected (contract G x y)) :
    ∃ z, z ≠ x ∧ z ≠ y ∧ Separates G {x, y, z} ∧ ∀ a ∉ ({x, y, z} : Set V),
      ∀ p ∈ ({x, y, z} : Set V), ∃ c ∈ comp G {x, y, z} a, G.Adj p c := by
  have size := card_contract y
  have : ∃ T : Finset {v // v ≠ y}, T.card ≤ 2 ∧ Separates (contract G x y) T := by
    by_contra h
    push Not at h
    exact bad ⟨by omega, h⟩
  obtain ⟨T, small, sep⟩ := this
  -- the new vertex belongs to `T`
  have hx : (⟨x, e.ne⟩ : {v // v ≠ y}) ∈ T := by
    by_contra hx
    refine not_separates.2 (fun a ha b hb => ?_) sep
    refine link_contract e.ne (by simpa using hx) (b := b.1) ?_ b.2
    have := not_separates.1 (con.2 (T.map ⟨Subtype.val, Subtype.val_injective⟩) (by simpa))
    simp only [Finset.coe_map, Function.Embedding.coeFn_mk] at this
    exact this a (fun ⟨c, hc, q⟩ => ha (Subtype.ext q ▸ hc)) b
      (fun ⟨c, hc, q⟩ => hb (Subtype.ext q ▸ hc))
  -- so `x`, `y` and the other elements of `T` separate `G`
  let X : Finset V := insert y (T.map ⟨Subtype.val, Subtype.val_injective⟩)
  have memX : ∀ v (hv : v ≠ y), v ∈ X ↔ (⟨v, hv⟩ : {v // v ≠ y}) ∈ T := by
    intro v hv; simp [X, hv]
  have sepX : Separates G X := by
    by_contra h
    rw [not_separates] at h
    refine not_separates.2 (fun a ha b hb => ?_) sep
    have l := h a.1 (by simpa [memX _ a.2] using ha) b.1 (by simpa [memX _ b.2] using hb)
    have key : ∀ d, Link G (X : Set V)ᶜ a.1 d → ∀ hd : d ≠ y,
        Link (contract G x y) (T : Set _)ᶜ a ⟨d, hd⟩ := by
      intro d l
      induction l with
      | refl => exact fun _ => .refl
      | @tail c d _ s ih =>
        intro hd
        have hc : c ≠ y := fun h => s.2.1 (by simp [X, h])
        exact (ih hc).tail ⟨⟨fun e => s.1.ne (congrArg Subtype.val e), Or.inl s.1⟩,
          fun h => s.2.1 (by simpa [memX _ hc] using h),
          fun h => s.2.2 (by simpa [memX _ hd] using h)⟩
    exact key _ l b.2
  -- there is another element `z`
  have : ∃ z, z ≠ x ∧ z ≠ y ∧ (X : Set V) = {x, y, z} := by
    by_cases h : ∃ t ∈ T, t ≠ ⟨x, e.ne⟩
    · obtain ⟨t, ht, nt⟩ := h
      have q : T = {⟨x, e.ne⟩, t} := by
        symm
        apply Finset.eq_of_subset_of_card_le
        · intro v hv
          simp only [Finset.mem_insert, Finset.mem_singleton] at hv
          rcases hv with rfl | rfl
          exacts [hx, ht]
        · rwa [Finset.card_pair nt.symm]
      refine ⟨t, fun h => nt (Subtype.ext h), t.2, ?_⟩
      ext v
      simp only [X, q, Finset.coe_insert, Finset.coe_map, Function.Embedding.coeFn_mk,
        Set.mem_insert_iff, Set.mem_image, Finset.coe_singleton, Set.mem_singleton_iff]
      constructor
      · rintro (rfl | ⟨w, rfl | rfl, rfl⟩) <;> simp
      · rintro (rfl | rfl | rfl)
        exacts [Or.inr ⟨_, Or.inl rfl, rfl⟩, Or.inl rfl, Or.inr ⟨t, Or.inr rfl, rfl⟩]
    · push Not at h
      exfalso
      refine con.2 X ?_ sepX
      have : T ⊆ {⟨x, e.ne⟩} := fun t ht => by simp [h t ht]
      have := Finset.card_le_card this
      have := Finset.card_insert_le y (T.map ⟨Subtype.val, Subtype.val_injective⟩)
      simp only [Finset.card_map, Finset.card_singleton] at *
      change (insert y _ : Finset V).card ≤ 2
      omega
  obtain ⟨z, zx, zy, hX⟩ := this
  rw [hX] at sepX
  refine ⟨z, zx, zy, sepX, fun a ha p hp => ?_⟩
  -- a vertex outside of the component of `a`
  obtain ⟨b, hb, nb⟩ : ∃ b ∉ ({x, y, z} : Set V), b ∉ comp G {x, y, z} a := by
    by_contra h
    push Not at h
    exact not_separates.2 (fun c hc d hd => (h c hc).symm.trans (h d hd)) sepX
  -- if `p` had no neighbour there, the other two would separate `a` from the rest
  let Y : Finset V := ({x, y, z} : Finset V).erase p
  have hY : ∀ v, v ∈ Y ↔ v ≠ p ∧ v ∈ ({x, y, z} : Set V) := by simp [Y]
  have cY : Y.card ≤ 2 := by
    have : Y.card + 1 = ({x, y, z} : Finset V).card := Finset.card_erase_add_one (by simpa using hp)
    have := Finset.card_le_three (a := x) (b := y) (c := z)
    omega
  have l := not_separates.1 (con.2 Y cY) a (fun h => ha ((hY a).1 h).2) b
    (fun h => hb ((hY b).1 h).2)
  obtain ⟨c, hc, d, hd, cd, _, dY⟩ := l.exit (A := comp G {x, y, z} a) .refl nb
  have dX : d ∈ ({x, y, z} : Set V) := by
    by_contra h; exact hd (comp_adj ha hc cd h)
  have : d = p := by
    by_contra h; exact dY ((hY d).2 ⟨h, dX⟩)
  exact ⟨c, hc, this ▸ cd.symm⟩

/-- Step 2: the theorem of Tutte, by a smallest component. -/
theorem tutte [Finite V] (con : ThreeConnected G) (five : 5 ≤ Nat.card V) :
    ∃ x y, G.Adj x y ∧ ThreeConnected (contract G x y) := by
  by_contra bad
  push Not at bad
  -- all numbers of vertices of the components in question
  let P : ℕ → Prop := fun n => ∃ x y z a, G.Adj x y ∧ z ≠ x ∧ z ≠ y ∧ Separates G {x, y, z} ∧
    (∀ a ∉ ({x, y, z} : Set V), ∀ p ∈ ({x, y, z} : Set V), ∃ c ∈ comp G {x, y, z} a, G.Adj p c) ∧
    a ∉ ({x, y, z} : Set V) ∧ (comp G {x, y, z} a).ncard = n
  have some : ∃ n, P n := by
    obtain ⟨x, y, e⟩ : ∃ x y, G.Adj x y := by
      have : 1 < Nat.card V := by omega
      obtain ⟨a, b, ne⟩ := (Finite.one_lt_card_iff_nontrivial.1 this).exists_pair_ne
      have l := not_separates.1 (con.2 ∅ (by simp)) a (by simp) b (by simp)
      obtain ⟨u, _, v, _, e, _⟩ := l.exit (A := {a}) rfl ne.symm
      exact ⟨u, v, e⟩
    obtain ⟨z, zx, zy, sep, h⟩ := step1 con five e (bad x y e)
    obtain ⟨a, ha⟩ : ∃ a, a ∉ ({x, y, z} : Set V) := by
      by_contra q; push Not at q
      exact not_separates.2 (fun a ha => absurd (q a) ha) sep
    exact ⟨_, x, y, z, a, e, zx, zy, sep, h, ha, rfl⟩
  classical
  obtain ⟨x, y, z, a, e, zx, zy, sep, nb, ha, size⟩ := Nat.find_spec some
  have least := fun m => Nat.find_min (H := some) (m := m)
  set C := comp G {x, y, z} a with hC
  -- `z` has a neighbour `v` in `C`
  obtain ⟨v, hv, zv⟩ := nb a ha z (by simp)
  have vX : v ∉ ({x, y, z} : Set V) := comp_out ha hv
  obtain ⟨w, wz, wv, sep', nb'⟩ := step1 con five zv (bad z v zv)
  -- a component without `x` and `y`
  obtain ⟨d, hd, dx, dy⟩ : ∃ d ∉ ({z, v, w} : Set V), x ∉ comp G {z, v, w} d ∧
      y ∉ comp G {z, v, w} d := by
    have hx : x ∉ ({z, v, w} : Set V) ∨ x = w := by
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at vX ⊢
      by_cases q : x = w
      · exact Or.inr q
      · exact Or.inl ⟨zx.symm, fun h => vX.1 h.symm, q⟩
    have hy : y ∉ ({z, v, w} : Set V) ∨ y = w := by
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at vX ⊢
      by_cases q : y = w
      · exact Or.inr q
      · exact Or.inl ⟨zy.symm, fun h => vX.2.1 h.symm, q⟩
    have wout : ∀ d ∉ ({z, v, w} : Set V), w ∉ comp G {z, v, w} d :=
      fun d hd h => comp_out hd h (by simp)
    -- otherwise all vertices are joined to the component with `x` and `y`
    have other : ∀ r ∉ ({z, v, w} : Set V), ∃ d ∉ ({z, v, w} : Set V), r ∉ comp G {z, v, w} d := by
      intro r _
      by_contra h
      push Not at h
      exact not_separates.2 (fun c hc d hd => (h c hc).trans (h d hd).symm) sep'
    rcases hx with hx | rfl
    · obtain ⟨d, hd, h⟩ := other x hx
      refine ⟨d, hd, h, fun h' => ?_⟩
      rcases hy with hy | rfl
      · exact h (comp_adj hd h' e.symm hx)
      · exact wout d hd h'
    · have hy : y ∉ ({z, v, x} : Set V) := hy.resolve_right e.ne.symm
      obtain ⟨d, hd, h⟩ := other y hy
      exact ⟨d, hd, wout d hd, h⟩
  -- `v` has a neighbour `u` in it, and `u` is in `C`
  obtain ⟨u, hu, vu⟩ := nb' d hd v (by simp)
  have out : ∀ t ∈ comp G {z, v, w} d, t ∉ ({x, y, z} : Set V) := by
    rintro t ht (rfl | rfl | rfl)
    exacts [dx ht, dy ht, comp_out hd ht (by simp)]
  have uC : u ∈ C := comp_adj ha hv vu (out u hu)
  -- the whole component lies in `C`
  have sub : comp G {z, v, w} d ⊆ C := by
    intro t ht
    have l : Link G ({z, v, w} : Set V)ᶜ u t := (Link.symm hu).trans ht
    have key : t ∈ C ∧ t ∈ comp G {z, v, w} d := by
      clear ht
      induction l with
      | refl => exact ⟨uC, hu⟩
      | tail _ s ih =>
        have := comp_adj hd ih.2 s.1 s.2.2
        exact ⟨comp_adj ha ih.1 s.1 (out _ this), this⟩
    exact key.1
  have vD : v ∉ comp G {z, v, w} d := fun h => comp_out hd h (by simp)
  have less : (comp G {z, v, w} d).ncard < C.ncard :=
    Set.ncard_lt_ncard ⟨sub, fun h => vD (h hv)⟩ (Set.toFinite _)
  exact least _ (size ▸ less) ⟨z, v, w, d, zv, wz, wv, sep', nb', hd, rfl⟩

/-- A graph with four vertices is 3-connected exactly if any two of them are neighbours. -/
theorem four [Finite V] (h : Nat.card V = 4) : ThreeConnected G ↔ G = ⊤ := by
  classical
  constructor
  · intro con
    ext a b
    refine ⟨fun e => e.ne, fun ne => ?_⟩
    have := Fintype.ofFinite V
    -- the other two vertices do not separate `a` from `b`
    let X : Finset V := Finset.univ \ {a, b}
    have c : X.card ≤ 2 := by
      rw [Finset.card_sdiff_of_subset (by simp), Finset.card_univ, ← Nat.card_eq_fintype_card, h,
        Finset.card_pair ne]
    have hX : ∀ v, v ∈ (X : Set V)ᶜ ↔ v = a ∨ v = b := by
      intro v; simp [X]; tauto
    have l := not_separates.1 (con.2 X c) a ((hX a).2 (Or.inl rfl)) b ((hX b).2 (Or.inr rfl))
    obtain ⟨u, rfl, v, hv, e, _, vX⟩ := l.exit (A := {a}) rfl (Ne.symm ne)
    rcases (hX v).1 vX with rfl | rfl
    exacts [absurd rfl hv, e]
  · rintro rfl
    refine ⟨h.ge, fun X _ => not_separates.2 fun a ha b hb => ?_⟩
    by_cases q : a = b
    · subst q; exact .refl
    · exact .single ⟨q, ha, hb⟩

/-- A graph is contracted, one edge after another, and all graphs on the way are 3-connected. -/
inductive Contracts : ∀ {V : Type u}, SimpleGraph V → ∀ {V' : Type u}, SimpleGraph V' → Prop
  | refl {V : Type u} (G : SimpleGraph V) : ThreeConnected G → Contracts G G
  | step {V V' : Type u} (G : SimpleGraph V) (x y : V) (G' : SimpleGraph V') : ThreeConnected G →
      G.Adj x y → Contracts (contract G x y) G' → Contracts G G'

/-- comb.minors.three-connected.proof: the characterisation for four vertices, Tutte's theorem, and
the contraction of every 3-connected graph to the complete graph with four vertices. -/
theorem threeConnected [Finite V] :
    (Nat.card V = 4 → (ThreeConnected G ↔ G = ⊤)) ∧
    (ThreeConnected G → 5 ≤ Nat.card V → ∃ x y, G.Adj x y ∧ ThreeConnected (contract G x y)) ∧
    (ThreeConnected G → ∃ (V' : Type u) (G' : SimpleGraph V'), Contracts G G' ∧
      Nat.card V' = 4 ∧ G' = ⊤) := by
  refine ⟨four, tutte, fun con => ?_⟩
  have key : ∀ n, ∀ (V : Type u) [Finite V] (G : SimpleGraph V), Nat.card V = n + 4 →
      ThreeConnected G → ∃ (V' : Type u) (G' : SimpleGraph V'), Contracts G G' ∧
        Nat.card V' = 4 ∧ G' = ⊤ := by
    intro n
    induction n with
    | zero => exact fun V _ G h con => ⟨V, G, .refl G con, by omega, (four (by omega)).1 con⟩
    | succ n ih =>
      intro V _ G h con
      obtain ⟨x, y, e, con'⟩ := tutte con (by omega)
      have := card_contract y
      obtain ⟨V', G', c, r⟩ := ih _ (contract G x y) (by omega) con'
      exact ⟨V', G', .step G x y G' con e c, r⟩
  have := con.1
  exact key (Nat.card V - 4) V G (by omega) con

end Arche.Lessons.GraphMinors.ThreeConnected
