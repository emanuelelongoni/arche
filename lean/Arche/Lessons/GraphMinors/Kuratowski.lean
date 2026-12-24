import Arche.Lessons.GraphMinors.SmallCuts
import Arche.Lessons.GraphMinors.Lift

open SimpleGraph Relation
namespace Arche.Lessons.GraphMinors.Kuratowski
open Faces Obstacles SmallCuts
universe u v
variable {V : Type u} {W : Type v} {G : SimpleGraph V} {K : SimpleGraph W}

/-! ### Step 4: all neighbours lie on a cycle -/

/-- A minor of `G/xy` is a minor of `G`: the new vertex is replaced by `x` and `y`. -/
lemma minor_of_contract {x y : V} (e : G.Adj x y) (m : IsMinor K (contract G x y)) :
    IsMinor K G := by
  obtain ⟨B, con, dis, edge⟩ := m
  let π := Lift.proj e.ne
  have pv : ∀ v : {v // v ≠ y}, π v.1 = v := fun v => by simp [π, Lift.proj, v.2]
  have py : π y = ⟨x, e.ne⟩ := by simp [π, Lift.proj]
  have px : π x = ⟨x, e.ne⟩ := pv ⟨x, e.ne⟩
  -- an edge of `G/xy` comes from an edge of `G`
  have lift : ∀ p q, (contract G x y).Adj p q → ∃ a b, G.Adj a b ∧ π a = p ∧ π b = q := by
    rintro p q ⟨_, h | ⟨h, k⟩ | ⟨h, k⟩⟩
    · exact ⟨p, q, h, pv p, pv q⟩
    · exact ⟨y, q, k, by rw [py]; exact Subtype.ext h.symm, pv q⟩
    · exact ⟨p, y, k, pv p, by rw [py]; exact Subtype.ext h.symm⟩
  -- vertices with the same image are joined
  have fibre : ∀ S : Set {v // v ≠ y}, ∀ a b, π a = π b → π a ∈ S → Link G (π ⁻¹' S) a b := by
    intro S a b h ha
    have hb : π b ∈ S := h ▸ ha
    by_cases h1 : a = y <;> by_cases h2 : b = y
    · rw [h1, h2]; exact .refl
    · have : b = x := by
        rw [h1, py] at h; rw [show π b = ⟨b, h2⟩ from pv ⟨b, h2⟩] at h
        exact (congrArg Subtype.val h).symm
      subst this; subst h1; exact .single ⟨e.symm, ha, hb⟩
    · have : a = x := by
        rw [h2, py] at h; rw [show π a = ⟨a, h1⟩ from pv ⟨a, h1⟩] at h
        exact congrArg Subtype.val h
      subst this; subst h2; exact .single ⟨e, ha, hb⟩
    · have : a = b := by
        rw [show π a = ⟨a, h1⟩ from pv ⟨a, h1⟩, show π b = ⟨b, h2⟩ from pv ⟨b, h2⟩] at h
        exact congrArg Subtype.val h
      rw [this]; exact .refl
  refine ⟨fun h => π ⁻¹' B h, fun h => connected_iff.2 ⟨?_, ?_⟩, ?_, ?_⟩
  · obtain ⟨v, hv⟩ := (connected_iff.1 (con h)).1
    exact ⟨v.1, by change π v.1 ∈ B h; rwa [pv]⟩
  · intro a ha b hb
    have key : ∀ q, Link (contract G x y) (B h) (π a) q → ∀ b, π b = q →
        Link G (π ⁻¹' B h) a b := by
      intro q l
      induction l with
      | refl => exact fun b hb => fibre _ a b hb.symm ha
      | @tail p q _ s ih =>
        intro b hb
        obtain ⟨c, d, cd, rfl, rfl⟩ := lift p q s.1
        exact ((ih c rfl).tail ⟨cd, s.2.1, s.2.2⟩).trans (fibre _ d b hb.symm s.2.2)
    exact key _ ((connected_iff.1 (con h)).2 _ ha _ hb) b rfl
  · exact fun h k n => (dis h k n).preimage π
  · intro h k hk
    obtain ⟨p, hp, q, hq, pq⟩ := edge h k hk
    obtain ⟨a, b, ab, rfl, rfl⟩ := lift p q pq
    exact ⟨a, hp, b, hq, ab⟩

/-- A contraction creates no new obstacle. -/
lemma free_contract [Finite V] (free : Free G) {x y : V} (e : G.Adj x y) :
    Free (contract G x y) := by
  constructor
  · intro s
    exact (Lift.lift.{u, 0}.2 (minor_of_contract e s.isMinor)).elim free.1 free.2
  · intro s
    exact free.2 (Lift.lift.{u, 0}.1 _ K33 Lift.K33_degree (minor_of_contract e s.isMinor))

/-- Step 4. There are an edge `xy` and a flat rotation of `G` without `x, y` with a face that is a
cycle and contains all neighbours of `x` and of `y` except `x` and `y`. -/
lemma step4 [Finite V] (con : ThreeConnected G) (five : 5 ≤ Nat.card V) (free : Free G)
    (ih : ∀ (V' : Type u) [Finite V'] (G' : SimpleGraph V'), Nat.card V' < Nat.card V → Free G' →
      Planar G') :
    ∃ x y vs, G.Adj x y ∧ FaceOf (away (away G x) y) vs ∧ vs.Nodup ∧
      ∀ u, u ≠ x → u ≠ y → G.Adj x u ∨ G.Adj y u → u ∈ vs := by
  classical
  obtain ⟨x, y, e, con'⟩ := ThreeConnected.tutte con five
  have card := ThreeConnected.card_contract y
  have pl : Planar (contract G x y) := ih _ _ (by omega) (free_contract free e)
  let o : {v // v ≠ y} := ⟨x, e.ne⟩
  -- without `v_e` and one more vertex the graph `G/e` is still connected
  have link2 : ∀ v a b, a ≠ o → a ≠ v → b ≠ o → b ≠ v → Link (contract G x y) {o, v}ᶜ a b := by
    intro v a b h1 h2 h3 h4
    have := not_separates.1 (con'.2 {o, v} Finset.card_le_two) a (by simp [h1, h2]) b
      (by simp [h3, h4])
    simpa using this
  have link1 : ∀ v a b, a ≠ v → b ≠ v → Link (contract G x y) {v}ᶜ a b := by
    intro v a b h1 h2
    have := not_separates.1 (con'.2 {v} (by simp)) a (by simp [h1]) b (by simp [h2])
    simpa using this
  have others : ∀ p q : {v // v ≠ y}, ∃ r, r ≠ p ∧ r ≠ q := by
    intro p q
    by_contra h; push Not at h
    have := Fintype.ofFinite {v // v ≠ y}
    have le := Finset.card_le_card (fun r _ => by
      by_cases k : r = p
      · simp [k]
      · simp [h r k] : (Finset.univ : Finset {v // v ≠ y}) ⊆ {p, q})
    have := Finset.card_le_two (a := p) (b := q)
    rw [Finset.card_univ, ← Nat.card_eq_fintype_card] at le
    omega
  obtain ⟨vs, F, inn⟩ := drop_vertex pl o (by
      obtain ⟨r, r1, _⟩ := others o o
      obtain ⟨s, s1, s2⟩ := others o r
      obtain ⟨_, rfl, w, _, a, _⟩ := (link1 s o r s1.symm s2.symm).exit (A := {o}) rfl r1
      exact ⟨w, a⟩)
    (fun a b ha hb _ _ => link1 o a b ha hb) (fun u hu => by
      obtain ⟨r, r1, r2⟩ := others o u
      obtain ⟨_, rfl, w, _, a, _, hw⟩ := (link1 o u r hu.ne.symm r1).exit (A := {u}) rfl r2
      exact ⟨w, hw, a⟩)
  -- the vertices of the face are different, because `G` without `x, y` is 2-connected
  obtain ⟨D, _, σ, α, t, d, l, hl, rfl⟩ := F
  have nd := face_nodup d (fun v p q hp hq => by
    refine (link2 v _ _ (d.dart p).2.1 hp (d.dart q).2.1 hq).mono (fun a ha b hb e => ⟨e, ?_, ?_⟩)
      (fun a ha q => ha (Or.inr q))
    · rintro rfl; exact ha (Or.inl rfl)
    · rintro rfl; exact hb (Or.inl rfl)) hl
  refine ⟨x, y, (l.map t).map Subtype.val, e, ⟨D, inferInstance, σ, α, _,
    d.map Subtype.val_injective fun a b => ?_, l, hl, by simp⟩, nd.map Subtype.val_injective, ?_⟩
  · constructor
    · rintro ⟨⟨h, h1, h2⟩, h3, h4⟩
      exact ⟨⟨a, h3⟩, ⟨b, h4⟩, ⟨⟨fun q => h.ne (congrArg Subtype.val q), Or.inl h⟩,
        fun q => h1 (congrArg Subtype.val q), fun q => h2 (congrArg Subtype.val q)⟩, rfl, rfl⟩
    · rintro ⟨p, q, ⟨⟨_, h⟩, h1, h2⟩, rfl, rfl⟩
      have k1 : p.1 ≠ x := fun q => h1 (Subtype.ext q)
      have k2 : q.1 ≠ x := fun q => h2 (Subtype.ext q)
      rcases h with h | ⟨h, _⟩ | ⟨h, _⟩
      exacts [⟨⟨h, k1, k2⟩, p.2, q.2⟩, absurd h k1, absurd h k2]
  · intro u ux uy h
    refine List.mem_map.2 ⟨⟨u, uy⟩, inn _ ⟨fun q => ux (congrArg Subtype.val q).symm, ?_⟩, rfl⟩
    exact h.imp id fun h => Or.inl ⟨rfl, h⟩

/-! ### Step 5: an obstacle or a drawing -/

lemma first_mem {P : V → Prop} : ∀ {L : List V}, (∃ a ∈ L, P a) →
    ∃ S a T, L = S ++ a :: T ∧ P a ∧ ∀ s ∈ S, ¬ P s
  | [], h => by simp at h
  | b :: L, h => by
    by_cases hb : P b
    · exact ⟨[], b, L, rfl, hb, by simp⟩
    · obtain ⟨S, a, T, rfl, ha, hS⟩ := first_mem (L := L) (by
        obtain ⟨a, ha, h⟩ := h
        rcases List.mem_cons.1 ha with rfl | ha
        exacts [absurd h hb, ⟨a, ha, h⟩])
      exact ⟨b :: S, a, T, rfl, ha, by simpa [hb] using hS⟩

lemma last_mem {P : V → Prop} {L : List V} (h : ∃ a ∈ L, P a) :
    ∃ S a T, L = S ++ a :: T ∧ P a ∧ ∀ s ∈ T, ¬ P s := by
  obtain ⟨S, a, T, q, ha, hS⟩ := first_mem (L := L.reverse) (by simpa using h)
  refine ⟨T.reverse, a, S.reverse, ?_, ha, by simpa using hS⟩
  have := congrArg List.reverse q
  simpa using this

/-- The first and the last element with a property. -/
lemma first_last {P : V → Prop} {L : List V} (h : ∃ a ∈ L, ∃ b ∈ L, a ≠ b ∧ P a ∧ P b) :
    ∃ S a M c T, L = S ++ a :: M ++ c :: T ∧ P a ∧ P c ∧ (∀ s ∈ S, ¬ P s) ∧ ∀ s ∈ T, ¬ P s := by
  obtain ⟨p, hp, q, hq, pq, Pp, Pq⟩ := h
  obtain ⟨S, a, R, rfl, ha, hS⟩ := first_mem ⟨p, hp, Pp⟩
  have : ∃ c ∈ R, P c := by
    simp only [List.mem_append, List.mem_cons] at hp hq
    have h1 := fun h => hS p h Pp
    have h2 := fun h => hS q h Pq
    by_cases k : p = a
    · exact ⟨q, by grind, Pq⟩
    · exact ⟨p, by grind, Pp⟩
  obtain ⟨M, c, T, rfl, hc, hT⟩ := last_mem this
  exact ⟨S, a, M, c, T, by simp, ha, hc, hS, hT⟩

/-- The three possibilities for the neighbours of `x` (property `P`) and of `y` (property `Q`) on a
cycle: a segment between two consecutive neighbours of `x` contains all neighbours of `y`; or there
are three common neighbours; or neighbours of `y` and of `x` alternate. -/
lemma segments {P Q : V → Prop} {vs : List V} 
    (hP : ∃ a ∈ vs, ∃ b ∈ vs, a ≠ b ∧ P a ∧ P b) (hQ : ∃ a ∈ vs, ∃ b ∈ vs, a ≠ b ∧ Q a ∧ Q b) :
    (∃ u A z B, vs ~r (u :: A ++ z :: B) ∧ P u ∧ P z ∧ (∀ b ∈ B, ¬ P b) ∧
      ∀ a ∈ vs, Q a → a ∈ z :: (B ++ [u])) ∨
    (∃ c₁ A₁ c₂ A₂ c₃ A₃, vs ~r (c₁ :: A₁ ++ c₂ :: A₂ ++ c₃ :: A₃) ∧ (P c₁ ∧ Q c₁) ∧
      (P c₂ ∧ Q c₂) ∧ (P c₃ ∧ Q c₃)) ∨
    ∃ b A₁ a' A₂ b' A₃ a A₄, vs ~r (b :: A₁ ++ a' :: A₂ ++ b' :: A₃ ++ a :: A₄) ∧
      Q b ∧ Q b' ∧ P a ∧ P a' := by
  by_cases h : ∃ b ∈ vs, Q b ∧ ¬ P b
  · -- a neighbour `b` of `y` that is not one of `x` lies inside of a segment
    obtain ⟨b, hb, Qb, Pb⟩ := h
    obtain ⟨V₁, V₂, rfl⟩ := List.append_of_mem hb
    have r : (V₁ ++ b :: V₂) ~r (b :: (V₂ ++ V₁)) := by
      simpa using List.isRotated_append (l := V₁) (l' := b :: V₂)
    obtain ⟨S₁, a', M, a, S₂, q, Pa', Pa, h₁, h₂⟩ := first_last (P := P) (L := V₂ ++ V₁) (by
      obtain ⟨p, hp, q, hq, pq, Pp, Pq⟩ := hP
      refine ⟨p, ?_, q, ?_, pq, Pp, Pq⟩
      · have : p ≠ b := by rintro rfl; exact Pb Pp
        simp only [List.mem_append, List.mem_cons] at hp ⊢; tauto
      · have : q ≠ b := by rintro rfl; exact Pb Pq
        simp only [List.mem_append, List.mem_cons] at hq ⊢; tauto)
    rw [q] at r
    by_cases out : ∃ b' ∈ M, Q b'
    · right; right
      obtain ⟨b', hb', Qb'⟩ := out
      obtain ⟨M₁, M₂, rfl⟩ := List.append_of_mem hb'
      exact ⟨b, S₁, a', M₁, b', M₂, a, S₂, by simpa using r, Qb, Qb', Pa, Pa'⟩
    · left
      push Not at out
      refine ⟨a', M, a, S₂ ++ b :: S₁, r.trans ?_, Pa', Pa, ?_, ?_⟩
      · simpa using List.isRotated_append (l := b :: S₁) (l' := a' :: M ++ a :: S₂)
      · intro s hs
        simp only [List.mem_append, List.mem_cons] at hs
        rcases hs with hs | rfl | hs
        exacts [h₂ s hs, Pb, h₁ s hs]
      · intro s hs Qs
        have m := r.mem_iff.1 hs
        have n := fun h => out s h Qs
        simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at m n ⊢
        clear hP hQ h₁ h₂ out hs hb r q
        tauto
  · push Not at h
    obtain ⟨b, hb, b', hb', ne, Qb, Qb'⟩ := hQ
    obtain ⟨V₁, V₂, rfl⟩ := List.append_of_mem hb
    have r : (V₁ ++ b :: V₂) ~r (b :: (V₂ ++ V₁)) := by
      simpa using List.isRotated_append (l := V₁) (l' := b :: V₂)
    obtain ⟨S₁, S₂, q⟩ := List.append_of_mem (a := b') (l := V₂ ++ V₁) (by
      simp only [List.mem_append, List.mem_cons] at hb' ⊢
      have := ne.symm; tauto)
    rw [q] at r
    have Pb := h b hb Qb
    have Pb' := h b' hb' Qb'
    have all : ∀ c ∈ b :: (S₁ ++ b' :: S₂), Q c → P c := fun c hc => h c (r.mem_iff.2 hc)
    by_cases k₁ : ∃ c ∈ S₁, Q c
    · right; left
      obtain ⟨c, hc, Qc⟩ := k₁
      have Pc := all c (by simp [hc]) Qc
      obtain ⟨T₁, T₂, rfl⟩ := List.append_of_mem hc
      exact ⟨b, T₁, c, T₂, b', S₂, by simpa using r, ⟨Pb, Qb⟩, ⟨Pc, Qc⟩, ⟨Pb', Qb'⟩⟩
    by_cases k₂ : ∃ c ∈ S₂, Q c
    · right; left
      obtain ⟨c, hc, Qc⟩ := k₂
      have Pc := all c (by simp [hc]) Qc
      obtain ⟨T₁, T₂, rfl⟩ := List.append_of_mem hc
      exact ⟨b, S₁, b', T₁, c, T₂, by simpa using r, ⟨Pb, Qb⟩, ⟨Pb', Qb'⟩, ⟨Pc, Qc⟩⟩
    -- `b` and `b'` are the only neighbours of `y`
    push Not at k₁ k₂
    have two : ∀ s ∈ V₁ ++ b :: V₂, Q s → s = b ∨ s = b' := by
      intro s hs Qs
      have m := r.mem_iff.1 hs
      have n₁ := fun h => k₁ s h Qs
      have n₂ := fun h => k₂ s h Qs
      simp only [List.mem_append, List.mem_cons] at m
      clear hP h all k₁ k₂ hs hb hb' r q
      tauto
    by_cases m₁ : ∃ a ∈ S₁, P a
    · by_cases m₂ : ∃ a ∈ S₂, P a
      · right; right
        obtain ⟨a', ha', Pa'⟩ := m₁
        obtain ⟨a, ha, Pa⟩ := m₂
        obtain ⟨T₁, T₂, rfl⟩ := List.append_of_mem ha'
        obtain ⟨T₃, T₄, rfl⟩ := List.append_of_mem ha
        exact ⟨b, T₁, a', T₂, b', T₃, a, T₄, by simpa using r, Qb, Qb', Pa, Pa'⟩
      · left
        push Not at m₂
        refine ⟨b, S₁, b', S₂, r, Pb, Pb', m₂, fun s hs Qs => ?_⟩
        rcases two s hs Qs with rfl | rfl <;> simp
    · left
      push Not at m₁
      refine ⟨b', S₂, b, S₁, r.trans ?_, Pb', Pb, m₁, fun s hs Qs => ?_⟩
      · simpa using List.isRotated_append (l := b :: S₁) (l' := b' :: S₂)
      · rcases two s hs Qs with rfl | rfl <;> simp

/-- In a 3-connected graph with at least five vertices each vertex `x` has two neighbours different
from a given one: otherwise its neighbours would separate it from the rest. -/
lemma two_neighbours [Finite V] (con : ThreeConnected G) (five : 5 ≤ Nat.card V) (x y : V) :
    ∃ a b, a ≠ b ∧ (G.Adj x a ∧ a ≠ y) ∧ (G.Adj x b ∧ b ≠ y) := by
  classical
  have := Fintype.ofFinite V
  let N : Finset V := (Finset.univ.filter fun a => G.Adj x a) \ {y}
  by_cases h : N.card ≤ 1
  · exfalso
    let X : Finset V := insert y N \ {x}
    have cX : X.card ≤ 2 := (Finset.card_le_card Finset.sdiff_subset).trans
      ((Finset.card_insert_le _ _).trans (by omega))
    obtain ⟨z, hz⟩ : ∃ z, z ∉ insert x X := by
      by_contra k; push Not at k
      have := Finset.card_le_card (fun z _ => k z : (Finset.univ : Finset V) ⊆ insert x X)
      have := Finset.card_insert_le x X
      rw [Finset.card_univ, ← Nat.card_eq_fintype_card] at *
      omega
    simp only [Finset.mem_insert, not_or] at hz
    obtain ⟨p, hp, w, hw, e, _, wX⟩ := (not_separates.1 (con.2 X cX) x (by simp [X]) z
      (by simpa using hz.2)).exit (A := {x}) rfl hz.1
    rw [show p = x from hp] at e
    apply wX
    have wx : w ≠ x := hw
    simp only [X, N, Finset.coe_sdiff, Finset.coe_insert, Set.mem_sdiff, Set.mem_insert_iff]
    by_cases wy : w = y
    · simp [wy, wy ▸ wx]
    · simp [wx, wy, e]
  · obtain ⟨a, ha, b, hb, ab⟩ := Finset.one_lt_card.1 (not_le.1 h)
    simp only [N, Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_singleton] at ha hb
    exact ⟨a, b, ab, ha, hb⟩

/-- A new vertex `w` is drawn in a face and joined to all vertices of `N` that lie in the face. -/
lemma star_all {N : Set V} {w : V} {vs : List V} (h : FaceOf G vs) (nd : vs.Nodup)
    (new : ∀ a, ¬ G.Adj w a) (two : ∃ a ∈ vs, ∃ b ∈ vs, a ≠ b ∧ a ∈ N ∧ b ∈ N) :
    Planar (cone G w {a | a ∈ N ∧ a ∈ vs}) := by
  obtain ⟨S, u, M, z, T, rfl, hu, hz, hS, hT⟩ := first_last (P := (· ∈ N)) two
  have F : FaceOf G (u :: M ++ z :: (T ++ S)) := by
    have := FaceOf.rot (A := S) (B := u :: M ++ z :: T) (by simpa using h)
    simpa using this
  have s := star (N := N) F new hu hz (by
    refine nd.sublist ?_
    have : u :: M ++ [z] <:+: S ++ u :: M ++ z :: T := ⟨S, T, by simp⟩
    exact this.sublist)
  convert s.planar using 2
  ext a
  simp only [Set.mem_ofPred_eq, List.mem_append, List.mem_cons, List.not_mem_nil, or_false]
  constructor
  · rintro ⟨h, k⟩
    have := fun k => hS a k h
    have := fun k => hT a k h
    exact ⟨h, by tauto⟩
  · rintro ⟨h, k⟩; exact ⟨h, by tauto⟩

/-- Step 5. In the situation of step 4 the graph is planar. -/
lemma step5 [Finite V] (con : ThreeConnected G) (five : 5 ≤ Nat.card V) (free : Free G) {x y : V}
    {vs : List V} (e : G.Adj x y) (F : FaceOf (away (away G x) y) vs) (nd : vs.Nodup)
    (inn : ∀ u, u ≠ x → u ≠ y → G.Adj x u ∨ G.Adj y u → u ∈ vs) : Planar G := by
  set G' := away (away G x) y
  have le : ∀ a b, G'.Adj a b → G.Adj a b := fun a b h => h.1.1
  have out : ∀ v ∈ vs, v ≠ x ∧ v ≠ y := fun v hv => by
    obtain ⟨w, h⟩ := F.adj v hv; exact ⟨h.1.2.1, h.2.1⟩
  obtain ⟨a, b, ab, ⟨xa, ay⟩, xb, bY⟩ := two_neighbours con five x y
  obtain ⟨c, d, cd, ⟨yc, cx⟩, yd, dx⟩ := two_neighbours con five y x
  have ia := inn a xa.ne.symm ay (Or.inl xa)
  have ib := inn b xb.ne.symm bY (Or.inl xb)
  have ic := inn c cx yc.ne.symm (Or.inr yc)
  have id' := inn d dx yd.ne.symm (Or.inr yd)
  have full_nd : ∀ ws : List V, vs ~r ws → (x :: y :: ws).Nodup := by
    intro ws r
    have n := r.nodup_iff.1 nd
    have o := fun v hv => out v (r.mem_iff.2 hv)
    simp only [List.nodup_cons, List.mem_cons, not_or]
    exact ⟨⟨e.ne, fun h => (o x h).1 rfl⟩, fun h => (o y h).2 rfl, n⟩
  have ch : ∀ u A, vs ~r (u :: A) → (u :: (A ++ [u])).IsChain G.Adj := fun u A r =>
    (F.rotated r).chain.imp le
  rcases segments (P := fun v => G.Adj x v) (Q := fun v => G.Adj y v) ⟨a, ia, b, ib, ab, xa, xb⟩
    ⟨c, ic, d, id', cd, yc, yd⟩ with ⟨u, A, z, B, r, xu, xz, hB, hy⟩ |
    ⟨c₁, A₁, c₂, A₂, c₃, A₃, r, n₁, n₂, n₃⟩ | ⟨b₁, A₁, a₁, A₂, b₂, A₃, a₂, A₄, r, y₁, y₂, x₂, x₁⟩
  · -- a segment contains all neighbours of `y`: draw `x` and then `y`
    have F₁ := F.rotated r
    have nr := full_nd _ r
    have new : ∀ a, ¬ G'.Adj x a := fun a h => h.1.2.1 rfl
    have F₂ := star (N := {v | G.Adj x v}) (w := x) F₁ new xu xz (by
      have := (List.nodup_cons.1 (List.nodup_cons.1 nr).2).2
      refine this.sublist ?_
      exact (List.prefix_append (u :: A ++ [z]) B).sublist.trans (by simp))
    set G₁ := cone G' x {v | v ∈ {v | G.Adj x v} ∧ v ∈ u :: A ++ [z]}
    have new' : ∀ a, ¬ G₁.Adj y a := by
      rintro a (h | ⟨_, ⟨h, _⟩ | ⟨_, _, h⟩⟩)
      · exact h.2.1 rfl
      · exact e.ne h.symm
      · have : y ∈ vs := r.mem_iff.2 (by simp at h ⊢; tauto)
        exact (out y this).2 rfl
    have two : ∃ p ∈ x :: z :: (B ++ [u]), ∃ q ∈ x :: z :: (B ++ [u]), p ≠ q ∧
        p ∈ {v | G.Adj y v} ∧ q ∈ {v | G.Adj y v} :=
      ⟨x, by simp, c, List.mem_cons_of_mem _ (hy c ic yc), cx.symm, e.symm, yc⟩
    have F₃ := star_all (N := {v | G.Adj y v}) F₂ (by
      have p : (x :: z :: (B ++ [u])).Nodup := by
        have h₁ : (u :: z :: B).Sublist (u :: A ++ z :: B) :=
          (List.sublist_append_right A (z :: B)).cons_cons u
        have h₂ : (x :: u :: z :: B).Nodup := nr.sublist ((h₁.cons y).cons_cons x)
        exact ((List.perm_append_singleton u (z :: B)).cons x).nodup_iff.2 h₂
      exact p) new' two
    -- all edges of `G` are there
    refine planar_mono (fun p q h => ?_) F₃
    have onx : ∀ q, q ≠ y → G.Adj x q → G₁.Adj x q := fun q qy h => by
      refine Or.inr ⟨h.ne, Or.inl ⟨rfl, h, ?_⟩⟩
      have := r.mem_iff.1 (inn q h.ne.symm qy (Or.inl h))
      have nb := fun k => hB q k h
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at this ⊢
      tauto
    have ony : ∀ q, G.Adj y q → q ∈ {v | v ∈ {v | G.Adj y v} ∧ v ∈ x :: z :: (B ++ [u])} := by
      intro q h
      refine ⟨h, ?_⟩
      by_cases qx : q = x
      · rw [qx]; simp
      · exact List.mem_cons_of_mem _ (hy q (inn q qx h.ne.symm (Or.inr h)) h)
    by_cases py : p = y
    · exact Or.inr ⟨h.ne, Or.inl ⟨py, ony q (py ▸ h)⟩⟩
    by_cases qy : q = y
    · exact Or.inr ⟨h.ne, Or.inr ⟨qy, ony p (qy ▸ h.symm)⟩⟩
    left
    by_cases px : p = x
    · subst px; exact onx q qy h
    by_cases qx : q = x
    · subst qx; exact (onx p py h.symm).symm
    exact Or.inl ⟨⟨h, px, qx⟩, py, qy⟩
  · -- three common neighbours
    refine absurd ?_ free.1
    have c := ch c₁ (A₁ ++ c₂ :: A₂ ++ c₃ :: A₃) r
    have eq : c₁ :: (A₁ ++ c₂ :: A₂ ++ c₃ :: A₃ ++ [c₁]) =
        (c₁ :: A₁) ++ c₂ :: (A₂ ++ c₃ :: (A₃ ++ [c₁])) := by simp
    rw [eq, List.isChain_split, List.isChain_cons_split] at c
    exact K5_of_three e (full_nd _ r) (by simpa using c.1) c.2.1 c.2.2 n₁ n₂ n₃
  · -- alternating neighbours
    refine absurd ?_ free.2
    have c := ch b₁ (A₁ ++ a₁ :: A₂ ++ b₂ :: A₃ ++ a₂ :: A₄) r
    have eq : b₁ :: (A₁ ++ a₁ :: A₂ ++ b₂ :: A₃ ++ a₂ :: A₄ ++ [b₁]) =
        (b₁ :: A₁) ++ a₁ :: (A₂ ++ b₂ :: (A₃ ++ a₂ :: (A₄ ++ [b₁]))) := by simp
    rw [eq, List.isChain_split] at c
    obtain ⟨h₁, c⟩ := c
    obtain ⟨h₂, c⟩ := List.isChain_cons_split.1 c
    obtain ⟨h₃, h₄⟩ := List.isChain_cons_split.1 c
    exact K33_of_four e (full_nd _ r) (by simpa using h₁) h₂ h₃ h₄ y₁ y₂ x₂ x₁

/-- comb.minors.kuratowski.proof. A graph has a flat rotation exactly if it contains neither a
subdivision of `K5` nor one of `K33`. -/
theorem kuratowski [Finite V] (G : SimpleGraph V) :
    Planar G ↔ ¬ HasSubdiv K5 G ∧ ¬ HasSubdiv K33 G := by
  refine ⟨step1, ?_⟩
  have key : ∀ (n : ℕ) (V : Type u) [Finite V] (G : SimpleGraph V), Nat.card V = n → Free G →
      Planar G := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro V _ G hn free
      have ih' : ∀ (V' : Type u) [Finite V'] (G' : SimpleGraph V'), Nat.card V' < Nat.card V →
          Free G' → Planar G' := fun V' _ G' h f => ih _ (hn ▸ h) V' G' rfl f
      by_cases cut : ∃ X : Finset V, X.card ≤ 2 ∧ Separates G X
      · exact step2 free ih' cut
      push Not at cut
      by_cases five : 5 ≤ Nat.card V
      · have con : ThreeConnected G := ⟨by omega, cut⟩
        obtain ⟨x, y, vs, e, F, nd, inn⟩ := step4 con five free ih'
        exact step5 con five free e F nd inn
      · -- at most four vertices
        have := Fintype.ofFinite V
        rw [Nat.card_eq_fintype_card] at five
        obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le (α := V) (β := Fin 4)
          (by simp; omega)
        exact planar_of_inj f f.injective (fun a b h => fun q => h.ne (f.injective q)) four_planar
  exact key _ V G rfl

end Arche.Lessons.GraphMinors.Kuratowski
