import Arche.Lessons.GraphMinors.Obstacles
import Arche.Lessons.GraphMinors.ThreeConnected

/-! Steps 2 and 3 of the proof of Kuratowski's theorem (comb.minors.kuratowski.proof). -/

open SimpleGraph Relation
namespace Arche.Lessons.GraphMinors.SmallCuts
open Faces Obstacles
universe u v
variable {V : Type u} {W : Type v} {G : SimpleGraph V} {K : SimpleGraph W}

/-- `G` contains no subdivision of the two obstacles. -/
def Free (G : SimpleGraph V) : Prop := ¬ HasSubdiv K5 G ∧ ¬ HasSubdiv K33 G

/-! ### Step 2: small cuts -/

/-- The edges of `G` between vertices of `S`. -/
def part (G : SimpleGraph V) (S : Set V) : SimpleGraph V where
  Adj a b := G.Adj a b ∧ a ∈ S ∧ b ∈ S
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.2, h.2.1⟩⟩
  loopless := ⟨fun _ h => h.1.ne rfl⟩

lemma chain_sub {G₁ : SimpleGraph V} {x y : V} (sub : ∀ a b, G₁.Adj a b → G.Adj a b ∨
    s(a, b) = s(x, y)) {l : List V} (c : l.IsChain G₁.Adj) (h : ¬ (x ∈ l ∧ y ∈ l)) :
    l.IsChain G.Adj := by
  refine List.IsChain.imp_of_mem_imp (fun a b ha hb e => (sub a b e).resolve_right fun q => h ?_) c
  rcases Sym2.eq_iff.1 q with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  exacts [⟨ha, hb⟩, ⟨hb, ha⟩]

/-- If a subdivision uses the edge `xy`, which `G` may lack, the edge is replaced by a path of `G`
through the other part. -/
lemma replace_edge {G₁ : SimpleGraph V} {x y : V} {P : Set V} (nb : ∀ h, ∃ k, K.Adj h k)
    (inP : ∀ a b, G₁.Adj a b → a ∈ P)
    (sub : ∀ a b, G₁.Adj a b → G.Adj a b ∨ s(a, b) = s(x, y)) {R : List V} (nd : R.Nodup)
    (out : ∀ v ∈ R, v ∉ P) (c : (x :: (R ++ [y])).IsChain G.Adj) (S : HasSubdiv K G₁) :
    HasSubdiv K G := by
  obtain ⟨b, L, S⟩ := S
  have bP : ∀ j, b j ∈ P := fun j => by
    obtain ⟨k, e⟩ := nb j; exact inP _ _ (S.first_adj e)
  have LP : ∀ h k, K.Adj h k → ∀ v ∈ L h k, v ∈ P := by
    intro h k e v hv
    obtain ⟨A, B, q⟩ := List.append_of_mem hv
    have c := S.chain h k e
    rw [full, q] at c
    have c' := (List.isChain_cons_split (l₁ := A) (c := v) (l₂ := B ++ [b k])).1 (by simpa using c)
    obtain ⟨u, _, hu⟩ := chain_last c'.1
    exact inP _ _ hu.symm
  by_cases all : ∀ h k, K.Adj h k → (full b L h k).IsChain G.Adj
  · exact ⟨b, L, S.inj, S.symm, all, S.nodup, S.inner, S.disj⟩
  push Not at all
  obtain ⟨h, k, e, bad⟩ := all
  rw [List.isChain_iff_forall_rel_of_append_cons_cons] at bad
  push Not at bad
  obtain ⟨p, q, l₁, l₂, hf, npq⟩ := bad
  have cf := S.chain h k e
  have nf := full_nodup S e
  have pq : G₁.Adj p q := by
    rw [hf] at cf
    exact (List.isChain_cons_cons.1 (List.isChain_append.1 cf).2.1).1
  have spq := (sub p q pq).resolve_left npq
  -- the path in the right direction
  obtain ⟨R', nd', out', c'⟩ : ∃ R' : List V, R'.Nodup ∧ (∀ v ∈ R', v ∉ P) ∧
      (p :: (R' ++ [q])).IsChain G.Adj := by
    rcases Sym2.eq_iff.1 spq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨R, nd, out, c⟩
    · exact ⟨R.reverse, List.nodup_reverse.2 nd, by simpa using out, by
        simpa using List.isChain_reverse.2 (c.imp fun _ _ h => h.symm)⟩
  have sub' : ∀ a b, G₁.Adj a b → G.Adj a b ∨ s(a, b) = s(p, q) := fun a b h => by
    rw [spq]; exact sub a b h
  -- the inner vertices before and after the edge
  obtain ⟨A, hA⟩ : ∃ A, l₁ ++ [p] = b h :: A := by
    rcases l₁ with _ | ⟨z, l₁⟩ <;> simp only [full, List.nil_append, List.cons_append,
      List.cons.injEq] at hf
    · exact ⟨[], by simp [hf.1]⟩
    · exact ⟨l₁ ++ [p], by simp [hf.1]⟩
  obtain ⟨B, hB⟩ : ∃ B, q :: l₂ = B ++ [b k] := by
    have h1 : (full b L h k).getLast? = some (b k) := by
      rw [full, ← List.cons_append, List.getLast?_concat]
    have h2 : (full b L h k).getLast? = (q :: l₂).getLast? := by
      rw [hf, show l₁ ++ p :: q :: l₂ = (l₁ ++ [p]) ++ (q :: l₂) by simp,
        List.getLast?_append_of_ne_nil _ (by simp)]
    rw [h2] at h1
    exact ⟨_, (List.dropLast_append_getLast? _ h1).symm⟩
  have hL : L h k = A ++ B := by
    have : b h :: (L h k ++ [b k]) = b h :: (A ++ B ++ [b k]) := by
      have : full b L h k = (l₁ ++ [p]) ++ (q :: l₂) := by rw [hf]; simp
      rw [hA, hB] at this
      simpa [full] using this
    exact List.append_cancel_right (List.cons.inj this).2
  have nL := S.nodup h k e
  have iL := S.inner h k e
  have dL := S.disj h k
  have PL := LP h k e
  rw [hL] at nL iL PL
  refine (S.modify (G' := G) e (A ++ (R' ++ B)) ?_ ?_ ?_ ?_ ?_).elim fun L' S' => ⟨b, L', S'.1⟩
  · simp only [List.nodup_append, List.mem_append] at nL ⊢
    refine ⟨nL.1, ⟨nd', nL.2.1, ?_⟩, ?_⟩
    · rintro v hv _ hv' rfl; exact out' v hv (PL v (by simp [hv']))
    · rintro v hv _ (hv' | hv') rfl
      exacts [out' v hv' (PL v (by simp [hv])), nL.2.2 v hv v hv' rfl]
  · intro j hj
    have := iL j
    simp only [List.mem_append, not_or] at hj this
    rcases hj with hj | hj | hj
    exacts [this.1 hj, out' _ hj (bP j), this.2 hj]
  · intro h' k' e' d v hv hv'
    simp only [List.mem_append] at hv
    rcases hv with hv | hv | hv
    · exact dL h' k' e e' d (by rw [hL]; simp [hv]) hv'
    · exact out' v hv (LP _ _ e' v hv')
    · exact dL h' k' e e' d (by rw [hL]; simp [hv]) hv'
  · have eq : b h :: (A ++ (R' ++ B) ++ [b k]) = l₁ ++ (p :: (R' ++ q :: l₂)) := by
      rw [hB, ← List.singleton_append (x := p), ← List.append_assoc l₁, hA]; simp
    have eq' : full b L h k = l₁ ++ p :: (q :: l₂) := hf
    rw [eq'] at cf nf
    rw [List.isChain_split] at cf
    have nf' := List.nodup_append.1 nf
    rw [eq, List.isChain_split, List.isChain_cons_split]
    refine ⟨chain_sub sub' cf.1 ?_, c', chain_sub sub' (List.isChain_cons_cons.1 cf.2).2 ?_⟩
    · rintro ⟨_, m⟩
      rcases List.mem_append.1 m with m | m
      · exact nf'.2.2 q m q (by simp) rfl
      · exact pq.ne (by simpa using m : q = p).symm
    · rintro ⟨m, _⟩
      exact (List.nodup_cons.1 nf'.2.1).1 m
  · intro h' k' e' d
    refine chain_sub sub' (S.chain h' k' e') fun m => d ?_
    exact two_common S e e' pq.ne (by rw [hf]; simp) (by rw [hf]; simp) m.1 m.2

/-- Step 2. -/
lemma step2 [Finite V] (free : Free G)
    (ih : ∀ (V' : Type u) [Finite V'] (G' : SimpleGraph V'), Nat.card V' < Nat.card V → Free G' →
      Planar G') (cut : ∃ X : Finset V, X.card ≤ 2 ∧ Separates G X) : Planar G := by
  classical
  have := Fintype.ofFinite V
  -- a separating set with the smallest number of elements
  obtain ⟨X, ⟨cX, sX⟩, least⟩ : ∃ X : Finset V, (X.card ≤ 2 ∧ Separates G X) ∧
      ∀ Y : Finset V, Y.card < X.card → ¬ Separates G Y := by
    obtain ⟨X, hX, m⟩ := (Finset.univ.filter fun X : Finset V => X.card ≤ 2 ∧
      Separates G X).exists_min_image Finset.card (by simpa [Finset.filter_nonempty_iff] using cut)
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hX m
    exact ⟨X, hX, fun Y hY s => absurd (m Y ⟨by omega, s⟩) (by omega)⟩
  obtain ⟨a, ha, b, hb, nab⟩ : ∃ a, a ∉ (X : Set V) ∧ ∃ b, b ∉ (X : Set V) ∧
      ¬ Link G (X : Set V)ᶜ a b := by
    by_contra h; push Not at h
    exact not_separates.2 h sX
  let D := ThreeConnected.comp G (X : Set V) a
  have aD : a ∈ D := .refl
  have DX : ∀ v ∈ D, v ∉ (X : Set V) := fun v => ThreeConnected.comp_out ha
  -- graphs on fewer vertices are planar
  have piece : ∀ (H : SimpleGraph V) (S : Set V) (z : V), z ∉ S → Free (part H S) →
      Planar (part H S) := by
    intro H S z hz f
    refine planar_map (H := H.induce S) Subtype.val_injective (fun p q => ?_) (ih _ _ ?_ ?_)
    · exact ⟨fun e => ⟨⟨p, e.2.1⟩, ⟨q, e.2.2⟩, by simpa using e.1, rfl, rfl⟩, by
        rintro ⟨p, q, e, rfl, rfl⟩; exact ⟨by simpa using e, p.2, q.2⟩⟩
    · exact Finite.card_subtype_lt (x := z) hz
    · have up : ∀ p q : S, (H.induce S).Adj p q → (part H S).Adj p q := fun p q e =>
        ⟨by simpa using e, p.2, q.2⟩
      exact ⟨fun s => f.1 (s.map _ Subtype.val_injective up),
        fun s => f.2 (s.map _ Subtype.val_injective up)⟩
  have b1 : b ∉ D ∪ (X : Set V) := fun h => h.elim nab hb
  have a2 : a ∉ Dᶜ := fun h => h aD
  have common : ∀ v, v ∈ D ∪ (X : Set V) → v ∈ Dᶜ → v ∈ X := fun v h k => h.resolve_left k
  -- each edge lies in one of the two parts
  have cover : ∀ p q, G.Adj p q → (p ∈ D ∪ (X : Set V) ∧ q ∈ D ∪ (X : Set V)) ∨
      (p ∈ Dᶜ ∧ q ∈ Dᶜ) := by
    have key : ∀ p q, G.Adj p q → p ∈ D → q ∈ D ∪ (X : Set V) := fun p q e hp => by
      by_cases hq : q ∈ (X : Set V)
      exacts [Or.inr hq, Or.inl (ThreeConnected.comp_adj ha hp e hq)]
    intro p q e
    by_cases hp : p ∈ D
    · exact Or.inl ⟨Or.inl hp, key p q e hp⟩
    by_cases hq : q ∈ D
    · exact Or.inl ⟨key q p e.symm hq, Or.inl hq⟩
    exact Or.inr ⟨hp, hq⟩
  by_cases small : X.card ≤ 1
  · have fr : ∀ S, Free (part G S) := fun S =>
      ⟨fun s => free.1 (s.map id Function.injective_id fun _ _ e => e.1),
        fun s => free.2 (s.map id Function.injective_id fun _ _ e => e.1)⟩
    refine planar_mono (fun p q e => ?_) (glue_one (piece G _ b b1 (fr _)) (piece G _ a a2 (fr _)) ?_)
    · exact (cover p q e).imp (fun h => ⟨e, h⟩) fun h => ⟨e, h⟩
    · intro v _ _ v' _ _ h k h' k'
      exact Finset.card_le_one.1 small v (common v h.2.1 k.2.1) v' (common v' h'.2.1 k'.2.1)
  obtain ⟨x, y, xy, rfl⟩ := Finset.card_eq_two.1 (by omega : X.card = 2)
  -- both `x` and `y` have a neighbour in each component
  have nbr : ∀ c, c ∉ (({x, y} : Finset V) : Set V) → (∃ d, d ∉ (({x, y} : Finset V) : Set V) ∧
      d ∉ ThreeConnected.comp G (({x, y} : Finset V) : Set V) c) → ∀ z z', ({x, y} : Finset V) =
      {z, z'} → ∃ p ∈ ThreeConnected.comp G (({x, y} : Finset V) : Set V) c, G.Adj z p := by
    rintro c hc ⟨d, hd, nd⟩ z z' e
    rw [e] at hc hd nd ⊢ 
    have s := least {z'} (by rw [Finset.card_pair xy]; simp)
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff, not_or] at hc hd
    obtain ⟨p, hp, q, hq, pq, _, qz⟩ := (not_separates.1 s c (by simpa using hc.2) d
      (by simpa using hd.2)).exit (A := ThreeConnected.comp G (({z, z'} : Finset V) : Set V) c)
      .refl nd
    have hq' : q ∈ (({z, z'} : Finset V) : Set V) := by
      by_contra h
      exact hq (ThreeConnected.comp_adj (by simpa using hc) hp pq h)
    have qz' : q ≠ z' := by simpa using qz
    have : q = z := by simpa [qz'] using hq'
    exact ⟨p, hp, this ▸ pq.symm⟩
  have nba : b ∉ D := nab
  have nab' : a ∉ ThreeConnected.comp G (({x, y} : Finset V) : Set V) b := fun h => nab h.symm
  -- so a path leads from `x` to `y` through each component
  have through : ∀ c, c ∉ (({x, y} : Finset V) : Set V) → (∃ d, d ∉ (({x, y} : Finset V) : Set V) ∧
      d ∉ ThreeConnected.comp G (({x, y} : Finset V) : Set V) c) → ∃ R : List V, R.Nodup ∧
      (∀ v ∈ R, v ∈ ThreeConnected.comp G (({x, y} : Finset V) : Set V) c) ∧
      (x :: (R ++ [y])).IsChain G.Adj := by
    intro c hc hd
    obtain ⟨p, hp, xp⟩ := nbr c hc hd x y rfl
    obtain ⟨q, hq, yq⟩ := nbr c hc hd y x (Finset.pair_comm _ _)
    have l : Link G (ThreeConnected.comp G (({x, y} : Finset V) : Set V) c) p q := by
      have key : ∀ r, Link G (({x, y} : Finset V) : Set V)ᶜ p r →
          Link G (ThreeConnected.comp G (({x, y} : Finset V) : Set V) c) p r := by
        intro r h
        induction h with
        | refl => exact .refl
        | @tail r r' _ s ih =>
          have := ih.mem hp
          exact ih.tail ⟨s.1, this, ThreeConnected.comp_adj hc this s.1 s.2.2⟩
      exact key q ((Link.symm hp).trans hq)
    obtain ⟨R, n, i, ch⟩ := l.path hq
    exact ⟨R, n, i, ch x y xp yq.symm⟩
  let H := G ⊔ edge x y
  have Hxy : H.Adj x y := Or.inr ((edge_adj _ _ _ _).2 ⟨Or.inl ⟨rfl, rfl⟩, xy⟩)
  have sub : ∀ S p q, (part H S).Adj p q → G.Adj p q ∨ s(p, q) = s(x, y) := by
    rintro S p q ⟨h | h, _⟩
    · exact Or.inl h
    · exact Or.inr (Sym2.eq_iff.2 ((edge_adj _ _ _ _).1 h).1)
  have fr : ∀ S R, R.Nodup → (∀ v ∈ R, v ∉ S) → (x :: (R ++ [y])).IsChain G.Adj →
      Free (part H S) := by
    intro S R n o c
    refine ⟨fun s => free.1 (replace_edge (fun h => ?_) (fun a b (e : (part H S).Adj a b) => e.2.1) (sub S) n o c s),
      fun s => free.2 (replace_edge (fun h => ?_) (fun a b (e : (part H S).Adj a b) => e.2.1) (sub S) n o c s)⟩
    · obtain ⟨k, hk⟩ := exists_ne h; exact ⟨k, hk.symm⟩
    · rcases h with h | h
      exacts [⟨.inr 0, by simp⟩, ⟨.inl 0, by simp⟩]
  obtain ⟨R₁, n₁, i₁, c₁⟩ := through b hb ⟨a, ha, nab'⟩
  obtain ⟨R₂, n₂, i₂, c₂⟩ := through a ha ⟨b, hb, nba⟩
  have p₁ := piece H _ b b1 (fr _ R₁ n₁ (fun v hv h => h.elim (fun h => nab
    (ReflTransGen.trans h (Link.symm (i₁ v hv)))) (ThreeConnected.comp_out hb (i₁ v hv))) c₁)
  have p₂ := piece H _ a a2 (fr _ R₂ n₂ (fun v hv h => h (i₂ v hv)) c₂)
  have hx : x ∈ (({x, y} : Finset V) : Set V) := by simp
  have hy : y ∈ (({x, y} : Finset V) : Set V) := by simp
  refine planar_mono (fun p q e => ?_) (glue_edge p₁ p₂ (x := x) (y := y)
    ⟨Hxy, Or.inr hx, Or.inr hy⟩ ⟨Hxy, fun h => DX x h hx, fun h => DX y h hy⟩ ?_)
  · exact (cover p q e).imp (fun h => ⟨Or.inl e, h⟩) fun h => ⟨Or.inl e, h⟩
  · intro v _ _ h k
    simpa using common v h.2.1 k.2.1

/-! ### Step 3: a new vertex in a face -/

/-- `G` with edges from `w` to the vertices in `M`. -/
def cone (G : SimpleGraph V) (w : V) (M : Set V) : SimpleGraph V where
  Adj a b := G.Adj a b ∨ (a ≠ b ∧ ((a = w ∧ b ∈ M) ∨ (b = w ∧ a ∈ M)))
  symm := ⟨fun _ _ h => h.imp Adj.symm fun h => ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h => h.elim (fun h => h.ne rfl) fun h => h.1 rfl⟩

/-- One edge after another is drawn from `w`. The face that is still to be divided contains `w`, the
vertices `A` that have not been treated, and `z`. -/
lemma star_aux {N : Set V} {w z : V} {R : List V} (hz : z ∈ N) : ∀ (A : List V) (Pre : List V)
    (G : SimpleGraph V), FaceOf G (w :: (Pre ++ (A ++ z :: R))) → (∀ a ∈ A ++ [z], a ≠ w) →
    (∀ a ∈ A ++ [z], ¬ G.Adj w a) → (A ++ [z]).Nodup →
    FaceOf (cone G w {a | a ∈ N ∧ a ∈ A ++ [z]}) (w :: z :: R)
  | [], Pre, G, h, ne, na, _ => by
    have := add_edge (u := w) (A := Pre) (u' := z) (B := R) (by simpa using h)
      (ne z (by simp)).symm (na z (by simp))
    convert this using 1
    ext a b
    have := (ne z (by simp))
    simp only [cone, sup_adj, edge_adj, List.nil_append, List.mem_singleton]
    constructor <;> (rintro (h | h) <;> [exact Or.inl h; right]) <;> grind
  | a :: A, Pre, G, h, ne, na, nd => by
    by_cases ha : a ∈ N
    · have aw := ne a (by simp)
      have h' := add_edge (u := w) (A := Pre) (u' := a) (B := A ++ z :: R) (by simpa using h)
        aw.symm (na a (by simp))
      have nd' := List.nodup_cons.1 nd
      have r := star_aux hz A [a] _ (by simpa using h') (fun b hb => ne b (by simp at hb ⊢; tauto))
        (fun b hb e => ?_) nd'.2
      · convert r using 1
        ext p q
        simp only [cone, sup_adj, edge_adj, List.cons_append, List.mem_cons]
        constructor
        · rintro (h | ⟨h, k⟩)
          · exact Or.inl (Or.inl h)
          · grind
        · rintro ((h | h) | h)
          · exact Or.inl h
          · right; grind
          · right; grind
      · rcases e with e | e
        · exact na b (by simp at hb ⊢; tauto) e
        · have := ((edge_adj _ _ _ _).1 e).1
          have bw := ne b (by simp at hb ⊢; tauto)
          rcases this with ⟨_, rfl⟩ | ⟨_, q⟩
          exacts [nd'.1 hb, bw q]
    · have r := star_aux hz A (Pre ++ [a]) G (by simpa using h)
        (fun b hb => ne b (by simp at hb ⊢; tauto)) (fun b hb => na b (by simp at hb ⊢; tauto))
        (List.nodup_cons.1 nd).2
      convert r using 2
      ext b
      simp only [Set.mem_ofPred_eq, List.cons_append, List.mem_cons]
      constructor
      · rintro ⟨i, rfl | k⟩
        exacts [absurd i ha, ⟨i, k⟩]
      · exact fun h => ⟨h.1, Or.inr h.2⟩

/-- A new vertex `w` is drawn in a face and joined to the vertices of `N` from `u` to `z`. One of the
new faces consists of `w` and the segment from `z` to `u`. -/
lemma star {N : Set V} {u w z : V} {A B : List V} (h : FaceOf G (u :: A ++ z :: B))
    (new : ∀ a, ¬ G.Adj w a) (hu : u ∈ N) (hz : z ∈ N) (nd : (u :: A ++ [z]).Nodup) :
    FaceOf (cone G w {a | a ∈ N ∧ a ∈ u :: A ++ [z]}) (w :: z :: (B ++ [u])) := by
  have nw : ∀ a ∈ u :: A ++ z :: B, a ≠ w := by
    rintro a ha rfl
    obtain ⟨b, e⟩ := h.adj a ha; exact new _ e
  have uw := nw u (by simp)
  have h' := add_vertex (by simpa using h : FaceOf G (u :: (A ++ z :: B))) new
  have h'' := FaceOf.rot (A := [u]) h'
  have nd' := List.nodup_cons.1 nd
  have r := star_aux (R := B ++ [u]) hz A [u] _ (by simpa using h'')
    (fun a ha => nw a (by simp at ha ⊢; tauto)) (fun a ha e => ?_) nd'.2
  · convert r using 1
    ext p q
    simp only [cone, sup_adj, edge_adj, List.cons_append, List.mem_cons]
    constructor
    · rintro (h | ⟨h, k⟩)
      · exact Or.inl (Or.inl h)
      · grind
    · rintro ((h | h) | h)
      · exact Or.inl h
      · right; grind
      · right; grind
  · rcases e with e | e
    · exact new _ e
    · rcases ((edge_adj _ _ _ _).1 e).1 with ⟨q, _⟩ | ⟨_, rfl⟩
      exacts [uw q.symm, nd'.1 ha]

/-- Step 3. The complete graph with four vertices is planar. -/
lemma four_planar : Planar (⊤ : SimpleGraph (Fin 4)) := by
  -- two vertices
  have two : FaceOf (edge (0 : Fin 4) 1) [0, 1] := by
    refine ⟨Bool, inferInstance, 1, Equiv.swap false true, fun b => if b then 1 else 0,
      ⟨flat_edge, ?_, ?_, ?_⟩, [false, true], ?_, by simp⟩
    · intro x y; rw [Equiv.Perm.sameCycle_one]; cases x <;> cases y <;> simp
    · intro x y; cases x <;> cases y <;> simp
    · intro a b
      rw [edge_adj]
      constructor
      · rintro ⟨⟨rfl, rfl⟩ | ⟨rfl, rfl⟩, _⟩
        exacts [⟨false, by simp⟩, ⟨true, by simp⟩]
      · rintro ⟨d, rfl, rfl⟩; cases d <;> simp
    · exact ⟨by simp, by simp⟩
  -- three and four vertices
  have three := star (N := Set.univ) (w := 2) (A := []) (B := []) two
    (fun a h => by rcases ((edge_adj _ _ _ _).1 h).1 with ⟨h, _⟩ | ⟨h, _⟩ <;> simp at h)
    trivial trivial (by simp)
  have four := star (N := Set.univ) (w := 3) (u := 2) (A := [1]) (z := 0) (B := []) three
    (fun a h => by
      rcases h with h | ⟨_, ⟨h, _⟩ | ⟨rfl, _, h⟩⟩
      · rcases ((edge_adj _ _ _ _).1 h).1 with ⟨h, _⟩ | ⟨h, _⟩ <;> simp at h
      · simp at h
      · simp at h)
    trivial trivial (by simp)
  refine planar_mono (fun a b ne => ?_) four.planar
  have ne : a ≠ b := ne
  simp only [cone, edge_adj]
  revert a b
  simp
  decide

end Arche.Lessons.GraphMinors.SmallCuts
