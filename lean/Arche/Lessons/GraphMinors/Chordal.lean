import Arche.Lessons.GraphMinors.SharedB
import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Data.Fintype.Sort

/-! Chordal graphs: simplicial vertices and orders of the vertices, after Dirac. -/

namespace Arche.Lessons.GraphMinors.Chordal
open SimpleGraph SharedB

variable {V : Type*} {G : SimpleGraph V}

/-- Every cycle of length at least 4 has a chord: an edge of `G` that joins two vertices of the
cycle and is not an edge of the cycle. -/
def IsChordal (G : SimpleGraph V) : Prop :=
  ∀ (v : V) (c : G.Walk v v), c.IsCycle → 4 ≤ c.length →
    ∃ a ∈ c.support, ∃ b ∈ c.support, G.Adj a b ∧ s(a, b) ∉ c.edges

/-- The neighbours of `v` form a complete set. -/
def Simplicial (G : SimpleGraph V) (v : V) : Prop := G.IsClique (G.neighborSet v)

/-- Condition (b): every induced subgraph with at least one vertex has a simplicial vertex. -/
def HasSimplicial (G : SimpleGraph V) : Prop :=
  ∀ S : Set V, S.Nonempty → ∃ v : S, Simplicial (G.induce S) v

/-- Condition (c): the vertices can be ordered such that the later neighbours of each vertex form a
complete set. -/
def HasOrder (G : SimpleGraph V) : Prop :=
  ∃ e : Fin (Nat.card V) ≃ V, ∀ i, G.IsClique {u | G.Adj (e i) u ∧ ∃ j, i < j ∧ u = e j}

lemma clique_mono {S T : Set V} (h : G.IsClique T) (hs : ∀ u, u ∈ S → u ∈ T) : G.IsClique S :=
  h.subset hs

/-- `v` is simplicial in the subgraph induced by `S`. -/
def SimpIn (G : SimpleGraph V) (S : Set V) (v : V) : Prop :=
  v ∈ S ∧ G.IsClique {u | u ∈ S ∧ G.Adj v u}

lemma simpIn_iff {S : Set V} (v : S) : Simplicial (G.induce S) v ↔ SimpIn G S v := by
  constructor
  · exact fun h => ⟨v.2, fun a ha b hb hab =>
      h (x := ⟨a, ha.1⟩) ha.2 (y := ⟨b, hb.1⟩) hb.2 fun e => hab (congrArg Subtype.val e)⟩
  · exact fun h a ha b hb hab => h.2 ⟨a.2, ha⟩ ⟨b.2, hb⟩ fun e => hab (Subtype.ext e)

/-- A shortest path inside `S`: an edge between two of its vertices that are not consecutive would
give a shorter one. -/
lemma shortest {S : Set V} {x y : V} (h : Joined G.Adj S x y) :
    ∃ p : G.Walk x y, p.IsPath ∧ (∀ z ∈ p.support, z ∈ S) ∧
      ∀ u ∈ p.support, ∀ v ∈ p.support, G.Adj u v → s(u, v) ∈ p.edges := by
  classical
  have hex : ∃ n, ∃ p : G.Walk x y, (∀ z ∈ p.support, z ∈ S) ∧ p.length = n :=
    h.walk.elim fun p hp => ⟨_, p, hp, rfl⟩
  obtain ⟨p, hp, hlen⟩ := Nat.find_spec hex
  have hmin : ∀ q : G.Walk x y, (∀ z ∈ q.support, z ∈ S) → p.length ≤ q.length := fun q hq =>
    hlen ▸ Nat.find_min' hex ⟨q, hq, rfl⟩
  have hpath : p.IsPath := by
    have := hmin p.bypass fun z hz => hp z (p.support_bypass_subset_support hz)
    rw [← Walk.bypass_eq_self_iff_isPath]
    exact (Walk.length_le_bypass_length_iff p).mp this
  have key : ∀ (u v : V) (p₁ : G.Walk x u) (p₂ : G.Walk u v) (p₃ : G.Walk v y),
      p = p₁.append (p₂.append p₃) → G.Adj u v → s(u, v) ∈ p.edges := by
    intro u v p₁ p₂ p₃ he huv
    have h1 := hmin (p₁.append (.cons huv p₃)) fun z hz => hp z (by
      rw [he]
      simp only [Walk.mem_support_append_iff, Walk.support_cons, List.mem_cons] at hz ⊢
      rcases hz with hz | rfl | hz
      · exact Or.inl hz
      · exact Or.inl p₁.end_mem_support
      · exact Or.inr (Or.inr hz))
    rw [he] at h1
    simp only [Walk.length_append, Walk.length_cons] at h1
    have h2 : p₂.length ≤ 1 := by omega
    rw [he]
    cases p₂ with
    | nil => exact absurd rfl huv.ne
    | cons k q =>
      cases q with
      | nil => simp
      | cons k' q => simp at h2
  refine ⟨p, hpath, hp, fun u hu v hv huv => ?_⟩
  obtain ⟨q, r, he⟩ := Walk.mem_support_iff_exists_append.mp hu
  rw [he, Walk.mem_support_append_iff] at hv
  rcases hv with hv | hv
  · obtain ⟨q₁, q₂, rfl⟩ := Walk.mem_support_iff_exists_append.mp hv
    rw [Sym2.eq_swap]
    exact key v u q₁ q₂ r (by rw [he, Walk.append_assoc]) huv.symm
  · obtain ⟨q₁, q₂, rfl⟩ := Walk.mem_support_iff_exists_append.mp hv
    exact key u v q q₁ q₂ he huv

/-- `X` separates `a` from `b` in the subgraph induced by `S`, contains neither of them, and has as
few elements as possible. -/
structure MinSep (G : SimpleGraph V) (S : Set V) (a b : V) (X : Set V) : Prop where
  sub : X ⊆ S
  left : a ∈ S \ X
  right : b ∈ S \ X
  sep : ¬ Joined G.Adj (S \ X) a b
  min : ∀ Y ⊆ X, ¬ Joined G.Adj (S \ Y) a b → Y = X

lemma MinSep.symm {S X : Set V} {a b : V} (h : MinSep G S a b X) : MinSep G S b a X :=
  ⟨h.sub, h.right, h.left, fun k => h.sep (k.symm fun _ _ e => e.symm),
    fun Y hY k => h.min Y hY fun k' => k (k'.symm fun _ _ e => e.symm)⟩

/-- The component of `a` without `X`. -/
def comp (G : SimpleGraph V) (S X : Set V) (a : V) : Set V := {v | Joined G.Adj (S \ X) a v}

lemma comp_step {S X : Set V} {a u v : V} (hu : u ∈ comp G S X a) (h : G.Adj u v) (hv : v ∈ S)
    (hX : v ∉ X) : v ∈ comp G S X a := Joined.step hu h ⟨hv, hX⟩

/-- Step 1, each vertex of `X` has a neighbour in the component of `a`. -/
lemma has_neighbour {S X : Set V} {a b x : V} (h : MinSep G S a b X) (hx : x ∈ X) :
    ∃ u ∈ comp G S X a, G.Adj u x := by
  by_contra! hno
  have : X \ {x} = X := by
    refine h.min _ Set.sdiff_subset fun hj => h.sep ?_
    -- the component of `a` is still the same
    refine hj.induct (P := (· ∈ comp G S X a)) (.refl h.left) fun u v hu _ huv hv => ?_
    refine comp_step hu huv hv.1 fun hvX => ?_
    by_cases hvx : v = x
    · exact hno u hu (hvx ▸ huv)
    · exact hv.2 ⟨hvX, hvx⟩
  exact (this.symm.subset hx).2 rfl

/-- Two vertices of `X` are joined by a shortest path with inner vertices in the component. -/
lemma through {S X : Set V} {a b x y : V} (h : MinSep G S a b X) (hx : x ∈ X) (hy : y ∈ X) :
    ∃ p : G.Walk x y, p.IsPath ∧ (∀ z ∈ p.support, z = x ∨ z = y ∨ z ∈ comp G S X a) ∧
      ∀ u ∈ p.support, ∀ v ∈ p.support, G.Adj u v → s(u, v) ∈ p.edges := by
  obtain ⟨u, hu, hux⟩ := has_neighbour h hx
  obtain ⟨v, hv, hvy⟩ := has_neighbour h hy
  have hin : ∀ w ∈ comp G S X a, Joined G.Adj (comp G S X a) a w := fun w hw =>
    (hw.induct (P := fun w => w ∈ comp G S X a ∧ Joined G.Adj (comp G S X a) a w)
      ⟨.refl hw.1, .refl (.refl hw.1)⟩ fun s t ih _ hst ht =>
        have := comp_step ih.1 hst ht.1 ht.2
        ⟨this, ih.2.step hst this⟩).2
  let C : Set V := {z | z = x ∨ z = y ∨ z ∈ comp G S X a}
  have hj : Joined G.Adj C u v := (((hin u hu).symm fun _ _ e => e.symm).trans (hin v hv)).mono
    (fun _ _ e => e) fun z hz => Or.inr (Or.inr hz)
  have hj' : Joined G.Adj C x y :=
    ((Joined.single (Or.inl rfl) hux.symm (Or.inr (Or.inr hu))).trans hj).step hvy (Or.inr (Or.inl rfl))
  exact shortest hj'

lemma two_le_length {x y : V} (hxy : x ≠ y) (hn : ¬ G.Adj x y) (p : G.Walk x y) : 2 ≤ p.length := by
  cases p with
  | nil => exact absurd rfl hxy
  | cons h q => cases q with
    | nil => exact absurd h hn
    | cons k q => simp

/-- Step 1. In a chordal graph a smallest separating set is complete. -/
lemma step1 (hG : IsChordal G) {S X : Set V} {a b : V} (h : MinSep G S a b X) :
    G.IsClique X := by
  intro x hx y hy hxy
  by_contra hn
  obtain ⟨P, hP, hPA, hPc⟩ := through h hx hy
  obtain ⟨Q, hQ, hQB, hQc⟩ := through h.symm hx hy
  have hP2 := two_le_length hxy hn P
  have hQ2 := two_le_length hxy hn Q
  -- the two components are disjoint, not in `X`, and no edge leads from one to the other
  have hAX : ∀ {c z}, z ∈ comp G S X c → z ∉ X := fun hz => hz.right.2
  have hAB : ∀ z, z ∈ comp G S X a → z ∉ comp G S X b := fun z h1 h2 =>
    h.sep (h1.trans (h2.symm fun _ _ e => e.symm))
  have hedge : ∀ u v, u ∈ comp G S X a → v ∈ comp G S X b → ¬ G.Adj u v := fun u v hu hv huv =>
    hAB v (comp_step hu huv hv.right.1 hv.right.2) hv
  -- together they form a cycle
  have hC : (P.append Q.reverse).IsCycle := by
    cases P with
    | nil => exact absurd rfl hxy
    | @cons _ z _ k P =>
      obtain ⟨hP', hxP⟩ := (Walk.cons_isPath_iff _ _).mp hP
      have hzA : z ∈ comp G S X a := by
        rcases hPA z (by simp) with h | h | h
        · exact absurd h k.ne'
        · exact absurd (h ▸ k) hn
        · exact h
      have hzQ : z ∉ Q.support := fun h => by
        rcases hQB z h with h | h | h
        · exact k.ne' h
        · exact hn (h ▸ k)
        · exact hAB z hzA h
      rw [Walk.cons_append, Walk.cons_isCycle_iff, Walk.isPath_append]
      refine ⟨⟨hP', hQ.reverse.tail, fun w hw hw' => ?_⟩, fun he => ?_⟩
      · have hw1 : w ∈ Q.support := by simpa using List.mem_of_mem_tail hw'
        have hwy : w ≠ y := by
          rintro rfl
          have := hQ.reverse.support_nodup
          rw [← Walk.cons_tail_support] at this
          exact (List.nodup_cons.mp this).1 hw'
        have hwx : w ≠ x := by rintro rfl; exact hxP hw
        have h1 := ((hPA w (by simp [hw])).resolve_left hwx).resolve_left hwy
        have h2 := ((hQB w hw1).resolve_left hwx).resolve_left hwy
        exact hAB w h1 h2
      · rw [Walk.edges_append, List.mem_append, Walk.edges_reverse, List.mem_reverse] at he
        rcases he with he | he
        · exact hxP (P.fst_mem_support_of_mem_edges he)
        · exact hzQ (Q.snd_mem_support_of_mem_edges he)
  -- and this cycle has no chord
  obtain ⟨u, hu, v, hv, huv, he⟩ := hG x _ hC (by rw [Walk.length_append, Walk.length_reverse]; omega)
  rw [Walk.edges_append, List.mem_append, Walk.edges_reverse, List.mem_reverse, not_or] at he
  rw [Walk.mem_support_append_iff, Walk.support_reverse, List.mem_reverse] at hu hv
  have hxy' : ∀ z, z = x ∨ z = y → z ∈ P.support ∧ z ∈ Q.support := by
    rintro z (rfl | rfl) <;> simp
  by_cases hP' : u ∈ P.support ∧ v ∈ P.support
  · exact he.1 (hPc u hP'.1 v hP'.2 huv)
  by_cases hQ' : u ∈ Q.support ∧ v ∈ Q.support
  · exact he.2 (hQc u hQ'.1 v hQ'.2 huv)
  have hA : ∀ z ∈ P.support, z ∉ Q.support → z ∈ comp G S X a := fun z h1 h2 => by
    rcases hPA z h1 with h | h | h
    · exact absurd (hxy' z (Or.inl h)).2 h2
    · exact absurd (hxy' z (Or.inr h)).2 h2
    · exact h
  have hB : ∀ z ∈ Q.support, z ∉ P.support → z ∈ comp G S X b := fun z h1 h2 => by
    rcases hQB z h1 with h | h | h
    · exact absurd (hxy' z (Or.inl h)).1 h2
    · exact absurd (hxy' z (Or.inr h)).1 h2
    · exact h
  rcases hu with hu | hu <;> rcases hv with hv | hv
  · exact hP' ⟨hu, hv⟩
  · exact hedge u v (hA u hu fun h => hQ' ⟨h, hv⟩) (hB v hv fun h => hP' ⟨hu, h⟩) huv
  · exact hedge v u (hA v hv fun h => hQ' ⟨hu, h⟩) (hB u hu fun h => hP' ⟨h, hv⟩) huv.symm
  · exact hQ' ⟨hu, hv⟩

lemma exists_minSep [Finite V] {S : Set V} {a b : V} (ha : a ∈ S) (hb : b ∈ S) (hab : a ≠ b)
    (hn : ¬ G.Adj a b) : ∃ X, MinSep G S a b X := by
  classical
  have hex : ∃ n, ∃ X : Set V, (X ⊆ S ∧ a ∉ X ∧ b ∉ X ∧ ¬ Joined G.Adj (S \ X) a b) ∧
      X.ncard = n := by
    refine ⟨_, S \ {a, b}, ⟨Set.sdiff_subset, by simp, by simp, fun h => ?_⟩, rfl⟩
    refine hab (h.induct (P := (· = a)) rfl ?_).symm
    rintro u v rfl _ huv ⟨hv, hv'⟩
    have : v = u ∨ v = b := by by_contra h; exact hv' ⟨hv, by simpa using h⟩
    exact this.resolve_right fun e => hn (e ▸ huv)
  obtain ⟨X, ⟨h1, h2, h3, h4⟩, hX⟩ := Nat.find_spec hex
  refine ⟨X, h1, ⟨ha, h2⟩, ⟨hb, h3⟩, h4, fun Y hY hj => ?_⟩
  exact Set.eq_of_subset_of_ncard_le hY (hX ▸ Nat.find_min' hex
    ⟨Y, ⟨hY.trans h1, fun h => h2 (hY h), fun h => h3 (hY h), hj⟩, rfl⟩) (Set.toFinite _)

/-- Step 2. The subgraph of a chordal graph induced by `S` is complete, or it has two simplicial
vertices that are not neighbours. -/
lemma step2 [Finite V] (hG : IsChordal G) (n : ℕ) : ∀ S : Set V, S.ncard = n →
    G.IsClique S ∨ ∃ s s', SimpIn G S s ∧ SimpIn G S s' ∧ s ≠ s' ∧ ¬ G.Adj s s' := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro S hn
  by_cases hS : G.IsClique S
  · exact Or.inl hS
  right
  obtain ⟨a, ha, b, hb, hab, hadj⟩ : ∃ a ∈ S, ∃ b ∈ S, a ≠ b ∧ ¬ G.Adj a b := by
    by_contra! h; exact hS fun a ha b hb hab => h a ha b hb hab
  obtain ⟨X, hX⟩ := exists_minSep ha hb hab hadj
  -- a simplicial vertex in the component of `a`
  have half : ∀ a b, MinSep G S a b X → ∃ s ∈ comp G S X a, SimpIn G S s := by
    intro a b hX
    have hsub : comp G S X a ∪ X ⊆ S := by
      rintro v (h | h)
      · exact h.right.1
      · exact hX.sub h
    have hlt : (comp G S X a ∪ X).ncard < n := by
      rw [← hn]
      refine Set.ncard_lt_ncard ((Set.ssubset_iff_of_subset hsub).mpr ⟨b, hX.right.1, ?_⟩)
        (Set.toFinite _)
      rintro (h | h)
      · exact hX.sep h
      · exact hX.right.2 h
    obtain ⟨s, hs, hs'⟩ : ∃ s ∈ comp G S X a, SimpIn G (comp G S X a ∪ X) s := by
      rcases ih _ hlt _ rfl with h | ⟨s, s', h1, h2, h3, h4⟩
      · exact ⟨a, .refl hX.left, Or.inl (.refl hX.left), clique_mono h fun _ hu => hu.1⟩
      · rcases h1.1 with h | h
        · exact ⟨s, h, h1⟩
        · rcases h2.1 with h' | h'
          · exact ⟨s', h', h2⟩
          · exact absurd (step1 hG hX h h' h3) h4
    -- all neighbours of `s` are in the smaller part
    refine ⟨s, hs, hs.right.1, clique_mono hs'.2 fun u hu => ⟨?_, hu.2⟩⟩
    by_cases huX : u ∈ X
    · exact Or.inr huX
    · exact Or.inl (comp_step hs hu.2 hu.1 huX)
  obtain ⟨s, hs, h1⟩ := half a b hX
  obtain ⟨s', hs', h2⟩ := half b a hX.symm
  refine ⟨s, s', h1, h2, ?_, fun h => ?_⟩
  · rintro rfl; exact hX.sep (hs.trans (hs'.symm fun _ _ e => e.symm))
  · exact hX.sep ((comp_step hs h hs'.right.1 hs'.right.2).trans (hs'.symm fun _ _ e => e.symm))

/-- Step 3, (a) implies (b). -/
lemma a_to_b [Finite V] (hG : IsChordal G) : HasSimplicial G := by
  rintro S ⟨v, hv⟩
  rcases step2 hG _ S rfl with h | ⟨s, _, h, -⟩
  · exact ⟨⟨v, hv⟩, (simpIn_iff _).mpr ⟨hv, clique_mono h fun _ hu => hu.1⟩⟩
  · exact ⟨⟨s, h.1⟩, (simpIn_iff _).mpr h⟩

/-- Step 3, (b) implies (c): take away one simplicial vertex after another. -/
lemma b_to_c [Finite V] (h : HasSimplicial G) : HasOrder G := by
  classical
  have := Fintype.ofFinite V
  have key : ∀ (n : ℕ) (S : Set V), S.ncard = n → ∃ r : V → ℕ, Set.InjOn r S ∧
      ∀ v ∈ S, G.IsClique {u | u ∈ S ∧ G.Adj v u ∧ r v < r u} := by
    intro n
    induction n with
    | zero =>
      intro S hS
      obtain rfl := (Set.ncard_eq_zero (Set.toFinite _)).mp hS
      exact ⟨fun _ => 0, by simp, by simp⟩
    | succ n ih =>
      intro S hS
      obtain ⟨⟨v, hv⟩, hs⟩ := h S (Set.nonempty_of_ncard_ne_zero (by omega))
      rw [simpIn_iff] at hs
      obtain ⟨r, hr, hc⟩ := ih (S \ {v}) (by
        have := Set.ncard_sdiff_singleton_add_one hv (Set.toFinite S); omega)
      refine ⟨fun u => if u = v then 0 else r u + 1, fun a ha b hb e => ?_, fun u hu => ?_⟩
      · by_cases h1 : a = v <;> by_cases h2 : b = v <;> simp only [h1, h2, ite_true, ite_false] at e
        · exact h1.trans h2.symm
        · omega
        · omega
        · exact hr ⟨ha, h1⟩ ⟨hb, h2⟩ (by omega)
      · by_cases huv : u = v
        · subst huv; exact clique_mono hs.2 fun w hw => ⟨hw.1, hw.2.1⟩
        · refine clique_mono (hc u ⟨hu, huv⟩) ?_
          rintro w ⟨h1, h2, h3⟩
          simp only [huv, ite_false] at h3
          by_cases hw : w = v
          · simp [hw] at h3
          · simp only [hw, ite_false] at h3
            exact ⟨⟨h1, hw⟩, h2, by omega⟩
  obtain ⟨r, hr, hc⟩ := key _ Set.univ rfl
  let _ : LinearOrder V := LinearOrder.lift' r fun a b e => hr trivial trivial e
  let e := Fintype.orderIsoFinOfCardEq V (Nat.card_eq_fintype_card (α := V)).symm
  refine ⟨e.toEquiv, fun i => clique_mono (hc (e i) trivial) ?_⟩
  rintro u ⟨h1, j, hij, rfl⟩
  exact ⟨trivial, h1, show e i < e j from e.lt_iff_lt.mpr hij⟩

lemma length_one {s t : V} {q : G.Walk s t} (hq : q.IsPath) (he : s(s, t) ∈ q.edges) :
    q.length = 1 := by
  cases q with
  | nil => simp at he
  | @cons _ z _ h q =>
    obtain ⟨hq', hs⟩ := (Walk.cons_isPath_iff _ _).mp hq
    rcases List.mem_cons.mp (by simpa only [Walk.edges_cons] using he) with he | he
    · obtain rfl : t = z := by
        rcases Sym2.eq_iff.mp he with ⟨-, h1⟩ | ⟨h1, -⟩
        · exact h1
        · exact absurd h1 h.ne
      rw [(Walk.isPath_iff_nil.mp hq').eq_nil]; rfl
    · exact absurd (q.fst_mem_support_of_mem_edges he) hs

/-- Step 3, (c) implies (a): look at the first vertex of a cycle. -/
lemma c_to_a (h : HasOrder G) : IsChordal G := by
  classical
  obtain ⟨e, he⟩ := h
  intro x c hc hlen
  -- the vertex `w` of the cycle with the smallest index
  obtain ⟨w, hw, hmin⟩ := c.support.toFinset.exists_min_image e.symm ⟨x, by simp⟩
  rw [List.mem_toFinset] at hw
  have hmin' : ∀ z ∈ c.support, z ≠ w → e.symm w < e.symm z := fun z hz hne =>
    lt_of_le_of_ne (hmin z (List.mem_toFinset.mpr hz)) fun h => hne (e.symm.injective h).symm
  have key : ∀ D : G.Walk w w, D.IsCycle → D.length = c.length →
      (∀ z, z ∈ D.support ↔ z ∈ c.support) → (∀ f, f ∈ D.edges ↔ f ∈ c.edges) →
      ∃ a ∈ c.support, ∃ b ∈ c.support, G.Adj a b ∧ s(a, b) ∉ c.edges := by
    intro D hD hl hs hed
    cases D with
    | nil => exact absurd hD Walk.not_isCycle_nil
    | @cons _ s _ h p =>
      obtain ⟨hp, -⟩ := (Walk.cons_isCycle_iff _ _).mp hD
      obtain ⟨t, q, k, rfl⟩ : ∃ (t : V) (q : G.Walk s t) (k : G.Adj t w), p = q.concat k := by
        cases p with
        | nil => exact absurd rfl h.ne
        | cons h' p => obtain ⟨t, q, k, e⟩ := Walk.exists_cons_eq_concat h' p; exact ⟨t, q, k, e⟩
      obtain ⟨hq, hwq⟩ := (Walk.isPath_concat k).mp hp
      rw [Walk.length_cons, Walk.length_concat] at hl
      have hst : s ≠ t := by
        rintro rfl
        rw [(Walk.isPath_iff_nil.mp hq).eq_nil] at hl
        simp at hl; omega
      have hsc : s ∈ c.support := (hs s).mp (by simp [Walk.support_concat])
      have htc : t ∈ c.support := (hs t).mp (by simp [Walk.support_concat])
      -- the two neighbours of `w` have larger indices, so they are neighbours
      have hadj : G.Adj s t := by
        refine he (e.symm w) ⟨by simpa using h, e.symm s, hmin' s hsc h.ne', by simp⟩
          ⟨by simpa using k.symm, e.symm t, hmin' t htc k.ne, by simp⟩ hst
      refine ⟨s, hsc, t, htc, hadj, fun hf => ?_⟩
      rw [← hed, Walk.edges_cons, List.mem_cons, Walk.edges_concat, List.concat_eq_append,
        List.mem_append, List.mem_singleton] at hf
      rcases hf with hf | hf | hf
      · rcases Sym2.eq_iff.mp hf with ⟨h1, -⟩ | ⟨-, h1⟩
        · exact h.ne h1.symm
        · exact k.ne h1
      · have := length_one hq hf
        omega
      · rcases Sym2.eq_iff.mp hf with ⟨h1, -⟩ | ⟨h1, -⟩
        · exact hst h1
        · exact h.ne h1.symm
  exact key (c.rotate w hw) (hc.rotate hw) (c.length_rotate w hw)
    (fun z => c.mem_support_rotate_iff w hw) fun f => (c.rotate_edges w hw).mem_iff

/-- comb.minors.chordal.proof. For a finite graph the conditions (a) chordal, (b) every nonempty
induced subgraph has a simplicial vertex, (c) there is an order in which the later neighbours of
each vertex form a complete set, are equivalent. A chordal graph that is not complete has two
simplicial vertices that are not neighbours. -/
theorem chordal [Finite V] (G : SimpleGraph V) :
    (IsChordal G ↔ HasSimplicial G) ∧ (HasSimplicial G ↔ HasOrder G) ∧
    (IsChordal G → (∃ a b, a ≠ b ∧ ¬ G.Adj a b) →
      ∃ s s', Simplicial G s ∧ Simplicial G s' ∧ s ≠ s' ∧ ¬ G.Adj s s') := by
  refine ⟨⟨a_to_b, fun h => c_to_a (b_to_c h)⟩, ⟨b_to_c, fun h => a_to_b (c_to_a h)⟩, ?_⟩
  rintro hG ⟨a, b, hab, hn⟩
  rcases step2 hG _ Set.univ rfl with h | ⟨s, s', h1, h2, h3⟩
  · exact absurd (h trivial trivial hab) hn
  · exact ⟨s, s', clique_mono h1.2 fun _ hu => ⟨trivial, hu⟩, clique_mono h2.2 fun _ hu => ⟨trivial, hu⟩, h3⟩

end Arche.Lessons.GraphMinors.Chordal
