import Arche.Lessons.Matchings.HallInfinite
import Arche.Lessons.Next.N8Sizes.MissingSet
import Mathlib.Combinatorics.SimpleGraph.Metric
import Mathlib.Tactic

/-! Matchings between two sets of any size. Two disjoint sets are two types here, and a pair is an
element of the product. -/

namespace Arche.Lessons.Next.N7Pairs.Infinite
open Set

variable {A B : Type*}

/-- No two different pairs of `M` have a common element. -/
def IsMatching (M : Set (A × B)) : Prop :=
  ∀ x ∈ M, ∀ y ∈ M, x.1 = y.1 ∨ x.2 = y.2 → x = y

def CoversLeft (M : Set (A × B)) (S : Set A) : Prop := ∀ a ∈ S, ∃ b, (a, b) ∈ M
def CoversRight (M : Set (A × B)) (S : Set B) : Prop := ∀ b ∈ S, ∃ a, (a, b) ∈ M

lemma IsMatching.mono {M N : Set (A × B)} (h : IsMatching N) (l : M ⊆ N) : IsMatching M :=
  fun x hx y hy => h x (l hx) y (l hy)

/-- The pairs `(a, f a)` of an injective map form a matching. -/
lemma graph_matching {f : A → B} (hf : Function.Injective f) :
    IsMatching {x : A × B | x.2 = f x.1} := by
  rintro ⟨a, b⟩ h ⟨a', b'⟩ h' c
  change b = f a at h
  change b' = f a' at h'
  subst h h'
  have : a = a' := c.elim id fun e => hf e
  rw [this]

/-! ### The pieces of the overlay -/

/-- The elements of both sets, joined by the pairs in `F` and `G`. -/
def overlay (F G : Set (A × B)) : SimpleGraph (A ⊕ B) :=
  SimpleGraph.fromRel fun x y => ∃ a b, (a, b) ∈ F ∪ G ∧ x = .inl a ∧ y = .inr b

lemma overlay_lr {F G : Set (A × B)} {a : A} {b : B} :
    (overlay F G).Adj (.inl a) (.inr b) ↔ (a, b) ∈ F ∨ (a, b) ∈ G := by
  simp [overlay]

lemma overlay_ll {F G : Set (A × B)} {a a' : A} : ¬ (overlay F G).Adj (.inl a) (.inl a') := by
  simp [overlay]

lemma overlay_rr {F G : Set (A × B)} {b b' : B} : ¬ (overlay F G).Adj (.inr b) (.inr b') := by
  simp [overlay]

/-- The last pair on a shortest way. -/
lemma last_step {V : Type*} {H : SimpleGraph V} {u v : V} (r : H.Reachable u v) (ne : v ≠ u) :
    ∃ w, H.Adj w v ∧ H.Reachable u w ∧ H.dist u w < H.dist u v := by
  obtain ⟨w, hw⟩ := r.symm.exists_walk_length_eq_dist
  cases w with
  | nil => exact (ne rfl).elim
  | @cons _ x _ h t =>
    refine ⟨x, h.symm, t.reachable.symm, ?_⟩
    have := SimpleGraph.dist_le t
    rw [SimpleGraph.Walk.length_cons] at hw
    rw [SimpleGraph.dist_comm, SimpleGraph.dist_comm (u := u) (v := v)]
    omega

/-- On a shortest way from an `a` in no pair of `G`, the pairs of `F` and `G` alternate: the way
comes to each `b` by a pair of `F`, and back to each other `a'` by a pair of `G`. -/
lemma alternate {F G : Set (A × B)} (hF : IsMatching F) (hG : IsMatching G) {a : A}
    (ha : ∀ b, (a, b) ∉ G) (n : ℕ) : ∀ v, (overlay F G).Reachable (.inl a) v →
      (overlay F G).dist (.inl a) v = n →
      (∀ b, v = .inr b → ∃ a', (a', b) ∈ F ∧ (overlay F G).dist (.inl a) (.inl a') < n) ∧
      (∀ a', v = .inl a' → a' = a ∨
        ∃ b, (a', b) ∈ G ∧ (overlay F G).dist (.inl a) (.inr b) < n) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro v r hn
    constructor
    · rintro b rfl
      obtain ⟨w, adj, rw, lt⟩ := last_step r (by simp)
      rcases w with a' | b'
      · rcases overlay_lr.mp adj with f | g
        · exact ⟨a', f, hn ▸ lt⟩
        · rcases (ih _ (hn ▸ lt) _ rw rfl).2 a' rfl with rfl | ⟨b', g', lt'⟩
          · exact (ha b g).elim
          · obtain ⟨-, rfl⟩ := Prod.mk.inj (hG _ g _ g' (.inl rfl))
            omega
      · exact (overlay_rr adj).elim
    · rintro a' rfl
      by_cases e : a' = a
      · exact .inl e
      obtain ⟨w, adj, rw, lt⟩ := last_step r (by simpa using e)
      rcases w with a'' | b
      · exact (overlay_ll adj).elim
      · rcases overlay_lr.mp adj.symm with f | g
        · obtain ⟨a'', f', lt'⟩ := (ih _ (hn ▸ lt) _ rw rfl).1 b rfl
          obtain ⟨rfl, -⟩ := Prod.mk.inj (hF _ f _ f' (.inr rfl))
          omega
        · exact .inr ⟨b, g, hn ▸ lt⟩

/-- The first part: a matching for `A₀` and one for `B₀` give one for both. -/
lemma both {E F G : Set (A × B)} {A₀ : Set A} {B₀ : Set B} (hFE : F ⊆ E) (hF : IsMatching F)
    (cF : CoversLeft F A₀) (hGE : G ⊆ E) (hG : IsMatching G) (cG : CoversRight G B₀) :
    ∃ M ⊆ E, IsMatching M ∧ CoversLeft M A₀ ∧ CoversRight M B₀ := by
  -- Remove the pairs that are not needed.
  wlog trim : (∀ x ∈ F, x.1 ∈ A₀) ∧ ∀ x ∈ G, x.2 ∈ B₀ generalizing F G
  · refine this (F := {x ∈ F | x.1 ∈ A₀}) (G := {x ∈ G | x.2 ∈ B₀}) (fun x h => hFE h.1)
      (hF.mono fun x h => h.1) (fun a h => ?_) (fun x h => hGE h.1) (hG.mono fun x h => h.1)
      (fun b h => ?_) ⟨fun x h => h.2, fun x h => h.2⟩
    · obtain ⟨b, hb⟩ := cF a h
      exact ⟨b, hb, h⟩
    · obtain ⟨a, ha⟩ := cG b h
      exact ⟨a, ha, h⟩
  -- Step 1. The pieces.
  let piece : A ⊕ B → (overlay F G).ConnectedComponent := (overlay F G).connectedComponentMk
  have joined {a b} (h : (a, b) ∈ F ∨ (a, b) ∈ G) : piece (.inl a) = piece (.inr b) :=
    SimpleGraph.ConnectedComponent.sound (overlay_lr.mpr h).reachable
  -- `G` is good enough in the piece `K`.
  let Good (K : (overlay F G).ConnectedComponent) : Prop :=
    ∀ a ∈ A₀, piece (.inl a) = K → ∃ b, (a, b) ∈ G
  -- Step 2. Otherwise `F` covers all elements of `B` in the piece.
  have step2 (K) (h : ¬ Good K) (b : B) (hb : piece (.inr b) = K) : ∃ a, (a, b) ∈ F := by
    simp only [Good, not_forall] at h
    obtain ⟨a, -, ha, no⟩ := h
    have r : (overlay F G).Reachable (.inl a) (.inr b) :=
      SimpleGraph.ConnectedComponent.exact (ha.trans hb.symm)
    obtain ⟨a', f, -⟩ := (alternate hF hG (fun b h => no ⟨b, h⟩) _ _ r rfl).1 b rfl
    exact ⟨a', f⟩
  -- Step 3. Take in each piece the pairs of `G` or those of `F`.
  let M : Set (A × B) := {x | (Good (piece (.inl x.1)) ∧ x ∈ G) ∨ (¬ Good (piece (.inl x.1)) ∧ x ∈ F)}
  have same {x y : A × B} (hx : x ∈ M) (hy : y ∈ M) (c : x.1 = y.1 ∨ x.2 = y.2) :
      piece (.inl x.1) = piece (.inl y.1) := by
    rcases c with c | c
    · rw [c]
    · rw [joined (b := x.2) (hx.elim (fun h => .inr h.2) fun h => .inl h.2),
        joined (b := y.2) (hy.elim (fun h => .inr h.2) fun h => .inl h.2), c]
  refine ⟨M, ?_, ?_, ?_, ?_⟩
  · rintro x (⟨-, h⟩ | ⟨-, h⟩)
    · exact hGE h
    · exact hFE h
  · intro x hx y hy c
    have e := same hx hy c
    rcases hx with ⟨gx, hx⟩ | ⟨gx, hx⟩ <;> rcases hy with ⟨gy, hy⟩ | ⟨gy, hy⟩
    · exact hG x hx y hy c
    · exact (gy (e ▸ gx)).elim
    · exact (gx (e ▸ gy)).elim
    · exact hF x hx y hy c
  · intro a ha
    by_cases g : Good (piece (.inl a))
    · obtain ⟨b, hb⟩ := g a ha rfl
      exact ⟨b, .inl ⟨g, hb⟩⟩
    · obtain ⟨b, hb⟩ := cF a ha
      exact ⟨b, .inr ⟨g, hb⟩⟩
  · intro b hb
    by_cases g : Good (piece (.inr b))
    · obtain ⟨a, ha⟩ := cG b hb
      exact ⟨a, .inl ⟨by rwa [joined (.inr ha)], ha⟩⟩
    · obtain ⟨a, ha⟩ := step2 _ g b rfl
      exact ⟨a, .inr ⟨by rwa [joined (.inl ha)], ha⟩⟩

/-- A matching that covers all elements of both sets is a bijection. -/
lemma bijection {M : Set (A × B)} (h : IsMatching M) (l : CoversLeft M univ)
    (r : CoversRight M univ) : ∃ f : A → B, Function.Bijective f ∧ ∀ a, (a, f a) ∈ M := by
  choose f hf using fun a => l a (mem_univ a)
  refine ⟨f, ⟨fun a a' e => ?_, fun b => ?_⟩, hf⟩
  · exact congrArg Prod.fst (h _ (hf a) _ (hf a') (.inr e))
  · obtain ⟨a, ha⟩ := r b (mem_univ b)
    exact ⟨a, congrArg Prod.snd (h _ (hf a) _ ha (.inl rfl))⟩

/-- comb.pairs.both-sides.proof. Both claims. -/
theorem bothSides :
    (∀ (E : Set (A × B)) (A₀ : Set A) (B₀ : Set B),
      (∃ F ⊆ E, IsMatching F ∧ CoversLeft F A₀) → (∃ G ⊆ E, IsMatching G ∧ CoversRight G B₀) →
      ∃ M ⊆ E, IsMatching M ∧ CoversLeft M A₀ ∧ CoversRight M B₀) ∧
    ∀ (f : A → B) (g : B → A), Function.Injective f → Function.Injective g →
      ∃ h : A → B, Function.Bijective h ∧ ∀ a, h a = f a ∨ g (h a) = a := by
  refine ⟨fun E A₀ B₀ ⟨F, h₁, h₂, h₃⟩ ⟨G, h₄, h₅, h₆⟩ => both h₁ h₂ h₃ h₄ h₅ h₆,
    fun f g hf hg => ?_⟩
  -- Step 4.
  let F : Set (A × B) := {x | x.2 = f x.1}
  let G : Set (A × B) := {x | x.1 = g x.2}
  have mF : IsMatching F := graph_matching hf
  have mG : IsMatching G := by
    exact fun x hx y hy c => Prod.swap_injective (graph_matching hg _ hx _ hy c.symm)
  obtain ⟨M, hM, m, l, r⟩ := both (E := F ∪ G) (A₀ := univ) (B₀ := univ) subset_union_left mF
    (fun a _ => ⟨f a, rfl⟩) subset_union_right mG (fun b _ => ⟨g b, rfl⟩)
  obtain ⟨h, bij, hh⟩ := bijection m l r
  exact ⟨h, bij, fun a => (hM (hh a)).imp id fun e => Eq.symm e⟩

/-! ### Regular graphs -/

/-- Step 1 for one side: count the pairs with an element in a finite set. -/
lemma one_side {k : ℕ} (hk : 1 ≤ k) {E : Set (A × B)} (hA : ∀ a, {x ∈ E | x.1 = a}.ncard = k)
    (hB : ∀ b, {x ∈ E | x.2 = b}.ncard = k) :
    ∃ F ⊆ E, IsMatching F ∧ CoversLeft F univ := by
  classical
  have finA a : {x ∈ E | x.1 = a}.Finite := finite_of_ncard_pos (by rw [hA]; omega)
  have finB b : {x ∈ E | x.2 = b}.Finite := finite_of_ncard_pos (by rw [hB]; omega)
  let N (a : A) : Finset B := (finA a).toFinset.image Prod.snd
  have hall (S : Finset A) : S.card ≤ (S.biUnion N).card := by
    refine Nat.le_of_mul_le_mul_left (?_ : k * S.card ≤ k * (S.biUnion N).card) hk
    let P : Finset (A × B) := S.biUnion fun a => (finA a).toFinset
    calc k * S.card = ∑ a ∈ S, (finA a).toFinset.card := by
          simp [← ncard_eq_toFinset_card, hA, mul_comm]
      _ = P.card := by
          refine (Finset.card_biUnion fun a _ a' _ ne => ?_).symm
          refine Finset.disjoint_left.mpr ?_
          intro x hx hx'
          simp only [Finite.mem_toFinset, mem_ofPred_eq] at hx hx'
          exact ne (hx.2.symm.trans hx'.2)
      _ ≤ ((S.biUnion N).biUnion fun b => (finB b).toFinset).card := by
          refine Finset.card_le_card fun x hx => ?_
          obtain ⟨a, ha, hx⟩ := Finset.mem_biUnion.mp hx
          have hE : x ∈ E := ((finA a).mem_toFinset.mp hx).1
          refine Finset.mem_biUnion.mpr ⟨x.2, Finset.mem_biUnion.mpr ⟨a, ha, ?_⟩, ?_⟩
          · exact Finset.mem_image_of_mem _ hx
          · exact (finB _).mem_toFinset.mpr ⟨hE, rfl⟩
      _ ≤ ∑ b ∈ S.biUnion N, (finB b).toFinset.card := Finset.card_biUnion_le
      _ = k * (S.biUnion N).card := by simp [← ncard_eq_toFinset_card, hB, mul_comm]
  obtain ⟨f, inj, mem⟩ := Matchings.HallInfinite.compactMatching N hall
  refine ⟨{x | x.2 = f x.1}, ?_, graph_matching inj, fun a _ => ⟨f a, rfl⟩⟩
  · rintro ⟨a, c⟩ h
    change c = f a at h
    subst h
    obtain ⟨⟨a', b⟩, hx, e⟩ := Finset.mem_image.mp (mem a)
    obtain ⟨hE, rfl⟩ := (finA a).mem_toFinset.mp hx
    change b = f a' at e
    exact e ▸ hE

/-- comb.pairs.regular-infinite.proof. -/
theorem regularInfinite (k : ℕ) (hk : 1 ≤ k) (E : Set (A × B))
    (hA : ∀ a, {x ∈ E | x.1 = a}.ncard = k) (hB : ∀ b, {x ∈ E | x.2 = b}.ncard = k) :
    ∃ f : A → B, Function.Bijective f ∧ ∀ a, (a, f a) ∈ E := by
  -- Step 1 for `B`: exchange the two sides.
  have swapped (P : A × B → Prop) :
      {x : B × A | x.swap ∈ E ∧ P x.swap}.ncard = {x ∈ E | P x}.ncard := by
    rw [← ncard_image_of_injective _ Prod.swap_injective]
    congr 1
    ext ⟨a, b⟩
    simp
  obtain ⟨G, hG, mG, cG⟩ := one_side hk (E := {x : B × A | x.swap ∈ E})
    (fun b => (swapped fun x => x.2 = b).trans (hB b))
    (fun a => (swapped fun x => x.1 = a).trans (hA a))
  -- Step 2.
  obtain ⟨M, hM, m, l, r⟩ := bothSides.1 E univ univ (one_side hk hA hB)
    ⟨{x | x.swap ∈ G}, fun x hx => hG hx,
      fun x hx y hy c => Prod.swap_injective (mG _ hx _ hy c.symm), fun b hb => cG b hb⟩
  obtain ⟨f, bij, hf⟩ := bijection m l r
  exact ⟨f, bij, fun a => hM (hf a)⟩

/-! ### The board without end -/

/-- A domino covers two squares that are neighbours in a row or in a column. -/
def IsDomino (D : Set (ℤ × ℤ)) : Prop :=
  ∃ i j, D = {(i, j), (i, j + 1)} ∨ D = {(i, j), (i + 1, j)}

/-- The dominoes in `T` cover exactly the squares in `R`, without overlap. -/
def Tiles (T : Set (Set (ℤ × ℤ))) (R : Set (ℤ × ℤ)) : Prop :=
  (∀ D ∈ T, IsDomino D) ∧ (∀ D ∈ T, ∀ D' ∈ T, ∀ x ∈ D, x ∈ D' → D = D') ∧ ⋃₀ T = R

/-- The first squares of the dominoes when `(0,0)` is missing: `(i,2m)` in the rows `i ≠ 0`, and
`(0,2m-1)` and `(0,-2m)` with `m ≥ 1` in the row `0`. -/
def First (x : ℤ × ℤ) : Prop :=
  (x.1 ≠ 0 ∧ ∃ m, x.2 = 2 * m) ∨ (x.1 = 0 ∧ ∃ m ≥ 1, x.2 = 2 * m - 1) ∨
    (x.1 = 0 ∧ ∃ m ≥ 1, x.2 = -(2 * m))

/-- The same dominoes, shifted by `s`. -/
def dominoes (s : ℤ × ℤ) : Set (Set (ℤ × ℤ)) :=
  {D | ∃ x, First x ∧ D = {(s.1 + x.1, s.2 + x.2), (s.1 + x.1, s.2 + x.2 + 1)}}

lemma dominoes_tile (s : ℤ × ℤ) : Tiles (dominoes s) {s}ᶜ := by
  refine ⟨?_, ?_, ?_⟩
  · rintro _ ⟨x, -, rfl⟩
    exact ⟨_, _, .inl rfl⟩
  · rintro _ ⟨⟨i, j⟩, h, rfl⟩ _ ⟨⟨i', j'⟩, h', rfl⟩ ⟨a, b⟩ hx hx'
    simp only [mem_insert_iff, mem_singleton_iff, Prod.mk.injEq] at hx hx'
    simp only [First] at h h'
    have e₁ : i = i' := by omega
    subst e₁
    have e₂ : j = j' := by
      rcases h with ⟨_, m, _⟩ | ⟨_, m, _, _⟩ | ⟨_, m, _, _⟩ <;>
      rcases h' with ⟨_, m', _⟩ | ⟨_, m', _, _⟩ | ⟨_, m', _, _⟩ <;> omega
    rw [e₂]
  · ext ⟨a, b⟩
    obtain ⟨s, t⟩ := s
    simp only [mem_sUnion, mem_compl_iff, mem_singleton_iff, Prod.mk.injEq]
    constructor
    · rintro ⟨_, ⟨⟨i, j⟩, h, rfl⟩, hx⟩ ⟨rfl, rfl⟩
      simp only [mem_insert_iff, mem_singleton_iff, Prod.mk.injEq] at hx
      simp only [First] at h
      rcases h with ⟨_, m, _⟩ | ⟨_, m, _, _⟩ | ⟨_, m, _, _⟩ <;> omega
    · intro ne
      have key (j : ℤ) (h : First (a - s, j)) (e : b = t + j ∨ b = t + j + 1) :
          ∃ D ∈ dominoes (s, t), (a, b) ∈ D := by
        refine ⟨_, ⟨_, h, rfl⟩, ?_⟩
        simp only [mem_insert_iff, mem_singleton_iff, Prod.mk.injEq]
        omega
      rcases Int.emod_two_eq_zero_or_one (b - t) with p | p
      · by_cases r : a - s = 0
        · by_cases pos : 0 < b - t
          · exact key (b - t - 1) (.inr (.inl ⟨r, (b - t) / 2, by omega, by omega⟩)) (by omega)
          · exact key (b - t) (.inr (.inr ⟨r, -((b - t) / 2), by omega, by omega⟩)) (by omega)
        · exact key (b - t) (.inl ⟨r, (b - t) / 2, by omega⟩) (by omega)
      · by_cases r : a - s = 0
        · by_cases pos : 0 < b - t
          · exact key (b - t) (.inr (.inl ⟨r, (b - t) / 2 + 1, by omega, by omega⟩)) (by omega)
          · exact key (b - t - 1) (.inr (.inr ⟨r, -((b - t) / 2), by omega, by omega⟩)) (by omega)
        · exact key (b - t - 1) (.inl ⟨r, (b - t) / 2, by omega⟩) (by omega)

/-- The colour of a square. -/
def colour (x : ℤ × ℤ) : ℤ := (x.1 + x.2) % 2

lemma infinite_colour (c : ℤ) (hc : c = 0 ∨ c = 1) : {x | colour x = c}.Infinite := by
  refine infinite_of_injective_forall_mem (f := fun n : ℕ => ((0 : ℤ), 2 * (n : ℤ) + c)) ?_ ?_
  · intro n m e
    simp only [Prod.mk.injEq] at e
    omega
  · intro n
    simp only [mem_ofPred_eq, colour]
    omega

/-- Two infinite sets of squares can be matched. -/
lemma match_infinite {S T : Set (ℤ × ℤ)} (hS : S.Infinite) (hT : T.Infinite) :
    ∃ f : S → T, Function.Bijective f := by
  have := hS.to_subtype
  have := hT.to_subtype
  obtain ⟨e⟩ := nonempty_equiv_of_countable (α := S) (β := T)
  exact ⟨e, e.bijective⟩

/-- x.comb.pairs.endless-board.solution. (a) The board without any one square is covered by the
dominoes of the first step, and the squares that are left of the colour of the missing square can be
matched with all squares of this colour and with all squares of the other colour. (b) The integers
and the sets of integers, with all pairs, are an example without a bijection. -/
theorem endlessBoard :
    (∀ s, Tiles (dominoes s) {s}ᶜ) ∧
    (∀ s : ℤ × ℤ,
      (∃ f : ↥({x | colour x = colour s} \ {s}) → {x | colour x = colour s},
        Function.Bijective f) ∧
      ∃ f : ↥({x | colour x = colour s} \ {s}) → {x | colour x = 1 - colour s},
        Function.Bijective f) ∧
    ((∀ a : ℤ, {x ∈ (univ : Set (ℤ × Set ℤ)) | x.1 = a}.Infinite) ∧
      (∀ b : Set ℤ, {x ∈ (univ : Set (ℤ × Set ℤ)) | x.2 = b}.Infinite) ∧
      ¬ ∃ f : ℤ → Set ℤ, Function.Bijective f) ∧
    ¬ ∀ (A B : Type) (E : Set (A × B)), (∀ a, {x ∈ E | x.1 = a}.Infinite) →
      (∀ b, {x ∈ E | x.2 = b}.Infinite) → ∃ f : A → B, Function.Bijective f ∧ ∀ a, (a, f a) ∈ E := by
  have left (a : ℤ) : {x ∈ (univ : Set (ℤ × Set ℤ)) | x.1 = a}.Infinite :=
    infinite_of_injective_forall_mem (f := fun n : ℤ => (a, ({n} : Set ℤ)))
      (fun n m e => singleton_injective (congrArg Prod.snd e)) fun n => ⟨mem_univ _, rfl⟩
  have right (b : Set ℤ) : {x ∈ (univ : Set (ℤ × Set ℤ)) | x.2 = b}.Infinite :=
    infinite_of_injective_forall_mem (f := fun n : ℤ => (n, b))
      (fun n m e => congrArg Prod.fst e) fun n => ⟨mem_univ _, rfl⟩
  have none : ¬ ∃ f : ℤ → Set ℤ, Function.Bijective f := by
    rintro ⟨f, hf⟩
    exact N8Sizes.MissingSet.missing_set.1 ℤ f (hf.2 _)
  refine ⟨dominoes_tile, fun s => ?_, ⟨left, right, none⟩, fun h => ?_⟩
  · have c : colour s = 0 ∨ colour s = 1 := by unfold colour; omega
    have i := (infinite_colour _ c).sdiff (finite_singleton s)
    exact ⟨match_infinite i (infinite_colour _ c), match_infinite i (infinite_colour _ (by omega))⟩
  · obtain ⟨f, hf, -⟩ := h ℤ (Set ℤ) univ left right
    exact none ⟨f, hf⟩

end Arche.Lessons.Next.N7Pairs.Infinite
