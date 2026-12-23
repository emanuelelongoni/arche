import Arche.Lessons.SurfaceWords.Discs

/-! Surfaces from polygons: the definitions of top.surfaces.words.

* `Word α`: a list of letters `(a, true)`, written `a`, and inverse letters `(a, false)`, written `a⁻¹`.
  This is the representation of Mathlib's `FreeGroup`: the word defines the element `FreeGroup.mk W`, and
  the inverse word is `FreeGroup.invRev W`. `IsWord W`: the word is not empty and each letter occurs
  exactly twice, with or without the exponent -1.
* `Gluing A S α`: a space `A` with paths (the sides, indexed by `S`) that have names in `α`.
  `G.Space` is the quotient of `A` in which the points with the same parameter on sides with the same name
  are glued.
* `poly W`: the closed unit disc whose border is divided into `W.length` equal sides. The side number `i`
  consists of the points `circ n (i + t)` with `0 ≤ t ≤ 1`; it is passed in the positive direction if its
  letter has no exponent and in the negative direction otherwise. `Surface W = (poly W).Space` is `|W|`.
* `G.OneCorner`: all ends of sides are glued to one point; `G.cnt p` is the number of the ends of sides
  that are glued to the point `p`. Each corner of a polygon is an end of two sides, so this is twice the
  number of the corners in the class `p`.

The definitions make sense for all words over any type of letters. What others need: `pt_eq_of` (same
name and same parameter give the same point), `Quot.lift` for maps out of `|W|`, `Iso.homeo` (a
homeomorphism that respects names and parameters gives one of the quotients), `collapse` (gluing in two
steps), `poly_rel` (the gluing of `|W|`), `oneCorner_poly` (the corners are the points `circ n i`). -/

open Set Topology
open Arche.Lessons.SurfaceWords.Discs
namespace Arche.Lessons.SurfaceWords.Words
noncomputable section

/-! ### Words -/

/-- A list of letters `(a, true)` and inverse letters `(a, false)`. -/
abbrev Word (α : Type*) := List (α × Bool)

/-- The inverse letter. -/
abbrev bar {α : Type*} (x : α × Bool) : α × Bool := (x.1, !x.2)

/-- The names of the letters in a word. -/
abbrev names {α : Type*} (W : Word α) : List α := W.map Prod.fst

/-- A word as in top.surfaces.words: not empty, and each letter that occurs in it occurs exactly twice. -/
def IsWord {α : Type*} [DecidableEq α] (W : Word α) : Prop :=
  W ≠ [] ∧ ∀ a ∈ names W, (names W).count a = 2

/-! ### Gluing sides with the same name -/

/-- A space with named paths. -/
structure Gluing (A S α : Type*) where
  letter : S → α
  path : S → unitInterval → A

namespace Gluing
variable {A B A' B' S T S' T' α β : Type*}

/-- Two points are glued if they have the same parameter on two sides with the same name. -/
def Rel (G : Gluing A S α) (p q : A) : Prop :=
  ∃ s s' t, G.letter s = G.letter s' ∧ p = G.path s t ∧ q = G.path s' t

/-- The glued space, with the quotient topology. -/
abbrev Space (G : Gluing A S α) := Quot G.Rel

/-- The point of the glued space. -/
abbrev pt (G : Gluing A S α) (p : A) : G.Space := Quot.mk G.Rel p

lemma pt_eq_of (G : Gluing A S α) {s s' : S} (h : G.letter s = G.letter s') (t : unitInterval) :
    G.pt (G.path s t) = G.pt (G.path s' t) := Quot.sound ⟨s, s', t, h, rfl, rfl⟩

/-- All ends of sides are glued to one point. -/
def OneCorner (G : Gluing A S α) : Prop :=
  ∃ p, ∀ s, G.pt (G.path s 0) = p ∧ G.pt (G.path s 1) = p

open Classical in
/-- The number of the ends of sides that are glued to `p`. -/
def cnt [Fintype S] (G : Gluing A S α) (p : G.Space) : ℕ :=
  ∑ s, ((if G.pt (G.path s 0) = p then 1 else 0) + if G.pt (G.path s 1) = p then 1 else 0)

/-- Several pieces with names from the same alphabet. -/
def sum (G : Gluing A S α) (H : Gluing B T α) : Gluing (A ⊕ B) (S ⊕ T) α where
  letter := Sum.elim G.letter H.letter
  path := Sum.elim (fun s t => Sum.inl (G.path s t)) fun s t => Sum.inr (H.path s t)

variable [TopologicalSpace A] [TopologicalSpace B] [TopologicalSpace A'] [TopologicalSpace B']

/-- A homeomorphism that respects the sides, their names and their parameters. -/
structure Iso (G : Gluing A S α) (H : Gluing B T α) where
  e : A ≃ₜ B
  σ : S ≃ T
  letter : ∀ s, H.letter (σ s) = G.letter s
  path : ∀ s t, H.path (σ s) t = e (G.path s t)

/-- The homeomorphism `E` of the glued spaces respects the sides and the numbers of their ends. -/
structure Match [Fintype S] [Fintype T] (G : Gluing A S α) (H : Gluing B T α)
    (E : G.Space ≃ₜ H.Space) : Prop where
  side : ∀ s s' t, G.letter s = H.letter s' → E (G.pt (G.path s t)) = H.pt (H.path s' t)
  cnt : ∀ p, G.cnt p = H.cnt (E p)

/-- The glued spaces are homeomorphic, and if in one of them all corners are one point, then in the other
one too. -/
def Equi (G : Gluing A S α) (H : Gluing B T β) : Prop :=
  Nonempty (G.Space ≃ₜ H.Space) ∧ (G.OneCorner ↔ H.OneCorner)

lemma Equi.refl (G : Gluing A S α) : G.Equi G := ⟨⟨Homeomorph.refl _⟩, Iff.rfl⟩
lemma Equi.symm {G : Gluing A S α} {H : Gluing B T β} (h : G.Equi H) : H.Equi G :=
  ⟨h.1.map Homeomorph.symm, h.2.symm⟩
lemma Equi.trans {γ : Type*} {G : Gluing A S α} {H : Gluing B T β} {K : Gluing A' S' γ}
    (h : G.Equi H) (k : H.Equi K) : G.Equi K :=
  ⟨h.1.elim fun e => k.1.map e.trans, h.2.trans k.2⟩

/-- Isomorphisms of the pieces. -/
def Iso.sum {G : Gluing A S α} {H : Gluing B T α} {G' : Gluing A' S' α} {H' : Gluing B' T' α}
    (i : Iso G G') (j : Iso H H') : Iso (G.sum H) (G'.sum H') where
  e := i.e.sumCongr j.e
  σ := Equiv.sumCongr i.σ j.σ
  letter := by
    rintro (s | s)
    exacts [i.letter s, j.letter s]
  path := by
    rintro (s | s) t
    exacts [congrArg Sum.inl (i.path s t), congrArg Sum.inr (j.path s t)]

def Iso.refl (G : Gluing A S α) : Iso G G :=
  ⟨Homeomorph.refl _, Equiv.refl _, fun _ => rfl, fun _ _ => rfl⟩

def Iso.trans {K : Gluing A' S' α} {G : Gluing A S α} {H : Gluing B T α} (i : Iso G H) (j : Iso H K) :
    Iso G K where
  e := i.e.trans j.e
  σ := i.σ.trans j.σ
  letter s := (j.letter _).trans (i.letter s)
  path s t := (j.path _ _).trans (congrArg j.e (i.path s t))

/-- A homeomorphism of the pieces that respects the gluing gives a homeomorphism of the glued spaces. -/
def homeo {G : Gluing A S α} {H : Gluing B T β} (e : A ≃ₜ B)
    (h : ∀ p q, G.Rel p q → H.Rel (e p) (e q)) (h' : ∀ p q, H.Rel p q → G.Rel (e.symm p) (e.symm q)) :
    G.Space ≃ₜ H.Space where
  toFun := Quot.map e h
  invFun := Quot.map e.symm h'
  left_inv p := by
    induction p using Quot.inductionOn with
    | h p => exact congrArg (Quot.mk _) (e.symm_apply_apply p)
  right_inv p := by
    induction p using Quot.inductionOn with
    | h p => exact congrArg (Quot.mk _) (e.apply_symm_apply p)
  continuous_toFun := continuous_quot_lift _ (continuous_quot_mk.comp e.continuous)
  continuous_invFun := continuous_quot_lift _ (continuous_quot_mk.comp e.symm.continuous)

/-- The homeomorphism of the glued spaces. -/
def Iso.homeo {G : Gluing A S α} {H : Gluing B T α} (i : Iso G H) : G.Space ≃ₜ H.Space :=
  Gluing.homeo i.e
    (by
      rintro p q ⟨s, s', t, h, rfl, rfl⟩
      exact ⟨i.σ s, i.σ s', t, by rw [i.letter, i.letter, h], (i.path s t).symm, (i.path s' t).symm⟩)
    (by
      rintro p q ⟨s, s', t, h, rfl, rfl⟩
      obtain ⟨s, rfl⟩ := i.σ.surjective s
      obtain ⟨s', rfl⟩ := i.σ.surjective s'
      rw [i.letter, i.letter] at h
      exact ⟨s, s', t, h, by rw [i.path, i.e.symm_apply_apply], by rw [i.path, i.e.symm_apply_apply]⟩)

lemma Iso.homeo_mk {G : Gluing A S α} {H : Gluing B T α} (i : Iso G H) (p : A) :
    i.homeo (G.pt p) = H.pt (i.e p) := rfl

lemma Iso.match [Fintype S] [Fintype T] {G : Gluing A S α} {H : Gluing B T α} (i : Iso G H) :
    Match G H i.homeo where
  side s s' t h := by
    rw [i.homeo_mk, ← i.path]
    exact H.pt_eq_of ((i.letter s).trans h) t
  cnt p := by
    classical
    unfold Gluing.cnt
    refine Fintype.sum_equiv i.σ _ _ fun s => ?_
    have key (t : unitInterval) : H.pt (H.path (i.σ s) t) = i.homeo p ↔ G.pt (G.path s t) = p := by
      rw [i.path, ← i.homeo_mk, i.homeo.injective.eq_iff]
    exact congrArg₂ _ (if_congr (key 0).symm rfl rfl) (if_congr (key 1).symm rfl rfl)

/-- A homeomorphism of the glued spaces that carries ends of sides to ends of sides in both directions. -/
lemma equi_of {G : Gluing A S α} {H : Gluing B T β} (E : G.Space ≃ₜ H.Space)
    (h : ∀ s, (∃ t, E (G.pt (G.path s 0)) = H.pt (H.path t 0) ∨ E (G.pt (G.path s 0)) = H.pt (H.path t 1)) ∧
      ∃ t, E (G.pt (G.path s 1)) = H.pt (H.path t 0) ∨ E (G.pt (G.path s 1)) = H.pt (H.path t 1))
    (h' : ∀ t, ∃ s, (E (G.pt (G.path s 0)) = H.pt (H.path t 0) ∧ E (G.pt (G.path s 1)) = H.pt (H.path t 1))
      ∨ (E (G.pt (G.path s 1)) = H.pt (H.path t 0) ∧ E (G.pt (G.path s 0)) = H.pt (H.path t 1))) :
    G.Equi H := by
  refine ⟨⟨E⟩, ?_, ?_⟩
  · rintro ⟨p, hp⟩
    refine ⟨E p, fun t => ?_⟩
    obtain ⟨s, ⟨h0, h1⟩ | ⟨h0, h1⟩⟩ := h' t
    · rw [← h0, ← h1, (hp s).1, (hp s).2]; exact ⟨rfl, rfl⟩
    · rw [← h0, ← h1, (hp s).1, (hp s).2]; exact ⟨rfl, rfl⟩
  · rintro ⟨p, hp⟩
    refine ⟨E.symm p, fun s => ?_⟩
    rw [E.eq_symm_apply, E.eq_symm_apply]
    obtain ⟨⟨t, ht⟩, ⟨u, hu⟩⟩ := h s
    constructor
    · rcases ht with ht | ht
      exacts [ht.trans (hp t).1, ht.trans (hp t).2]
    · rcases hu with hu | hu
      exacts [hu.trans (hp u).1, hu.trans (hp u).2]

lemma Iso.equi {G : Gluing A S α} {H : Gluing B T α} (i : Iso G H) : G.Equi H := by
  have key (s t) : i.homeo (G.pt (G.path s t)) = H.pt (H.path (i.σ s) t) := by
    rw [i.homeo_mk, i.path]
  refine equi_of i.homeo (fun s => ⟨⟨_, Or.inl (key s 0)⟩, ⟨_, Or.inr (key s 1)⟩⟩) fun t => ?_
  refine ⟨i.σ.symm t, Or.inl ?_⟩
  rw [key, key, i.σ.apply_symm_apply]; exact ⟨rfl, rfl⟩

/-- Names may be changed, and the direction of all sides with the same name may be reversed. -/
lemma equi_rename {G : Gluing A S α} {H : Gluing A S β} (flip : α → Bool)
    (hl : ∀ s s', G.letter s = G.letter s' ↔ H.letter s = H.letter s')
    (hp : ∀ s t, H.path s t = G.path s (if flip (G.letter s) then unitInterval.symm t else t)) :
    G.Equi H := by
  have hp' (s t) : G.path s t = H.path s (if flip (G.letter s) then unitInterval.symm t else t) := by
    rw [hp]; split <;> simp
  refine equi_of (Gluing.homeo (Homeomorph.refl A) ?_ ?_) (fun s => ?_) fun s => ⟨s, ?_⟩
  · rintro p q ⟨s, s', t, h, rfl, rfl⟩
    exact ⟨s, s', _, (hl s s').mp h, hp' s t, by rw [h]; exact hp' s' t⟩
  · rintro p q ⟨s, s', t, h, rfl, rfl⟩
    have h := (hl s s').mpr h
    exact ⟨s, s', _, h, hp s t, by rw [h]; exact hp s' t⟩
  · change (∃ t, H.pt (G.path s 0) = _ ∨ H.pt (G.path s 0) = _) ∧
      ∃ t, H.pt (G.path s 1) = _ ∨ H.pt (G.path s 1) = _
    rw [hp', hp']
    split
    · rw [unitInterval.symm_zero, unitInterval.symm_one]
      exact ⟨⟨s, Or.inr rfl⟩, ⟨s, Or.inl rfl⟩⟩
    · exact ⟨⟨s, Or.inl rfl⟩, ⟨s, Or.inr rfl⟩⟩
  · change (H.pt (G.path s 0) = _ ∧ H.pt (G.path s 1) = _) ∨ (H.pt (G.path s 1) = _ ∧ H.pt (G.path s 0) = _)
    rw [hp', hp']
    split
    · rw [unitInterval.symm_zero, unitInterval.symm_one]
      exact Or.inr ⟨rfl, rfl⟩
    · exact Or.inl ⟨rfl, rfl⟩

/-- Gluing in two steps. Let `f : A → B` be a continuous surjection of a compact space onto a Hausdorff
space that glues exactly the two sides with the name `c`, and that carries the other sides of `G` to the
sides of `H`. Then the glued spaces are homeomorphic. -/
theorem collapse [CompactSpace A] [T2Space B] {G : Gluing A S α} {H : Gluing B T α} {f : A → B}
    (cf : Continuous f) (sf : Function.Surjective f) (ρ : T ⊕ Bool ≃ S) (c : α)
    (hl : ∀ t, G.letter (ρ (Sum.inl t)) = H.letter t) (hc : ∀ b, G.letter (ρ (Sum.inr b)) = c)
    (fresh : ∀ t, H.letter t ≠ c)
    (hp : ∀ t x, f (G.path (ρ (Sum.inl t)) x) = H.path t x)
    (hq : ∀ x, f (G.path (ρ (Sum.inr false)) x) = f (G.path (ρ (Sum.inr true)) x))
    (fib : ∀ p q, f p = f q → p = q ∨ ∃ x,
      (p = G.path (ρ (Sum.inr false)) x ∧ q = G.path (ρ (Sum.inr true)) x) ∨
      (q = G.path (ρ (Sum.inr false)) x ∧ p = G.path (ρ (Sum.inr true)) x)) :
    ∃ E : G.Space ≃ₜ H.Space, ∀ p, E (G.pt p) = H.pt (f p) := by
  have fibre {p q : A} (e : f p = f q) : G.pt p = G.pt q := by
    rcases fib p q e with rfl | ⟨x, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
    · rfl
    · exact G.pt_eq_of ((hc _).trans (hc _).symm) x
    · exact G.pt_eq_of ((hc _).trans (hc _).symm) x
  choose g hg using sf
  apply same_fibres (P := A) (q := G.pt) (q' := fun p => H.pt (f p)) isQuotientMap_quot_mk
    (isQuotientMap_quot_mk.comp (cf.isClosedMap.isQuotientMap cf fun b => ⟨g b, hg b⟩))
  intro p q
  constructor
  · -- `f` respects the gluing.
    intro e
    refine congrArg (Quot.lift (fun p => H.pt (f p)) ?_) e
    rintro p q ⟨s, s', t, h, rfl, rfl⟩
    obtain ⟨u, rfl⟩ := ρ.surjective s
    obtain ⟨u', rfl⟩ := ρ.surjective s'
    rcases u with u | b <;> rcases u' with u' | b'
    · rw [hp, hp]
      exact H.pt_eq_of (by rw [← hl, ← hl, h]) t
    · rw [hl, hc] at h; exact absurd h (fresh u)
    · rw [hl, hc] at h; exact absurd h.symm (fresh u')
    · refine congrArg H.pt ?_
      cases b <;> cases b' <;> first | rfl | exact hq t | exact (hq t).symm
  · intro e
    have := congrArg (Quot.lift (fun b => G.pt (g b)) (by
      rintro p q ⟨s, s', t, h, rfl, rfl⟩
      rw [fibre ((hg _).trans (hp s t).symm), fibre ((hg _).trans (hp s' t).symm)]
      exact G.pt_eq_of (by rw [hl, hl, h]) t)) e
    change G.pt (g (f p)) = G.pt (g (f q)) at this
    rwa [fibre (hg (f p)), fibre (hg (f q))] at this

open Classical in
/-- The number of ends at a point if two sides with the name `c` disappear. -/
lemma cnt_collapse [Fintype S] [Fintype T] {G : Gluing A S α} {H : Gluing B T α} {f : A → B}
    (ρ : T ⊕ Bool ≃ S) {c : α} (hc : ∀ b, G.letter (ρ (Sum.inr b)) = c)
    (hp : ∀ t x, f (G.path (ρ (Sum.inl t)) x) = H.path t x)
    (E : G.Space ≃ₜ H.Space) (hE : ∀ p, E (G.pt p) = H.pt (f p)) (s : S) (hs : G.letter s = c)
    (p : G.Space) :
    G.cnt p = H.cnt (E p) + 2 * ((if G.pt (G.path s 0) = p then 1 else 0) +
      if G.pt (G.path s 1) = p then 1 else 0) := by
  have a (t x) : H.pt (H.path t x) = E p ↔ G.pt (G.path (ρ (Sum.inl t)) x) = p := by
    rw [← hp, ← hE, E.injective.eq_iff]
  have b (b x) : G.pt (G.path (ρ (Sum.inr b)) x) = G.pt (G.path s x) :=
    G.pt_eq_of ((hc b).trans hs.symm) x
  unfold cnt
  rw [← Fintype.sum_equiv ρ _ _ fun _ => rfl, Fintype.sum_sum_type, Fintype.sum_bool]
  simp only [a, b]
  ring

end Gluing

open Gluing

/-! ### Polygons -/

/-- The parameter on a side: a side with the exponent -1 is passed backwards. -/
def dir (b : Bool) (t : ℝ) : ℝ := if b then t else 1 - t

lemma dir_not (b : Bool) (t : ℝ) : dir (!b) t = 1 - dir b t := by cases b <;> simp [dir]

lemma dir_mem (b : Bool) (t : unitInterval) : dir b t ∈ Icc (0 : ℝ) 1 := by
  unfold dir; split
  · exact t.2
  · exact ⟨by linarith [t.2.2], by linarith [t.2.1]⟩

/-- The disc with the sides of the word `W`. -/
def poly {α : Type*} (W : Word α) : Gluing Disc (Fin W.length) α where
  letter i := W[i].1
  path i t := circ W.length (i + dir W[i].2 t)

/-- The space `|W|` of top.surfaces.words. -/
abbrev Surface {α : Type*} (W : Word α) := (poly W).Space

/-- The gluing of `|W|` in the words of top.surfaces.words: two points of the border are identified if
they are the points with the same parameter `t` on two sides with the same letter, where a side with the
exponent -1 is passed from its end to its start. -/
lemma poly_rel {α : Type*} (W : Word α) (p q : Disc) : (poly W).Rel p q ↔
    ∃ (i j : Fin W.length) (t : unitInterval), W[i].1 = W[j].1 ∧
      p = circ W.length (i + if W[i].2 then (t : ℝ) else 1 - t) ∧
      q = circ W.length (j + if W[j].2 then (t : ℝ) else 1 - t) := Iff.rfl

/-- The two ends of a side are the corners `i` and `i + 1`, in the order of its direction. -/
lemma poly_ends {α : Type*} (W : Word α) (i : Fin W.length) :
    ((poly W).path i 0 = circ W.length i ∧ (poly W).path i 1 = circ W.length (i + 1)) ∨
    ((poly W).path i 1 = circ W.length i ∧ (poly W).path i 0 = circ W.length (i + 1)) := by
  unfold poly
  simp only [dir, Set.Icc.coe_zero, Set.Icc.coe_one, sub_zero, sub_self]
  split
  · exact Or.inl ⟨by rw [add_zero], rfl⟩
  · exact Or.inr ⟨by rw [add_zero], rfl⟩

/-- All corners `circ n i` are glued to one point. -/
lemma oneCorner_poly {α : Type*} (W : Word α) :
    (poly W).OneCorner ↔ ∃ p, ∀ i < W.length, (poly W).pt (circ W.length i) = p := by
  constructor
  · rintro ⟨p, h⟩
    refine ⟨p, fun i hi => ?_⟩
    rcases poly_ends W ⟨i, hi⟩ with ⟨e, -⟩ | ⟨e, -⟩
    · exact (congrArg _ e).symm.trans (h _).1
    · exact (congrArg _ e).symm.trans (h _).2
  · rintro ⟨p, h⟩
    refine ⟨p, fun i => ?_⟩
    have h1 : (poly W).pt (circ W.length ((i : ℕ) + 1)) = p := by
      rcases Nat.lt_or_ge (i + 1) W.length with l | l
      · exact_mod_cast h _ l
      · have e : (i : ℕ) + 1 = W.length := le_antisymm i.2 l
        have : ((i : ℕ) : ℝ) + 1 = W.length := by exact_mod_cast e
        rw [this, circ_zero _ (by omega)]
        exact_mod_cast h 0 (by omega)
    rcases poly_ends W i with ⟨a, b⟩ | ⟨a, b⟩
    · rw [a, b]; exact ⟨h i i.2, h1⟩
    · rw [a, b]; exact ⟨h1, h i i.2⟩

end
end Arche.Lessons.SurfaceWords.Words
