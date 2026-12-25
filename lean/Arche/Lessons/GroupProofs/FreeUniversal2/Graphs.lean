import Mathlib.GroupTheory.FreeGroup.IsFreeGroup
import Mathlib.GroupTheory.FreeGroup.Reduce
import Mathlib.SetTheory.Cardinal.Finite

set_option autoImplicit false

namespace Arche.Lessons.GroupProofs.FreeUniversal2.Graphs

open FreeGroup hiding map_one map_mul map_inv

universe u v w

/-- A labelled graph (`X`-graph): vertices, edges, and for each edge a start, an end and a label.
Loops and several edges with the same ends are allowed. A base vertex, where one is needed, is
given separately. -/
structure XGraph (X : Type u) where
  ofData ::
  V : Type v
  E : Type w
  start : E → V
  stop : E → V
  lab : E → X

namespace XGraph

variable {X : Type u} (Δ : XGraph.{u, v, w} X)

/-- The vertex from which a step goes; `(e, true)` goes along `e` and `(e, false)` against it. -/
def from' (p : Δ.E × Bool) : Δ.V := if p.2 then Δ.start p.1 else Δ.stop p.1

/-- The vertex to which a step goes. -/
def to' (p : Δ.E × Bool) : Δ.V := if p.2 then Δ.stop p.1 else Δ.start p.1

/-- `Δ.IsWalk a s b`: the list of steps `s` is a walk from `a` to `b`. -/
def IsWalk : Δ.V → List (Δ.E × Bool) → Δ.V → Prop
  | a, [], b => a = b
  | a, p :: s, b => Δ.from' p = a ∧ IsWalk (Δ.to' p) s b

/-- The word that a list of steps reads. -/
def label (s : List (Δ.E × Bool)) : List (X × Bool) := s.map fun p => (Δ.lab p.1, p.2)

/-- No two edges with the same label have the same start, and no two have the same end. -/
def Folded : Prop := ∀ e e' : Δ.E, Δ.lab e = Δ.lab e' →
  (Δ.start e = Δ.start e' → e = e') ∧ (Δ.stop e = Δ.stop e' → e = e')

/-- Any two vertices are joined by a walk. -/
def Connected : Prop := ∀ a b : Δ.V, ∃ s, Δ.IsWalk a s b

variable {Δ}

theorem isWalk_append {a b : Δ.V} {s t : List (Δ.E × Bool)} :
    Δ.IsWalk a (s ++ t) b ↔ ∃ m, Δ.IsWalk a s m ∧ Δ.IsWalk m t b := by
  induction s generalizing a with
  | nil => simp [IsWalk]
  | cons p s ih => simp [IsWalk, ih, and_assoc]

theorem isWalk_invRev {a b : Δ.V} {s : List (Δ.E × Bool)} (h : Δ.IsWalk a s b) :
    Δ.IsWalk b (invRev s) a := by
  induction s generalizing a with
  | nil => exact h.symm
  | cons p s ih =>
    rw [invRev_cons, isWalk_append]
    refine ⟨_, ih h.2, ?_⟩
    obtain ⟨e, b⟩ := p
    have h1 := h.1
    cases b <;> exact ⟨rfl, h1⟩

theorem label_append (s t : List (Δ.E × Bool)) : Δ.label (s ++ t) = Δ.label s ++ Δ.label t :=
  List.map_append

/-- The element of `F(X)` that a walk reads is the image of the walk, as an element of `F(E)`. -/
theorem mk_label (s : List (Δ.E × Bool)) : mk (Δ.label s) = FreeGroup.map Δ.lab (mk s) :=
  FreeGroup.map.mk.symm

variable (Δ) in
/-- `L(Δ, v₀)`: the values in `F(X)` of the labels of the closed walks at `v₀`. -/
def loops (v₀ : Δ.V) : Subgroup (FreeGroup X) where
  carrier := {g | ∃ s, Δ.IsWalk v₀ s v₀ ∧ mk (Δ.label s) = g}
  one_mem' := ⟨[], rfl, rfl⟩
  mul_mem' := by
    rintro _ _ ⟨s, hs, rfl⟩ ⟨t, ht, rfl⟩
    exact ⟨s ++ t, isWalk_append.mpr ⟨_, hs, ht⟩, by rw [label_append, mul_mk]⟩
  inv_mem' := by
    rintro _ ⟨s, hs, rfl⟩
    exact ⟨invRev s, isWalk_invRev hs, by rw [mk_label, ← inv_mk, map_inv, mk_label]⟩

theorem mem_loops {v₀ : Δ.V} {g : FreeGroup X} :
    g ∈ Δ.loops v₀ ↔ ∃ s, Δ.IsWalk v₀ s v₀ ∧ mk (Δ.label s) = g := Iff.rfl

/-! ### Reading words in a folded graph -/

/-- At most one step from a vertex reads a given letter. -/
theorem step_unique (hΔ : Δ.Folded) {p q : Δ.E × Bool} (h : Δ.from' p = Δ.from' q)
    (hl : (Δ.lab p.1, p.2) = (Δ.lab q.1, q.2)) : p = q := by
  obtain ⟨e, b⟩ := p
  obtain ⟨e', b'⟩ := q
  obtain ⟨h1, rfl⟩ := Prod.mk.inj hl
  cases b
  · exact Prod.ext ((hΔ e e' h1).2 h) rfl
  · exact Prod.ext ((hΔ e e' h1).1 h) rfl

/-- At most one walk from a vertex reads a given word. -/
theorem walk_unique (hΔ : Δ.Folded) {a b b' : Δ.V} {s t : List (Δ.E × Bool)}
    (hs : Δ.IsWalk a s b) (ht : Δ.IsWalk a t b') (h : Δ.label s = Δ.label t) : s = t := by
  induction s generalizing a t with
  | nil => exact (List.map_eq_nil_iff.mp h.symm).symm
  | cons p s ih =>
    cases t with
    | nil => cases h
    | cons q t =>
      obtain ⟨h1, h2⟩ := List.cons.inj h
      obtain rfl := step_unique hΔ (hs.1.trans ht.1.symm) h1
      rw [ih hs.2 ht.2 h2]

/-- Deleting a pair of neighbouring inverse letters from the label of a walk deletes a backtrack
from the walk; the ends stay the same. -/
theorem step_lift (hΔ : Δ.Folded) {a b : Δ.V} {s : List (Δ.E × Bool)} (hs : Δ.IsWalk a s b)
    {l : List (X × Bool)} (h : Red.Step (Δ.label s) l) :
    ∃ s', Red.Step s s' ∧ Δ.IsWalk a s' b ∧ Δ.label s' = l := by
  generalize hls : Δ.label s = l₀ at h
  cases h with
  | @not l₁ l₂ x c =>
    obtain ⟨s₁, s₂, rfl, h1, h2⟩ := List.map_eq_append_iff.mp hls
    obtain ⟨p, s₃, rfl, hp, h3⟩ := List.map_eq_cons_iff.mp h2
    obtain ⟨q, s₄, rfl, hq, h4⟩ := List.map_eq_cons_iff.mp h3
    obtain ⟨m, hm, hpm, hqm, hr⟩ := isWalk_append.mp hs
    -- `q` is the inverse of the step `p`
    have hqp : q = (p.1, !p.2) := by
      apply step_unique hΔ
      · rw [hqm]
        obtain ⟨e, c'⟩ := p
        cases c' <;> rfl
      · rw [hq]
        exact Prod.ext (congrArg Prod.fst hp).symm (congrArg (fun y => !y.2) hp).symm
    subst hqp
    refine ⟨s₁ ++ s₄, Red.Step.not, isWalk_append.mpr ⟨m, hm, ?_⟩, ?_⟩
    · have : Δ.to' (p.1, !p.2) = m := by
        rw [← hpm]
        obtain ⟨e, c'⟩ := p
        cases c' <;> rfl
      rwa [this] at hr
    · rw [label_append]
      exact congrArg₂ _ h1 h4

/-- The same for any number of deletions. -/
theorem red_lift (hΔ : Δ.Folded) {a b : Δ.V} {s : List (Δ.E × Bool)} (hs : Δ.IsWalk a s b)
    {l : List (X × Bool)} (h : Red (Δ.label s) l) :
    ∃ s', Red s s' ∧ Δ.IsWalk a s' b ∧ Δ.label s' = l := by
  induction h with
  | refl => exact ⟨s, Red.refl, hs, rfl⟩
  | tail _ step ih =>
    obtain ⟨s', h1, h2, rfl⟩ := ih
    obtain ⟨s'', h3, h4, h5⟩ := step_lift hΔ h2 step
    exact ⟨s'', h1.trans h3.to_red, h4, h5⟩

/-- The membership test: `g` lies in `L(Δ, v₀)` if and only if the reduced word `g` is read along
a closed walk at `v₀`. -/
theorem mem_loops_iff [DecidableEq X] (hΔ : Δ.Folded) {v₀ : Δ.V} {g : FreeGroup X} :
    g ∈ Δ.loops v₀ ↔ ∃ s, Δ.IsWalk v₀ s v₀ ∧ Δ.label s = g.toWord := by
  constructor
  · rintro ⟨s, hs, rfl⟩
    obtain ⟨s', -, h2, h3⟩ := red_lift hΔ hs (reduce.red (L := Δ.label s))
    exact ⟨s', h2, by rw [h3, toWord_mk]⟩
  · rintro ⟨s, hs, h⟩
    exact ⟨s, hs, by rw [h, mk_toWord]⟩

/-- Two walks from the same vertex whose labels have the same value are equal in `F(E)`. -/
theorem mk_eq_of_label (hΔ : Δ.Folded) {a b b' : Δ.V} {s t : List (Δ.E × Bool)}
    (hs : Δ.IsWalk a s b) (ht : Δ.IsWalk a t b') (h : mk (Δ.label s) = mk (Δ.label t)) :
    mk s = mk t := by
  obtain ⟨l, h1, h2⟩ := Red.exact.mp h
  obtain ⟨s', r1, w1, l1⟩ := red_lift hΔ hs h1
  obtain ⟨t', r2, w2, l2⟩ := red_lift hΔ ht h2
  have h3 : s' = t' := walk_unique hΔ w1 w2 (l1.trans l2.symm)
  exact Red.exact.mpr ⟨s', r1, h3 ▸ r2⟩

/-- In any graph a walk with a reduced label is reduced (it has no backtrack). -/
theorem reduced_of_label {s : List (Δ.E × Bool)} (h : IsReduced (Δ.label s)) : IsReduced s :=
  ((List.isChain_map _).mp h).imp fun _ _ hab he => hab (congrArg Δ.lab he)

/-- In a folded graph the label of a reduced walk is a reduced word. -/
theorem label_reduced (hΔ : Δ.Folded) {a b : Δ.V} {s : List (Δ.E × Bool)} (hs : Δ.IsWalk a s b)
    (h : IsReduced s) : IsReduced (Δ.label s) := by
  rw [isReduced_iff_not_step]
  intro l hl
  obtain ⟨s', h1, -⟩ := step_lift hΔ hs hl
  exact h.not_step h1

/-! ### A free basis from a spanning tree -/

/-- A walk that leaves a set of vertices has a step that leaves it. -/
theorem exists_leaving {S : Set Δ.V} {a b : Δ.V} {s : List (Δ.E × Bool)} (hs : Δ.IsWalk a s b)
    (ha : a ∈ S) (hb : b ∉ S) : ∃ p, Δ.from' p ∈ S ∧ Δ.to' p ∉ S := by
  induction s generalizing a with
  | nil => exact absurd (show b ∈ S from (show a = b from hs) ▸ ha) hb
  | cons p s ih =>
    by_cases h : Δ.to' p ∈ S
    · exact ih hs.2 h
    · exact ⟨p, hs.1 ▸ ha, h⟩

/-- A tree inside `Δ`, grown from the base vertex: the set `S` of its vertices, the set `Y` of its
edges, and for each vertex `z` of the tree a walk `t z` along edges of the tree from the base to
`z`, such that for each edge `e` of the tree the walk to its start, followed by `e`, is in `F(E)`
the walk to its end. -/
structure IsTree (v₀ : Δ.V) (S : Finset Δ.V) (Y : Finset Δ.E) (t : Δ.V → List (Δ.E × Bool)) :
    Prop where
  base : v₀ ∈ S
  base_walk : t v₀ = []
  walk : ∀ z ∈ S, Δ.IsWalk v₀ (t z) z
  inside : ∀ z ∈ S, ∀ p ∈ t z, p.1 ∈ Y
  ends : ∀ e ∈ Y, Δ.start e ∈ S ∧ Δ.stop e ∈ S
  edge : ∀ e ∈ Y, mk (t (Δ.start e)) * of e = mk (t (Δ.stop e))
  card : Y.card + 1 = S.card

/-- A tree that is not spanning can be enlarged by one edge. -/
theorem tree_grow (hc : Δ.Connected) {v₀ : Δ.V} {S : Finset Δ.V} {Y : Finset Δ.E}
    {t : Δ.V → List (Δ.E × Bool)} (h : IsTree v₀ S Y t) {z : Δ.V} (hz : z ∉ S) :
    ∃ S' Y' t', IsTree (Δ := Δ) v₀ S' Y' t' ∧ S'.card = S.card + 1 := by
  classical
  obtain ⟨s, hs⟩ := hc v₀ z
  obtain ⟨p, hp, hq⟩ := exists_leaving (S := (S : Set Δ.V)) hs h.base (by simpa using hz)
  rw [Finset.mem_coe] at hp hq
  set q := Δ.to' p with hqdef
  have hpY : p.1 ∉ Y := fun hY => by
    have := h.ends _ hY
    obtain ⟨e, b⟩ := p
    cases b
    · exact hq this.1
    · exact hq this.2
  have hne {z : Δ.V} (hz : z ∈ S) : z ≠ q := fun e => hq (e ▸ hz)
  let t' : Δ.V → List (Δ.E × Bool) := Function.update t q (t (Δ.from' p) ++ [p])
  have ht' {z : Δ.V} (hz : z ∈ S) : t' z = t z := Function.update_of_ne (hne hz) _ _
  have htq : t' q = t (Δ.from' p) ++ [p] := Function.update_self _ _ _
  refine ⟨insert q S, insert p.1 Y, t', ⟨Finset.mem_insert_of_mem h.base,
    (ht' h.base).trans h.base_walk, fun z hz => ?_, fun z hz r hr => ?_, fun e he => ?_,
    fun e he => ?_, ?_⟩, Finset.card_insert_of_notMem hq⟩
  · rcases Finset.mem_insert.mp hz with rfl | hz
    · rw [htq]
      exact isWalk_append.mpr ⟨_, h.walk _ hp, rfl, rfl⟩
    · rw [ht' hz]
      exact h.walk z hz
  · rcases Finset.mem_insert.mp hz with rfl | hz
    · rw [htq, List.mem_append, List.mem_singleton] at hr
      rcases hr with hr | rfl
      · exact Finset.mem_insert_of_mem (h.inside _ hp r hr)
      · exact Finset.mem_insert_self _ _
    · rw [ht' hz] at hr
      exact Finset.mem_insert_of_mem (h.inside z hz r hr)
  · rcases Finset.mem_insert.mp he with rfl | he
    · have h1 := Finset.mem_insert_of_mem (b := q) hp
      have h2 := Finset.mem_insert_self q S
      obtain ⟨e, b⟩ := p
      cases b
      · exact ⟨h2, h1⟩
      · exact ⟨h1, h2⟩
    · exact ⟨Finset.mem_insert_of_mem (h.ends e he).1, Finset.mem_insert_of_mem (h.ends e he).2⟩
  · rcases Finset.mem_insert.mp he with rfl | he
    · have h1 := ht' hp
      obtain ⟨e, b⟩ := p
      cases b
      · change mk (t' q) * of e = mk (t' (Δ.from' (e, false)))
        rw [h1, htq, ← mul_mk, mk_eq_inv_of, inv_mul_cancel_right]
      · change mk (t' (Δ.from' (e, true))) * of e = mk (t' q)
        rw [h1, htq, ← mul_mk, mk_eq_of]
    · rw [ht' (h.ends e he).1, ht' (h.ends e he).2]
      exact h.edge e he
  · rw [Finset.card_insert_of_notMem hpY, Finset.card_insert_of_notMem hq, h.card]

/-- A connected graph with finitely many vertices has a spanning tree. -/
theorem exists_spanning (hc : Δ.Connected) [Fintype Δ.V] (v₀ : Δ.V) :
    ∃ Y t, IsTree (Δ := Δ) v₀ Finset.univ Y t := by
  classical
  have key (k : ℕ) (hk : k + 1 ≤ Fintype.card Δ.V) :
      ∃ S Y t, IsTree (Δ := Δ) v₀ S Y t ∧ S.card = k + 1 := by
    induction k with
    | zero =>
      exact ⟨{v₀}, ∅, fun _ => [], ⟨by simp, rfl, fun z hz => (Finset.mem_singleton.mp hz).symm,
        by simp, by simp, by simp, by simp⟩, by simp⟩
    | succ k ih =>
      obtain ⟨S, Y, t, h, hS⟩ := ih (by omega)
      obtain ⟨z, hz⟩ : ∃ z, z ∉ S := by
        by_contra! hall
        have := Finset.card_eq_iff_eq_univ S |>.mpr (Finset.eq_univ_iff_forall.mpr hall)
        omega
      obtain ⟨S', Y', t', h', hS'⟩ := tree_grow hc h hz
      exact ⟨S', Y', t', h', by omega⟩
  have : Nonempty Δ.V := ⟨v₀⟩
  have hpos : 0 < Fintype.card Δ.V := Fintype.card_pos
  obtain ⟨S, Y, t, h, hS⟩ := key (Fintype.card Δ.V - 1) (by omega)
  obtain rfl : S = Finset.univ := (Finset.card_eq_iff_eq_univ S).mp (by omega)
  exact ⟨Y, t, h⟩

section Basis

variable [Fintype Δ.V] {v₀ : Δ.V} {Y : Finset Δ.E} {t : Δ.V → List (Δ.E × Bool)}

variable (Y t) in
/-- For an edge `e` outside the tree, the closed walk to the start of `e`, along `e`, and back,
as an element of `F(E)`. -/
def circuit : FreeGroup {e : Δ.E // e ∉ Y} →* FreeGroup Δ.E :=
  FreeGroup.lift fun e => mk (t (Δ.start e.1)) * of e.1 * (mk (t (Δ.stop e.1)))⁻¹

/-- Sending the edges of the tree to the identity is a left inverse of `circuit`. -/
theorem circuit_injective (h : IsTree v₀ Finset.univ Y t) : Function.Injective (circuit Y t) := by
  classical
  let q : FreeGroup Δ.E →* FreeGroup {e : Δ.E // e ∉ Y} :=
    FreeGroup.lift fun e => if he : e ∉ Y then of ⟨e, he⟩ else 1
  have hq (z : Δ.V) : q (mk (t z)) = 1 := by
    rw [lift_mk]
    refine List.prod_eq_one fun x hx => ?_
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hx
    have hY := h.inside z (Finset.mem_univ _) p hp
    simp [hY]
  have hcomp : q.comp (circuit Y t) = MonoidHom.id _ := by
    ext e
    simp only [MonoidHom.comp_apply, circuit, lift_apply_of, map_mul, map_inv, hq, one_mul,
      inv_one, mul_one, MonoidHom.id_apply]
    have hval : q (of e.1) = if he : e.1 ∉ Y then of ⟨e.1, he⟩ else 1 := lift_apply_of
    rw [hval]
    exact dite_eq_left e.2
  exact Function.LeftInverse.injective (DFunLike.congr_fun hcomp)

/-- Every element of the image of `circuit` is a closed walk at the base. -/
theorem circuit_walk (h : IsTree v₀ Finset.univ Y t) (g : FreeGroup {e : Δ.E // e ∉ Y}) :
    ∃ s, Δ.IsWalk v₀ s v₀ ∧ mk s = circuit Y t g := by
  let P : Subgroup (FreeGroup Δ.E) :=
    { carrier := {g | ∃ s, Δ.IsWalk v₀ s v₀ ∧ mk s = g}
      one_mem' := ⟨[], rfl, rfl⟩
      mul_mem' := by
        rintro _ _ ⟨s, hs, rfl⟩ ⟨s', hs', rfl⟩
        exact ⟨s ++ s', isWalk_append.mpr ⟨_, hs, hs'⟩, by rw [mul_mk]⟩
      inv_mem' := by
        rintro _ ⟨s, hs, rfl⟩
        exact ⟨invRev s, isWalk_invRev hs, by rw [inv_mk]⟩ }
  have hle : (circuit Y t).range ≤ P := by
    apply range_lift_le
    rintro _ ⟨e, rfl⟩
    refine ⟨t (Δ.start e.1) ++ (e.1, true) :: invRev (t (Δ.stop e.1)), isWalk_append.mpr
      ⟨_, h.walk _ (Finset.mem_univ _), rfl, isWalk_invRev (h.walk _ (Finset.mem_univ _))⟩, ?_⟩
    change _ = mk (t (Δ.start e.1)) * of e.1 * (mk (t (Δ.stop e.1)))⁻¹
    rw [inv_mk, ← mk_eq_of, mul_mk, mul_mk, List.append_assoc]
    rfl
  exact hle ⟨g, rfl⟩

/-- A walk from `a` to `b`, closed up inside the tree, is a product of circuits. -/
theorem walk_mem_range (h : IsTree v₀ Finset.univ Y t) {a b : Δ.V} {s : List (Δ.E × Bool)}
    (hs : Δ.IsWalk a s b) : mk (t a) * mk s * (mk (t b))⁻¹ ∈ (circuit Y t).range := by
  classical
  have hedge (e : Δ.E) :
      mk (t (Δ.start e)) * of e * (mk (t (Δ.stop e)))⁻¹ ∈ (circuit Y t).range := by
    by_cases he : e ∈ Y
    · rw [h.edge e he, mul_inv_cancel]
      exact one_mem _
    · exact ⟨of ⟨e, he⟩, lift_apply_of⟩
  induction s generalizing a with
  | nil =>
    obtain rfl : a = b := hs
    rw [← one_eq_mk, mul_one, mul_inv_cancel]
    exact one_mem _
  | cons p s ih =>
    have h1 : mk (t a) * mk [p] * (mk (t (Δ.to' p)))⁻¹ ∈ (circuit Y t).range := by
      rw [← hs.1]
      obtain ⟨e, c⟩ := p
      cases c
      · have := inv_mem (hedge e)
        rw [mul_inv_rev, mul_inv_rev, inv_inv, ← mul_assoc] at this
        exact this
      · exact hedge e
    have h2 := mul_mem h1 (ih hs.2)
    have h3 : (mk (p :: s) : FreeGroup Δ.E) = mk [p] * mk s := by rw [mul_mk]; rfl
    have h4 {a b c d e : FreeGroup Δ.E} : a * b * c⁻¹ * (c * d * e⁻¹) = a * (b * d) * e⁻¹ := by
      simp only [mul_assoc, inv_mul_cancel_left]
    rwa [h3, ← h4 (c := mk (t (Δ.to' p)))]

end Basis

/-- For a finite connected folded graph, `L(Δ, v₀)` is free of rank `|E| - |V| + 1`. -/
theorem exists_basis (hΔ : Δ.Folded) (hc : Δ.Connected) [Finite Δ.V] [Finite Δ.E] (v₀ : Δ.V) :
    ∃ n : ℕ, n + Nat.card Δ.V = Nat.card Δ.E + 1 ∧
      Nonempty (FreeGroupBasis (Fin n) (Δ.loops v₀)) := by
  classical
  have := Fintype.ofFinite Δ.V
  have := Fintype.ofFinite Δ.E
  obtain ⟨Y, t, h⟩ := exists_spanning hc v₀
  let φ : FreeGroup {e : Δ.E // e ∉ Y} →* Δ.loops v₀ :=
    ((FreeGroup.map Δ.lab).comp (circuit Y t)).codRestrict _ fun g => by
      obtain ⟨s, hs, hg⟩ := circuit_walk h g
      exact ⟨s, hs, by rw [mk_label, hg]; rfl⟩
  have hinj : Function.Injective φ := by
    rw [injective_iff_map_eq_one]
    intro g hg
    obtain ⟨s, hs, hsg⟩ := circuit_walk h g
    have h1 : FreeGroup.map Δ.lab (circuit Y t g) = 1 := congrArg Subtype.val hg
    have h2 : mk s = mk [] := mk_eq_of_label hΔ hs (show Δ.IsWalk v₀ [] v₀ from rfl)
      (by rw [mk_label, hsg, h1]; rfl)
    exact circuit_injective h (by rw [← hsg, h2, map_one]; rfl)
  have hsurj : Function.Surjective φ := by
    rintro ⟨_, s, hs, rfl⟩
    have h1 := walk_mem_range h hs
    rw [h.base_walk, ← one_eq_mk, one_mul, inv_one, mul_one] at h1
    obtain ⟨g, hg⟩ := h1
    refine ⟨g, Subtype.ext ?_⟩
    change FreeGroup.map Δ.lab (circuit Y t g) = _
    rw [hg]
    exact (mk_label s).symm
  have hcard : Fintype.card {e : Δ.E // e ∉ Y} + Y.card = Fintype.card Δ.E := by
    rw [Fintype.card_subtype_compl, Fintype.card_coe]
    exact Nat.sub_add_cancel (Finset.card_le_univ Y)
  refine ⟨Fintype.card {e : Δ.E // e ∉ Y}, ?_, ⟨FreeGroupBasis.reindex
    ⟨(MulEquiv.ofBijective φ ⟨hinj, hsurj⟩).symm⟩ (Fintype.equivFin _)⟩⟩
  have := h.card
  rw [Finset.card_univ] at this
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
  omega

/-! ### Subgraphs -/

variable (Δ) in
/-- The subgraph with the vertices `VS` and the edges `ES`. -/
def sub (VS : Set Δ.V) (ES : Set Δ.E) (h : ∀ e ∈ ES, Δ.start e ∈ VS ∧ Δ.stop e ∈ VS) :
    XGraph X where
  V := VS
  E := ES
  start e := ⟨Δ.start e.1, (h e.1 e.2).1⟩
  stop e := ⟨Δ.stop e.1, (h e.1 e.2).2⟩
  lab e := Δ.lab e.1

section Sub

variable {VS : Set Δ.V} {ES : Set Δ.E} {h : ∀ e ∈ ES, Δ.start e ∈ VS ∧ Δ.stop e ∈ VS}

theorem sub_folded (hΔ : Δ.Folded) : (Δ.sub VS ES h).Folded := fun e e' he =>
  ⟨fun hs => Subtype.ext ((hΔ e.1 e'.1 he).1 (congrArg Subtype.val hs)),
    fun hs => Subtype.ext ((hΔ e.1 e'.1 he).2 (congrArg Subtype.val hs))⟩

/-- A walk in a subgraph is a walk in the graph, with the same label. -/
theorem walk_of_sub {a b : (Δ.sub VS ES h).V} {s : List ((Δ.sub VS ES h).E × Bool)}
    (hs : (Δ.sub VS ES h).IsWalk a s b) :
    ∃ s', Δ.IsWalk a.1 s' b.1 ∧ Δ.label s' = (Δ.sub VS ES h).label s := by
  induction s generalizing a with
  | nil => exact ⟨[], congrArg Subtype.val hs, rfl⟩
  | cons p s ih =>
    obtain ⟨s', h1, h2⟩ := ih hs.2
    obtain ⟨e, c⟩ := p
    refine ⟨(e.1, c) :: s', ⟨(?_ : _ = a.1), ?_⟩, congrArg (List.cons _) h2⟩
    · have := congrArg Subtype.val hs.1
      cases c <;> exact this
    · cases c <;> exact h1

/-- A walk along edges of the subgraph that starts in it is a walk in the subgraph. -/
theorem walk_to_sub {a b : Δ.V} {s : List (Δ.E × Bool)} (hs : Δ.IsWalk a s b)
    (hE : ∀ p ∈ s, p.1 ∈ ES) (ha : a ∈ VS) (hb : b ∈ VS) :
    ∃ s', (Δ.sub VS ES h).IsWalk ⟨a, ha⟩ s' ⟨b, hb⟩ ∧ (Δ.sub VS ES h).label s' = Δ.label s := by
  induction s generalizing a with
  | nil => exact ⟨[], Subtype.ext hs, rfl⟩
  | cons p s ih =>
    obtain ⟨e, c⟩ := p
    have he : e ∈ ES := hE (e, c) (by simp)
    have hto : Δ.to' (e, c) ∈ VS := by
      cases c
      · exact (h e he).1
      · exact (h e he).2
    obtain ⟨s', h1, h2⟩ := ih hs.2 (fun q hq => hE q (List.mem_cons_of_mem _ hq)) hto
    refine ⟨(⟨e, he⟩, c) :: s', ⟨Subtype.ext ?_, ?_⟩, congrArg (List.cons _) h2⟩
    · have := hs.1
      cases c <;> exact this
    · cases c <;> exact h1

end Sub

end XGraph

end Arche.Lessons.GroupProofs.FreeUniversal2.Graphs
