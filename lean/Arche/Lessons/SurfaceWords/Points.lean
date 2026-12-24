import Arche.Lessons.SurfaceWords.Words
import TauCeti.Topology.Separation.Quotient

/-! The points of a glued space. If two sides of the pieces meet only in their ends, then `pt_eq` lists the
points that are glued: points with the same parameter on two sides with the same name, and ends of sides.
So the relation is closed, and the glued space is a compact Hausdorff space. `ends_eq` describes which ends
are glued by a finite relation, and the polygon of a word has these properties. -/

open Set Topology unitInterval
open Arche.Lessons.SurfaceWords.Discs Arche.Lessons.SurfaceWords.Words
open Arche.Lessons.SurfaceWords.Words.Gluing
namespace Arche.Lessons.SurfaceWords.Points
noncomputable section

/-- The parameters of the ends of a side. -/
def IsEnd (t : I) : Prop := t = 0 ∨ t = 1

/-- The parameter of the end `false` or `true`. -/
def tip (b : Bool) : I := if b then 1 else 0

lemma isEnd_tip (b : Bool) : IsEnd (tip b) := by cases b <;> simp [IsEnd, tip]
lemma IsEnd.eq_tip {t : I} (h : IsEnd t) : ∃ b, t = tip b := by
  rcases h with rfl | rfl
  exacts [⟨false, rfl⟩, ⟨true, rfl⟩]
lemma tip_inj {b c : Bool} (h : tip b = tip c) : b = c := by
  cases b <;> cases c <;> simp_all [tip]

variable {A S α : Type*} [TopologicalSpace A]

/-- The sides are paths that meet only in their ends. -/
structure Regular (G : Gluing A S α) : Prop where
  cont : ∀ s, Continuous (G.path s)
  meet : ∀ s s' t t', G.path s t = G.path s' t' → (s = s' ∧ t = t') ∨ (IsEnd t ∧ IsEnd t')

variable {G : Gluing A S α}

/-- The points that are glued. -/
def Same (G : Gluing A S α) (p q : A) : Prop :=
  p = q ∨ (∃ s s' t, G.letter s = G.letter s' ∧ p = G.path s t ∧ q = G.path s' t) ∨
    ((∃ s t, IsEnd t ∧ p = G.path s t) ∧ (∃ s t, IsEnd t ∧ q = G.path s t) ∧ G.pt p = G.pt q)

omit [TopologicalSpace A] in
lemma Same.pt {p q : A} (h : Same G p q) : G.pt p = G.pt q := by
  rcases h with rfl | ⟨s, s', t, h, rfl, rfl⟩ | ⟨-, -, h⟩
  exacts [rfl, G.pt_eq_of h t, h]

omit [TopologicalSpace A] in
lemma Same.symm {p q : A} (h : Same G p q) : Same G q p := by
  rcases h with rfl | ⟨s, s', t, h, rfl, rfl⟩ | ⟨h, k, e⟩
  exacts [Or.inl rfl, Or.inr (Or.inl ⟨s', s, t, h.symm, rfl, rfl⟩), Or.inr (Or.inr ⟨k, h, e.symm⟩)]

lemma Same.trans (r : Regular G) {p q u : A} (h : Same G p q) (k : Same G q u) : Same G p u := by
  have e := h.pt.trans k.pt
  -- a point that is glued to an end is an end
  have ends {p q : A} (h : Same G p q) (hp : ∃ s t, IsEnd t ∧ p = G.path s t) :
      ∃ s t, IsEnd t ∧ q = G.path s t := by
    rcases h with rfl | ⟨s, s', t, h, rfl, rfl⟩ | ⟨-, k, -⟩
    · exact hp
    · obtain ⟨u, v, hv, e⟩ := hp
      rcases r.meet _ _ _ _ e with ⟨-, rfl⟩ | ⟨ht, -⟩
      exacts [⟨s', _, hv, rfl⟩, ⟨s', _, ht, rfl⟩]
    · exact k
  by_cases hq : ∃ s t, IsEnd t ∧ q = G.path s t
  · exact Or.inr (Or.inr ⟨ends h.symm hq, ends k hq, e⟩)
  · rcases h with rfl | ⟨s, s', t, h, rfl, rfl⟩ | ⟨-, h, -⟩
    · exact k
    · rcases k with rfl | ⟨a, a', b, k, h1, rfl⟩ | ⟨k, -, -⟩
      · exact Or.inr (Or.inl ⟨s, s', t, h, rfl, rfl⟩)
      · rcases r.meet _ _ _ _ h1 with ⟨rfl, rfl⟩ | ⟨ht, -⟩
        · exact Or.inr (Or.inl ⟨s, a', t, h.trans k, rfl, rfl⟩)
        · exact absurd ⟨s', t, ht, rfl⟩ hq
      · exact absurd k hq
    · exact absurd h hq

/-- The points that are glued. -/
theorem pt_eq (r : Regular G) {p q : A} : G.pt p = G.pt q ↔ Same G p q := by
  refine ⟨fun h => ?_, Same.pt⟩
  have := Quot.eqvGen_exact h
  induction this with
  | rel p q k => exact Or.inr (Or.inl k)
  | refl p => exact Or.inl rfl
  | symm p q k ih => exact (ih (Quot.eqvGen_sound k)).symm
  | trans p q u k l ih ih' => exact (ih (Quot.eqvGen_sound k)).trans r (ih' (Quot.eqvGen_sound l))

/-- The relation is closed, so the glued space is a Hausdorff space. -/
theorem t2 [CompactSpace A] [T2Space A] [Finite S] (r : Regular G) : T2Space G.Space := by
  let st : Setoid A := ⟨fun p q => G.pt p = G.pt q, fun _ => rfl, Eq.symm, Eq.trans⟩
  have closed : IsClosed {p : A × A | st p.1 p.2} := by
    have e : {p : A × A | st p.1 p.2} = {p | p.1 = p.2} ∪
        ((⋃ q : {q : S × S // G.letter q.1 = G.letter q.2}, range fun t => (G.path q.1.1 t, G.path q.1.2 t)) ∪
        ((range fun q : (S × Bool) × S × Bool => (G.path q.1.1 (tip q.1.2), G.path q.2.1 (tip q.2.2))) ∩
          {p | G.pt p.1 = G.pt p.2})) := by
      ext ⟨p, q⟩
      change G.pt p = G.pt q ↔ _
      constructor
      · intro h
        rcases (pt_eq r).mp h with rfl | ⟨s, s', t, k, rfl, rfl⟩ | ⟨⟨s, t, ht, rfl⟩, ⟨s', t', ht', rfl⟩, -⟩
        · exact Or.inl rfl
        · exact Or.inr (Or.inl (mem_iUnion.mpr ⟨⟨(s, s'), k⟩, t, rfl⟩))
        · obtain ⟨b, rfl⟩ := ht.eq_tip
          obtain ⟨b', rfl⟩ := ht'.eq_tip
          exact Or.inr (Or.inr ⟨⟨((s, b), (s', b')), rfl⟩, h⟩)
      · rintro (h | h | ⟨-, h⟩)
        · exact congrArg _ h
        · obtain ⟨⟨⟨s, s'⟩, k⟩, t, e⟩ := mem_iUnion.mp h
          cases e
          exact G.pt_eq_of k t
        · exact h
    rw [e]
    refine isClosed_diagonal.union (.union (isClosed_iUnion_of_finite fun q => ?_) ?_)
    · have := r.cont
      exact (isCompact_range (by fun_prop)).isClosed
    · exact ((finite_range _).subset inter_subset_left).isClosed
  have := Setoid.t2Space_quotient_of_isClosed st closed
  -- the two quotients are the same space
  let f : G.Space → Quotient st := Quot.lift (Quotient.mk st) fun p q h => Quotient.sound (Quot.sound h)
  refine T2Space.of_injective_continuous (f := f) ?_ (continuous_quot_lift _ continuous_quotient_mk')
  rintro ⟨p⟩ ⟨q⟩ h
  exact Quotient.exact h

/-- Two ends of sides are glued directly if they have the same name, or if they are one point. -/
def EndRel (G : Gluing A S α) (e e' : S × Bool) : Prop :=
  (G.letter e.1 = G.letter e'.1 ∧ e.2 = e'.2) ∨ G.path e.1 (tip e.2) = G.path e'.1 (tip e'.2)

/-- The ends that are glued are found with finitely many comparisons. -/
theorem ends_eq (r : Regular G) (e e' : S × Bool) :
    G.pt (G.path e.1 (tip e.2)) = G.pt (G.path e'.1 (tip e'.2)) ↔ Relation.EqvGen (EndRel G) e e' := by
  constructor
  · intro h
    suffices ∀ p q, Relation.EqvGen G.Rel p q → (∀ e, G.path e.1 (tip e.2) = p →
        ∃ e', G.path e'.1 (tip e'.2) = q ∧ Relation.EqvGen (EndRel G) e e') ∧
        ∀ e, G.path e.1 (tip e.2) = q → ∃ e', G.path e'.1 (tip e'.2) = p ∧ Relation.EqvGen (EndRel G) e e' by
      obtain ⟨u, hu, k⟩ := (this _ _ (Quot.eqvGen_exact h)).1 e rfl
      exact k.trans _ _ _ (.rel _ _ (Or.inr hu))
    have step (s s' : S) (t) (h : G.letter s = G.letter s') (e : S × Bool)
        (he : G.path e.1 (tip e.2) = G.path s t) :
        ∃ e', G.path e'.1 (tip e'.2) = G.path s' t ∧ Relation.EqvGen (EndRel G) e e' := by
      have ht : IsEnd t := by
        rcases r.meet _ _ _ _ he with ⟨-, h⟩ | ⟨-, h⟩
        exacts [h ▸ isEnd_tip _, h]
      obtain ⟨b, rfl⟩ := ht.eq_tip
      exact ⟨(s', b), rfl, .trans _ (s, b) _ (.rel _ _ (Or.inr he)) (.rel _ _ (Or.inl ⟨h, rfl⟩))⟩
    intro p q h
    induction h with
    | rel p q h =>
      obtain ⟨s, s', t, h, rfl, rfl⟩ := h
      exact ⟨step s s' t h, step s' s t h.symm⟩
    | refl p => exact ⟨fun e he => ⟨e, he, .refl _⟩, fun e he => ⟨e, he, .refl _⟩⟩
    | symm p q h ih => exact ih.symm
    | trans p q u h k ih ih' =>
      constructor
      · intro e he
        obtain ⟨a, ha, x⟩ := ih.1 e he
        obtain ⟨b, hb, y⟩ := ih'.1 a ha
        exact ⟨b, hb, x.trans _ _ _ y⟩
      · intro e he
        obtain ⟨a, ha, x⟩ := ih'.2 e he
        obtain ⟨b, hb, y⟩ := ih.2 a ha
        exact ⟨b, hb, x.trans _ _ _ y⟩
  · intro h
    induction h with
    | rel e e' h =>
      rcases h with ⟨h, k⟩ | h
      · rw [k]; exact G.pt_eq_of h _
      · rw [h]
    | refl e => rfl
    | symm e e' h ih => exact ih.symm
    | trans e e' e'' h k ih ih' => exact ih.trans ih'

/-! ### The polygon of a word -/

lemma circ_eq {n : ℕ} (hn : 0 < n) {x y : ℝ} (hx : x ∈ Icc 0 (n : ℝ)) (hy : y ∈ Icc 0 (n : ℝ))
    (h : circ n x = circ n y) : x = y ∨ (x = 0 ∧ y = n) ∨ (x = n ∧ y = 0) := by
  have n0 : (0 : ℝ) < n := by exact_mod_cast hn
  rcases hx.2.eq_or_lt with rfl | hx'
  · rcases hy.2.eq_or_lt with rfl | hy'
    · exact Or.inl rfl
    · rw [circ_zero n hn] at h
      exact Or.inr (Or.inr ⟨rfl, (circ_inj hn ⟨le_rfl, n0⟩ ⟨hy.1, hy'⟩ h).symm⟩)
  · rcases hy.2.eq_or_lt with rfl | hy'
    · rw [circ_zero n hn] at h
      exact Or.inr (Or.inl ⟨circ_inj hn ⟨hx.1, hx'⟩ ⟨le_rfl, n0⟩ h, rfl⟩)
    · exact Or.inl (circ_inj hn ⟨hx.1, hx'⟩ ⟨hy.1, hy'⟩ h)

lemma dir_inj {b : Bool} {t u : ℝ} (h : dir b t = dir b u) : t = u := by
  cases b <;> simp [dir] at h <;> linarith

lemma dir_end {b : Bool} {t : I} (h : dir b t = 0 ∨ dir b t = 1) : IsEnd t := by
  have (h : (t : ℝ) = 0 ∨ (t : ℝ) = 1) : IsEnd t := h.imp Subtype.ext Subtype.ext
  apply this
  cases b <;> simp only [dir, ite_true, Bool.false_eq_true, ite_false] at h
  · rcases h with h | h
    exacts [Or.inr (by linarith), Or.inl (by linarith)]
  · exact h

theorem regular_poly (W : Word α) : Regular (poly W) := by
  refine ⟨fun i => ?_, fun i j t u h => ?_⟩
  · change Continuous fun t : I => circ W.length (i + dir W[i].2 t)
    unfold dir; split <;> fun_prop
  · have hn : 0 < W.length := i.pos
    have a := dir_mem W[i].2 t
    have b := dir_mem W[j].2 u
    have li : ((i : ℕ) : ℝ) + 1 ≤ W.length := by exact_mod_cast i.2
    have lj : ((j : ℕ) : ℝ) + 1 ≤ W.length := by exact_mod_cast j.2
    have i0 : (0 : ℝ) ≤ (i : ℕ) := Nat.cast_nonneg _
    have j0 : (0 : ℝ) ≤ (j : ℕ) := Nat.cast_nonneg _
    rcases circ_eq hn ⟨by linarith [a.1], by linarith [a.2]⟩ ⟨by linarith [b.1], by linarith [b.2]⟩ h
      with h | ⟨h, k⟩ | ⟨h, k⟩
    · rcases lt_trichotomy (i : ℕ) j with l | l | l
      · have l : ((i : ℕ) : ℝ) + 1 ≤ (j : ℕ) := by exact_mod_cast l
        exact Or.inr ⟨dir_end (b := W[i].2) (Or.inr (by linarith [a.2, b.1])),
          dir_end (b := W[j].2) (Or.inl (by linarith [a.2, b.1]))⟩
      · obtain rfl : i = j := Fin.ext l
        exact Or.inl ⟨rfl, Subtype.ext (dir_inj (add_left_cancel h))⟩
      · have l : ((j : ℕ) : ℝ) + 1 ≤ (i : ℕ) := by exact_mod_cast l
        exact Or.inr ⟨dir_end (b := W[i].2) (Or.inl (by linarith [a.1, b.2])),
          dir_end (b := W[j].2) (Or.inr (by linarith [a.1, b.2]))⟩
    · exact Or.inr ⟨dir_end (b := W[i].2) (Or.inl (by linarith [a.1])),
        dir_end (b := W[j].2) (Or.inr (by linarith [b.2]))⟩
    · exact Or.inr ⟨dir_end (b := W[i].2) (Or.inr (by linarith [a.2])),
        dir_end (b := W[j].2) (Or.inl (by linarith [b.1]))⟩

instance (W : Word α) : T2Space (Surface W) := t2 (regular_poly W)
instance : ConnectedSpace Disc := isConnected_iff_connectedSpace.mp
  ((convex_closedBall (0 : ℂ) 1).isConnected (by simp))
instance : PathConnectedSpace Disc := isPathConnected_iff_pathConnectedSpace.mp
  ((convex_closedBall (0 : ℂ) 1).isPathConnected (by simp))
instance (W : Word α) : PathConnectedSpace (Surface W) :=
  Quot.mk_surjective.pathConnectedSpace continuous_quot_mk

/-- The number of the corner at an end of the side `i`: it starts at the corner `i` and ends at `i + 1`,
or conversely if its letter is inverse. -/
def corner (W : Word α) (e : Fin W.length × Bool) : ℕ := if e.2 = W[e.1].2 then e.1 + 1 else e.1

lemma path_tip (W : Word α) (e : Fin W.length × Bool) :
    (poly W).path e.1 (tip e.2) = circ W.length (corner W e) := by
  obtain ⟨i, b⟩ := e
  change circ _ (_ + dir W[i].2 (tip b)) = _
  congr 1
  unfold corner dir tip
  dsimp only
  cases b <;> cases W[i].2 <;> simp

lemma circ_nat {n : ℕ} (hn : 0 < n) (k : ℕ) : circ n (k % n : ℕ) = circ n k := by
  have (q r : ℕ) : circ n ((r + n * q : ℕ) : ℝ) = circ n (r : ℝ) := by
    induction q with
    | zero => simp
    | succ q ih =>
      rw [← ih, show ((r + n * (q + 1) : ℕ) : ℝ) = ((r + n * q : ℕ) : ℝ) + n by push_cast; ring, circ_add n hn]
  conv_rhs => rw [← Nat.mod_add_div k n]
  exact (this _ _).symm

end
end Arche.Lessons.SurfaceWords.Points
