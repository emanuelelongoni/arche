import Mathlib

/-! Certificate of `x.grp.free.von-dyck.08.solution`. Written by DeepSeek V4.1 Flash, read against the text by two Opus 5.6 readers. -/
namespace Arche.Lessons.EasyPieces.MovesOnWords

universe u v

abbrev Word (X : Type u) := List (X × Bool)

def invLetter {X : Type u} (y : X × Bool) : X × Bool := (y.1, !y.2)

@[simp] lemma invLetter_inv {X : Type u} (y : X × Bool) : invLetter (invLetter y) = y := by
  rcases y with ⟨x, b⟩
  cases b <;> rfl

@[simp] lemma invRev_singleton {X : Type u} (a : X × Bool) :
    FreeGroup.invRev [a] = [invLetter a] := rfl

lemma invRev_cons' {X : Type u} (a : X × Bool) (t : Word X) :
    FreeGroup.invRev (a :: t) = FreeGroup.invRev t ++ [invLetter a] := by
  rw [FreeGroup.invRev_cons, invRev_singleton]

@[simp] lemma invRev_cons'_simp {X : Type u} (a : X × Bool) (t : Word X) :
    FreeGroup.invRev (a :: t) = FreeGroup.invRev t ++ [invLetter a] :=
  invRev_cons' a t

@[simp] lemma invRev_pair {X : Type u} (y : X × Bool) :
    FreeGroup.invRev [y, invLetter y] = [y, invLetter y] := by
  rcases y with ⟨x, b⟩
  cases b <;> rfl

inductive Step {X : Type u} (R : Set (Word X)) : Word X → Word X → Prop
  | insert_inv (p q : Word X) (y : X × Bool) :
      Step R (p ++ q) (p ++ y :: invLetter y :: q)
  | delete_inv (p q : Word X) (y : X × Bool) :
      Step R (p ++ y :: invLetter y :: q) (p ++ q)
  | insert_rel (p q : Word X) {r : Word X} (hr : r ∈ R) :
      Step R (p ++ q) (p ++ r ++ q)
  | delete_rel (p q : Word X) {r : Word X} (hr : r ∈ R) :
      Step R (p ++ r ++ q) (p ++ q)
  | insert_invRel (p q : Word X) {r : Word X} (hr : r ∈ R) :
      Step R (p ++ q) (p ++ FreeGroup.invRev r ++ q)
  | delete_invRel (p q : Word X) {r : Word X} (hr : r ∈ R) :
      Step R (p ++ FreeGroup.invRev r ++ q) (p ++ q)

abbrev Move {X : Type u} (R : Set (Word X)) : Word X → Word X → Prop :=
  Relation.ReflTransGen (Step R)

lemma Step.symm {X : Type u} {R : Set (Word X)} {a b : Word X}
    (h : Step R a b) : Step R b a := by
  cases h with
  | insert_inv p q y => exact Step.delete_inv p q y
  | delete_inv p q y => exact Step.insert_inv p q y
  | insert_rel p q hr => exact Step.delete_rel p q hr
  | delete_rel p q hr => exact Step.insert_rel p q hr
  | insert_invRel p q hr => exact Step.delete_invRel p q hr
  | delete_invRel p q hr => exact Step.insert_invRel p q hr

lemma Move.symm {X : Type u} {R : Set (Word X)} {a b : Word X}
    (h : Move R a b) : Move R b a := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hstep ih =>
      exact (Relation.ReflTransGen.single (Step.symm hstep)).trans ih

lemma Step.append_context {X : Type u} {R : Set (Word X)}
    (p q : Word X) {a b : Word X} (h : Step R a b) :
    Step R (p ++ a ++ q) (p ++ b ++ q) := by
  cases h with
  | insert_inv u w y =>
      simpa [List.append_assoc] using
        (Step.insert_inv (R := R) (p := p ++ u) (q := w ++ q) y)
  | delete_inv u w y =>
      simpa [List.append_assoc] using
        (Step.delete_inv (R := R) (p := p ++ u) (q := w ++ q) y)
  | insert_rel u w hr =>
      simpa [List.append_assoc] using
        (Step.insert_rel (R := R) (p := p ++ u) (q := w ++ q) hr)
  | delete_rel u w hr =>
      simpa [List.append_assoc] using
        (Step.delete_rel (R := R) (p := p ++ u) (q := w ++ q) hr)
  | insert_invRel u w hr =>
      simpa [List.append_assoc] using
        (Step.insert_invRel (R := R) (p := p ++ u) (q := w ++ q) hr)
  | delete_invRel u w hr =>
      simpa [List.append_assoc] using
        (Step.delete_invRel (R := R) (p := p ++ u) (q := w ++ q) hr)

lemma Move.append_context {X : Type u} {R : Set (Word X)}
    (p q : Word X) {a b : Word X} (h : Move R a b) :
    Move R (p ++ a ++ q) (p ++ b ++ q) := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hstep ih =>
      exact Relation.ReflTransGen.trans ih
        (Relation.ReflTransGen.single (Step.append_context p q hstep))

lemma Move.append_left {X : Type u} {R : Set (Word X)}
    (p : Word X) {a b : Word X} (h : Move R a b) :
    Move R (p ++ a) (p ++ b) := by
  simpa using Move.append_context (R := R) p [] h

lemma Move.append_right {X : Type u} {R : Set (Word X)}
    (q : Word X) {a b : Word X} (h : Move R a b) :
    Move R (a ++ q) (b ++ q) := by
  simpa using Move.append_context (R := R) [] q h

lemma Step.invRev {X : Type u} {R : Set (Word X)} {a b : Word X}
    (h : Step R a b) : Step R (FreeGroup.invRev a) (FreeGroup.invRev b) := by
  cases h with
  | insert_inv p q y =>
      simpa [FreeGroup.invRev_append, List.append_assoc] using
        (Step.insert_inv (R := R) (p := FreeGroup.invRev q) (q := FreeGroup.invRev p) y)
  | delete_inv p q y =>
      simpa [FreeGroup.invRev_append, List.append_assoc] using
        (Step.delete_inv (R := R) (p := FreeGroup.invRev q) (q := FreeGroup.invRev p) y)
  | insert_rel p q hr =>
      simpa [FreeGroup.invRev_append, List.append_assoc] using
        (Step.insert_invRel (R := R) (p := FreeGroup.invRev q) (q := FreeGroup.invRev p) hr)
  | delete_rel p q hr =>
      simpa [FreeGroup.invRev_append, List.append_assoc] using
        (Step.delete_invRel (R := R) (p := FreeGroup.invRev q) (q := FreeGroup.invRev p) hr)
  | insert_invRel p q hr =>
      simpa [FreeGroup.invRev_append, FreeGroup.invRev_invRev, List.append_assoc] using
        (Step.insert_rel (R := R) (p := FreeGroup.invRev q) (q := FreeGroup.invRev p) hr)
  | delete_invRel p q hr =>
      simpa [FreeGroup.invRev_append, FreeGroup.invRev_invRev, List.append_assoc] using
        (Step.delete_rel (R := R) (p := FreeGroup.invRev q) (q := FreeGroup.invRev p) hr)

lemma Move.invRev {X : Type u} {R : Set (Word X)} {a b : Word X}
    (h : Move R a b) : Move R (FreeGroup.invRev a) (FreeGroup.invRev b) := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hstep ih =>
      exact Relation.ReflTransGen.trans ih
        (Relation.ReflTransGen.single (Step.invRev hstep))

lemma Step.of_redStep {X : Type u} {R : Set (Word X)} {a b : Word X}
    (h : FreeGroup.Red.Step a b) : Step R a b := by
  cases h with
  | @not L₁ L₂ x b =>
      simpa [invLetter] using
        (Step.delete_inv (R := R) L₁ L₂ (x, b))

lemma Move.of_red {X : Type u} {R : Set (Word X)} {a b : Word X}
    (h : FreeGroup.Red a b) : Move R a b := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hstep ih =>
      exact Relation.ReflTransGen.trans ih
        (Relation.ReflTransGen.single (Step.of_redStep hstep))

lemma Move.cancel {X : Type u} {R : Set (Word X)} (p : Word X) :
    Move R (p ++ FreeGroup.invRev p) [] := by
  induction p with
  | nil => exact Relation.ReflTransGen.refl
  | cons a t ih =>
      have hctx := Move.append_context (R := R) [a] [invLetter a] ih
      have hpair : Move R [a, invLetter a] [] :=
        Relation.ReflTransGen.single (Step.delete_inv (R := R) [] [] a)
      have htrans := hctx.trans hpair
      simpa [List.append_assoc] using htrans

lemma Move.insert_invPairs {X : Type u} {R : Set (Word X)} (L M : Word X) :
    Move R L (L ++ FreeGroup.invRev M ++ M) := by
  induction M generalizing L with
  | nil => simpa using (Relation.ReflTransGen.refl : Move R L L)
  | cons a t ih =>
      have h := ih L
      have hstep :
          Step R ((L ++ FreeGroup.invRev t) ++ t)
            ((L ++ FreeGroup.invRev t) ++ invLetter a :: a :: t) := by
        simpa [invLetter_inv] using
          (Step.insert_inv (R := R) (L ++ FreeGroup.invRev t) t (invLetter a))
      have htrans := h.trans (Relation.ReflTransGen.single hstep)
      simpa [List.append_assoc] using htrans

def relSet {X : Type u} (R : Set (Word X)) : Set (FreeGroup X) :=
  {g | ∃ r ∈ R, FreeGroup.mk r = g}

def bar {X : Type u} (R : Set (Word X)) (w : Word X) : PresentedGroup (relSet R) :=
  PresentedGroup.mk (relSet R) (FreeGroup.mk w)

def eval {X : Type u} {H : Type v} [Group H] (φ : X → H) (w : Word X) : H :=
  FreeGroup.lift φ (FreeGroup.mk w)

lemma fg_mk_append {X : Type u} (u v : Word X) :
    FreeGroup.mk (u ++ v) = FreeGroup.mk u * FreeGroup.mk v := by
  rw [← FreeGroup.mul_mk]

lemma bar_append {X : Type u} {R : Set (Word X)} (u v : Word X) :
    bar R (u ++ v) = bar R u * bar R v := by
  rw [bar, bar, bar, ← FreeGroup.mul_mk, map_mul]

lemma bar_rel {X : Type u} {R : Set (Word X)} {r : Word X} (hr : r ∈ R) :
    bar R r = 1 := by
  exact PresentedGroup.one_of_mem (rels := relSet R) ⟨r, hr, rfl⟩

lemma bar_invRev_any {X : Type u} {R : Set (Word X)} (u : Word X) :
    bar R (FreeGroup.invRev u) = (bar R u)⁻¹ := by
  rw [bar, bar, ← FreeGroup.inv_mk]
  rw [map_inv]

lemma bar_invRev {X : Type u} {R : Set (Word X)} {r : Word X} (hr : r ∈ R) :
    bar R (FreeGroup.invRev r) = 1 := by
  rw [bar_invRev_any, bar_rel hr, inv_one]

lemma bar_step {X : Type u} {R : Set (Word X)} {a b : Word X}
    (h : Step R a b) : bar R a = bar R b := by
  cases h with
  | insert_inv p q y =>
      have hfree : FreeGroup.mk (p ++ y :: invLetter y :: q) = FreeGroup.mk (p ++ q) :=
        Quot.sound (FreeGroup.Red.Step.not (L₁ := p) (L₂ := q) (x := y.1) (b := y.2))
      simpa [bar] using congrArg (PresentedGroup.mk (relSet R)) hfree.symm
  | delete_inv p q y =>
      have hfree : FreeGroup.mk (p ++ y :: invLetter y :: q) = FreeGroup.mk (p ++ q) :=
        Quot.sound (FreeGroup.Red.Step.not (L₁ := p) (L₂ := q) (x := y.1) (b := y.2))
      simpa [bar] using congrArg (PresentedGroup.mk (relSet R)) hfree
  | insert_rel p q hr =>
      simp [bar_append, bar_rel (R := R) hr]
  | delete_rel p q hr =>
      simp [bar_append, bar_rel (R := R) hr]
  | insert_invRel p q hr =>
      simp [bar_append, bar_invRev (R := R) hr]
  | delete_invRel p q hr =>
      simp [bar_append, bar_invRev (R := R) hr]

lemma Move.bar {X : Type u} {R : Set (Word X)} {a b : Word X}
    (h : Move R a b) : bar R a = bar R b := by
  induction h with
  | refl => rfl
  | tail _ hstep ih => exact ih.trans (bar_step hstep)

lemma eval_append {X : Type u} {H : Type v} [Group H] (φ : X → H) (u v : Word X) :
    eval φ (u ++ v) = eval φ u * eval φ v := by
  rw [eval, eval, eval, ← FreeGroup.mul_mk, map_mul]

lemma eval_invRev {X : Type u} {H : Type v} [Group H] (φ : X → H) (u : Word X) :
    eval φ (FreeGroup.invRev u) = (eval φ u)⁻¹ := by
  rw [eval, eval, ← FreeGroup.inv_mk, map_inv]

lemma Step.eval {X : Type u} {H : Type v} [Group H] {R : Set (Word X)}
    {φ : X → H} (hR : ∀ r ∈ R, eval φ r = 1) {a b : Word X}
    (h : Step R a b) : eval φ a = eval φ b := by
  cases h with
  | insert_inv p q y =>
      have hfree : FreeGroup.mk (p ++ y :: invLetter y :: q) = FreeGroup.mk (p ++ q) :=
        Quot.sound (FreeGroup.Red.Step.not (L₁ := p) (L₂ := q) (x := y.1) (b := y.2))
      exact congrArg (FreeGroup.lift φ) hfree.symm
  | delete_inv p q y =>
      have hfree : FreeGroup.mk (p ++ y :: invLetter y :: q) = FreeGroup.mk (p ++ q) :=
        Quot.sound (FreeGroup.Red.Step.not (L₁ := p) (L₂ := q) (x := y.1) (b := y.2))
      exact congrArg (FreeGroup.lift φ) hfree
  | insert_rel p q hr =>
      simp [eval_append, hR _ hr]
  | delete_rel p q hr =>
      simp [eval_append, hR _ hr]
  | insert_invRel p q hr =>
      simp [eval_append, eval_invRev, hR _ hr]
  | delete_invRel p q hr =>
      simp [eval_append, eval_invRev, hR _ hr]

lemma Move.eval {X : Type u} {H : Type v} [Group H] {R : Set (Word X)}
    {φ : X → H} (hR : ∀ r ∈ R, eval φ r = 1) {a b : Word X}
    (h : Move R a b) : eval φ a = eval φ b := by
  induction h with
  | refl => rfl
  | tail _ hstep ih => exact ih.trans (Step.eval hR hstep)

def moveKernel {X : Type u} (R : Set (Word X)) : Subgroup (FreeGroup X) where
  carrier := {x | ∃ w : Word X, FreeGroup.mk w = x ∧ Move R w []}
  one_mem' := ⟨[], rfl, Relation.ReflTransGen.refl⟩
  mul_mem' := by
    rintro x y ⟨u, rfl, hu⟩ ⟨v, rfl, hv⟩
    refine ⟨u ++ v, ?_, ?_⟩
    · rw [← FreeGroup.mul_mk]
    · have h1 := Move.append_right (R := R) v hu
      have h2 := h1.trans hv
      simpa using h2
  inv_mem' := by
    rintro x ⟨u, rfl, hu⟩
    refine ⟨FreeGroup.invRev u, ?_, ?_⟩
    · rw [← FreeGroup.inv_mk]
    · simpa using (Move.invRev (R := R) hu : Move R (FreeGroup.invRev u) [])

instance moveKernel_normal {X : Type u} (R : Set (Word X)) :
    (moveKernel R).Normal where
  conj_mem := by
    rintro n ⟨u, rfl, hu⟩ g
    obtain ⟨p, hp⟩ := Quot.exists_rep g
    change FreeGroup.mk p = g at hp
    refine ⟨p ++ u ++ FreeGroup.invRev p, ?_, ?_⟩
    · have hrep : FreeGroup.mk (p ++ u ++ FreeGroup.invRev p) =
          (FreeGroup.mk p * FreeGroup.mk u) * (FreeGroup.mk p)⁻¹ := by
        rw [fg_mk_append, fg_mk_append, ← FreeGroup.inv_mk]
      rw [hrep, hp]
    · have h1 := Move.append_context (R := R) p (FreeGroup.invRev p) hu
      have h1' : Move R (p ++ u ++ FreeGroup.invRev p) (p ++ FreeGroup.invRev p) := by
        simpa using h1
      have h2 := Move.cancel (R := R) p
      exact h1'.trans h2

lemma relSet_subset_moveKernel {X : Type u} {R : Set (Word X)} :
    relSet R ⊆ moveKernel R := by
  rintro x ⟨r, hr, rfl⟩
  refine ⟨r, rfl, Relation.ReflTransGen.single ?_⟩
  simpa using (Step.delete_rel (R := R) [] [] hr)

lemma move_of_mem_normalClosure {X : Type u} {R : Set (Word X)} {w : Word X}
    (h : FreeGroup.mk w ∈ Subgroup.normalClosure (relSet R)) : Move R w [] := by
  have hle : Subgroup.normalClosure (relSet R) ≤ moveKernel R :=
    Subgroup.normalClosure_le_normal (N := moveKernel R) relSet_subset_moveKernel
  have hmem : FreeGroup.mk w ∈ moveKernel R := hle h
  rcases hmem with ⟨w', hw', hmove'⟩
  obtain ⟨z, hw'z, hwz⟩ := (FreeGroup.Red.exact).1 hw'
  have hwz_move : Move R w z := Move.of_red hwz
  have hw'z_move : Move R w' z := Move.of_red hw'z
  exact hwz_move.trans ((Move.symm hw'z_move).trans hmove')

lemma bar_eq_one_iff {X : Type u} {R : Set (Word X)} (w : Word X) :
    bar R w = 1 ↔ Move R w [] := by
  constructor
  · intro h
    have hmem : FreeGroup.mk w ∈ Subgroup.normalClosure (relSet R) :=
      (PresentedGroup.mk_eq_one_iff).1 h
    exact move_of_mem_normalClosure hmem
  · intro h
    have hbar := Move.bar h
    have hbar0 : bar R [] = 1 := by
      rw [bar, ← FreeGroup.one_eq_mk, map_one]
    exact hbar.trans hbar0

lemma move_of_bar_eq {X : Type u} {R : Set (Word X)} {u v : Word X}
    (h : bar R u = bar R v) : Move R u v := by
  have hEq : bar R (u ++ FreeGroup.invRev v) = 1 := by
    simp [bar_append, h, bar_invRev_any]
  have hm : Move R (u ++ FreeGroup.invRev v) [] :=
    (bar_eq_one_iff (u ++ FreeGroup.invRev v)).1 hEq
  have h1 : Move R u (u ++ FreeGroup.invRev v ++ v) :=
    Move.insert_invPairs (R := R) u v
  have h2 : Move R (u ++ FreeGroup.invRev v ++ v) v := by
    have := Move.append_right (R := R) v hm
    simpa [List.append_assoc] using this
  exact h1.trans h2

lemma eval_eq_of_bar_eq {X : Type u} {H : Type v} [Group H]
    {R : Set (Word X)} {φ : X → H}
    (hR : ∀ r ∈ R, eval φ r = 1) {u v : Word X}
    (h : bar R u = bar R v) : eval φ u = eval φ v :=
  Move.eval hR (move_of_bar_eq h)

theorem main {X : Type u} {H : Type v} [Group H]
    (R : Set (Word X)) (φ : X → H)
    (hR : ∀ r ∈ R, eval φ r = 1) :
    (∀ w : Word X, bar R w = 1 ↔ Move R w []) ∧
    (∀ u v : Word X, bar R u = bar R v → Move R u v) ∧
    (∀ u v : Word X, bar R u = bar R v →
      bar R (u ++ FreeGroup.invRev v) = 1) ∧
    (∀ u v : Word X, bar R u = bar R v →
      Move R (u ++ FreeGroup.invRev v) []) ∧
    (∀ u v : Word X, Move R u (u ++ FreeGroup.invRev v ++ v)) ∧
    (∀ u v : Word X, bar R u = bar R v →
      Move R (u ++ FreeGroup.invRev v ++ v) v) ∧
    (∀ u v : Word X, Step R u v → eval φ u = eval φ v) ∧
    (∀ u v : Word X, Move R u v → eval φ u = eval φ v) ∧
    (∀ u v : Word X, bar R u = bar R v → eval φ u = eval φ v) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro w
    exact bar_eq_one_iff w
  · intro u v h
    exact move_of_bar_eq h
  · intro u v h
    simp [bar_append, h, bar_invRev_any]
  · intro u v h
    have h1 : bar R (u ++ FreeGroup.invRev v) = 1 := by
      simp [bar_append, h, bar_invRev_any]
    exact (bar_eq_one_iff (u ++ FreeGroup.invRev v)).1 h1
  · intro u v
    exact Move.insert_invPairs (R := R) u v
  · intro u v h
    have h1 : bar R (u ++ FreeGroup.invRev v) = 1 := by
      simp [bar_append, h, bar_invRev_any]
    have hm : Move R (u ++ FreeGroup.invRev v) [] :=
      (bar_eq_one_iff (u ++ FreeGroup.invRev v)).1 h1
    have := Move.append_right (R := R) v hm
    simpa [List.append_assoc] using this
  · intro u v h
    exact Step.eval hR h
  · intro u v h
    exact Move.eval hR h
  · intro u v h
    exact eval_eq_of_bar_eq hR h

end Arche.Lessons.EasyPieces.MovesOnWords