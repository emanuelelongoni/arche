import Arche.Lessons.Astra.CombCorridorsHardQuestions2.Shared

/-!
The corridor from a one-door room. We record the rooms already passed
and prove that their only exit is the door just taken to the current room.
-/

namespace Arche.Lessons.Astra.CombCorridorsHardQuestions2.Pairing

open Arche.Lessons.Astra.CombCorridorsHardQuestions2.Shared
open Arche.Lessons.Astra.CombCorridorsHardQuestions1
open Arche.Lessons.Astra.CombCorridorsHardQuestions1.Shared
open Arche.Lessons.Astra.CombCorridorsHardQuestions1.Doors

variable {V : Type} {G : SimpleGraph V} {u v x y : V}
  {P Q R S L M : List V} {n m : ℕ}

private lemma advance (h : IsRoom G u v P) (d : Door G u P x Q) : IsRoom G u v Q := by
  refine ⟨⟨jump_tour h.1.1 d.1, (jump_head d.1).trans h.1.2⟩, ?_⟩
  have a := h.1.2
  have b := h.2
  obtain ⟨A, B, k, j, -⟩ := d.1
  rw [k] at a b
  rw [j]
  cases A with
  | nil => exact (d.2 (Option.some.inj a)).elim
  | cons _ A => cases A <;> exact b

private lemma undo (h : Tour G P) (d : Door G u P x Q) : Door G u Q x P :=
  ⟨jump_rev h d.1, d.2⟩

private lemma one_door (one : (pivots G u P).ncard = 1)
    (d : Door G u P x Q) (e : Door G u P y R) : x = y := by
  obtain ⟨i, hi⟩ := Set.ncard_eq_one.mp one
  have hx : x ∈ pivots G u P := ⟨Q, d⟩
  have hy : y ∈ pivots G u P := ⟨R, e⟩
  rw [hi, Set.mem_singleton_iff] at hx hy
  exact hx.trans hy.symm

private lemma other_door (two : (pivots G u P).ncard = 2) (d : Door G u P x Q) :
    ∃ y, y ≠ x ∧ pivots G u P = {x, y} := by
  obtain ⟨i, j, ne, h⟩ := Set.ncard_eq_two.mp two
  have hx : x ∈ pivots G u P := ⟨Q, d⟩
  rw [h, Set.mem_insert_iff, Set.mem_singleton_iff] at hx
  rcases hx with rfl | rfl
  · exact ⟨_, ne.symm, h⟩
  · exact ⟨_, ne, h.trans (Set.pair_comm _ _)⟩

private lemma route_of_steps (w : Steps (Door G u) unitCost P L Q n) : Route G u P L Q := by
  unfold Route
  rwa [w.length]

private lemma backwards (p : Tour G P) (w : Steps (Door G u) unitCost P L Q n) :
    Steps (Door G u) unitCost Q L.reverse P n := by
  induction w with
  | nil => exact .nil _
  | @cons _ _ _ i xs _ d _ avoid ih =>
    rw [List.reverse_cons, add_comm]
    refine Routes.concat (ih (jump_tour p d.1)) (Routes.single (undo p d)) ?_
    intro j h e
    rw [List.getLast?_reverse] at h
    obtain rfl : i = j := Option.some.inj e
    exact avoid h

/-- After arriving through x there is only one possible continuation.
At the other endpoint even one more step would use the forbidden pivot. -/
private lemma after_entry (c : Cubic G) (p : Tour G P) (entry : Door G u P x S)
    (w : Steps (Door G u) unitCost P L Q n) (avoid : x ∉ L.head?)
    (stop : (pivots G u Q).ncard = 1)
    (b : Steps (Door G u) unitCost P M R m) (skip : x ∉ M.head?) : M <+: L := by
  induction w generalizing x S M R m with
  | nil =>
    cases b with
    | nil => exact List.nil_prefix
    | cons d _ _ => exact (skip (congrArg some (one_door stop d entry))).elim
  | @cons P T Q i xs k d _ a ih =>
    cases b with
    | nil => exact List.nil_prefix
    | @cons _ U _ j ys l e b f =>
      have eq := Determinism.next_unique c p entry.1 (Routes.single d) (Routes.single e)
        avoid skip rfl
      obtain rfl : i = j := Option.some.inj eq
      obtain rfl := jump_uniq p.simple d.1 e.1
      exact List.cons_prefix_cons.mpr ⟨rfl, ih (jump_tour p d.1) (undo p d) a stop b f⟩

private lemma from_end (c : Cubic G) (p : Tour G P)
    (start : (pivots G u P).ncard = 1) (stop : (pivots G u Q).ncard = 1)
    (ne : L ≠ []) (w : Steps (Door G u) unitCost P L Q n)
    (b : Steps (Door G u) unitCost P M R m) : M <+: L := by
  cases w with
  | nil => contradiction
  | cons d w a =>
    cases b with
    | nil => exact List.nil_prefix
    | cons e b f =>
      obtain rfl := one_door start d e
      obtain rfl := jump_uniq p.simple d.1 e.1
      exact List.cons_prefix_cons.mpr
        ⟨rfl, after_entry c (jump_tour p d.1) (undo p d) w a stop b f⟩

/-- Every positive walk between endpoints is the complete walk in
both directions. -/
theorem full {V : Type} {G : SimpleGraph V} (c : Cubic G) {u v : V}
    {P Q : Endpoint G u v} {L : List V}
    (ne : L ≠ []) (r : Route G u P.val L Q.val) :
    Forced G u v P Q L ∧ Forced G u v Q P L.reverse := by
  have p := P.property.1.1.1
  have q := Q.property.1.1.1
  have s := route_of_steps (backwards p r)
  have nrev : L.reverse ≠ [] := by simpa using ne
  exact ⟨⟨ne, r, fun _ _ b => from_end c p P.property.2 Q.property.2 ne r b⟩,
    ⟨nrev, s, fun _ _ b => from_end c q Q.property.2 P.property.2 nrev s b⟩⟩

/-- The two prefix conditions give the same pivots, and these determine the end. -/
theorem unique (c : Cubic G) {P Q R : Endpoint G u v}
    (a : Forced G u v P Q L) (b : Forced G u v P R M) : L = M ∧ Q = R := by
  have eq := (b.2.2 _ _ a.2.1).eq_of_length_le (a.2.2 _ _ b.2.1).length_le
  subst M
  exact ⟨rfl, Subtype.ext (Determinism.deterministic c P.property.1.1.1 a.2.1 b.2.1 rfl rfl).2⟩

/-- The rooms in A have already been passed. The only door from A to
a room outside A goes to Q by pivot x. -/
private def Exit (G : SimpleGraph V) (u : V) (A : Set (List V)) (Q : List V) (x : V) : Prop :=
  ∀ P ∈ A, ∀ y R, Door G u P y R → R ∈ A ∨ (R = Q ∧ y = x)

/-- If Q has a second door, its destination cannot be a repeated room.
After passing Q both its doors are accounted for. -/
private lemma extend_history {A : Set (List V)} (p : P ∈ A)
    (q : Tour G Q) (fresh : Q ∉ A) (entry : Door G u Q x P)
    (ex : Exit G u A Q x) (two : (pivots G u Q).ncard = 2) :
    ∃ y R, y ≠ x ∧ Door G u Q y R ∧ R ∉ insert Q A ∧ Exit G u (insert Q A) R y := by
  obtain ⟨y, ne, eq⟩ := other_door two entry
  obtain ⟨R, d⟩ := show y ∈ pivots G u Q by rw [eq]; simp
  refine ⟨y, R, ne, d, ?_, ?_⟩
  · rintro (same | old)
    · exact Choices.jump_ne q.simple d.1 same.symm
    · exact (ex R old y Q (undo q d)).elim fresh (fun h => ne h.2)
  · rintro Z (rfl | old) z T e
    · have h : z ∈ pivots G u Z := ⟨T, e⟩
      rw [eq, Set.mem_insert_iff, Set.mem_singleton_iff] at h
      rcases h with rfl | rfl
      · exact .inl (.inr ((jump_uniq q.simple entry.1 e.1) ▸ p))
      · exact .inr ⟨jump_uniq q.simple e.1 d.1, rfl⟩
    · left
      exact (ex Z old z T e).elim Or.inr (fun h => Or.inl h.1)

/-- The number of all tours bounds the number of rooms still available.
Each step adds a fresh room to the history and preserves its sole exit. -/
private lemma finish_walk
    (count : ∀ P, IsRoom G u v P →
      (pivots G u P).ncard = 1 ∨ (pivots G u P).ncard = 2) (fuel : ℕ) :
    ∀ (A : Set (List V)) (P Q : List V) (x : V),
      A ⊆ {J | Tour G J} → {J | Tour G J}.ncard ≤ A.ncard + fuel →
      P ∈ A → IsRoom G u v Q → Q ∉ A → Door G u Q x P → Exit G u A Q x →
      ∃ R : Endpoint G u v, R.val ∉ A ∧ ∃ L, Route G u Q L R.val ∧ x ∉ L.head? := by
  induction fuel with
  | zero =>
    intro A P Q x sub bound _ q fresh _ _
    have lt := Set.ncard_lt_ncard ⟨sub, fun rev => fresh (rev q.1.1)⟩ (Corridor.fin q.1.1)
    omega
  | succ k ih =>
    intro A P Q x sub bound p q fresh entry ex
    rcases count Q q with one | two
    · exact ⟨⟨Q, q, one⟩, fresh, [], .nil _, by simp⟩
    obtain ⟨y, R, ne, d, hr, ex'⟩ := extend_history p q.1.1 fresh entry ex two
    have sub' : insert Q A ⊆ {J | Tour G J} := Set.insert_subset q.1.1 sub
    have bound' : {J | Tour G J}.ncard ≤ (insert Q A).ncard + k := by
      rw [Set.ncard_insert_of_notMem fresh ((Corridor.fin q.1.1).subset sub)]
      omega
    obtain ⟨T, ht, L, r, avoid⟩ := ih _ Q R y sub' bound' (Set.mem_insert _ _) (advance q d)
      hr (undo q.1.1 d) ex'
    exact ⟨T, fun h => ht (.inr h), y :: L, route_of_steps (.cons d r avoid),
      fun e => ne (Option.some.inj e)⟩

private lemma partner (c : Cubic G)
    (count : ∀ P, IsRoom G u v P →
      (pivots G u P).ncard = 1 ∨ (pivots G u P).ncard = 2) (P : Endpoint G u v) :
    ∃ Q : Endpoint G u v, Q ≠ P ∧ ∃ L, Forced G u v P Q L ∧ Forced G u v Q P L.reverse := by
  have p := P.property.1
  obtain ⟨x, eq⟩ := Set.ncard_eq_one.mp P.property.2
  obtain ⟨Q, d⟩ := show x ∈ pivots G u P.val by rw [eq]; exact Set.mem_singleton _
  have ex : Exit G u {P.val} Q x := by
    intro Z h y R e
    obtain rfl := Set.mem_singleton_iff.mp h
    have yx := one_door P.property.2 e d
    subst y
    exact .inr ⟨jump_uniq p.1.1.simple e.1 d.1, rfl⟩
  obtain ⟨R, hr, L, r, avoid⟩ := finish_walk count {J | Tour G J}.ncard {P.val} P.val Q x
    (Set.singleton_subset_iff.mpr p.1.1) (Nat.le_add_left _ _) (Set.mem_singleton _)
    (advance p d) (fun h => Choices.jump_ne p.1.1.simple d.1 (Set.mem_singleton_iff.mp h).symm)
    (undo p.1.1 d) ex
  exact ⟨R, fun e => hr (Set.mem_singleton_iff.mpr (congrArg Subtype.val e)), x :: L,
    full c (List.cons_ne_nil _ _) (route_of_steps (.cons d r avoid))⟩

/-- A one-door room is paired with the other end of its corridor.
Starting there runs through the very same doors in reverse order. -/
theorem pairing {V : Type} [Finite V] {G : SimpleGraph V} (c : Cubic G) {u v : V}
    (count : ∀ P, IsRoom G u v P →
      (pivots G u P).ncard = 1 ∨ (pivots G u P).ncard = 2) :
    ∃ mate : Endpoint G u v → Endpoint G u v, Function.Involutive mate ∧
      ∀ P, mate P ≠ P ∧ ∃ L, Forced G u v P (mate P) L ∧ Forced G u v (mate P) P L.reverse := by
  choose mate diff runs using partner c count
  refine ⟨mate, ?_, fun P => ⟨diff P, runs P⟩⟩
  intro P
  obtain ⟨L, _, back⟩ := runs P
  obtain ⟨M, forth, _⟩ := runs (mate P)
  exact (unique c forth back).2

end Arche.Lessons.Astra.CombCorridorsHardQuestions2.Pairing
