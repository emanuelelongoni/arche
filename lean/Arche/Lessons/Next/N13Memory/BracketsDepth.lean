import Arche.Lessons.Next.N13Memory.Brackets

/-! Brackets of bounded depth: the automaton that remembers only the height. -/
namespace Arche.Lessons.Next.N13Memory.BracketsDepth
open Brackets Br

/-- The language `B_d` of the balanced words in which no beginning is higher than `d`. -/
def Bd (d : ℕ) : Language Br := {w | Balanced w ∧ ∀ p, p <+: w → height p ≤ d}

/-- What may follow at the height `h`: all later heights are determined by `h` and the letters. -/
def future (d h : ℕ) : Language Br :=
  {w | (h : ℤ) + height w = 0 ∧ ∀ p, p <+: w → 0 ≤ (h : ℤ) + height p ∧ (h : ℤ) + height p ≤ d}

lemma mem_future {d h : ℕ} {w : List Br} : w ∈ future d h ↔ (h : ℤ) + height w = 0 ∧
    ∀ p, p <+: w → 0 ≤ (h : ℤ) + height p ∧ (h : ℤ) + height p ≤ d := Iff.rfl

/-- If a beginning of `u` has a negative height or a height greater than `d`, the future of `u`
is empty (`0` in Mathlib). -/
lemma lost {d : ℕ} {u p : List Br} (hp : p <+: u) (bad : height p < 0 ∨ (d : ℤ) < height p) :
    (Bd d).leftQuotient u = 0 := by
  ext w
  refine ⟨fun h => ?_, fun h => h.elim⟩
  have h : u ++ w ∈ Bd d := h
  have l := h.1.2 p (hp.trans (List.prefix_append _ _))
  have r := h.2 p (hp.trans (List.prefix_append _ _))
  omega

/-- Otherwise the future depends only on the height `h` of `u`. -/
lemma alive {d h : ℕ} {u : List Br} (hu : height u = h)
    (ok : ∀ p, p <+: u → 0 ≤ height p ∧ height p ≤ d) :
    (Bd d).leftQuotient u = future d h := by
  ext w
  rw [mem_future]
  constructor
  · intro m
    have m : u ++ w ∈ Bd d := m
    refine ⟨by rw [← hu, ← height_append]; exact m.1.1, fun p hp => ?_⟩
    have q : u ++ p <+: u ++ w := (List.prefix_append_right_inj u).mpr hp
    rw [← hu, ← height_append]
    exact ⟨m.1.2 _ q, m.2 _ q⟩
  · rintro ⟨z, m⟩
    have all (p) (hp : p <+: u ++ w) : 0 ≤ height p ∧ height p ≤ d := by
      rcases prefix_append hp with h | ⟨s, rfl, h⟩
      · exact ok p h
      · rw [height_append, hu]; exact m s h
    exact ⟨⟨by rw [height_append, hu]; exact z, fun p hp => (all p hp).1⟩, fun p hp => (all p hp).2⟩

/-- The word `b^k` is in the future for the height `h ≤ d` if and only if `k = h`. -/
lemma mark {d h k : ℕ} (hd : h ≤ d) : List.replicate k b ∈ future d h ↔ k = h := by
  rw [mem_future]
  constructor
  · intro m
    have := m.1
    rw [height_replicate_b] at this; omega
  · rintro rfl
    refine ⟨by rw [height_replicate_b]; ring, fun p hp => ?_⟩
    obtain ⟨l, e⟩ := List.prefix_replicate_iff.mp hp
    rw [e, height_replicate_b]; omega

/-- The futures, one for each number up to `d` and the empty one. -/
def futures (d : ℕ) : Option (Fin (d + 1)) → Language Br
  | some h => future d h
  | none => 0

/-- They are different from one another. -/
lemma futures_injective (d : ℕ) : Function.Injective (futures d) := by
  have ne (h : Fin (d + 1)) : future d h ≠ 0 := fun e => by
    have m := (mark (d := d) (h := h) (k := h) (by omega)).mpr rfl
    rw [e] at m
    exact m
  rintro (_ | h) (_ | k) e
  · rfl
  · exact (ne k e.symm).elim
  · exact (ne h e).elim
  · have e : future d h = future d k := e
    have m := (mark (d := d) (h := h) (k := h) (by omega)).mpr rfl
    rw [e] at m
    exact congrArg some (Fin.ext ((mark (by omega)).mp m))

/-- All occur, for the words `a^h` and for the word `b`, and there are no others. -/
lemma range_futures (d : ℕ) : Set.range (Bd d).leftQuotient = Set.range (futures d) := by
  apply Set.Subset.antisymm
  · rintro _ ⟨u, rfl⟩
    by_cases ok : ∀ p, p <+: u → 0 ≤ height p ∧ height p ≤ d
    · obtain ⟨l, r⟩ := ok u (List.prefix_refl u)
      obtain ⟨h, e⟩ := Int.eq_ofNat_of_zero_le l
      exact ⟨some ⟨h, by omega⟩, (alive e ok).symm⟩
    · push Not at ok
      obtain ⟨p, hp, bad⟩ := ok
      exact ⟨none, (lost hp (by by_contra! c; have := bad c.1; omega)).symm⟩
  · rintro _ ⟨_ | h, rfl⟩
    · exact ⟨[b], lost (List.prefix_refl _) (.inl (by simp))⟩
    · refine ⟨List.replicate h a, alive (height_replicate_a _) fun p hp => ?_⟩
      obtain ⟨l, e⟩ := List.prefix_replicate_iff.mp hp
      rw [e, height_replicate_a]; omega

/-- Step 3: the language `B_d` has exactly `d + 2` futures. -/
theorem count (d : ℕ) : (Set.range (Bd d).leftQuotient).ncard = d + 2 := by
  rw [range_futures, ← Set.image_univ, Set.ncard_image_of_injective _ (futures_injective d),
    Set.ncard_univ]
  simp

/-- The automaton of the answer. Its states are the heights `0, …, d` and one state `none` for
words that are lost. -/
def M (d : ℕ) : DFA Br (Option (Fin (d + 1))) where
  start := some 0
  accept := {some 0}
  step
    | some h, .a => if l : h.val + 1 < d + 1 then some ⟨h + 1, l⟩ else none
    | some h, .b => if h.val = 0 then none else some ⟨h - 1, by omega⟩
    | none, _ => none

lemma future_cons {d h : ℕ} (hd : h ≤ d) (x : Br) (w : List Br) : x :: w ∈ future d h ↔
    (h : ℤ) + height (x :: w) = 0 ∧ ∀ p, p <+: w →
      0 ≤ (h : ℤ) + height (x :: p) ∧ (h : ℤ) + height (x :: p) ≤ d := by
  rw [mem_future]
  refine and_congr_right fun _ => ⟨fun m p hp => m _ (List.cons_prefix_cons.mpr ⟨rfl, hp⟩), ?_⟩
  intro m p hp
  rcases List.prefix_cons_iff.mp hp with rfl | ⟨t, rfl, ht⟩
  · rw [height_nil]; omega
  · exact m t ht

/-- From each state the automaton accepts the future that belongs to it. -/
lemma accepts_from (d : ℕ) (w : List Br) : ∀ q, w ∈ (M d).acceptsFrom q ↔ w ∈ futures d q := by
  induction w with
  | nil =>
    rintro (_ | h)
    · change (none : Option (Fin (d + 1))) ∈ ({some 0} : Set _) ↔ False
      simp
    · change some h ∈ ({some 0} : Set (Option (Fin (d + 1)))) ↔ [] ∈ future d h
      rw [mem_future, Set.mem_singleton_iff, Option.some_inj, Fin.ext_iff]
      constructor
      · intro e
        refine ⟨by simp [e], fun p hp => ?_⟩
        rw [List.prefix_nil.mp hp, height_nil]; omega
      · intro m
        have := m.1
        rw [height_nil] at this
        simp only [Fin.val_zero]; omega
  | cons x w ih =>
    intro q
    have st : x :: w ∈ (M d).acceptsFrom q ↔ w ∈ (M d).acceptsFrom ((M d).step q x) := Iff.rfl
    rw [st, ih]
    rcases q with _ | h
    · exact Iff.rfl
    have hh := h.isLt
    change _ ↔ x :: w ∈ future d h
    rw [future_cons (by omega)]
    cases x with
    | a =>
      by_cases l : h.val + 1 < d + 1
      · have e : (M d).step (some h) .a = some ⟨h + 1, l⟩ := dite_eq_left l
        rw [e]
        change w ∈ future d (h + 1) ↔ _
        rw [mem_future]
        simp only [height_a, Nat.cast_add, Nat.cast_one, add_assoc, add_comm (1 : ℤ)]
      · have e : (M d).step (some h) .a = none := dite_eq_right l
        rw [e]
        refine ⟨fun m => m.elim, fun m => ?_⟩
        have := (m.2 [] List.nil_prefix).2
        rw [height_a, height_nil] at this; omega
    | b =>
      by_cases l : h.val = 0
      · have e : (M d).step (some h) .b = none := ite_eq_left l
        rw [e]
        refine ⟨fun m => m.elim, fun m => ?_⟩
        have := (m.2 [] List.nil_prefix).1
        rw [height_b, height_nil] at this; omega
      · have e : (M d).step (some h) .b = some ⟨h - 1, by omega⟩ := ite_eq_right l
        rw [e]
        change w ∈ future d (h - 1) ↔ _
        rw [mem_future]
        have c (z : ℤ) : ((h.val - 1 : ℕ) : ℤ) + z = h.val + (z - 1) := by omega
        simp only [height_b, c]

/-- The automaton that remembers the height accepts `B_d`. -/
theorem automaton (d : ℕ) : (M d).accepts = Bd d := by
  have e : (Bd d).leftQuotient [] = future d 0 :=
    alive (by simp) fun p hp => by rw [List.prefix_nil.mp hp, height_nil]; omega
  rw [Language.leftQuotient_nil] at e
  rw [e]
  ext w
  exact accepts_from d w (some 0)

/-- Every deterministic automaton for a language has at least as many states as there are
futures. -/
lemma at_least {L : Language Br} {Q : Type*} [Fintype Q] (N : DFA Br Q) (h : N.accepts = L) :
    (Set.range L.leftQuotient).ncard ≤ Fintype.card Q := by
  subst h
  rw [Language.leftQuotient_accepts, ← Nat.card_eq_fintype_card, ← Set.ncard_univ]
  refine (Set.ncard_le_ncard (Set.range_comp_subset_range _ _) (Set.toFinite _)).trans ?_
  rw [← Set.image_univ]
  exact Set.ncard_image_le Set.finite_univ

/-- x.logic.finite.brackets.solution -/
theorem solution :
    (G.language = B ∧ ¬ B.IsRegular) ∧
    ∀ d : ℕ, (Bd d).IsRegular ∧ (Set.range (Bd d).leftQuotient).ncard = d + 2 ∧
      ((M d).accepts = Bd d ∧ Fintype.card (Option (Fin (d + 1))) = d + 2) ∧
      ∀ (Q : Type) [Fintype Q] (N : DFA Br Q), N.accepts = Bd d → d + 2 ≤ Fintype.card Q :=
  ⟨⟨grammar, not_regular.2⟩, fun d => ⟨⟨_, inferInstance, M d, automaton d⟩, count d,
    ⟨automaton d, by simp⟩, fun Q _ N h => count d ▸ at_least N h⟩⟩

end Arche.Lessons.Next.N13Memory.BracketsDepth
