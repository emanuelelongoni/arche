import Mathlib

namespace Arche.Lessons.Astra.ClaimsChoice1.Tournaments

open Multiset

universe u
variable {A : Type u}

/-- One decision for each unordered subset of the indicated size, represented
by a multiset with no repetitions. -/
abbrev Picks (A : Type u) (n : ℕ) :=
  ∀ s : Multiset A, s.Nodup → s.card = n → {x // x ∈ s}

structure Tour (A : Type u) where
  v : A → A → ℕ
  diag : ∀ x, v x x = 0
  pair : ∀ x y, x ≠ y → v x y + v y x = 1

def score (T : Tour A) (s : Multiset A) (x : A) := (s.map (T.v x)).sum

private lemma outside (T : Tour A) (x : A) (s : Multiset A) (hx : x ∉ s) :
    score T s x + (s.map (fun y => T.v y x)).sum = s.card := by
  induction s using Multiset.induction_on with
  | empty => rfl
  | cons y s ih =>
    rw [mem_cons, not_or] at hx
    specialize ih hx.2
    unfold score at *
    rw [map_cons, map_cons, sum_cons, sum_cons, add_add_add_comm, T.pair x y hx.1, ih,
      card_cons, Nat.add_comm]

private lemma total (T : Tour A) (s : Multiset A) (hs : s.Nodup) :
    2*(s.map (score T s)).sum + s.card = s.card^2 := by
  induction s using Multiset.induction_on with
  | empty => rfl
  | cons x s ih =>
    rw [nodup_cons] at hs
    specialize ih hs.2
    have eq : score T (x ::ₘ s) = fun y => T.v y x + score T s y := by
      funext y
      rw [score, map_cons, sum_cons]; rfl
    rw [eq, map_cons, sum_cons, T.diag, zero_add, sum_map_add,
      ← add_assoc (score T s x), outside T x s hs.1, card_cons]
    calc
      _ = 2*(s.map (score T s)).sum + s.card + 2*s.card + 1 := by ring
      _ = _ := by rw [ih]; ring

private lemma lower (f : A → ℕ) (m : ℕ) (s : Multiset A) (hs : ∀ x ∈ s, m ≤ f x) :
    m * s.card ≤ (s.map f).sum := by
  induction s using Multiset.induction_on with
  | empty => rw [card_zero, Nat.mul_zero]; exact Nat.zero_le _
  | cons x s ih =>
    rw [card_cons, Nat.mul_succ, Nat.add_comm, map_cons, sum_cons]
    exact Nat.add_le_add (hs x (mem_cons_self ..)) (ih fun y hy => hs y (mem_cons_of_mem hy))

private lemma upper (f : A → ℕ) (m : ℕ) (s : Multiset A) (hs : ∀ x ∈ s, f x ≤ m) :
    (s.map f).sum ≤ m * s.card := by
  induction s using Multiset.induction_on with
  | empty => rw [card_zero, Nat.mul_zero, map_zero, sum_zero]
  | cons x s ih =>
    rw [card_cons, Nat.mul_succ, Nat.add_comm, map_cons, sum_cons]
    exact Nat.add_le_add (hs x (mem_cons_self ..)) (ih fun y hy => hs y (mem_cons_of_mem hy))

private lemma splitCard (f : A → ℕ) (m : ℕ) (s : Multiset A) :
    (s.filter fun x => m ≤ f x).card + (s.filter fun x => ¬ m ≤ f x).card = s.card := by
  induction s using Multiset.induction_on with
  | empty => rfl
  | cons x s ih =>
    rcases (Decidable.em (m ≤ f x)).symm with h|h
    · rw [filter_cons_of_neg (p := fun a => m ≤ f a) s h, filter_cons_of_pos (p := fun a => ¬ m ≤ f a) s h,
        card_cons, card_cons, ← Nat.add_assoc, ih]
    · rw [filter_cons_of_pos (p := fun a => m ≤ f a) s h, filter_cons_of_neg (p := fun a => ¬ m ≤ f a) s (fun ne => ne h),
        card_cons, card_cons, Nat.add_right_comm, ih]

private lemma singleton (s : Multiset A) (hs : s.card = 1) : ∃! x, x ∈ s ∧ True := by
  obtain ⟨a,rfl⟩ := card_eq_one.mp hs
  exact ⟨a, ⟨mem_singleton.mpr rfl, trivial⟩, fun x h => mem_singleton.mp h.1⟩

private def sole (s : Multiset A) (hs : s.card = 1) : {x // x ∈ s} :=
  ⟨s.choose (fun _ => True) (singleton s hs), s.choose_mem _ (singleton s hs)⟩

private def half (T : Tour A) (s : Multiset A) (m : ℕ) :=
  s.filter fun x => m ≤ score T s x

private def rest (T : Tour A) (s : Multiset A) (m : ℕ) :=
  s.filter fun x => ¬m ≤ score T s x

private lemma proper (T : Tour A) {s : Multiset A} (hs : s.Nodup) (hc : s.card = 4) :
    (half T s 2).card = 1 ∨ (half T s 2).card = 2 ∨ (rest T s 2).card = 1 := by
  have h := total T s hs
  rw [hc] at h
  have l : (half T s 2).card ≠ 4 := by
    intro e
    have he : half T s 2 = s := eq_of_le_of_card_le (filter_le ..) (le_of_eq (hc.trans e.symm))
    have hu := lower _ _ _ (filter_eq_self.mp he)
    rw [hc] at hu
    exact (by decide : ¬ 2*(2*4)+4 ≤ (4:ℕ)^2)
      ((Nat.add_le_add_right (Nat.mul_le_mul_left 2 hu) 4).trans_eq h)
  have r : (rest T s 2).card ≠ 4 := by
    intro e
    have he : rest T s 2 = s := eq_of_le_of_card_le (filter_le ..) (le_of_eq (hc.trans e.symm))
    have hu := upper (score T s) 1 s fun x hx => Nat.le_of_lt_succ
      (Nat.lt_of_not_ge (filter_eq_self.mp he x hx))
    rw [hc] at hu
    exact (by decide : ¬ (4:ℕ)^2 ≤ 2*(1*4)+4)
      (h.symm.trans_le (Nat.add_le_add_right (Nat.mul_le_mul_left 2 hu) 4))
  have c : (half T s 2).card + (rest T s 2).card = 4 := (splitCard _ _ _).trans hc
  have cases : ∀ i j : Fin 5, i.val + j.val = 4 → i.val ≠ 4 → j.val ≠ 4 →
      i.val = 1 ∨ i.val = 2 ∨ j.val = 1 := by decide
  exact cases ⟨_, Nat.lt_succ_of_le ((Nat.le_add_right _ _).trans_eq c)⟩
    ⟨_, Nat.lt_succ_of_le ((Nat.le_add_left _ _).trans_eq c)⟩ c l r

#print axioms proper
#print axioms sole

def promote (T : Tour A) (c : Picks A 2) : Picks A 4 := by
  intro s hs hc
  let h := half T s 2
  let r := rest T s 2
  have hl : h ≤ s := filter_le ..
  have hr : r ≤ s := filter_le ..
  if e : h.card = 1 then
    exact ⟨(sole h e).1, mem_of_le hl (sole h e).2⟩
  else if d : h.card = 2 then
    let w := c h (nodup_of_le hl hs) d
    exact ⟨w.1, mem_of_le hl w.2⟩
  else
    have g := ((proper T hs hc).resolve_left e).resolve_left d
    exact ⟨(sole r g).1, mem_of_le hr (sole r g).2⟩

private lemma two {x y : A} (h : x ≠ y) : (x ::ₘ ({y} : Multiset A)).Nodup :=
  nodup_cons.mpr ⟨fun ne => h (mem_singleton.mp ne), nodup_singleton _⟩

private def point [DecidableEq A] (c : Picks A 2) (x y : A) : ℕ :=
  if h : x = y then 0 else if (c (x ::ₘ {y}) (two h) rfl).1 = x then 1 else 0

def tournament [DecidableEq A] (c : Picks A 2) : Tour A where
  v := point c
  diag x := dite_eq_left rfl
  pair x y h := by
    rw [point, point, dite_eq_right h, dite_eq_right h.symm]
    have swap : x ::ₘ ({y} : Multiset A) = y ::ₘ {x} := cons_swap x y 0
    have e : (c (x ::ₘ {y}) (two h) rfl).1 = (c (y ::ₘ {x}) (two h.symm) rfl).1 := by
      have aux (s t : Multiset A) (eq : s = t) (hs : s.Nodup) (ht : t.Nodup)
          (ms : s.card = 2) (mt : t.card = 2) : (c s hs ms).1 = (c t ht mt).1 := by
        cases eq; rfl
      exact aux _ _ swap _ _ _ _
    rw [← e]
    rcases mem_cons.mp (c (x ::ₘ {y}) (two h) rfl).2 with h₁|h₂
    · rw [h₁, ite_eq_left rfl, ite_eq_right h]
    · rw [mem_singleton.mp h₂, ite_eq_right h.symm, ite_eq_left rfl]

/-- Decidable excluded middle supplies equality tests only. -/
theorem four_from_two (em : ∀ p : Prop, Decidable p) (c : Picks A 2) : Nonempty (Picks A 4) := by
  let : DecidableEq A := fun x y => em (x = y)
  exact ⟨promote (tournament c) c⟩

#print axioms four_from_two
