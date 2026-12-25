import Arche.Lessons.CertFour.PermSign.ParityReduces

set_option autoImplicit false

/-! `grp.permutations.sign`, proof A: the identity is not a product of an odd number of
transpositions, by moving a point to the left through the factors. -/

namespace Arche.Lessons.CertFour.PermSign.SignIdentity

open Equiv Equiv.Perm Shared ParityReduces

variable {X : Type*} [DecidableEq X]

/-- The four cases for a transposition `t` next to `(a x)`. -/
lemma four_cases {t : Perm X} (h : t.IsSwap) (a x : X) :
    t = swap a x ∨ (t a = a ∧ t x = x) ∨ (∃ u, u ≠ a ∧ u ≠ x ∧ t = swap x u) ∨
      ∃ u, u ≠ a ∧ u ≠ x ∧ t = swap a u := by
  obtain ⟨p, q, ne, rfl⟩ := h
  by_cases pa : p = a
  · subst pa
    by_cases qx : q = x
    · exact Or.inl (by rw [qx])
    · exact Or.inr (Or.inr (Or.inr ⟨q, ne.symm, qx, rfl⟩))
  by_cases qa : q = a
  · subst qa
    by_cases px : p = x
    · exact Or.inl (by rw [px, swap_comm])
    · exact Or.inr (Or.inr (Or.inr ⟨p, ne, px, swap_comm _ _⟩))
  by_cases px : p = x
  · subst px
    exact Or.inr (Or.inr (Or.inl ⟨q, qa, ne.symm, rfl⟩))
  by_cases qx : q = x
  · subst qx
    exact Or.inr (Or.inr (Or.inl ⟨p, pa, ne, swap_comm _ _⟩))
  · exact Or.inr (Or.inl ⟨swap_apply_of_ne_of_ne (Ne.symm pa) (Ne.symm qa),
      swap_apply_of_ne_of_ne (Ne.symm px) (Ne.symm qx)⟩)

/-- Case 3: both sides are the 3-cycle `(a u x)`. -/
lemma case_three {a x u : X} (xa : x ≠ a) (ua : u ≠ a) (ux : u ≠ x) :
    swap x u * swap a x = swap a u * swap u x := by
  ext z; simp only [Perm.mul_apply, swap_apply_def]; split_ifs <;> grind

/-- Case 4: both sides are the 3-cycle `(a x u)`. -/
lemma case_four {a x u : X} (xa : x ≠ a) (ua : u ≠ a) (ux : u ≠ x) :
    swap a u * swap a x = swap a x * swap x u := by
  ext z; simp only [Perm.mul_apply, swap_apply_def]; split_ifs <;> grind

omit [DecidableEq X] in
lemma fixes_prod {a : X} {l : List (Perm X)} (h : ∀ t ∈ l, t a = a) : l.prod a = a := by
  induction l with
  | nil => rfl
  | cons t l ih =>
    rw [List.prod_cons, Perm.mul_apply, ih fun u hu => h u (List.mem_cons_of_mem _ hu),
      h t List.mem_cons_self]

/-- The last factor that moves `a` stands at the place after `l`. Its position goes down by one until
two neighbours cancel; it cannot reach the first place, because then the product moves `a`. -/
lemma move_left (a : X) (l : List (Perm X)) : ∀ (x : X) (r : List (Perm X)), x ≠ a →
    Transpositions l → Transpositions r → (∀ t ∈ r, t a = a) →
    (l ++ swap a x :: r).prod = 1 →
    ∃ l' : List (Perm X), Transpositions l' ∧ l'.prod = 1 ∧
      l'.length + 2 = (l ++ swap a x :: r).length := by
  induction l using List.reverseRecOn with
  | nil =>
    -- the position of `a` is 1: the product sends `a` to `x`
    intro x r xa _ _ fix e
    have := congrArg (fun σ : Perm X => σ a) e
    simp only [List.nil_append, List.prod_cons, Perm.mul_apply, fixes_prod fix, swap_apply_left,
      Perm.one_apply] at this
    exact absurd this xa
  | append_singleton l t ih =>
    intro x r xa hl hr fix e
    have hl' : Transpositions l := fun s hs => hl s (by simp [hs])
    have ht : t.IsSwap := hl t (by simp)
    -- replace the two neighbours by two factors with the same product, the first containing `a`
    have replace : ∀ (y : X) (s : Perm X), y ≠ a → s.IsSwap → s a = a →
        t * swap a x = swap a y * s → ∃ l' : List (Perm X), Transpositions l' ∧ l'.prod = 1 ∧
          l'.length + 2 = (l ++ [t] ++ swap a x :: r).length := by
      intro y s ya hs sa eq
      obtain ⟨l', h1, h2, h3⟩ := ih y (s :: r) ya hl'
        (fun u hu => (List.mem_cons.mp hu).elim (fun k => k ▸ hs) (hr u))
        (fun u hu => (List.mem_cons.mp hu).elim (fun k => k ▸ sa) (fix u)) (by
          rw [← e]
          simp only [List.prod_append, List.prod_cons, List.prod_nil, mul_one, mul_assoc]
          rw [← mul_assoc t, eq, mul_assoc])
      exact ⟨l', h1, h2, by simp at h3 ⊢; omega⟩
    rcases four_cases ht a x with rfl | ⟨ta, tx⟩ | ⟨u, ua, ux, rfl⟩ | ⟨u, ua, ux, rfl⟩
    · -- case 1: the two neighbours cancel
      refine ⟨l ++ r, hl'.append hr, ?_, by simp; omega⟩
      rw [← e]
      simp only [List.prod_append, List.prod_cons, List.prod_nil, mul_one, mul_assoc,
        swap_mul_self_mul]
    · -- case 2: disjoint transpositions commute
      refine replace x t xa ht ta ?_
      have := swap_apply_apply t a x
      rw [ta, tx] at this
      rw [eq_mul_inv_iff_mul_eq.mp this]
    · exact replace u (swap u x) ua ⟨u, x, ux, rfl⟩
        (swap_apply_of_ne_of_ne ua.symm xa.symm) (case_three xa ua ux)
    · exact replace x (swap x u) xa ⟨x, u, ux.symm, rfl⟩
        (swap_apply_of_ne_of_ne xa.symm ua.symm) (case_four xa ua ux)

/-- The list is cut at the last factor that moves `a`. -/
lemma cut_at_last {a : X} (l : List (Perm X)) (hl : Transpositions l) (ex : ∃ t ∈ l, t a ≠ a) :
    ∃ (l₁ r : List (Perm X)) (x : X), x ≠ a ∧ l = l₁ ++ swap a x :: r ∧ ∀ t ∈ r, t a = a := by
  induction l with
  | nil => simp at ex
  | cons t l ih =>
    by_cases h : ∃ s ∈ l, s a ≠ a
    · obtain ⟨l₁, r, x, xa, e, k⟩ := ih (fun s hs => hl s (List.mem_cons_of_mem _ hs)) h
      exact ⟨t :: l₁, r, x, xa, by rw [e, List.cons_append], k⟩
    · push Not at h
      obtain ⟨s, hs, sa⟩ := ex
      rcases List.mem_cons.mp hs with rfl | hs
      · obtain ⟨p, q, ne, rfl⟩ := hl s List.mem_cons_self
        by_cases pa : p = a
        · subst pa; exact ⟨[], l, q, ne.symm, rfl, h⟩
        by_cases qa : q = a
        · subst qa; exact ⟨[], l, p, ne, by rw [swap_comm]; rfl, h⟩
        · exact absurd (swap_apply_of_ne_of_ne (Ne.symm pa) (Ne.symm qa)) sa
      · exact absurd (h s hs) sa

/-- Part 1 of the parity theorem, by strong induction on the odd number of factors. -/
theorem identity_not_odd : PartOne X := by
  suffices h : ∀ m : ℕ, Odd m → ∀ l : List (Perm X), l.length = m → Transpositions l →
      l.prod ≠ 1 from fun l hl e o => h l.length o l rfl hl e
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro odd l len hl e
    match l, len, hl, e with
    | [], len, _, _ => rw [List.length_nil] at len; subst len; exact absurd odd (by decide)
    | t :: l, len, hl, e =>
      -- `a` is a point of the first factor
      obtain ⟨a, b, ne, rfl⟩ := hl t List.mem_cons_self
      obtain ⟨l₁, r, x, xa, eq, fix⟩ := cut_at_last (a := a) (swap a b :: l) hl
        ⟨_, List.mem_cons_self, by rw [swap_apply_left]; exact ne.symm⟩
      rw [eq] at hl e len
      obtain ⟨l', h1, h2, h3⟩ := move_left a l₁ x r xa (fun s hs => hl s (by simp [hs]))
        (fun s hs => hl s (by simp [hs])) fix e
      have small : l'.length + 2 = m := h3.trans len
      exact ih l'.length (by omega) (by rw [Nat.odd_iff] at odd ⊢; omega) l' rfl h1 h2

/-- Source: grp.permutations.sign.proof-identity-is-not-an-odd-product. The parity theorem. -/
theorem parityByRewriting (n : ℕ) : Parity (Fin n) := parity_of_two (two_of_one identity_not_odd)

end Arche.Lessons.CertFour.PermSign.SignIdentity
