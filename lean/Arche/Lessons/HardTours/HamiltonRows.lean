import Arche.Lessons.HardTours.Shared

/-!
# Rows that can be crossed in two directions

The graph `D` of `logic.complexity.hamilton-cycle.proof` for finitely many variables and clauses,
and Steps 2, 3 and 4 of the proof: the clauses can be made true if and only if `D` has a Hamilton
cycle. That a machine writes this graph is shown in `HamiltonDirected`.
-/

namespace Arche.Lessons.HardTours.HamiltonRows

open Function Shared

/-! ### Detours -/

section Detours
variable {A C : Type}

/-- Step 2, the detours. In a cyclic order of `A` the step from `ex c` to the next element is
replaced by the way over `c`. -/
theorem insert_round {f : A → A} (hf : Round f) {ex : C → A} (hex : Injective ex)
    {r : A ⊕ C → A ⊕ C → Prop} (h : ∀ a, r (.inl a) (.inl (f a)))
    (h₁ : ∀ c, r (.inl (ex c)) (.inr c)) (h₂ : ∀ c, r (.inr c) (.inl (f (ex c)))) :
    ∃ g : A ⊕ C → A ⊕ C, Round g ∧ ∀ x, r x (g x) := by
  classical
  let g : A ⊕ C → A ⊕ C := Sum.elim
    (fun a => if h : ∃ c, ex c = a then .inr h.choose else .inl (f a)) fun c => .inl (f (ex c))
  have g₁ (c : C) : g (.inl (ex c)) = .inr c := by
    have hc : ∃ d, ex d = ex c := ⟨c, rfl⟩
    simp only [g, Sum.elim_inl, hc, dite_true]
    rw [hex hc.choose_spec]
  have g₀ (a : A) (ha : ¬ ∃ c, ex c = a) : g (.inl a) = .inl (f a) := by simp [g, ha]
  have one (a : A) : Reach g (.inl a) (.inl (f a)) := by
    by_cases ha : ∃ c, ex c = a
    · obtain ⟨c, rfl⟩ := ha
      exact Relation.ReflTransGen.tail (b := .inr c) (.single (g₁ c)) rfl
    · exact .single (g₀ a ha)
  have base (a b : A) : Reach g (.inl a) (.inl b) := by
    induction hf a b with
    | refl => exact .refl
    | tail _ e ih => exact ih.trans (e ▸ one _)
  have start (x : A ⊕ C) (b : A) : Reach g x (.inl b) := by
    rcases x with a | c
    exacts [base a b, .head rfl (base _ b)]
  refine ⟨g, fun x y => ?_, fun x => ?_⟩
  · rcases y with b | c
    exacts [start x b, (start x (ex c)).tail (g₁ c)]
  · rcases x with a | c
    · by_cases ha : ∃ c, ex c = a
      · obtain ⟨c, rfl⟩ := ha
        rw [g₁]; exact h₁ c
      · rw [g₀ a ha]; exact h a
    · exact h₂ c

/-- Step 4, the detours are left out. -/
theorem remove_round {g : A ⊕ C → A ⊕ C} (hg : Round g) (hC : ∀ c, ∃ a, g (.inr c) = .inl a) :
    ∃ f : A → A, Round f ∧ ∀ a, g (.inl a) = .inl (f a) ∨
      ∃ c, g (.inl a) = .inr c ∧ g (.inr c) = .inl (f a) := by
  choose out hout using hC
  let π : A ⊕ C → A := Sum.elim id out
  refine ⟨fun a => π (g (.inl a)), fun a b => ?_, fun a => ?_⟩
  · have key (x y) (h : Reach g x y) : Reach (fun a => π (g (.inl a))) (π x) (π y) := by
      induction h with
      | refl => exact .refl
      | @tail y _ _ e ih =>
        subst e
        rcases y with a | c
        · exact ih.tail rfl
        · rw [hout]; exact ih
    exact key _ _ (hg (.inl a) (.inl b))
  · cases h : g (.inl a) with
    | inl b => exact .inl (by simp only [h]; rfl)
    | inr c => exact .inr ⟨c, rfl, by simp only [h]; exact hout c⟩

end Detours

section Abstract
variable {X : Type} {g : X → X} {R : X → X → Prop}

/-- Step 3. A cycle that comes from `a` to `c` goes on to `b`. The places are, in this order or in
the reverse one, `q, p, a, b, o`. -/
theorem detour (inj : Injective g) (surj : Surjective g) (nb : ∀ x, g (g x) ≠ x)
    (hR : ∀ x, R x (g x)) {a b c o p q : X} (ha : g a = c)
    (into_b : ∀ x, R x b → x = a ∨ x = c ∨ x = o) (from_b : ∀ y, R b y → y = a ∨ y = c ∨ y = o)
    (into_p : ∀ x, R x p → x = q ∨ x = a) (from_p : ∀ y, R p y → y = q ∨ y = a)
    (hab : a ≠ b) (hcb : c ≠ b) (hcp : c ≠ p) (hpb : p ≠ b) : g c = b := by
  by_contra h
  -- the cycle comes to `b` from `o`
  have h₁ : g o = b := by
    obtain ⟨x, hx⟩ := surj b
    rcases into_b x (hx ▸ hR x) with rfl | rfl | rfl
    exacts [absurd (ha.symm.trans hx) hcb, absurd hx h, hx]
  -- it goes on to `a`
  have h₂ : g b = a := by
    rcases from_b _ (hR b) with e | e | e
    exacts [e, absurd (inj (ha.trans e.symm)) hab, absurd (h₁ ▸ e : g (g o) = o) (nb o)]
  -- so it comes to `p` from `q` and returns to `q`
  have h₃ : g p = q := (from_p _ (hR p)).resolve_right fun e => hpb (inj (e.trans h₂.symm))
  obtain ⟨x, hx⟩ := surj p
  rcases into_p x (hx ▸ hR x) with rfl | rfl
  exacts [nb x (by rw [hx, h₃]), hcp (ha.symm.trans hx)]

/-- Step 4. A cycle that comes from `s` to the end `q 0` of a row crosses the row. -/
theorem crossing (inj : Injective g) (surj : Surjective g) (nb : ∀ x, g (g x) ≠ x)
    (hR : ∀ x, R x (g x)) {N : ℕ} (hN : 2 ≤ N) {q : ℕ → X} {s : X} (hs : g s = q 0)
    (hsq : s ≠ q 1) (near : ∀ t, 1 ≤ t → t < N → ∀ x, R x (q t) ∨ R (q t) x →
      x = q (t - 1) ∨ x = q (t + 1)) (t : ℕ) (ht : t < N) : g (q t) = q (t + 1) := by
  induction t with
  | zero =>
    obtain ⟨x, hx⟩ := surj (q 1)
    rcases near 1 le_rfl (by omega) x (.inl (hx ▸ hR x)) with rfl | rfl
    · exact hx
    · rcases near 1 le_rfl (by omega) _ (.inr (hR (q 1))) with e | e
      · exact absurd (inj (hs.trans e.symm)) hsq
      · exact absurd (by rw [hx, e]) (nb (q (1 + 1)))
  | succ t ih =>
    refine (near (t + 1) (by omega) ht _ (.inr (hR _))).resolve_left fun e => ?_
    rw [Nat.add_sub_cancel] at e
    exact nb (q t) (by rw [ih (by omega), e])

end Abstract

/-! ### The graph -/

section Graph
variable {n m : ℕ}

/-- The vertices except the clauses: for each variable `s i` and the row `i`. -/
abbrev Base (n m : ℕ) := Fin n ⊕ Fin n × Fin (3 * m + 3)

/-- All vertices. The clauses are counted from `0`. -/
abbrev Vtx (n m : ℕ) := Base n m ⊕ Fin m

/-- The arcs (iii) and (iv). -/
def BaseArc : Base n m → Base n m → Prop
  | .inr (i, p), .inr (i', q) => i' = i ∧ (q.val = p.val + 1 ∨ p.val = q.val + 1)
  | .inl i, .inr (i', p) => i' = i ∧ (p.val = 0 ∨ p.val = 3 * m + 2)
  | .inr (i, p), .inl i' => i'.val = (i.val + 1) % n ∧ (p.val = 0 ∨ p.val = 3 * m + 2)
  | .inl _, .inl _ => False

variable (pos neg : Fin n → Fin m → Prop)

/-- All arcs, with (v) and (vi). The clause `j`, counted from `0`, is linked with the places
`3 * j + 2` and `3 * j + 3`. -/
def Arc : Vtx n m → Vtx n m → Prop
  | .inl a, .inl b => BaseArc a b
  | .inl (.inr (i, p)), .inr j =>
    (pos i j ∧ p.val = 3 * j.val + 2) ∨ (neg i j ∧ p.val = 3 * j.val + 3)
  | .inr j, .inl (.inr (i, p)) =>
    (pos i j ∧ p.val = 3 * j.val + 3) ∨ (neg i j ∧ p.val = 3 * j.val + 2)
  | _, _ => False

lemma arc_irrefl (x : Vtx n m) : ¬ Arc pos neg x x := by
  rcases x with (i | ⟨i, p⟩) | j <;> simp [Arc, BaseArc]

/-- The place that is visited after `t` steps if the row is crossed upwards (`true`) or
downwards. -/
def place (m : ℕ) (b : Bool) (t : ℕ) : Fin (3 * m + 3) :=
  if b then ⟨min t (3 * m + 2), by omega⟩ else ⟨3 * m + 2 - t, by omega⟩

lemma place_true (t : ℕ) : (place m true t).val = min t (3 * m + 2) := rfl
lemma place_false (t : ℕ) : (place m false t).val = 3 * m + 2 - t := rfl

variable {pos neg}

/-- Step 2. If all clauses can be made true, there is a Hamilton cycle. -/
theorem cycle_of_values (τ : Fin n → Bool)
    (h : ∀ j, ∃ i, (pos i j ∧ τ i = true) ∨ (neg i j ∧ τ i = false)) :
    ∃ g : Vtx n m → Vtx n m, Round g ∧ ∀ x, Arc pos neg x (g x) := by
  let next (i : Fin n) : Fin n := ⟨(i.val + 1) % n, Nat.mod_lt _ (by have := i.2; omega)⟩
  -- the number of steps after which a place is reached
  let time (b : Bool) (p : Fin (3 * m + 3)) : ℕ := if b then p.val else 3 * m + 2 - p.val
  have ptime (b p) : place m b (time b p) = p := by
    apply Fin.ext; have := p.2
    cases b
    · rw [place_false]; simp only [time, Bool.false_eq_true, ite_false]; omega
    · rw [place_true]; simp only [time, ite_true]; omega
  have timep (b t) (ht : t ≤ 3 * m + 2) : time b (place m b t) = t := by
    cases b <;> simp only [time, place_false, place_true, Bool.false_eq_true, ite_false, ite_true] <;>
      omega
  let f : Base n m → Base n m := Sum.elim (fun i => .inr (i, place m (τ i) 0)) fun q =>
    if time (τ q.1) q.2 = 3 * m + 2 then .inl (next q.1)
    else .inr (q.1, place m (τ q.1) (time (τ q.1) q.2 + 1))
  have f₁ (i t) (ht : t < 3 * m + 2) :
      f (.inr (i, place m (τ i) t)) = .inr (i, place m (τ i) (t + 1)) := by
    simp only [f, Sum.elim_inr, timep _ _ ht.le, ht.ne, ite_false]
  have f₂ (i) : f (.inr (i, place m (τ i) (3 * m + 2))) = .inl (next i) := by
    simp only [f, Sum.elim_inr, timep _ _ le_rfl, ite_true]
  -- the walk through the rows
  have down (i) (t) (ht : t ≤ 3 * m + 2) : Reach f (.inl i) (.inr (i, place m (τ i) t)) := by
    induction t with
    | zero => exact .single rfl
    | succ t ih => exact (ih (by omega)).tail (f₁ i t (by omega))
  have rest (i) (d t) (e : t + d = 3 * m + 2) :
      Reach f (.inr (i, place m (τ i) t)) (.inl (next i)) := by
    induction d generalizing t with
    | zero => obtain rfl : t = 3 * m + 2 := by omega
              exact .single (f₂ i)
    | succ d ih => exact .head (f₁ i t (by omega)) (ih (t + 1) (by omega))
  have le_time (b p) : time b p ≤ 3 * m + 2 := by
    have := p.2; cases b <;> simp only [time, Bool.false_eq_true, ite_false, ite_true] <;> omega
  have vars (i i' : Fin n) : Reach f (.inl i) (.inl i') := by
    have hi := i.2
    have run (d : ℕ) : Reach f (.inl i) (.inl ⟨(i.val + d) % n, Nat.mod_lt _ (by omega)⟩) := by
      induction d with
      | zero => simp only [Nat.add_zero, Nat.mod_eq_of_lt hi]; exact .refl
      | succ d ih =>
        refine ih.trans (((down _ 0 (by omega)).trans (rest _ (3 * m + 2) 0 (by omega))).trans ?_)
        simp only [next, Nat.mod_add_mod, Nat.add_assoc]; exact .refl
    have := run (i'.val + (n - i.val))
    rwa [show (⟨(i.val + (i'.val + (n - i.val))) % n, _⟩ : Fin n) = i' from Fin.ext (by
      dsimp only
      rw [show i.val + (i'.val + (n - i.val)) = i'.val + n by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt i'.2])] at this
  have start (x : Base n m) (i' : Fin n) : Reach f x (.inl i') := by
    rcases x with i | ⟨i, p⟩
    · exact vars i i'
    · have := rest i (3 * m + 2 - time (τ i) p) (time (τ i) p) (by have := le_time (τ i) p; omega)
      rw [ptime] at this
      exact this.trans (vars _ _)
  have hf : Round f := by
    intro x y
    rcases y with i | ⟨i, p⟩
    · exact start x i
    · have := (start x i).trans (down i _ (le_time (τ i) p))
      rwa [ptime] at this
  have hbase (a : Base n m) : BaseArc a (f a) := by
    rcases a with i | ⟨i, p⟩
    · refine ⟨rfl, ?_⟩
      cases τ i <;> simp [place]
    · obtain ⟨t, ht, rfl⟩ : ∃ t, t ≤ 3 * m + 2 ∧ p = place m (τ i) t :=
        ⟨_, le_time (τ i) p, (ptime _ _).symm⟩
      rcases ht.lt_or_eq with ht | rfl
      · rw [f₁ i t ht]
        refine ⟨rfl, ?_⟩
        cases τ i <;> simp only [place_false, place_true] <;> omega
      · rw [f₂ i]
        refine ⟨rfl, ?_⟩
        cases τ i <;> simp only [place_false, place_true] <;> omega
  -- the detours
  choose lit hlit using h
  let ex (j : Fin m) : Base n m := .inr (lit j, place m (τ (lit j))
    (if τ (lit j) then 3 * j.val + 2 else 3 * m + 2 - (3 * j.val + 3)))
  have hex : Injective ex := by
    intro j j' e
    simp only [ex, Sum.inr.injEq, Prod.mk.injEq] at e
    obtain ⟨e₁, e₂⟩ := e
    rw [← e₁] at e₂
    have e₃ := congrArg Fin.val e₂
    have := j.2
    have := j'.2
    apply Fin.ext
    cases h : τ (lit j) <;> rw [h] at e₃ <;>
      simp only [place_false, place_true, Bool.false_eq_true, ite_false, ite_true] at e₃ <;> omega
  refine insert_round hf hex hbase (fun j => ?_) fun j => ?_
  · have := j.2
    rcases hlit j with ⟨hp, hτ⟩ | ⟨hp, hτ⟩
    · refine .inl ⟨hp, ?_⟩
      rw [hτ, place_true]; simp only [ite_true]; omega
    · refine .inr ⟨hp, ?_⟩
      rw [hτ, place_false]; simp only [Bool.false_eq_true, ite_false]; omega
  · have := j.2
    simp only [ex]
    rcases hlit j with ⟨hp, hτ⟩ | ⟨hp, hτ⟩
    · rw [f₁ _ _ (by simp only [hτ, ite_true]; omega)]
      refine .inl ⟨hp, ?_⟩
      rw [hτ, place_true]; simp only [ite_true]; omega
    · rw [f₁ _ _ (by simp only [hτ, Bool.false_eq_true, ite_false]; omega)]
      refine .inr ⟨hp, ?_⟩
      rw [hτ, place_false]; simp only [Bool.false_eq_true, ite_false]; omega

/-- Steps 3 and 4. If there is a Hamilton cycle, all clauses can be made true. -/
theorem values_of_cycle {g : Vtx n m → Vtx n m} (hg : Round g) (hR : ∀ x, Arc pos neg x (g x)) :
    ∃ τ : Fin n → Bool, ∀ j, ∃ i, (pos i j ∧ τ i = true) ∨ (neg i j ∧ τ i = false) := by
  -- Step 3
  have nb (i₀ : Fin n) (x) : g (g x) ≠ x := fun e => by
    have h₀ := hg.back e (.inl (.inr (i₀, ⟨0, by omega⟩)))
    have h₁ := hg.back e (.inl (.inr (i₀, ⟨1, by omega⟩)))
    have h₂ := hg.back e (.inl (.inr (i₀, ⟨2, by omega⟩)))
    rcases h₀ with h₀ | h₀ <;> rcases h₁ with h₁ | h₁ <;> rcases h₂ with h₂ | h₂ <;>
      first
        | (have := h₀.trans h₁.symm; simp at this)
        | (have := h₀.trans h₂.symm; simp at this)
        | (have := h₁.trans h₂.symm; simp at this)
  have returns (j : Fin m) (i : Fin n) (p : Fin (3 * m + 3))
      (h : g (.inl (.inr (i, p))) = .inr j) :
      (pos i j ∧ p.val = 3 * j.val + 2 ∧
        g (.inr j) = .inl (.inr (i, ⟨3 * j.val + 3, by omega⟩))) ∨
      (neg i j ∧ p.val = 3 * j.val + 3 ∧
        g (.inr j) = .inl (.inr (i, ⟨3 * j.val + 2, by omega⟩))) := by
    have hj := j.2
    have key (b o p' q) := detour (b := b) (o := o) (p := p') (q := q) hg.injective hg.surjective
      (nb i) hR h
    have ha := hR (.inl (.inr (i, p)))
    rw [h] at ha
    rcases ha with ⟨hp, e⟩ | ⟨hp, e⟩
    · refine .inl ⟨hp, e, key _ (.inl (.inr (i, ⟨3 * j.val + 4, by omega⟩)))
        (.inl (.inr (i, ⟨3 * j.val + 1, by omega⟩))) (.inl (.inr (i, ⟨3 * j.val, by omega⟩))) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_⟩
      all_goals first
        | (rintro ((i' | ⟨i', p'⟩) | j') hx <;>
            simp only [Arc, BaseArc, Sum.inl.injEq, Sum.inr.injEq, Prod.mk.injEq, Fin.ext_iff,
              reduceCtorEq, or_false, false_or] at hx ⊢ <;> omega)
        | (simp only [ne_eq, Sum.inl.injEq, Sum.inr.injEq, Prod.mk.injEq, Fin.ext_iff]; omega)
    · refine .inr ⟨hp, e, key _ (.inl (.inr (i, ⟨3 * j.val + 1, by omega⟩)))
        (.inl (.inr (i, ⟨3 * j.val + 4, by omega⟩))) (.inl (.inr (i, ⟨3 * j.val + 5, by omega⟩))) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_⟩
      all_goals first
        | (rintro ((i' | ⟨i', p'⟩) | j') hx <;>
            simp only [Arc, BaseArc, Sum.inl.injEq, Sum.inr.injEq, Prod.mk.injEq, Fin.ext_iff,
              reduceCtorEq, or_false, false_or] at hx ⊢ <;> omega)
        | (simp only [ne_eq, Sum.inl.injEq, Sum.inr.injEq, Prod.mk.injEq, Fin.ext_iff]; omega)
  -- Step 4: leave out the clauses
  obtain ⟨f, hf, hfg⟩ := remove_round hg fun j => by
    have := hR (.inr j)
    cases h : g (.inr j) with
    | inl a => exact ⟨a, rfl⟩
    | inr j' => rw [h] at this; exact this.elim
  have hB (a : Base n m) : BaseArc a (f a) := by
    rcases hfg a with h | ⟨j, h, h'⟩
    · have := hR (.inl a); rw [h] at this; exact this
    · rcases a with i | ⟨i, p⟩
      · have := hR (.inl (.inl i)); rw [h] at this; exact this.elim
      · rcases returns j i p h with ⟨-, e, e'⟩ | ⟨-, e, e'⟩ <;>
          (rw [e', Sum.inl.injEq] at h'; rw [← h']; refine ⟨rfl, ?_⟩; dsimp only; omega)
  have nb' (i₀ : Fin n) (x) : f (f x) ≠ x := fun e => by
    have h₀ := hf.back e (.inr (i₀, ⟨0, by omega⟩))
    have h₁ := hf.back e (.inr (i₀, ⟨1, by omega⟩))
    have h₂ := hf.back e (.inr (i₀, ⟨2, by omega⟩))
    rcases h₀ with h₀ | h₀ <;> rcases h₁ with h₁ | h₁ <;> rcases h₂ with h₂ | h₂ <;>
      first
        | (have := h₀.trans h₁.symm; simp at this)
        | (have := h₀.trans h₂.symm; simp at this)
        | (have := h₁.trans h₂.symm; simp at this)
  let τ (i : Fin n) : Bool := decide (f (.inl i) = .inr (i, place m true 0))
  -- each row is crossed in the direction given by the truth value
  have cross (i : Fin n) (t : ℕ) (ht : t < 3 * m + 2) :
      f (.inr (i, place m (τ i) t)) = .inr (i, place m (τ i) (t + 1)) := by
    refine crossing (q := fun t => .inr (i, place m (τ i) t)) (s := .inl i) (N := 3 * m + 2)
      hf.injective hf.surjective (nb' i) hB (by omega) ?_ (by simp) ?_ t ht
    · by_cases h : f (.inl i) = .inr (i, place m true 0)
      · have : τ i = true := decide_eq_true h
        rw [this, h]
      · have : τ i = false := decide_eq_false h
        rw [this]
        have hi := hB (.inl i)
        cases e : f (.inl i) with
        | inl i' => rw [e] at hi; exact hi.elim
        | inr q =>
          obtain ⟨i', p⟩ := q
          rw [e] at hi h
          obtain ⟨rfl, hp⟩ := hi
          have : p.val ≠ 0 := fun h₀ => h (by
            rw [show p = place m true 0 from Fin.ext (by rw [h₀, place_true]; omega)])
          rw [show p = place m false 0 from Fin.ext (by rw [place_false]; omega)]
    · intro t h₁ h₂ x hx
      have aux (b : Bool) : ∀ x, BaseArc x (.inr (i, place m b t)) ∨
          BaseArc (.inr (i, place m b t)) x →
          x = .inr (i, place m b (t - 1)) ∨ x = .inr (i, place m b (t + 1)) := by
        rintro (i' | ⟨i', p⟩) hx <;> cases b <;>
          simp only [BaseArc, Sum.inr.injEq, Prod.mk.injEq, Fin.ext_iff, place_true, place_false,
            reduceCtorEq, or_false] at hx ⊢ <;> omega
      exact aux _ x hx
  refine ⟨τ, fun j => ?_⟩
  -- the clause `j` is visited from some row
  obtain ⟨x, hx⟩ := hg.surjective (.inr j)
  have hj := j.2
  have hxj := hR x
  rw [hx] at hxj
  rcases x with (i | ⟨i, p⟩) | j'
  · exact hxj.elim
  · have hfp : g (.inr j) = .inl (f (.inr (i, p))) := by
      rcases hfg (.inr (i, p)) with h | ⟨j', h, h'⟩
      · rw [hx] at h; simp at h
      · rw [hx, Sum.inr.injEq] at h; subst h; exact h'
    refine ⟨i, ?_⟩
    rcases returns j i p hx with ⟨hp, e, e'⟩ | ⟨hp, e, e'⟩
    · refine .inl ⟨hp, ?_⟩
      rw [hfp, Sum.inl.injEq] at e'
      by_contra hτ
      rw [Bool.not_eq_true] at hτ
      have := cross i (3 * m + 2 - (3 * j.val + 3)) (by omega)
      rw [hτ] at this
      refine nb' i (.inr (i, p)) ?_
      rw [e', show (⟨3 * j.val + 3, by omega⟩ : Fin (3 * m + 3)) =
        place m false (3 * m + 2 - (3 * j.val + 3)) from Fin.ext (by rw [place_false]; dsimp only; omega),
        this]
      congr 2
      exact Fin.ext (by rw [place_false]; omega)
    · refine .inr ⟨hp, ?_⟩
      rw [hfp, Sum.inl.injEq] at e'
      by_contra hτ
      rw [Bool.not_eq_false] at hτ
      have := cross i (3 * j.val + 2) (by omega)
      rw [hτ] at this
      refine nb' i (.inr (i, p)) ?_
      rw [e', show (⟨3 * j.val + 2, by omega⟩ : Fin (3 * m + 3)) =
        place m true (3 * j.val + 2) from Fin.ext (by rw [place_true]; dsimp only; omega), this]
      congr 2
      exact Fin.ext (by rw [place_true]; omega)
  · exact hxj.elim

/-- Steps 2 to 4. The clauses can be made true if and only if there is a Hamilton cycle. -/
theorem equivalence (hn : 0 < n) : HamCycle (Arc pos neg) ↔
    ∃ τ : Fin n → Bool, ∀ j, ∃ i, (pos i j ∧ τ i = true) ∨ (neg i j ∧ τ i = false) := by
  have : Nonempty (Vtx n m) := ⟨.inl (.inl ⟨0, hn⟩)⟩
  rw [hamCycle_iff]
  exact ⟨fun ⟨_, hg, h⟩ => values_of_cycle hg h, fun ⟨τ, h⟩ => cycle_of_values τ h⟩

end Graph

end Arche.Lessons.HardTours.HamiltonRows
