import Arche.Lessons.Complexity.Shared

/-!
# Clauses with two literals

`kSatLang 2` is TauCeti's language of codes of satisfiable formulas whose clauses have at most two
different literals. The implication graph decides it, and a machine finds the ways in this graph:
it passes over the clauses as often as there are literals.
-/

namespace Arche.Lessons.Complexity.TwoSat

open Function Polynomial Relation TauCeti.Computability TauCeti.Propositional
open Loops (Word)

/-! ### The graph -/

/-- The opposite literal. -/
def neg (a : Lit) : Lit := (a.1, !a.2)
@[simp] lemma neg_neg (a : Lit) : neg (neg a) = a := by simp [neg]

/-- The literal `a` is true. -/
def holds (τ : ℕ → Bool) (a : Lit) : Prop := τ a.1 = a.2
@[simp] lemma holds_neg (τ : ℕ → Bool) (a : Lit) : holds τ (neg a) ↔ ¬ holds τ a := by
  unfold holds neg
  dsimp only
  cases τ a.1 <;> cases a.2 <;> decide

variable (P : List (Lit × Lit))

/-- The arrows: for each clause `a ∨ b` one from `¬a` to `b` and one from `¬b` to `a`. -/
def Arrow (a b : Lit) : Prop := (neg a, b) ∈ P ∨ (b, neg a) ∈ P

/-- There is a way from `a` to `b`. -/
abbrev Way : Lit → Lit → Prop := ReflTransGen (Arrow P)

variable {P}

/-- Step 1. A way from `a` to `b` gives a way from `¬b` to `¬a`. -/
lemma Way.reverse {a b : Lit} (h : Way P a b) : Way P (neg b) (neg a) := by
  induction h with
  | refl => exact .refl
  | tail _ e ih => exact .head (by simp only [Arrow, neg_neg] at e ⊢; exact e.symm) ih

/-- Step 1. In a solution all literals that can be reached from a true one are true. -/
lemma Way.holds {τ : ℕ → Bool} (h : ∀ p ∈ P, holds τ p.1 ∨ holds τ p.2) {a b : Lit}
    (w : Way P a b) (ha : TwoSat.holds τ a) : TwoSat.holds τ b := by
  induction w with
  | refl => exact ha
  | tail _ e ih =>
    rcases e with e | e
    · exact (h _ e).resolve_left (by simp [ih])
    · exact (h _ e).resolve_right (by simp [ih])

/-- The literals made true so far: without contradiction, and closed under the ways. -/
def Good (P : List (Lit × Lit)) (S : Lit → Prop) : Prop :=
  (∀ a, S a → ¬ S (neg a)) ∧ ∀ a b, S a → Way P a b → S b

/-- Step 2. Make `a` and all literals that can be reached from it true. -/
lemma Good.extend {S : Lit → Prop} (hs : Good P S) {a : Lit} (fresh : ¬ S (neg a))
    (safe : ¬ Way P a (neg a)) : Good P fun b => S b ∨ Way P a b := by
  constructor
  · intro b hb hc
    rcases hb with old | new <;> rcases hc with old' | new'
    · exact hs.1 b old old'
    · exact fresh (hs.2 b _ old (by simpa using new'.reverse))
    · exact fresh (hs.2 _ _ old' new.reverse)
    · exact safe (new.trans (by simpa using new'.reverse))
  · rintro b c (old | new) p
    · exact .inl (hs.2 b c old p)
    · exact .inr (new.trans p)

/-- Step 2. Go on until all variables of a finite set have a value. -/
lemma fill (ok : ∀ a, ¬ (Way P a (neg a) ∧ Way P (neg a) a)) (xs : Finset ℕ) :
    ∃ S, Good P S ∧ ∀ x ∈ xs, S (x, true) ∨ S (x, false) := by
  classical
  induction xs using Finset.induction_on with
  | empty => exact ⟨fun _ => False, by simp [Good]⟩
  | @insert x xs _ ih =>
    obtain ⟨S, hs, cov⟩ := ih
    by_cases h : S (x, true) ∨ S (x, false)
    · exact ⟨S, hs, by simpa using And.intro h cov⟩
    have pick : ∃ b, ¬ Way P (x, b) (neg (x, b)) := by
      by_contra! bad
      exact ok (x, true) ⟨bad true, bad false⟩
    obtain ⟨b, hb⟩ := pick
    refine ⟨_, hs.extend (a := (x, b)) ?_ hb, ?_⟩
    · cases b
      · exact fun t => h (.inl t)
      · exact fun t => h (.inr t)
    intro y hy
    rcases Finset.mem_insert.mp hy with rfl | hy
    · cases b
      · exact .inr (.inr .refl)
      · exact .inl (.inr .refl)
    · exact (cov y hy).imp .inl .inl

/-- The criterion. The clauses can be made true if and only if there is no variable with a way
to its negation and a way back. -/
theorem criterion : (∃ τ, ∀ p ∈ P, holds τ p.1 ∨ holds τ p.2) ↔
    ∀ v : ℕ, ¬ (Way P (v, true) (v, false) ∧ Way P (v, false) (v, true)) := by
  classical
  constructor
  · rintro ⟨τ, h⟩ v ⟨p, q⟩
    have u := p.holds h
    have w := q.holds h
    simp only [holds] at u w
    cases e : τ v <;> simp [e] at u w
  · intro ok
    have ok' : ∀ a, ¬ (Way P a (neg a) ∧ Way P (neg a) a) := by
      rintro ⟨v, _ | _⟩ h
      exacts [ok v h.symm, ok v h]
    obtain ⟨S, hs, cov⟩ := fill ok' ((P.map fun p => p.1.1) ++ P.map fun p => p.2.1).toFinset
    have eq (a : Lit) (ha : S (a.1, true) ∨ S (a.1, false)) :
        holds (fun x => decide (S (x, true))) a ↔ S a := by
      obtain ⟨x, _ | _⟩ := a
      · have d : S (x, true) → ¬ S (x, false) := hs.1 _
        simp only [holds, decide_eq_false_iff_not]
        tauto
      · simp [holds]
    refine ⟨fun x => decide (S (x, true)), fun p hp => ?_⟩
    have h₁ := cov p.1.1 (by simp only [List.mem_toFinset, List.mem_append]
                             exact .inl (List.mem_map_of_mem hp))
    have h₂ := cov p.2.1 (by simp only [List.mem_toFinset, List.mem_append]
                             exact .inr (List.mem_map_of_mem (f := fun p : Lit × Lit => p.2.1) hp))
    by_cases ha : holds (fun x => decide (S (x, true))) p.1
    · exact .inl ha
    · -- `¬a` is true, so `b` was made true too
      refine .inr ((eq p.2 h₂).mpr (hs.2 (neg p.1) p.2 ?_ (.single (.inl (by simpa using hp)))))
      exact (eq (neg p.1) h₁).mp (by simpa using ha)

/-! ### Finding the ways -/

/-- The literals of the clauses and their opposites. -/
def lits (P : List (Lit × Lit)) : List Lit := P.flatMap fun p => [p.1, neg p.1, p.2, neg p.2]

/-- Use the two arrows of one clause. -/
def use (S : List Lit) (p : Lit × Lit) : List Lit :=
  let T := if decide (neg p.1 ∈ S) then insertNew p.2 S else S
  if decide (neg p.2 ∈ T) then insertNew p.1 T else T

/-- One pass over the clauses. -/
def pass (P : List (Lit × Lit)) (S : List Lit) : List Lit := P.foldl use S

/-- The literals that are found from `a` after as many passes as there are literals. -/
def reach (P : List (Lit × Lit)) (a : Lit) : List Lit := (pass P)^[(lits P).length] [a]

/-- `S'` consists of `S` and new different elements of `U`. -/
def Grows (U S S' : List Lit) : Prop :=
  ∃ t : List Lit, S' = t ++ S ∧ t.Nodup ∧ ∀ x ∈ t, x ∈ U ∧ x ∉ S

lemma Grows.refl (U S : List Lit) : Grows U S S := ⟨[], by simp⟩

lemma Grows.trans {U S S' S'' : List Lit} (h : Grows U S S') (h' : Grows U S' S'') :
    Grows U S S'' := by
  obtain ⟨t, rfl, ht, h₁⟩ := h
  obtain ⟨u, rfl, hu, h₂⟩ := h'
  refine ⟨u ++ t, by simp, List.nodup_append.mpr ⟨hu, ht, ?_⟩, ?_⟩
  · rintro x hx y hy rfl
    exact (h₂ x hx).2 (by simp [hy])
  · intro x hx
    rcases List.mem_append.mp hx with hx | hx
    · exact ⟨(h₂ x hx).1, fun h => (h₂ x hx).2 (by simp [h])⟩
    · exact h₁ x hx

lemma Grows.insertNew {U S : List Lit} {b : Lit} (hb : b ∈ U) : Grows U S (insertNew b S) := by
  unfold Complexity.insertNew
  split
  · exact .refl _ _
  · next h => exact ⟨[b], rfl, by simp, by simpa using ⟨hb, h⟩⟩

lemma Grows.size {U S S' : List Lit} (h : Grows U S S') : sz S' ≤ sz U + sz S := by
  obtain ⟨t, rfl, ht, h⟩ := h
  rw [sz_append]
  exact Nat.add_le_add_right (sz_nodup_subset ht fun x hx => (h x hx).1) _

lemma mem_lits {p : Lit × Lit} (hp : p ∈ P) :
    p.1 ∈ lits P ∧ neg p.1 ∈ lits P ∧ p.2 ∈ lits P ∧ neg p.2 ∈ lits P := by
  have h (x : Lit) (hx : x ∈ [p.1, neg p.1, p.2, neg p.2]) : x ∈ lits P :=
    List.mem_flatMap.mpr ⟨p, hp, hx⟩
  exact ⟨h _ (by simp), h _ (by simp), h _ (by simp), h _ (by simp)⟩

lemma use_grows (S : List Lit) {p : Lit × Lit} (hp : p ∈ P) : Grows (lits P) S (use S p) := by
  obtain ⟨h₁, -, h₂, -⟩ := mem_lits hp
  unfold use
  have h : Grows (lits P) S (if decide (neg p.1 ∈ S) then insertNew p.2 S else S) := by
    split
    exacts [.insertNew h₂, .refl _ _]
  dsimp only
  generalize (if decide (neg p.1 ∈ S) then insertNew p.2 S else S) = T at h ⊢
  split
  exacts [h.trans (.insertNew h₁), h]

lemma fold_grows (S : List Lit) {Q : List (Lit × Lit)} (hQ : Q ⊆ P) :
    Grows (lits P) S (Q.foldl use S) := by
  induction Q generalizing S with
  | nil => exact .refl _ _
  | cons p Q ih =>
    exact (use_grows S (hQ (by simp))).trans (ih _ fun x hx => hQ (by simp [hx]))

lemma passes_grow (S : List Lit) (n : ℕ) : Grows (lits P) S ((pass P)^[n] S) := by
  induction n with
  | zero => exact .refl _ _
  | succ n ih => rw [iterate_succ_apply']; exact ih.trans (fold_grows _ fun _ h => h)

lemma Grows.eq {U S S' : List Lit} (h : Grows U S S') (hl : S'.length ≤ S.length) : S' = S := by
  obtain ⟨t, rfl, -⟩ := h
  have : t = [] := List.eq_nil_of_length_eq_zero (by simp at hl; simp [hl])
  simp [this]

lemma Grows.le {U S S' : List Lit} (h : Grows U S S') : S.length ≤ S'.length := by
  obtain ⟨t, rfl, -⟩ := h; simp

/-- Everything that is found can be reached. -/
lemma reach_sound {a b : Lit} (h : b ∈ reach P a) : Way P a b := by
  have one (S : List Lit) (hS : ∀ c ∈ S, Way P a c) {p} (hp : p ∈ P) :
      ∀ c ∈ use S p, Way P a c := by
    have ins (T : List Lit) (hT : ∀ c ∈ T, Way P a c) {x y : Lit} (e : Arrow P x y) :
        ∀ c ∈ (if decide (x ∈ T) then insertNew y T else T), Way P a c := by
      split
      · next hx =>
        intro c hc
        rcases mem_insertNew.mp hc with rfl | hc
        exacts [(hT x (by simpa using hx)).tail e, hT c hc]
      · exact hT
    exact ins _ (ins S hS (.inl (by simpa using hp))) (.inr (by simpa using hp))
  have many (S : List Lit) (hS : ∀ c ∈ S, Way P a c) (Q : List (Lit × Lit)) (hQ : Q ⊆ P) :
      ∀ c ∈ Q.foldl use S, Way P a c := by
    induction Q generalizing S with
    | nil => exact hS
    | cons p Q ih => exact ih _ (one S hS (hQ (by simp))) fun x hx => hQ (by simp [hx])
  have all (n : ℕ) : ∀ c ∈ (pass P)^[n] [a], Way P a c := by
    induction n with
    | zero => intro c hc; obtain rfl := List.mem_singleton.mp hc; exact .refl
    | succ n ih => rw [iterate_succ_apply']; exact many _ ih P fun _ h => h
  exact all _ b h

/-- A set that a pass does not change is closed under the arrows. -/
lemma closed_of_fixed {S : List Lit} (h : pass P S = S) {a b : Lit} (ha : a ∈ S)
    (e : Arrow P a b) : b ∈ S := by
  have still (Q : List (Lit × Lit)) (hQ : Q ⊆ P) (hf : Q.foldl use S = S) :
      ∀ p ∈ Q, use S p = S := by
    induction Q with
    | nil => simp
    | cons p Q ih =>
      have h₁ := use_grows S (hQ (show p ∈ p :: Q by simp))
      have h₂ := fold_grows (P := P) (use S p) (Q := Q) fun x hx => hQ (by simp [hx])
      rw [List.foldl_cons] at hf
      rw [hf] at h₂
      have h₃ := h₁.eq h₂.le
      rw [h₃] at hf
      exact List.forall_mem_cons.mpr ⟨h₃, ih (fun x hx => hQ (by simp [hx])) hf⟩
  have key {p : Lit × Lit} (hp : p ∈ P) : (neg p.1 ∈ S → p.2 ∈ S) ∧ (neg p.2 ∈ S → p.1 ∈ S) := by
    have hu := still P (fun _ h => h) h p hp
    have grow₁ : ∀ T : List Lit, ∀ x, x ∈ T → x ∈ (if decide (neg p.2 ∈ T) then
        insertNew p.1 T else T) := by
      intro T x hx; split
      exacts [mem_insertNew.mpr (.inr hx), hx]
    have grow₂ : ∀ x, x ∈ S → x ∈ (if decide (neg p.1 ∈ S) then insertNew p.2 S else S) := by
      intro x hx; split
      exacts [mem_insertNew.mpr (.inr hx), hx]
    constructor
    · intro hn
      rw [← hu]
      apply grow₁
      simp only [hn, decide_true, ite_true]
      exact mem_insertNew.mpr (.inl rfl)
    · intro hn
      rw [← hu]
      have := grow₂ _ hn
      unfold use
      simp only [this, decide_true, ite_true]
      exact mem_insertNew.mpr (.inl rfl)
  rcases e with e | e
  · exact (key e).1 (by simpa using ha)
  · exact (key e).2 (by simpa using ha)

/-- Each pass that is not the last one finds a new literal, so everything is found. -/
lemma reach_fixed (P : List (Lit × Lit)) (a : Lit) : pass P (reach P a) = reach P a := by
  have count (n : ℕ) : pass P ((pass P)^[n] [a]) = (pass P)^[n] [a] ∨
      n + 1 ≤ ((pass P)^[n] [a]).length := by
    induction n with
    | zero => exact .inr (by simp)
    | succ n ih =>
      rw [iterate_succ_apply']
      set S := (pass P)^[n] [a]
      by_cases h : pass P S = S
      · exact .inl (by rw [h, h])
      · right
        have h₁ : Grows (lits P) S (pass P S) := fold_grows S fun _ h => h
        have := ih.resolve_left h
        by_contra hlt
        exact h (h₁.eq (by omega))
  rcases count (lits P).length with h | h
  · exact h
  · have h₁ : Grows (lits P) (reach P a) (pass P (reach P a)) := fold_grows _ fun _ h => h
    refine h₁.eq (le_trans ?_ h)
    obtain ⟨t, e, ht, hs⟩ := (passes_grow (P := P) [a] ((lits P).length + 1))
    rw [iterate_succ_apply'] at e
    change pass P (reach P a) = _ at e
    rw [e, List.length_append, List.length_singleton]
    exact Nat.succ_le_succ (ht.subperm fun x hx => (hs x hx).1).length_le

theorem mem_reach {a b : Lit} : b ∈ reach P a ↔ Way P a b := by
  refine ⟨reach_sound, fun h => ?_⟩
  induction h with
  | refl =>
    obtain ⟨t, e, -⟩ := passes_grow (P := P) [a] (lits P).length
    rw [reach, e]; simp
  | tail _ e ih => exact closed_of_fixed (reach_fixed P a) ih e

/-- The test of the criterion, for the literals that occur. -/
def check (P : List (Lit × Lit)) : Bool :=
  (lits P).all fun a => !(decide (neg a ∈ reach P a) && decide (a ∈ reach P (neg a)))

theorem check_iff : check P = true ↔ ∃ τ, ∀ p ∈ P, holds τ p.1 ∨ holds τ p.2 := by
  rw [criterion]
  simp only [check, List.all_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff,
    decide_eq_false_iff_not, mem_reach]
  constructor
  · rintro h v ⟨h₁, h₂⟩
    -- a way from `v` to `¬v` starts with an arrow at `v`
    have hv : ((v, true) : Lit) ∈ lits P := by
      rcases h₁.cases_head with e | ⟨c, e | e, -⟩
      · simp at e
      · simpa using (mem_lits e).2.1
      · simpa using (mem_lits e).2.2.2
    exact (h _ hv).elim (fun h => h h₁) fun h => h h₂
  · rintro h ⟨v, b⟩ -
    rw [← not_and_or]
    cases b
    · exact fun h' => h v h'.symm
    · exact h v

/-! ### The machine -/

variable {α : Type} [Coded α]

lemma poly_neg {f : α → Lit} (hf : Poly f) : Poly fun a => neg (f a) :=
  Poly.prodMk (by fun_prop) (by fun_prop)

lemma poly_lits {f : α → List (Lit × Lit)} (hf : Poly f) : Poly fun a => lits (f a) := by
  refine Poly.flatMap hf (f := fun _ p => [p.1, neg p.1, p.2, neg p.2]) ?_
  have h₁ : Poly fun q : α × (Lit × Lit) => neg q.2.1 := poly_neg (by fun_prop)
  have h₂ : Poly fun q : α × (Lit × Lit) => neg q.2.2 := poly_neg (by fun_prop)
  exact Poly.listCons (by fun_prop) (h₁.listCons (Poly.listCons (by fun_prop)
    (h₂.listCons (.const _))))

lemma poly_use : Poly fun q : List Lit × (Lit × Lit) => use q.1 q.2 := by
  have step {T : List Lit × (Lit × Lit) → List Lit} {x y : List Lit × (Lit × Lit) → Lit}
      (hT : Poly T) (hx : Poly x) (hy : Poly y) :
      Poly fun q => if decide (x q ∈ T q) then insertNew (y q) (T q) else T q :=
    (hT.mem hx).ite (Poly.insertNew hy hT) hT
  exact step (step .fst (poly_neg (by fun_prop)) (by fun_prop)) (poly_neg (by fun_prop))
    (by fun_prop)

lemma poly_pass : Poly fun q : List (Lit × Lit) × List Lit => pass q.1 q.2 := by
  obtain ⟨r, hr⟩ := (poly_lits (α := List (Lit × Lit)) .id).size
  refine Poly.foldl (α := List (Lit × Lit) × List Lit) .fst .snd (step := fun _ => use)
    (poly_use.comp (f := fun p : ((List (Lit × Lit) × List Lit) × List Lit) × (Lit × Lit) =>
      (p.1.2, p.2)) (by fun_prop)) ⟨r + X, fun q pre hp => ?_⟩
  have h := (fold_grows (P := q.1) q.2 (Q := pre) hp.subset).size
  have h₁ := (hr q.1).trans (eval_mono r (show sz q.1 ≤ sz q by rw [sz_prod]; omega))
  have h₂ : sz q.2 ≤ sz q := by rw [sz_prod]; omega
  rw [eval_add, eval_X]
  omega

/-- The ways are found in polynomial time. -/
lemma poly_reach : Poly fun q : List (Lit × Lit) × Lit => reach q.1 q.2 := by
  obtain ⟨r, hr⟩ := (poly_lits (α := List (Lit × Lit)) .id).size
  let F (s : List (Lit × Lit) × List Lit) := (s.1, pass s.1 s.2)
  have hF : Poly F := Poly.fst.prodMk poly_pass
  have run (Q : List (Lit × Lit)) (S : List Lit) (n : ℕ) : F^[n] (Q, S) = (Q, (pass Q)^[n] S) := by
    induction n with
    | zero => rfl
    | succ n ih => rw [iterate_succ_apply', ih, iterate_succ_apply']
  have h := Poly.iterate (α := List (Lit × Lit) × Lit) (init := fun q => (q.1, [q.2]))
    (by fun_prop) hF (c := fun q => List.replicate (lits q.1).length true)
    (Poly.ones (poly_lits (by fun_prop))) ⟨r + 5 * X + 10, fun q i _ => by
      rw [run]
      have h := (passes_grow (P := q.1) [q.2] i).size
      have h₁ := (hr q.1).trans (eval_mono r (show sz q.1 ≤ sz q by rw [sz_prod]; omega))
      have h₂ : sz [q.2] = 1 + 2 * sz q.2 + 3 := by rw [sz_cons]; simp; rfl
      simp only [sz_prod q, eval_add, eval_mul, eval_ofNat, eval_X] at h₁ ⊢
      rw [sz_prod]
      dsimp only
      omega⟩
  convert h.snd' using 2 with q
  rw [run, List.length_replicate]; rfl

lemma poly_check : Poly check := by
  refine Poly.all (α := List (Lit × Lit)) (poly_lits .id)
    (f := fun P a => !(decide (neg a ∈ reach P a) && decide (a ∈ reach P (neg a)))) ?_
  have hn : Poly fun q : List (Lit × Lit) × Lit => neg q.2 := poly_neg (by fun_prop)
  exact ((poly_reach.mem hn).and ((poly_reach.comp (Poly.fst.prodMk hn)).mem .snd)).not

/-- A clause with at most two literals as a pair. The clause `a` is read as `a ∨ a`. -/
def pairOf : List Lit → List (Lit × Lit)
  | [] => []
  | [a] => [(a, a)]
  | a :: b :: _ => [(a, b)]

def pairs (F : Formula) : List (Lit × Lit) := F.flatMap fun C => pairOf (nub C)

lemma poly_pairs : Poly pairs := by
  have h : Poly pairOf := by
    let G (p : List Lit × Lit × List Lit) : List (Lit × Lit) := pairOf (p.2.1 :: p.2.2)
    have h₁ : Poly G := by
      have := Poly.listCases (α := List Lit × Lit × List Lit) (l := fun p => p.2.2) (by fun_prop)
        (n := fun p => [(p.2.1, p.2.1)]) (by fun_prop) (s := fun p b _ => [(p.2.1, b)])
        (by fun_prop)
      convert this using 2 with p
      obtain ⟨q, a, _ | ⟨b, m⟩⟩ := p <;> rfl
    have h₂ := Poly.listCases (α := List Lit) (l := fun m => m) .id
      (n := fun _ => ([] : List (Lit × Lit))) (.const _) (s := fun q a m => G (q, a, m)) h₁
    convert h₂ using 2 with m
    rcases m with _ | ⟨a, _ | ⟨b, m⟩⟩ <;> rfl
  exact Poly.flatMap (α := Formula) .id (f := fun _ C => pairOf (nub C))
    (h.comp (Poly.nub (by fun_prop)))

lemma pairOf_iff (τ : ℕ → Bool) {C : List Lit} (h₀ : C ≠ []) (h₂ : (nub C).length ≤ 2) :
    (∀ p ∈ pairOf (nub C), holds τ p.1 ∨ holds τ p.2) ↔ ∃ l ∈ C, τ l.1 = l.2 := by
  have hm := (nub_spec C).2
  have e : (∃ l ∈ C, τ l.1 = l.2) ↔ ∃ l ∈ nub C, holds τ l := by simp only [hm, holds]
  rw [e]
  match hC : nub C, h₂ with
  | [], _ =>
    obtain ⟨a, ha⟩ := List.exists_mem_of_ne_nil C h₀
    have := (hm a).mpr ha
    simp [hC] at this
  | [a], _ => simp [pairOf]
  | [a, b], _ => simp [pairOf, or_and_right, exists_or]

/-- The decision: the word is the code of a formula, its clauses have at most two literals, no
clause is without literals, and the arrows give no contradiction. -/
def decide2 (x : Word) : Bool := (parse x).elim false fun F =>
  narrow 2 F && F.all (fun C => !decide (C = [])) && check (pairs F)

lemma poly_decide2 : Poly decide2 := by
  refine Poly.optElim (α := Word) (.parse .id) (.const false) (s := fun _ F =>
    narrow 2 F && F.all (fun C => !decide (C = [])) && check (pairs F)) ?_
  have h₁ : Poly fun p : Word × Formula => p.2.all fun C => !decide (C = []) :=
    Poly.all .snd (f := fun _ C => !decide (C = [])) (Poly.not (Poly.eq .snd (.const _)))
  exact ((Poly.narrow 2 .snd).and h₁).and ((poly_check.comp poly_pairs).comp .snd)

theorem decide2_iff (x : Word) : x ∈ kSatLang 2 ↔ decide2 x = true := by
  rw [mem_kSatLang_iff]
  have key (F : Formula) (h₂ : ∀ C ∈ F, (nub C).length ≤ 2) :
      Satisfiable (cnfOfLists F : Set (Clause ℕ)) ↔
        (∀ C ∈ F, C ≠ []) ∧ check (pairs F) = true := by
    rw [satisfiable_iff, check_iff]
    simp only [models_cnfOfLists_iff]
    have pr (h₀ : ∀ C ∈ F, C ≠ []) (τ : ℕ → Bool) :
        (∀ p ∈ pairs F, holds τ p.1 ∨ holds τ p.2) ↔ ∀ C ∈ F, ∃ l ∈ C, τ l.1 = l.2 := by
      simp only [pairs, List.mem_flatMap, forall_exists_index, and_imp]
      constructor
      · intro h C hC
        exact (pairOf_iff τ (h₀ C hC) (h₂ C hC)).mp fun p hp => h p C hC hp
      · intro h p C hC hp
        exact (pairOf_iff τ (h₀ C hC) (h₂ C hC)).mpr (h C hC) p hp
    constructor
    · rintro ⟨τ, h⟩
      have h₀ : ∀ C ∈ F, C ≠ [] := by
        rintro C hC rfl
        obtain ⟨l, hl, -⟩ := h _ hC
        simp at hl
      exact ⟨h₀, τ, (pr h₀ τ).mpr h⟩
    · rintro ⟨h₀, τ, h⟩
      exact ⟨τ, (pr h₀ τ).mp h⟩
  constructor
  · rintro ⟨F, rfl, hw, hs⟩
    have hn := (narrow_iff 2 F).mpr hw
    have := (key F (by simpa [narrow] using hn)).mp hs
    simp only [decide2, parse_encodeCNF, Option.elim_some, Bool.and_eq_true]
    exact ⟨⟨hn, by simpa using this.1⟩, this.2⟩
  · intro h
    cases hp : parse x with
    | none => simp [decide2, hp] at h
    | some F =>
      simp only [decide2, hp, Option.elim_some, Bool.and_eq_true] at h
      obtain ⟨⟨hn, h₀⟩, hc⟩ := h
      exact ⟨F, (parse_eq_some_iff.mp hp).symm, (narrow_iff 2 F).mp hn,
        (key F (by simpa [narrow] using hn)).mpr ⟨by simpa using h₀, hc⟩⟩

/-- x.logic.complexity.two-sat.solution. The criterion by the ways in the graph, and a machine
that decides 2-SAT in polynomial time. -/
theorem twoSat : (∀ P : List (Lit × Lit), (∃ τ, ∀ p ∈ P, holds τ p.1 ∨ holds τ p.2) ↔
      ∀ v : ℕ, ¬ (Way P (v, true) (v, false) ∧ Way P (v, false) (v, true))) ∧
    InP (kSatLang 2) :=
  ⟨fun _ => criterion, inP_iff_poly.mpr ⟨decide2, poly_decide2, decide2_iff⟩⟩

end Arche.Lessons.Complexity.TwoSat
