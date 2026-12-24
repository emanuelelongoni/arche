import Arche.Lessons.UniversalAlgebra.Free

/-! # Unique reading of terms in prefix form

Words are lists of letters, and a letter is a symbol or a variable (`Sum`, so that no variable is a
symbol). Terms in prefix form are certain words, singled out by the inductive predicate `IsTerm`.
The type `Term` of trees from `Arche.Lessons.UniversalAlgebra.Free` is used only at the end, where
its members are shown to correspond to the terms in prefix form. -/

namespace Arche.Lessons.First.W2Laws.Reading
open Arche.Lessons.UniversalAlgebra.Free
universe s u x y

variable {σ : Signature.{s}} {X : Type x}

/-- A letter is a symbol or a variable. -/
abbrev Letter (σ : Signature.{s}) (X : Type x) := σ.Sym ⊕ X

/-- The terms in prefix form: the variables, and `s w₁ … wₙ` for terms `w₁, …, wₙ`. -/
inductive IsTerm : List (Letter σ X) → Prop
  | var (z : X) : IsTerm [Sum.inr z]
  | app (c : σ.Sym) (w : Fin (σ.places c) → List (Letter σ X)) :
      (∀ i, IsTerm (w i)) → IsTerm (Sum.inl c :: (List.ofFn w).flatten)

/-- The weight of a letter. -/
def wt : Letter σ X → ℤ
  | .inl c => σ.places c - 1
  | .inr _ => -1

/-- The weight of a word. -/
def d (w : List (Letter σ X)) : ℤ := (w.map wt).sum

@[simp] lemma d_nil : d ([] : List (Letter σ X)) = 0 := rfl
@[simp] lemma d_cons (l : Letter σ X) (w) : d (l :: w) = wt l + d w := by simp [d]
@[simp] lemma d_append (u v : List (Letter σ X)) : d (u ++ v) = d u + d v := by simp [d]

/-- No letter lowers the weight by more than `1`. -/
lemma neg_one_le_wt (l : Letter σ X) : -1 ≤ wt l := by
  cases l with
  | inl c => simp only [wt]; omega
  | inr z => exact le_rfl

/-- Property (P), for nonempty words. -/
def P (w : List (Letter σ X)) : Prop := d w = -1 ∧ ∀ u, u <+: w → u ≠ w → 0 ≤ d u

/-! ## Step 1 -/

/-- A beginning of `w₁ ⋯ wₙ` other than the whole is `w₁ ⋯ wᵢ₋₁ v` with a beginning `v ≠ wᵢ`
of `wᵢ`. -/
lemma beginning_flatten {α : Type*} (ws : List (List α)) (u : List α) (h : u <+: ws.flatten)
    (ne : u ≠ ws.flatten) :
    ∃ l w r v, ws = l ++ w :: r ∧ v <+: w ∧ v ≠ w ∧ u = l.flatten ++ v := by
  induction ws generalizing u with
  | nil => exact absurd (List.prefix_nil.mp h) ne
  | cons w ws ih =>
    rw [List.flatten_cons] at h ne
    by_cases hw : w <+: u
    · obtain ⟨u', rfl⟩ := hw
      obtain ⟨l, w', r, v, rfl, hv, hne, rfl⟩ := ih u' ((List.prefix_append_right_inj w).mp h)
        fun e => ne (by rw [e])
      exact ⟨w :: l, w', r, v, rfl, hv, hne, by simp⟩
    · have huw : u <+: w := (List.prefix_or_prefix_of_prefix h (List.prefix_append w _)).resolve_right hw
      exact ⟨[], w, ws, u, rfl, huw, fun e => hw (e ▸ List.prefix_rfl), rfl⟩

lemma d_flatten (ws : List (List (Letter σ X))) (h : ∀ w ∈ ws, P w) : d ws.flatten = -ws.length := by
  induction ws with
  | nil => rfl
  | cons w ws ih =>
    rw [List.flatten_cons, d_append, (h w (by simp)).1, ih fun v hv => h v (by simp [hv])]
    push_cast [List.length_cons]
    ring

/-- Step 1. Every term has property (P). -/
lemma IsTerm.p {w : List (Letter σ X)} (h : IsTerm w) : P w := by
  induction h with
  | var z =>
    refine ⟨rfl, fun u hu ne => ?_⟩
    rcases List.prefix_cons_iff.mp hu with rfl | ⟨t, rfl, ht⟩
    · exact le_rfl
    · exact absurd (by rw [List.prefix_nil.mp ht]) ne
  | app c w _ ih =>
    have hP : ∀ v ∈ List.ofFn w, P v := by
      intro v hv
      obtain ⟨i, rfl⟩ := (List.mem_ofFn' w v).mp hv
      exact ih i
    refine ⟨?_, fun u hu ne => ?_⟩
    · -- `(n - 1) - n = -1`
      rw [d_cons, d_flatten _ hP, List.length_ofFn]
      simp only [wt]
      omega
    · rcases List.prefix_cons_iff.mp hu with rfl | ⟨u', rfl, hu'⟩
      · exact le_rfl
      · obtain ⟨l, wi, r, v, e, hv, hne, rfl⟩ :=
          beginning_flatten _ u' hu' fun e => ne (by rw [e])
        have hl := d_flatten l fun v hv => hP v (by rw [e]; simp [hv])
        have hd := (hP wi (by rw [e]; simp)).2 v hv hne
        have len := congrArg List.length e
        simp only [List.length_ofFn, List.length_append, List.length_cons] at len
        rw [d_cons, d_append, hl]
        simp only [wt]
        omega

/-! ## Step 2 -/

/-- The cut after the first beginning of weight `-1`. -/
lemma first_cut (z : List (Letter σ X)) (h : d z < 0) : ∃ p q, z = p ++ q ∧ p ≠ [] ∧ P p := by
  classical
  have ex : ∃ k, d (z.take k) < 0 := ⟨z.length, by simpa using h⟩
  let k := Nat.find ex
  have hk : d (z.take k) < 0 := Nat.find_spec ex
  have before : ∀ j < k, 0 ≤ d (z.take j) := fun j hj => not_lt.mp (Nat.find_min ex hj)
  have k0 : k ≠ 0 := fun e => by rw [e] at hk; simp at hk
  have kz : k ≤ z.length := Nat.find_min' ex (by simpa using h)
  obtain ⟨j, hj⟩ := Nat.exists_eq_succ_of_ne_zero k0
  have jz : j < z.length := by omega
  -- one letter lowers the weight by at most `1`
  have e : d (z.take k) = d (z.take j) + wt z[j] := by
    rw [hj, Nat.succ_eq_add_one, ← List.take_append_getElem jz, d_append, d_cons, d_nil, add_zero]
  have h1 := before j (by omega)
  have h2 := neg_one_le_wt z[j]
  refine ⟨z.take k, z.drop k, (List.take_append_drop k z).symm, ?_, by omega, fun u hu ne => ?_⟩
  · intro e
    rw [e] at hk
    simp at hk
  · have hlen : u.length < k := by
      have a := hu.length_le
      have b : u.length ≠ (z.take k).length := fun e => ne (hu.eq_of_length e)
      have c : (z.take k).length = k := by simp [kz]
      omega
    have hu' : u = z.take u.length := List.prefix_iff_eq_take.mp (hu.trans (List.take_prefix k z))
    rw [hu']
    exact before _ hlen

/-- The successive cuts: a word of weight `-n`, all of whose other beginnings have larger weight,
is `w₁ ⋯ wₙ` with nonempty words `wᵢ` that have property (P). -/
lemma cuts (n : ℕ) (z : List (Letter σ X)) (h : d z = -n) (hb : ∀ u, u <+: z → u ≠ z → -n < d u) :
    ∃ w : Fin n → List (Letter σ X), z = (List.ofFn w).flatten ∧ ∀ i, w i ≠ [] ∧ P (w i) := by
  induction n generalizing z with
  | zero =>
    have : z = [] := by
      by_contra ne
      have := hb [] List.nil_prefix (Ne.symm ne)
      simp at this
    exact ⟨Fin.elim0, by simp [this], fun i => i.elim0⟩
  | succ n ih =>
    push_cast at h hb
    obtain ⟨p, q, rfl, hp0, hp⟩ := first_cut z (by omega)
    rw [d_append, hp.1] at h
    obtain ⟨w, rfl, hw⟩ := ih q (by omega) fun u hu ne => by
      have := hb (p ++ u) ((List.prefix_append_right_inj p).mpr hu) fun e => ne (List.append_cancel_left e)
      rw [d_append, hp.1] at this
      omega
    refine ⟨Fin.cons p w, by simp [List.ofFn_succ], fun i => ?_⟩
    refine Fin.cases ⟨hp0, hp⟩ (fun i => ?_) i
    simpa using hw i

/-- Step 2. Every nonempty word with property (P) is a term. -/
lemma P.isTerm {w : List (Letter σ X)} (h0 : w ≠ []) (h : P w) : IsTerm w := by
  -- induction on the length
  induction hn : w.length using Nat.strong_induction_on generalizing w with
  | _ m ih =>
    subst hn
    obtain ⟨r, z, rfl⟩ := List.exists_cons_of_ne_nil h0
    by_cases hr : wt r = -1
    · -- the beginning `r` has negative weight, so it is all of `w`
      have hz : z = [] := by
        by_contra ne
        have := h.2 [r] (by simp) fun e => ne (by simpa using e.symm)
        simp [hr] at this
      subst hz
      cases r with
      | inr y => exact .var y
      | inl c =>
        have c0 : σ.places c = 0 := by simpa [wt] using hr
        have e : (List.ofFn fun _ : Fin (σ.places c) => ([] : List (Letter σ X))).flatten = [] := by
          simp
        have := IsTerm.app (X := X) c (fun _ => []) fun i => (Fin.cast c0 i).elim0
        rwa [e] at this
    · cases r with
      | inr y => exact absurd rfl hr
      | inl c =>
        have hd := h.1
        rw [d_cons] at hd
        simp only [wt] at hd
        obtain ⟨w, rfl, hw⟩ := cuts (σ.places c) z (by omega) fun u hu ne => by
          have := h.2 (Sum.inl c :: u) (List.cons_prefix_cons.mpr ⟨rfl, hu⟩) fun e => ne (by simpa using e)
          rw [d_cons] at this
          simp only [wt] at this
          omega
        refine .app c w fun i => ih _ ?_ (hw i).1 (hw i).2 rfl
        have : (w i).length ≤ (List.ofFn w).flatten.length :=
          (List.sublist_flatten_of_mem ((List.mem_ofFn' w _).mpr ⟨i, rfl⟩)).length_le
        simp only [List.length_cons]
        omega

lemma IsTerm.ne_nil {w : List (Letter σ X)} (h : IsTerm w) : w ≠ [] := by
  cases h <;> simp

/-! ## Steps 3 and 4 -/

/-- Step 3. A beginning of a term that is a term is the whole term. -/
lemma IsTerm.eq_of_prefix {u w : List (Letter σ X)} (hw : IsTerm w) (hu : IsTerm u) (h : u <+: w) :
    u = w := by
  by_contra ne
  have := hw.p.2 u h ne
  rw [hu.p.1] at this
  omega

/-- Step 4. If `w₁ ⋯ wₙ = w₁' ⋯ wₙ'` with terms `wᵢ`, `wᵢ'`, then `wᵢ = wᵢ'` for all `i`. -/
lemma flatten_inj (n : ℕ) (w w' : Fin n → List (Letter σ X)) (h : ∀ i, IsTerm (w i))
    (h' : ∀ i, IsTerm (w' i)) (e : (List.ofFn w).flatten = (List.ofFn w').flatten) : w = w' := by
  induction n with
  | zero => exact Subsingleton.elim _ _
  | succ n ih =>
    simp only [List.ofFn_succ, List.flatten_cons] at e
    have e0 : w 0 = w' 0 := by
      -- one of the two is a beginning of the other
      rcases List.prefix_or_prefix_of_prefix (List.prefix_append (w 0) _)
        (e ▸ List.prefix_append (w' 0) _) with p | p
      · exact (h' 0).eq_of_prefix (h 0) p
      · exact ((h 0).eq_of_prefix (h' 0) p).symm
    rw [e0] at e
    have := ih (fun i => w i.succ) (fun i => w' i.succ) (fun i => h _) (fun i => h' _)
      (List.append_cancel_left e)
    funext i
    exact Fin.cases e0 (fun i => congrFun this i) i

/-- `w = s w₁ ⋯ wₙ` with terms `wᵢ`. -/
def Splits (w : List (Letter σ X)) (p : Σ c : σ.Sym, Fin (σ.places c) → List (Letter σ X)) : Prop :=
  (∀ i, IsTerm (p.2 i)) ∧ w = Sum.inl p.1 :: (List.ofFn p.2).flatten

/-- Step 4. The symbol `s` and the list `w₁, …, wₙ` are unique. -/
lemma Splits.unique {w : List (Letter σ X)} {p q} (hp : Splits w p) (hq : Splits w q) : p = q := by
  obtain ⟨c, v⟩ := p
  obtain ⟨c', v'⟩ := q
  have e := hp.2.symm.trans hq.2
  simp only [List.cons.injEq, Sum.inl.injEq] at e
  obtain ⟨rfl, e⟩ := e
  rw [flatten_inj _ v v' hp.1 hq.1 e]

/-- Step 4. Exactly one of the two clauses applies, and in one way. -/
lemma reading {w : List (Letter σ X)} (h : IsTerm w) :
    Xor (∃! z : X, w = [Sum.inr z]) (∃! p, Splits w p) := by
  cases h with
  | var z =>
    refine .inl ⟨⟨z, rfl, fun y e => by simpa using e.symm⟩, ?_⟩
    rintro ⟨p, hp, -⟩
    simpa using hp.2
  | app c w h =>
    refine .inr ⟨⟨⟨c, w⟩, ⟨h, rfl⟩, fun q hq => hq.unique ⟨h, rfl⟩⟩, ?_⟩
    rintro ⟨z, e, -⟩
    simp at e

/-! ## Step 5 -/

/-- The set of terms in prefix form. -/
abbrev Words (σ : Signature.{s}) (X : Type x) := {w : List (Letter σ X) // IsTerm w}

/-- The variable `z` as a term. -/
def var (z : X) : Words σ X := ⟨_, .var z⟩

/-- The term `s w₁ ⋯ wₙ`. -/
def app (c : σ.Sym) (w : Fin (σ.places c) → Words σ X) : Words σ X :=
  ⟨_, .app c (fun i => (w i).1) fun i => (w i).2⟩

/-- The arguments are shorter than the term. -/
lemma length_lt (c : σ.Sym) (w : Fin (σ.places c) → Words σ X) (i) :
    (w i).1.length < (app c w).1.length := by
  have : (w i).1.length ≤ (List.ofFn fun i => (w i).1).flatten.length :=
    (List.sublist_flatten_of_mem ((List.mem_ofFn' (fun i => (w i).1) _).mpr ⟨i, rfl⟩)).length_le
  simp only [app, List.length_cons]
  omega

lemma exists_form (w : Words σ X) : (∃ z, w = var z) ∨ ∃ c v, w = app c v := by
  obtain ⟨w, h⟩ := w
  cases h with
  | var z => exact .inl ⟨z, rfl⟩
  | app c v h => exact .inr ⟨c, fun i => ⟨v i, h i⟩, rfl⟩

lemma var_inj {z z' : X} (h : (var z : Words σ X) = var z') : z = z' := by
  simpa [var] using h

lemma var_ne_app (z : X) (c : σ.Sym) (v) : (var z : Words σ X) ≠ app c v := by
  simp [var, app]

lemma app_inj {c c' : σ.Sym} {v : Fin (σ.places c) → Words σ X} {v'} (h : app c v = app c' v') :
    (⟨c, v⟩ : Σ c : σ.Sym, Fin (σ.places c) → Words σ X) = ⟨c', v'⟩ := by
  have := Splits.unique (w := (app c v).1) (p := ⟨c, fun i => (v i).1⟩) (q := ⟨c', fun i => (v' i).1⟩)
    ⟨fun i => (v i).2, rfl⟩ ⟨fun i => (v' i).2, congrArg Subtype.val h⟩
  obtain ⟨rfl, e⟩ := Sigma.mk.inj_iff.mp this
  rw [show v = v' from funext fun i => Subtype.ext (congrFun (eq_of_heq e) i)]

section
variable {Y : Type y} (g : X → Y) (r : ∀ c : σ.Sym, (Fin (σ.places c) → Y) → Y)

/-- The two clauses for a function `f` on terms. -/
def Clauses (f : Words σ X → Y) : Prop :=
  (∀ z, f (var z) = g z) ∧ ∀ c w, f (app c w) = r c fun i => f (w i)

open Classical in
/-- The function given by the clauses, by recursion on the length. -/
noncomputable def byLength (w : Words σ X) : Y :=
  if h : ∃ z, w = var z then g h.choose
  else
    have h' := (exists_form w).resolve_left h
    r h'.choose fun i => byLength (h'.choose_spec.choose i)
termination_by w.1.length
decreasing_by
  have e := h'.choose_spec.choose_spec
  conv_rhs => rw [e]
  exact length_lt _ _ i

lemma byLength_clauses : Clauses g r (byLength g r) := by
  constructor
  · intro z
    have h : ∃ z', (var z : Words σ X) = var z' := ⟨z, rfl⟩
    rw [byLength, dite_eq_left h, ← var_inj h.choose_spec]
  · intro c w
    have h : ¬ ∃ z', app c w = var z' := fun ⟨z', e⟩ => var_ne_app z' c w e.symm
    rw [byLength, dite_eq_right h]
    have h' := (exists_form (app c w)).resolve_left h
    -- the chosen `s` and `w₁, …, wₙ` are the given ones
    have key : ∀ p q : (Σ c : σ.Sym, Fin (σ.places c) → Words σ X), p = q →
        (r p.1 fun i => byLength g r (p.2 i)) = r q.1 fun i => byLength g r (q.2 i) := by
      rintro p _ rfl; rfl
    exact key ⟨h'.choose, h'.choose_spec.choose⟩ ⟨c, w⟩ (app_inj h'.choose_spec.choose_spec).symm

/-- Step 5. There is exactly one function on terms that satisfies the two clauses. -/
lemma recursion : ∃! f : Words σ X → Y, Clauses g r f := by
  refine ⟨byLength g r, byLength_clauses g r, fun f hf => funext fun w => ?_⟩
  induction hn : w.1.length using Nat.strong_induction_on generalizing w with
  | _ m ih =>
    subst hn
    rcases exists_form w with ⟨z, rfl⟩ | ⟨c, v, rfl⟩
    · rw [hf.1, (byLength_clauses g r).1]
    · rw [hf.2, (byLength_clauses g r).2]
      exact congrArg _ (funext fun i => ih _ (length_lt c v i) _ rfl)
end

/-! ## Words and trees -/

/-- The word of a tree. -/
def word : Term σ X → Words σ X
  | .var z => var z
  | .app c t => app c fun i => word (t i)

lemma word_injective : Function.Injective (word : Term σ X → Words σ X) := by
  intro t
  induction t with
  | var z =>
    rintro (z' | ⟨c, t'⟩) h
    · rw [var_inj h]
    · exact absurd h (var_ne_app _ _ _)
  | app c t ih =>
    rintro (z' | ⟨c', t'⟩) h
    · exact absurd h.symm (var_ne_app _ _ _)
    · obtain ⟨rfl, e⟩ := Sigma.mk.inj_iff.mp (app_inj h)
      rw [show t = t' from funext fun i => ih i (congrFun (eq_of_heq e) i)]

lemma word_surjective : Function.Surjective (word : Term σ X → Words σ X) := by
  rintro ⟨w, h⟩
  induction h with
  | var z => exact ⟨.var z, rfl⟩
  | app c w h ih =>
    choose t ht using ih
    exact ⟨.app c t, congrArg (app c) (funext ht)⟩

/-- A function that satisfies the clauses of an algebra gives the value of a term. -/
lemma Clauses.word {A : Alg.{s,u} σ} {a : X → A} {f : Words σ X → A} (hf : Clauses a A.op f)
    (t : Term σ X) : f (word t) = value a t := by
  induction t with
  | var z => exact hf.1 z
  | app c t ih => exact (hf.2 c _).trans (congrArg _ (funext ih))

/-- `alg.laws.unique-reading.proof`. (a) Terms are the nonempty words of weight `-1` whose other
beginnings have weight at least `0`; (b) a beginning of a term that is a term is the whole term;
(c) unique reading; then: a function on terms is given, without contradiction, by its values at the
variables and a rule for `s w₁ ⋯ wₙ`, and the value in an algebra is such a function. -/
theorem unique_reading :
    (∀ w : List (Letter σ X), w ≠ [] →
      (IsTerm w ↔ d w = -1 ∧ ∀ u, u <+: w → u ≠ w → 0 ≤ d u)) ∧
    (∀ w u : List (Letter σ X), IsTerm w → u <+: w → IsTerm u → u = w) ∧
    (∀ w : List (Letter σ X), IsTerm w →
      Xor (∃! z : X, w = [Sum.inr z])
        (∃! p : Σ c : σ.Sym, Fin (σ.places c) → List (Letter σ X),
          (∀ i, IsTerm (p.2 i)) ∧ w = Sum.inl p.1 :: (List.ofFn p.2).flatten)) ∧
    (∀ (Y : Type y) (g : X → Y) (r : ∀ c : σ.Sym, (Fin (σ.places c) → Y) → Y),
      ∃! f : Words σ X → Y,
        (∀ z, f (var z) = g z) ∧ ∀ c w, f (app c w) = r c fun i => f (w i)) ∧
    ∀ (A : Alg.{s,u} σ) (a : X → A), ∃ f : Words σ X → A,
      ((∀ z, f (var z) = a z) ∧ ∀ c w, f (app c w) = A.op c fun i => f (w i)) ∧
        Function.Bijective (word : Term σ X → Words σ X) ∧ ∀ t, f (word t) = value a t :=
  ⟨fun _ h0 => ⟨IsTerm.p, P.isTerm h0⟩, fun _ _ hw h hu => hw.eq_of_prefix hu h,
    fun _ => reading, fun _ => recursion, fun A a =>
      ⟨byLength a A.op, byLength_clauses a A.op, ⟨word_injective, word_surjective⟩,
        (byLength_clauses a A.op).word⟩⟩

/-! ## Sums and products without brackets -/
section Example

/-- Two symbols, `+` and `·`, with two places each. -/
inductive Op | plus | times

abbrev two : Signature := ⟨Op, fun _ => 2⟩

/-- An algebra on `ℤ` with two given operations. -/
def onInt (p t : ℤ → ℤ → ℤ) : Alg two :=
  ⟨ℤ, fun c a => match c with
    | .plus => p (a 0) (a 1)
    | .times => t (a 0) (a 1)⟩

/-- `ℤ` with sum and product. -/
def ints : Alg two := onInt (· + ·) (· * ·)

variable {V : Type}

def add (a b : Term two V) : Term two V := .app Op.plus ![a, b]
def mul (a b : Term two V) : Term two V := .app Op.times ![a, b]

/-- The letters of the example. -/
def plus : Letter two V := .inl Op.plus
def times : Letter two V := .inl Op.times
def v (z : V) : Letter two V := .inr z

lemma word_var (z : V) : (word (Term.var z : Term two V)).1 = [v z] := rfl
lemma word_add (a b : Term two V) : (word (add a b)).1 = plus :: ((word a).1 ++ (word b).1) := by
  change plus :: [(word a).1, (word b).1].flatten = _
  simp
lemma word_mul (a b : Term two V) : (word (mul a b)).1 = times :: ((word a).1 ++ (word b).1) := by
  change times :: [(word a).1, (word b).1].flatten = _
  simp

@[simp] lemma wt_plus : wt (plus : Letter two V) = 1 := rfl
@[simp] lemma wt_times : wt (times : Letter two V) = 1 := rfl
@[simp] lemma wt_v (z : V) : wt (v z) = -1 := rfl

/-- `alg.laws.eg-terms`. The variables of the first two parts are natural numbers and have
themselves as values; `x`, `y`, `z` are the variables `0`, `1`, `2` of the third part. -/
theorem eg_terms :
    -- one word, one tree: two readings, two words, the values `14` and `20`
    (let s : Term two ℕ := add (.var 2) (mul (.var 3) (.var 4))
     let t : Term two ℕ := mul (add (.var 2) (.var 3)) (.var 4)
     (word s).1 = [plus, v 2, times, v 3, v 4] ∧ (word t).1 = [times, plus, v 2, v 3, v 4] ∧
      (word s).1 ≠ (word t).1 ∧
      ∀ f : Words two ℕ → ℤ, Clauses (fun n : ℕ => (n : ℤ)) ints.op f →
        f (word s) = 14 ∧ f (word t) = 20) ∧
    -- reading by weight
    ((∀ c : two.Sym, wt (.inl c : Letter two ℕ) = 1) ∧ (∀ n : ℕ, wt (v n) = -1) ∧
      (let w : List (Letter two ℕ) := [times, plus, v 2, v 3, v 4]
       [1, 2, 3, 4, 5].map (fun k => d (w.take k)) = [1, 2, 1, 0, -1] ∧
        (∀ k, 1 ≤ k → k < 4 → d (w.take k) ≠ 0) ∧ d (w.take 4) = 0 ∧
        IsTerm [plus, v 2, v 3] ∧ IsTerm [v 4] ∧ w = times :: ([plus, v 2, v 3] ++ [v 4]) ∧
        ∀ w₁ w₂, IsTerm w₁ → IsTerm w₂ → w = times :: (w₁ ++ w₂) →
          w₁ = [plus, v 2, v 3] ∧ w₂ = [v 4])) ∧
    -- different terms with the same value
    (let l : Term two (Fin 3) := mul (mul (.var 0) (.var 1)) (.var 2)
     let r : Term two (Fin 3) := mul (.var 0) (mul (.var 1) (.var 2))
     (word l).1 = [times, times, v 0, v 1, v 2] ∧ (word r).1 = [times, v 0, times, v 1, v 2] ∧
      l ≠ r ∧ Holds ints l r ∧ ¬ Holds (onInt (· + ·) (· - ·)) l r ∧
      value (A := onInt (· + ·) (· - ·)) (fun _ => (1 : ℤ)) l = (-1 : ℤ) ∧
      value (A := onInt (· + ·) (· - ·)) (fun _ => (1 : ℤ)) r = (1 : ℤ)) := by
  refine ⟨?_, ⟨fun _ => rfl, fun _ => rfl, ?_⟩, ?_⟩
  · intro s t
    have hs : (word s).1 = [plus, v 2, times, v 3, v 4] := by simp [s, word_add, word_mul, word_var]
    have ht : (word t).1 = [times, plus, v 2, v 3, v 4] := by simp [t, word_add, word_mul, word_var]
    refine ⟨hs, ht, by rw [hs, ht]; simp [plus, times, v], fun f hf => ⟨?_, ?_⟩⟩
    · refine (Clauses.word (A := ints) hf s).trans ?_
      change (((2 : ℕ) : ℤ) + ((3 : ℕ) : ℤ) * ((4 : ℕ) : ℤ)) = 14
      norm_num
    · refine (Clauses.word (A := ints) hf t).trans ?_
      change ((((2 : ℕ) : ℤ) + ((3 : ℕ) : ℤ)) * ((4 : ℕ) : ℤ)) = 20
      norm_num
  · intro w
    have h1 : IsTerm [plus, v 2, v 3] := by
      have := (word (add (.var 2) (.var 3) : Term two ℕ)).2
      simpa [word_add, word_var] using this
    refine ⟨by simp [w], ?_, by simp [w], h1, .var 4, rfl, ?_⟩
    · intro k h k4
      interval_cases k <;> simp [w]
    · intro w₁ w₂ k₁ k₂ e
      -- unique reading
      have e' : [plus, v 2, v 3] ++ [v 4] = w₁ ++ w₂ := (List.cons.inj e).2
      have := flatten_inj 2 ![w₁, w₂] ![[plus, v 2, v 3], [v 4]]
        (by intro i; fin_cases i <;> assumption)
        (by intro i; fin_cases i; exacts [h1, .var 4])
        (by simpa [List.ofFn_succ] using e'.symm)
      exact ⟨congrFun this 0, congrFun this 1⟩
  · intro l r
    have hl : (word l).1 = [times, times, v 0, v 1, v 2] := by simp [l, word_mul, word_var]
    have hr : (word r).1 = [times, v 0, times, v 1, v 2] := by simp [r, word_mul, word_var]
    have vl : value (A := onInt (· + ·) (· - ·)) (fun _ => (1 : ℤ)) l = (-1 : ℤ) := by
      change ((1 : ℤ) - 1) - 1 = -1
      norm_num
    have vr : value (A := onInt (· + ·) (· - ·)) (fun _ => (1 : ℤ)) r = (1 : ℤ) := by
      change (1 : ℤ) - (1 - 1) = 1
      norm_num
    refine ⟨hl, hr, ?_, fun a => Int.mul_assoc (a 0) (a 1) (a 2), fun h => ?_, vl, vr⟩
    · intro e
      rw [e, hr] at hl
      simp [times, v] at hl
    · have := vl.symm.trans ((h fun _ => (1 : ℤ)).trans vr)
      exact absurd this (by norm_num)
end Example

end Arche.Lessons.First.W2Laws.Reading
