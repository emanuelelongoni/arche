import Arche.Lessons.TruthInStructures.Games

/-! `logic.proof-theory.false-finite.witness`: every second element of a line. Formulas and their truth
are those of `logic.models.games`: relation symbols, equality, variables counted from the front. -/
namespace Arche.Lessons.ProofTheory.FalseFinite

open TruthInStructures.Games

/-! ### The claim -/

/-- The additional relation symbol, with one argument. -/
inductive NewRel : ℕ → Type
  | P : NewRel 1

/-- The symbols of `R` and the additional `P`. -/
abbrev WithP (R : ℕ → Type) (l : ℕ) : Type := R l ⊕ NewRel l

/-- Forget `P`. -/
def forget {R : ℕ → Type} {M : Type} (I : Interp (WithP R) M) : Interp R M := fun l r => I l (.inl r)

/-- The relation `P` of a structure. -/
def isP {R : ℕ → Type} {M : Type} (I : Interp (WithP R) M) (x : M) : Prop := I 1 (.inr .P) fun _ => x

/-- All sentences of `T` are true. -/
def Models {R : ℕ → Type} {M : Type} (I : Interp R M) (T : Set (Form R 0)) : Prop :=
  ∀ p ∈ T, holds I p Fin.elim0

/-- Two finite models of `T` with the same elements that agree in all symbols except `P` agree in `P`. -/
def Determined {R : ℕ → Type} (T : Set (Form (WithP R) 0)) : Prop :=
  ∀ (M : Type) [Finite M] [Nonempty M] (I J : Interp (WithP R) M), Models I T → Models J T →
    forget I = forget J → ∀ x, isP I x ↔ isP J x

/-- `ψ` defines `P` in all finite models of `T`. -/
def Defines {R : ℕ → Type} (T : Set (Form (WithP R) 0)) (ψ : Form R 1) : Prop :=
  ∀ (M : Type) [Finite M] [Nonempty M] (I : Interp (WithP R) M), Models I T →
    ∀ x, isP I x ↔ holds (forget I) ψ fun _ => x

/-- The claim `logic.proof-theory.false-finite` for languages of relation symbols. -/
def Claim : Prop := ∀ (R : ℕ → Type) (T : Set (Form (WithP R) 0)), T.Finite → Determined T →
  ∃ ψ : Form R 1, Defines T ψ

/-! ### The sentences -/

section Syntax
variable {R : ℕ → Type} {M : Type} {k : ℕ}
def imp (p q : Form R k) : Form R k := .neg (.conj p (.neg q))
def all (p : Form R (k+1)) : Form R k := .neg (.ex (.neg p))
def less (i j : Fin k) : Form (WithP OrderSym) k := .rel (l := 2) (.inl .lt) ![i, j]
def inP (i : Fin k) : Form (WithP OrderSym) k := .rel (l := 1) (.inr .P) fun _ => i

variable (I : Interp R M) (a : Fin k → M)
@[simp] lemma holds_imp (p q : Form R k) : holds I (imp p q) a ↔ (holds I p a → holds I q a) := by
  simp [imp, holds]
@[simp] lemma holds_all (p : Form R (k+1)) :
    holds I (all p) a ↔ ∀ x, holds I p (Fin.cons x a) := by
  simp [all, holds]
end Syntax

/-- The order of a structure. -/
def lt {M : Type} (I : Interp (WithP OrderSym) M) (x y : M) : Prop := I 2 (.inl .lt) ![x, y]

section
variable {M : Type} {k : ℕ} (I : Interp (WithP OrderSym) M) (a : Fin k → M)
@[simp] lemma holds_less (i j : Fin k) : holds I (less i j) a ↔ lt I (a i) (a j) := by
  rw [less, holds, lt]
  apply iff_of_eq
  congr 1
  funext x
  fin_cases x <;> rfl
@[simp] lemma holds_inP (i : Fin k) : holds I (inP i) a ↔ isP I (a i) := Iff.rfl
end

/-- `¬ x < x`. -/
def irreflexive : Form (WithP OrderSym) 0 := all (.neg (less 0 0))
/-- `x < y` and `y < z` give `x < z`. -/
def transitive : Form (WithP OrderSym) 0 := all (all (all (imp (less 2 1) (imp (less 1 0) (less 2 0)))))
/-- If neither `x < y` nor `y < x`, then `x = y`. -/
def total : Form (WithP OrderSym) 0 :=
  all (all (imp (.neg (less 1 0)) (imp (.neg (less 0 1)) (.eq 1 0))))
/-- An element without a smaller one is in `P`. -/
def firstInP : Form (WithP OrderSym) 0 := all (imp (.neg (.ex (less 0 1))) (inP 0))
/-- Of two neighbours `x < y` at least one is in `P`. -/
def neighboursOne : Form (WithP OrderSym) 0 :=
  all (all (imp (less 1 0) (imp (.neg (.ex (.conj (less 2 0) (less 0 1))))
    (imp (.neg (inP 1)) (inP 0)))))
/-- Of two neighbours `x < y` not both are in `P`. -/
def neighboursNotBoth : Form (WithP OrderSym) 0 :=
  all (all (imp (less 1 0) (imp (.neg (.ex (.conj (less 2 0) (less 0 1))))
    (.neg (.conj (inP 1) (inP 0))))))

/-- The finite set `T` of the witness. -/
def T : Set (Form (WithP OrderSym) 0) :=
  {irreflexive, transitive, total, firstInP, neighboursOne, neighboursNotBoth}

/-- What `T` says. -/
structure Line {M : Type} (lt : M → M → Prop) (P : M → Prop) : Prop where
  irrefl : ∀ x, ¬ lt x x
  trans : ∀ x y z, lt x y → lt y z → lt x z
  total : ∀ x y, ¬ lt x y → ¬ lt y x → x = y
  first : ∀ x, (¬ ∃ y, lt y x) → P x
  neighbours : ∀ x y, lt x y → (¬ ∃ z, lt x z ∧ lt z y) → (P y ↔ ¬ P x)

lemma models_T {M : Type} (I : Interp (WithP OrderSym) M) : Models I T ↔ Line (lt I) (isP I) := by
  have h1 : holds I irreflexive Fin.elim0 ↔ ∀ x, ¬ lt I x x := by
    simp [irreflexive, holds]
  have h2 : holds I transitive Fin.elim0 ↔ ∀ x y z, lt I x y → lt I y z → lt I x z := by
    simp [transitive]; rfl
  have h3 : holds I total Fin.elim0 ↔ ∀ x y, ¬ lt I x y → ¬ lt I y x → x = y := by
    simp [total, holds]
  have h4 : holds I firstInP Fin.elim0 ↔ ∀ x, (¬ ∃ y, lt I y x) → isP I x := by
    simp [firstInP, holds]
  have h5 : holds I neighboursOne Fin.elim0 ↔ ∀ x y, lt I x y →
      (¬ ∃ z, lt I x z ∧ lt I z y) → ¬ isP I x → isP I y := by
    simp [neighboursOne, holds]; rfl
  have h6 : holds I neighboursNotBoth Fin.elim0 ↔ ∀ x y, lt I x y →
      (¬ ∃ z, lt I x z ∧ lt I z y) → ¬ (isP I x ∧ isP I y) := by
    simp [neighboursNotBoth, holds]; rfl
  simp only [Models, T, Set.mem_insert_iff, Set.mem_singleton_iff, forall_eq_or_imp, forall_eq,
    h1, h2, h3, h4, h5, h6]
  constructor
  · rintro ⟨a, b, c, d, e, f⟩
    exact ⟨a, b, c, d, fun x y h n => ⟨fun q p => f x y h n ⟨p, q⟩, e x y h n⟩⟩
  · rintro ⟨a, b, c, d, e⟩
    exact ⟨a, b, c, d, fun x y h n => (e x y h n).2, fun x y h n q => (e x y h n).1 q.2 q.1⟩

/-! ### In a finite model `P` is determined -/

/-- In a finite line `P` consists of the first, third, fifth, … element: those with an even number of
elements before them. -/
theorem odd_places {M : Type} [Finite M] {lt : M → M → Prop} {P : M → Prop} (h : Line lt P) (x : M) :
    P x ↔ Even {y | lt y x}.ncard := by
  have wf : WellFounded lt := by
    have : IsTrans M lt := ⟨h.trans⟩
    have : Std.Irrefl lt := ⟨h.irrefl⟩
    exact Finite.wellFounded_of_trans_of_irrefl lt
  have wf' : WellFounded fun a b => lt b a := by
    have : IsTrans M fun a b => lt b a := ⟨fun a b c p q => h.trans _ _ _ q p⟩
    have : Std.Irrefl fun a b => lt b a := ⟨h.irrefl⟩
    exact Finite.wellFounded_of_trans_of_irrefl _
  induction x using wf.induction with
  | _ x ih =>
  by_cases e : ∃ y, lt y x
  · -- the neighbour before `x`
    obtain ⟨y, hy, hm⟩ := wf'.has_min {y | lt y x} e
    have no : ¬ ∃ z, lt y z ∧ lt z x := fun ⟨z, h1, h2⟩ => hm z h2 h1
    have eq : {z | lt z x} = insert y {z | lt z y} := by
      ext z
      constructor
      · intro hz
        by_cases hzy : lt z y
        · exact .inr hzy
        · exact .inl (h.total _ _ hzy (hm z hz))
      · rintro (rfl | hz)
        · exact hy
        · exact h.trans _ _ _ hz hy
    have i : P y ↔ Even {z | lt z y}.ncard := ih y hy
    rw [h.neighbours y x hy no, i, eq,
      Set.ncard_insert_of_notMem (h.irrefl y) (Set.toFinite _), Nat.even_add_one]
  · have : {y | lt y x} = ∅ := Set.eq_empty_of_forall_notMem fun y hy => e ⟨y, hy⟩
    simp [this, h.first x e]

theorem determined : Determined T := by
  intro M _ _ I J hI hJ e x
  have : lt I = lt J := by
    funext a b
    exact congrFun (congrFun (congrFun e 2) OrderSym.lt) ![a, b]
  rw [odd_places ((models_T I).1 hI), odd_places ((models_T J).1 hJ), this]

/-! ### There is no definition -/

/-- An order with a relation `P`. -/
def structureOf (M : Type) [LinearOrder M] (P : M → Prop) : Interp (WithP OrderSym) M
  | l, .inl r => orderRel M l r
  | _, .inr .P => fun v => P (v 0)

lemma lt_structureOf {M : Type} [LinearOrder M] (P : M → Prop) (x y : M) :
    lt (structureOf M P) x y ↔ x < y := Iff.rfl

/-- The chain `0 < 1 < ⋯ < m-1` with `P` for the first, third, … element. -/
lemma chain (m : ℕ) : Models (structureOf (Fin m) fun x => Even x.val) T := by
  rw [models_T]
  refine ⟨fun x => lt_irrefl x, fun x y z => lt_trans, fun x y h1 h2 => ?_, fun x h => ?_,
    fun x y h n => ?_⟩
  · exact le_antisymm (not_lt.1 h2) (not_lt.1 h1)
  · change Even x.val
    have : x.val = 0 := by
      by_contra h0
      exact h ⟨⟨0, by omega⟩, Fin.lt_def.2 (Nat.pos_of_ne_zero h0)⟩
    simp [this]
  · change Even y.val ↔ ¬ Even x.val
    have h : x.val < y.val := h
    have : y.val = x.val + 1 := by
      by_contra h0
      exact n ⟨⟨x.val+1, by omega⟩, Fin.lt_def.2 (by simp), Fin.lt_def.2 (by simp; omega)⟩
    rw [this, Nat.even_add_one]

/-- The sentence "the last element does not satisfy `ψ`". -/
def lastNot (ψ : Form OrderSym 1) : Form OrderSym 0 :=
  .ex (.conj (.neg (.ex (.rel (l := 2) .lt ![1, 0]))) (.neg ψ))

/-- If `ψ` defines `P`, this sentence says that the number of elements is even. -/
lemma even_length {ψ : Form OrderSym 1} (h : Defines T ψ) {m : ℕ} (hm : 0 < m) :
    holds (orderRel (Fin m)) (lastNot ψ) Fin.elim0 ↔ Even m := by
  have : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  have d (x : Fin m) : Even x.val ↔ holds (orderRel (Fin m)) ψ fun _ => x := h (Fin m) _ (chain m) x
  have c (x : Fin m) : (Fin.cons x Fin.elim0 : Fin 1 → Fin m) = fun _ => x := by
    funext i
    rw [Fin.fin_one_eq_zero i]
    rfl
  have last (x : Fin m) : (¬ ∃ y, x < y) ↔ x.val = m - 1 := by
    constructor
    · intro n
      by_contra h0
      exact n ⟨⟨m-1, by omega⟩, Fin.lt_def.2 (by simp; omega)⟩
    · rintro e ⟨y, hy⟩
      have := Fin.lt_def.1 hy
      omega
  have key : holds (orderRel (Fin m)) (lastNot ψ) Fin.elim0 ↔
      ∃ x : Fin m, (¬ ∃ y, x < y) ∧ ¬ Even x.val := by
    simp only [lastNot, holds, c, d]
    rfl
  rw [key]
  constructor
  · rintro ⟨x, h1, h2⟩
    have := (last x).1 h1
    rw [show m = x.val + 1 by omega, Nat.even_add_one]
    exact h2
  · intro e
    refine ⟨⟨m-1, by omega⟩, (last _).2 rfl, ?_⟩
    rw [show m = (m - 1) + 1 by omega, Nat.even_add_one] at e
    exact e

theorem no_definition : ¬ ∃ ψ, Defines T ψ := by
  rintro ⟨ψ, h⟩
  exact noParity ⟨lastNot ψ, fun _ hm => even_length h hm⟩

/-- logic.proof-theory.false-finite.witness: the finite set `T` satisfies the hypothesis of the claim,
no formula without `P` defines `P` in its finite models, and so the claim is false. -/
theorem false_finite :
    T.Finite ∧ Determined T ∧ (¬ ∃ ψ, Defines T ψ) ∧ ¬ Claim := by
  have fin : T.Finite := by simp [T]
  exact ⟨fin, determined, no_definition, fun h => no_definition (h _ T fin determined)⟩

/-! ### What is true -/

/-- logic.proof-theory.false-finite.witness, "What is true": in the order of the integers placed after
the natural numbers the models of `T` are given by exactly two relations `P`. They agree on the natural
numbers and are complementary on the integers. -/
theorem infinite_model (P : ℕ ⊕ₗ ℤ → Prop) :
    Models (structureOf (ℕ ⊕ₗ ℤ) P) T ↔
      (∀ n : ℕ, P (Sum.inlₗ n) ↔ Even n) ∧
      ((∀ z : ℤ, P (Sum.inrₗ z) ↔ Even z) ∨ ∀ z : ℤ, P (Sum.inrₗ z) ↔ ¬ Even z) := by
  rw [models_T]
  change Line (fun x y : ℕ ⊕ₗ ℤ => x < y) P ↔ _
  constructor
  · intro h
    have nat (n : ℕ) : P (Sum.inlₗ (n+1)) ↔ ¬ P (Sum.inlₗ n) := by
      refine h.neighbours _ _ (Sum.Lex.inl_lt_inl_iff.2 (Nat.lt_succ_self n)) ?_
      rintro ⟨z, h1, h2⟩
      rcases z with z | z
      · have h1 := Sum.Lex.inl_lt_inl_iff.1 h1
        have h2 := Sum.Lex.inl_lt_inl_iff.1 h2
        omega
      · exact Sum.Lex.not_inr_lt_inl h2
    have int (n : ℤ) : P (Sum.inrₗ (n+1)) ↔ ¬ P (Sum.inrₗ n) := by
      refine h.neighbours _ _ (Sum.Lex.inr_lt_inr_iff.2 (Int.lt_succ n)) ?_
      rintro ⟨z, h1, h2⟩
      rcases z with z | z
      · exact Sum.Lex.not_inr_lt_inl h1
      · have h1 := Sum.Lex.inr_lt_inr_iff.1 h1
        have h2 := Sum.Lex.inr_lt_inr_iff.1 h2
        omega
    have all (z : ℤ) : P (Sum.inrₗ z) ↔ (P (Sum.inrₗ 0) ↔ Even z) := by
      induction z using Int.induction_on with
      | zero => simp
      | succ n ih => rw [int, ih, Int.even_add_one]; tauto
      | pred n ih =>
        have := int (-(n:ℤ) - 1)
        rw [sub_add_cancel, ih] at this
        have e : Even (-(n:ℤ)) ↔ ¬ Even (-(n:ℤ) - 1) := by
          rw [← Int.even_add_one, sub_add_cancel]
        tauto
    refine ⟨fun n => ?_, ?_⟩
    · induction n with
      | zero =>
        refine iff_of_true (h.first _ ?_) (by simp)
        rintro ⟨z | z, hz⟩
        · exact absurd (Sum.Lex.inl_lt_inl_iff.1 hz) (Nat.not_lt_zero _)
        · exact Sum.Lex.not_inr_lt_inl hz
      | succ n ih => rw [nat, ih, Nat.even_add_one]
    · by_cases h0 : P (Sum.inrₗ 0)
      · exact .inl fun z => by rw [all z]; tauto
      · exact .inr fun z => by rw [all z]; tauto
  · rintro ⟨hn, hz⟩
    refine ⟨fun x => lt_irrefl x, fun x y z => lt_trans, fun x y h1 h2 => ?_, fun x h => ?_,
      fun x y h n => ?_⟩
    · exact le_antisymm (not_lt.1 h2) (not_lt.1 h1)
    · rcases x with x | x
      · refine (hn x).2 ?_
        have : x = 0 := by
          by_contra h0
          exact h ⟨Sum.inlₗ 0, Sum.Lex.inl_lt_inl_iff.2 (Nat.pos_of_ne_zero h0)⟩
        simp [this]
      · exact (h ⟨Sum.inrₗ (x-1), Sum.Lex.inr_lt_inr_iff.2 (by omega)⟩).elim
    · rcases x with x | x <;> rcases y with y | y
      · have h := Sum.Lex.inl_lt_inl_iff.1 h
        have : y = x + 1 := by
          by_contra h0
          exact n ⟨Sum.inlₗ (x+1), Sum.Lex.inl_lt_inl_iff.2 (by omega),
            Sum.Lex.inl_lt_inl_iff.2 (by omega)⟩
        refine (hn y).trans (Iff.trans ?_ (not_congr (hn x)).symm)
        rw [this, Nat.even_add_one]
      · exact (n ⟨Sum.inlₗ (x+1), Sum.Lex.inl_lt_inl_iff.2 (by omega), Sum.Lex.inl_lt_inr _ _⟩).elim
      · exact (Sum.Lex.not_inr_lt_inl h).elim
      · have h := Sum.Lex.inr_lt_inr_iff.1 h
        have : y = x + 1 := by
          by_contra h0
          exact n ⟨Sum.inrₗ (x+1), Sum.Lex.inr_lt_inr_iff.2 (by omega),
            Sum.Lex.inr_lt_inr_iff.2 (by omega)⟩
        have e : Even y ↔ ¬ Even x := by rw [this, Int.even_add_one]
        rcases hz with hz | hz
        · exact (hz y).trans (e.trans (not_congr (hz x)).symm)
        · exact (hz y).trans ((not_congr e).trans (not_congr (hz x)).symm)

/-- So `P` is not determined by the order in all models of `T`. -/
theorem not_determined_infinite : ∃ I J : Interp (WithP OrderSym) (ℕ ⊕ₗ ℤ),
    Models I T ∧ Models J T ∧ forget I = forget J ∧ ∃ x, isP I x ∧ ¬ isP J x := by
  let P : ℕ ⊕ₗ ℤ → Prop := fun x => Sum.elim (fun n : ℕ => Even n) (fun z : ℤ => Even z) (ofLex x)
  let Q : ℕ ⊕ₗ ℤ → Prop := fun x => Sum.elim (fun n : ℕ => Even n) (fun z : ℤ => ¬ Even z) (ofLex x)
  refine ⟨structureOf _ P, structureOf _ Q, (infinite_model P).2 ⟨fun _ => Iff.rfl, .inl fun _ => Iff.rfl⟩,
    (infinite_model Q).2 ⟨fun _ => Iff.rfl, .inr fun _ => Iff.rfl⟩, rfl, Sum.inrₗ 0, ?_, ?_⟩
  · exact (show Even (0:ℤ) by simp)
  · exact (show ¬ ¬ Even (0:ℤ) by simp)

end Arche.Lessons.ProofTheory.FalseFinite
