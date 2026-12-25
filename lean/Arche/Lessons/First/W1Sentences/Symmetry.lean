import Arche.Lessons.First.W1Sentences.Semantics
import Mathlib.Analysis.Complex.Basic
import Mathlib.NumberTheory.SumFourSquares
import Mathlib.Tactic

/-!
Certificates for `logic.sentences.isomorphism.proof`, `logic.sentences.invariant.proof`,
`logic.sentences.false-invariant.witness` and `logic.sentences.eg-symmetries`.
-/

namespace Arche.Lessons.First.W1Sentences.Symmetry

open Function Syntax Semantics

universe u v w w'
variable {L : Language.{u, v}} {M : Type w} {N : Type w'}

/-! ### Isomorphisms -/

/-- An isomorphism of structures. The condition for constants is the case `k = 0` of `map_fn`. -/
structure IsIso (S : Str L M) (T : Str L N) (h : M → N) : Prop where
  bij : Bijective h
  map_fn : ∀ {k : ℕ} (f : L.Fn k) (m : Fin k → M), h (S.fn f m) = T.fn f fun i => h (m i)
  map_rel : ∀ {k : ℕ} (R : L.Rel k) (m : Fin k → M), m ∈ S.rel R ↔ (fun i => h (m i)) ∈ T.rel R

/-- logic.sentences.isomorphism.proof, step 1. -/
theorem value_iso {S : Str L M} {T : Str L N} {h : M → N} (hh : IsIso S T h) (t : Term L)
    (a : ℕ → M) : h (t.value S a) = t.value T (h ∘ a) := by
  induction t with
  | var x => rfl
  | app f t ih =>
    simp only [Term.value]
    rw [hh.map_fn]
    exact congrArg (T.fn f) (funext ih)

/-- logic.sentences.isomorphism.proof, steps 2 and 3, for assignments. -/
theorem holds_iso {S : Str L M} {T : Str L N} {h : M → N} (hh : IsIso S T h) (φ : Formula L)
    (a : ℕ → M) : φ.Holds S a ↔ φ.Holds T (h ∘ a) := by
  induction φ generalizing a with
  -- step 2
  | bot => exact Iff.rfl
  | eq s t =>
    simp only [Formula.Holds, ← value_iso hh]
    exact hh.bij.injective.eq_iff.symm
  | rel R t =>
    simp only [Formula.Holds, ← value_iso hh]
    exact hh.map_rel R _
  | and φ ψ ih₁ ih₂ => exact and_congr (ih₁ a) (ih₂ a)
  | or φ ψ ih₁ ih₂ => exact or_congr (ih₁ a) (ih₂ a)
  | imp φ ψ ih₁ ih₂ => exact imp_congr (ih₁ a) (ih₂ a)
  -- step 3
  | all x φ ih =>
    have h1 : ∀ m, φ.Holds S (update a x m) ↔ φ.Holds T (update (h ∘ a) x (h m)) := fun m => by
      rw [ih, comp_update]
    exact (forall_congr' h1).trans
      (hh.bij.surjective.forall (p := fun n => φ.Holds T (update (h ∘ a) x n))).symm
  | ex x φ ih =>
    have h1 : ∀ m, φ.Holds S (update a x m) ↔ φ.Holds T (update (h ∘ a) x (h m)) := fun m => by
      rw [ih, comp_update]
    exact (exists_congr h1).trans
      (hh.bij.surjective.exists (p := fun n => φ.Holds T (update (h ∘ a) x n))).symm

/-- **logic.sentences.isomorphism.proof.** For `φ(x₁, …, x_k)` with different variables, and all
`m₁, …, m_k`; and the same sentences are true in both structures. -/
theorem isomorphism [Nonempty M] {S : Str L M} {T : Str L N} {h : M → N} (hh : IsIso S T h)
    (φ : Formula L) :
    (∀ (k : ℕ) (x : Fin k → ℕ), Injective x → φ.free ⊆ Set.range x → ∀ m : Fin k → M,
      (HoldsAt S φ x m ↔ HoldsAt T φ x (h ∘ m))) ∧
    (φ.free = ∅ → ((∀ a, φ.Holds S a) ↔ ∀ b, φ.Holds T b)) := by
  refine ⟨fun k x hx hφ m => ?_, fun h0 => ?_⟩
  · obtain ⟨a, ha⟩ := exists_assignment hx m
    have h1 : HoldsAt T φ x (h ∘ m) ↔ φ.Holds T (h ∘ a) :=
      holdsAt_iff T hφ fun i => congrArg h (ha i)
    exact (holdsAt_iff S hφ ha).trans ((holds_iso hh φ a).trans h1.symm)
  · have key : ∀ (a : ℕ → M) (b : ℕ → N), φ.Holds S a ↔ φ.Holds T b := fun a b =>
      (holds_iso hh φ a).trans (free_variables T φ fun x hx => by simp [h0] at hx)
    exact ⟨fun H b => (key (fun _ => Classical.arbitrary M) b).1 (H _),
      fun H a => (key a (h ∘ a)).2 (H _)⟩

/-! ### Definable sets -/

/-- `D ⊆ M^k` is definable: a formula `φ(x₁, …, x_k)` picks out its elements. -/
def Definable (S : Str L M) {k : ℕ} (D : Set (Fin k → M)) : Prop :=
  ∃ (φ : Formula L) (x : Fin k → ℕ), Injective x ∧ φ.free ⊆ Set.range x ∧
    ∀ m, m ∈ D ↔ HoldsAt S φ x m

/-- `D ⊆ M^k` is definable with parameters from `A`: there are a formula
`φ(x₁, …, x_k, y₁, …, y_l)`, whose variables are listed by `x`, and `b₁, …, b_l ∈ A`. -/
def DefinableFrom (S : Str L M) (A : Set M) {k : ℕ} (D : Set (Fin k → M)) : Prop :=
  ∃ (l : ℕ) (φ : Formula L) (x : Fin (k + l) → ℕ) (b : Fin l → M),
    Injective x ∧ φ.free ⊆ Set.range x ∧ (∀ j, b j ∈ A) ∧
      ∀ m, m ∈ D ↔ HoldsAt S φ x (Fin.append m b)

/-- Definable without parameters is the case `l = 0`. -/
theorem Definable.from {S : Str L M} {k : ℕ} {D : Set (Fin k → M)} (h : Definable S D)
    (A : Set M) : DefinableFrom S A D := by
  obtain ⟨φ, x, hx, hφ, hD⟩ := h
  refine ⟨0, φ, x, Fin.elim0, hx, hφ, fun j => j.elim0, fun m => ?_⟩
  rw [hD, Fin.append_right_nil m _ rfl]
  rfl

/-- **logic.sentences.invariant.proof.** An automorphism that fixes the parameters respects every set
that is definable from them. -/
theorem invariant [Nonempty M] {S : Str L M} {A : Set M} {k : ℕ} {D : Set (Fin k → M)}
    (hD : DefinableFrom S A D) {h : M → M} (hh : IsIso S S h) (hA : ∀ b ∈ A, h b = b)
    (m : Fin k → M) : m ∈ D ↔ (fun i => h (m i)) ∈ D := by
  obtain ⟨l, φ, x, b, hx, hφ, hb, H⟩ := hD
  have h1 := (isomorphism hh φ).1 (k + l) x hx hφ (Fin.append m b)
  have h2 : h ∘ Fin.append m b = Fin.append (fun i => h (m i)) b := by
    funext i
    refine Fin.addCases (fun i => ?_) (fun j => ?_) i
    · simp
    · simp [hA _ (hb j)]
  rw [H, H, h1, h2]

/-- A subset of `M` is a set of lists with one entry. -/
def DefinableSet (S : Str L M) (D : Set M) : Prop := Definable S {m : Fin 1 → M | m 0 ∈ D}

/-- The same with one variable and assignments. -/
theorem definableSet_iff [Nonempty M] (S : Str L M) (D : Set M) :
    DefinableSet S D ↔ ∃ (φ : Formula L) (x : ℕ), φ.free ⊆ {x} ∧
      ∀ a : ℕ → M, a x ∈ D ↔ φ.Holds S a := by
  constructor
  · rintro ⟨φ, x, -, hφ, H⟩
    have hr : Set.range x = {x 0} := Set.range_unique
    refine ⟨φ, x 0, hr ▸ hφ, fun a => ?_⟩
    refine (H fun _ => a (x 0)).trans (holdsAt_iff S hφ fun i => ?_)
    rw [Subsingleton.elim i 0]
  · rintro ⟨φ, x, hφ, H⟩
    have hφ' : φ.free ⊆ Set.range fun _ : Fin 1 => x := fun y hy => ⟨0, (hφ hy).symm⟩
    refine ⟨φ, fun _ => x, injective_of_subsingleton _, hφ', fun m => ?_⟩
    have h1 := holdsAt_iff S (x := fun _ : Fin 1 => x) (m := m) hφ' (a := fun _ => m 0)
      fun i => by rw [Subsingleton.elim i 0]
    exact (H fun _ => m 0).trans h1.symm

/-- `logic.sentences.invariant` for subsets of `M` and no parameters. -/
theorem invariant_set [Nonempty M] {S : Str L M} {D : Set M} (hD : DefinableSet S D) {h : M → M}
    (hh : IsIso S S h) (m : M) : m ∈ D ↔ h m ∈ D :=
  invariant (hD.from ∅) hh (fun _ hb => hb.elim) fun _ => m

/-! ### The language of orders -/

/-- The only symbol of the language of orders: `<`, with two places. -/
inductive OrdRel : ℕ → Type
  | lt : OrdRel 2

def Ord : Language where
  Fn _ := Empty
  Rel := OrdRel

/-- A set with a relation `<` as a structure. -/
def ordStr (X : Type) [LT X] : Str Ord X where
  fn f := f.elim
  rel | .lt => {m | m 0 < m 1}

/-- The formula `x < y`. -/
def ltF (x y : ℕ) : Formula Ord := .rel OrdRel.lt ![.var x, .var y]

theorem holds_ltF {X : Type} [LT X] (x y : ℕ) (a : ℕ → X) :
    (ltF x y).Holds (ordStr X) a ↔ a x < a y := Iff.rfl

theorem free_ltF (x y : ℕ) : (ltF x y).free = {x, y} := by
  ext z
  simp only [ltF, Formula.free, Set.mem_ofPred_eq, Fin.exists_fin_two]
  rfl

theorem ord_iso_iff {X Y : Type} [LT X] [LT Y] {h : X → Y} :
    IsIso (ordStr X) (ordStr Y) h ↔ Bijective h ∧ ∀ m n, m < n ↔ h m < h n := by
  constructor
  · exact fun hh => ⟨hh.bij, fun m n => hh.map_rel OrdRel.lt ![m, n]⟩
  · rintro ⟨h1, h2⟩
    refine ⟨h1, fun f => f.elim, fun R m => ?_⟩
    cases R
    exact h2 (m 0) (m 1)

/-- "Between any two elements there is a third", with the variables `0, 1, 2`. -/
def dense : Formula Ord := .all 0 (.all 1 (.imp (ltF 0 1) (.ex 2 (.and (ltF 0 2) (ltF 2 1)))))

/-- The example at the end of `logic.sentences.isomorphism`: `dense` is a sentence that is true in `ℚ`
and false in `ℤ`, and so the two are not isomorphic as ordered sets. -/
theorem int_rat_not_isomorphic :
    dense.free = ∅ ∧ (∀ a, dense.Holds (ordStr ℚ) a) ∧ (∀ a, ¬ dense.Holds (ordStr ℤ) a) ∧
      ¬ ∃ h : ℤ → ℚ, IsIso (ordStr ℤ) (ordStr ℚ) h := by
  have h0 : dense.free = ∅ := by
    ext z
    simp only [dense, Formula.free, free_ltF, Set.mem_sdiff, Set.mem_union, Set.mem_insert_iff,
      Set.mem_singleton_iff, Set.mem_empty_iff_false, iff_false]
    tauto
  have hQ : ∀ a, dense.Holds (ordStr ℚ) a := by
    intro a m n
    simp only [Formula.Holds, holds_ltF]
    intro h
    obtain ⟨r, h1, h2⟩ := exists_between (show m < n by simpa using h)
    exact ⟨r, by simpa using h1, by simpa using h2⟩
  have hZ : ∀ a, ¬ dense.Holds (ordStr ℤ) a := by
    intro a h
    have h1 := h 0 1
    simp only [Formula.Holds, holds_ltF] at h1
    obtain ⟨r, h2, h3⟩ := h1 (by simp)
    have h4 : (0 : ℤ) < r := by simpa using h2
    have h5 : r < 1 := by simpa using h3
    omega
  refine ⟨h0, hQ, hZ, ?_⟩
  rintro ⟨h, hh⟩
  exact hZ (fun _ => 0) (((isomorphism hh dense).2 h0).2 hQ _)

/-! ### More sets of numbers than formulas -/

/-- logic.sentences.false-invariant.witness: the only automorphism of `ℕ` with `<` is the identity. -/
theorem nat_rigid {h : ℕ → ℕ} (hh : IsIso (ordStr ℕ) (ordStr ℕ) h) : h = id := by
  classical
  obtain ⟨hb, hlt⟩ := ord_iso_iff.1 hh
  by_contra hne
  have hex : ∃ n, h n ≠ n := by
    by_contra H
    push Not at H
    exact hne (funext H)
  obtain ⟨n, hn, hmin⟩ : ∃ n, h n ≠ n ∧ ∀ m < n, h m = m :=
    ⟨Nat.find hex, Nat.find_spec hex, fun m hm => not_not.1 (Nat.find_min hex hm)⟩
  -- all smaller numbers are values of `h` at themselves
  have h1 : n < h n := by
    rcases lt_trichotomy (h n) n with h2 | h2 | h2
    · exact absurd (hb.injective (hmin _ h2)) hn
    · exact absurd h2 hn
    · exact h2
  obtain ⟨m, hm⟩ := hb.surjective n
  have h2 : n < m := by
    rcases lt_trichotomy m n with h3 | h3 | h3
    · exact absurd ((hmin m h3).symm.trans hm) h3.ne
    · exact absurd (h3 ▸ hm) hn
    · exact h3
  have h3 : h n < h m := (hlt n m).1 h2
  omega

/-- A term of the language of orders is a variable. -/
def name : Term Ord → ℕ
  | .var x => x
  | .app f _ => f.elim

theorem name_injective : Injective name := by
  intro s t h
  cases s with
  | app f _ => exact f.elim
  | var x =>
    cases t with
    | app f _ => exact f.elim
    | var y => exact congrArg Term.var h

/-- A formula of the language of orders as a finite string of signs from the countable supply `ℕ`. -/
def write : Formula Ord → List ℕ
  | .bot => [0]
  | .eq s t => [1, name s, name t]
  | .rel .lt t => [2, name (t 0), name (t 1)]
  | .and φ ψ => 3 :: (write φ ++ write ψ)
  | .or φ ψ => 4 :: (write φ ++ write ψ)
  | .imp φ ψ => 5 :: (write φ ++ write ψ)
  | .all x φ => 6 :: x :: write φ
  | .ex x φ => 7 :: x :: write φ

/-- The string can be read in only one way, even if more signs follow. -/
theorem write_append : ∀ (φ ψ : Formula Ord) (r r' : List ℕ),
    write φ ++ r = write ψ ++ r' → φ = ψ ∧ r = r' := by
  intro φ
  induction φ with
  | bot =>
    intro ψ r r' h
    cases ψ with
    | bot => simpa [write] using h
    | rel R t => cases R; simp [write] at h
    | _ => simp [write] at h
  | eq s t =>
    intro ψ r r' h
    cases ψ with
    | eq s' t' =>
      simp only [write, List.cons_append, List.nil_append, List.cons.injEq, true_and] at h
      exact ⟨by rw [name_injective h.1, name_injective h.2.1], h.2.2⟩
    | rel R t => cases R; simp [write] at h
    | _ => simp [write] at h
  | rel R t =>
    cases R
    intro ψ r r' h
    cases ψ with
    | rel R' t' =>
      cases R'
      simp only [write, List.cons_append, List.nil_append, List.cons.injEq, true_and] at h
      refine ⟨congrArg _ (funext fun i => ?_), h.2.2⟩
      fin_cases i
      · exact name_injective h.1
      · exact name_injective h.2.1
    | _ => simp [write] at h
  | and φ₁ φ₂ ih₁ ih₂ | or φ₁ φ₂ ih₁ ih₂ | imp φ₁ φ₂ ih₁ ih₂ =>
    intro ψ r r' h
    cases ψ with
    | and ψ₁ ψ₂ | or ψ₁ ψ₂ | imp ψ₁ ψ₂ =>
      first
      | (simp [write] at h; done)
      | (simp only [write, List.cons_append, List.append_assoc, List.cons.injEq, true_and] at h
         obtain ⟨rfl, h1⟩ := ih₁ _ _ _ h
         obtain ⟨rfl, h2⟩ := ih₂ _ _ _ h1
         exact ⟨rfl, h2⟩)
    | rel R t => cases R; simp [write] at h
    | _ => simp [write] at h
  | all x φ ih | ex x φ ih =>
    intro ψ r r' h
    cases ψ with
    | all y ψ | ex y ψ =>
      first
      | (simp [write] at h; done)
      | (simp only [write, List.cons_append, List.cons.injEq, true_and] at h
         obtain ⟨rfl, h1⟩ := h
         obtain ⟨rfl, h2⟩ := ih _ _ _ h1
         exact ⟨rfl, h2⟩)
    | rel R t => cases R; simp [write] at h
    | _ => simp [write] at h

/-- There are only countably many formulas in the language of orders. -/
theorem formulas_countable : Countable (Formula Ord) :=
  Injective.countable (f := write) fun φ ψ h =>
    (write_append φ ψ [] [] (by rw [h])).1

/-- **logic.sentences.false-invariant.witness.** In `ℕ` with `<` the identity is the only
automorphism, so that every subset is carried to itself; there is a list of all formulas for
which the diagonal set `D` of the text is not definable; and so the claim
`logic.sentences.false-invariant` is false. A formula with the one free variable `x`, whatever `x` is, is
true for `n` exactly if it is true for the assignment that gives every variable the element `n`. -/
theorem false_invariant :
    (∀ h, IsIso (ordStr ℕ) (ordStr ℕ) h ↔ h = id) ∧
    (∃ φ : ℕ → Formula Ord, Surjective φ ∧
      ¬ DefinableSet (ordStr ℕ) {n | ¬ (φ n).Holds (ordStr ℕ) fun _ => n}) ∧
    ¬ ∀ (L : Language.{0, 0}) (M : Type) (_ : Nonempty M) (S : Str L M) (D : Set M),
      (∀ h, IsIso S S h → h '' D = D) → DefinableSet S D := by
  have hid : ∀ h, IsIso (ordStr ℕ) (ordStr ℕ) h ↔ h = id := fun h =>
    ⟨nat_rigid, fun e => e ▸ ord_iso_iff.2 ⟨bijective_id, fun _ _ => Iff.rfl⟩⟩
  have hdiag : ∃ φ : ℕ → Formula Ord, Surjective φ ∧
      ¬ DefinableSet (ordStr ℕ) {n | ¬ (φ n).Holds (ordStr ℕ) fun _ => n} := by
    have := formulas_countable
    have : Nonempty (Formula Ord) := ⟨.bot⟩
    obtain ⟨φ, hφ⟩ := exists_surjective_nat (Formula Ord)
    refine ⟨φ, hφ, fun hD => ?_⟩
    obtain ⟨ψ, x, -, H⟩ := (definableSet_iff _ _).1 hD
    obtain ⟨k, rfl⟩ := hφ ψ
    exact iff_not_self (H fun _ => k).symm
  refine ⟨hid, hdiag, fun claim => ?_⟩
  obtain ⟨φ, -, hD⟩ := hdiag
  refine hD (claim Ord ℕ ⟨0⟩ (ordStr ℕ) _ fun h hh => ?_)
  rw [(hid h).1 hh, Set.image_id]

/-! ### What can be said about one element -/

/-- The shift by `n` is an automorphism of the ordered integers. -/
theorem shift_iso (n : ℤ) : IsIso (ordStr ℤ) (ordStr ℤ) fun x => x + n :=
  ord_iso_iff.2 ⟨⟨fun _ _ h => add_right_cancel h, fun y => ⟨y - n, sub_add_cancel y n⟩⟩,
    fun _ _ => (add_lt_add_iff_right n).symm⟩

/-- The integers with their order. -/
theorem int_order : (∀ n : ℤ, IsIso (ordStr ℤ) (ordStr ℤ) fun x => x + n) ∧
    (∀ D : Set ℤ, DefinableSet (ordStr ℤ) D ↔ D = ∅ ∨ D = Set.univ) ∧
    ¬ DefinableSet (ordStr ℤ) {0} := by
  have key : ∀ D : Set ℤ, DefinableSet (ordStr ℤ) D ↔ D = ∅ ∨ D = Set.univ := by
    intro D
    constructor
    · intro hD
      rcases D.eq_empty_or_nonempty with h | ⟨m, hm⟩
      · exact Or.inl h
      · refine Or.inr (Set.eq_univ_of_forall fun k => ?_)
        have h1 := (invariant_set hD (shift_iso (k - m)) m).1 hm
        rwa [add_sub_cancel] at h1
    · rintro (rfl | rfl)
      · exact (definableSet_iff _ _).2 ⟨.bot, 0, Set.empty_subset _, fun _ => Iff.rfl⟩
      · refine (definableSet_iff _ _).2 ⟨.not .bot, 0, ?_, fun _ => ?_⟩
        · simp [Formula.not, Formula.free]
        · simp [Formula.not, Formula.Holds]
  refine ⟨shift_iso, key, fun h => ?_⟩
  rcases (key _).1 h with h1 | h1
  · exact (Set.singleton_nonempty _).ne_empty h1
  · have h2 : (1 : ℤ) ∈ ({0} : Set ℤ) := h1 ▸ Set.mem_univ _
    exact one_ne_zero h2

/-- The formula that says "`x` is `n`" in the ordered natural numbers: `¬ ∃ y, y < x` for `n = 0`, and
"`x` is next after the element that is `n`" for `n + 1`. -/
def isNat : ℕ → ℕ → Formula Ord
  | 0, x => .not (.ex (x + 1) (ltF (x + 1) x))
  | n + 1, x => .ex (x + 1) (.and (isNat n (x + 1)) (.and (ltF (x + 1) x)
      (.not (.ex (x + 2) (.and (ltF (x + 1) (x + 2)) (ltF (x + 2) x))))))

theorem free_isNat (n x : ℕ) : (isNat n x).free ⊆ {x} := by
  induction n generalizing x with
  | zero =>
    intro z
    simp only [isNat, Formula.not, Formula.free, free_ltF, Set.mem_sdiff, Set.mem_union,
      Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_empty_iff_false]
    tauto
  | succ n ih =>
    intro z
    have h1 := @ih (x + 1) z
    simp only [isNat, Formula.not, Formula.free, free_ltF, Set.mem_sdiff, Set.mem_union,
      Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_empty_iff_false] at h1 ⊢
    tauto

theorem holds_isNat (n x : ℕ) (a : ℕ → ℕ) : (isNat n x).Holds (ordStr ℕ) a ↔ a x = n := by
  induction n generalizing x a with
  | zero =>
    simp only [isNat, Formula.not, Formula.Holds, holds_ltF, update_self,
      update_of_ne (show x ≠ x + 1 by omega)]
    constructor
    · intro h
      by_contra h0
      exact h ⟨0, Nat.pos_of_ne_zero h0⟩
    · rintro h ⟨m, hm⟩
      omega
  | succ n ih =>
    simp only [isNat, Formula.not, Formula.Holds, holds_ltF, ih, update_self,
      update_of_ne (show x ≠ x + 1 by omega), update_of_ne (show x ≠ x + 2 by omega),
      update_of_ne (show x + 1 ≠ x + 2 by omega)]
    constructor
    · rintro ⟨m, rfl, h1, h2⟩
      by_contra h3
      exact h2 ⟨m + 1, by omega, by omega⟩
    · intro h
      exact ⟨n, rfl, by omega, fun ⟨k, h1, h2⟩ => by omega⟩

/-- The natural numbers with their order. -/
theorem nat_order :
    (∀ a, (Formula.not (.ex 1 (ltF 1 0))).Holds (ordStr ℕ) a ↔ a 0 = 0) ∧
    (∀ n : ℕ, DefinableSet (ordStr ℕ) {n}) ∧
    ∀ D : Set ℕ, D.Finite → DefinableSet (ordStr ℕ) D := by
  refine ⟨holds_isNat 0 0, fun n => (definableSet_iff _ _).2
    ⟨isNat n 0, 0, free_isNat n 0, fun a => (holds_isNat n 0 a).symm⟩, fun D hD => ?_⟩
  -- a disjunction over the elements, always with the variable `0`
  suffices h : ∃ φ : Formula Ord, φ.free ⊆ {0} ∧ ∀ a : ℕ → ℕ, a 0 ∈ D ↔ φ.Holds (ordStr ℕ) a by
    obtain ⟨φ, h1, h2⟩ := h
    exact (definableSet_iff _ _).2 ⟨φ, 0, h1, h2⟩
  induction D, hD using Set.Finite.induction_on with
  | empty => exact ⟨.bot, Set.empty_subset _, fun _ => Iff.rfl⟩
  | @insert n D _ _ ih =>
    obtain ⟨φ, h1, h2⟩ := ih
    exact ⟨.or (isNat n 0) φ, Set.union_subset (free_isNat n 0) h1, fun a =>
      or_congr (holds_isNat n 0 a).symm (h2 a)⟩

/-- Function symbols for a ring: `+`; with `m` also `·`; with `c` also the constants `0` and `1`. -/
inductive OpFn (m c : Prop) : ℕ → Type
  | add : OpFn m c 2
  | mul : m → OpFn m c 2
  | zero : c → OpFn m c 0
  | one : c → OpFn m c 0

def Op (m c : Prop) : Language where
  Fn := OpFn m c
  Rel _ := Empty

/-- A ring as a structure for these symbols. -/
def opStr (m c : Prop) (R : Type) [Ring R] : Str (Op m c) R where
  fn
    | .add => fun x => x 0 + x 1
    | .mul _ => fun x => x 0 * x 1
    | .zero _ => fun _ => 0
    | .one _ => fun _ => 1
  rel r := r.elim

theorem op_iso {m c : Prop} {R : Type} [Ring R] {f : R → R} (hb : Bijective f)
    (hadd : ∀ x y, f (x + y) = f x + f y) (hmul : m → ∀ x y, f (x * y) = f x * f y)
    (h0 : c → f 0 = 0) (h1 : c → f 1 = 1) : IsIso (opStr m c R) (opStr m c R) f := by
  refine ⟨hb, fun g x => ?_, fun r => r.elim⟩
  cases g with
  | add => exact hadd _ _
  | mul h => exact hmul h _ _
  | zero h => exact h0 h
  | one h => exact h1 h

section terms
variable {m c : Prop}

def plus (s t : Term (Op m c)) : Term (Op m c) := .app OpFn.add ![s, t]
def times (h : m) (s t : Term (Op m c)) : Term (Op m c) := .app (OpFn.mul h) ![s, t]

variable {R : Type} [Ring R] (a : ℕ → R) (s t : Term (Op m c))

theorem value_plus : (plus s t).value (opStr m c R) a =
    s.value (opStr m c R) a + t.value (opStr m c R) a := rfl
theorem value_times (h : m) : (times h s t).value (opStr m c R) a =
    s.value (opStr m c R) a * t.value (opStr m c R) a := rfl
theorem vars_plus : (plus s t).vars = s.vars ∪ t.vars := by
  ext z; simp only [plus, Term.vars, Set.mem_ofPred_eq, Fin.exists_fin_two]; rfl
theorem vars_times (h : m) : (times h s t).vars = s.vars ∪ t.vars := by
  ext z; simp only [times, Term.vars, Set.mem_ofPred_eq, Fin.exists_fin_two]; rfl
end terms

/-- The square of the variable `x`. -/
def sq {c : Prop} (x : ℕ) : Term (Op True c) := times trivial (.var x) (.var x)

/-- `x` is a sum of four squares and `x + x` is not `x`, that is, `x ≥ 0` and `x ≠ 0`. -/
def positive : Formula (Op True False) :=
  .and (.ex 1 (.ex 2 (.ex 3 (.ex 4 (.eq (.var 0)
      (plus (plus (plus (sq 1) (sq 2)) (sq 3)) (sq 4)))))))
    (.not (.eq (plus (.var 0) (.var 0)) (.var 0)))

/-- The integers with their addition, and with addition and multiplication. -/
theorem int_addition :
    IsIso (opStr False False ℤ) (opStr False False ℤ) (fun x => -x) ∧
    ¬ DefinableSet (opStr False False ℤ) {x | 0 < x} ∧
    DefinableSet (opStr True False ℤ) {x | 0 < x} := by
  have hneg : IsIso (opStr False False ℤ) (opStr False False ℤ) (fun x => -x) :=
    op_iso neg_involutive.bijective neg_add False.elim False.elim False.elim
  refine ⟨hneg, fun h => ?_, (definableSet_iff _ _).2 ⟨positive, 0, ?_, fun a => ?_⟩⟩
  · have h1 : (0 : ℤ) < -1 := (invariant_set h hneg 1).1 (show (0 : ℤ) < 1 by norm_num)
    omega
  · intro z
    simp only [positive, sq, Formula.not, Formula.free, vars_plus, vars_times, Term.vars,
      Set.mem_sdiff, Set.mem_union, Set.mem_singleton_iff, Set.mem_empty_iff_false]
    tauto
  · simp only [positive, sq, Formula.not, Formula.Holds, value_plus, value_times, Term.value,
      Set.mem_ofPred_eq]
    simp only [update_self, update_of_ne (show (0 : ℕ) ≠ 1 by decide),
      update_of_ne (show (0 : ℕ) ≠ 2 by decide), update_of_ne (show (0 : ℕ) ≠ 3 by decide),
      update_of_ne (show (0 : ℕ) ≠ 4 by decide), update_of_ne (show (1 : ℕ) ≠ 2 by decide),
      update_of_ne (show (1 : ℕ) ≠ 3 by decide), update_of_ne (show (1 : ℕ) ≠ 4 by decide),
      update_of_ne (show (2 : ℕ) ≠ 3 by decide), update_of_ne (show (2 : ℕ) ≠ 4 by decide),
      update_of_ne (show (3 : ℕ) ≠ 4 by decide)]
    constructor
    · intro h
      obtain ⟨p, q, r, s, e⟩ := Nat.sum_four_squares (a 0).toNat
      refine ⟨⟨p, q, r, s, ?_⟩, fun e' => by omega⟩
      have e1 : ((a 0).toNat : ℤ) = a 0 := Int.toNat_of_nonneg h.le
      rw [← e1, ← e]
      push_cast
      ring
    · rintro ⟨⟨p, q, r, s, e⟩, h⟩
      have h1 : 0 ≤ a 0 := by
        rw [e]
        have := mul_self_nonneg p
        have := mul_self_nonneg q
        have := mul_self_nonneg r
        have := mul_self_nonneg s
        omega
      have h2 : a 0 ≠ 0 := fun h0 => h (by omega)
      omega

theorem complex_roots (z : ℂ) : z ∈ ({Complex.I, -Complex.I} : Set ℂ) ↔ z * z + 1 = 0 := by
  have h : z * z + 1 = (z - Complex.I) * (z + Complex.I) := by
    linear_combination Complex.I_mul_I
  rw [h, mul_eq_zero, sub_eq_zero, add_eq_zero_iff_eq_neg]
  rfl

/-- The complex numbers. With the constants `0` and `1` the formula is that of the text. Without them
`x · x + 1 = 0` is written as `∀ y, ((x · x) · y + y) + y = y`. The number `i` is not definable even
with the constants, nor without them. -/
theorem complex_numbers :
    (∀ a, (Formula.eq (plus (sq 0) (.app (OpFn.one trivial) ![]))
        (.app (OpFn.zero trivial) ![])).Holds (opStr True True ℂ) a ↔
      a 0 ∈ ({Complex.I, -Complex.I} : Set ℂ)) ∧
    DefinableSet (opStr True True ℂ) {Complex.I, -Complex.I} ∧
    DefinableSet (opStr True False ℂ) {Complex.I, -Complex.I} ∧
    ∀ c : Prop, IsIso (opStr True c ℂ) (opStr True c ℂ) (starRingEnd ℂ) ∧
      starRingEnd ℂ Complex.I = -Complex.I ∧ starRingEnd ℂ (-Complex.I) = Complex.I ∧
      ¬ DefinableSet (opStr True c ℂ) {Complex.I} := by
  have h1 : ∀ a, (Formula.eq (plus (sq 0) (.app (OpFn.one trivial) ![]))
      (.app (OpFn.zero trivial) ![])).Holds (opStr True True ℂ) a ↔
        a 0 ∈ ({Complex.I, -Complex.I} : Set ℂ) := fun a => (complex_roots (a 0)).symm
  refine ⟨h1, (definableSet_iff _ _).2 ⟨_, 0, ?_, fun a => (h1 a).symm⟩,
    (definableSet_iff _ _).2 ⟨.all 1 (.eq (plus (plus (times trivial (sq 0) (.var 1)) (.var 1))
      (.var 1)) (.var 1)), 0, ?_, fun a => ?_⟩, fun c => ?_⟩
  · intro z
    simp [sq, Formula.free, vars_plus, vars_times, Term.vars]
  · intro z
    simp only [sq, Formula.free, vars_plus, vars_times, Term.vars, Set.mem_sdiff, Set.mem_union,
      Set.mem_singleton_iff]
    tauto
  · rw [complex_roots]
    simp only [sq, Formula.Holds, value_plus, value_times, Term.value, update_self,
      update_of_ne (show (0 : ℕ) ≠ 1 by decide)]
    constructor
    · intro h y
      linear_combination y * h
    · intro h
      linear_combination h 1
  · have hc : IsIso (opStr True c ℂ) (opStr True c ℂ) (starRingEnd ℂ) :=
      op_iso (Function.Involutive.bijective Complex.conj_conj) (map_add _) (fun _ => map_mul _)
        (fun _ => map_zero _) fun _ => map_one _
    refine ⟨hc, Complex.conj_I, by simp, fun h => ?_⟩
    have h2 : starRingEnd ℂ Complex.I = Complex.I := (invariant_set h hc Complex.I).1 rfl
    rw [Complex.conj_I] at h2
    have h3 := congrArg Complex.im h2
    norm_num at h3

/-- **logic.sentences.eg-symmetries.** The four paragraphs together. -/
theorem symmetries :
    ((∀ n : ℤ, IsIso (ordStr ℤ) (ordStr ℤ) fun x => x + n) ∧
      (∀ D : Set ℤ, DefinableSet (ordStr ℤ) D ↔ D = ∅ ∨ D = Set.univ) ∧
      ¬ DefinableSet (ordStr ℤ) {0}) ∧
    ((∀ a, (Formula.not (.ex 1 (ltF 1 0))).Holds (ordStr ℕ) a ↔ a 0 = 0) ∧
      (∀ n : ℕ, DefinableSet (ordStr ℕ) {n}) ∧
      ∀ D : Set ℕ, D.Finite → DefinableSet (ordStr ℕ) D) ∧
    (IsIso (opStr False False ℤ) (opStr False False ℤ) (fun x => -x) ∧
      ¬ DefinableSet (opStr False False ℤ) {x | 0 < x} ∧
      DefinableSet (opStr True False ℤ) {x | 0 < x}) ∧
    (∀ a, (Formula.eq (plus (sq 0) (.app (OpFn.one trivial) ![]))
        (.app (OpFn.zero trivial) ![])).Holds (opStr True True ℂ) a ↔
      a 0 ∈ ({Complex.I, -Complex.I} : Set ℂ)) ∧
    DefinableSet (opStr True True ℂ) {Complex.I, -Complex.I} ∧
    DefinableSet (opStr True False ℂ) {Complex.I, -Complex.I} ∧
    ∀ c : Prop, IsIso (opStr True c ℂ) (opStr True c ℂ) (starRingEnd ℂ) ∧
      starRingEnd ℂ Complex.I = -Complex.I ∧ starRingEnd ℂ (-Complex.I) = Complex.I ∧
      ¬ DefinableSet (opStr True c ℂ) {Complex.I} :=
  ⟨int_order, nat_order, int_addition, complex_numbers⟩

end Arche.Lessons.First.W1Sentences.Symmetry
