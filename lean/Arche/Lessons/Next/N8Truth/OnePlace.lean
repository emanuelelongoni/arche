import Arche.Lessons.Next.N8Truth.Lists

/-!
# Sentences about properties alone

The language has the relation symbols `P₁, …, P_k` with one place, here numbered by `Fin k`.
-/

namespace Arche.Lessons.Next.N8Truth.OnePlace

open Arche.Lessons.First.W1Sentences Syntax Semantics Lists Function

universe w w'

/-- The relation symbols: `P i` has one place. -/
inductive Property (k : ℕ) : ℕ → Type
  | P (i : Fin k) : Property k 1

/-- The language: nothing but the `P i`. -/
def L (k : ℕ) : Language.{0, 0} := ⟨fun _ => Empty, Property k⟩

variable {k : ℕ} {M : Type w} {N : Type w'}

/-- The equality sign does not occur. -/
def NoEq : Formula (L k) → Prop
  | .bot | .rel _ _ => True
  | .eq _ _ => False
  | .and φ ψ | .or φ ψ | .imp φ ψ => NoEq φ ∧ NoEq ψ
  | .all _ φ | .ex _ φ => NoEq φ

/-- `P i` is true for `m`. -/
def Has (S : Str (L k) M) (i : Fin k) (m : M) : Prop := (fun _ => m) ∈ S.rel (k := 1) (Property.P i)

/-- All terms are variables. This is the number of the variable. -/
def name : Term (L k) → ℕ
  | .var x => x
  | .app f _ => Empty.elim f

theorem value_eq (S : Str (L k) M) (a : ℕ → M) (t : Term (L k)) : t.value S a = a (name t) := by
  cases t with
  | var x => rfl
  | app f _ => exact Empty.elim f

theorem holds_rel (S : Str (L k) M) (a : ℕ → M) (i : Fin k) (t : Fin 1 → Term (L k)) :
    (Formula.rel (L := L k) (Property.P i) t).Holds S a ↔ Has S i (a (name (t 0))) := by
  have h : (fun j => (t j).value S a) = fun _ => a (name (t 0)) := by
    funext j
    rw [Subsingleton.elim j 0, value_eq]
  change (fun j => (t j).value S a) ∈ _ ↔ _
  rw [h]
  rfl

/-! ### Step 1: put together what cannot be told apart -/

/-- Step 1 for a map `h` onto `N` that respects the `P i`: the proof for isomorphisms, where injectivity
is needed only for equations. -/
theorem holds_onto {S : Str (L k) M} {T : Str (L k) N} {h : M → N} (hsurj : Surjective h)
    (hP : ∀ i m, Has S i m ↔ Has T i (h m)) {φ : Formula (L k)} (hφ : NoEq φ) (a : ℕ → M) :
    φ.Holds S a ↔ φ.Holds T (h ∘ a) := by
  induction φ generalizing a with
  | bot => exact Iff.rfl
  | eq s t => exact hφ.elim
  | rel R t =>
    cases R with
    | P i => rw [holds_rel, holds_rel]; exact hP i _
  | and φ ψ ih₁ ih₂ => exact and_congr (ih₁ hφ.1 a) (ih₂ hφ.2 a)
  | or φ ψ ih₁ ih₂ => exact or_congr (ih₁ hφ.1 a) (ih₂ hφ.2 a)
  | imp φ ψ ih₁ ih₂ => exact imp_congr (ih₁ hφ.1 a) (ih₂ hφ.2 a)
  | all x φ ih =>
    have h1 : ∀ m, φ.Holds S (update a x m) ↔ φ.Holds T (update (h ∘ a) x (h m)) := fun m => by
      rw [ih hφ, comp_update]
    exact (forall_congr' h1).trans
      (hsurj.forall (p := fun n => φ.Holds T (update (h ∘ a) x n))).symm
  | ex x φ ih =>
    have h1 : ∀ m, φ.Holds S (update a x m) ↔ φ.Holds T (update (h ∘ a) x (h m)) := fun m => by
      rw [ih hφ, comp_update]
    exact (exists_congr h1).trans
      (hsurj.exists (p := fun n => φ.Holds T (update (h ∘ a) x n))).symm

/-- A set `N` of subsets of `{1, …, k}` as a structure: `P i` is true for `n` if `i ∈ n`. -/
def onSets (N : Finset (Finset (Fin k))) : Str (L k) N where
  fn f := Empty.elim f
  rel R := match R with
    | .P i => {t | i ∈ (t 0).1}

theorem has_onSets (N : Finset (Finset (Fin k))) (i : Fin k) (n : N) :
    Has (onSets N) i n ↔ i ∈ n.1 := Iff.rfl

open scoped Classical in
/-- `h(m)`: the set of all `i` such that `P i` is true for `m`. -/
noncomputable def kind (S : Str (L k) M) (m : M) : Finset (Fin k) := Finset.univ.filter (Has S · m)

theorem mem_kind {S : Str (L k) M} {m : M} {i : Fin k} : i ∈ kind S m ↔ Has S i m := by
  simp [kind]

open scoped Classical in
/-- The set of all values of `h`. -/
noncomputable def kinds (S : Str (L k) M) : Finset (Finset (Fin k)) :=
  Finset.univ.filter (· ∈ Set.range (kind S))

theorem mem_kinds {S : Str (L k) M} {n : Finset (Fin k)} : n ∈ kinds S ↔ ∃ m, kind S m = n := by
  simp [kinds]

/-- Step 1: `φ` is true in `M` for `a` if and only if it is true in `N` for `h ∘ a`. -/
theorem holds_kinds (S : Str (L k) M) {φ : Formula (L k)} (hφ : NoEq φ) (a : ℕ → M) :
    φ.Holds S a ↔
      φ.Holds (onSets (kinds S)) fun x => ⟨kind S (a x), mem_kinds.mpr ⟨a x, rfl⟩⟩ := by
  refine holds_onto (h := fun m => (⟨kind S m, mem_kinds.mpr ⟨m, rfl⟩⟩ : kinds S)) ?_ ?_ hφ a
  · rintro ⟨n, hn⟩
    obtain ⟨m, hm⟩ := mem_kinds.mp hn
    exact ⟨m, Subtype.ext hm⟩
  · intro i m
    rw [has_onSets]
    exact mem_kind.symm

/-- For a sentence one assignment decides. -/
theorem true_iff (S : Str (L k) M) {φ : Formula (L k)} (h : IsSentence φ) (a : ℕ → M) :
    True' S φ ↔ φ.Holds S a :=
  ⟨fun H => H a, fun H b => (free_variables S φ fun x hx => by
    rw [IsSentence] at h; simp [h] at hx).1 H⟩

/-- Step 1: the same sentences without the equality sign are true in `M` and in `N`. -/
theorem true_kinds [Nonempty M] (S : Str (L k) M) {φ : Formula (L k)} (h : IsSentence φ)
    (hφ : NoEq φ) : True' S φ ↔ True' (onSets (kinds S)) φ := by
  let a : ℕ → M := fun _ => Classical.arbitrary M
  rw [true_iff S h a, holds_kinds S hφ a]
  exact (true_iff _ h _).symm

theorem kinds_nonempty [Nonempty M] (S : Str (L k) M) : (kinds S).Nonempty :=
  ⟨_, mem_kinds.mpr ⟨Classical.arbitrary M, rfl⟩⟩

theorem card_le (N : Finset (Finset (Fin k))) : N.card ≤ 2 ^ k := by
  simpa using Finset.card_le_univ N

/-! ### Step 3: the procedure -/

/-- The number of a relation symbol, and its only place. -/
def letter : {j : ℕ} → Property k j → Fin k × Fin j
  | _, .P i => (i, 0)

/-- The truth value of a formula in the structure `N`, computed from the definition. -/
def compute (N : Finset (Finset (Fin k))) : Formula (L k) → (ℕ → Finset (Fin k)) → Bool
  | .bot, _ => false
  | .eq s t, a => decide (a (name s) = a (name t))
  | .rel R t, a => decide ((letter R).1 ∈ a (name (t (letter R).2)))
  | .and φ ψ, a => compute N φ a && compute N ψ a
  | .or φ ψ, a => compute N φ a || compute N ψ a
  | .imp φ ψ, a => !compute N φ a || compute N ψ a
  | .all x φ, a => decide (∀ n ∈ N, compute N φ (update a x n) = true)
  | .ex x φ, a => decide (∃ n ∈ N, compute N φ (update a x n) = true)

theorem compute_iff (N : Finset (Finset (Fin k))) (φ : Formula (L k)) (a : ℕ → N) :
    compute N φ (fun x => (a x).1) = true ↔ φ.Holds (onSets N) a := by
  have hup : ∀ (a : ℕ → N) (x : ℕ) (n : N),
      (fun y => (update a x n y).1) = update (fun y => (a y).1) x n.1 := fun a x n =>
    comp_update Subtype.val a x n
  induction φ generalizing a with
  | bot => simp [compute, Formula.Holds]
  | eq s t =>
    simp only [compute, Formula.Holds, value_eq, decide_eq_true_eq]
    exact Subtype.ext_iff.symm
  | rel R t =>
    cases R with
    | P i => rw [holds_rel, has_onSets]; exact decide_eq_true_iff
  | and φ ψ ih₁ ih₂ => simp [compute, Formula.Holds, ih₁, ih₂]
  | or φ ψ ih₁ ih₂ => simp [compute, Formula.Holds, ih₁, ih₂]
  | imp φ ψ ih₁ ih₂ =>
    simp only [compute, Formula.Holds, Bool.or_eq_true, Bool.not_eq_true', ← ih₁, ← ih₂]
    cases compute N φ fun x => (a x).1 <;> simp
  | all x φ ih =>
    simp only [compute, Formula.Holds, decide_eq_true_eq, ← ih, hup]
    exact ⟨fun h n => h n.1 n.2, fun h n hn => h ⟨n, hn⟩⟩
  | ex x φ ih =>
    simp only [compute, Formula.Holds, decide_eq_true_eq, ← ih, hup]
    exact ⟨fun ⟨n, hn, h⟩ => ⟨⟨n, hn⟩, h⟩, fun ⟨n, h⟩ => ⟨n.1, n.2, h⟩⟩

/-- **The procedure of (b)**: go through all non-empty sets `N` of subsets of `{1, …, k}` and compute
the truth value of the sentence in each. The definition is not marked `noncomputable`: Lean has compiled
it to a program. -/
def procedure (φ : Formula (L k)) : Bool :=
  decide (∀ N : Finset (Finset (Fin k)), N.Nonempty → ∀ n ∈ N, compute N φ (fun _ => n) = true)

/-- The procedure at work for `k = 1`: "if all have the property, somebody has it" is true in every
structure, and "if somebody has the property, all have it" is not. -/
example :
    let P : Formula (L 1) := .rel (k := 1) (Property.P 0) fun _ => .var 0
    procedure (.imp (.all 0 P) (.ex 0 P)) = true ∧ procedure (.imp (.ex 0 P) (.all 0 P)) = false := by
  decide

theorem procedure_iff {φ : Formula (L k)} (h : IsSentence φ) (hφ : NoEq φ) :
    procedure φ = true ↔ ∀ (M : Type w) [Nonempty M] (S : Str (L k) M), True' S φ := by
  have h1 : procedure φ = true ↔
      ∀ N : Finset (Finset (Fin k)), N.Nonempty → True' (onSets N) φ := by
    simp only [procedure, decide_eq_true_eq]
    refine forall_congr' fun N => forall_congr' fun hN => ⟨fun H => ?_, fun H n hn => ?_⟩
    · obtain ⟨n, hn⟩ := hN
      exact (true_iff _ h fun _ => ⟨n, hn⟩).mpr ((compute_iff N φ _).mp (H n hn))
    · exact (compute_iff N φ fun _ => ⟨n, hn⟩).mpr (H _)
  rw [h1]
  constructor
  · intro H M _ S
    exact (true_kinds S h hφ).mpr (H _ (kinds_nonempty S))
  · intro H N hN a
    -- the same structure on a set of the universe of `M`
    have : Nonempty N := hN.to_subtype
    let S : Str (L k) (ULift.{w} N) :=
      { fn := fun f => Empty.elim f
        rel := fun R => match R with
          | .P i => {t | i ∈ (t 0).down.1} }
    exact (holds_onto (S := S) (T := onSets N) (h := ULift.down) ULift.down_surjective
      (fun _ _ => Iff.rfl) hφ (fun x => ⟨a x⟩)).mp (H _ S _)

/-- There are `2^(2^k) - 1` sets `N` to go through. -/
theorem number_of_structures :
    (Finset.univ.filter fun N : Finset (Finset (Fin k)) => N.Nonempty).card = 2 ^ 2 ^ k - 1 := by
  have h : (Finset.univ.filter fun N : Finset (Finset (Fin k)) => N.Nonempty) =
      Finset.univ.erase ∅ := by
    ext N
    simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, true_and, and_true]
    exact Finset.ne_empty_iff_nonempty.symm
  rw [h, Finset.card_erase_of_mem (Finset.mem_univ _)]
  simp

/-! ### Step 4: the number `2^k` cannot be replaced -/

/-- The formulas of a list joined by "and". -/
def join : List (Formula (L k)) → Formula (L k)
  | [] => .imp .bot .bot
  | φ :: l => .and φ (join l)

theorem holds_join (S : Str (L k) M) (a : ℕ → M) (l : List (Formula (L k))) :
    (join l).Holds S a ↔ ∀ φ ∈ l, φ.Holds S a := by
  induction l with
  | nil => simp [join, Formula.Holds]
  | cons φ l ih => simp [join, Formula.Holds, ih]

theorem noEq_join {l : List (Formula (L k))} (h : ∀ φ ∈ l, NoEq φ) : NoEq (join l) := by
  induction l with
  | nil => exact ⟨trivial, trivial⟩
  | cons φ l ih =>
    exact ⟨h φ List.mem_cons_self, ih fun ψ hψ => h ψ (List.mem_cons_of_mem _ hψ)⟩

theorem free_join {l : List (Formula (L k))} {A : Set ℕ} (h : ∀ φ ∈ l, φ.free ⊆ A) :
    (join l).free ⊆ A := by
  induction l with
  | nil => simp [join, Formula.free]
  | cons φ l ih =>
    exact Set.union_subset (h φ List.mem_cons_self) (ih fun ψ hψ => h ψ (List.mem_cons_of_mem _ hψ))

/-- `P i (x)` if `i ∈ n`, and `¬ P i (x)` otherwise; `x` is the variable `0`. -/
def literal (n : Finset (Fin k)) (i : Fin k) : Formula (L k) :=
  if i ∈ n then .rel (k := 1) (Property.P i) (fun _ => .var 0)
  else Formula.not (.rel (k := 1) (Property.P i) fun _ => .var 0)

theorem holds_literal (S : Str (L k) M) (a : ℕ → M) (n : Finset (Fin k)) (i : Fin k) :
    (literal n i).Holds S a ↔ (Has S i (a 0) ↔ i ∈ n) := by
  unfold literal
  split_ifs with h
  · rw [holds_rel]; simp [h, name]
  · change (_ → False) ↔ _
    rw [holds_rel]; simp [h, name]

/-- `φ_n`: there is `x` such that `P i (x)` is true for the `i ∈ n` and false for the others. -/
def promise (n : Finset (Fin k)) : Formula (L k) := .ex 0 (join ((List.finRange k).map (literal n)))

theorem holds_promise (S : Str (L k) M) (a : ℕ → M) (n : Finset (Fin k)) :
    (promise n).Holds S a ↔ ∃ m, kind S m = n := by
  change (∃ m, (join _).Holds S (update a 0 m)) ↔ _
  refine exists_congr fun m => ?_
  rw [holds_join, Finset.ext_iff]
  simp [holds_literal, mem_kind]

/-- All the `φ_n` joined by "and". -/
noncomputable def everything (k : ℕ) : Formula (L k) :=
  join ((Finset.univ : Finset (Finset (Fin k))).toList.map promise)

theorem holds_everything (S : Str (L k) M) (a : ℕ → M) :
    (everything k).Holds S a ↔ ∀ n, ∃ m, kind S m = n := by
  rw [everything, holds_join]
  simp [holds_promise]

theorem everything_isSentence : IsSentence (everything k).not := by
  have h1 : ∀ n : Finset (Fin k), (promise n).free ⊆ ∅ := fun n => by
    rintro x ⟨hx, hx0⟩
    refine hx0 (free_join (A := {0}) ?_ hx)
    simp only [List.mem_map]
    rintro _ ⟨i, -, rfl⟩
    unfold literal
    split_ifs <;> simp [Formula.not, Formula.free, Term.vars]
  have h2 : (everything k).free ⊆ ∅ := free_join fun φ hφ => by
    obtain ⟨n, -, rfl⟩ := List.mem_map.mp hφ
    exact h1 n
  exact Set.subset_empty_iff.mp (Set.union_subset h2 subset_rfl)

theorem everything_noEq : NoEq (everything k).not := by
  refine ⟨noEq_join fun φ hφ => ?_, trivial⟩
  obtain ⟨n, -, rfl⟩ := List.mem_map.mp hφ
  refine noEq_join (l := (List.finRange k).map (literal n)) fun ψ hψ => ?_
  obtain ⟨i, -, rfl⟩ := List.mem_map.mp hψ
  unfold literal
  split_ifs
  · trivial
  · exact ⟨trivial, trivial⟩

/-- The negation is false in the structure of all subsets. -/
theorem false_in_all : ¬ True' (onSets (Finset.univ : Finset (Finset (Fin k)))) (everything k).not := by
  intro h
  refine h (fun _ => ⟨∅, Finset.mem_univ _⟩) ((holds_everything _ _).mpr fun n => ?_)
  refine ⟨⟨n, Finset.mem_univ n⟩, ?_⟩
  ext i
  rw [mem_kind, has_onSets]

/-- The negation is true in all structures with fewer than `2^k` elements: the elements promised by the
`φ_n` are different. -/
theorem true_in_small [Finite M] (S : Str (L k) M) (hM : Nat.card M < 2 ^ k) :
    True' S (everything k).not := by
  intro a h
  choose m hm using (holds_everything S a).mp h
  have hinj : Injective m := fun n n' e => by rw [← hm n, ← hm n', e]
  have := Nat.card_le_card_of_injective m hinj
  simp at this
  omega

/-- **x.logic.truth.one-place.solution.** Step 1: every structure `M` and the set `kinds S` of the
values of `h` have the same true sentences without the equality sign.

(a) A sentence that is false in some structure is false in a structure with at most `2^k` elements,
whose elements are subsets of `{1, …, k}`.

(b) The computable function `procedure` finds out whether a sentence is true in every structure; it goes
through `2^(2^k) - 1` finite structures.

(c) Some sentence is false in a structure with `2^k` elements and in none with fewer. So (a) is false for
every smaller number `b`. -/
theorem one_place (k : ℕ) :
    (∀ (M : Type w) [Nonempty M] (S : Str (L k) M) (φ : Formula (L k)), IsSentence φ → NoEq φ →
      (True' S φ ↔ True' (onSets (kinds S)) φ)) ∧
    (∀ φ : Formula (L k), IsSentence φ → NoEq φ →
      (∃ (M : Type w) (_ : Nonempty M) (S : Str (L k) M), ¬ True' S φ) →
      ∃ N : Finset (Finset (Fin k)), N.Nonempty ∧ N.card ≤ 2 ^ k ∧ ¬ True' (onSets N) φ) ∧
    ((∀ φ : Formula (L k), IsSentence φ → NoEq φ →
      (procedure φ = true ↔ ∀ (M : Type w) [Nonempty M] (S : Str (L k) M), True' S φ)) ∧
      (Finset.univ.filter fun N : Finset (Finset (Fin k)) => N.Nonempty).card = 2 ^ 2 ^ k - 1) ∧
    (∃ φ : Formula (L k), IsSentence φ ∧ NoEq φ ∧
      (∃ N : Finset (Finset (Fin k)), N.Nonempty ∧ N.card = 2 ^ k ∧ ¬ True' (onSets N) φ) ∧
      ∀ (M : Type w) [Nonempty M] [Finite M] (S : Str (L k) M), Nat.card M < 2 ^ k → True' S φ) ∧
    ∀ b < 2 ^ k, ¬ ∀ φ : Formula (L k), IsSentence φ → NoEq φ →
      (∃ (M : Type) (_ : Nonempty M) (S : Str (L k) M), ¬ True' S φ) →
      ∃ (M : Type w) (_ : Nonempty M) (_ : Finite M) (S : Str (L k) M),
        Nat.card M ≤ b ∧ ¬ True' S φ := by
  refine ⟨fun M _ S φ h hφ => true_kinds S h hφ, ?_, ⟨fun φ h hφ => procedure_iff h hφ,
    number_of_structures⟩, ⟨_, everything_isSentence, everything_noEq,
      ⟨Finset.univ, ⟨∅, Finset.mem_univ _⟩, by simp, false_in_all⟩,
      fun M _ _ S hM => true_in_small S hM⟩, fun b hb H => ?_⟩
  · rintro φ h hφ ⟨M, _, S, hS⟩
    exact ⟨kinds S, kinds_nonempty S, card_le _, fun H => hS ((true_kinds S h hφ).mpr H)⟩
  · obtain ⟨M, _, _, S, hM, hS⟩ := H _ everything_isSentence everything_noEq
      ⟨_, ⟨⟨∅, Finset.mem_univ _⟩⟩, onSets Finset.univ, false_in_all⟩
    exact hS (true_in_small S (hM.trans_lt hb))

end Arche.Lessons.Next.N8Truth.OnePlace
