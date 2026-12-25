import Arche.Developments.BoundIntoItself.Claim2
import Arche.Lessons.TypesAndTruth.SetModel
import Mathlib.Data.Set.Card
import Mathlib.SetTheory.Cardinal.Arithmetic
import Mathlib.Tactic

set_option autoImplicit false

namespace Arche.Drills.Items.BoundIntoItself

/-!
Certificates for the drills of `library/drills/dev.logic.objects.universes.bound-into-itself.yaml`.

`Tree El` is the inductive type of the trees `node(a, f)` with `a : U` and `f : El a → Tree El` from the
certificate of `logic.typed.no-type-of-types.proof`: the elements `a` of `U` are names of the allowed types
of places `El a`. `Branch x y` says that `x` is a branch of `y`.
-/

open Arche.Lessons.First.W1Types.Trees (Tree)
open Arche.Developments.BoundIntoItself.Claim2 (Branch not_branch_self not_branch_branch)

universe u v

/-! ### Trees and their branches -/

/-- The trees of the drill `how-many-trees` -/
inductive Bin : Type
  | leaf | fork (l r : Bin)

/-- The height: `1` for a leaf, and for a fork one more than the larger height of its branches -/
def Bin.height : Bin → ℕ
  | .leaf => 1
  | .fork l r => max l.height r.height + 1

/-- The trees of height at most `h` -/
def upTo (h : ℕ) : Set Bin := {t | t.height ≤ h}

theorem upTo_succ (h : ℕ) :
    upTo (h + 1) = insert .leaf ((fun p : Bin × Bin => .fork p.1 p.2) '' upTo h ×ˢ upTo h) := by
  ext t
  cases t <;> simp [upTo, Bin.height]

theorem upTo_count (h : ℕ) : (upTo h).Finite ∧
    (upTo (h + 1)).ncard = 1 + (upTo h).ncard * (upTo h).ncard := by
  have fin : (upTo h).Finite := by
    induction h with
    | zero =>
      convert Set.finite_empty (α := Bin)
      ext t; cases t <;> simp [upTo, Bin.height]
    | succ h ih => rw [upTo_succ]; exact ((ih.prod ih).image _).insert _
  refine ⟨fin, ?_⟩
  rw [upTo_succ, Set.ncard_insert_of_notMem (by simp) ((fin.prod fin).image _),
    Set.ncard_image_of_injective _ (fun p q e => by cases p; cases q; simpa using e),
    Set.ncard_prod, add_comm]

/-- Drill `dev.logic.objects.universes.bound-into-itself/how-many-trees`. There are finitely many trees of
each height, namely `2`, `5` and `26` of height at most `2`, `3` and `4`, and one of height at most `1`. If
there are `w` of height at most `h`, there are `1 + w · w` of height at most `h + 1`. The trees
`fork(l, r)` and `fork(r, l)` are the same only if `l = r`. -/
theorem how_many_trees :
    ((upTo 2).ncard = 2 ∧ (upTo 3).ncard = 5 ∧ (upTo 4).ncard = 26) ∧
    (upTo 1).ncard = 1 ∧ (∀ h, (upTo h).Finite) ∧
    (∀ h, (upTo (h + 1)).ncard = 1 + (upTo h).ncard * (upTo h).ncard) ∧
    ∀ l r : Bin, Bin.fork l r = .fork r l ↔ l = r := by
  have h0 : (upTo 0).ncard = 0 := by
    convert Set.ncard_empty Bin
    ext t; cases t <;> simp [upTo, Bin.height]
  have h1 : (upTo 1).ncard = 1 := by rw [(upTo_count 0).2, h0]
  have h2 : (upTo 2).ncard = 2 := by rw [(upTo_count 1).2, h1]
  have h3 : (upTo 3).ncard = 5 := by rw [(upTo_count 2).2, h2]
  refine ⟨⟨h2, h3, by rw [(upTo_count 3).2, h3]⟩, h1, fun h => (upTo_count h).1,
    fun h => (upTo_count h).2, fun l r => ?_⟩
  simp only [Bin.fork.injEq]
  exact ⟨fun h => h.1, fun h => ⟨h, h.symm⟩⟩

/-- The five options of the drill `true-of-all-trees`, for the trees `x` and `y` -/
def Says {U : Type u} {El : U → Type v} (x y : Tree El) : Fin 5 → Prop
  | 0 => ¬ Branch x x
  | 1 => match x with
    | .node _ f => ∀ e e', e ≠ e' → f e ≠ f e'
  | 2 => ¬ ∃ b, Branch x b ∧ Branch b x
  | 3 => ∀ b c, Branch b x → Branch c b → ¬ Branch c x
  | 4 => Branch x y → ¬ Branch y x

/-- The trees of the drills: every type in `Type u` is allowed as a type of places. -/
abbrev AllTrees : Type (u + 1) := Tree fun A : Type u => A

/-- The tree without branches -/
def bare : AllTrees.{u} := .node PEmpty PEmpty.elim

theorem says_good {U : Type u} {El : U → Type v} (x y : Tree El) :
    Says x y 0 ∧ Says x y 2 ∧ Says x y 4 :=
  ⟨not_branch_self x, fun ⟨_, h, k⟩ => not_branch_branch h k, not_branch_branch⟩

/-- Drill `dev.logic.objects.universes.bound-into-itself/true-of-all-trees`. If all types are allowed as
types of places, exactly the options 0, 2 and 4 are true for all trees `x` and `y`. These three are also
true if only some types are allowed, whichever they are. The rule by which they are proved holds. For
option 1 one tree stands at two places, and for option 3 a tree `t` stands beside a tree with the
branch `t`. -/
theorem true_of_all_trees :
    (∀ i, (∀ x y : AllTrees.{u}, Says x y i) ↔ i = 0 ∨ i = 2 ∨ i = 4) ∧
    (∀ (U : Type u) (El : U → Type v) (x y : Tree El), Says x y 0 ∧ Says x y 2 ∧ Says x y 4) ∧
    (∀ (U : Type u) (El : U → Type v) (C : Tree El → Prop),
      (∀ a f, (∀ e, C (f e)) → C (.node a f)) → ∀ x, C x) ∧
    (∀ t : AllTrees.{u}, ∃ x : AllTrees.{u}, ¬ Says x x 1 ∧ ∀ b, Branch b x ↔ b = t) ∧
    (∀ t : AllTrees.{u}, ∃ b x : AllTrees.{u}, Branch b x ∧ Branch t b ∧ Branch t x) := by
  have twice : ∀ t : AllTrees.{u}, ∃ x : AllTrees.{u}, ¬ Says x x 1 ∧ ∀ b, Branch b x ↔ b = t :=
    fun t => ⟨.node (ULift Bool) fun _ => t,
      fun h => h ⟨true⟩ ⟨false⟩ (fun e => Bool.noConfusion (congrArg ULift.down e)) rfl,
      fun b => ⟨fun ⟨_, e⟩ => e.symm, fun e => ⟨⟨true⟩, e.symm⟩⟩⟩
  have beside : ∀ t : AllTrees.{u}, ∃ b x : AllTrees.{u}, Branch b x ∧ Branch t b ∧ Branch t x :=
    fun t => ⟨.node PUnit fun _ => t,
      .node (ULift Bool) fun e => if e.down then t else .node PUnit fun _ => t,
      ⟨⟨false⟩, rfl⟩, ⟨.unit, rfl⟩, ⟨⟨true⟩, rfl⟩⟩
  refine ⟨fun i => ⟨fun h => ?_, ?_⟩, fun _ _ => says_good, fun U El C h x => ?_, twice, beside⟩
  · fin_cases i
    · exact .inl rfl
    · obtain ⟨x, hx, -⟩ := twice bare
      exact (hx (h x x)).elim
    · exact .inr (.inl rfl)
    · obtain ⟨b, x, h1, h2, h3⟩ := beside bare
      exact (h x x b bare h1 h2 h3).elim
    · exact .inr (.inr rfl)
  · rintro (rfl | rfl | rfl) x y
    · exact (says_good x y).1
    · exact (says_good x y).2.1
    · exact (says_good x y).2.2
  · induction x with
    | node a f ih => exact h a f ih

/-- The nodes of a tree: the lowest one, and for each place the nodes of the branch there -/
def Nodes : AllTrees.{u} → Type u
  | .node A f => Option (Σ e : A, Nodes (f e))

/-- The height is at most `n`, where a tree without branches has the height `1`. -/
def HeightLE : AllTrees.{u} → ℕ → Prop
  | _, 0 => False
  | .node _ f, n + 1 => ∀ e, HeightLE (f e) n

/-- A stem of `n + 1` nodes, one above the other -/
def stem : ℕ → AllTrees.{u}
  | 0 => bare
  | n + 1 => .node PUnit fun _ => stem n

theorem stem_height (n m : ℕ) : HeightLE (stem.{u} n) m ↔ n < m := by
  induction n generalizing m with
  | zero =>
    cases m with
    | zero => simp [HeightLE]
    | succ m => simp [stem, bare, HeightLE]
  | succ n ih =>
    cases m with
    | zero => simp [HeightLE]
    | succ m => simp [stem, HeightLE, ih]

/-- Drill `dev.logic.objects.universes.bound-into-itself/where-is-the-step`. First option 3: if no branch
of `y` is a branch of itself, and the branch `b` is equal to `y`, then `y` is not a branch of itself; with
the rule this proves that no tree is. Option 0: a tree with infinitely many nodes can have a branch with
equally many, though for a tree with finitely many nodes each branch has fewer. Option 1: one cannot go on
for ever from branch to branch. Option 2: from "one of the branches of `y` is `y`" alone it does not follow
that `y` has only one branch, as an arrangement of two things shows that is not made of trees. Last, the
branches of a tree with infinitely many branches can each have a height, without a largest one. -/
theorem where_is_the_step :
    ((∀ (U : Type u) (El : U → Type v) (y : Tree El), (∀ b, Branch b y → ¬ Branch b b) →
        ∀ b, Branch b y → b = y → ¬ Branch y y) ∧
      ∀ (U : Type u) (El : U → Type v) (y : Tree El), ¬ Branch y y) ∧
    ((∀ b : AllTrees.{u}, Infinite (Nodes b) →
        ∃ y, Branch b y ∧ Nonempty (Nodes y ≃ Nodes b)) ∧
      (∃ b : AllTrees.{u}, Infinite (Nodes b)) ∧
      ∀ b y : AllTrees.{u}, Finite (Nodes y) → Branch b y →
        Nat.card (Nodes b) < Nat.card (Nodes y)) ∧
    (∀ (U : Type u) (El : U → Type v), ¬ ∃ y : ℕ → Tree El, ∀ n, Branch (y (n + 1)) (y n)) ∧
    (∃ (X : Type) (places : X → Type) (branch : ∀ x, places x → X) (y : X),
      (∃ e, branch y e = y) ∧ ∃ e, branch y e ≠ y) ∧
    ∃ y : AllTrees.{u}, (∀ b, Branch b y → ∃ n, HeightLE b n) ∧
      ¬ ∃ n, ∀ b, Branch b y → HeightLE b n := by
  refine ⟨⟨fun U El y h b hb e => e ▸ h b hb, fun U El => not_branch_self⟩,
    ⟨fun b inf => ⟨.node PUnit fun _ => b, ⟨.unit, rfl⟩, ?_⟩,
      ⟨.node (ULift ℕ) fun _ => bare, ?_⟩, ?_⟩, fun U El ⟨y, h⟩ => ?_,
    ⟨Bool, fun _ => Bool, fun _ e => e, true, ⟨true, rfl⟩, false, by decide⟩,
    .node (ULift ℕ) fun n => stem n.down, ?_, ?_⟩
  · have e : Nodes (.node PUnit fun _ => b) ≃ Option (Nodes b) :=
      Equiv.optionCongr (Equiv.punitProd _ |>.symm.trans (Equiv.sigmaEquivProd _ _).symm).symm
    refine ⟨e.trans (Classical.choice (Cardinal.eq.1 ?_))⟩
    rw [Cardinal.mk_option]
    exact Cardinal.add_one_eq (Cardinal.aleph0_le_mk _)
  · exact Infinite.of_injective
      (fun n : ℕ => (some ⟨⟨n⟩, none⟩ : Option (Σ _ : ULift.{u} ℕ, Nodes bare.{u}))) fun m n h => 
        congrArg ULift.down (Sigma.mk.inj (Option.some.inj h)).1
  · rintro b ⟨A, f⟩ fin ⟨e, rfl⟩
    change Finite (Option (Σ e : A, Nodes (f e))) at fin
    change _ < Nat.card (Option (Σ e : A, Nodes (f e)))
    have : Finite (Σ e : A, Nodes (f e)) := Finite.of_injective _ (Option.some_injective _)
    rw [Finite.card_option]
    exact Nat.lt_succ_of_le (Nat.card_le_card_of_injective (Sigma.mk (β := fun e => Nodes (f e)) e)
      sigma_mk_injective)
  · have key : ∀ t : Tree El, ∀ n, y n ≠ t := by
      intro t
      induction t with
      | node a f ih =>
        intro n e
        have hn := h n
        rw [e] at hn
        obtain ⟨p, hp⟩ := hn
        exact ih p (n + 1) hp.symm
    exact key _ 0 rfl
  · rintro b ⟨n, rfl⟩
    exact ⟨n.down + 1, (stem_height _ _).2 (Nat.lt_succ_self _)⟩
  · rintro ⟨n, h⟩
    exact lt_irrefl n ((stem_height _ _).1 (h (stem n) ⟨⟨n⟩, rfl⟩))

/-! ### Names and steps -/

/-- The types of the drill `which-step`. `var k` is the variable that was bound `k` binders before the
last one, and in `pi A B` and `sig A B` the type `B` has one new variable. -/
inductive Ty : Type
  | univ (i : ℕ) | nat | var (k : ℕ) | pi (A B : Ty) | sig (A B : Ty) | arrow (A B : Ty)

/-- `Lies Γ A i`: by the rules of the drill `A` lies in `U_i`, where `Γ` is the list of the types of the
variables, the last one first. -/
inductive Lies : List Ty → Ty → ℕ → Prop
  | univ (Γ i) : Lies Γ (.univ i) (i + 1)
  | up {Γ A i} : Lies Γ A i → Lies Γ A (i + 1)
  | nat (Γ) : Lies Γ .nat 0
  | var {Γ : List Ty} {k i} : Γ[k]? = some (.univ i) → Lies Γ (.var k) i
  | pi {Γ A B i} : Lies Γ A i → Lies (A :: Γ) B i → Lies Γ (.pi A B) i
  | sig {Γ A B i} : Lies Γ A i → Lies (A :: Γ) B i → Lies Γ (.sig A B) i
  | arrow {Γ A B i} : Lies Γ A i → Lies Γ B i → Lies Γ (.arrow A B) i

theorem Lies.mono {Γ A i j} (h : Lies Γ A i) (hij : i ≤ j) : Lies Γ A j := by
  induction hij with
  | refl => exact h
  | step _ ih => exact .up ih

/-- What the rules say about each form of a type -/
def Form (Γ : List Ty) (i : ℕ) : Ty → Prop
  | .univ j => j + 1 ≤ i
  | .nat => True
  | .var k => ∃ j ≤ i, Γ[k]? = some (.univ j)
  | .pi A B => Lies Γ A i ∧ Lies (A :: Γ) B i
  | .sig A B => Lies Γ A i ∧ Lies (A :: Γ) B i
  | .arrow A B => Lies Γ A i ∧ Lies Γ B i

theorem lies_iff {Γ A i} : Lies Γ A i ↔ Form Γ i A := by
  constructor
  · intro h
    induction h with
    | univ => exact le_rfl
    | @up Γ A i _ ih =>
      cases A with
      | univ j => exact Nat.le_succ_of_le ih
      | nat => trivial
      | var k => obtain ⟨j, hj, e⟩ := ih; exact ⟨j, Nat.le_succ_of_le hj, e⟩
      | pi | sig | arrow => exact ⟨ih.1.up, ih.2.up⟩
    | nat => trivial
    | var e => exact ⟨_, le_rfl, e⟩
    | pi h k | sig h k | arrow h k => exact ⟨h, k⟩
  · intro h
    cases A with
    | univ j => exact (Lies.univ Γ j).mono h
    | nat => exact (Lies.nat Γ).mono (Nat.zero_le _)
    | var k => obtain ⟨j, hj, e⟩ := h; exact (Lies.var e).mono hj
    | pi => exact .pi h.1 h.2
    | sig => exact .sig h.1 h.2
    | arrow => exact .arrow h.1 h.2

/-- Drill `dev.logic.objects.universes.bound-into-itself/which-step`. The rules put `N → N` in every `U_i`,
the product over `A : U_0` of `A → A` in `U_i` exactly for `i ≥ 1`, and the sum over `A : U_0` of
`A → U_1` exactly for `i ≥ 2`. So the smallest `i` are `0`, `1` and `2`. -/
theorem which_step :
    IsLeast {i | Lies [] (.arrow .nat .nat) i} 0 ∧
    IsLeast {i | Lies [] (.pi (.univ 0) (.arrow (.var 0) (.var 0))) i} 1 ∧
    IsLeast {i | Lies [] (.sig (.univ 0) (.arrow (.var 0) (.univ 1))) i} 2 ∧
    (∀ i, Lies [] (.arrow .nat .nat) i) ∧
    (∀ i, Lies [] (.pi (.univ 0) (.arrow (.var 0) (.var 0))) i ↔ 1 ≤ i) ∧
    (∀ i, Lies [] (.sig (.univ 0) (.arrow (.var 0) (.univ 1))) i ↔ 2 ≤ i) := by
  have a : ∀ i, Lies [] (.arrow .nat .nat) i := fun i => by simp [lies_iff, Form]
  have b : ∀ i, Lies [] (.pi (.univ 0) (.arrow (.var 0) (.var 0))) i ↔ 1 ≤ i := fun i => by
    simp [lies_iff, Form]
  have c : ∀ i, Lies [] (.sig (.univ 0) (.arrow (.var 0) (.univ 1))) i ↔ 2 ≤ i := fun i => by
    simp [lies_iff, Form]; omega
  exact ⟨⟨a 0, fun _ _ => Nat.zero_le _⟩, ⟨(b 1).2 le_rfl, fun i h => (b i).1 h⟩,
    ⟨(c 2).2 le_rfl, fun i h => (c i).1 h⟩, a, b, c⟩

section Elements
open Arche.Lessons.TypesAndTruth
open DependentTypes DependentTypes.Tm DependentTypes.Judg SetModel Cardinal

/-- The number `3` -/
abbrev three : Tm := .succ (.succ (.succ .zero))

/-- The sum over `A : U` of `A → A` -/
abbrev SelfMaps : Tm := .sig .U (.pi (.var 0) (.var 1))

/-- The four options of the drill `what-is-an-element`. In the first three `λ n` is a function on `N`. -/
def Offered : Fin 4 → Tm
  | 0 => .pair three (.lam .nat (.succ (.var 0)))
  | 1 => .pair .nat (.lam .nat (.succ (.var 0)))
  | 2 => .pair .nat (.lam .nat (.var 0))
  | 3 => .lam .U (.lam (.var 0) (.var 0))

/-- In the model in sets, a type of a number `s(n)` has the value `ℕ`. -/
def OnlyNat (W : ZFSet.{v}) : Judg → Prop
  | tm Γ (.succ _) T => ∀ ρ, Good W Γ ρ → val W T ρ = Nn
  | _ => True

theorem only_nat {w : Prop} {W : ZFSet.{v}} (hW : w → Closed W) {j} (h : Der w j) :
    OnlyNat W j := by
  induction h with
  | succ _ _ => exact fun _ _ => rfl
  | @conv Γ a A A' _ e h _ =>
    have e := sound hW e
    cases a <;> first
      | trivial
      | exact fun ρ hρ => (e ρ hρ).symm.trans (h ρ hρ)
  | _ => trivial

/-- A set that is closed as the type of small types has to be -/
theorem exists_closed : ∃ W : ZFSet.{1}, Closed W :=
  ⟨_, closed_vonNeumann (κ := Cardinal.univ.{0, 1}) IsInaccessible.univ⟩

/-- Drill `dev.logic.objects.universes.bound-into-itself/what-is-an-element`. By the rules for dependent
types with a type `U` of small types, exactly the options 1 and 2 are elements of the sum over `A : U` of
`A → A`. The number `3` is not an element of `U`, and `λ n. n + 1` on `N` is not a function from `3` to `3`
in the model in sets either. Option 3 is an element of the product over `A : U` of `A → A`. -/
theorem what_is_an_element :
    (∀ i, Der True (tm [] (Offered i) SelfMaps) ↔ i = 1 ∨ i = 2) ∧
    ¬ Der True (tm [] three .U) ∧ Der True (tm [] .nat .U) ∧
    Der True (tm [] (Offered 3) (.pi .U (.pi (.var 0) (.var 1)))) := by
  have hU : Der True (ty [] .U) := .U trivial .nil
  have c1 : Der True (ctx [.U]) := .cons .nil hU
  have v0 : Der True (ty [.U] (.var 0)) := .code trivial (.var c1 .zero)
  have c2 : Der True (ctx [.var 0, .U]) := .cons c1 v0
  have v1 : Der True (ty [.var 0, .U] (.var 1)) := .code trivial (.var c2 (.succ .zero))
  have hN : Der True (tm [] .nat .U) := .natU trivial .nil
  have n1 : Der True (ctx [.nat]) := .cons .nil (.nat .nil)
  obtain ⟨W, hW⟩ := exists_closed
  have good : Good W [] (fun _ => ∅) := trivial
  refine ⟨fun i => ⟨fun h => ?_, ?_⟩, fun h => ?_, hN, .lam hU (.lam v0 (.var c2 .zero))⟩
  · have m := sound (fun _ => hW) h _ good
    fin_cases i
    · -- the function would have to be defined on `3`, and `3` is not an element of `3`
      exfalso
      obtain ⟨x, -, y, hy, e⟩ := mem_sigSet.1 m
      obtain ⟨rfl, rfl⟩ := ZFSet.pair_inj.1 e
      obtain ⟨g, -, hg⟩ := mem_piSet.1 hy
      have mem : ZFSet.pair (num 3) (insert (num 3) (num 3)) ∈ graph Nn fun x => insert x x :=
        mem_graph.2 ⟨_, mem_Nn.2 ⟨3, rfl⟩, rfl⟩
      have mem' := (show (graph Nn fun x => insert x x) = graph (num 3) g from hg) ▸ mem
      obtain ⟨z, hz, e⟩ := mem_graph.1 mem'
      obtain ⟨rfl, -⟩ := ZFSet.pair_inj.1 e
      exact ZFSet.mem_irrefl _ hz
    · exact .inl rfl
    · exact .inr rfl
    · -- a pair has at most two elements as a set, and a function on `W` has at least three
      exfalso
      obtain ⟨x, -, y, -, e⟩ := mem_sigSet.1 m
      have two : ∀ a ∈ W, ∃ b, ZFSet.pair a b = {x} ∨ ZFSet.pair a b = {x, y} := fun a ha => by
        refine ⟨graph a fun z => z, ?_⟩
        have k : ZFSet.pair a (graph a fun z => z) ∈ ZFSet.pair x y := by
          rw [e]; exact mem_graph.2 ⟨a, ha, rfl⟩
        simpa [ZFSet.pair] using k
      have one : ({∅} : ZFSet.{1}) ∈ W := by
        have := hW.eq Nn hW.nat ∅ SetModel.zero_mem ∅ SetModel.zero_mem
        simpa [eqSet] using this
      have d1 : (∅ : ZFSet.{1}) ≠ Nn := fun e =>
        ZFSet.notMem_empty ∅ (e.symm ▸ SetModel.zero_mem : (∅ : ZFSet.{1}) ∈ (∅ : ZFSet.{1}))
      have d2 : (∅ : ZFSet.{1}) ≠ {∅} := fun e => by
        have h1 : (∅ : ZFSet.{1}) ∈ ({∅} : ZFSet.{1}) := ZFSet.mem_singleton.2 rfl
        rw [← e] at h1
        exact ZFSet.notMem_empty _ h1
      have d3 : (Nn : ZFSet.{1}) ≠ {∅} := fun e => by
        have h1 : num 1 ∈ ({∅} : ZFSet.{1}) := e ▸ mem_Nn.2 ⟨1, rfl⟩
        exact absurd (num_injective ((ZFSet.mem_singleton.1 h1).trans rfl : num 1 = num 0))
          (by decide)
      obtain ⟨b1, h1⟩ := two _ hW.empty
      obtain ⟨b2, h2⟩ := two _ hW.nat
      obtain ⟨b3, h3⟩ := two _ one
      have inj : ∀ {a a' b b' s : ZFSet.{1}}, ZFSet.pair a b = s → ZFSet.pair a' b' = s → a = a' :=
        fun h h' => (ZFSet.pair_inj.1 (h.trans h'.symm)).1
      rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;> rcases h3 with h3 | h3 <;>
        first
          | exact d1 (inj h1 h2)
          | exact d2 (inj h1 h3)
          | exact d3 (inj h2 h3)
  · rintro (rfl | rfl)
    · exact .pair (B := .pi (.var 0) (.var 1)) hU (.pi v0 v1) hN
        (.lam (.nat .nil) (.succ (.var n1 .zero)))
    · exact .pair (B := .pi (.var 0) (.var 1)) hU (.pi v0 v1) hN
        (.lam (.nat .nil) (.var n1 .zero))
  · have e : W = Nn := only_nat (fun _ => hW) h _ good
    exact ZFSet.mem_irrefl _ (e ▸ hW.nat : (Nn : ZFSet.{1}) ∈ Nn)

end Elements

/-- The trees with finite types of places, whichever finite types these are -/
abbrev FiniteTrees : Type (u + 1) := Tree fun A : {A : Type u // Finite A} => A.1

/-- A tree with finite types of places, seen as one of the trees for which all types are allowed -/
def seen : FiniteTrees.{u} → AllTrees.{u + 1}
  | .node A f => .node (ULift.{u + 1} A.1) fun e => seen (f e.down)

/-- Drill `dev.logic.objects.universes.bound-into-itself/finite-only`. For the trees with finite types of
places: option 0 is wrong, for there is one without branches. If there were only finitely many, one of
them, `R`, would have them all as branches; but none has, so there are infinitely many. Option 3 is wrong:
none is a branch of itself. Option 1: `R` is not one of these trees. If infinite types of places are
allowed as well, there is a tree `R` whose branches are exactly the trees with finite types of places; its
type of places is infinite, and it is not one of them. -/
theorem finite_only :
    Infinite FiniteTrees.{u} ∧
    (∃ t : FiniteTrees.{u}, ∀ b, ¬ Branch b t) ∧
    (Finite FiniteTrees.{u} → ∃ R : FiniteTrees.{u}, ∀ x, Branch x R) ∧
    (¬ ∃ R : FiniteTrees.{u}, ∀ x, Branch x R) ∧
    (∀ t : FiniteTrees.{u}, ¬ Branch t t) ∧
    ∃ (A : Type (u + 1)) (f : A → AllTrees.{u + 1}), Infinite A ∧
      (∀ x, Branch x (.node A f) ↔ ∃ t : FiniteTrees.{u}, seen t = x) ∧
      ∀ t : FiniteTrees.{u}, seen t ≠ .node A f := by
  have no : ¬ ∃ R : FiniteTrees.{u}, ∀ x, Branch x R := fun ⟨R, h⟩ => not_branch_self R (h R)
  have bind : Finite FiniteTrees.{u} → ∃ R : FiniteTrees.{u}, ∀ x, Branch x R := fun fin => by
    obtain ⟨n, ⟨c⟩⟩ := Finite.exists_equiv_fin FiniteTrees.{u}
    exact ⟨.node ⟨ULift (Fin n), inferInstance⟩ fun e => c.symm e.down,
      fun x => ⟨⟨c x⟩, c.symm_apply_apply x⟩⟩
  have inf : Infinite FiniteTrees.{u} := ⟨fun fin => no (bind fin)⟩
  refine ⟨inf, ⟨.node ⟨PEmpty, inferInstance⟩ PEmpty.elim, fun b ⟨e, _⟩ => e.elim⟩, bind, no,
    not_branch_self, FiniteTrees.{u}, seen, inf, fun x => Iff.rfl, fun t e => ?_⟩
  exact not_branch_self (seen t) (e.symm ▸ (⟨t, rfl⟩ : Branch (seen t) (.node _ seen)))

end Arche.Drills.Items.BoundIntoItself
