import Arche.Lessons.LatticePaths.Objects
import Mathlib.Data.List.Infix
import Mathlib.RingTheory.PowerSeries.Basic

set_option autoImplicit false

namespace Arche.Drills.Items.SameCut

open Finset PowerSeries DyckStep
open Arche.Lessons.LatticePaths.Shared (triangulations)

/-!
Certificates for the drills of `library/drills/dev.comb.paths.objects.same-cut.yaml`.

A bracket is a `DyckStep`: `U` is the opening bracket `(` and `D` is the closing bracket `)`. A walk is the
list of its steps, which are integers, and its height after some steps is their sum. From the lesson
`LatticePaths`: `triangulations m` is the set of the sets of diagonals that cut the convex polygon with `m`
corners into triangles.
-/

/-! ### The first bracket and its partner -/

/-- A sequence of brackets is balanced: it has as many closing as opening brackets, and no beginning of it
has more closing than opening ones. -/
def Balanced (w : List DyckStep) : Prop :=
  w.count U = w.count D ∧ ∀ b ∈ w.inits, b.count D ≤ b.count U

instance (w : List DyckStep) : Decidable (Balanced w) := by unfold Balanced; infer_instance

lemma balanced_iff (w : List DyckStep) : Balanced w ↔ ∃ d : DyckWord, d.toList = w := by
  constructor
  · exact fun h => ⟨⟨w, h.1, fun i => h.2 _ ((List.mem_inits _ _).mpr (List.take_prefix i w))⟩, rfl⟩
  · rintro ⟨d, rfl⟩
    refine ⟨d.count_U_eq_count_D, fun b hb => ?_⟩
    rw [List.prefix_iff_eq_take.mp ((List.mem_inits _ _).mp hb)]
    exact d.count_D_le_count_U _

/-- The sequence `(u)v`. -/
def put (u v : List DyckStep) : List DyckStep := U :: u ++ D :: v

lemma put_toList (u v : DyckWord) : put u.toList v.toList = (u.nest + v).toList := by
  change _ = (([U] ++ u.toList ++ [D]) ++ v.toList)
  simp [put]

/-- Every balanced sequence that is not empty is `(u)v` with exactly one pair of balanced `u`, `v`. -/
lemma cut_unique (w : List DyckStep) (hw : Balanced w) (ne : w ≠ []) :
    ∃! p : List DyckStep × List DyckStep, Balanced p.1 ∧ Balanced p.2 ∧ put p.1 p.2 = w := by
  obtain ⟨d, rfl⟩ := (balanced_iff w).mp hw
  have hd : d ≠ 0 := DyckWord.toList_ne_nil.mp ne
  refine ⟨(d.insidePart.toList, d.outsidePart.toList), ⟨(balanced_iff _).mpr ⟨_, rfl⟩,
    (balanced_iff _).mpr ⟨_, rfl⟩, ?_⟩, ?_⟩
  · dsimp only
    rw [put_toList, DyckWord.nest_insidePart_add_outsidePart hd]
  · rintro ⟨u, v⟩ ⟨hu, hv, e⟩
    dsimp only at hu hv e
    obtain ⟨u, rfl⟩ := (balanced_iff u).mp hu
    obtain ⟨v, rfl⟩ := (balanced_iff v).mp hv
    rw [put_toList] at e
    obtain rfl := DyckWord.ext e
    rw [DyckWord.insidePart_add DyckWord.nest_ne_zero, DyckWord.outsidePart_add DyckWord.nest_ne_zero,
      DyckWord.insidePart_nest, DyckWord.outsidePart_nest, zero_add]

/-- The sequence `(()())(())()` of the question. -/
def given : List DyckStep := [U, U, D, U, D, D, U, U, D, D, U, D]

/-- The four options for `u` and `v`. -/
def pairs : Fin 4 → List DyckStep × List DyckStep :=
  ![([U, D], [U, D, U, U, D, D, U, D]), ([U, D, U, D], [U, U, D, D, U, D]),
    ([U, D, U, D, D, U, U, D, D, U], []), ([U, D, U, D], [U, U, D, D])]

/-- Drill `dev.comb.paths.objects.same-cut/first-closed`. Every balanced sequence that is not empty is `(u)v`
with exactly one pair of balanced `u` and `v`. The given sequence is balanced, and among the options exactly
number `1` is its pair. Option `2` gives the sequence back, but its `u` is not balanced. In the options `0` and
`3` both parts are balanced, but they give another sequence. The sixth sign is the first place where
everything is closed. -/
theorem first_closed :
    (∀ w, Balanced w → w ≠ [] →
      ∃! p : List DyckStep × List DyckStep, Balanced p.1 ∧ Balanced p.2 ∧ put p.1 p.2 = w) ∧
    Balanced given ∧
    (∀ i, (Balanced (pairs i).1 ∧ Balanced (pairs i).2 ∧ put (pairs i).1 (pairs i).2 = given) ↔ i = 1) ∧
    (put (pairs 2).1 (pairs 2).2 = given ∧ ¬ Balanced (pairs 2).1) ∧
    (∀ i, i = 0 ∨ i = 3 →
      Balanced (pairs i).1 ∧ Balanced (pairs i).2 ∧ put (pairs i).1 (pairs i).2 ≠ given) ∧
    ((given.take 6).count U = (given.take 6).count D ∧
      ∀ k < 6, 0 < k → (given.take k).count D < (given.take k).count U) :=
  ⟨cut_unique, by decide, by decide, by decide, by decide, by decide⟩

/-! ### The last multiplication -/

/-- A product with all its brackets: one factor, given by its number, or the multiplication of two such
products. -/
inductive Product
  | factor (i : ℕ)
  | mul (l r : Product)
  deriving DecidableEq

namespace Product

/-- The factors from left to right. -/
def factors : Product → List ℕ
  | factor i => [i]
  | mul l r => l.factors ++ r.factors

/-- The number of multiplications of two matrices. -/
def steps : Product → ℕ
  | factor _ => 0
  | mul l r => l.steps + r.steps + 1

lemma length_factors (t : Product) : t.factors.length = t.steps + 1 := by
  induction t with
  | factor i => rfl
  | mul l r hl hr => rw [factors, List.length_append, hl, hr, steps]; omega

/-- A list of the ways to set the brackets, made by the choice of the last multiplication. The first
argument bounds the number of factors. -/
def list : ℕ → List ℕ → List Product
  | 0, _ => []
  | _ + 1, [] => []
  | _ + 1, [a] => [factor a]
  | k + 1, a :: b :: w => (List.range (w.length + 1)).flatMap fun i =>
      (list k ((a :: b :: w).take (i + 1))).flatMap fun l =>
        (list k ((a :: b :: w).drop (i + 1))).map fun r => mul l r

lemma mem_list (k : ℕ) (w : List ℕ) (h : w.length ≤ k) (t : Product) : t ∈ list k w ↔ t.factors = w := by
  induction k generalizing w t with
  | zero =>
    have := length_factors t
    refine ⟨fun h => by simp [list] at h, fun e => ?_⟩
    rw [e] at this
    omega
  | succ k ih =>
    match w with
    | [] =>
      have := length_factors t
      refine ⟨fun h => by simp [list] at h, fun e => ?_⟩
      rw [e] at this
      simp at this
    | [a] =>
      rw [list, List.mem_singleton]
      refine ⟨by rintro rfl; rfl, fun e => ?_⟩
      cases t with
      | factor i => rw [factors, List.singleton_inj] at e; rw [e]
      | mul l r =>
        have e := congrArg List.length e
        rw [factors, List.length_append, length_factors, length_factors, List.length_singleton] at e
        omega
    | a :: b :: w =>
      simp only [List.length_cons] at h
      simp only [list, List.mem_flatMap, List.mem_range, List.mem_map]
      constructor
      · rintro ⟨i, hi, l, hl, r, hr, rfl⟩
        rw [ih _ (by simp only [List.length_take, List.length_cons]; omega)] at hl
        rw [ih _ (by simp only [List.length_drop, List.length_cons]; omega)] at hr
        rw [factors, hl, hr, List.take_append_drop]
      · intro e
        cases t with
        | factor i => simp [factors] at e
        | mul l r =>
          rw [factors] at e
          have hl := length_factors l
          have hr := length_factors r
          have len := congrArg List.length e
          simp only [List.length_append, List.length_cons] at len
          refine ⟨l.steps, by omega, l, ?_, r, ?_, rfl⟩
          · rw [ih _ (by simp only [List.length_take, List.length_cons]; omega), ← e, ← hl,
              List.take_left]
          · rw [ih _ (by simp only [List.length_drop, List.length_cons]; omega), ← e, ← hl,
              List.drop_left]

/-- The ways to set the brackets in the product of the factors `w`, in this order. -/
def ways (w : List ℕ) : Set Product := {t | t.factors = w}

/-- The ways in which the last multiplication is that of the product of `u` with the product of `v`. -/
def waysAt (u v : List ℕ) : Set Product := {t | ∃ l r, t = mul l r ∧ l.factors = u ∧ r.factors = v}

lemma ways_eq (w : List ℕ) : ways w = ((list w.length w).toFinset : Set Product) := by
  ext t
  rw [mem_coe, List.mem_toFinset, mem_list _ _ le_rfl]
  rfl

/-- The two factors are chosen independently. -/
lemma card_waysAt (u v : List ℕ) : (waysAt u v).ncard = (ways u).ncard * (ways v).ncard := by
  rw [← Set.ncard_prod]
  have : waysAt u v = (fun p : Product × Product => mul p.1 p.2) '' (ways u ×ˢ ways v) := by
    ext t
    constructor
    · rintro ⟨l, r, rfl, hl, hr⟩
      exact ⟨(l, r), ⟨hl, hr⟩, rfl⟩
    · rintro ⟨⟨l, r⟩, ⟨hl, hr⟩, rfl⟩
      exact ⟨l, r, rfl, hl, hr⟩
  rw [this, Set.ncard_image_of_injective]
  rintro ⟨l, r⟩ ⟨l', r'⟩ e
  simpa using e

end Product

open Product in
/-- Drill `dev.comb.paths.objects.same-cut/last-one-in-the-middle`. There are `5` ways in which the last
multiplication is `(M₁M₂)·(M₃M₄M₅M₆)` and `4` in which it is `(M₁M₂M₃)·(M₄M₅M₆)`. Every way takes five
multiplications. Also proved: the numbers `1, 2, 5, 14` for the factors `1, …, m` with `m = 2, 3, 4, 5`; that the
ways for the two factors are multiplied, for any two factors; and the sum `14 + 5 + 4 + 5 + 14 = 42` over the
five places of the last multiplication, which is the number of all ways. -/
theorem last_one_in_the_middle :
    (waysAt [1, 2] [3, 4, 5, 6]).ncard = 5 ∧ (waysAt [1, 2, 3] [4, 5, 6]).ncard = 4 ∧
    (∀ t ∈ ways [1, 2, 3, 4, 5, 6], t.steps = 5) ∧
    ((ways [1, 2]).ncard = 1 ∧ (ways [1, 2, 3]).ncard = 2 ∧ (ways [1, 2, 3, 4]).ncard = 5 ∧
      (ways [1, 2, 3, 4, 5]).ncard = 14) ∧
    (∀ u v, (waysAt u v).ncard = (ways u).ncard * (ways v).ncard) ∧
    ((waysAt [1] [2, 3, 4, 5, 6]).ncard = 14 ∧ (waysAt [1, 2, 3, 4] [5, 6]).ncard = 5 ∧
      (waysAt [1, 2, 3, 4, 5] [6]).ncard = 14 ∧ 14 + 5 + 4 + 5 + 14 = 42 ∧
      (ways [1, 2, 3, 4, 5, 6]).ncard = 42) := by
  refine ⟨?_, ?_, fun t ht => ?_, ⟨?_, ?_, ?_, ?_⟩, card_waysAt, ?_, ?_, ?_, rfl, ?_⟩
  case refine_3 =>
    have := length_factors t
    rw [show t.factors = [1, 2, 3, 4, 5, 6] from ht] at this
    simpa using this.symm
  all_goals
    simp only [card_waysAt, ways_eq, Set.ncard_coe_finset]
    decide +kernel

/-! ### Walks as lists of steps -/

/-- The walks of `m` steps from the height `0` to the height `h`, where each step is one of `S`. -/
def Walks (S : List ℤ) (m : ℕ) (h : ℤ) : Set (List ℤ) :=
  {l | l.length = m ∧ (∀ x ∈ l, x ∈ S) ∧ l.sum = h}

/-- The walk never goes below `0`: the height after each beginning is at least `0`. -/
def NeverBelow (l : List ℤ) : Prop := ∀ b ∈ l.inits, 0 ≤ b.sum

/-- The walk comes to the height `-1` at some time. -/
def Visits (l : List ℤ) : Prop := ∃ b ∈ l.inits, b.sum = -1

instance (l : List ℤ) : Decidable (NeverBelow l) := by unfold NeverBelow; infer_instance
instance (l : List ℤ) : Decidable (Visits l) := by unfold Visits; infer_instance

/-- All lists of `m` steps from `S`. -/
def lists (S : List ℤ) : ℕ → List (List ℤ)
  | 0 => [[]]
  | m + 1 => S.flatMap fun x => (lists S m).map (x :: ·)

lemma mem_lists (S : List ℤ) (m : ℕ) (l : List ℤ) :
    l ∈ lists S m ↔ l.length = m ∧ ∀ x ∈ l, x ∈ S := by
  induction m generalizing l with
  | zero => cases l <;> simp [lists]
  | succ m ih =>
    cases l with
    | nil => simp [lists]
    | cons a l => simp [lists, ih]; tauto

/-- A set of walks with a decidable property, as a finite set that can be computed. -/
lemma walks_eq (S : List ℤ) (m : ℕ) (h : ℤ) (P : List ℤ → Prop) [DecidablePred P] :
    {l ∈ Walks S m h | P l} = (((lists S m).filter fun l => l.sum = h ∧ P l).toFinset : Set (List ℤ)) := by
  ext l
  simp only [Walks, Set.mem_ofPred_eq, List.coe_toFinset, List.mem_filter, mem_lists, decide_eq_true_eq]
  tauto

/-! ### Which are Catalan numbers? -/

/-- A bracket as a step of a walk: up or down by `1`. -/
def toStep : DyckStep → ℤ
  | U => 1
  | D => -1

lemma sum_toStep (w : List DyckStep) : (w.map toStep).sum = (w.count U : ℤ) - w.count D := by
  induction w with
  | nil => rfl
  | cons a w ih => cases a <;> simp [toStep, ih] <;> ring

lemma toStep_injective : Function.Injective toStep := by
  intro a b h
  cases a <;> cases b <;> simp_all [toStep]

/-- The walks of `2n` steps up or down that end at `0` and never go below it are the balanced sequences of
`n` pairs of brackets. -/
lemma card_walks (n : ℕ) :
    {l ∈ Walks [1, -1] (2 * n) 0 | NeverBelow l}.ncard = Arche.Lessons.LatticePaths.Objects.C n := by
  symm
  rw [← Nat.card_coe_set_eq]
  refine Nat.card_eq_of_bijective (fun w => ⟨w.1.toList.map toStep, ⟨?_, ?_, ?_⟩, ?_⟩) ⟨?_, ?_⟩
  · rw [List.length_map, ← DyckWord.two_mul_semilength_eq_length, w.2]
  · intro x hx
    obtain ⟨a, -, rfl⟩ := List.mem_map.mp hx
    cases a <;> simp [toStep]
  · rw [sum_toStep, w.1.count_U_eq_count_D, sub_self]
  · intro b hb
    rw [List.prefix_iff_eq_take.mp ((List.mem_inits _ _).mp hb), ← List.map_take, sum_toStep]
    have := w.1.count_D_le_count_U b.length
    omega
  · intro w w' e
    exact Subtype.ext (DyckWord.ext (List.map_injective_iff.mpr toStep_injective
      (congrArg Subtype.val e)))
  · rintro ⟨l, ⟨len, steps, sum⟩, low⟩
    obtain ⟨w, rfl⟩ : ∃ w : List DyckStep, w.map toStep = l := by
      refine ⟨l.map fun x => if x = 1 then U else D, ?_⟩
      rw [List.map_map]
      refine (List.map_congr_left (g := id) fun x hx => ?_).trans (List.map_id l)
      have := steps x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at this
      rcases this with rfl | rfl <;> simp [toStep]
    rw [sum_toStep] at sum
    refine ⟨⟨⟨w, by omega, fun i => ?_⟩, ?_⟩, rfl⟩
    · have := low ((w.map toStep).take i) ((List.mem_inits _ _).mpr (List.take_prefix _ _))
      rw [← List.map_take, sum_toStep] at this
      omega
    · have := DyckWord.two_mul_semilength_eq_length (p := ⟨w, by omega, fun i => by
        have := low ((w.map toStep).take i) ((List.mem_inits _ _).mpr (List.take_prefix _ _))
        rw [← List.map_take, sum_toStep] at this
        omega⟩)
      rw [List.length_map] at len
      dsimp only at this
      omega

/-- The ways to divide `m` people into pairs: sets of pairs such that everybody is in exactly one of them. -/
def Pairings (m : ℕ) : Set (Finset (Finset (Fin m))) :=
  {P | (∀ p ∈ P, #p = 2) ∧ ∀ x, ∃! p, p ∈ P ∧ x ∈ p}

/-- In a division of `2n` people into pairs there are `n` pairs. -/
lemma card_of_pairing (n : ℕ) (P : Finset (Finset (Fin (2 * n)))) (h : P ∈ Pairings (2 * n)) : #P = n := by
  have disj : (P : Set (Finset (Fin (2 * n)))).PairwiseDisjoint id := by
    intro p hp q hq ne
    refine disjoint_left.mpr fun x hx hx' => ne ?_
    exact (h.2 x).unique ⟨hp, hx⟩ ⟨hq, hx'⟩
  have all : P.biUnion id = univ := by
    ext x
    obtain ⟨p, hp, -⟩ := h.2 x
    simpa using ⟨p, hp⟩
  have c := card_biUnion disj
  have two : ∑ p ∈ P, #(id p) = ∑ _p ∈ P, 2 := sum_congr rfl h.1
  rw [all, card_univ, Fintype.card_fin, two, sum_const, smul_eq_mul] at c
  omega

lemma four_people : (Pairings 4).ncard = 3 := by
  have : Pairings 4 = (((powersetCard 2 univ).powerset.filter fun P : Finset (Finset (Fin 4)) =>
      ∀ x, #{p ∈ P | x ∈ p} = 1 : Finset _) : Set (Finset (Finset (Fin 4)))) := by
    ext P
    simp only [Pairings, Set.mem_ofPred_eq, coe_filter, mem_powerset]
    refine and_congr ⟨fun h p hp => ?_, fun h p hp => ?_⟩ (forall_congr' fun x => ?_)
    · exact mem_powersetCard.mpr ⟨subset_univ _, h p hp⟩
    · exact (mem_powersetCard.mp (h hp)).2
    · rw [card_eq_one_iff_existsUnique]
      simp only [mem_filter]
  rw [this, Set.ncard_coe_finset]
  decide +kernel

/-- The numbers of the four options. The ways to put `n` different books in a row are the bijections from the
`n` places to the `n` books. -/
noncomputable def number : Fin 4 → ℕ → ℕ :=
  ![fun n => {l ∈ Walks [1, -1] (2 * n) 0 | NeverBelow l}.ncard, fun n => (Pairings (2 * n)).ncard,
    fun n => Nat.card (Fin n ≃ Fin n), fun n => #(triangulations (n + 2))]

/-- Drill `dev.comb.paths.objects.same-cut/which-are-catalan`. Let `C` be the sequence with `C₀ = 1` and
`Cₙ₊₁ = ∑ Cᵢ Cₙ₋ᵢ`. Then `C₁, C₂, C₃ = 1, 2, 5`, and among the four options exactly the walks and the polygons have
the number `Cₙ` for every `n ≥ 1`. Four people can form pairs in `3` ways, and three books can be put in a row in
`6` ways. A division of `2n` people into pairs has `n` pairs. -/
theorem which_are_catalan (C : ℕ → ℕ) (h₀ : C 0 = 1)
    (h : ∀ n, C (n + 1) = ∑ i ∈ range (n + 1), C i * C (n - i)) :
    (C 1 = 1 ∧ C 2 = 2 ∧ C 3 = 5) ∧
    (∀ i, (∀ n, 1 ≤ n → number i n = C n) ↔ i = 0 ∨ i = 3) ∧
    number 1 2 = 3 ∧ number 2 3 = 6 ∧
    ∀ n, ∀ P ∈ Pairings (2 * n), #P = n := by
  have c1 : C 1 = 1 := by simp [h 0, h₀]
  have c2 : C 2 = 2 := by simp [h 1, sum_range_succ, h₀, c1]
  have c3 : C 3 = 5 := by simp [h 2, sum_range_succ, h₀, c1, c2]
  have people : number 1 2 = 3 := four_people
  have books : number 2 3 = 6 := by
    change Nat.card (Fin 3 ≃ Fin 3) = 6
    rw [Nat.card_eq_fintype_card, Fintype.card_perm, Fintype.card_fin]
    rfl
  have same := Arche.Lessons.LatticePaths.Objects.determined C h₀ h
  refine ⟨⟨c1, c2, c3⟩, fun i => ?_, people, books, card_of_pairing⟩
  fin_cases i
  · exact ⟨fun _ => .inl rfl, fun _ n _ => (card_walks n).trans (same n).symm⟩
  · refine ⟨fun e => ?_, fun e => absurd e (by decide)⟩
    have := e 2 (by decide)
    change number 1 2 = _ at this
    omega
  · refine ⟨fun e => ?_, fun e => absurd e (by decide)⟩
    have := e 3 (by decide)
    change number 2 3 = _ at this
    omega
  · exact ⟨fun _ => .inr rfl, fun _ n _ =>
      (Arche.Lessons.LatticePaths.Objects.polygons n).trans (same n).symm⟩

/-! ### Three branches -/

/-- The objects of the drill: empty, or a node with a left, a middle and a right object. -/
inductive Tree3
  | empty
  | node (l m r : Tree3)

/-- The number of nodes. -/
def Tree3.nodes : Tree3 → ℕ
  | empty => 0
  | node l m r => l.nodes + (m.nodes + r.nodes) + 1

/-- The series in which the coefficient of `Xⁿ` is the number of the objects of size `n`. -/
noncomputable def series {A : Type} (size : A → ℕ) : ℤ⟦X⟧ := .mk fun n => (Nat.card {a // size a = n} : ℤ)

/-- The pairs of total size `n`, sorted by the two sizes. -/
def sortPairs {A B : Type} (a : A → ℕ) (b : B → ℕ) (n : ℕ) :
    {p : A × B // a p.1 + b p.2 = n} ≃ Σ q : antidiagonal n, {x // a x = q.1.1} × {y // b y = q.1.2} where
  toFun p := ⟨⟨(a p.1.1, b p.1.2), mem_antidiagonal.mpr p.2⟩, ⟨p.1.1, rfl⟩, ⟨p.1.2, rfl⟩⟩
  invFun q := ⟨(q.2.1.1, q.2.2.1), by
    rw [q.2.1.2, q.2.2.2]; exact mem_antidiagonal.mp q.1.2⟩
  left_inv _ := rfl
  right_inv := by
    rintro ⟨⟨⟨i, j⟩, h⟩, ⟨x, hx⟩, ⟨y, hy⟩⟩
    dsimp only at hx hy
    subst hx hy
    rfl

/-- Pairs belong to the product of the series, if there are finitely many objects of each size. -/
lemma series_pairs {A B : Type} (a : A → ℕ) (b : B → ℕ) [∀ n, Finite {x // a x = n}]
    [∀ n, Finite {y // b y = n}] :
    series (fun p : A × B => a p.1 + b p.2) = series a * series b := by
  ext n
  rw [coeff_mul, series, coeff_mk, Nat.card_congr (sortPairs a b n), Nat.card_sigma]
  simp only [Nat.card_prod, series, coeff_mk]
  push_cast
  exact sum_coe_sort (antidiagonal n) fun q =>
    (Nat.card {x // a x = q.1} : ℤ) * (Nat.card {y // b y = q.2} : ℤ)

/-- An object with `n + 1` nodes is a triple of objects with `n` nodes in total. -/
def cutNode (n : ℕ) : {t : Tree3 // t.nodes = n + 1} ≃
    {p : Tree3 × Tree3 × Tree3 // p.1.nodes + (p.2.1.nodes + p.2.2.nodes) = n} where
  toFun
    | ⟨.empty, h⟩ => absurd h (by simp [Tree3.nodes])
    | ⟨.node l m r, h⟩ => ⟨(l, m, r), by simpa [Tree3.nodes] using h⟩
  invFun p := ⟨.node p.1.1 p.1.2.1 p.1.2.2, by rw [Tree3.nodes, p.2]⟩
  left_inv
    | ⟨.empty, h⟩ => absurd h (by simp [Tree3.nodes])
    | ⟨.node l m r, h⟩ => rfl
  right_inv _ := rfl

lemma one_empty : Nat.card {t : Tree3 // t.nodes = 0} = 1 := by
  rw [Nat.card_eq_one_iff_unique]
  have all (t : {t : Tree3 // t.nodes = 0}) : t = ⟨.empty, rfl⟩ := by
    obtain ⟨_ | _, h⟩ := t
    · rfl
    · simp [Tree3.nodes] at h
  exact ⟨⟨fun a b => (all a).trans (all b).symm⟩, ⟨⟨.empty, rfl⟩⟩⟩

/-- There are only finitely many objects with `n` nodes, so that they can be counted. -/
lemma finite_nodes (n : ℕ) : Finite {t : Tree3 // t.nodes = n} := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases n with _ | n
    · exact Nat.finite_of_card_ne_zero (by rw [one_empty]; decide)
    · have small (k : ℕ) (hk : k ≤ n) : Finite {t : Tree3 // t.nodes = k} := ih k (by omega)
      have two (k : ℕ) (hk : k ≤ n) :
          Finite {p : Tree3 × Tree3 // p.1.nodes + p.2.nodes = k} := by
        have (q : antidiagonal k) :
            Finite ({x : Tree3 // x.nodes = q.1.1} × {y : Tree3 // y.nodes = q.1.2}) := by
          have := mem_antidiagonal.mp q.2
          have := small q.1.1 (by omega)
          have := small q.1.2 (by omega)
          infer_instance
        exact .of_equiv _ (sortPairs _ _ k).symm
      have (q : antidiagonal n) : Finite ({x : Tree3 // x.nodes = q.1.1} ×
          {y : Tree3 × Tree3 // y.1.nodes + y.2.nodes = q.1.2}) := by
        have := mem_antidiagonal.mp q.2
        have := small q.1.1 (by omega)
        have := two q.1.2 (by omega)
        infer_instance
      have := Finite.of_equiv _
        (sortPairs Tree3.nodes (fun p : Tree3 × Tree3 => p.1.nodes + p.2.nodes) n).symm
      exact .of_equiv _ (cutNode n).symm

lemma equation : series Tree3.nodes = 1 + X * series Tree3.nodes ^ 3 := by
  have := finite_nodes
  have (n : ℕ) : Finite {p : Tree3 × Tree3 // p.1.nodes + p.2.nodes = n} := by
    have (q : antidiagonal n) :
        Finite ({x : Tree3 // x.nodes = q.1.1} × {y : Tree3 // y.nodes = q.1.2}) := inferInstance
    exact .of_equiv _ (sortPairs _ _ n).symm
  have cube : series Tree3.nodes ^ 3 =
      series fun p : Tree3 × Tree3 × Tree3 => p.1.nodes + (p.2.1.nodes + p.2.2.nodes) := by
    rw [series_pairs Tree3.nodes fun p : Tree3 × Tree3 => p.1.nodes + p.2.nodes,
      series_pairs Tree3.nodes Tree3.nodes]
    ring
  rw [cube]
  ext n
  rcases n with _ | n
  · simp [series, -Nat.card_eq_fintype_card, one_empty]
  · rw [map_add, coeff_succ_X_mul, coeff_one, ite_eq_right (by omega), zero_add, series, series, coeff_mk,
      coeff_mk, Nat.card_congr (cutNode n)]

/-- The right sides of the four options. -/
noncomputable def rightSide (T : ℤ⟦X⟧) : Fin 4 → ℤ⟦X⟧ :=
  ![1 + 3 * X * T, 1 + X ^ 3 * T, 1 + X * T ^ 3, (1 + X * T) ^ 3]

/-- Drill `dev.comb.paths.objects.same-cut/three-branches`. For each `n` there are finitely many objects with
`n` nodes. Let `T` be the series of their numbers. Then `T = 1 + X T³`, and `T` satisfies none of the three other
equations. The first coefficients are `1, 1, 3, 12`. -/
theorem three_branches :
    (∀ n, Finite {t : Tree3 // t.nodes = n}) ∧
    (∀ i, series Tree3.nodes = rightSide (series Tree3.nodes) i ↔ i = 2) ∧
    (coeff 0 (series Tree3.nodes) = 1 ∧ coeff 1 (series Tree3.nodes) = 1 ∧
      coeff 2 (series Tree3.nodes) = 3 ∧ coeff 3 (series Tree3.nodes) = 12) := by
  have e := equation
  generalize series Tree3.nodes = T at e
  have c0 : coeff 0 T = 1 := by rw [e]; simp
  have rec3 (n : ℕ) : coeff (n + 1) T = coeff n (T * (T * T)) := by
    conv_lhs => rw [e]
    rw [map_add, coeff_succ_X_mul, coeff_one, ite_eq_right (by omega), zero_add]
    congr 1; ring
  have prod (n : ℕ) (A B : ℤ⟦X⟧) : coeff n (A * B) = ∑ i ∈ range (n + 1), coeff i A * coeff (n - i) B := by
    rw [coeff_mul, Nat.sum_antidiagonal_eq_sum_range_succ fun i j => coeff i A * coeff j B]
  have c1 : coeff 1 T = 1 := by
    rw [rec3 0]; norm_num [prod, sum_range_succ, c0, -coeff_zero_eq_constantCoeff]
  have c2 : coeff 2 T = 3 := by
    rw [rec3 1]; norm_num [prod, sum_range_succ, c0, c1, -coeff_zero_eq_constantCoeff]
  have c3 : coeff 3 T = 12 := by
    rw [rec3 2]; norm_num [prod, sum_range_succ, c0, c1, c2, -coeff_zero_eq_constantCoeff]
  refine ⟨finite_nodes, fun i => ?_, c0, c1, c2, c3⟩
  have k0 : constantCoeff T = 1 := by simpa using c0
  fin_cases i
  · refine ⟨fun h => ?_, fun h => absurd h (by decide)⟩
    have h := congrArg (coeff 1) (show T = 1 + 3 * X * T from h)
    rw [show 1 + 3 * X * T = 1 + X * (T + T + T) by ring, map_add, coeff_succ_X_mul, coeff_one, c1] at h
    simp [k0] at h
  · refine ⟨fun h => ?_, fun h => absurd h (by decide)⟩
    have h := congrArg (coeff 1) (show T = 1 + X ^ 3 * T from h)
    rw [show 1 + X ^ 3 * T = 1 + X * (X * (X * T)) by ring, map_add, coeff_succ_X_mul, coeff_one, c1] at h
    simp at h
  · exact ⟨fun _ => rfl, fun _ => e⟩
  · refine ⟨fun h => ?_, fun h => absurd h (by decide)⟩
    have h := congrArg (coeff 1) (show T = (1 + X * T) ^ 3 from h)
    rw [show (1 + X * T) ^ 3 = 1 + X * (T * (3 + 3 * (X * T) + (X * T) ^ 2)) by ring, map_add,
      coeff_succ_X_mul, coeff_one, c1] at h
    simp [k0, show constantCoeff (3 : ℤ⟦X⟧) = 3 from map_ofNat _ 3] at h

/-! ### One or two -/

/-- The numbers with `m₀ = 1` and `mₙ₊₁ = mₙ + (m₀mₙ₋₁ + … + mₙ₋₁m₀)`. -/
def m : ℕ → ℕ
  | 0 => 1
  | n + 1 => m n + ∑ i : Fin n, m i * m (n - 1 - i)

lemma m_rule (n : ℕ) : m (n + 2) = m (n + 1) + ∑ i ∈ range (n + 1), m i * m (n - i) := by
  rw [m, Fin.sum_univ_eq_sum_range (fun i => m i * m (n + 1 - 1 - i)), Nat.add_sub_cancel]

/-- The walk from the height `h` ends at `0` and never goes below it. -/
def EndsWell (h : ℤ) (l : List ℤ) : Prop := h + l.sum = 0 ∧ ∀ b ∈ l.inits, 0 ≤ h + b.sum

instance (h : ℤ) (l : List ℤ) : Decidable (EndsWell h l) := by unfold EndsWell; infer_instance

lemma endsWell_cons (h x : ℤ) (l : List ℤ) : EndsWell h (x :: l) ↔ 0 ≤ h ∧ EndsWell (h + x) l := by
  simp only [EndsWell, List.sum_cons, List.inits_cons, List.mem_cons, List.mem_map, forall_eq_or_imp,
    List.sum_nil, add_zero, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂, add_assoc]
  tauto

lemma not_endsWell {h : ℤ} (neg : h < 0) (l : List ℤ) : ¬ EndsWell h l := fun e => by
  have := e.2 [] ((List.mem_inits _ _).mpr List.nil_prefix)
  rw [List.sum_nil] at this
  omega

lemma nodup_lists (n : ℕ) : (lists [1, -1, 0] n).Nodup := by
  induction n with
  | zero => simp [lists]
  | succ n ih =>
    have inj (x : ℤ) : Function.Injective (x :: · : List ℤ → List ℤ) := List.cons_injective
    rw [lists, List.nodup_flatMap]
    refine ⟨fun x _ => ih.map (inj x), ?_⟩
    simp [Function.onFun, List.disjoint_left]

/-- The number of these walks from the height `h`. -/
def count (n : ℕ) (h : ℤ) : ℕ := (lists [1, -1, 0] n).countP fun l => EndsWell h l

lemma count_neg (n : ℕ) {h : ℤ} (neg : h < 0) : count n h = 0 :=
  List.countP_eq_zero.mpr fun l _ => by simpa using not_endsWell neg l

/-- Take away the first step. -/
lemma count_succ (n : ℕ) (h : ℕ) :
    count (n + 1) h = count n (h + 1 : ℕ) + count n (h - 1 : ℤ) + count n h := by
  simp only [count, lists, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.countP_append,
    List.countP_map, Function.comp_def, endsWell_cons, Nat.cast_nonneg, true_and, add_zero]
  push_cast
  rw [← add_assoc, sub_eq_add_neg]

/-- The walks from the height `h` have the series `Xʰ Mʰ⁺¹`. -/
lemma coeff_count {R : Type*} [CommRing R] (M : R⟦X⟧) (e : M = 1 + X * M + X ^ 2 * M ^ 2) (n h : ℕ) :
    coeff n (X ^ h * M ^ (h + 1)) = (count n h : R) := by
  induction n generalizing h with
  | zero =>
    rcases h with _ | h
    · have c0 : constantCoeff M = 1 := by rw [e]; simp
      simp [c0, count, lists, EndsWell]
    · have : ¬ EndsWell ((h + 1 : ℕ) : ℤ) [] := fun w => by
        have := w.1
        simp only [List.sum_nil] at this
        omega
      push_cast at this
      simp [count, lists, this, pow_succ]
  | succ n ih =>
    rw [count_succ]
    rcases h with _ | h
    · have : X ^ 0 * M ^ (0 + 1) = 1 + X * (X ^ 1 * M ^ (1 + 1) + X ^ 0 * M ^ (0 + 1)) := by
        linear_combination e
      rw [this, map_add, coeff_succ_X_mul, map_add, ih, ih, coeff_one, ite_eq_right (by omega),
        count_neg n (show ((0 : ℕ) : ℤ) - 1 < 0 by decide)]
      simp
    · have : X ^ (h + 1) * M ^ (h + 1 + 1) = X * (X ^ (h + 1 + 1) * M ^ (h + 1 + 1 + 1) +
          X ^ h * M ^ (h + 1) + X ^ (h + 1) * M ^ (h + 1 + 1)) := by
        linear_combination X ^ (h + 1) * M ^ (h + 1) * e
      rw [this, coeff_succ_X_mul, map_add, map_add, ih, ih, ih,
        show ((h + 1 : ℕ) : ℤ) - 1 = h by push_cast; ring]
      push_cast
      ring

lemma card_level (n : ℕ) : {l ∈ Walks [1, -1, 0] n 0 | NeverBelow l}.ncard = count n 0 := by
  rw [walks_eq, Set.ncard_coe_finset, List.toFinset_card_of_nodup ((nodup_lists n).filter _), count,
    List.countP_eq_length_filter]
  simp only [EndsWell, NeverBelow, zero_add]
  congr!

/-- Drill `dev.comb.paths.objects.same-cut/one-or-two`. Let `M` be a series over any commutative ring with
`M = 1 + XM + X²M²`. Then `m₀ = m₁ = 1`, `m₂ = 2`, `m₃ = 4`, `m₄ = 9`, and `mₙ₊₂` is the sum of `mₙ₊₁` and all `mᵢmⱼ` with
`i + j = n`. There is exactly one such series. For every `n` the number `mₙ` is the number of walks of `n` steps,
each up, down or level, that begin and end at `0` and never go below it. -/
theorem one_or_two {R : Type*} [CommRing R] :
    (∀ M : R⟦X⟧, M = 1 + X * M + X ^ 2 * M ^ 2 →
      (coeff 0 M = 1 ∧ coeff 1 M = 1) ∧ (coeff 2 M = 2 ∧ coeff 3 M = 4 ∧ coeff 4 M = 9) ∧
      (∀ n, coeff (n + 2) M = coeff (n + 1) M + ∑ p ∈ antidiagonal n, coeff p.1 M * coeff p.2 M) ∧
      ∀ n, coeff n M = ({l ∈ Walks [1, -1, 0] n 0 | NeverBelow l}.ncard : R)) ∧
    ∃! M : R⟦X⟧, M = 1 + X * M + X ^ 2 * M ^ 2 := by
  have form (M : R⟦X⟧) : 1 + X * M + X ^ 2 * M ^ 2 = 1 + X * (M + X * (M * M)) := by ring
  have step (M : R⟦X⟧) (h : M = 1 + X * M + X ^ 2 * M ^ 2) :
      coeff 0 M = 1 ∧ coeff 1 M = 1 ∧
      ∀ n, coeff (n + 2) M = coeff (n + 1) M + ∑ p ∈ antidiagonal n, coeff p.1 M * coeff p.2 M := by
    rw [form] at h
    have c0 : coeff 0 M = 1 := by rw [h]; simp
    refine ⟨c0, ?_, fun n => ?_⟩
    · conv_lhs => rw [h]
      rw [map_add, coeff_succ_X_mul, map_add, c0]
      simp [coeff_one]
    · conv_lhs => rw [h]
      rw [map_add, coeff_succ_X_mul, map_add, coeff_succ_X_mul, coeff_mul, coeff_one,
        ite_eq_right (by omega), zero_add]
  constructor
  · intro M h
    obtain ⟨c0, c1, rule⟩ := step M h
    have rule' (n : ℕ) := (rule n).trans (congrArg _
      (Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => coeff i M * coeff j M) n))
    have c2 : coeff 2 M = 2 := by
      rw [rule' 0]; norm_num [sum_range_succ, c0, c1, -coeff_zero_eq_constantCoeff]
    have c3 : coeff 3 M = 4 := by
      rw [rule' 1]; norm_num [sum_range_succ, c0, c1, c2, -coeff_zero_eq_constantCoeff]
    have c4 : coeff 4 M = 9 := by
      rw [rule' 2]; norm_num [sum_range_succ, c0, c1, c2, c3, -coeff_zero_eq_constantCoeff]
    refine ⟨⟨c0, c1⟩, ⟨c2, c3, c4⟩, rule, fun n => ?_⟩
    rw [card_level]
    simpa using coeff_count M h n 0
  · refine ⟨.mk fun n => (m n : R), ?_, fun M h => ?_⟩
    · dsimp only
      rw [form]
      ext n
      rcases n with _ | _ | n
      · simp [m]
      · rw [map_add, coeff_succ_X_mul, map_add]
        simp [m, coeff_one]
      · rw [map_add, coeff_succ_X_mul, map_add, coeff_succ_X_mul, coeff_mul, coeff_one,
          ite_eq_right (by omega), zero_add]
        simp only [coeff_mk]
        rw [m_rule, Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => (m i : R) * m j)]
        push_cast
        rfl
    · obtain ⟨c0, c1, rule⟩ := step M h
      ext n
      rw [coeff_mk]
      induction n using Nat.strong_induction_on with
      | _ n ih =>
        rcases n with _ | _ | n
        · rw [c0]; simp [m]
        · rw [c1]; simp [m]
        · rw [rule, ih (n + 1) (by omega), m_rule,
            Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => coeff i M * coeff j M)]
          push_cast
          congr 1
          refine sum_congr rfl fun i hi => ?_
          rw [mem_range] at hi
          rw [ih i (by omega), ih (n - i) (by omega)]

/-! ### Exchange the beginning -/

/-- Turn a bracket round. -/
def turn : DyckStep → DyckStep
  | U => D
  | D => U

/-- `w'` arises from `w` in this way: `b` is the shortest beginning of `w` that has more brackets of the kind
`x` than of the other kind, every bracket in `b` is turned round, and the rest `r` stays. -/
def Exchanged (x : DyckStep) (w w' : List DyckStep) : Prop :=
  ∃ b r, w = b ++ r ∧ w' = b.map turn ++ r ∧ b.count (turn x) < b.count x ∧
    ∀ k < b.length, (b.take k).count x ≤ (b.take k).count (turn x)

lemma turn_turn (x : DyckStep) : turn (turn x) = x := by cases x <;> rfl

lemma count_turn (x : DyckStep) (b : List DyckStep) : (b.map turn).count x = b.count (turn x) := by
  have inj : Function.Injective turn := fun a b h => by rw [← turn_turn a, h, turn_turn]
  conv_lhs => rw [← turn_turn x]
  exact List.count_map_of_injective b turn inj (turn x)

/-- The step leads back, if the two kinds of brackets change their parts. -/
lemma Exchanged.back {x : DyckStep} {w w' : List DyckStep} (h : Exchanged x w w') :
    Exchanged (turn x) w' w := by
  obtain ⟨b, r, rfl, rfl, more, first⟩ := h
  refine ⟨b.map turn, r, rfl, ?_, ?_, fun k hk => ?_⟩
  · rw [List.map_map, show turn ∘ turn = id from funext turn_turn, List.map_id]
  · rwa [count_turn, count_turn, turn_turn, turn_turn]
  · rw [List.length_map] at hk
    rw [← List.map_take, count_turn, count_turn, turn_turn]
    exact first k hk

/-- There is only one result. -/
lemma Exchanged.unique {x : DyckStep} {w w₁ w₂ : List DyckStep} (h₁ : Exchanged x w w₁)
    (h₂ : Exchanged x w w₂) : w₁ = w₂ := by
  obtain ⟨b, r, rfl, rfl, more, first⟩ := h₁
  obtain ⟨b', r', e, rfl, more', first'⟩ := h₂
  have len : b.length = b'.length := by
    rcases lt_trichotomy b.length b'.length with l | l | l
    · have := first' _ l
      rw [← List.take_append_of_le_length l.le (l₂ := r'), ← e, List.take_left] at this
      omega
    · exact l
    · have := first _ l
      rw [← List.take_append_of_le_length l.le (l₂ := r), e, List.take_left] at this
      omega
  obtain ⟨rfl, rfl⟩ := List.append_inj e len
  rfl

/-- The sequence `())()(` of the question. -/
def mistaken : List DyckStep := [U, D, D, U, D, U]

/-- The four options. -/
def results : Fin 4 → List DyckStep :=
  ![[D, U, U, U, D, U], [D, U, U, D, U, D], [D, U, U, D, D, U], [D, U, U, U, D, D]]

/-- Drill `dev.comb.paths.objects.same-cut/exchange-the-beginning`. The result is option `0` and no other one.
The shortest beginning with more closing brackets has three signs, and it becomes `)((`. The result has four
opening and two closing brackets. For every sequence of brackets the step has at most one result, and the step
that looks for the shortest beginning with more opening brackets leads back. Option `1` is the whole sequence
turned round, in option `2` the first four brackets are turned instead of three, and in option `3` the last three
brackets did not stay. -/
theorem exchange_the_beginning :
    (∀ i, Exchanged D mistaken (results i) ↔ i = 0) ∧
    ((mistaken.take 3).count U < (mistaken.take 3).count D ∧
      (∀ k < 3, (mistaken.take k).count D ≤ (mistaken.take k).count U) ∧
      (mistaken.take 3).map turn = [D, U, U]) ∧
    ((results 0).count U = 4 ∧ (results 0).count D = 2) ∧
    (∀ w w₁ w₂, Exchanged D w w₁ → Exchanged D w w₂ → w₁ = w₂) ∧
    (∀ w w', Exchanged D w w' → Exchanged U w' w) ∧
    results 1 = mistaken.map turn ∧
    results 2 = (mistaken.take 4).map turn ++ mistaken.drop 4 ∧
    ((results 3).take 3 = (mistaken.take 3).map turn ∧ (results 3).drop 3 ≠ mistaken.drop 3) := by
  have key : Exchanged D mistaken (results 0) :=
    ⟨[U, D, D], [U, D, U], rfl, rfl, by decide, by decide⟩
  refine ⟨fun i => ⟨fun h => ?_, fun h => h ▸ key⟩, by decide, by decide, fun _ _ _ h h' => h.unique h',
    fun _ _ h => h.back, by decide, by decide, by decide⟩
  have e := key.unique h
  clear h
  revert i
  decide

/-! ### Walks below zero -/

/-- Follow a walk from the height `h`, and exchange up and down in each step until the height is `-1`. The
steps after this stay as they are. -/
def reflect : ℤ → List ℤ → List ℤ
  | _, [] => []
  | h, x :: l => if h = -1 then x :: l else -x :: reflect (h + x) l

/-- Drill `dev.comb.paths.objects.same-cut/walks-below-zero`. Of the `70 = C(8,4)` walks of eight steps from `0` to
`0`, exactly `56` come to the height `-1` and exactly `14` never go below `0`. The reflection of the part before
the first visit at `-1` is a bijection from the `56` walks to all walks of eight steps from `-2` to `0`, that is,
those whose steps have the sum `2`. These have `5` steps up and `3` down, and there are `C(8,5) = 56`. -/
theorem walks_below_zero :
    ((Walks [1, -1] 8 0).ncard = 70 ∧ Nat.choose 8 4 = 70) ∧
    {l ∈ Walks [1, -1] 8 0 | Visits l}.ncard = 56 ∧
    {l ∈ Walks [1, -1] 8 0 | NeverBelow l}.ncard = 14 ∧
    (∀ l ∈ Walks [1, -1] 8 0, NeverBelow l ↔ ¬ Visits l) ∧
    Set.BijOn (reflect 0) {l ∈ Walks [1, -1] 8 0 | Visits l} (Walks [1, -1] 8 2) ∧
    (∀ l ∈ Walks [1, -1] 8 2, l.count 1 = 5 ∧ l.count (-1) = 3) ∧
    ((Walks [1, -1] 8 2).ncard = 56 ∧ Nat.choose 8 5 = 56) := by
  have all (h : ℤ) : Walks [1, -1] 8 h =
      (((lists [1, -1] 8).filter fun l => l.sum = h ∧ True).toFinset : Set (List ℤ)) := by
    rw [← walks_eq]; simp
  rw [all, all, ← all 0]
  simp only [walks_eq, Set.ncard_coe_finset]
  refine ⟨by rw [all, Set.ncard_coe_finset]; decide +kernel, by decide +kernel, by decide +kernel, ?_, ?_, ?_,
    by decide +kernel⟩
  · rw [all]
    simp only [mem_coe, List.mem_toFinset]
    decide +kernel
  · refine Set.InvOn.bijOn (f' := reflect (-2)) ⟨?_, ?_⟩ ?_ ?_ <;>
      simp only [Set.LeftInvOn, Set.RightInvOn, Set.MapsTo, mem_coe, List.mem_toFinset]
    all_goals decide +kernel
  · simp only [mem_coe, List.mem_toFinset]
    decide +kernel

end Arche.Drills.Items.SameCut
