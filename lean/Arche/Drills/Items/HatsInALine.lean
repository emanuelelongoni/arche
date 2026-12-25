import Mathlib.Data.Set.Card
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Order.Setoid.Partition
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Tactic
import Arche.Lessons.First.W1Maps.InheritedChoice

/-!
Certificates for the drills of `library/drills/dev.set.maps.choice.hats-in-a-line.yaml`.

Lean has an axiom of choice of its own, `Classical.choice`, and it derives the law of excluded middle from
it. So a proof in Lean does not show by itself that a statement holds without the axiom of choice. Where
that is the point of a drill, the axiom of choice is a proposition, `ChoiceFunctions`, stated with maps as
graphs, as in set theory; excluded middle is a hypothesis where it is needed; and the proof does not use
`Classical.choice`. This holds for the theorems `least_named`, `for_ever` and `where_is_the_choice`. That
the axiom of choice cannot be proved from the other axioms of set theory is not proved here.
-/

set_option autoImplicit false

namespace Arche.Drills.Items.HatsInALine

open Function Arche.Lessons.First.W1Maps.InheritedQuotients
  Arche.Lessons.First.W1Maps.InheritedChoice

universe u

/-! ### Rule or no rule? -/

/-- The rule `R` names an element of every set of the family `F`: for each `A` in `F` exactly one `a` fits
the rule, and this `a` is an element of `A`. -/
def Names {U : Type*} (R : Set U → U → Prop) (F : Set (Set U)) : Prop :=
  ∀ A ∈ F, (∃! a, R A a) ∧ ∀ a, R A a → a ∈ A

/-- The rule "the middle": `a` is `(u + v) / 2`, where `A` is the set of all `x` with `u < x < v`. -/
def Middle (A : Set ℝ) (a : ℝ) : Prop := ∃ u v, u < v ∧ A = Set.Ioo u v ∧ a = (u + v) / 2

/-- Every non-empty set of natural numbers has exactly one smallest element. The proof uses excluded middle,
which is a hypothesis here, and it does not use Lean's axiom of choice. -/
theorem least_named (em : ∀ p : Prop, p ∨ ¬ p) (A : Set ℕ) (hA : A.Nonempty) : ∃! n, IsLeast A n := by
  have key : ∀ k, (∃ m, IsLeast A m) ∨ ∀ j ∈ A, k ≤ j := fun k => by
    induction k with
    | zero => exact Or.inr fun j _ => Nat.zero_le j
    | succ k ih =>
      rcases ih with h | h
      · exact Or.inl h
      · rcases em (k ∈ A) with hk | hk
        · exact Or.inl ⟨k, hk, fun j hj => h j hj⟩
        · exact Or.inr fun j hj => Nat.lt_of_le_of_ne (h j hj) fun e => hk (e ▸ hj)
  obtain ⟨n, hn⟩ := hA
  rcases key (n + 1) with ⟨m, hm⟩ | h
  · exact ⟨m, hm, fun k hk => Nat.le_antisymm (hk.2 hm.1) (hm.2 hk.1)⟩
  · exact absurd (h n hn) (Nat.not_succ_le_self n)

/-- Drill `dev.set.maps.choice.hats-in-a-line/find-a-rule`. The rule "the smallest" names an element of every
non-empty set of natural numbers, and of every non-empty finite set of real numbers. The rule "the middle"
names an element of every set of all `x` with `u < x < v`, where `u < v`; in particular the set determines
its middle. For all non-empty sets of real numbers both rules fail. The set of all `x > 0` is not empty, has
no smallest number, and is not of the form `u < x < v`. The set `{0, 1}` lies symmetrically about `1/2`,
which does not belong to it. -/
theorem find_a_rule :
    Names IsLeast {A : Set ℕ | A.Nonempty} ∧
    Names IsLeast {A : Set ℝ | A.Nonempty ∧ A.Finite} ∧
    Names Middle {A : Set ℝ | ∃ u v, u < v ∧ A = Set.Ioo u v} ∧
    (¬ Names IsLeast {A : Set ℝ | A.Nonempty} ∧ ¬ Names Middle {A : Set ℝ | A.Nonempty}) ∧
    ({x : ℝ | 0 < x}.Nonempty ∧ (¬ ∃ a, IsLeast {x : ℝ | 0 < x} a) ∧ ¬ ∃ a, Middle {x : ℝ | 0 < x} a) ∧
    ((∀ x : ℝ, x ∈ ({0, 1} : Set ℝ) ↔ 2 * (1 / 2) - x ∈ ({0, 1} : Set ℝ)) ∧
      (1 / 2 : ℝ) ∉ ({0, 1} : Set ℝ)) := by
  have pos : {x : ℝ | 0 < x}.Nonempty := ⟨1, show (0 : ℝ) < 1 from one_pos⟩
  have noLeast : ¬ ∃ a, IsLeast {x : ℝ | 0 < x} a := fun ⟨a, ha, h⟩ => by
    have ha' : 0 < a := ha
    have : a ≤ a / 2 := h (half_pos ha')
    linarith
  have noMiddle : ¬ ∃ a, Middle {x : ℝ | 0 < x} a := fun ⟨a, u, v, huv, e, _⟩ => by
    have h : max v 1 ∈ {x : ℝ | 0 < x} := lt_of_lt_of_le one_pos (le_max_right v 1)
    rw [e] at h
    exact absurd h.2 (not_lt.mpr (le_max_left v 1))
  refine ⟨fun A hA => ⟨least_named Classical.em A hA, fun a h => h.1⟩, fun A hA => ⟨?_, fun a h => h.1⟩,
    ?_, ⟨fun H => noLeast (H _ pos).1.exists, fun H => noMiddle (H _ pos).1.exists⟩,
    ⟨pos, noLeast, noMiddle⟩, fun x => ?_, by norm_num⟩
  · obtain ⟨a, ha, h⟩ := Set.exists_min_image A id hA.2 hA.1
    exact ⟨a, ⟨ha, h⟩, fun b hb => hb.unique ⟨ha, h⟩⟩
  · rintro A ⟨u, v, huv, rfl⟩
    refine ⟨⟨(u + v) / 2, ⟨u, v, huv, rfl, rfl⟩, ?_⟩, ?_⟩
    · rintro a ⟨u', v', huv', e, rfl⟩
      have h1 := congrArg sInf e
      have h2 := congrArg sSup e
      rw [csInf_Ioo huv, csInf_Ioo huv'] at h1
      rw [csSup_Ioo huv, csSup_Ioo huv'] at h2
      rw [h1, h2]
    · rintro a ⟨u', v', huv', e, rfl⟩
      rw [e]
      constructor <;> linarith
  · simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro (h | h)
      · right; linarith
      · left; linarith
    · rintro (h | h)
      · right; linarith
      · left; linarith

/-- Drill `dev.set.maps.choice.hats-in-a-line/for-ever`. The sets `X 0, X 1, X 2, …` are numbered from `0`
here, and a list of length `n` has its entries in `X 0, …, X (n - 1)`. For non-empty sets the first three
lines are right: there is an element of the first set, every list can be made longer by one entry, and for
every `n` there is a list of length `n`. The last line does not follow from the third by its form: for every
`n` there is a list of `n` natural numbers that become smaller and smaller, and there is no endless sequence
of this kind. If the axiom of choice is assumed, there is a sequence `x` with `x n` in `X n` for all `n`; it
is given by its graph. -/
theorem for_ever :
    (∀ (U : Type u) (X : ℕ → Set U), (∀ n, (X n).Nonempty) →
      (∃ x, x ∈ X 0) ∧
      (∀ (n : ℕ) (x : Fin n → U), (∀ i : Fin n, x i ∈ X i) →
        ∃ y : Fin (n + 1) → U, (∀ i : Fin (n + 1), y i ∈ X i) ∧ ∀ i : Fin n, y i.castSucc = x i) ∧
      (∀ n : ℕ, ∃ x : Fin n → U, ∀ i : Fin n, x i ∈ X i)) ∧
    ((∀ n : ℕ, ∃ x : Fin n → ℕ, ∀ i j, i < j → x j < x i) ∧
      ¬ ∃ x : ℕ → ℕ, ∀ i j, i < j → x j < x i) ∧
    (ChoiceFunctions.{u} → ∀ (U : Type u) (X : ℕ → Set U), (∀ n, (X n).Nonempty) →
      ∃ x : ℕ → U → Prop, IsMap x ∧ ∀ n a, x n a → a ∈ X n) := by
  refine ⟨fun U X ne => ?_, ⟨fun n => ⟨fun i => n - i, fun i j h => ?_⟩, ?_⟩, fun ac U X ne => ?_⟩
  · have longer : ∀ (n : ℕ) (x : Fin n → U), (∀ i : Fin n, x i ∈ X i) →
        ∃ y : Fin (n + 1) → U, (∀ i : Fin (n + 1), y i ∈ X i) ∧ ∀ i : Fin n, y i.castSucc = x i := by
      intro n x hx
      obtain ⟨a, ha⟩ := ne n
      refine ⟨fun i => if h : i.val < n then x ⟨i.val, h⟩ else a, fun i => ?_, fun i => dite_eq_left i.isLt⟩
      by_cases h : i.val < n
      · change (if h : i.val < n then x ⟨i.val, h⟩ else a) ∈ X i.val
        rw [dite_eq_left h]
        exact hx ⟨i.val, h⟩
      · change (if h : i.val < n then x ⟨i.val, h⟩ else a) ∈ X i.val
        have e : i.val = n := Nat.le_antisymm (Nat.le_of_lt_succ i.isLt) (Nat.le_of_not_lt h)
        rw [dite_eq_right h, e]
        exact ha
    refine ⟨ne 0, longer, fun n => ?_⟩
    induction n with
    | zero => exact ⟨fun i => i.elim0, fun i => i.elim0⟩
    | succ n ih =>
      obtain ⟨x, hx⟩ := ih
      obtain ⟨y, hy, _⟩ := longer n x hx
      exact ⟨y, hy⟩
  · exact Nat.sub_lt_sub_left i.isLt h
  · rintro ⟨x, hx⟩
    have h : ∀ n, x n + n ≤ x 0 := fun n => by
      induction n with
      | zero => exact Nat.le_refl _
      | succ n ih =>
        have : x (n + 1) + 1 ≤ x n := hx n (n + 1) (Nat.lt_succ_self n)
        calc x (n + 1) + (n + 1) = x (n + 1) + 1 + n := by rw [Nat.add_assoc, Nat.add_comm 1 n]
          _ ≤ x n + n := Nat.add_le_add_right this n
          _ ≤ x 0 := ih
    exact Nat.not_succ_le_self (x 0) (Nat.le_trans (Nat.le_add_left _ _) (h (x 0 + 1)))
  · obtain ⟨x, hx, mem⟩ := ac (ULift.{u} ℕ) U (fun n => X n.down) fun n => ne n.down
    exact ⟨fun n a => x ⟨n⟩ a, fun n => hx ⟨n⟩, fun n a h => mem ⟨n⟩ a h⟩

/-! ### Where is the choice? -/

/-- `T` is a transversal of the equivalence relation `s`: a subset of `X` that contains exactly one element
of each class. -/
def IsTransversal {X : Type*} (s : Setoid X) (T : Set X) : Prop :=
  ∀ K ∈ s.classes, ∃! x, x ∈ T ∧ x ∈ K

/-- Drill `dev.set.maps.choice.hats-in-a-line/count-transversals`. Let an equivalence relation on `X` have
exactly the classes `A`, `B`, `C`, with `2`, `3` and `4` elements. Then `X` has `9` elements, every
transversal has `3`, there are `24` transversals, and `512` maps from `X` to a set with `8` elements have
equal values on related elements. A transversal is given by one element of each class, and a map with equal
values on related elements by three values, one for each class. There is such a relation. -/
theorem count_transversals :
    (∀ (X Y : Type*) (s : Setoid X) (A B C : Set X), s.classes = {A, B, C} →
      A.ncard = 2 → B.ncard = 3 → C.ncard = 4 → Nat.card Y = 8 →
      (∀ T, IsTransversal s T → T.ncard = 3) ∧
      Nat.card {T : Set X // IsTransversal s T} = 24 ∧
      Nat.card {f : X → Y // ∀ x y, s x y → f x = f y} = 512 ∧
      Nat.card X = 9 ∧
      (∀ T, IsTransversal s T ↔ ∃ a ∈ A, ∃ b ∈ B, ∃ c ∈ C, T = {a, b, c}) ∧
      (∀ a ∈ A, ∀ b ∈ B, ∀ c ∈ C,
        Bijective fun f : {f : X → Y // ∀ x y, s x y → f x = f y} => (f.1 a, f.1 b, f.1 c))) ∧
    (∃ (s : Setoid (Fin 9)) (A B C : Set (Fin 9)), s.classes = {A, B, C} ∧
      A.ncard = 2 ∧ B.ncard = 3 ∧ C.ncard = 4) ∧
    (2 * 3 * 4 = 24 ∧ 8 ^ 3 = 512) := by
  refine ⟨fun X Y s A B C hs hA hB hC hY => ?_, ?_, by decide⟩
  · have mA : A ∈ s.classes := by simp [hs]
    have mB : B ∈ s.classes := by simp [hs]
    have mC : C ∈ s.classes := by simp [hs]
    have nAB : A ≠ B := fun h => by rw [h, hB] at hA; omega
    have nAC : A ≠ C := fun h => by rw [h, hC] at hA; omega
    have nBC : B ≠ C := fun h => by rw [h, hC] at hB; omega
    -- two classes with a common element are equal
    have same : ∀ K ∈ s.classes, ∀ L ∈ s.classes, ∀ x, x ∈ K → x ∈ L → K = L :=
      fun K hK L hL x h k => Setoid.eq_of_mem_classes hK h hL k
    have dAB : ∀ x, x ∈ A → x ∉ B := fun x h k => nAB (same A mA B mB x h k)
    have dAC : ∀ x, x ∈ A → x ∉ C := fun x h k => nAC (same A mA C mC x h k)
    have dBC : ∀ x, x ∈ B → x ∉ C := fun x h k => nBC (same B mB C mC x h k)
    have cover : ∀ x, x ∈ A ∨ x ∈ B ∨ x ∈ C := fun x => by
      have h : {y | s y x} ∈ s.classes := s.mem_classes x
      have hx : x ∈ {y | s y x} := s.refl x
      rw [hs] at h
      rcases h with h | h | h
      · exact Or.inl (h ▸ hx)
      · exact Or.inr (Or.inl (h ▸ hx))
      · exact Or.inr (Or.inr (h ▸ hx))
    have rel : ∀ K ∈ s.classes, ∀ x ∈ K, ∀ y ∈ K, s x y := fun K hK x hx y hy => by
      obtain ⟨z, rfl⟩ := hK
      exact s.trans hx (s.symm hy)
    have char : ∀ T, IsTransversal s T ↔ ∃ a ∈ A, ∃ b ∈ B, ∃ c ∈ C, T = {a, b, c} := by
      intro T
      constructor
      · intro h
        obtain ⟨a, ⟨ta, ha⟩, ua⟩ := h A mA
        obtain ⟨b, ⟨tb, hb⟩, ub⟩ := h B mB
        obtain ⟨c, ⟨tc, hc⟩, uc⟩ := h C mC
        refine ⟨a, ha, b, hb, c, hc, Set.ext fun x => ⟨fun hx => ?_, ?_⟩⟩
        · rcases cover x with k | k | k
          · exact Or.inl (ua x ⟨hx, k⟩)
          · exact Or.inr (Or.inl (ub x ⟨hx, k⟩))
          · exact Or.inr (Or.inr (uc x ⟨hx, k⟩))
        · rintro (rfl | rfl | rfl) <;> assumption
      · rintro ⟨a, ha, b, hb, c, hc, rfl⟩ K hK
        rw [hs] at hK
        rcases hK with rfl | rfl | rfl
        · refine ⟨a, ⟨by simp, ha⟩, ?_⟩
          rintro x ⟨rfl | rfl | rfl, hx⟩
          · rfl
          · exact absurd hb (dAB _ hx)
          · exact absurd hc (dAC _ hx)
        · refine ⟨b, ⟨by simp, hb⟩, ?_⟩
          rintro x ⟨rfl | rfl | rfl, hx⟩
          · exact absurd hx (dAB _ ha)
          · rfl
          · exact absurd hc (dBC _ hx)
        · refine ⟨c, ⟨by simp, hc⟩, ?_⟩
          rintro x ⟨rfl | rfl | rfl, hx⟩
          · exact absurd hx (dAC _ ha)
          · exact absurd hx (dBC _ hb)
          · rfl
    have maps : ∀ a ∈ A, ∀ b ∈ B, ∀ c ∈ C, Bijective
        fun f : {f : X → Y // ∀ x y, s x y → f x = f y} => (f.1 a, f.1 b, f.1 c) := by
      classical
      intro a ha b hb c hc
      constructor
      · rintro ⟨f, hf⟩ ⟨g, hg⟩ e
        simp only [Prod.mk.injEq] at e
        refine Subtype.ext (funext fun x => ?_)
        rcases cover x with k | k | k
        · exact (hf x a (rel A mA x k a ha)).trans (e.1.trans (hg a x (rel A mA a ha x k)))
        · exact (hf x b (rel B mB x k b hb)).trans (e.2.1.trans (hg b x (rel B mB b hb x k)))
        · exact (hf x c (rel C mC x k c hc)).trans (e.2.2.trans (hg c x (rel C mC c hc x k)))
      · rintro ⟨p, q, r⟩
        have move : ∀ K ∈ s.classes, ∀ x y, s x y → (x ∈ K ↔ y ∈ K) := fun K hK x y h => by
          obtain ⟨z, rfl⟩ := hK
          exact ⟨fun k => s.trans (s.symm h) k, fun k => s.trans h k⟩
        refine ⟨⟨fun x => if x ∈ A then p else if x ∈ B then q else r, fun x y h => ?_⟩, ?_⟩
        · simp only [move A mA x y h, move B mB x y h]
        · have b' : b ∉ A := fun h => dAB b h hb
          have c' : c ∉ A := fun h => dAC c h hc
          have c'' : c ∉ B := fun h => dBC c h hc
          simp [ha, hb, b', c', c'']
    have fA : A.Finite := Set.finite_of_ncard_ne_zero (by omega)
    have fB : B.Finite := Set.finite_of_ncard_ne_zero (by omega)
    have fC : C.Finite := Set.finite_of_ncard_ne_zero (by omega)
    refine ⟨fun T hT => ?_, ?_, ?_, ?_, char, maps⟩
    · obtain ⟨a, ha, b, hb, c, hc, rfl⟩ := (char T).mp hT
      exact Set.ncard_eq_three.mpr ⟨a, b, c, fun h => dAB a ha (h ▸ hb), fun h => dAC a ha (h ▸ hc),
        fun h => dBC b hb (h ▸ hc), rfl⟩
    · let F : A × B × C → {T : Set X // IsTransversal s T} := fun z =>
        ⟨{z.1.1, z.2.1.1, z.2.2.1}, (char _).mpr
          ⟨_, z.1.2, _, z.2.1.2, _, z.2.2.2, rfl⟩⟩
      have hF : Bijective F := by
        constructor
        · intro z w e
          have e' : ({z.1.1, z.2.1.1, z.2.2.1} : Set X) = {w.1.1, w.2.1.1, w.2.2.1} :=
            congrArg Subtype.val e
          have t := (F w).2
          have in1 : z.1.1 ∈ (F w).1 := e'.subset (by simp)
          have in2 : z.2.1.1 ∈ (F w).1 := e'.subset (by simp)
          have in3 : z.2.2.1 ∈ (F w).1 := e'.subset (by simp)
          refine Prod.ext (Subtype.ext ?_) (Prod.ext (Subtype.ext ?_) (Subtype.ext ?_))
          · exact (t A mA).unique ⟨in1, z.1.2⟩ ⟨by simp [F], w.1.2⟩
          · exact (t B mB).unique ⟨in2, z.2.1.2⟩ ⟨by simp [F], w.2.1.2⟩
          · exact (t C mC).unique ⟨in3, z.2.2.2⟩ ⟨by simp [F], w.2.2.2⟩
        · rintro ⟨T, hT⟩
          obtain ⟨a, ha, b, hb, c, hc, rfl⟩ := (char T).mp hT
          exact ⟨(⟨a, ha⟩, ⟨b, hb⟩, ⟨c, hc⟩), rfl⟩
      rw [← Nat.card_congr (Equiv.ofBijective F hF), Nat.card_prod, Nat.card_prod,
        Nat.card_coe_set_eq, Nat.card_coe_set_eq, Nat.card_coe_set_eq, hA, hB, hC]
    · obtain ⟨a, ha⟩ := Set.nonempty_of_ncard_ne_zero (s := A) (by omega)
      obtain ⟨b, hb⟩ := Set.nonempty_of_ncard_ne_zero (s := B) (by omega)
      obtain ⟨c, hc⟩ := Set.nonempty_of_ncard_ne_zero (s := C) (by omega)
      rw [Nat.card_congr (Equiv.ofBijective _ (maps a ha b hb c hc)), Nat.card_prod, Nat.card_prod, hY]
    · have un : (Set.univ : Set X) = A ∪ (B ∪ C) := (Set.eq_univ_of_forall cover).symm
      rw [← Set.ncard_univ, un, Set.ncard_union_eq (Set.disjoint_left.mpr fun x h (k : x ∈ B ∨ x ∈ C) =>
        k.elim (dAB x h) (dAC x h)) fA (fB.union fC),
        Set.ncard_union_eq (Set.disjoint_left.mpr dBC) fB fC, hA, hB, hC]
  · let k : Fin 9 → Fin 3 := ![0, 0, 1, 1, 1, 2, 2, 2, 2]
    have e : ∀ i, {x | k x = i} = ((Finset.univ.filter fun x => k x = i : Finset (Fin 9)) : Set (Fin 9)) :=
      fun i => by ext x; simp
    refine ⟨Setoid.ker k, {x | k x = 0}, {x | k x = 1}, {x | k x = 2}, ?_, ?_, ?_, ?_⟩
    · ext K
      constructor
      · rintro ⟨y, rfl⟩
        have : k y = 0 ∨ k y = 1 ∨ k y = 2 := by generalize k y = i; revert i; decide
        rcases this with h | h | h
        · exact Or.inl (Set.ext fun x => by simp [Setoid.ker_def, h])
        · exact Or.inr (Or.inl (Set.ext fun x => by simp [Setoid.ker_def, h]))
        · exact Or.inr (Or.inr (Set.ext fun x => by simp [Setoid.ker_def, h]))
      · rintro (rfl | rfl | rfl)
        · exact ⟨0, rfl⟩
        · exact ⟨2, rfl⟩
        · exact ⟨5, rfl⟩
    all_goals
      rw [e, Set.ncard_coe_finset]
      decide

/-- Drill `dev.set.maps.choice.hats-in-a-line/where-is-the-choice`. Maps are given by their graphs, and
excluded middle is a hypothesis.

First sentence: from a set that is not empty one may take one element `x`, and what is proved from any such
`x` is proved. Second and fourth sentence: that every surjective map has a right inverse `h`, and that every
equivalence relation has a set with one element from each class, are each equivalent to the axiom of choice.
Third sentence: if `f` is a surjective map from the natural numbers to any set, then the rule "the smallest
`n` with `f n = y`" is a map `h`, and `f (h y) = y`. -/
theorem where_is_the_choice (em : ∀ p : Prop, p ∨ ¬ p) :
    (∀ (X : Type u) (P : Prop), Nonempty X → (∀ _ : X, P) → P) ∧
    (ChoiceFunctions.{u} ↔ RightInverses.{u}) ∧
    (∀ (Y : Type u) (f : ℕ → Y), Surjective f →
      IsMap (fun (y : Y) (n : ℕ) => IsLeast {m | f m = y} n) ∧
      ∀ y n, IsLeast {m | f m = y} n → f n = y) ∧
    (ChoiceFunctions.{u} ↔ Transversals.{u}) :=
  have c := choice_formulations.{u}
  ⟨fun _ _ ⟨x⟩ h => h x, c.1.trans c.2.1,
    fun _ _ hf => ⟨fun y => least_named em _ (hf y), fun _ _ h => h.1⟩, c.2.2.2.symm⟩

/-! ### All but finitely many -/

/-- Two sequences are related if they differ at only finitely many places. -/
def Related (u v : ℕ → Fin 2) : Prop := {n | u n ≠ v n}.Finite

/-- A sequence is related to `0, 0, 0, …` exactly if it has only finitely many ones. -/
theorem related_zero (u : ℕ → Fin 2) : Related u (fun _ => 0) ↔ {n | u n = 1}.Finite := by
  have : {n | u n ≠ 0} = {n | u n = 1} := Set.ext fun n => by
    change u n ≠ 0 ↔ u n = 1
    generalize u n = a
    revert a
    decide
  rw [Related, this]

/-- Drill `dev.set.maps.choice.hats-in-a-line/same-tail`. The places are `0, 1, 2, …`. A sequence that is `1`
at the first thousand places and then `0`, and every sequence that is `0` everywhere except at one place, are
related to `0, 0, 0, …`. The sequence `0, 1, 0, 1, …`, and the sequence with `1` at the powers of `2` and `0`
elsewhere, are not. A sequence is related to `0, 0, 0, …` exactly if it has only finitely many ones; the
first has a thousand, the last has one, and the other two have infinitely many. Between two powers of `2`
that follow each other lies no other, and their distance grows without limit. The relation is an equivalence
relation. -/
theorem same_tail :
    Related (fun n => if n < 1000 then 1 else 0) (fun _ => 0) ∧
    ¬ Related (fun n => if n % 2 = 0 then 0 else 1) (fun _ => 0) ∧
    (∀ u : ℕ → Fin 2, (∀ n, u n = 1 ↔ ∃ k, n = 2 ^ k) → ¬ Related u (fun _ => 0)) ∧
    (∀ (u : ℕ → Fin 2) (p : ℕ), u p ≠ 0 → (∀ n, n ≠ p → u n = 0) →
      Related u (fun _ => 0) ∧ {n | u n = 1}.ncard = 1) ∧
    (∀ u, Related u (fun _ => 0) ↔ {n | u n = 1}.Finite) ∧
    {n : ℕ | (if n < 1000 then 1 else 0 : Fin 2) = 1}.ncard = 1000 ∧
    {n : ℕ | (if n % 2 = 0 then 0 else 1 : Fin 2) = 1}.Infinite ∧
    {n : ℕ | ∃ k, n = 2 ^ k}.Infinite ∧
    (∀ k : ℕ, (¬ ∃ j, 2 ^ k < 2 ^ j ∧ 2 ^ j < 2 ^ (k + 1)) ∧ 2 ^ (k + 1) - 2 ^ k = 2 ^ k ∧ k < 2 ^ k) ∧
    Equivalence Related := by
  have first : {n : ℕ | (if n < 1000 then 1 else 0 : Fin 2) = 1} = (Finset.range 1000 : Set ℕ) := by
    ext n
    simp
  have odd : {n : ℕ | (if n % 2 = 0 then 0 else 1 : Fin 2) = 1}.Infinite :=
    Set.infinite_of_injective_forall_mem (f := fun k : ℕ => 2 * k + 1)
      (fun a b h => by simp only at h; omega) fun k => by simp [Nat.add_mod]
  have pow : {n : ℕ | ∃ k, n = 2 ^ k}.Infinite :=
    Set.infinite_of_injective_forall_mem (f := fun k : ℕ => 2 ^ k)
      (Nat.pow_right_injective (le_refl 2)) fun k => ⟨k, rfl⟩
  refine ⟨(related_zero _).mpr (first ▸ Finset.finite_toSet _), fun h => odd ((related_zero _).mp h),
    fun u hu h => pow ?_, fun u p hp h0 => ?_, related_zero, by rw [first, Set.ncard_coe_finset]; simp,
    odd, pow, fun k => ⟨?_, by rw [pow_succ]; omega, Nat.lt_two_pow_self⟩, ?_⟩
  · have := (related_zero u).mp h
    simpa only [hu] using this
  · have one : {n | u n = 1} = {p} := Set.ext fun n => by
      refine ⟨fun h => ?_, ?_⟩
      · by_contra k
        exact absurd ((h0 n k).symm.trans h) (by decide)
      · rintro rfl
        change u n = 1
        generalize u n = a at hp
        revert a
        decide
    exact ⟨(related_zero u).mpr (one ▸ Set.finite_singleton p), by rw [one, Set.ncard_singleton]⟩
  · rintro ⟨j, h1, h2⟩
    have := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp h1
    have := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp h2
    omega
  · refine ⟨fun u => by simp [Related], fun {u v} h => ?_, fun {u v w} h k => ?_⟩
    · exact h.subset fun n hn => Ne.symm hn
    · refine (h.union k).subset fun n hn => ?_
      by_cases e : u n = v n
      · exact Or.inr fun e' => hn (e.trans e')
      · exact Or.inl e

/-- Drill `dev.set.maps.choice.hats-in-a-line/who-is-wrong`. Let `u n` be the hat of person `n`. Person `3`
says `1`, person `6` says `0`, and exactly the three people `0`, `2` and `6` are wrong. The hats are `1` at
the places `0, 2, 3, 6`. The hats and the sequence `t` both lie in the class of `0, 0, 0, …`. -/
theorem who_is_wrong (u t : ℕ → Fin 2) (h0 : u 0 = 1) (h1 : u 1 = 0) (h2 : u 2 = 1) (h3 : u 3 = 1)
    (h4 : u 4 = 0) (h5 : u 5 = 0) (h6 : u 6 = 1) (h7 : ∀ n, 7 ≤ n → u n = 0)
    (t3 : t 3 = 1) (t0 : ∀ n, n ≠ 3 → t n = 0) :
    t 3 = 1 ∧
    t 6 = 0 ∧
    {n | t n ≠ u n}.ncard = 3 ∧
    {n | t n ≠ u n} = {0, 2, 6} ∧
    {n | u n = 1} = {0, 2, 3, 6} ∧
    {n | t n = 1} = {3} ∧
    Related u (fun _ => 0) ∧ Related t (fun _ => 0) := by
  have wrong : {n | t n ≠ u n} = {0, 2, 6} := Set.ext fun n => by
    by_cases h : 7 ≤ n
    · simp [h7 n h, t0 n (by omega)]
      omega
    · have : n < 7 := by omega
      interval_cases n <;> simp [*]
  have ones : {n | u n = 1} = {0, 2, 3, 6} := Set.ext fun n => by
    by_cases h : 7 ≤ n
    · simp [h7 n h]
      omega
    · have : n < 7 := by omega
      interval_cases n <;> simp [*]
  have onet : {n | t n = 1} = {3} := Set.ext fun n => by
    by_cases h : n = 3
    · simp [h, t3]
    · simp [h, t0 n h]
  refine ⟨t3, t0 6 (by decide), ?_, wrong, ones, onet, (related_zero u).mpr ?_, (related_zero t).mpr ?_⟩
  · rw [wrong]
    exact Set.ncard_eq_three.mpr ⟨0, 2, 6, by decide, by decide, by decide, rfl⟩
  · rw [ones]
    exact Set.toFinite _
  · rw [onet]
    exact Set.finite_singleton 3

end Arche.Drills.Items.HatsInALine
