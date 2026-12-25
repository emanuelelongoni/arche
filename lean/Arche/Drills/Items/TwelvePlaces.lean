import Arche.Developments.TwelvePlaces.Claim1
import Arche.Developments.TwelvePlaces.Claim5
import Mathlib.Algebra.CharP.Two
import Mathlib.Data.Int.Interval

set_option autoImplicit false

namespace Arche.Drills.Items.TwelvePlaces

/-!
Certificates for the drills of `library/drills/dev.cat.product-examples.slice.twelve-places.yaml`. `ThinOb`
makes a category from an order, with one arrow `a → b` if the relation holds, and none otherwise.
-/

open CategoryTheory
open Arche.Lessons.Category.Universal (Product)
open Arche.Lessons.Category.StructuredCategories (Mono Pre)
open Arche.Lessons.Category.ConcreteCategories (Arrow)
open Arche.Lessons.Category.MultigraphCategory (Graph)
open Arche.Lessons.Category.ProductExamples (ThinOb IsMeet prodGraph graphFst graphSnd graph_binary)
open Arche.Drills.Items.Brackets (IsProductOf NumbersDivide)
open Arche.Developments.TwelvePlaces.Claim1 (product_eq)

/-! ### What lies just below both? -/

/-- The integers, with one arrow `a → b` if `a ≤ b`, and none otherwise. -/
abbrev Integers : Type :=
  ThinOb (P := ℤ) (r := fun a b => a ≤ b) (fun _ => le_rfl) fun _ _ _ => le_trans

/-- The subsets of `{1, …, 9}`, with one arrow `a → b` if `a ⊇ b`, and none otherwise. -/
abbrev LargerToSmaller : Type :=
  ThinOb (P := {A : Set ℕ // A ⊆ Set.Icc 1 9}) (r := fun a b => a.1 ⊇ b.1)
    (fun _ => subset_rfl) fun _ _ _ h k => subset_trans k h

/-- Drill `dev.cat.product-examples.slice.twelve-places/below-both`. The only products are `6`, `6`, `5` and
the set `{1, 2, 3, 4}`, which has `4` elements. With divisibility a product is always the greatest common
divisor, for the integers with `≤` the smaller one, and for `⊇` the union. The last part is the reason in the
second line: everything divides `0`. -/
theorem below_both :
    (∀ m : ℕ, IsProductOf (C := NumbersDivide) m (12 : ℕ) (18 : ℕ) ↔ m = 6) ∧
    (∀ m : ℕ, IsProductOf (C := NumbersDivide) m (0 : ℕ) (6 : ℕ) ↔ m = 6) ∧
    (∀ m : ℤ, IsProductOf (C := Integers) m (5 : ℤ) (8 : ℤ) ↔ m = 5) ∧
    (∀ x y m : LargerToSmaller, x.1 = {1, 2, 3} → y.1 = {2, 3, 4} →
      (IsProductOf m x y ↔ m.1 = {1, 2, 3, 4}) ∧ (IsProductOf m x y → m.1.ncard = 4)) ∧
    ((∀ m a b : ℕ, IsProductOf (C := NumbersDivide) m a b ↔ m = Nat.gcd a b) ∧
      (∀ m a b : ℤ, IsProductOf (C := Integers) m a b ↔ m = min a b) ∧
      ∀ m a b : LargerToSmaller, IsProductOf m a b ↔ m.1 = a.1 ∪ b.1) ∧
    ∀ a : ℕ, a ∣ 0 := by
  have divide (m a b : ℕ) : IsProductOf (C := NumbersDivide) m a b ↔ m = Nat.gcd a b :=
    ((Arche.Developments.TwelvePlaces.Claim1.certificate.{0}).2.2.1 a b m).1
  have smaller (m a b : ℤ) : IsProductOf (C := Integers) m a b ↔ m = min a b :=
    product_eq (r := fun x y : ℤ => x ≤ y) (fun _ _ => le_antisymm)
      ⟨⟨min_le_left _ _, min_le_right _ _⟩, fun _ => le_min⟩ m
  have union (m a b : LargerToSmaller) : IsProductOf m a b ↔ m.1 = a.1 ∪ b.1 :=
    (product_eq (P := {A : Set ℕ // A ⊆ Set.Icc 1 9}) (r := fun a b => a.1 ⊇ b.1)
      (fun _ _ h k => Subtype.ext (Set.Subset.antisymm k h)) (g := ⟨a.1 ∪ b.1, Set.union_subset a.2 b.2⟩)
      ⟨⟨Set.subset_union_left, Set.subset_union_right⟩, fun _ => Set.union_subset⟩ m).trans Subtype.ext_iff
  have line (x y m : LargerToSmaller) (hx : x.1 = {1, 2, 3}) (hy : y.1 = {2, 3, 4}) :
      IsProductOf m x y ↔ m.1 = {1, 2, 3, 4} := by
    have four : ({1, 2, 3} ∪ {2, 3, 4} : Set ℕ) = {1, 2, 3, 4} := by
      ext n
      simp only [Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff]
      omega
    rw [union, hx, hy, four]
  refine ⟨fun m => divide m 12 18, fun m => divide m 0 6, fun m => smaller m 5 8,
    fun x y m hx hy => ⟨line x y m hx hy, fun h => ?_⟩, ⟨divide, smaller, union⟩, dvd_zero⟩
  rw [(line x y m hx hy).mp h, Set.ncard_eq_toFinset_card']
  decide

/-- Drill `dev.cat.product-examples.slice.twelve-places/one-sentence-for-two`. An integer `n` is divisible by
`4` and by `6` exactly if it is divisible by `12`, and exactly if `n²` is divisible by `144` (options 1 and
4). The sentences with `24`, `2` and `10` are not true for the same `n` (options 0, 2 and 3): they fail at
the numbers of the notes, `12`, `2` and `10`. -/
theorem one_sentence_for_two :
    (∀ n : ℤ, 12 ∣ n ↔ 4 ∣ n ∧ 6 ∣ n) ∧ (∀ n : ℤ, 144 ∣ n ^ 2 ↔ 4 ∣ n ∧ 6 ∣ n) ∧
    (¬ ∀ n : ℤ, 24 ∣ n ↔ 4 ∣ n ∧ 6 ∣ n) ∧ (¬ ∀ n : ℤ, 2 ∣ n ↔ 4 ∣ n ∧ 6 ∣ n) ∧
    (¬ ∀ n : ℤ, 10 ∣ n ↔ 4 ∣ n ∧ 6 ∣ n) ∧
    (¬ (24 : ℤ) ∣ 12 ∧ ((4 : ℤ) ∣ 12 ∧ (6 : ℤ) ∣ 12)) ∧ ((2 : ℤ) ∣ 2 ∧ ¬ (4 : ℤ) ∣ 2) ∧
    ((10 : ℤ) ∣ 10 ∧ ¬ (4 : ℤ) ∣ 10) := by
  have twelve (n : ℤ) : 12 ∣ n ↔ 4 ∣ n ∧ 6 ∣ n := by omega
  refine ⟨twelve, fun n => ?_, fun h => absurd (h 12) (by decide), fun h => absurd (h 2) (by decide),
    fun h => absurd (h 10) (by decide), by decide, by decide, by decide⟩
  rw [← twelve, show (144 : ℤ) = 12 ^ 2 by norm_num]
  exact Int.pow_dvd_pow_iff two_ne_zero

/-! ### What do the projections force? -/

/-- The graph `a → b → c`, with the points `0`, `1`, `2` and two edges. -/
def W : Graph.{0, 0} := ⟨Fin 3, Fin 2, Fin.castSucc, Fin.succ⟩

/-- Drill `dev.cat.product-examples.slice.twelve-places/edges-of-a-product`. The product of `W` with itself
has `9` points and `4` edges. With any graph that has one point and one edge, `W` has a product with `2`
edges, whose first projection is one-to-one and reaches everything, on the points and on the edges. With any
graph that has no edge the product has no edge. The graph of the question, `prodGraph`, is a product in the
category of graphs. -/
theorem edges_of_a_product :
    Nat.card (prodGraph W W).V = 9 ∧ Nat.card (prodGraph W W).E = 4 ∧
    (∀ L : Graph.{0, 0}, Nat.card L.V = 1 → Nat.card L.E = 1 → Nat.card (prodGraph W L).E = 2 ∧
      Function.Bijective (graphFst W L).onV ∧ Function.Bijective (graphFst W L).onE) ∧
    (∀ L : Graph.{0, 0}, Nat.card L.V = 1 → IsEmpty L.E → Nat.card (prodGraph W L).E = 0) ∧
    (∀ G L : Graph.{0, 0}, IsEmpty L.E → IsEmpty (prodGraph G L).E) ∧
    ∀ G H : Graph.{0, 0},
      Product (C := Graph.{0, 0}) (P := prodGraph G H) (graphFst G H) (graphSnd G H) := by
  have first {A B : Type} (h : Nat.card B = 1) : Function.Bijective (Prod.fst : A × B → A) := by
    obtain ⟨b, hb⟩ := Nat.card_eq_one_iff_exists.mp h
    exact ⟨fun x y e => Prod.ext e ((hb _).trans (hb _).symm), fun a => ⟨(a, b), rfl⟩⟩
  refine ⟨?_, ?_, fun L hV hE => ⟨?_, first hV, first hE⟩, fun L _ hE => ?_,
    fun G L hE => ⟨fun e => hE.false e.2⟩, graph_binary⟩
  · change Nat.card (Fin 3 × Fin 3) = 9
    simp
  · change Nat.card (Fin 2 × Fin 2) = 4
    simp
  · change Nat.card (Fin 2 × L.E) = 2
    rw [Nat.card_prod, hE]
    simp
  · have : IsEmpty (prodGraph W L).E := ⟨fun e => hE.false e.2⟩
    exact Nat.card_of_isEmpty

/-- The integers with their usual order, as an ordered set. -/
def usual : Pre.{0} := ⟨ℤ, (· ≤ ·), fun _ => le_rfl, fun _ _ _ => le_trans⟩

/-- The pairs of integers, where only equal pairs are compared. -/
def onlyEqual : Pre.{0} := ⟨ℤ × ℤ, (· = ·), fun _ => rfl, fun _ _ _ => Eq.trans⟩

/-- Drill `dev.cat.product-examples.slice.twelve-places/too-few-comparisons`. The relation is an order. The
two projections keep it, and so does the exchange (options 0, 1 and 3). The map `x ↦ (x, x)` does not keep
the order (option 2), since `1 ≤ 2` and `(1, 1) ≤ (2, 2)` does not hold. With this order the pairs are not a
product of the integers with themselves, whatever arrows one takes as projections. -/
theorem too_few_comparisons :
    (∀ p q : ℤ × ℤ, onlyEqual.rel p q ↔ p = q) ∧ onlyEqual.IsPartial ∧
    Mono onlyEqual.rel (· ≤ ·) (fun p : ℤ × ℤ => p.1) ∧
    Mono onlyEqual.rel (· ≤ ·) (fun p : ℤ × ℤ => p.2) ∧
    (¬ Mono (· ≤ ·) onlyEqual.rel fun x : ℤ => (x, x)) ∧
    Mono onlyEqual.rel onlyEqual.rel (fun p : ℤ × ℤ => (p.2, p.1)) ∧
    ((1 : ℤ) ≤ 2 ∧ ¬ onlyEqual.rel ((1, 1) : ℤ × ℤ) ((2, 2) : ℤ × ℤ)) ∧
    ∀ p q : onlyEqual ⟶ usual, ¬ Product p q := by
  have no : ¬ onlyEqual.rel ((1, 1) : ℤ × ℤ) ((2, 2) : ℤ × ℤ) := fun h =>
    absurd (congrArg Prod.fst h) (by decide)
  refine ⟨fun _ _ => Iff.rfl, fun _ _ h _ => h, fun _ _ h => (congrArg Prod.fst h).le,
    fun _ _ h => (congrArg Prod.snd h).le, fun h => no (h 1 2 (by decide)),
    fun _ _ h => congrArg Prod.swap h, ⟨by decide, no⟩, fun p q h => ?_⟩
  -- An arrow into the pairs has the same value at `1` and at `2`. The identity of the integers has not.
  obtain ⟨u, ⟨one, _⟩, _⟩ := h usual (𝟙 usual) (𝟙 usual)
  have value (x : ℤ) : Arrow.fn p (Arrow.fn u x) = x := congrFun (congrArg Arrow.fn one) x
  have same : Arrow.fn u (1 : ℤ) = Arrow.fn u (2 : ℤ) := Arrow.adm u (1 : ℤ) (2 : ℤ) (by decide : (1 : ℤ) ≤ 2)
  have : (1 : ℤ) = 2 := (value 1).symm.trans ((congrArg (Arrow.fn p) same).trans (value 2))
  exact absurd this (by decide)

/-! ### How many pairs match? -/

/-- The integers from `1` to `10`. -/
abbrev OneToTen : Type := {n : ℤ // n ∈ Finset.Icc (1 : ℤ) 10}

/-- Drill `dev.cat.product-examples.slice.twelve-places/matching-pairs`. The four numbers of pairs `(a, b)`
with `f(a) = g(b)` are `34`, `5`, `100` and `0`. The rest is the explanation: the remainder `1` occurs four
times, `2` and `0` three times each, `2b` is one of the numbers from `1` to `10` exactly for `b ≤ 5`, and
`b + 10` is at least `11`. -/
theorem matching_pairs :
    Nat.card {z : OneToTen × OneToTen // z.1.1 % 3 = z.2.1 % 3} = 34 ∧
    Nat.card {z : OneToTen × OneToTen // z.1.1 = 2 * z.2.1} = 5 ∧
    Nat.card {_z : OneToTen × OneToTen // (0 : ℤ) = 0} = 100 ∧
    Nat.card {z : OneToTen × OneToTen // z.1.1 = z.2.1 + 10} = 0 ∧
    (Nat.card {a : OneToTen // a.1 % 3 = 1} = 4 ∧ Nat.card {a : OneToTen // a.1 % 3 = 2} = 3 ∧
      Nat.card {a : OneToTen // a.1 % 3 = 0} = 3) ∧
    (∀ b : OneToTen, (∃ a : OneToTen, a.1 = 2 * b.1) ↔ b.1 ≤ 5) ∧ ∀ b : OneToTen, 11 ≤ b.1 + 10 := by
  simp only [Nat.card_eq_fintype_card]
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩, fun ⟨b, hb⟩ => ?_, fun ⟨b, hb⟩ => ?_⟩
  · rw [Finset.mem_Icc] at hb
    refine ⟨fun ⟨⟨a, ha⟩, h⟩ => ?_, fun h => ⟨⟨2 * b, Finset.mem_Icc.mpr ?_⟩, rfl⟩⟩
    · rw [Finset.mem_Icc] at ha
      simp only at h ⊢
      omega
    · simp only at h
      omega
  · rw [Finset.mem_Icc] at hb
    simp only
    omega

/-! ### Into it or out of it? -/

/-- Drill `dev.cat.product-examples.slice.twelve-places/into-and-out`. For disjoint sets `A` and `B` with two
and three elements and a set `W` with two there are `32`, `36`, `64` and `25` maps. The last two lines are
the explanation: a map out of the union is a map on `A` and one on `B`, and a map into the pairs is a map to
`A` and one to `B`. -/
theorem into_and_out {U W : Type*} (A B : Set U) (hA : Nat.card A = 2) (hB : Nat.card B = 3)
    (apart : Disjoint A B) (hW : Nat.card W = 2) :
    Nat.card (↥(A ∪ B) → W) = 32 ∧ Nat.card (W → A × B) = 36 ∧ Nat.card (A × B → W) = 64 ∧
    Nat.card (W → ↥(A ∪ B)) = 25 ∧
    (Function.Bijective (fun f : ↥(A ∪ B) → W =>
        ((fun a => f ⟨a.1, Or.inl a.2⟩, fun b => f ⟨b.1, Or.inr b.2⟩) : (A → W) × (B → W))) ∧
      Nat.card (A → W) = 2 ^ 2 ∧ Nat.card (B → W) = 2 ^ 3) ∧
    Function.Bijective (fun f : W → A × B => ((fun w => (f w).1, fun w => (f w).2) : (W → A) × (W → B))) ∧
      Nat.card (W → A) = 2 ^ 2 ∧ Nat.card (W → B) = 3 ^ 2 := by
  classical
  have : Finite A := Nat.finite_of_card_ne_zero (by omega)
  have : Finite B := Nat.finite_of_card_ne_zero (by omega)
  have : Finite W := Nat.finite_of_card_ne_zero (by omega)
  have five : Nat.card ↥(A ∪ B) = 5 := by
    rw [Nat.card_congr (Equiv.Set.union apart), Nat.card_sum, hA, hB]
  refine ⟨?_, ?_, ?_, ?_, ⟨⟨fun f g h => ?_, fun ⟨f, g⟩ => ?_⟩, ?_, ?_⟩,
    ⟨fun f g h => ?_, fun ⟨f, g⟩ => ⟨fun w => (f w, g w), rfl⟩⟩, ?_, ?_⟩
  · rw [Nat.card_fun, five, hW]; rfl
  · rw [Nat.card_fun, Nat.card_prod, hA, hB, hW]; rfl
  · rw [Nat.card_fun, Nat.card_prod, hA, hB, hW]; rfl
  · rw [Nat.card_fun, five, hW]; rfl
  · funext ⟨u, hu⟩
    rcases hu with hu | hu
    · exact congrFun (congrArg Prod.fst h) ⟨u, hu⟩
    · exact congrFun (congrArg Prod.snd h) ⟨u, hu⟩
  · refine ⟨fun u => if hu : u.1 ∈ A then f ⟨u.1, hu⟩ else g ⟨u.1, u.2.resolve_left hu⟩, Prod.ext ?_ ?_⟩
    · funext a
      simp
    · funext b
      have : b.1 ∉ A := fun h => Set.disjoint_left.mp apart h b.2
      simp [this]
  · rw [Nat.card_fun, hA, hW]
  · rw [Nat.card_fun, hB, hW]
  · funext w
    exact Prod.ext (congrFun (congrArg Prod.fst h) w) (congrFun (congrArg Prod.snd h) w)
  · rw [Nat.card_fun, hA, hW]
  · rw [Nat.card_fun, hB, hW]

/-- For any two homomorphisms `a, b : C → H` the map `(x, y) ↦ a(x) b(y)` is a homomorphism. -/
def Always (C H : Type*) [Group C] [Group H] : Prop :=
  ∀ a b : C →* H, ∃ f : C × C →* H, ∀ x y, f (x, y) = a x * b y

/-- The map is a homomorphism exactly if every value of `a` can be exchanged with every value of `b`. -/
theorem exactly {C H : Type*} [Group C] [Group H] (a b : C →* H) :
    (∃ f : C × C →* H, ∀ x y, f (x, y) = a x * b y) ↔ ∀ x y, a x * b y = b y * a x := by
  obtain ⟨first, only⟩ := Arche.Developments.TwelvePlaces.Claim5.out_of_pairs a b
  refine ⟨fun ⟨f, hf⟩ => first.mp ⟨f, fun x => by rw [hf, map_one, mul_one],
    fun y => by rw [hf, map_one, one_mul]⟩, fun h => ?_⟩
  obtain ⟨f, h₁, h₂⟩ := first.mpr h
  exact ⟨f, only f h₁ h₂⟩

/-- For a commutative group `H` this is always so. -/
theorem commutative {C : Type*} [Group C] (H : Type*) [Group H] (h : ∀ x y : H, x * y = y * x) : Always C H :=
  fun a b => (exactly a b).mpr fun _ _ => h _ _

/-- A group with a prime number of elements is commutative. -/
theorem prime {H : Type*} [Group H] {p : ℕ} (hp : p.Prime) (h : Nat.card H = p) (x y : H) :
    x * y = y * x := by
  have : Fact p.Prime := ⟨hp⟩
  have : IsCyclic H := isCyclic_of_prime_card h
  exact (IsCyclic.commGroup (α := H)).mul_comm x y

/-- Drill `dev.cat.product-examples.slice.twelve-places/both-at-once`. `C` is any group with two elements. The
property holds for the integers modulo `4`, for every group with three elements and for `C × C` (options 0, 1
and 2). It fails for the permutations of three things and for the symmetries of a square (options 3 and 4).
The rest is the explanation: the map is a homomorphism exactly if every value of `a` can be exchanged with
every value of `b`, so for commutative groups always. For the permutations two different exchanges of two
things, and for the square the two reflections `sr 0` and `sr 1` in neighbouring axes, are values of
homomorphisms from `C` and cannot be exchanged. -/
theorem both_at_once {C : Type*} [Group C] (two : Nat.card C = 2) :
    Always C (Multiplicative (ZMod 4)) ∧ (∀ (H : Type*) [Group H], Nat.card H = 3 → Always C H) ∧
    Always C (C × C) ∧ ¬ Always C (Equiv.Perm (Fin 3)) ∧ ¬ Always C (DihedralGroup 4) ∧
    (∀ {H : Type*} [Group H] (a b : C →* H),
      (∃ f : C × C →* H, ∀ x y, f (x, y) = a x * b y) ↔ ∀ x y, a x * b y = b y * a x) ∧
    (∀ (H : Type*) [Group H], (∀ x y : H, x * y = y * x) → Always C H) ∧
    (∃ (a b : C →* Equiv.Perm (Fin 3)) (c : C), a c = Equiv.swap 0 1 ∧ b c = Equiv.swap 1 2 ∧
      a c * b c ≠ b c * a c) ∧
    ∃ (a b : C →* DihedralGroup 4) (c : C), a c = .sr 0 ∧ b c = .sr 1 ∧ a c * b c ≠ b c * a c := by
  have : Finite C := Nat.finite_of_card_ne_zero (by omega)
  have : Nontrivial C := Finite.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨c, hc⟩ := exists_ne (1 : C)
  have three : ∃ (a b : C →* Equiv.Perm (Fin 3)) (c : C), a c = Equiv.swap 0 1 ∧ b c = Equiv.swap 1 2 ∧
      a c * b c ≠ b c * a c := by
    obtain ⟨a, ha⟩ := Arche.Developments.TwelvePlaces.Claim5.flip two (Equiv.swap (0 : Fin 3) 1) (by decide)
    obtain ⟨b, hb⟩ := Arche.Developments.TwelvePlaces.Claim5.flip two (Equiv.swap (1 : Fin 3) 2) (by decide)
    exact ⟨a, b, c, ha c hc, hb c hc, by rw [ha c hc, hb c hc]; decide⟩
  have square : ∃ (a b : C →* DihedralGroup 4) (c : C), a c = .sr 0 ∧ b c = .sr 1 ∧
      a c * b c ≠ b c * a c := by
    obtain ⟨a, ha⟩ := Arche.Developments.TwelvePlaces.Claim5.flip two (DihedralGroup.sr 0 : DihedralGroup 4)
      (by decide)
    obtain ⟨b, hb⟩ := Arche.Developments.TwelvePlaces.Claim5.flip two (DihedralGroup.sr 1 : DihedralGroup 4)
      (by decide)
    exact ⟨a, b, c, ha c hc, hb c hc, by rw [ha c hc, hb c hc]; decide⟩
  refine ⟨commutative _ mul_comm, fun H _ h => commutative H (prime Nat.prime_three h),
    commutative _ fun x y => Prod.ext (prime Nat.prime_two two _ _) (prime Nat.prime_two two _ _),
    fun h => ?_, fun h => ?_, exactly, commutative, three, square⟩
  · obtain ⟨a, b, c, _, _, ne⟩ := three
    exact ne ((exactly a b).mp (h a b) c c)
  · obtain ⟨a, b, c, _, _, ne⟩ := square
    exact ne ((exactly a b).mp (h a b) c c)

/-! ### Is there one at all? -/

/-- Any two elements have a greatest lower bound. `IsMeet r x y m` says that `m` is one of `x` and `y`. -/
def AllMeet {P : Type*} (r : P → P → Prop) : Prop := ∀ x y, ∃ m, IsMeet r x y m

/-- Drill `dev.cat.product-examples.slice.twelve-places/always-a-greatest`. Any two elements have a greatest
lower bound in the integers, in the integers `≥ 1` with divisibility, and in the subsets of `{1, …, 5}` with
at most two elements (options 0, 1 and 4). This is the smaller one, the greatest common divisor, and the
intersection. It is false for the integers `≥ 2` with divisibility, where nothing divides both `2` and `3`,
and for the subsets with at least two elements, where nothing lies in both `{1, 2}` and `{3, 4}` (options 2
and 3). -/
theorem always_a_greatest :
    AllMeet (fun x y : ℤ => x ≤ y) ∧ AllMeet (fun x y : {n : ℤ // 1 ≤ n} => x.1 ∣ y.1) ∧
    (¬ AllMeet fun x y : {n : ℤ // 2 ≤ n} => x.1 ∣ y.1) ∧
    (¬ AllMeet fun x y : {A : Set ℕ // A ⊆ Set.Icc 1 5 ∧ 2 ≤ A.ncard} => x.1 ⊆ y.1) ∧
    AllMeet (fun x y : {A : Set ℕ // A ⊆ Set.Icc 1 5 ∧ A.ncard ≤ 2} => x.1 ⊆ y.1) ∧
    ((∀ x y : ℤ, IsMeet (· ≤ ·) x y (min x y)) ∧
      (∀ x y m : {n : ℤ // 1 ≤ n}, m.1 = Int.gcd x.1 y.1 → IsMeet (fun x y => x.1 ∣ y.1) x y m) ∧
      ∀ x y m : {A : Set ℕ // A ⊆ Set.Icc 1 5 ∧ A.ncard ≤ 2}, m.1 = x.1 ∩ y.1 →
        IsMeet (fun x y => x.1 ⊆ y.1) x y m) ∧
    (∀ s : {n : ℤ // 2 ≤ n}, ¬ (s.1 ∣ 2 ∧ s.1 ∣ 3)) ∧
    ∀ s : {A : Set ℕ // A ⊆ Set.Icc 1 5 ∧ 2 ≤ A.ncard}, ¬ (s.1 ⊆ {1, 2} ∧ s.1 ⊆ {3, 4}) := by
  have one (x y : ℤ) : IsMeet (· ≤ ·) x y (min x y) :=
    ⟨⟨min_le_left _ _, min_le_right _ _⟩, fun _ => le_min⟩
  have divisor (x y m : {n : ℤ // 1 ≤ n}) (h : m.1 = Int.gcd x.1 y.1) :
      IsMeet (fun x y => x.1 ∣ y.1) x y m := by
    refine ⟨⟨?_, ?_⟩, fun s hx hy => ?_⟩
    · change m.1 ∣ x.1
      rw [h]
      exact Int.gcd_dvd_left ..
    · change m.1 ∣ y.1
      rw [h]
      exact Int.gcd_dvd_right ..
    · change s.1 ∣ m.1
      rw [h]
      exact Int.dvd_coe_gcd hx hy
  have meet (x y m : {A : Set ℕ // A ⊆ Set.Icc 1 5 ∧ A.ncard ≤ 2}) (h : m.1 = x.1 ∩ y.1) :
      IsMeet (fun x y => x.1 ⊆ y.1) x y m := by
    refine ⟨⟨?_, ?_⟩, fun s hx hy => ?_⟩
    · change m.1 ⊆ x.1
      rw [h]
      exact Set.inter_subset_left
    · change m.1 ⊆ y.1
      rw [h]
      exact Set.inter_subset_right
    · change s.1 ⊆ m.1
      rw [h]
      exact Set.subset_inter hx hy
  have nothing (s : {n : ℤ // 2 ≤ n}) : ¬ (s.1 ∣ 2 ∧ s.1 ∣ 3) := fun ⟨h, k⟩ => by
    have : s.1 ∣ 1 := by simpa using dvd_sub k h
    have := Int.le_of_dvd (by decide) this
    have := s.2
    omega
  have empty (s : {A : Set ℕ // A ⊆ Set.Icc 1 5 ∧ 2 ≤ A.ncard}) : ¬ (s.1 ⊆ {1, 2} ∧ s.1 ⊆ {3, 4}) := by
    rintro ⟨h, k⟩
    have : s.1 = ∅ := Set.eq_empty_of_forall_notMem fun n hn => by
      have h' := h hn
      have k' := k hn
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h' k'
      omega
    have size := s.2.2
    rw [this, Set.ncard_empty] at size
    omega
  refine ⟨fun x y => ⟨_, one x y⟩, fun x y => ⟨⟨Int.gcd x.1 y.1, ?_⟩, divisor x y _ rfl⟩, fun h => ?_,
    fun h => ?_, fun x y => ⟨⟨x.1 ∩ y.1, Set.inter_subset_left.trans x.2.1, ?_⟩, meet x y _ rfl⟩,
    ⟨one, divisor, meet⟩, nothing, empty⟩
  · have := x.2
    have : 0 < Int.gcd x.1 y.1 := Int.gcd_pos_of_ne_zero_left _ (by omega)
    omega
  · obtain ⟨m, hm, _⟩ := h ⟨2, by decide⟩ ⟨3, by decide⟩
    exact nothing m hm
  · obtain ⟨m, hm, _⟩ := h
      ⟨{1, 2}, by intro n hn; simp at hn ⊢; omega, (Set.ncard_pair (by decide)).ge⟩
      ⟨{3, 4}, by intro n hn; simp at hn ⊢; omega, (Set.ncard_pair (by decide)).ge⟩
    exact empty m hm
  · exact (Set.ncard_le_ncard Set.inter_subset_left ((Set.finite_Icc 1 5).subset x.2.1)).trans x.2.2

/-- `N` is the largest number of elements that the set `{0, 1, 1 + 1, …}` can have in a ring with
homomorphisms from `ℤ/m` and from `ℤ/n`. Rings have a `1` and need not be commutative, and homomorphisms send
`1` to `1`. In every such ring the set is finite with at most `N` elements, and in one of them it has `N`. -/
def Largest (m n N : ℕ) : Prop :=
  (∀ (R : Type*) [Ring R], Nonempty (ZMod m →+* R) → Nonempty (ZMod n →+* R) →
    (Set.range fun k : ℕ => (k : R)).Finite ∧ (Set.range fun k : ℕ => (k : R)).ncard ≤ N) ∧
  ∃ (R : Type) (_ : Ring R), Nonempty (ZMod m →+* R) ∧ Nonempty (ZMod n →+* R) ∧
    (Set.range fun k : ℕ => (k : R)).ncard = N

/-- For `m ≥ 1` the number is the greatest common divisor `d` of `m` and `n`, by the argument of the
explanation. -/
theorem largest_gcd (m n : ℕ) (hm : 0 < m) : Largest m n (Nat.gcd m n) := by
  have pos : 0 < Nat.gcd m n := Nat.gcd_pos_of_pos_left n hm
  constructor
  · rintro R _ ⟨f⟩ ⟨g⟩
    have hf : (m : R) = 0 := by rw [← map_natCast f, ZMod.natCast_self, map_zero]
    have hg : (n : R) = 0 := by rw [← map_natCast g, ZMod.natCast_self, map_zero]
    -- `d` is a sum of multiples of `m` and of `n`.
    have hd : ((Nat.gcd m n : ℕ) : R) = 0 := by
      have := congrArg (Int.cast : ℤ → R) (Nat.gcd_eq_gcd_ab m n)
      push_cast at this
      rw [this, hf, hg, zero_mul, zero_mul, add_zero]
    have few : (Set.range fun k : ℕ => (k : R)) ⊆ (fun k : ℕ => (k : R)) '' Set.Iio (Nat.gcd m n) := by
      rintro _ ⟨k, rfl⟩
      refine ⟨k % Nat.gcd m n, Nat.mod_lt _ pos, ?_⟩
      change ((k % Nat.gcd m n : ℕ) : R) = (k : R)
      conv_rhs => rw [← Nat.div_add_mod k (Nat.gcd m n)]
      rw [Nat.cast_add, Nat.cast_mul, hd, zero_mul, zero_add]
    have fin := (Set.finite_Iio (Nat.gcd m n)).image fun k : ℕ => (k : R)
    refine ⟨fin.subset few, (Set.ncard_le_ncard few fin).trans ?_⟩
    refine (Set.ncard_image_le (Set.finite_Iio _)).trans ?_
    rw [Set.ncard_eq_toFinset_card']
    simp
  · have : NeZero (Nat.gcd m n) := ⟨pos.ne'⟩
    refine ⟨ZMod (Nat.gcd m n), inferInstance, ⟨ZMod.castHom (Nat.gcd_dvd_left m n) _⟩,
      ⟨ZMod.castHom (Nat.gcd_dvd_right m n) _⟩, ?_⟩
    rw [Set.range_eq_univ.mpr (ZMod.natCast_zmod_surjective), Set.ncard_univ, Nat.card_zmod]

/-- Drill `dev.cat.product-examples.slice.twelve-places/what-is-left`. The four numbers are `1`, `2`, `6` and
`5`, and in general the greatest common divisor of `m` and `n`. -/
theorem what_is_left :
    Largest 2 3 1 ∧ Largest 4 6 2 ∧ Largest 12 18 6 ∧ Largest 5 5 5 ∧
    ∀ m n : ℕ, 0 < m → Largest m n (Nat.gcd m n) :=
  ⟨largest_gcd 2 3 (by decide), largest_gcd 4 6 (by decide), largest_gcd 12 18 (by decide),
    largest_gcd 5 5 (by decide), largest_gcd⟩

end Arche.Drills.Items.TwelvePlaces
