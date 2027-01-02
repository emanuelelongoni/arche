import Arche.Lessons.Category.LimitCones
import Mathlib.Algebra.Category.Grp.Basic
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Order.Group.Int
import Mathlib.Tactic

/-!
The rational numbers as the colimit of `D₁ → D₂ → D₃ → ⋯`. A colimit is `Universal.Colimit`: a cocone
that factors exactly once through every cocone. The row has the nodes `n ≥ 1` and one edge from `n` to
`n + 1`. `AddGrpCat` is the category of all groups in additive notation; they need not be commutative.
-/

set_option autoImplicit false

namespace Arche.Lessons.Next.N6Glue.Rationals

open CategoryTheory Arche.Lessons.Category.Universal Finset
open scoped Nat

universe v

/-! ### The row with the factors `k₁, k₂, k₃, …` -/

/-- The stages `1, 2, 3, …`. -/
def Stage : Type := {n : ℕ // 1 ≤ n}

/-- One edge from `n` to `n + 1`. -/
instance : Quiver Stage := ⟨fun m n => PLift (n.1 = m.1 + 1)⟩

/-- The stage after `n`. -/
def next (n : Stage) : Stage := ⟨n.1 + 1, Nat.le_add_left 1 n.1⟩

def edge (n : Stage) : n ⟶ next n := ⟨rfl⟩

theorem target {m n : Stage} (e : m ⟶ n) : n = next m := Subtype.ext e.down

/-- The row `ℤ → ℤ → ⋯` with the maps `x ↦ kₙ x`, among sets, groups and abelian groups. The value `k 0`
is not used. -/
def rowSet (k : ℕ → ℤ) : Diagram Stage (Type) := ⟨fun _ => ℤ, fun {m _} _ => ↾fun x : ℤ => k m.1 * x⟩

def rowGrp (k : ℕ → ℤ) : Diagram Stage AddGrpCat.{0} :=
  ⟨fun _ => AddGrpCat.of ℤ, fun {m _} _ => AddGrpCat.ofHom (AddMonoidHom.mulLeft (k m.1))⟩

def rowAb (k : ℕ → ℤ) : Diagram Stage AddCommGrpCat.{0} :=
  ⟨fun _ => AddCommGrpCat.of ℤ, fun {m _} _ => AddCommGrpCat.ofHom (AddMonoidHom.mulLeft (k m.1))⟩

/-- The condition on a family of maps from the stages, `a_{n+1}(kₙ x) = aₙ(x)`. -/
def Fits (k : ℕ → ℤ) {T : Type v} (a : Stage → ℤ → T) : Prop := ∀ n x, a (next n) (k n.1 * x) = a n x

/-- The product `kₙ k_{n+1} ⋯ k_{m-1}`. The image of `x ∈ Dₙ` in `D_m` is the product with `x`. -/
def between (k : ℕ → ℤ) (n m : ℕ) : ℤ := ∏ i ∈ Ico n m, k i

theorem between_succ (k : ℕ → ℤ) {n m : ℕ} (h : n ≤ m) :
    between k n (m + 1) = between k n m * k m := prod_Ico_succ_top h _

/-- A family that fits has the same value at `x ∈ Dₙ` and at the image of `x` in a later stage. -/
theorem later {k : ℕ → ℤ} {T : Type v} {a : Stage → ℤ → T} (fit : Fits k a) {n m : Stage}
    (h : n.1 ≤ m.1) (x : ℤ) : a m (between k n.1 m.1 * x) = a n x := by
  obtain ⟨m, hm⟩ := m
  change n.1 ≤ m at h
  change a ⟨m, hm⟩ (between k n.1 m * x) = a n x
  induction m, h using Nat.le_induction with
  | base =>
    rw [between, Ico_self, prod_empty, one_mul]
    rfl
  | succ m h ih =>
    rw [between_succ k h, mul_comm (between k n.1 m), mul_assoc, ← ih (n.2.trans h)]
    exact fit ⟨m, n.2.trans h⟩ _

/-! ### Steps 2 to 4 for legs into any group `V`

The hypotheses are what steps 1 to 3 say of the legs: they fit, every element of `V` is a value, and two
names of one element are `x` and the image of `x` in a later stage. -/

/-- The legs have the properties that the argument uses. -/
structure Names (k : ℕ → ℤ) {V : Type} [AddCommGroup V] (l : Stage → ℤ →+ V) : Prop where
  fit : Fits k fun n x => l n x
  onto : ∀ q, ∃ n x, l n x = q
  same : ∀ {n m : Stage} (x y : ℤ), n.1 ≤ m.1 → l n x = l m y → y = between k n.1 m.1 * x

section Factor

variable {k : ℕ → ℤ} {V : Type} [AddCommGroup V] {l : Stage → ℤ →+ V}

/-- Step 3. The value does not depend on the name. -/
theorem Names.value (h : Names k l) {T : Type v} {a : Stage → ℤ → T} (fit : Fits k a) (n m : Stage)
    (x y : ℤ) (e : l n x = l m y) : a n x = a m y := by
  rcases le_total n.1 m.1 with le | le
  · rw [h.same x y le e, later fit le]
  · rw [h.same y x le e.symm, later fit le]

/-- Steps 2 and 3. Exactly one map of sets out of `V`. -/
theorem Names.sets (h : Names k l) {T : Type v} {a : Stage → ℤ → T} (fit : Fits k a) :
    ∃! u : V → T, ∀ n x, u (l n x) = a n x := by
  choose n x name using h.onto
  refine ⟨fun q => a (n q) (x q), fun m y => h.value fit _ _ _ _ (name _), fun u hu => funext fun q => ?_⟩
  -- Step 2. Every element is a value of a leg.
  rw [← hu, name]

/-- Step 4. Two elements of `V` are values of one leg. -/
theorem Names.common (h : Names k l) (q r : V) : ∃ n x y, l n x = q ∧ l n y = r := by
  obtain ⟨n, x, rfl⟩ := h.onto q
  obtain ⟨m, y, rfl⟩ := h.onto r
  rcases le_total n.1 m.1 with le | le
  · exact ⟨m, _, y, later h.fit le x, rfl⟩
  · exact ⟨n, x, _, rfl, later h.fit le y⟩

/-- Step 4. If the maps `aₙ` are homomorphisms to a group, commutative or not, so is `u`. -/
theorem Names.groups (h : Names k l) {T : Type v} [AddGroup T] {a : Stage → ℤ →+ T}
    (fit : Fits k fun n x => a n x) : ∃! u : V →+ T, ∀ n, u.comp (l n) = a n := by
  obtain ⟨u, hu, only⟩ := h.sets fit
  have add (q r : V) : u (q + r) = u q + u r := by
    obtain ⟨n, x, y, rfl, rfl⟩ := h.common q r
    rw [← map_add, hu, hu, hu, map_add]
  refine ⟨AddMonoidHom.mk' u add, fun n => AddMonoidHom.ext fun x => hu n x, fun w hw => ?_⟩
  exact AddMonoidHom.ext fun q =>
    congrFun (only (fun q => w q) fun n x => DFunLike.congr_fun (hw n) x) q

theorem Names.colimitSet (h : Names k l) : Colimit (rowSet k) (L := V) fun n => ↾fun x => l n x := by
  refine ⟨?_, fun T a ha => ?_⟩
  · intro m n e
    obtain rfl := target e
    exact ConcreteCategory.hom_ext _ _ fun x => h.fit m x
  · obtain ⟨u, hu, only⟩ := h.sets (a := fun n x => a n x) fun n x => types_congr_hom (ha (edge n)) x
    refine ⟨↾u, fun n => ConcreteCategory.hom_ext _ _ (hu n), fun w hw => ?_⟩
    exact ConcreteCategory.hom_ext _ _
      (congrFun (only (fun q => w q) fun n x => types_congr_hom (hw n) x))

theorem Names.colimitGrp (h : Names k l) :
    Colimit (rowGrp k) (L := AddGrpCat.of V) fun n => AddGrpCat.ofHom (l n) := by
  refine ⟨?_, fun T a ha => ?_⟩
  · intro m n e
    obtain rfl := target e
    exact AddGrpCat.hom_ext (AddMonoidHom.ext fun x => h.fit m x)
  · obtain ⟨u, hu, only⟩ := h.groups (a := fun n => (a n).hom) fun n x =>
      DFunLike.congr_fun (congrArg AddGrpCat.Hom.hom (ha (edge n))) x
    exact ⟨AddGrpCat.ofHom u, fun n => AddGrpCat.hom_ext (hu n), fun w hw =>
      AddGrpCat.hom_ext (only w.hom fun n => congrArg AddGrpCat.Hom.hom (hw n))⟩

theorem Names.colimitAb (h : Names k l) :
    Colimit (rowAb k) (L := AddCommGrpCat.of V) fun n => AddCommGrpCat.ofHom (l n) := by
  refine ⟨?_, fun T a ha => ?_⟩
  · intro m n e
    obtain rfl := target e
    exact AddCommGrpCat.hom_ext (AddMonoidHom.ext fun x => h.fit m x)
  · obtain ⟨u, hu, only⟩ := h.groups (a := fun n => (a n).hom) fun n x =>
      DFunLike.congr_fun (congrArg AddCommGrpCat.Hom.hom (ha (edge n))) x
    exact ⟨AddCommGrpCat.ofHom u, fun n => AddCommGrpCat.hom_ext (hu n), fun w hw =>
      AddCommGrpCat.hom_ext (only w.hom fun n => congrArg AddCommGrpCat.Hom.hom (hw n))⟩

end Factor

/-! ### The rational numbers -/

/-- The factors `n + 1`. -/
def factor (n : ℕ) : ℤ := n + 1

/-- The leg `x ↦ x / n!`. -/
def leg (n : Stage) : ℤ →+ ℚ :=
  AddMonoidHom.mk' (fun x => (x : ℚ) / (n.1 ! : ℚ)) fun x y => by rw [Int.cast_add, add_div]

theorem leg_apply (n : Stage) (x : ℤ) : leg n x = (x : ℚ) / (n.1 ! : ℚ) := rfl

/-- `m! = (n+1)(n+2)⋯m · n!`. -/
theorem factorial_between {n m : ℕ} (h : n ≤ m) : (m ! : ℚ) = (between factor n m : ℤ) * (n ! : ℚ) := by
  induction m, h using Nat.le_induction with
  | base => rw [between, Ico_self, prod_empty, Int.cast_one, one_mul]
  | succ m h ih =>
    rw [between_succ factor h, Nat.factorial_succ, Nat.cast_mul, ih, factor]
    push_cast
    ring

theorem names : Names factor leg := by
  have nz (n : ℕ) : (n ! : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr n.factorial_ne_zero
  refine ⟨fun n x => ?_, fun q => ?_, fun {n m} x y le e => ?_⟩
  · -- Step 1. The legs fit together.
    change ((factor n.1 * x : ℤ) : ℚ) / ((n.1 + 1)! : ℚ) = x / (n.1 ! : ℚ)
    have := nz n.1
    have : (n.1 + 1 : ℚ) ≠ 0 := by positivity
    rw [Nat.factorial_succ, factor]
    push_cast
    field_simp
  · -- Step 2. `p / q = p (q - 1)! / q!`.
    refine ⟨⟨q.den, q.den_pos⟩, q.num * ((q.den - 1)! : ℕ), ?_⟩
    have pos : (q.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr q.den_nz
    have := nz (q.den - 1)
    change ((q.num * ((q.den - 1)! : ℕ) : ℤ) : ℚ) / (q.den ! : ℚ) = q
    rw [← Nat.mul_factorial_pred q.den_nz]
    push_cast
    rw [mul_div_mul_right _ _ this, Rat.num_div_den]
  · -- Step 3. If `x / n! = y / m!` with `n ≤ m`, then `y = (n+1)(n+2)⋯m x`.
    rw [leg_apply, leg_apply, div_eq_div_iff (nz _) (nz _), factorial_between le, ← mul_assoc] at e
    have := mul_right_cancel₀ (nz n.1) e
    rw [mul_comm]
    exact_mod_cast this.symm

/-- cat.glue.rationals.proof. The rational numbers with the legs `x ↦ x / n!` are a colimit of the row
with the maps `x ↦ (n + 1) x` among abelian groups, among groups and among sets. -/
theorem rationals :
    Colimit (rowAb fun n => n + 1) (L := AddCommGrpCat.of ℚ) (fun n => AddCommGrpCat.ofHom (leg n)) ∧
    Colimit (rowGrp fun n => n + 1) (L := AddGrpCat.of ℚ) (fun n => AddGrpCat.ofHom (leg n)) ∧
    Colimit (rowSet fun n => n + 1) (L := ℚ) (fun n => ↾fun x : ℤ => (x : ℚ) / (n.1 ! : ℚ)) :=
  ⟨names.colimitAb, names.colimitGrp, names.colimitSet⟩

end Arche.Lessons.Next.N6Glue.Rationals
