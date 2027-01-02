import Arche.Lessons.Next.N9Points.Pictures
import Arche.Lessons.First.W2Laws.Preserved
import Mathlib.Order.Setoid.Basic
import Mathlib.Order.DirectedInverseSystem
import Mathlib.GroupTheory.Perm.ClosureSwap

/-!
Lattices of equivalence relations. The relation "one step in `α`, then one in `β`" is
`Relation.Comp α β`; in `Setoid X` the meet is the intersection and the join is the smallest
equivalence relation that contains both. The first part is Jónsson's proof of Whitman's theorem.
-/

set_option autoImplicit false
set_option linter.constructorNameAsVariable false

namespace Arche.Lessons.Next.N9Points.Sorting

open Relation (Comp)

universe u v

/-! ## `alg.points.sorting` -/

section Distances

variable {L : Type u} [Lattice L] [OrderBot L]

/-- A distance on `X` with values in `L`. -/
structure IsDist {X : Type u} (δ : X → X → L) : Prop where
  self : ∀ x, δ x x = ⊥
  symm : ∀ x y, δ x y = δ y x
  tri : ∀ x y z, δ x z ≤ δ x y ⊔ δ y z

/-- Step 1. The equivalence relation `φ(a)`: `δ(x, y) ≤ a`. -/
def level {X : Type u} {δ : X → X → L} (h : IsDist δ) (a : L) : Setoid X where
  r x y := δ x y ≤ a
  iseqv := ⟨fun x => h.self x ▸ bot_le, fun {x y} hxy => h.symm x y ▸ hxy,
    fun {x y z} hxy hyz => (h.tri x y z).trans (sup_le hxy hyz)⟩

theorem level_iff {X : Type u} {δ : X → X → L} (h : IsDist δ) {a : L} {x y : X} :
    level h a x y ↔ δ x y ≤ a := Iff.rfl

theorem level_inf {X : Type u} {δ : X → X → L} (h : IsDist δ) (a b : L) :
    level h (a ⊓ b) = level h a ⊓ level h b := Setoid.ext fun _ _ => le_inf_iff

theorem level_mono {X : Type u} {δ : X → X → L} (h : IsDist δ) {a b : L} (hab : a ≤ b) :
    level h a ≤ level h b := fun _ _ hxy => le_trans hxy hab

open Classical in
/-- Step 1. The distance on `X₀ = L`. -/
noncomputable def first (x y : L) : L := if x = y then ⊥ else x ⊔ y

theorem first_dist : IsDist (first (L := L)) where
  self x := by simp [first]
  symm x y := by
    by_cases h : x = y
    · rw [h]
    · simp only [first, h, Ne.symm h, ite_false, sup_comm x]
  tri x y z := by
    unfold first
    split_ifs with h1 h2 h3 h2 h3
    all_goals first
      | exact bot_le
      | (subst_vars; first | exact absurd rfl ‹_› | order)

theorem first_bot (a : L) : first ⊥ a = a := by
  unfold first
  split_ifs with h
  · exact h
  · exact bot_sup_eq a

/-! ### Step 2: three new points for each task -/

section Extend

variable {X : Type u} (δ : X → X → L)

/-- A task `(x, y, a, b)` with `δ(x, y) ≤ a ∨ b`. -/
abbrev Task : Type u := {t : X × X × L × L // δ t.1 t.2.1 ≤ t.2.2.1 ⊔ t.2.2.2}

/-- The old points and the points `z₁, z₂, z₃` (numbers `0, 1, 2`) of each task. -/
abbrev More : Type u := X ⊕ Task δ × Fin 3

variable {δ}

/-- The anchor. -/
def anchor : More δ → X
  | .inl x => x
  | .inr (t, 0) => t.1.1
  | .inr (t, 1) => t.1.1
  | .inr (t, 2) => t.1.2.1

/-- The weight. -/
def weight : More δ → L
  | .inl _ => ⊥
  | .inr (t, 0) => t.1.2.2.1
  | .inr (t, 1) => t.1.2.2.1 ⊔ t.1.2.2.2
  | .inr (t, 2) => t.1.2.2.2

/-- The distances between the three points of one task. -/
def inner (a b : L) : Fin 3 → Fin 3 → L
  | 0, 0 => ⊥
  | 1, 1 => ⊥
  | 2, 2 => ⊥
  | 0, 1 => b
  | 1, 0 => b
  | 1, 2 => a
  | 2, 1 => a
  | 0, 2 => a ⊔ b
  | 2, 0 => a ⊔ b

/-- The distance over the anchors. -/
def outer (z z' : More δ) : L := weight z ⊔ δ (anchor z) (anchor z') ⊔ weight z'

open Classical in
/-- The new distance. -/
noncomputable def more : More δ → More δ → L
  | .inr (t, i), .inr (t', j) =>
    if t = t' then inner t.1.2.2.1 t.1.2.2.2 i j else outer (.inr (t, i)) (.inr (t', j))
  | .inl x, z => outer (.inl x) z
  | .inr z, .inl x => outer (.inr z) (.inl x)

/-- The distances of old points do not change. -/
theorem more_old (x y : X) : more (δ := δ) (.inl x) (.inl y) = δ x y := by
  simp [more, outer, weight, anchor]

theorem more_same (t : Task δ) (i j : Fin 3) :
    more (.inr (t, i)) (.inr (t, j)) = inner t.1.2.2.1 t.1.2.2.2 i j := ite_eq_left rfl

/-- Two points belong to one task. -/
def Same : More δ → More δ → Prop
  | .inr (t, _), .inr (t', _) => t = t'
  | _, _ => False

theorem more_other {z z' : More δ} (h : ¬ Same z z') : more z z' = outer z z' := by
  rcases z with x | ⟨t, i⟩ <;> rcases z' with y | ⟨t', j⟩
  · rfl
  · rfl
  · rfl
  · exact ite_eq_right h

omit [OrderBot L] in
theorem same_iff {z z' : More δ} : Same z z' ↔ ∃ t i j, z = .inr (t, i) ∧ z' = .inr (t, j) := by
  constructor
  · rcases z with x | ⟨t, i⟩ <;> rcases z' with y | ⟨t', j⟩ <;> intro h
    · exact h.elim
    · exact h.elim
    · exact h.elim
    · obtain rfl : t = t' := h
      exact ⟨t, i, j, rfl, rfl⟩
  · rintro ⟨t, i, j, rfl, rfl⟩
    exact rfl

theorem inner_symm (a b : L) (i j : Fin 3) : inner a b i j = inner a b j i := by
  fin_cases i <;> fin_cases j <;> rfl

/-- Step 3. For the three points of one task the inequality is read off. -/
theorem inner_tri (a b : L) (i j k : Fin 3) : inner a b i k ≤ inner a b i j ⊔ inner a b j k := by
  fin_cases i <;> fin_cases j <;> fin_cases k <;> simp only [inner] <;> order

variable (h : IsDist δ)
include h

theorem outer_symm (z z' : More δ) : outer z z' = outer z' z := by
  unfold outer
  rw [h.symm, sup_comm, sup_comm (weight z), sup_assoc]

theorem more_symm (z z' : More δ) : more z z' = more z' z := by
  by_cases s : Same z z'
  · obtain ⟨t, i, j, rfl, rfl⟩ := same_iff.1 s
    rw [more_same, more_same, inner_symm]
  · have s' : ¬ Same z' z := fun s' => by
      obtain ⟨t, i, j, rfl, rfl⟩ := same_iff.1 s'
      exact s rfl
    rw [more_other s, more_other s', outer_symm h]

/-- Step 3. The inequality over the anchors. -/
theorem outer_tri (z z' z'' : More δ) : outer z z'' ≤ outer z z' ⊔ outer z' z'' := by
  have := h.tri (anchor z) (anchor z') (anchor z'')
  unfold outer
  order

/-- Step 3. Two points of one task and a point `u` outside: each of the three values is at most the
join of the other two. `D(x)` and `D(y)` are the values `δ(·, q) ∨ v` for the anchor `q` and the weight
`v` of `u`. -/
theorem outer_two (t : Task δ) (i j : Fin 3) (u : More δ) :
    inner t.1.2.2.1 t.1.2.2.2 i j ≤ outer (.inr (t, i)) u ⊔ outer (.inr (t, j)) u ∧
    outer (.inr (t, i)) u ≤ inner t.1.2.2.1 t.1.2.2.2 i j ⊔ outer (.inr (t, j)) u := by
  obtain ⟨⟨x, y, a, b⟩, ht⟩ := t
  have ht : δ x y ≤ a ⊔ b := ht
  have h1 := h.tri x y (anchor u)
  have h2 := h.tri y x (anchor u)
  rw [h.symm y x] at h2
  -- from `δ(x, y) ≤ a ∨ b` follows `a ∨ b ∨ D(x) = a ∨ b ∨ D(y)`
  have h3 : δ x (anchor u) ≤ a ⊔ b ⊔ δ y (anchor u) := h1.trans (sup_le_sup_right ht _)
  have h4 : δ y (anchor u) ≤ a ⊔ b ⊔ δ x (anchor u) := h2.trans (sup_le_sup_right ht _)
  clear h1 h2
  have e (i : Fin 3) : outer (.inr (⟨(x, y, a, b), ht⟩, i) : More δ) u =
    weight (.inr (⟨(x, y, a, b), ht⟩, i) : More δ) ⊔
      δ (anchor (.inr (⟨(x, y, a, b), ht⟩, i) : More δ)) (anchor u) ⊔ weight u := rfl
  rw [e, e]
  generalize anchor u = q at *
  generalize weight u = v
  fin_cases i <;> fin_cases j <;> simp only [inner, weight, anchor] <;> constructor <;> order

/-- Step 3. The new map is a distance. -/
theorem more_dist : IsDist (more (δ := δ)) where
  self z := by
    rcases z with x | ⟨t, i⟩
    · rw [more_old, h.self]
    · rw [more_same]
      fin_cases i <;> rfl
  symm := more_symm h
  tri z z' z'' := by
    by_cases s : Same z z'
    · obtain ⟨t, i, j, rfl, rfl⟩ := same_iff.1 s
      by_cases s' : Same (.inr (t, j)) z''
      · obtain ⟨t', j', k, e, rfl⟩ := same_iff.1 s'
        obtain rfl : t = t' := congrArg Prod.fst (Sum.inr.inj e)
        simp only [more_same]
        exact inner_tri _ _ i j k
      · have s'' : ¬ Same (.inr (t, i)) z'' := fun s'' => s' (by
          obtain ⟨t', i', k, e, rfl⟩ := same_iff.1 s''
          exact congrArg Prod.fst (Sum.inr.inj e))
        rw [more_same, more_other s', more_other s'']
        exact (outer_two h t i j z'').2
    · by_cases s' : Same z' z''
      · obtain ⟨t, j, k, rfl, rfl⟩ := same_iff.1 s'
        have s'' : ¬ Same z (.inr (t, k)) := fun s'' => s (by
          obtain ⟨t', i, k', rfl, e⟩ := same_iff.1 s''
          exact (congrArg Prod.fst (Sum.inr.inj e)).symm)
        rw [more_same, more_other s, more_other s'', outer_symm h z, outer_symm h z, inner_symm,
          sup_comm]
        exact (outer_two h t k j z).2
      · by_cases s'' : Same z z''
        · obtain ⟨t, i, k, rfl, rfl⟩ := same_iff.1 s''
          rw [more_same, more_other s, more_other s', outer_symm h z']
          exact (outer_two h t i k z').1
        · rw [more_other s, more_other s', more_other s'']
          exact outer_tri h z z' z''

end Extend

/-! ### Step 4: the union -/

/-- A set with a distance. -/
structure Stage (L : Type u) [Lattice L] [OrderBot L] where
  X : Type u
  δ : X → X → L
  dist : IsDist δ

/-- The sets `X₀ ⊆ X₁ ⊆ X₂ ⊆ ⋯` with their distances. -/
noncomputable def stage (L : Type u) [Lattice L] [OrderBot L] : ℕ → Stage L
  | 0 => ⟨L, first, first_dist⟩
  | n + 1 => ⟨More (stage L n).δ, more, more_dist (stage L n).dist⟩

/-- `Xₙ` is contained in `Xₙ₊₁`. -/
def up {n : ℕ} (x : (stage L n).X) : (stage L (n + 1)).X :=
  (Sum.inl x : More (stage L n).δ)

theorem δ_up {n : ℕ} (x y : (stage L n).X) : (stage L (n + 1)).δ (up x) (up y) = (stage L n).δ x y :=
  more_old x y

/-- `Xₙ` is contained in `Xₘ` for `n ≤ m`. -/
def climb (n m : ℕ) (h : n ≤ m) : (stage L n).X ↪ (stage L m).X :=
  ⟨Nat.leRecOn (motive := fun k => (stage L k).X) h fun {_} => up,
    Nat.leRecOn_injective (C := fun k => (stage L k).X) h _ fun _ => Sum.inl_injective⟩

theorem climb_succ {n m : ℕ} (h : n ≤ m) (x : (stage L n).X) :
    climb n (m + 1) (h.trans m.le_succ) x = up (climb n m h x) :=
  Nat.leRecOn_succ (motive := fun k => (stage L k).X) h x

theorem climb_self {n : ℕ} (x : (stage L n).X) : climb n n le_rfl x = x :=
  Nat.leRecOn_self (motive := fun k => (stage L k).X) x

instance : DirectedSystem (fun n => (stage L n).X) fun n m h => climb n m h where
  map_self _ x := climb_self x
  map_map _ _ _ hij hjk x := 
    (Nat.leRecOn_trans (motive := fun k => (stage L k).X) hij hjk x).symm

/-- The distances extend each other. -/
theorem δ_climb (n m : ℕ) (h : n ≤ m) (x y : (stage L n).X) :
    (stage L n).δ x y = (stage L m).δ (climb n m h x) (climb n m h y) := by
  induction m, h using Nat.le_induction with
  | base => rw [climb_self, climb_self]
  | succ m h ih => rw [climb_succ h, climb_succ h, δ_up, ih]

variable (L) in
/-- The union `X`. -/
abbrev Union : Type u := DirectLimit (fun n => (stage L n).X) climb

/-- A point of `Xₙ` as a point of `X`. -/
def pt (n : ℕ) (x : (stage L n).X) : Union L := Quotient.mk _ ⟨n, x⟩

theorem pt_up {n : ℕ} (x : (stage L n).X) : pt (n + 1) (up x) = pt n x := by
  have := DirectLimit.mk_apply (f := climb (L := L)) n (n + 1) x n.le_succ
  rwa [climb_succ le_rfl, climb_self] at this

theorem exists_pt₂ (z w : Union L) : ∃ n x y, z = pt n x ∧ w = pt n y :=
  DirectLimit.exists_eq_mk₂ climb z w

theorem exists_pt₃ (z w v : Union L) : ∃ n x y t, z = pt n x ∧ w = pt n y ∧ v = pt n t :=
  DirectLimit.exists_eq_mk₃ climb z w v

/-- The distance on `X`. -/
noncomputable def δ (z w : Union L) : L :=
  DirectLimit.lift₂ climb climb (fun n => (stage L n).δ) δ_climb z w

theorem δ_pt (n : ℕ) (x y : (stage L n).X) : δ (pt n x) (pt n y) = (stage L n).δ x y :=
  DirectLimit.lift₂_def climb climb _ δ_climb n x y

variable (L) in
theorem δ_dist : IsDist (δ (L := L)) where
  self z := by
    obtain ⟨n, x, -, rfl, -⟩ := exists_pt₂ z z
    rw [δ_pt, (stage L n).dist.self]
  symm z w := by
    obtain ⟨n, x, y, rfl, rfl⟩ := exists_pt₂ z w
    rw [δ_pt, δ_pt, (stage L n).dist.symm]
  tri z w v := by
    obtain ⟨n, x, y, t, rfl, rfl, rfl⟩ := exists_pt₃ z w v
    rw [δ_pt, δ_pt, δ_pt]
    exact (stage L n).dist.tri x y t

/-- Step 4. The task `(x, y, a, b)` is solved in the next set. -/
theorem solve (z w : Union L) (a b : L) (h : δ z w ≤ a ⊔ b) :
    ∃ z₁ z₂ z₃, δ z z₁ = a ∧ δ z₁ z₂ = b ∧ δ z₂ z₃ = a ∧ δ z₃ w = b := by
  obtain ⟨n, x, y, rfl, rfl⟩ := exists_pt₂ z w
  rw [δ_pt] at h
  let t : Task (stage L n).δ := ⟨(x, y, a, b), h⟩
  let new (i : Fin 3) : (stage L (n + 1)).X := (Sum.inr (t, i) : More (stage L n).δ)
  refine ⟨pt (n + 1) (new 0), pt (n + 1) (new 1), pt (n + 1) (new 2), ?_, ?_, ?_, ?_⟩
  · rw [← pt_up x, δ_pt]
    change ⊥ ⊔ (stage L n).δ x x ⊔ a = a
    rw [(stage L n).dist.self, bot_sup_eq, bot_sup_eq]
  · rw [δ_pt]
    exact more_same t 0 1
  · rw [δ_pt]
    exact more_same t 1 2
  · rw [← pt_up y, δ_pt]
    change b ⊔ (stage L n).δ y y ⊔ ⊥ = b
    rw [(stage L n).dist.self, sup_bot_eq, sup_bot_eq]

/-- A lattice of equivalence relations on `X` that is a copy of `L`, with four steps for the join. -/
def Sorts {L : Type u} [Lattice L] {X : Type u} (φ : L → Setoid X) : Prop :=
  Function.Injective φ ∧ (∀ a b, φ (a ⊓ b) = φ a ⊓ φ b) ∧
    ∀ a b, ⇑(φ (a ⊔ b)) = Comp (φ a) (Comp (φ b) (Comp (φ a) (φ b)))

/-- The theorem for a lattice with a least element. -/
theorem sorts_of_bot : Sorts (level (δ_dist L)) := by
  refine ⟨fun a b e => ?_, level_inf _, fun a b => ?_⟩
  · -- Step 4, the end: `δ(0, a) = a`
    have far (c : L) : δ (pt 0 (⊥ : L)) (pt 0 c) = c := (δ_pt 0 _ _).trans (first_bot c)
    have half {a b : L} (e : level (δ_dist L) a = level (δ_dist L) b) : a ≤ b := by
      have : level (δ_dist L) a (pt 0 (⊥ : L)) (pt 0 a) := (far a).le
      rw [e, level_iff, far] at this
      exact this
    exact le_antisymm (half e) (half e.symm)
  · funext z w
    apply propext
    constructor
    · intro h
      obtain ⟨z₁, z₂, z₃, h1, h2, h3, h4⟩ := solve z w a b h
      exact ⟨z₁, h1.le, z₂, h2.le, z₃, h3.le, h4.le⟩
    · -- Step 1: each of the four steps stays in `φ(a ∨ b)`
      rintro ⟨z₁, h1, z₂, h2, z₃, h3, h4⟩
      have la := level_mono (δ_dist L) (le_sup_left : a ≤ a ⊔ b)
      have lb := level_mono (δ_dist L) (le_sup_right : b ≤ a ⊔ b)
      exact Setoid.trans' _ (la h1) (Setoid.trans' _ (lb h2) (Setoid.trans' _ (la h3) (lb h4)))

end Distances

/-- If `α ∨ β` is reached in four steps, it is the smallest equivalence relation around both. -/
theorem sup_of_steps {X : Type u} {α β γ : Setoid X} (h : ⇑γ = Comp α (Comp β (Comp α β))) :
    γ = α ⊔ β := by
  apply le_antisymm
  · intro x y hxy
    have : γ x y := hxy
    rw [h] at this
    obtain ⟨z₁, h1, z₂, h2, z₃, h3, h4⟩ := this
    have la : α ≤ α ⊔ β := le_sup_left
    have lb : β ≤ α ⊔ β := le_sup_right
    exact Setoid.trans' _ (la h1) (Setoid.trans' _ (lb h2) (Setoid.trans' _ (la h3) (lb h4)))
  · refine sup_le (fun x y hxy => ?_) fun x y hxy => ?_
    · rw [h]
      exact ⟨y, hxy, y, Setoid.refl' _ y, y, Setoid.refl' _ y, Setoid.refl' _ y⟩
    · rw [h]
      exact ⟨x, Setoid.refl' _ x, y, hxy, y, Setoid.refl' _ y, Setoid.refl' _ y⟩

/-- `alg.points.sorting.proof`. For every lattice `L` there are a set `X` and an injective map `φ` from
`L` to the equivalence relations on `X` such that `φ(a ∧ b)` is the intersection of `φ(a)` and `φ(b)`,
and `x` and `y` are related by `φ(a ∨ b)` exactly if four steps in `φ(a), φ(b), φ(a), φ(b)` lead from
`x` to `y`. So `φ(a ∨ b)` is the smallest equivalence relation that contains `φ(a)` and `φ(b)`. -/
theorem sorting (L : Type u) [Lattice L] : ∃ (X : Type u) (φ : L → Setoid X),
    Function.Injective φ ∧ (∀ a b, φ (a ⊓ b) = φ a ⊓ φ b) ∧
    (∀ a b, ⇑(φ (a ⊔ b)) = Comp (φ a) (Comp (φ b) (Comp (φ a) (φ b)))) ∧
    ∀ a b, IsLeast {θ : Setoid X | φ a ≤ θ ∧ φ b ≤ θ} (φ (a ⊔ b)) := by
  have main : ∃ (X : Type u) (φ : L → Setoid X), Sorts φ := by
    by_cases h : ∃ o : L, ∀ a, o ≤ a
    · obtain ⟨o, ho⟩ := h
      let _ : OrderBot L := { bot := o, bot_le := ho }
      exact ⟨_, _, sorts_of_bot⟩
    · -- add a least element
      obtain ⟨h1, h2, h3⟩ := sorts_of_bot (L := WithBot L)
      exact ⟨_, fun a => level (δ_dist (WithBot L)) a, fun a b e => WithBot.coe_injective (h1 e),
        fun a b => h2 a b, fun a b => h3 a b⟩
  obtain ⟨X, φ, h1, h2, h3⟩ := main
  refine ⟨X, φ, h1, h2, h3, fun a b => ?_⟩
  rw [sup_of_steps (h3 a b)]
  exact ⟨⟨le_sup_left, le_sup_right⟩, fun θ h => sup_le h.1 h.2⟩

/-! ## `alg.points.three-steps` -/

section ThreeSteps

variable {X : Type u}

/-- The modular law. -/
def Modular (L : Type u) [Lattice L] : Prop :=
  ∀ x y z : L, x ≤ z → x ⊔ (y ⊓ z) = (x ⊔ y) ⊓ z

/-- Step 1. The middle step stays inside `β ∩ γ`. -/
theorem middle_step {α β γ : Setoid X} (hαγ : α ≤ γ) (h : ⇑(α ⊔ β) = Comp α (Comp β α)) :
    α ⊔ (β ⊓ γ) = (α ⊔ β) ⊓ γ := by
  apply le_antisymm (sup_le (le_inf le_sup_left hαγ) (inf_le_inf_right γ le_sup_right))
  rintro x y ⟨hxy, hγ⟩
  have : (α ⊔ β) x y := hxy
  rw [h] at this
  obtain ⟨p, xp, q, pq, qy⟩ := this
  -- `p, x, y, q` are related to each other by `γ`
  have pγq : γ p q := Setoid.trans' γ (Setoid.symm' γ (hαγ xp))
    (Setoid.trans' γ hγ (Setoid.symm' γ (hαγ qy)))
  have la : α ≤ α ⊔ (β ⊓ γ) := le_sup_left
  have lb : β ⊓ γ ≤ α ⊔ (β ⊓ γ) := le_sup_right
  exact Setoid.trans' _ (la xp) (Setoid.trans' _ (lb ⟨pq, pγq⟩) (la qy))

/-- Step 2. If the order of two steps does not matter, `α ∘ β` is an equivalence relation, so it is
`α ∨ β`. -/
theorem sup_of_commute {α β : Setoid X} (h : Comp α β = Comp β α) : ⇑(α ⊔ β) = Comp α β := by
  have eqv : Equivalence (Comp α β) := by
    refine ⟨fun x => ⟨x, Setoid.refl' _ x, Setoid.refl' _ x⟩, ?_, ?_⟩
    · rintro x y ⟨z, h1, h2⟩
      rw [h]
      exact ⟨z, Setoid.symm' _ h2, Setoid.symm' _ h1⟩
    · rintro x y z ⟨p, xp, py⟩ ⟨q, yq, qz⟩
      -- exchange the two steps in the middle
      obtain ⟨m, pm, mq⟩ : Comp α β p q := by
        rw [h]
        exact ⟨y, py, yq⟩
      exact ⟨m, Setoid.trans' _ xp pm, Setoid.trans' _ mq qz⟩
  have : α ⊔ β = ⟨Comp α β, eqv⟩ := by
    apply le_antisymm
    · refine sup_le (fun x y hxy => ⟨y, hxy, Setoid.refl' _ y⟩) fun x y hxy =>
        ⟨x, Setoid.refl' _ x, hxy⟩
    · rintro x y ⟨z, h1, h2⟩
      have la : α ≤ α ⊔ β := le_sup_left
      have lb : β ≤ α ⊔ β := le_sup_right
      exact Setoid.trans' _ (la h1) (lb h2)
  rw [this]
  rfl

/-- Step 2. Then three steps are enough too. -/
theorem three_of_commute {α β : Setoid X} (h : Comp α β = Comp β α) :
    ⇑(α ⊔ β) = Comp α (Comp β α) := by
  funext x y
  apply propext
  constructor
  · intro hxy
    rw [sup_of_commute h] at hxy
    obtain ⟨z, h1, h2⟩ := hxy
    exact ⟨z, h1, y, h2, Setoid.refl' _ y⟩
  · rintro ⟨p, xp, q, pq, qy⟩
    have la : α ≤ α ⊔ β := le_sup_left
    have lb : β ≤ α ⊔ β := le_sup_right
    exact Setoid.trans' _ (la xp) (Setoid.trans' _ (lb pq) (la qy))

/-- `alg.points.three-steps.proof`. Let `S` be a set of equivalence relations on `X` that contains with
`α` and `β` also `α ∩ β` and the smallest equivalence relation `α ∨ β` around both. If
`α ∨ β = α ∘ β ∘ α` for all `α, β` in `S`, then `S` is a modular lattice. In particular this holds if
`α ∘ β = β ∘ α` for all `α, β` in `S`. -/
theorem three_steps (S : Sublattice (Setoid X)) :
    ((∀ α ∈ S, ∀ β ∈ S, ⇑(α ⊔ β) = Comp α (Comp β α)) → Modular S) ∧
    ((∀ α ∈ S, ∀ β ∈ S, Comp α β = Comp β α) →
      (∀ α ∈ S, ∀ β ∈ S, ⇑(α ⊔ β) = Comp α (Comp β α)) ∧ Modular S) := by
  have one : (∀ α ∈ S, ∀ β ∈ S, ⇑(α ⊔ β) = Comp α (Comp β α)) → Modular S :=
    fun h α β γ hαγ => Subtype.ext (middle_step hαγ (h α.1 α.2 β.1 β.2))
  have two (h : ∀ α ∈ S, ∀ β ∈ S, Comp α β = Comp β α) (α) (hα : α ∈ S) (β) (hβ : β ∈ S) :=
    three_of_commute (h α hα β hβ)
  exact ⟨one, fun h => ⟨two h, one (two h)⟩⟩

end ThreeSteps

/-! ## `alg.points.in-subgroups` -/

section Subgroups

open Equiv

variable {X : Type u}

/-- The permutations of `X` that move only finitely many points. -/
def Fin₀ (X : Type u) : Subgroup (Perm X) where
  carrier := {g | {x | g x ≠ x}.Finite}
  one_mem' := by simp
  mul_mem' := fun {g h} hg hh => (Set.Finite.union hg hh).subset fun x hx => by
    by_contra hn
    simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_not] at hn
    exact hx (by rw [Perm.mul_apply, hn.2, hn.1])
  inv_mem' := fun {g} hg => Set.Finite.subset hg fun x hx e => hx (by
    rw [Perm.inv_eq_iff_eq, e])

/-- The subgroup `G_θ` of the `g` with `g(x) θ x` for all `x`. -/
def within (θ : Setoid X) : Subgroup (Fin₀ X) where
  carrier := {g | ∀ x, θ (g.1 x) x}
  one_mem' := fun x => Setoid.refl' _ x
  mul_mem' := fun {g h} hg hh x => Setoid.trans' _ (hg (h.1 x)) (hh x)
  inv_mem' := fun {g} hg x => by
    have := hg (g.1⁻¹ x)
    rw [show g.1 (g.1⁻¹ x) = x from g.1.apply_symm_apply x] at this
    exact Setoid.symm' _ this

theorem mem_within {θ : Setoid X} {g : Fin₀ X} : g ∈ within θ ↔ ∀ x, θ (g.1 x) x := Iff.rfl

open Classical in
/-- A transposition moves only two points. -/
theorem swap_mem (x y : X) : swap x y ∈ Fin₀ X :=
  (Set.toFinite {x, y}).subset fun z hz => by
    by_contra hn
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hn
    exact hz (swap_apply_of_ne_of_ne hn.1 hn.2)

open Classical in
/-- The transposition `(x y)` in the group. -/
noncomputable def tr (x y : X) : Fin₀ X := ⟨swap x y, swap_mem x y⟩

/-- Step 1. `(x y) ∈ G_θ` if and only if `x θ y`. -/
theorem tr_mem {θ : Setoid X} {x y : X} : tr x y ∈ within θ ↔ θ x y := by
  classical
  constructor
  · intro h
    have := h x
    change θ (swap x y x) x at this
    rw [swap_apply_left] at this
    exact Setoid.symm' _ this
  · intro h z
    change θ (swap x y z) z
    by_cases hx : z = x
    · rw [hx, swap_apply_left]
      exact Setoid.symm' _ h
    by_cases hy : z = y
    · rw [hy, swap_apply_right]
      exact h
    rw [swap_apply_of_ne_of_ne hx hy]

/-- Step 1. `θ ↦ G_θ` is injective. -/
theorem within_injective : Function.Injective (within : Setoid X → _) := fun θ η e =>
  Setoid.ext fun x y => by rw [← tr_mem, ← tr_mem, e]

/-- Step 1. `G_{θ ∩ η} = G_θ ∩ G_η`. -/
theorem within_inf (θ η : Setoid X) : within (θ ⊓ η) = within θ ⊓ within η := by
  ext g
  exact forall_and

theorem within_mono {θ η : Setoid X} (h : θ ≤ η) : within θ ≤ within η := fun _ hg x => h (hg x)

/-- Step 2. An element of `G_θ` is a product of transpositions `(x y)` with `x` and `y` in one class.
The cycle through a moved point `x` is split into `(x g(x))` and a permutation that moves fewer
points. -/
theorem product_of_tr {θ : Setoid X} {K : Subgroup (Fin₀ X)} (hK : ∀ x y, θ x y → tr x y ∈ K) :
    ∀ (n : ℕ) (g : Fin₀ X), {x | g.1 x ≠ x}.ncard ≤ n → g ∈ within θ → g ∈ K := by
  classical
  intro n
  induction n with
  | zero =>
    intro g hn hg
    have e : {x | g.1 x ≠ x} = ∅ := (Set.ncard_eq_zero g.2).1 (by omega)
    have : g = 1 := Subtype.ext (Equiv.ext fun x => by
      by_contra hx
      exact (Set.eq_empty_iff_forall_notMem.1 e x) hx)
    exact this ▸ K.one_mem
  | succ n ih =>
    intro g hn hg
    by_cases h1 : ∀ x, g.1 x = x
    · have : g = 1 := Subtype.ext (Equiv.ext h1)
      exact this ▸ K.one_mem
    push Not at h1
    obtain ⟨x, hx⟩ := h1
    have ht : tr x (g.1 x) ∈ K := hK _ _ (Setoid.symm' _ (hg x))
    let k := tr x (g.1 x) * g
    have kx (z : X) : k.1 z = swap x (g.1 x) (g.1 z) := rfl
    have sub : {z | k.1 z ≠ z} ⊆ {z | g.1 z ≠ z} \ {x} := by
      intro z hz
      refine ⟨fun e => hz ?_, fun e => hz ?_⟩
      · rw [kx, e]
        refine swap_apply_of_ne_of_ne (fun h => hx (h ▸ e)) fun h => hx ?_
        rw [h] at e
        exact g.1.injective e
      · rw [Set.mem_singleton_iff.1 e, kx, swap_apply_right]
    have hk : k ∈ K := by
      refine ih k ?_ ((within θ).mul_mem (tr_mem.2 (Setoid.symm' _ (hg x))) hg)
      have c1 := Set.ncard_le_ncard sub ((show {z | g.1 z ≠ z}.Finite from g.2).subset Set.sdiff_subset)
      have c2 := Set.ncard_sdiff_singleton_add_one (show x ∈ {z | g.1 z ≠ z} from hx) g.2
      omega
    have : g = (tr x (g.1 x))⁻¹ * k := by simp [k]
    rw [this]
    exact K.mul_mem (K.inv_mem ht) hk

/-- Step 2. Along a chain of steps in `θ` or `η` the transpositions of neighbours generate the
transposition of the two ends. -/
theorem along_chain {θ η : Setoid X} {x y : X} (h : (θ ⊔ η) x y) :
    tr x y ∈ within θ ⊔ within η := by
  classical
  set H := within θ ⊔ within η with hH
  have back (x y : X) : tr x y ∈ H ↔ swap x y ∈ H.map (Fin₀ X).subtype := by
    constructor
    · exact fun h => ⟨_, h, rfl⟩
    · rintro ⟨g, hg, e⟩
      have : g = tr x y := Subtype.ext e
      exact this ▸ hg
  rw [Setoid.sup_eq_eqvGen] at h
  have h' : Relation.EqvGen (fun x y => θ x y ∨ η x y) x y := h
  clear h
  rw [back]
  induction h' with
  | rel x y h =>
    rw [← back]
    rcases h with h | h
    · exact (le_sup_left : within θ ≤ H) (tr_mem.2 h)
    · exact (le_sup_right : within η ≤ H) (tr_mem.2 h)
  | refl x => rw [swap_self]; exact one_mem _
  | symm x y _ ih => rwa [swap_comm]
  | trans x y z _ _ h1 h2 => exact SubmonoidClass.swap_mem_trans _ h1 h2

/-- Step 2. `G_{θ ∨ η}` is generated by `G_θ` and `G_η`. -/
theorem within_sup (θ η : Setoid X) : within (θ ⊔ η) = within θ ⊔ within η := by
  apply le_antisymm
  · exact fun g hg => product_of_tr (fun x y h => along_chain h) _ g le_rfl hg
  · exact sup_le (within_mono le_sup_left) (within_mono le_sup_right)

/-- `alg.points.in-subgroups.proof`. For every lattice `L` there are a group `G` and an injective map
`ψ` from `L` to the subgroups of `G` such that `ψ(a ∧ b) = ψ(a) ∩ ψ(b)` and `ψ(a ∨ b)` is the subgroup
that `ψ(a)` and `ψ(b)` generate. -/
theorem in_subgroups (L : Type u) [Lattice L] :
    ∃ (G : Type u) (_ : Group G) (ψ : L → Subgroup G), Function.Injective ψ ∧
      (∀ a b, (ψ (a ⊓ b) : Set G) = (ψ a : Set G) ∩ ψ b) ∧
      ∀ a b, ψ (a ⊔ b) = Subgroup.closure ((ψ a : Set G) ∪ ψ b) := by
  obtain ⟨X, φ, h1, h2, h3, -⟩ := sorting L
  refine ⟨Fin₀ X, inferInstance, fun a => within (φ a), within_injective.comp h1, fun a b => ?_,
    fun a b => ?_⟩
  · change (within (φ (a ⊓ b)) : Set (Fin₀ X)) = _
    rw [h2, within_inf]
    rfl
  · change within (φ (a ⊔ b)) = _
    rw [sup_of_steps (h3 a b), within_sup, Subgroup.sup_eq_closure]

end Subgroups

/-! ## `alg.points.eg-four-people` -/

section Few

open Arche.Lessons.GroupProofs.Order.DiamondCriterion (M3 sublattice_of_map)
open Arche.Lessons.GroupProofs.Order.MapsQuotientsAndPentagon (N5)

/-- Three different elements with the same meet `o` and the same join `i` in pairs form, with these, a
sublattice that is a diamond. -/
theorem diamond {L : Type u} [Lattice L] {p q r o i : L} (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    (m1 : p ⊓ q = o) (m2 : p ⊓ r = o) (m3 : q ⊓ r = o) (j1 : p ⊔ q = i) (j2 : p ⊔ r = i)
    (j3 : q ⊔ r = i) :
    ∃ e : M3 → L, Function.Injective e ∧ e .zero = o ∧ e .p = p ∧ e .q = q ∧ e .r = r ∧ e .one = i ∧
      (∀ s t, e (s ⊓ t) = e s ⊓ e t) ∧ ∀ s t, e (s ⊔ t) = e s ⊔ e t := by
  have op : o ≤ p := m1 ▸ inf_le_left
  have oq : o ≤ q := m1 ▸ inf_le_right
  have or : o ≤ r := m2 ▸ inf_le_right
  have pi : p ≤ i := j1 ▸ le_sup_left
  have qi : q ≤ i := j1 ▸ le_sup_right
  have ri : r ≤ i := j2 ▸ le_sup_right
  have oi : o ≤ i := op.trans pi
  -- an element that is `o` or `i` makes the two others equal
  have n1 : o ≠ p := fun e => hqr (by
    rw [← sup_eq_right.2 (e ▸ oq : p ≤ q), j1, ← j2, sup_eq_right.2 (e ▸ or : p ≤ r)])
  have n2 : o ≠ q := fun e => hpr (by
    rw [← sup_eq_left.2 (e ▸ op : q ≤ p), j1, ← j3, sup_eq_right.2 (e ▸ or : q ≤ r)])
  have n3 : o ≠ r := fun e => hpq (by
    rw [← sup_eq_left.2 (e ▸ op : r ≤ p), j2, ← j3, sup_eq_left.2 (e ▸ oq : r ≤ q)])
  have n4 : p ≠ i := fun e => hqr (by
    rw [← inf_eq_right.2 (e ▸ qi : q ≤ p), m1, ← m2, inf_eq_right.2 (e ▸ ri : r ≤ p)])
  have n5 : q ≠ i := fun e => hpr (by
    rw [← inf_eq_left.2 (e ▸ pi : p ≤ q), m1, ← m3, inf_eq_right.2 (e ▸ ri : r ≤ q)])
  have n6 : r ≠ i := fun e => hpq (by
    rw [← inf_eq_left.2 (e ▸ pi : p ≤ r), m2, ← m3, inf_eq_left.2 (e ▸ qi : q ≤ r)])
  have n7 : o ≠ i := fun e => n1 (le_antisymm op (e ▸ pi))
  refine ⟨fun | .zero => o | .p => p | .q => q | .r => r | .one => i, ?_, rfl, rfl, rfl, rfl, rfl,
    ?_, ?_⟩
  · rintro (_ | _ | _ | _ | _) (_ | _ | _ | _ | _) e <;>
      first | rfl | exact absurd e ‹_› | exact absurd e.symm ‹_›
  · rintro (_ | _ | _ | _ | _) (_ | _ | _ | _ | _) <;> symm <;>
      first
      | exact inf_idem _ | exact inf_eq_left.2 ‹_› | exact inf_eq_right.2 ‹_›
      | assumption | exact (inf_comm _ _).trans ‹_›
  · rintro (_ | _ | _ | _ | _) (_ | _ | _ | _ | _) <;> symm <;>
      first
      | exact sup_idem _ | exact sup_eq_left.2 ‹_› | exact sup_eq_right.2 ‹_›
      | assumption | exact (sup_comm _ _).trans ‹_›

/-- The equivalence relation whose classes are given by a list of labels. -/
def cls {n : ℕ} (f : Fin n → ℕ) : Setoid (Fin n) := Setoid.ker f

theorem cls_iff {n : ℕ} (f : Fin n → ℕ) (x y : Fin n) : cls f x y ↔ f x = f y := Iff.rfl

theorem cls_inf {n : ℕ} {f g : Fin n → ℕ} (h : ∀ x y, f x = f y → g x = g y → x = y) :
    cls f ⊓ cls g = ⊥ := by
  rw [eq_bot_iff]
  rintro x y ⟨h1, h2⟩
  exact h x y h1 h2

theorem cls_sup {n : ℕ} {f g : Fin n → ℕ}
    (h : ∀ x y, ∃ p q, f x = f p ∧ g p = g q ∧ f q = f y) : cls f ⊔ cls g = ⊤ := by
  rw [eq_top_iff]
  rintro x y -
  obtain ⟨p, q, h1, h2, h3⟩ := h x y
  have la : cls f ≤ cls f ⊔ cls g := le_sup_left
  have lb : cls g ≤ cls f ⊔ cls g := le_sup_right
  exact Setoid.trans' _ (la h1) (Setoid.trans' _ (lb h2) (la h3))

theorem cls_ne {n : ℕ} {f g : Fin n → ℕ} (h : ∃ x y, f x = f y ∧ g x ≠ g y) : cls f ≠ cls g := by
  obtain ⟨x, y, h1, h2⟩ := h
  intro e
  have : cls f x y := h1
  rw [e] at this
  exact h2 this

/-- `12|34`, `13|24`, `14|23` and `12|3|4`, on the people `0, 1, 2, 3`. -/
def d₁ : Setoid (Fin 4) := cls ![0, 0, 1, 1]
/-- `13|24` -/
def d₂ : Setoid (Fin 4) := cls ![0, 1, 0, 1]
/-- `14|23` -/
def d₃ : Setoid (Fin 4) := cls ![0, 1, 1, 0]
/-- `12|3|4` -/
def a₀ : Setoid (Fin 4) := cls ![0, 0, 1, 2]

theorem a₀_iff (x y : Fin 4) :
    a₀ x y ↔ (![0, 0, 1, 2] : Fin 4 → ℕ) x = (![0, 0, 1, 2] : Fin 4 → ℕ) y := Iff.rfl

theorem d₂_iff (x y : Fin 4) :
    d₂ x y ↔ (![0, 1, 0, 1] : Fin 4 → ℕ) x = (![0, 1, 0, 1] : Fin 4 → ℕ) y := Iff.rfl

/-- A map from a lattice to equivalence relations that is a copy of it: it is injective and respects
intersections and joins. -/
def Copies {K : Type v} [Lattice K] {X : Type u} (φ : K → Setoid X) : Prop :=
  Function.Injective φ ∧ (∀ s t, φ (s ⊓ t) = φ s ⊓ φ t) ∧ ∀ s t, φ (s ⊔ t) = φ s ⊔ φ t

/-- The diamond for four people. -/
theorem four_diamond : ∃ φ : M3 → Setoid (Fin 4), Copies φ ∧
    φ .zero = ⊥ ∧ φ .p = d₁ ∧ φ .q = d₂ ∧ φ .r = d₃ ∧ φ .one = ⊤ := by
  obtain ⟨φ, h, h0, h1, h2, h3, h4, h5, h6⟩ := diamond (p := d₁) (q := d₂) (r := d₃)
    (cls_ne (by decide)) (cls_ne (by decide)) (cls_ne (by decide))
    (cls_inf (by decide)) (cls_inf (by decide)) (cls_inf (by decide))
    (cls_sup (by decide)) (cls_sup (by decide)) (cls_sup (by decide))
  exact ⟨φ, ⟨h, h5, h6⟩, h0, h1, h2, h3, h4⟩

/-- The pentagon for four people, with `a = 12|3|4`, `c = 12|34`, `b = 13|24`. -/
theorem four_pentagon : a₀ < d₁ ∧ d₁ ⊓ d₂ = ⊥ ∧ a₀ ⊓ d₂ = ⊥ ∧ a₀ ⊔ d₂ = ⊤ ∧ d₁ ⊔ d₂ = ⊤ ∧
    ∃ φ : N5 → Setoid (Fin 4), Copies φ ∧
      φ .zero = ⊥ ∧ φ .a = a₀ ∧ φ .c = d₁ ∧ φ .b = d₂ ∧ φ .one = ⊤ := by
  have ac : a₀ < d₁ := by
    refine lt_of_le_of_ne (fun x y => ?_) (cls_ne (by decide)).symm
    exact (show ∀ x y, (![0, 0, 1, 2] : Fin 4 → ℕ) x = (![0, 0, 1, 2] : Fin 4 → ℕ) y →
      (![0, 0, 1, 1] : Fin 4 → ℕ) x = (![0, 0, 1, 1] : Fin 4 → ℕ) y by decide) x y
  have cb : d₁ ⊓ d₂ = ⊥ := cls_inf (by decide)
  have ab : a₀ ⊓ d₂ = ⊥ := le_bot_iff.1 (cb ▸ inf_le_inf_right d₂ ac.le)
  have ab' : a₀ ⊔ d₂ = ⊤ := (sup_comm _ _).trans (cls_sup (by decide))
  have cb' : d₁ ⊔ d₂ = ⊤ := top_unique (ab' ▸ sup_le_sup_right ac.le d₂)
  obtain ⟨-, S, -, e, e0, e1, e2, e3, e4⟩ := Pictures.pentagon ac ab cb ab' cb'
  refine ⟨ac, cb, ab, ab', cb', fun s => (e s).1, ⟨fun s t h => e.injective (Subtype.ext h),
    fun s t => ?_, fun s t => ?_⟩, e0, e1, e2, e3, e4⟩
  · exact congrArg Subtype.val (map_inf e s t)
  · exact congrArg Subtype.val (map_sup e s t)

/-- `alg.points.eg-four-people`. The relations `12|34`, `13|24`, `14|23` form with equality and the
relation of all pairs a diamond, and `a = 12|3|4`, `c = 12|34`, `b = 13|24` form with these two a
pentagon. The persons `3` and `4` (here `2` and `3`) are related by `b ∘ a ∘ b`, with the steps
`3, 1, 2, 4`, and not by `a ∘ b ∘ a`: from `3` one step in `a` leads only to `3`, one in `b` then to `3`
or `1`, and one in `a` then to `3`, `1` or `2`. -/
theorem four_people :
    (∃ φ : M3 → Setoid (Fin 4), Copies φ ∧
      φ .zero = ⊥ ∧ φ .p = d₁ ∧ φ .q = d₂ ∧ φ .r = d₃ ∧ φ .one = ⊤) ∧
    (a₀ < d₁ ∧ d₁ ⊓ d₂ = ⊥ ∧ a₀ ⊓ d₂ = ⊥ ∧ a₀ ⊔ d₂ = ⊤ ∧ d₁ ⊔ d₂ = ⊤ ∧
      ∃ φ : N5 → Setoid (Fin 4), Copies φ ∧
        φ .zero = ⊥ ∧ φ .a = a₀ ∧ φ .c = d₁ ∧ φ .b = d₂ ∧ φ .one = ⊤) ∧
    (d₂ 2 0 ∧ a₀ 0 1 ∧ d₂ 1 3 ∧ Comp d₂ (Comp a₀ d₂) 2 3) ∧
    ((∀ x, a₀ 2 x ↔ x = 2) ∧ (∀ x, Comp a₀ d₂ 2 x ↔ x = 2 ∨ x = 0) ∧
      (∀ x, Comp a₀ (Comp d₂ a₀) 2 x ↔ x = 2 ∨ x = 0 ∨ x = 1) ∧
      ¬ Comp a₀ (Comp d₂ a₀) 2 3) := by
  have s1 : d₂ 2 0 := (rfl : (![0, 1, 0, 1] : Fin 4 → ℕ) 2 = (![0, 1, 0, 1] : Fin 4 → ℕ) 0)
  have s2 : a₀ 0 1 := (rfl : (![0, 0, 1, 2] : Fin 4 → ℕ) 0 = (![0, 0, 1, 2] : Fin 4 → ℕ) 1)
  have s3 : d₂ 1 3 := (rfl : (![0, 1, 0, 1] : Fin 4 → ℕ) 1 = (![0, 1, 0, 1] : Fin 4 → ℕ) 3)
  have t : ∀ x, Comp a₀ (Comp d₂ a₀) 2 x ↔ x = 2 ∨ x = 0 ∨ x = 1 := by
    simp only [Comp, a₀_iff, d₂_iff]
    decide
  refine ⟨four_diamond, four_pentagon, ⟨s1, s2, s3, 0, s1, 1, s2, s3⟩, ?_, ?_, t, ?_⟩
  · simp only [a₀_iff]
    decide
  · simp only [Comp, a₀_iff, d₂_iff]
    decide
  · rw [t]
    decide

/-! ## `x.alg.points.sorting` -/

/-- The three relations `12|3`, `13|2`, `23|1`, on the people `0, 1, 2`. -/
def e₁ : Setoid (Fin 3) := cls ![0, 0, 1]
/-- `13|2` -/
def e₂ : Setoid (Fin 3) := cls ![0, 1, 0]
/-- `23|1` -/
def e₃ : Setoid (Fin 3) := cls ![1, 0, 0]

theorem e₁_iff (x y : Fin 3) : e₁ x y ↔ (![0, 0, 1] : Fin 3 → ℕ) x = (![0, 0, 1] : Fin 3 → ℕ) y :=
  Iff.rfl

theorem e₂_iff (x y : Fin 3) : e₂ x y ↔ (![0, 1, 0] : Fin 3 → ℕ) x = (![0, 1, 0] : Fin 3 → ℕ) y :=
  Iff.rfl

theorem e₃_iff (x y : Fin 3) : e₃ x y ↔ (![1, 0, 0] : Fin 3 → ℕ) x = (![1, 0, 0] : Fin 3 → ℕ) y :=
  Iff.rfl

/-- Step 1. The diamond for three people. -/
theorem three_diamond : ∃ φ : M3 → Setoid (Fin 3), Copies φ ∧
    φ .zero = ⊥ ∧ φ .p = e₁ ∧ φ .q = e₂ ∧ φ .r = e₃ ∧ φ .one = ⊤ := by
  obtain ⟨φ, h, h0, h1, h2, h3, h4, h5, h6⟩ := diamond (p := e₁) (q := e₂) (r := e₃)
    (cls_ne (by decide)) (cls_ne (by decide)) (cls_ne (by decide))
    (cls_inf (by decide)) (cls_inf (by decide)) (cls_inf (by decide))
    (cls_sup (by decide)) (cls_sup (by decide)) (cls_sup (by decide))
  exact ⟨φ, ⟨h, h5, h6⟩, h0, h1, h2, h3, h4⟩

/-- Step 1. There are no other equivalence relations on three people. -/
theorem five_relations (θ : Setoid (Fin 3)) : θ = ⊥ ∨ θ = e₁ ∨ θ = e₂ ∨ θ = e₃ ∨ θ = ⊤ := by
  -- a relation is known from the three pairs
  have key (η : Setoid (Fin 3)) (h1 : θ 0 1 ↔ η 0 1) (h2 : θ 0 2 ↔ η 0 2) (h3 : θ 1 2 ↔ η 1 2) :
      θ = η := by
    have c (ζ : Setoid (Fin 3)) (x y) : ζ x y ↔ ζ y x := ⟨Setoid.symm' ζ, Setoid.symm' ζ⟩
    have r (ζ : Setoid (Fin 3)) (x) : ζ x x := Setoid.refl' ζ x
    ext x y
    fin_cases x <;> fin_cases y
    exacts [iff_of_true (r _ _) (r _ _), h1, h2, (c _ _ _).trans (h1.trans (c _ _ _)),
      iff_of_true (r _ _) (r _ _), h3, (c _ _ _).trans (h2.trans (c _ _ _)),
      (c _ _ _).trans (h3.trans (c _ _ _)), iff_of_true (r _ _) (r _ _)]
  have t (x y : Fin 3) : (⊤ : Setoid (Fin 3)) x y ↔ True := Iff.rfl
  by_cases h1 : θ 0 1 <;> by_cases h2 : θ 0 2 <;> by_cases h3 : θ 1 2
  · exact Or.inr (Or.inr (Or.inr (Or.inr (key _ (by simp [h1, t]) (by simp [h2, t])
      (by simp [h3, t])))))
  · exact absurd (Setoid.trans' _ (Setoid.symm' _ h1) h2) h3
  · exact absurd (Setoid.trans' _ h1 h3) h2
  · exact Or.inr (Or.inl (key _ (by simp [h1, e₁_iff]) (by simp [h2, e₁_iff])
      (by simp [h3, e₁_iff])))
  · exact absurd (Setoid.trans' _ h2 (Setoid.symm' _ h3)) h1
  · exact Or.inr (Or.inr (Or.inl (key _ (by simp [h1, e₂_iff]) (by simp [h2, e₂_iff])
      (by simp [h3, e₂_iff]))))
  · exact Or.inr (Or.inr (Or.inr (Or.inl (key _ (by simp [h1, e₃_iff])
      (by simp [h2, e₃_iff]) (by simp [h3, e₃_iff])))))
  · exact Or.inl (key _ (by simp [h1]) (by simp [h2]) (by simp [h3]))

/-- An injective map that respects meets reflects and preserves the order. -/
theorem Copies.le_iff {K : Type v} [Lattice K] {X : Type u} {φ : K → Setoid X} (h : Copies φ)
    (s t : K) : φ s ≤ φ t ↔ s ≤ t := by
  rw [← inf_eq_left, ← h.2.1, h.1.eq_iff, inf_eq_left]

/-- Step 1. The five relations on three people form the diamond. -/
theorem all_diamond : Nonempty (M3 ≃o Setoid (Fin 3)) := by
  obtain ⟨φ, h, h0, h1, h2, h3, h4⟩ := three_diamond
  refine ⟨RelIso.ofSurjective (OrderEmbedding.ofMapLEIff φ h.le_iff) fun θ => ?_⟩
  rcases five_relations θ with e | e | e | e | e
  exacts [⟨.zero, h0.trans e.symm⟩, ⟨.p, h1.trans e.symm⟩, ⟨.q, h2.trans e.symm⟩,
    ⟨.r, h3.trans e.symm⟩, ⟨.one, h4.trans e.symm⟩]

/-- The pentagon and the diamond are not isomorphic. -/
theorem not_iso (e : N5 ≃o M3) : False := by
  have key : ∀ w x y z : M3, w ≤ x → x ≤ y → y ≤ z → w ≠ x → x ≠ y → y ≠ z → False := by decide
  exact key (e .zero) (e .a) (e .c) (e .one) (e.monotone (by decide)) (e.monotone (by decide))
    (e.monotone (by decide)) (e.injective.ne (by decide)) (e.injective.ne (by decide))
    (e.injective.ne (by decide))

/-- Step 1. The pentagon cannot be represented with three people or fewer. -/
theorem no_pentagon {X : Type u} [Finite X] (hX : Nat.card X ≤ 3) (φ : N5 → Setoid X) :
    ¬ Copies φ := by
  classical
  intro h
  by_cases h3 : Nat.card X = 3
  · -- its five elements would be all five relations
    let e : X ≃ Fin 3 := Finite.equivFinOfCardEq h3
    let back : N5 ↪o Setoid (Fin 3) := OrderEmbedding.ofMapLEIff
      (fun s => (φ s).comap e.symm) fun s t => by
        rw [← h.le_iff]
        constructor
        · intro H x y hxy
          have := @H (e x) (e y) (by simpa [Setoid.comap_rel] using hxy)
          simpa [Setoid.comap_rel] using this
        · exact fun H x y hxy => H hxy
    obtain ⟨m⟩ := all_diamond
    have c5 : Nat.card N5 = Nat.card (Setoid (Fin 3)) := by
      rw [← Nat.card_congr m.toEquiv, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
      decide
    have : Finite (Setoid (Fin 3)) := Finite.of_equiv _ m.toEquiv
    have bij : Function.Bijective back :=
      back.injective.bijective_of_nat_card_le c5.ge
    exact not_iso ((RelIso.ofSurjective back bij.2).trans m.symm)
  · -- with fewer people there are at most two relations
    have two (θ : Setoid X) : θ = ⊥ ∨ θ = ⊤ := by
      by_cases hθ : ∃ x y, x ≠ y ∧ θ x y
      · obtain ⟨x, y, ne, hxy⟩ := hθ
        have all (z : X) : z = x ∨ z = y := by
          by_contra hz
          push Not at hz
          have := Fintype.ofFinite X
          have c : ({x, y, z} : Finset X).card = 3 :=
            Finset.card_eq_three.2 ⟨x, y, z, ne, hz.1.symm, hz.2.symm, rfl⟩
          have := Finset.card_le_univ ({x, y, z} : Finset X)
          rw [c, ← Nat.card_eq_fintype_card] at this
          omega
        refine Or.inr (eq_top_iff.2 fun u v _ => ?_)
        rcases all u with rfl | rfl <;> rcases all v with rfl | rfl
        exacts [Setoid.refl' _ _, hxy, Setoid.symm' _ hxy, Setoid.refl' _ _]
      · push Not at hθ
        refine Or.inl (eq_bot_iff.2 fun u v huv => ?_)
        by_contra ne
        exact hθ u v ne huv
    have n1 := h.1.ne (show N5.zero ≠ .a by decide)
    have n2 := h.1.ne (show N5.zero ≠ .c by decide)
    have n3 := h.1.ne (show N5.a ≠ .c by decide)
    rcases two (φ .zero) with h1 | h1 <;> rcases two (φ .a) with h2 | h2 <;>
      rcases two (φ .c) with h3 | h3 <;> simp_all

end Few

section Commutative

variable {G : Type u} [AddCommGroup G]

/-- `x` and `y` are related if `x - y ∈ U`. -/
def mod (U : AddSubgroup G) : Setoid G where
  r x y := x - y ∈ U
  iseqv := ⟨fun x => by simp [U.zero_mem], fun {x y} h => by simpa using U.neg_mem h,
    fun {x y z} h k => by simpa using U.add_mem h k⟩

theorem mod_iff {U : AddSubgroup G} {x y : G} : mod U x y ↔ x - y ∈ U := Iff.rfl

/-- Step 2. Two steps lead from `x` to `y` if `x - y ∈ U + W`. -/
theorem two_steps (U W : AddSubgroup G) : ⇑(mod (U ⊔ W)) = Comp (mod U) (mod W) := by
  funext x y
  apply propext
  rw [mod_iff, AddSubgroup.mem_sup]
  constructor
  · rintro ⟨u, hu, w, hw, e⟩
    refine ⟨x - u, mod_iff.2 (by simpa using hu), mod_iff.2 ?_⟩
    have : x - u - y = w := by rw [sub_right_comm, ← e, add_sub_cancel_left]
    rwa [this]
  · rintro ⟨z, h1, h2⟩
    exact ⟨x - z, h1, z - y, h2, sub_add_sub_cancel x z y⟩

/-- Step 2. The order of `U` and `W` does not matter. -/
theorem commute (U W : AddSubgroup G) : Comp (mod U) (mod W) = Comp (mod W) (mod U) := by
  rw [← two_steps, ← two_steps, sup_comm]

theorem mod_inf (U W : AddSubgroup G) : mod (U ⊓ W) = mod U ⊓ mod W := Setoid.ext fun _ _ => Iff.rfl

theorem mod_sup (U W : AddSubgroup G) : mod (U ⊔ W) = mod U ⊔ mod W :=
  Setoid.ext fun x y => by
    have h : (mod U ⊔ mod W) x y ↔ Comp (mod U) (mod W) x y := by
      rw [sup_of_commute (commute U W)]
    exact Iff.trans (by rw [two_steps]) h.symm

theorem mod_injective : Function.Injective (mod : AddSubgroup G → Setoid G) := fun U W e => by
  ext x
  have (U : AddSubgroup G) : x ∈ U ↔ mod U x 0 := by rw [mod_iff, sub_zero]
  rw [this U, this W, e]

/-- Step 2. So the lattice of the subgroups is modular. -/
theorem subgroups_modular : Modular (AddSubgroup G) := by
  let S : Sublattice (Setoid G) :=
    { carrier := Set.range mod
      supClosed' := by rintro _ ⟨U, rfl⟩ _ ⟨W, rfl⟩; exact ⟨U ⊔ W, mod_sup U W⟩
      infClosed' := by rintro _ ⟨U, rfl⟩ _ ⟨W, rfl⟩; exact ⟨U ⊓ W, mod_inf U W⟩ }
  have hS : Modular S := ((three_steps S).2 (by
    rintro _ ⟨U, rfl⟩ _ ⟨W, rfl⟩
    exact commute U W)).2
  intro U V W hUW
  apply mod_injective
  have := congrArg Subtype.val (hS ⟨mod U, U, rfl⟩ ⟨mod V, V, rfl⟩ ⟨mod W, W, rfl⟩
    fun x y h => hUW h)
  rw [mod_sup, mod_inf, mod_inf, mod_sup]
  exact this

end Commutative

section Equations

open Arche.Lessons.UniversalAlgebra.Free (Alg Hom Term Subalg Holds)
open Arche.Lessons.First.W2Laws.Boolean (latSig LatSym)
open Arche.Lessons.First.W2Laws.Preserved (preserved)

/-- A lattice as an algebra with the two operations `∧` and `∨`. -/
def alg (L : Type u) [Lattice L] : Alg.{0, u} latSig where
  carrier := L
  op
    | .meet, a => (a (0 : Fin 2) : L) ⊓ a (1 : Fin 2)
    | .join, a => (a (0 : Fin 2) : L) ⊔ a (1 : Fin 2)

/-- Step 3. An equation that holds for the subgroups of all groups holds in every lattice. -/
theorem equations {X : Type v} (t t' : Term latSig X)
    (h : ∀ (G : Type u) [Group G], Holds (alg (Subgroup G)) t t') (L : Type u) [Lattice L] :
    Holds (alg L) t t' := by
  obtain ⟨G, _, ψ, h1, h2, h3⟩ := in_subgroups L
  have inf (a b) : ψ (a ⊓ b) = ψ a ⊓ ψ b := SetLike.coe_injective (h2 a b)
  have sup (a b) : ψ (a ⊔ b) = ψ a ⊔ ψ b := (h3 a b).trans (Subgroup.sup_eq_closure _ _).symm
  let f : Hom (alg L) (alg (Subgroup G)) := ⟨ψ, by
    rintro (_ | _) a
    · exact inf _ _
    · exact sup _ _⟩
  -- the equation holds in the sublattice, and `L` is isomorphic to it
  have hs := ((preserved.{0, u, u, 0} t t').2.1 _ (h G)).1 f.range
  let g : Hom (alg L) f.range.alg := ⟨fun a => ⟨ψ a, a, rfl⟩, fun c a => Subtype.ext (f.map_op c a)⟩
  intro a
  have := hs fun x => g (a x)
  rw [← g.map_value, ← g.map_value] at this
  exact h1 (congrArg Subtype.val this)

end Equations

open Arche.Lessons.GroupProofs.Order.DiamondCriterion (M3) in
open Arche.Lessons.GroupProofs.Order.MapsQuotientsAndPentagon (N5) in
open Arche.Lessons.UniversalAlgebra.Free (Term Holds) in
open Arche.Lessons.First.W2Laws.Boolean (latSig) in
/-- `x.alg.points.sorting.solution`. (a) On three people there are exactly the five equivalence
relations equality, `12|3`, `13|2`, `23|1` and all pairs, and they form the diamond; the pentagon has no
copy among the equivalence relations of three people or fewer, and it has one for four. (b) In a
commutative group `x - y ∈ U + W` exactly if two steps lead from `x` to `y`, in either order; the
relation of `U ∩ W` is the intersection and that of `U + W` the supremum; the lattice of the subgroups
is modular. (c) An equation between expressions in `∧` and `∨` that holds for the subgroups of all
groups holds in every lattice. -/
theorem solution :
    (((∀ θ : Setoid (Fin 3), θ = ⊥ ∨ θ = e₁ ∨ θ = e₂ ∨ θ = e₃ ∨ θ = ⊤) ∧
        Nonempty (M3 ≃o Setoid (Fin 3))) ∧
      (∀ (X : Type u) [Finite X], Nat.card X ≤ 3 → ¬ ∃ φ : N5 → Setoid X, Copies φ) ∧
      ∃ φ : N5 → Setoid (Fin 4), Copies φ) ∧
    (∀ (G : Type u) [AddCommGroup G], (∀ (U W : AddSubgroup G),
        (∀ x y : G, x - y ∈ U ⊔ W ↔ ∃ z, x - z ∈ U ∧ z - y ∈ W) ∧
        (∀ x y : G, x - y ∈ U ⊔ W ↔ ∃ z, x - z ∈ W ∧ z - y ∈ U) ∧
        mod (U ⊓ W) = mod U ⊓ mod W ∧ mod (U ⊔ W) = mod U ⊔ mod W) ∧
      ∀ U V W : AddSubgroup G, U ≤ W → U ⊔ (V ⊓ W) = (U ⊔ V) ⊓ W) ∧
    ∀ (X : Type v) (t t' : Term latSig X),
      (∀ (G : Type u) [Group G], Holds (alg (Subgroup G)) t t') →
        ∀ (L : Type u) [Lattice L], Holds (alg L) t t' := by
  refine ⟨⟨⟨five_relations, all_diamond⟩, fun X _ hX ⟨φ, h⟩ => no_pentagon hX φ h, ?_⟩,
    fun G _ => ⟨fun U W => ⟨fun x y => ?_, fun x y => ?_, mod_inf U W, mod_sup U W⟩,
      subgroups_modular⟩, fun X t t' h L _ => equations t t' h L⟩
  · obtain ⟨-, -, -, -, -, φ, h, -⟩ := four_pentagon
    exact ⟨φ, h⟩
  · exact iff_of_eq (congrFun (congrFun (two_steps U W) x) y)
  · exact iff_of_eq (congrFun (congrFun ((two_steps U W).trans (commute U W)) x) y)

end Arche.Lessons.Next.N9Points.Sorting
