import Mathlib.Data.Set.Card
import Arche.Lessons.First.W2Laws.Boolean

/-! # Circuits for zero and one

The set `{0,1}` is `Fin 2`, as in `Boolean.lean`: `bar` is the algebra with `x ∣ y = 1 - xy` and
`lat` the one with minimum and maximum. -/

namespace Arche.Lessons.First.W2Laws.Circuits
open Arche.Lessons.UniversalAlgebra.Free
open Arche.Lessons.First.W2Laws.Clone
open Arche.Lessons.First.W2Laws.Boolean

/-! ## Gates -/

/-- With `1` for "true", minimum, maximum, `1 - x` and `1 - xy` say "and", "or", "not" and
"not both". The differences are those of integers. -/
lemma gates_meaning (x y : Fin 2) :
    (min x y = 1 ↔ x = 1 ∧ y = 1) ∧ (max x y = 1 ↔ x = 1 ∨ y = 1) ∧
    (1 - x = 1 ↔ ¬ x = 1) ∧ (1 - x * y = 1 ↔ ¬ (x = 1 ∧ y = 1)) ∧
    (((1 - x : Fin 2) : ℕ) : ℤ) = 1 - (x : ℕ) ∧
    (((1 - x * y : Fin 2) : ℕ) : ℤ) = 1 - (x : ℕ) * (y : ℕ) := by
  revert x y
  decide

/-! ## The exclusive or -/

/-- `x ∣ y = 1 - xy`. -/
def nand (x y : Fin 2) : Fin 2 := 1 - x * y

/-- `x ⊕ y` is `1` if exactly one of `x`, `y` is `1`, and `0` otherwise. -/
def xor (x y : Fin 2) : Fin 2 := if (x = 1 ∧ ¬ y = 1) ∨ (¬ x = 1 ∧ y = 1) then 1 else 0

/-- The exclusive or as an operation with two places. -/
def xorOp : Op (Fin 2) 2 := fun a => xor (a 0) (a 1)

/-- The row of the table for `x`, `y`: the entries `x`, `y`, `u`, `x ∣ u`, `y ∣ u` and
`(x ∣ u) ∣ (y ∣ u)`, where `u = x ∣ y`. -/
def row (x y : Fin 2) : List (Fin 2) :=
  let u := nand x y
  [x, y, u, nand x u, nand y u, nand (nand x u) (nand y u)]

/-- The table. -/
lemma table : row 0 0 = [0, 0, 1, 1, 1, 0] ∧ row 0 1 = [0, 1, 1, 1, 0, 1] ∧
    row 1 0 = [1, 0, 1, 0, 1, 1] ∧ row 1 1 = [1, 1, 0, 1, 1, 0] := by decide

/-- The four rows show the formula for the exclusive or. -/
lemma xor_eq (x y : Fin 2) : xor x y = nand (nand x (nand x y)) (nand y (nand x y)) := by
  obtain ⟨h₁, h₂, h₃, h₄⟩ := table
  have last {x y a b c d e f : Fin 2} (h : row x y = [a, b, c, d, e, f]) :
      nand (nand x (nand x y)) (nand y (nand x y)) = f := by
    simp only [row, List.cons.injEq, and_true] at h
    exact h.2.2.2.2.2
  match x, y with
  | 0, 0 => exact (last h₁).symm
  | 0, 1 => exact (last h₂).symm
  | 1, 0 => exact (last h₃).symm
  | 1, 1 => exact (last h₄).symm

/-- The term `p ∣ q`. -/
def barTerm {X : Type} (p q : Term barSig X) : Term barSig X := .app () (![p, q] : Fin 2 → _)

/-- The term `(x ∣ u) ∣ (y ∣ u)` with `u = x ∣ y`. -/
def xorTerm : Term barSig (Fin 2) :=
  let u := barTerm (.var 0) (.var 1)
  barTerm (barTerm (.var 0) u) (barTerm (.var 1) u)

lemma xorOp_eq : xorOp = termOp bar xorTerm := funext fun a => xor_eq (a 0) (a 1)

/-- The number of gates if a term is built as a tree, without using an output twice. -/
def treeGates {X : Type} : Term barSig X → ℕ
  | .var _ => 0
  | .app _ t => treeGates (t (0 : Fin 2)) + treeGates (t (1 : Fin 2)) + 1

/-- `Circuit k l`: there is a circuit with the inputs `x`, `y` and `k` gates `∣` in which `l` lists
the maps computed at the two inputs and at the outputs of the gates. An input or output can be used
any number of times. -/
inductive Circuit : ℕ → List (Op (Fin 2) 2) → Prop
  | inputs : Circuit 0 [proj (Fin 2) 0, proj (Fin 2) 1]
  | gate {k l f g} : Circuit k l → f ∈ l → g ∈ l → Circuit (k + 1) ((fun a => nand (f a) (g a)) :: l)

/-- Four gates suffice, since `u` is used twice. -/
lemma four_gates : ∃ l, Circuit 4 l ∧ xorOp ∈ l := by
  have c₁ := Circuit.inputs.gate (f := proj (Fin 2) 0) (g := proj (Fin 2) 1) (by simp) (by simp)
  have c₂ := c₁.gate (f := proj (Fin 2) 0) (g := fun a => nand (a 0) (a 1)) (by simp)
    (List.mem_cons_self ..)
  have c₃ := c₂.gate (f := proj (Fin 2) 1) (g := fun a => nand (a 0) (a 1)) (by simp)
    (List.mem_cons_of_mem _ (List.mem_cons_self ..))
  have c₄ := c₃.gate (List.mem_cons_of_mem _ (List.mem_cons_self ..)) (List.mem_cons_self ..)
  refine ⟨_, c₄, ?_⟩
  rw [show xorOp = _ from funext fun a => xor_eq (a 0) (a 1)]
  exact List.mem_cons_self ..

/-- The four values of a map as the binary digits of a number. -/
def code (f : Op (Fin 2) 2) : ℕ :=
  8 * (f ![0, 0]).val + 4 * (f ![0, 1]).val + 2 * (f ![1, 0]).val + (f ![1, 1]).val

lemma code_nand (f g : Op (Fin 2) 2) :
    code (fun a => nand (f a) (g a)) = 15 - Nat.land (code f) (code g) := by
  unfold code
  beta_reduce
  generalize f ![0, 0] = a, f ![0, 1] = b, f ![1, 0] = c, f ![1, 1] = d
  generalize g ![0, 0] = a', g ![0, 1] = b', g ![1, 0] = c', g ![1, 1] = d'
  revert a b c d a' b' c' d'
  decide

/-- The lists of codes for all circuits with `k` gates. -/
def codes : ℕ → List (List ℕ)
  | 0 => [[3, 5]]
  | k + 1 => (codes k).flatMap fun l => l.flatMap fun a => l.map fun b => (15 - Nat.land a b) :: l

lemma Circuit.codes_mem {k l} (h : Circuit k l) : l.map code ∈ codes k := by
  induction h with
  | inputs => decide
  | @gate k l f g _ hf hg ih =>
    refine List.mem_flatMap.mpr ⟨_, ih, List.mem_flatMap.mpr ⟨_, List.mem_map_of_mem hf,
      List.mem_map.mpr ⟨_, List.mem_map_of_mem hg, ?_⟩⟩⟩
    rw [List.map_cons, code_nand]

/-- Three gates do not suffice: all circuits with at most three gates are listed. -/
lemma not_three_gates {k l} (h : Circuit k l) (hx : xorOp ∈ l) : 4 ≤ k := by
  by_contra hk
  have h6 : 6 ∈ l.map code := List.mem_map.mpr ⟨_, hx, by decide⟩
  have key : ∀ k < 4, ∀ l ∈ codes k, 6 ∉ l := by decide +kernel
  exact key k (by omega) _ h.codes_mem h6

/-! ## Only "and" and "or" -/

/-- The four operations `x`, `y`, `x ∧ y`, `x ∨ y`. -/
def four : Set (Op (Fin 2) 2) :=
  {fun a => a 0, fun a => a 1, fun a => min (a 0) (a 1), fun a => max (a 0) (a 1)}

/-- The formulas of the four operations. -/
def formulas : List (Fin 2 → Fin 2 → Fin 2) := [fun x _ => x, fun _ y => y, min, max]

lemma mem_four {f : Op (Fin 2) 2} : f ∈ four ↔ ∃ φ ∈ formulas, f = fun a => φ (a 0) (a 1) := by
  simp [four, formulas]

/-- Two of the four, joined or met, give one of the four: each of the pairs is tried. -/
lemma four_closed {f g : Op (Fin 2) 2} (hf : f ∈ four) (hg : g ∈ four) :
    (fun a => min (f a) (g a)) ∈ four ∧ (fun a => max (f a) (g a)) ∈ four := by
  have pairs : ∀ φ ∈ formulas, ∀ ψ ∈ formulas,
      (∃ χ ∈ formulas, ∀ x y, min (φ x y) (ψ x y) = χ x y) ∧
      ∃ χ ∈ formulas, ∀ x y, max (φ x y) (ψ x y) = χ x y := by decide
  obtain ⟨φ, hφ, rfl⟩ := mem_four.mp hf
  obtain ⟨ψ, hψ, rfl⟩ := mem_four.mp hg
  obtain ⟨⟨χ, hχ, h⟩, χ', hχ', h'⟩ := pairs φ hφ ψ hψ
  exact ⟨mem_four.mpr ⟨χ, hχ, funext fun a => h _ _⟩, mem_four.mpr ⟨χ', hχ', funext fun a => h' _ _⟩⟩

/-- No further operation with two places arises, however long the term is. -/
lemma termOps_lat : termOps lat 2 = four := by
  have hC := isClone_termOps lat
  have hb := containsBasic_termOps lat
  apply Set.Subset.antisymm
  · rintro _ ⟨-, t, rfl⟩
    induction t with
    | var i =>
      match i with
      | 0 => exact Or.inl rfl
      | 1 => exact Or.inr (Or.inl rfl)
    | app c t ih =>
      cases c with
      | meet => exact (four_closed (ih (0 : Fin 2)) (ih (1 : Fin 2))).1
      | join => exact (four_closed (ih (0 : Fin 2)) (ih (1 : Fin 2))).2
  · rintro _ (rfl | rfl | rfl | rfl)
    · exact hC.proj_mem 2 0
    · exact hC.proj_mem 2 1
    · exact hb.op_mem LatSym.meet (by decide)
    · exact hb.op_mem LatSym.join (by decide)

/-- The four operations are different: their codes are `3`, `5`, `1`, `7`. -/
lemma four_card : four.ncard = 4 := by
  have h : (code '' four) = (({3, 5, 1, 7} : Finset ℕ) : Set ℕ) := by
    simp only [four, Set.image_insert_eq, Set.image_singleton, Finset.coe_insert,
      Finset.coe_singleton]
    rfl
  have le : four.ncard ≤ 4 := by
    refine (Set.ncard_insert_le _ _).trans (Nat.succ_le_succ ?_)
    refine (Set.ncard_insert_le _ _).trans (Nat.succ_le_succ ?_)
    exact (Set.ncard_insert_le _ _).trans (Nat.succ_le_succ (Set.ncard_singleton _).le)
  have ge := Set.ncard_image_le (f := code) (Set.toFinite four)
  rw [h, Set.ncard_coe_finset] at ge
  exact le_antisymm le ge

/-- The four operations increase or stay when inputs are raised. -/
lemma four_mono {f : Op (Fin 2) 2} (hf : f ∈ four) (u v : Fin 2 → Fin 2) (h : ∀ i, u i ≤ v i) :
    f u ≤ f v := by
  rcases hf with rfl | rfl | rfl | rfl
  · exact h 0
  · exact h 1
  · exact min_le_min (h 0) (h 1)
  · exact max_le_max (h 0) (h 1)

/-- `alg.laws.eg-circuits`. The meanings of the gates; the table, the formula for the exclusive or,
which is therefore a term operation for `∣`, and the number of gates: five as a tree, four as a
circuit, and not fewer; the `16` maps with two places, of which exactly the four different maps `x`,
`y`, `x ∧ y`, `x ∨ y` are term operations for `∧` and `∨`; these four are closed under joining and
meeting and respect the order, and the exclusive or does not. -/
theorem eg_circuits :
    -- gates
    (∀ x y : Fin 2, (min x y = 1 ↔ x = 1 ∧ y = 1) ∧ (max x y = 1 ↔ x = 1 ∨ y = 1) ∧
      (1 - x = 1 ↔ ¬ x = 1) ∧ (1 - x * y = 1 ↔ ¬ (x = 1 ∧ y = 1)) ∧
      (((1 - x : Fin 2) : ℕ) : ℤ) = 1 - (x : ℕ) ∧
      (((1 - x * y : Fin 2) : ℕ) : ℤ) = 1 - (x : ℕ) * (y : ℕ)) ∧
    -- the exclusive or
    (row 0 0 = [0, 0, 1, 1, 1, 0] ∧ row 0 1 = [0, 1, 1, 1, 0, 1] ∧
      row 1 0 = [1, 0, 1, 0, 1, 1] ∧ row 1 1 = [1, 1, 0, 1, 1, 0]) ∧
    (∀ x y, xor x y = nand (nand x (nand x y)) (nand y (nand x y))) ∧
    (xorOp = termOp bar xorTerm ∧ xorOp ∈ termOps bar 2) ∧
    (treeGates xorTerm = 5 ∧ (∃ l, Circuit 4 l ∧ xorOp ∈ l) ∧
      ∀ k l, Circuit k l → xorOp ∈ l → 4 ≤ k) ∧
    -- only "and" and "or"
    (Nat.card (Op (Fin 2) 2) = 2 ^ 4 ∧ 2 ^ 4 = 16) ∧
    (termOps lat 2 = four ∧ four.ncard = 4) ∧
    (∀ f ∈ four, ∀ g ∈ four,
      (fun a => min (f a) (g a)) ∈ four ∧ (fun a => max (f a) (g a)) ∈ four) ∧
    (∀ x y : Fin 2, max x (min x y) = x) ∧
    (∀ f ∈ four, ∀ u v : Fin 2 → Fin 2, (∀ i, u i ≤ v i) → f u ≤ f v) ∧
    (xorOp ![1, 0] = 1 ∧ xorOp ![1, 1] = 0 ∧
      ¬ (∀ u v : Fin 2 → Fin 2, (∀ i, u i ≤ v i) → xorOp u ≤ xorOp v) ∧
      xorOp ∉ termOps lat 2) := by
  have h₁ : xorOp ![1, 0] = 1 := by decide
  have h₂ : xorOp ![1, 1] = 0 := by decide
  have h₃ : ¬ (∀ u v : Fin 2 → Fin 2, (∀ i, u i ≤ v i) → xorOp u ≤ xorOp v) := fun h => by
    have := h ![1, 0] ![1, 1] (by decide)
    rw [h₁, h₂] at this
    exact absurd this (by decide)
  refine ⟨gates_meaning, table, xor_eq, ⟨xorOp_eq, by decide, xorTerm, xorOp_eq⟩,
    ⟨rfl, four_gates, fun _ _ => not_three_gates⟩, ⟨?_, rfl⟩, ⟨termOps_lat, four_card⟩,
    fun _ hf _ hg => four_closed hf hg, by decide, fun _ => four_mono,
    h₁, h₂, h₃, fun h => h₃ (four_mono (termOps_lat ▸ h))⟩
  simp [Op]

end Arche.Lessons.First.W2Laws.Circuits
