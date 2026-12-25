import Mathlib.Data.Set.Card
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Algebra.Group.Fin.Basic
import Arche.Lessons.First.W2Laws.Circuits

set_option autoImplicit false

namespace Arche.Drills.Items.BoxOfGates
open Arche.Lessons.UniversalAlgebra.Free
open Arche.Lessons.First.W2Structures.Basic
open Arche.Lessons.First.W2Laws.Shared
open Arche.Lessons.First.W2Laws.Clone
open Arche.Lessons.First.W2Laws.Boolean

/-!
Certificates for the drills of
`library/drills/dev.alg.laws.boolean-operations.box-of-gates.yaml`.

Current is `1` and no current is `0`, in `Fin 2`, where the sum is the sum modulo `2`. A machine with
`n ≥ 1` switches and one lamp is a term in `n` variables, and what it does is the term operation
`{0,1}ⁿ → {0,1}`: `termOps A n` is the set of all maps that machines made of the gates of `A` compute.
`lat` has the gates "and" and "or" (minimum and maximum).
-/

/-! ### Machines from one kind of gate with two wires -/

/-- The box with the one kind of gate `g`. -/
def box (g : Fin 2 → Fin 2 → Fin 2) : Alg barSig :=
  ⟨Fin 2, fun _ (a : Fin 2 → Fin 2) => g (a 0) (a 1)⟩

/-- What the machines with `n` switches and one lamp from the gate `g` do: the term operations. -/
abbrev machines (g : Fin 2 → Fin 2 → Fin 2) (n : ℕ) : Set (Op (Fin 2) n) := termOps (box g) n

/-- What the machines with `n` switches and one lamp from "and" and "or" do. -/
abbrev andOr (n : ℕ) : Set (Op (Fin 2) n) := termOps lat n

section Box
variable {g : Fin 2 → Fin 2 → Fin 2} {n : ℕ}

/-- A switch may be connected with the lamp directly. -/
theorem switch_mem (i : Fin n) : (fun a => a i : Op (Fin 2) n) ∈ machines g n :=
  (isClone_termOps (box g)).proj_mem n i

/-- Two machines may be connected by a gate. -/
theorem gate_mem {f h : Op (Fin 2) n} (hf : f ∈ machines g n) (hh : h ∈ machines g n) :
    (fun a => g (f a) (h a) : Op (Fin 2) n) ∈ machines g n :=
  binary_mem (isClone_termOps (box g)) ((containsBasic_termOps (box g)).op_mem () (by decide)) hf hh

/-- What all switches have and no gate destroys, all machines have. -/
theorem machine_induction {P : Op (Fin 2) n → Prop} (hs : ∀ i, P fun a => a i)
    (hg : ∀ f h, P f → P h → P fun a => g (f a) (h a)) : ∀ f ∈ machines g n, P f := by
  rintro _ ⟨-, t, rfl⟩
  induction t with
  | var i => exact hs i
  | app c t ih => exact hg _ _ (ih (0 : Fin 2)) (ih (1 : Fin 2))

/-- If a gate gives `c` when both wires have `c`, then so does every machine when all switches
have `c`. -/
theorem all_equal {c : Fin 2} (hc : g c c = c) : ∀ f ∈ machines g n, f (fun _ => c) = c :=
  machine_induction (P := fun f => f (fun _ => c) = c) (fun _ => rfl) fun f h hf hh => by
    simp only [hf, hh, hc]

/-- A box in which "not both" can be built gives every map. -/
theorem everything (h : (fun a => 1 - a 0 * a 1 : Op (Fin 2) 2) ∈ machines g 2) (hn : 1 ≤ n)
    (f : Op (Fin 2) n) : f ∈ machines g n :=
  termOps_subset (A := bar) (isClone_termOps (box g))
    ⟨fun _ _ => h, fun _ h0 => absurd h0 (Nat.succ_ne_zero 1)⟩ n (every_map hn f)

end Box

/-! ### What do all machines respect? -/

/-- Drill `dev.alg.laws.boolean-operations.box-of-gates/and-and-or-only`. The position of the three
switches `x`, `y`, `z` is `a 0`, `a 1`, `a 2`. There is a machine from "and" and "or" for the options 0
and 3, and none for the options 1, 2 and 4. Then the reasons: the machines for 0 and 3; no machine with
any number of switches goes out when one more switch is turned on; and for the other three wishes a
position at which the lamp shall burn and a switch that must not be turned on there. -/
theorem and_and_or_only :
    ((∃ f ∈ andOr 3, ∀ a, f a = 1 ↔ a 0 = 1 ∨ (a 1 = 1 ∧ a 2 = 1)) ∧
      (¬ ∃ f ∈ andOr 3, ∀ a, f a = 1 ↔ (Finset.univ.filter fun i => a i = 1).card = 1) ∧
      (¬ ∃ f ∈ andOr 3, ∀ a, f a = 1 ↔ a 0 = a 1) ∧
      (∃ f ∈ andOr 3, ∀ a, f a = 1 ↔ a 0 = 1) ∧
      ¬ ∃ f ∈ andOr 3, ∀ a, f a = 1 ↔ (Finset.univ.filter fun i => a i = 1).card ≤ 2) ∧
    ((fun a => max (a 0) (min (a 1) (a 2)) : Op (Fin 2) 3) ∈ andOr 3 ∧
      ∀ a : Fin 3 → Fin 2, max (a 0) (min (a 1) (a 2)) = 1 ↔ a 0 = 1 ∨ (a 1 = 1 ∧ a 2 = 1)) ∧
    (fun a => a 0 : Op (Fin 2) 3) ∈ andOr 3 ∧
    (∀ n, ∀ f ∈ andOr n, ∀ (a : Fin n → Fin 2) (i : Fin n),
      f a = 1 → f (Function.update a i 1) = 1) ∧
    (((Finset.univ.filter fun i => (![1, 0, 0] : Fin 3 → Fin 2) i = 1).card = 1 ∧
        (Finset.univ.filter fun i =>
          Function.update (![1, 0, 0] : Fin 3 → Fin 2) 1 1 i = 1).card ≠ 1) ∧
      ((![0, 0, 0] : Fin 3 → Fin 2) 0 = (![0, 0, 0] : Fin 3 → Fin 2) 1 ∧
        Function.update (![0, 0, 0] : Fin 3 → Fin 2) 0 1 0 ≠
          Function.update (![0, 0, 0] : Fin 3 → Fin 2) 0 1 1) ∧
      ((Finset.univ.filter fun i => (![1, 1, 0] : Fin 3 → Fin 2) i = 1).card ≤ 2 ∧
        ¬ (Finset.univ.filter fun i =>
          Function.update (![1, 1, 0] : Fin 3 → Fin 2) 2 1 i = 1).card ≤ 2)) := by
  have hC := isClone_termOps lat
  have hb := containsBasic_termOps lat
  have m0 : (fun a => max (a 0) (min (a 1) (a 2)) : Op (Fin 2) 3) ∈ andOr 3 :=
    binary_mem hC (hb.op_mem LatSym.join (by decide)) (hC.proj_mem 3 0)
      (binary_mem hC (hb.op_mem LatSym.meet (by decide)) (hC.proj_mem 3 1) (hC.proj_mem 3 2))
  have m3 : (fun a => a 0 : Op (Fin 2) 3) ∈ andOr 3 := hC.proj_mem 3 0
  have e0 : ∀ a : Fin 3 → Fin 2, max (a 0) (min (a 1) (a 2)) = 1 ↔
      a 0 = 1 ∨ (a 1 = 1 ∧ a 2 = 1) := by decide
  have mono : ∀ n, ∀ f ∈ andOr n, ∀ (a : Fin n → Fin 2) (i : Fin n),
      f a = 1 → f (Function.update a i 1) = 1 := fun n f hf a i h => by
    suffices le : ∀ j, a j ≤ Function.update a i 1 j by
      have up : f a ≤ f (Function.update a i 1) := (lattice_term hf).1 a _ le
      rw [h] at up
      exact (one_le_iff _).1 up
    intro j
    rcases eq_or_ne j i with rfl | hj
    · rw [Function.update_self]
      exact (show ∀ b : Fin 2, b ≤ 1 by decide) _
    · rw [Function.update_of_ne hj]
  refine ⟨⟨⟨_, m0, e0⟩, ?_, ?_, ⟨_, m3, fun _ => Iff.rfl⟩, ?_⟩, ⟨m0, e0⟩, m3, mono, by decide⟩
  · rintro ⟨f, hf, h⟩
    exact absurd ((h _).1 (mono 3 f hf ![1, 0, 0] 1 ((h _).2 (by decide)))) (by decide)
  · rintro ⟨f, hf, h⟩
    exact absurd ((h _).1 (mono 3 f hf ![0, 0, 0] 0 ((h _).2 (by decide)))) (by decide)
  · rintro ⟨f, hf, h⟩
    exact absurd ((h _).1 (mono 3 f hf ![1, 1, 0] 2 ((h _).2 (by decide)))) (by decide)

/-- The gate that gives current exactly when one of the two wires has current and the other none. -/
def oneOf (x y : Fin 2) : Fin 2 := if (x = 1 ∧ y = 0) ∨ (x = 0 ∧ y = 1) then 1 else 0

/-- What the machine `t` from such gates does. -/
abbrev lamp {n : ℕ} (t : Term barSig (Fin n)) : Op (Fin 2) n := termOp (box oneOf) t

/-- How often the switch `i` occurs in a machine. -/
def occurs {n : ℕ} : Term barSig (Fin n) → Fin n → ℕ
  | .var j, i => if j = i then 1 else 0
  | .app _ t, i => occurs (t (0 : Fin 2)) i + occurs (t (1 : Fin 2)) i

/-- The position `a` after the switch `i` has been turned. -/
def turn {n : ℕ} (a : Fin n → Fin 2) (i : Fin n) : Fin n → Fin 2 := Function.update a i (1 - a i)

theorem oneOf_eq : ∀ x y : Fin 2, oneOf x y = x + y := by decide

/-- A machine from such gates gives the sum of the switches, each taken as often as it occurs. -/
theorem machine_sum {n : ℕ} (t : Term barSig (Fin n)) (a : Fin n → Fin 2) :
    lamp t a = ∑ i, occurs t i • a i := by
  induction t with
  | var j =>
    change a j = _
    simp [occurs]
  | app c t ih =>
    have h : lamp (.app c t) a =
        lamp (t (0 : Fin 2)) a + lamp (t (1 : Fin 2)) a :=
      oneOf_eq _ _
    rw [h, ih (0 : Fin 2), ih (1 : Fin 2), ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => (add_nsmul _ _ _).symm

theorem even_smul {k : ℕ} (hk : Even k) (x : Fin 2) : k • x = 0 := by
  obtain ⟨m, rfl⟩ := hk
  rw [add_nsmul]
  exact (show ∀ y : Fin 2, y + y = 0 by decide) _

theorem odd_smul {k : ℕ} (hk : Odd k) (x : Fin 2) : k • x = x := by
  obtain ⟨m, rfl⟩ := hk
  rw [add_nsmul, even_smul (even_two_mul m), one_nsmul, zero_add]

/-- Turning a switch adds its number of occurrences to the sum. -/
theorem machine_turn {n : ℕ} (t : Term barSig (Fin n)) (a : Fin n → Fin 2) (i : Fin n) :
    lamp t (turn a i) = lamp t a + occurs t i • (1 : Fin 2) := by
  have e : ∀ j, turn a i j = a j + if i = j then 1 else 0 := fun j => by
    unfold turn
    rcases eq_or_ne j i with rfl | hj
    · rw [Function.update_self, ite_eq_left rfl]
      exact (show ∀ b : Fin 2, 1 - b = b + 1 by decide) _
    · rw [Function.update_of_ne hj, ite_eq_right hj.symm, add_zero]
  simp only [machine_sum, e, nsmul_add, Finset.sum_add_distrib]
  congr 1
  rw [Finset.sum_eq_single i (fun j _ hj => by rw [ite_eq_right hj.symm, nsmul_zero])
    fun h => absurd (Finset.mem_univ i) h, ite_eq_left rfl]

/-- Drill `dev.alg.laws.boolean-operations.box-of-gates/only-one-kind-of-gate`. For machines with any
number of switches, the options 0 and 3 are true for all of them and the options 1 and 2 are not. Then
the reasons: the gate gives `x + y`; a machine gives the sum of the switches that occur an odd number of
times; such a switch changes the lamp every time that it is turned, and any other never does; and one
gate gives no current for `1`, `1`, but gives current for `1`, `0`. -/
theorem only_one_kind_of_gate :
    ((∀ n, ∀ f ∈ machines oneOf n, f (fun _ => 0) = 0) ∧
      (¬ ∀ n, ∀ f ∈ machines oneOf n, f (fun _ => 1) = 1) ∧
      (¬ ∀ n, ∀ f ∈ machines oneOf n, ∀ (a : Fin n → Fin 2) (i : Fin n),
        a i = 0 → f a = 1 → f (turn a i) = 1) ∧
      ∀ n, ∀ f ∈ machines oneOf n, ∀ i : Fin n,
        (∀ a, f (turn a i) ≠ f a) ∨ ∀ a, f (turn a i) = f a) ∧
    (∀ x y, oneOf x y = x + y) ∧
    (∀ (n : ℕ) (t : Term barSig (Fin n)),
      (∀ a, lamp t a = ∑ i with Odd (occurs t i), a i) ∧
      ∀ i, (Odd (occurs t i) → ∀ a, lamp t (turn a i) ≠ lamp t a) ∧
        (Even (occurs t i) → ∀ a, lamp t (turn a i) = lamp t a)) ∧
    ((fun a => oneOf (a 0) (a 1) : Op (Fin 2) 2) ∈ machines oneOf 2 ∧
      oneOf 1 1 = 0 ∧ oneOf 1 0 = 1) := by
  have odd : ∀ {n : ℕ} (t : Term barSig (Fin n)) (i), Odd (occurs t i) →
      ∀ a, lamp t (turn a i) ≠ lamp t a := fun t i h a => by
    rw [machine_turn, odd_smul h]
    exact (show ∀ b : Fin 2, b + 1 ≠ b by decide) _
  have even : ∀ {n : ℕ} (t : Term barSig (Fin n)) (i), Even (occurs t i) →
      ∀ a, lamp t (turn a i) = lamp t a := fun t i h a => by
    rw [machine_turn, even_smul h, add_zero]
  have one : (fun a => oneOf (a 0) (a 1) : Op (Fin 2) 2) ∈ machines oneOf 2 :=
    gate_mem (switch_mem 0) (switch_mem 1)
  refine ⟨⟨fun n => all_equal (by decide), fun h => absurd (h 2 _ one) (by decide),
    fun h => absurd (h 2 _ one ![1, 0] 1 rfl (by decide)) (by decide), ?_⟩, oneOf_eq,
    fun n t => ⟨fun a => ?_, fun i => ⟨odd t i, even t i⟩⟩, one, by decide, by decide⟩
  · rintro n _ ⟨-, t, rfl⟩ i
    rcases Nat.even_or_odd (occurs t i) with h | h
    · exact Or.inr (even t i h)
    · exact Or.inl (odd t i h)
  · rw [machine_sum, Finset.sum_filter]
    refine Finset.sum_congr rfl fun i _ => ?_
    split_ifs with h
    · exact odd_smul h _
    · exact even_smul (Nat.not_odd_iff_even.1 h) _

/-! ### How much can one gate do? -/

/-- The gate that gives current exactly when both wires have none. -/
def bothOff (x y : Fin 2) : Fin 2 := if x = 0 ∧ y = 0 then 1 else 0
/-- The gate that gives current exactly when `x` is off or `y` is on. -/
def offOrOn (x y : Fin 2) : Fin 2 := if x = 0 ∨ y = 1 then 1 else 0
/-- The gate that gives current exactly when `x` is on and `y` is off. -/
def onAndOff (x y : Fin 2) : Fin 2 := if x = 1 ∧ y = 0 then 1 else 0

/-- "Not both" from the gate `bothOff`. -/
theorem not_both_mem : (fun a => 1 - a 0 * a 1 : Op (Fin 2) 2) ∈ machines bothOff 2 := by
  have n0 := gate_mem (g := bothOff) (switch_mem (0 : Fin 2)) (switch_mem 0)
  have n1 := gate_mem (g := bothOff) (switch_mem (1 : Fin 2)) (switch_mem 1)
  have h := gate_mem n0 n1
  have h' := gate_mem h h
  have e : ∀ x y : Fin 2, bothOff (bothOff (bothOff x x) (bothOff y y))
      (bothOff (bothOff x x) (bothOff y y)) = 1 - x * y := by decide
  simpa only [e] using h'

/-- Drill `dev.alg.laws.boolean-operations.box-of-gates/one-gate-for-everything`. With the first gate
every map from the positions of `n ≥ 1` switches to `{0,1}` can be built, and with each of the other
three not. Then the reasons: `g(x, x)` is "not `x`", `g(not x, not y)` is "`x` and `y`", and "or" comes
from "not" and "and"; machines from the second and from the fourth gate give no current if all switches
are off, machines from the third give current if all are on; and none of these three gives "not". -/
theorem one_gate_for_everything :
    ((∀ n, 1 ≤ n → ∀ f : Op (Fin 2) n, f ∈ machines bothOff n) ∧
      (¬ ∀ n, 1 ≤ n → ∀ f : Op (Fin 2) n, f ∈ machines oneOf n) ∧
      (¬ ∀ n, 1 ≤ n → ∀ f : Op (Fin 2) n, f ∈ machines offOrOn n) ∧
      ¬ ∀ n, 1 ≤ n → ∀ f : Op (Fin 2) n, f ∈ machines onAndOff n) ∧
    ((∀ x, bothOff x x = 1 - x) ∧ (∀ x y, bothOff (1 - x) (1 - y) = min x y) ∧
      ∀ x y : Fin 2, 1 - min (1 - x) (1 - y) = max x y) ∧
    ((∀ n, ∀ f ∈ machines oneOf n, f (fun _ => 0) = 0) ∧
      (∀ n, ∀ f ∈ machines onAndOff n, f (fun _ => 0) = 0) ∧
      ∀ n, ∀ f ∈ machines offOrOn n, f (fun _ => 1) = 1) ∧
    ((fun a => 1 - a 0 : Op (Fin 2) 1) ∉ machines oneOf 1 ∧
      (fun a => 1 - a 0 : Op (Fin 2) 1) ∉ machines offOrOn 1 ∧
      (fun a => 1 - a 0 : Op (Fin 2) 1) ∉ machines onAndOff 1) := by
  have n1 : (fun a => 1 - a 0 : Op (Fin 2) 1) ∉ machines oneOf 1 := fun h =>
    absurd (all_equal (c := 0) (by decide) _ h) (by decide)
  have n2 : (fun a => 1 - a 0 : Op (Fin 2) 1) ∉ machines offOrOn 1 := fun h =>
    absurd (all_equal (c := 1) (by decide) _ h) (by decide)
  have n3 : (fun a => 1 - a 0 : Op (Fin 2) 1) ∉ machines onAndOff 1 := fun h =>
    absurd (all_equal (c := 0) (by decide) _ h) (by decide)
  exact ⟨⟨fun n hn => everything not_both_mem hn, fun h => n1 (h 1 le_rfl _),
    fun h => n2 (h 1 le_rfl _), fun h => n3 (h 1 le_rfl _)⟩, by decide,
    ⟨fun n => all_equal (by decide), fun n => all_equal (by decide),
      fun n => all_equal (by decide)⟩, n1, n2, n3⟩

/-- The gate that gives current unless both wires have it. -/
def notBoth (x y : Fin 2) : Fin 2 := if x = 1 ∧ y = 1 then 0 else 1
/-- The gate that gives current if both wires have it. -/
def both (x y : Fin 2) : Fin 2 := if x = 1 ∧ y = 1 then 1 else 0

/-- If a list of formulas contains the two switches, and a gate leads from two of the list to one of the
list, then all machines with two switches are on the list. -/
theorem on_the_list {g : Fin 2 → Fin 2 → Fin 2} {l : List (Fin 2 → Fin 2 → Fin 2)}
    (h0 : (fun x _ => x) ∈ l) (h1 : (fun _ y => y) ∈ l)
    (hl : ∀ φ ∈ l, ∀ ψ ∈ l, ∃ χ ∈ l, ∀ x y, g (φ x y) (ψ x y) = χ x y) :
    ∀ f ∈ machines g 2, ∃ φ ∈ l, f = fun a => φ (a 0) (a 1) :=
  machine_induction (P := fun f : Op (Fin 2) 2 => ∃ φ ∈ l, f = fun a => φ (a 0) (a 1))
    (fun i => match i with
      | 0 => ⟨_, h0, rfl⟩
      | 1 => ⟨_, h1, rfl⟩) <| by
    rintro _ _ ⟨φ, hφ, rfl⟩ ⟨ψ, hψ, rfl⟩
    obtain ⟨χ, hχ, h⟩ := hl φ hφ ψ hψ
    exact ⟨χ, hχ, funext fun a => h _ _⟩

/-- Drill `dev.alg.laws.boolean-operations.box-of-gates/how-many-with-two`. Machines with two switches
count as the same if they give the same map. There are `16`, `3` and `4`. In the first case these are all
`2⁴` maps, in the second `x`, `y` and "`x` and `y`", in the third `x`, `y`, `x + y` and `x + x = 0`. -/
theorem how_many_with_two :
    ((machines notBoth 2).ncard = 16 ∧ (machines both 2).ncard = 3 ∧
      (machines oneOf 2).ncard = 4) ∧
    (machines notBoth 2 = Set.univ ∧ Nat.card (Op (Fin 2) 2) = 2 ^ 4 ∧
      Nat.card (Fin 2 → Fin 2) = 4) ∧
    machines both 2 = {fun a => a 0, fun a => a 1, fun a => both (a 0) (a 1)} ∧
    (machines oneOf 2 = {fun a => a 0, fun a => a 1, fun a => a 0 + a 1, fun a => a 0 + a 0} ∧
      ∀ x : Fin 2, x + x = 0) := by
  have h1 : machines notBoth 2 = Set.univ := by
    refine Set.eq_univ_of_forall fun f => everything ?_ (by decide) f
    have h := gate_mem (g := notBoth) (switch_mem (0 : Fin 2)) (switch_mem 1)
    have e : ∀ x y : Fin 2, notBoth x y = 1 - x * y := by decide
    simpa only [e] using h
  have c : Nat.card (Op (Fin 2) 2) = 2 ^ 4 := by simp [Op]
  have h2 : machines both 2 = {fun a => a 0, fun a => a 1, fun a => both (a 0) (a 1)} := by
    ext f
    constructor
    · intro hf
      obtain ⟨φ, hφ, rfl⟩ := on_the_list (l := [fun x _ => x, fun _ y => y, both])
        (by simp) (by simp) (by decide) f hf
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hφ
      rcases hφ with rfl | rfl | rfl <;> simp
    · rintro (rfl | rfl | rfl)
      exacts [switch_mem 0, switch_mem 1, gate_mem (switch_mem 0) (switch_mem 1)]
  have h3 : machines oneOf 2 =
      {fun a => a 0, fun a => a 1, fun a => a 0 + a 1, fun a => a 0 + a 0} := by
    ext f
    constructor
    · intro hf
      obtain ⟨φ, hφ, rfl⟩ := on_the_list
        (l := [fun x _ => x, fun _ y => y, fun x y => x + y, fun x _ => x + x])
        (by simp) (by simp) (by decide) f hf
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hφ
      rcases hφ with rfl | rfl | rfl | rfl <;> simp
    · simp only [← oneOf_eq]
      rintro (rfl | rfl | rfl | rfl)
      exacts [switch_mem 0, switch_mem 1, gate_mem (switch_mem 0) (switch_mem 1),
        gate_mem (switch_mem 0) (switch_mem 0)]
  refine ⟨⟨by rw [h1, Set.ncard_univ, c]; rfl, ?_, ?_⟩, ⟨h1, c, by simp⟩, h2, h3, by decide⟩
  · rw [h2, show ({fun a => a 0, fun a => a 1, fun a => both (a 0) (a 1)} : Set (Op (Fin 2) 2)) =
      (({fun a => a 0, fun a => a 1, fun a => both (a 0) (a 1)} : Finset (Op (Fin 2) 2)) :
        Set (Op (Fin 2) 2)) by push_cast; rfl, Set.ncard_coe_finset]
    decide
  · rw [h3, show ({fun a => a 0, fun a => a 1, fun a => a 0 + a 1, fun a => a 0 + a 0} :
      Set (Op (Fin 2) 2)) = (({fun a => a 0, fun a => a 1, fun a => a 0 + a 1, fun a => a 0 + a 0} :
        Finset (Op (Fin 2) 2)) : Set (Op (Fin 2) 2)) by push_cast; rfl, Set.ncard_coe_finset]
    decide

/-! ### How large can it be? -/

universe s u v

/-- `B` satisfies every equation, in any finite number of variables, that holds for all elements
of `A`. -/
def SatisfiesLawsOf {σ : Signature.{s}} (B : Alg.{s,v} σ) (A : Alg.{s,u} σ) : Prop :=
  ∀ (k : ℕ) (t t' : Term σ (Fin k)), Holds A t t' → Holds B t t'

/-- An algebra `B` with `n` generators that satisfies the laws of `A` is an image of the algebra of the
maps `Aⁿ → A` that are composed from the operations of `A`; the projections go to the generators. -/
theorem image_of_maps {σ : Signature.{s}} {A : Alg.{s,u} σ} {B : Alg.{s,v} σ}
    (hB : SatisfiesLawsOf B A) {n : ℕ} (b : Fin n → B) (hb : (gen (Set.range b)).set = Set.univ) :
    ∃ φ : Hom (gen (Set.range (projs A n))).alg B, Function.Surjective φ ∧
      ∀ x i, x.1 = projs A n i → φ x = b i := by
  obtain ⟨f, hf, hf'⟩ := free_iso A n
  obtain ⟨h, hh, hs⟩ := exists_surjective (A := A) b hb fun t t' e => hB n t t' (e A rfl)
  let e := Equiv.ofBijective _ hf
  have he : ∀ z, f (e.symm z) = z := e.apply_symm_apply
  have he' : ∀ z, e.symm (f z) = z := e.symm_apply_apply
  refine ⟨⟨fun z => h (e.symm z), fun c a => ?_⟩, fun y => ?_, fun x i hx => ?_⟩
  · rw [← h.map_op]
    refine congrArg h (hf.1 ?_)
    rw [he, f.map_op]
    simp only [he]
  · obtain ⟨z, rfl⟩ := hs y
    exact ⟨f z, congrArg h (he' z)⟩
  · have : x = f (cls (· = A) (.var i)) := Subtype.ext (hx.trans (hf' (.var i)).symm)
    change h (e.symm x) = b i
    rw [this, he', hh]

/-- With `n` generators and a finite `A` there are at most as many elements as maps `Aⁿ → A`. -/
theorem bound {σ : Signature.{s}} {A : Alg.{s,u} σ} [Finite A] {B : Alg.{s,v} σ}
    (hB : SatisfiesLawsOf B A) {n : ℕ} (b : Fin n → B) (hb : (gen (Set.range b)).set = Set.univ) :
    Finite B ∧ Nat.card B ≤ Nat.card (Op A n) := by
  obtain ⟨φ, hφ, -⟩ := image_of_maps hB b hb
  have : Finite (Op A n) := inferInstanceAs (Finite ((Fin n → A) → A))
  have i : Function.Injective (β := Op A n)
    (fun z : (gen (Set.range (projs A n))).alg => z.1) := Subtype.val_injective
  have : Finite (gen (Set.range (projs A n))).alg := Finite.of_injective _ i
  exact ⟨Finite.of_surjective _ hφ,
    (Nat.card_le_card_of_surjective _ hφ).trans (Nat.card_le_card_of_injective _ i)⟩

theorem card_maps (M : Type u) [Finite M] (n : ℕ) :
    Nat.card (Op M n) = Nat.card M ^ Nat.card M ^ n := by simp [Op, Nat.card_fun]

/-- Drill `dev.alg.laws.boolean-operations.box-of-gates/at-most-so-many`. The three numbers of maps from
the lists of `n` elements of `A` to `A` are `256`, `27` and `1`. Then what the question says about `B`,
for algebras with any operations; the general number, with `cⁿ` lists and `c` values; and if `A` has one
element, then `x = y` holds in `A`, and a `B` with five generators has exactly one element. -/
theorem at_most_so_many :
    ((∀ A : Type u, Nat.card A = 2 → Nat.card (Op A 3) = 256) ∧
      (∀ A : Type u, Nat.card A = 3 → Nat.card (Op A 1) = 27) ∧
      ∀ A : Type u, Nat.card A = 1 → Nat.card (Op A 5) = 1) ∧
    (∀ (σ : Signature.{s}) (A : Alg.{s,u} σ) (B : Alg.{s,v} σ), Finite A → SatisfiesLawsOf B A →
      ∀ (n : ℕ) (b : Fin n → B), (gen (Set.range b)).set = Set.univ →
        Finite B ∧ Nat.card B ≤ Nat.card (Op A n)) ∧
    (∀ (A : Type u) (n : ℕ), Finite A → Nat.card (Fin n → A) = Nat.card A ^ n ∧
      Nat.card (Op A n) = Nat.card A ^ Nat.card A ^ n) ∧
    (2 ^ 2 ^ 3 = 2 ^ 8 ∧ 2 ^ 8 = 256 ∧ 3 ^ 3 ^ 1 = 3 ^ 3 ∧ 3 ^ 3 = 27) ∧
    ∀ (σ : Signature.{s}) (A : Alg.{s,u} σ) (B : Alg.{s,v} σ), Nat.card A = 1 →
      Holds A (.var (0 : Fin 2)) (.var 1) ∧
      (SatisfiesLawsOf B A → ∀ b : Fin 5 → B, (gen (Set.range b)).set = Set.univ →
        Nat.card B = 1) := by
  have key : ∀ (A : Type u) (c n : ℕ), 0 < c → Nat.card A = c → Nat.card (Op A n) = c ^ c ^ n := by
    rintro A c n hc rfl
    have := Nat.finite_of_card_ne_zero hc.ne'
    exact card_maps A n
  refine ⟨⟨fun A h => (key A 2 3 (by decide) h).trans (by norm_num),
    fun A h => (key A 3 1 (by decide) h).trans (by norm_num),
    fun A h => (key A 1 5 (by decide) h).trans (by norm_num)⟩,
    fun σ A B hA hB n b hb => bound hB b hb, fun A n hA => ⟨by simp [Nat.card_fun], card_maps A n⟩,
    by norm_num, fun σ A B hA => ?_⟩
  have sub : Subsingleton A := (Nat.card_eq_one_iff_unique.1 hA).1
  have hxy : Holds A (.var (0 : Fin 2)) (.var 1) := fun a => sub.elim _ _
  refine ⟨hxy, fun hB b _ => Nat.card_eq_one_iff_unique.2 ⟨⟨fun x y => ?_⟩, ⟨b 0⟩⟩⟩
  exact hB 2 _ _ hxy ![x, y]

/-- Drill `dev.alg.laws.boolean-operations.box-of-gates/infinite-with-finite-laws`. The answer is no: an
infinite `B` that satisfies the laws of a finite `A` is not generated by finitely many elements. The
reason: with `n` generators `B` would be an image of the algebra of the maps `Aⁿ → A` that are composed
from the operations of `A`, and there are finitely many. The example: the sequences of zeros and ones,
added modulo `2` entry by entry, are infinitely many, satisfy the laws of `{0,1}` with the addition
modulo `2`, and so no finite list generates them. -/
theorem infinite_with_finite_laws :
    (∀ (σ : Signature.{s}) (A : Alg.{s,u} σ) (B : Alg.{s,v} σ), Finite A → Infinite B →
      SatisfiesLawsOf B A → ¬ ∃ (n : ℕ) (b : Fin n → B), (gen (Set.range b)).set = Set.univ) ∧
    (∀ (σ : Signature.{s}) (A : Alg.{s,u} σ) (B : Alg.{s,v} σ), Finite A → SatisfiesLawsOf B A →
      ∀ (n : ℕ) (b : Fin n → B), (gen (Set.range b)).set = Set.univ →
        (∃ φ : Hom (gen (Set.range (projs A n))).alg B, Function.Surjective φ) ∧
        (1 ≤ n → termOps A n = (gen (Set.range (projs A n))).set) ∧ Finite (Op A n)) ∧
    ∃ B : Alg barSig, B = ⟨ℕ → Fin 2, fun _ (a : Fin 2 → ℕ → Fin 2) i => a 0 i + a 1 i⟩ ∧
      Infinite B ∧ SatisfiesLawsOf B (box fun x y => x + y) ∧ Finite (box fun x y => x + y) ∧
      ¬ ∃ (n : ℕ) (b : Fin n → B), (gen (Set.range b)).set = Set.univ := by
  have no : ∀ {σ : Signature.{s}} {A : Alg.{s,u} σ} {B : Alg.{s,v} σ}, Finite A → Infinite B →
      SatisfiesLawsOf B A → ¬ ∃ (n : ℕ) (b : Fin n → B), (gen (Set.range b)).set = Set.univ := by
    rintro σ A B hA hB h ⟨n, b, hb⟩
    exact not_finite_iff_infinite.2 hB (bound h b hb).1
  have fin : Finite (box fun x y => x + y) := inferInstanceAs (Finite (Fin 2))
  have inf : Infinite (ℕ → Fin 2) := inferInstance
  have laws : SatisfiesLawsOf (⟨ℕ → Fin 2, fun _ (a : Fin 2 → ℕ → Fin 2) i => a 0 i + a 1 i⟩ :
      Alg barSig) (box fun x y => x + y) := by
    intro k t t' h a
    funext i
    let π : Hom (⟨ℕ → Fin 2, fun _ (a : Fin 2 → ℕ → Fin 2) i => a 0 i + a 1 i⟩ : Alg barSig)
      (box fun x y => x + y) := ⟨fun x => x i, fun _ _ => rfl⟩
    exact (π.map_value a t).trans ((h _).trans (π.map_value a t').symm)
  refine ⟨fun σ A B => no, fun σ A B hA hB n b hb => ⟨?_, termOps_eq_gen A,
    inferInstanceAs (Finite ((Fin n → A) → A))⟩, _, rfl, inf, laws, fin, ?_⟩
  · obtain ⟨φ, hφ, -⟩ := image_of_maps hB b hb
    exact ⟨φ, hφ⟩
  · rintro ⟨n, b, hb⟩
    exact not_finite_iff_infinite.2 inf (bound laws b hb).1

end Arche.Drills.Items.BoxOfGates
