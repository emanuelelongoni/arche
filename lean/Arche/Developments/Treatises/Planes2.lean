import Arche.Developments.AllLampsOn.Claim3
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.GroupTheory.Coset.Card
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.CharP.Two
import Mathlib.Tactic

/-!
Certificates for the treatise "Elimination and rank" (`planes`), second part: the lamps.

A pattern gives each lamp a number of `ZMod 2`: `1` if it is lit and `0` if not.
-/

set_option autoImplicit false

namespace Arche.Developments.Treatises.Planes2
open Matrix

section Any
variable {ι : Type*} [DecidableEq ι]

/-- "Press one, and it changes, together with its neighbours." `N j i` says that a wire leads from
the lamp `j` to the lamp `i`. -/
def press (N : ι → ι → Prop) [DecidableRel N] (s : ι → ZMod 2) (j : ι) : ι → ZMod 2 :=
  fun i => if i = j ∨ N j i then s i + 1 else s i

/-- The pattern after pressing the lamps of a list one after the other. -/
def after (N : ι → ι → Prop) [DecidableRel N] (s : ι → ZMod 2) (l : List ι) : ι → ZMod 2 :=
  l.foldl (press N) s

/-- "Put them all out": some sequence of presses leaves every lamp dark. -/
def CanPutOut (N : ι → ι → Prop) [DecidableRel N] (s : ι → ZMod 2) : Prop :=
  ∃ l, after N s l = 0

/-- "Choose a set of lamps such that every press changes an *even* number of them." -/
def Quiet (N : ι → ι → Prop) [DecidableRel N] (S : Finset ι) : Prop :=
  ∀ j, Even (S.filter fun i => i = j ∨ N j i).card

/-- The number of lit lamps in `S`. -/
def lit (s : ι → ZMod 2) (S : Finset ι) : ℕ := (S.filter fun i => s i = 1).card

/-- The equations: in the row of the lamp `i` there is a `1` for each lamp whose press changes it. -/
def table (N : ι → ι → Prop) [DecidableRel N] : Matrix ι ι (ZMod 2) :=
  fun i j => if i = j ∨ N j i then 1 else 0

variable (N : ι → ι → Prop) [DecidableRel N]

theorem press_eq (s : ι → ZMod 2) (j : ι) : press N s j = s + (table N).col j := by
  ext i
  simp only [press, Pi.add_apply, Matrix.col_apply, table]
  split_ifs <;> simp

/-- "To press twice is to press not at all, and the order does not matter." -/
theorem twice_and_order (s : ι → ZMod 2) (j k : ι) :
    press N (press N s j) j = s ∧ press N (press N s j) k = press N (press N s k) j := by
  simp only [press_eq]
  refine ⟨?_, by abel⟩
  ext i
  simp [add_assoc, CharTwo.add_self_eq_zero]

variable [Fintype ι]

theorem after_eq (l : List ι) : ∀ s : ι → ZMod 2,
    after N s l = s + table N *ᵥ fun j => (l.count j : ZMod 2) := by
  induction l with
  | nil => intro s; ext i; simp [after, mulVec, dotProduct]
  | cons k l ih =>
    intro s
    have := ih (press N s k)
    change after N (press N s k) l = _
    rw [this, press_eq, add_assoc, ← mulVec_single_one, ← mulVec_add]
    congr 2
    ext j
    simp only [Pi.add_apply, Pi.single_apply, List.count_cons, beq_iff_eq]
    by_cases h : j = k
    · subst h; simp [add_comm]
    · simp [h, Ne.symm h]

omit [DecidableEq ι] [Fintype ι] in
theorem neg_eq (s : ι → ZMod 2) : -s = s := by ext i; simp

/-- "Each lamp gives an equation: the presses on it and on its neighbours add up to `1` if it is
lit, and to `0` if not." -/
theorem equations (s : ι → ZMod 2) : CanPutOut N s ↔ ∃ x, table N *ᵥ x = s := by
  constructor
  · rintro ⟨l, hl⟩
    rw [after_eq] at hl
    exact ⟨_, by rw [← neg_eq s]; exact (neg_eq_of_add_eq_zero_right hl).symm⟩
  · rintro ⟨x, hx⟩
    refine ⟨(Finset.univ.filter fun j => x j = 1).toList, ?_⟩
    have two : ∀ a : ZMod 2, (if a = 1 then 1 else 0) = a := by decide
    have : (fun j => (((Finset.univ.filter fun j => x j = 1).toList.count j : ℕ) : ZMod 2)) = x := by
      ext j
      rw [(Finset.nodup_toList _).count]
      simpa using two (x j)
    rw [after_eq, this, hx]
    ext i
    exact CharTwo.add_self_eq_zero _

/-- The numbers of a set of lamps: `1` in the set and `0` outside. -/
def mark (S : Finset ι) : ι → ZMod 2 := fun i => if i ∈ S then 1 else 0

theorem mark_surj (y : ι → ZMod 2) : mark (Finset.univ.filter fun j => y j = 1) = y := by
  have two : ∀ a : ZMod 2, (if a = 1 then 1 else 0) = a := by decide
  ext j
  simpa [mark] using two (y j)

theorem mark_dot (S : Finset ι) (s : ι → ZMod 2) : mark S ⬝ᵥ s = (lit s S : ZMod 2) := by
  have two : ∀ a : ZMod 2, a = if a = 1 then 1 else 0 := by decide
  rw [lit, Finset.card_filter, Nat.cast_sum]
  simp only [dotProduct, mark, ite_mul, one_mul, zero_mul, Finset.sum_ite_mem, Finset.univ_inter]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
  exact two _

theorem even_iff (n : ℕ) : Even n ↔ (n : ZMod 2) = 0 := (ZMod.natCast_eq_zero_iff_even).symm

theorem quiet_iff (S : Finset ι) : Quiet N S ↔ mark S ᵥ* table N = 0 := by
  rw [funext_iff]
  refine forall_congr' fun j => ?_
  change _ ↔ mark S ⬝ᵥ (table N).col j = 0
  rw [mark_dot, even_iff, lit]
  have : ∀ i, (table N).col j i = 1 ↔ (i = j ∨ N j i) := fun i => by
    simp only [Matrix.col_apply, table]
    split_ifs with h <;> simp [h]
  simp only [this]

/-- "If the lit lamps meet such a set in an odd number, the number stays odd, whatever one presses." -/
theorem stays (S : Finset ι) (hS : Quiet N S) (s : ι → ZMod 2) (l : List ι) :
    Odd (lit (after N s l) S) ↔ Odd (lit s S) := by
  rw [← Nat.not_even_iff_odd, ← Nat.not_even_iff_odd, even_iff, even_iff, ← mark_dot, ← mark_dot,
    after_eq, dotProduct_add, dotProduct_mulVec, (quiet_iff N S).mp hS, zero_dotProduct, add_zero]

/-- On every board: a pattern can be put out exactly if its lit lamps meet every quiet set in an
even number. -/
theorem quiet_decides (s : ι → ZMod 2) :
    CanPutOut N s ↔ ∀ S, Quiet N S → Even (lit s S) := by
  rw [equations, AllLampsOn.Claim3.solvable_iff]
  constructor
  · intro h S hS
    rw [even_iff, ← mark_dot]
    exact h _ ((quiet_iff N S).mp hS)
  · intro h y hy
    rw [← mark_surj y] at hy ⊢
    rw [mark_dot, ← even_iff]
    exact h _ ((quiet_iff N _).mpr hy)

/-- "Hang up as many lamps as you like and wire them as you like, if only each lamp changes itself,
and the wires work both ways. *If all lamps are on, they can all be put out.*" That each lamp changes
itself is part of `press`. -/
theorem allon (sym : ∀ i j, N i j → N j i) : CanPutOut N fun _ => 1 := by
  rw [equations]
  refine AllLampsOn.Claim3.exists_plan _ (fun i j => ?_) (fun i => by simp [table])
  simp only [table]
  refine if_congr ⟨?_, ?_⟩ rfl rfl <;>
  · rintro (h | h)
    · exact .inl h.symm
    · exact .inr (sym _ _ h)

end Any

/-! ### Twenty-five lamps -/

/-- The lamps: row and column. -/
abbrev Lamp : Type := Fin 5 × Fin 5

/-- The neighbours "above, below, left and right". -/
abbrev Next (p q : Lamp) : Prop :=
  (p.2 = q.2 ∧ (p.1.val + 1 = q.1.val ∨ q.1.val + 1 = p.1.val)) ∨
  (p.1 = q.1 ∧ (p.2.val + 1 = q.2.val ∨ q.2.val + 1 = p.2.val))

/-- A set of lamps as a drawing: five rows of five digits. -/
def draw (d : Fin 5 → Fin 5 → ℕ) : Finset Lamp := Finset.univ.filter fun p => d p.1 p.2 = 1

/-- The first set beside the lamps. -/
def one : Finset Lamp := draw
  ![![1, 0, 1, 0, 1], ![1, 0, 1, 0, 1], ![0, 0, 0, 0, 0], ![1, 0, 1, 0, 1], ![1, 0, 1, 0, 1]]

/-- The second set beside the lamps. -/
def two : Finset Lamp := draw
  ![![1, 1, 0, 1, 1], ![0, 0, 0, 0, 0], ![1, 1, 0, 1, 1], ![0, 0, 0, 0, 0], ![1, 1, 0, 1, 1]]

/-- The sum of the two: the lamps that lie in exactly one of them. -/
def three : Finset Lamp := draw
  ![![0, 1, 1, 1, 0], ![1, 0, 1, 0, 1], ![1, 1, 0, 1, 1], ![1, 0, 1, 0, 1], ![0, 1, 1, 1, 0]]

theorem three_eq : three = symmDiff one two := by decide +kernel

/-- If the first row of a quiet set is `a`, the equations of the first four rows give the others. -/
def rows (a : Fin 5 → ZMod 2) : ℕ → Fin 5 → ZMod 2
  | 0 => a
  | 1 => fun c => a c + (if h : 0 < c.val then a ⟨c - 1, by omega⟩ else 0) +
      (if h : c.val + 1 < 5 then a ⟨c + 1, h⟩ else 0)
  | n + 2 => fun c => rows a (n + 1) c +
      (if h : 0 < c.val then rows a (n + 1) ⟨c - 1, by omega⟩ else 0) +
      (if h : c.val + 1 < 5 then rows a (n + 1) ⟨c + 1, h⟩ else 0) + rows a n c

/-- The equations of the last row hold only for four choices of the first row: 32 cases. -/
theorem last_row : ∀ a0 a1 a2 a3 a4 : ZMod 2,
    (∀ c, rows ![a0, a1, a2, a3, a4] 5 c = 0) →
    (∃ S ∈ [∅, one, two, three], ∀ i j : Fin 5,
      rows ![a0, a1, a2, a3, a4] i j = if (i, j) ∈ S then 1 else 0) := by
  decide +kernel

/-- The numbers `y` row by row, with zeros below the board. -/
def grid (y : Lamp → ZMod 2) (n : ℕ) (c : Fin 5) : ZMod 2 := if h : n < 5 then y (⟨n, h⟩, c) else 0

theorem equation (y : Lamp → ZMod 2) (r c : Fin 5) : (y ᵥ* table Next) (r, c) =
    grid y r c + (if h : 0 < c.val then grid y r ⟨c - 1, by omega⟩ else 0) +
      (if h : c.val + 1 < 5 then grid y r ⟨c + 1, h⟩ else 0) +
      (if r.val = 0 then 0 else grid y (r - 1) c) + grid y (r + 1) c := by
  fin_cases r <;> fin_cases c <;>
    simp [vecMul, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_five, table, grid, Next] <;> ring

theorem flip {a b : ZMod 2} (h : a + b = 0) : b = a := by revert a b; decide

theorem grid_rows (y : Lamp → ZMod 2) (h : y ᵥ* table Next = 0) :
    ∀ n ≤ 5, ∀ c, grid y n c = rows (grid y 0) n c := by
  have e : ∀ r c, _ = (0 : ZMod 2) := fun r c => (equation y r c).symm.trans (congrFun h (r, c))
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro hn c
  match n with
  | 0 => rfl
  | 1 =>
    have := flip (e 0 c)
    simpa [rows] using this
  | n + 2 =>
    have := flip (e ⟨n + 1, by omega⟩ c)
    simp only [Nat.add_one_ne_zero, ite_false, Nat.add_sub_cancel] at this
    rw [show n + 2 = n + 1 + 1 from rfl, this]
    simp only [rows, ih (n + 1) (by omega) (by omega), ih n (by omega) (by omega)]

theorem quiet_all (S : Finset Lamp) (hS : Quiet Next S) : S ∈ [∅, one, two, three] := by
  have h := (quiet_iff Next S).mp hS
  have g := grid_rows (mark S) h
  have v : grid (mark S) 0 = ![grid (mark S) 0 0, grid (mark S) 0 1, grid (mark S) 0 2,
      grid (mark S) 0 3, grid (mark S) 0 4] := by ext i; fin_cases i <;> rfl
  rw [v] at g
  obtain ⟨T, hT, e⟩ := last_row _ _ _ _ _ fun c => by
    rw [← g 5 le_rfl c]; exact dite_eq_right (lt_irrefl 5)
  have : S = T := by
    ext ⟨i, j⟩
    have := (g i i.2.le j).trans (e i j)
    simp only [grid, i.2, dite_true, mark, Fin.eta] at this
    by_cases h1 : (i, j) ∈ S <;> by_cases h2 : (i, j) ∈ T
    · exact iff_of_true h1 h2
    · rw [ite_eq_left h1, ite_eq_right h2] at this; exact absurd this (by decide)
    · rw [ite_eq_right h1, ite_eq_left h2] at this; exact absurd this (by decide)
    · exact iff_of_false h1 h2
  exact this ▸ hT

theorem four_quiet : Quiet Next ∅ ∧ Quiet Next one ∧ Quiet Next two ∧ Quiet Next three := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> unfold Quiet <;> decide +kernel

/-- "There are only two such sets, besides their sum and the empty one." The quiet sets of the
board of 25 lamps are exactly these four, and they are different. -/
theorem quiet : {S : Finset Lamp | Quiet Next S} = {∅, one, two, symmDiff one two} ∧
    {S : Finset Lamp | Quiet Next S}.ncard = 4 := by
  have e : {S : Finset Lamp | Quiet Next S} =
      (({∅, one, two, three} : Finset (Finset Lamp)) : Set (Finset Lamp)) := by
    ext S
    simp only [Set.mem_ofPred_eq, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff]
    constructor
    · intro h
      have := quiet_all S h
      simp only [List.mem_cons, List.not_mem_nil, or_false] at this
      exact this
    · obtain ⟨h0, h1, h2, h3⟩ := four_quiet
      rintro (rfl | rfl | rfl | rfl) <;> assumption
  refine ⟨by rw [e, ← three_eq]; simp, ?_⟩
  rw [e, Set.ncard_coe_finset]
  decide +kernel

theorem mark_three : mark three = mark one + mark two := by
  rw [three_eq]
  ext p
  simp only [mark, Finset.mem_symmDiff, Pi.add_apply]
  by_cases h : p ∈ one <;> by_cases k : p ∈ two <;> simp only [h, k] <;> decide

/-- "If they meet both sets evenly, nothing stands in the way", and otherwise it cannot be done. -/
theorem board (s : Lamp → ZMod 2) :
    CanPutOut Next s ↔ Even (lit s one) ∧ Even (lit s two) := by
  rw [quiet_decides]
  constructor
  · exact fun h => ⟨h _ four_quiet.2.1, h _ four_quiet.2.2.1⟩
  · rintro ⟨h1, h2⟩ S hS
    have := quiet_all S hS
    simp only [List.mem_cons, List.not_mem_nil, or_false] at this
    rcases this with rfl | rfl | rfl | rfl
    · simp [lit]
    · exact h1
    · exact h2
    · rw [even_iff, ← mark_dot] at *
      rw [mark_three, add_dotProduct, h1, h2, add_zero]

/-- The two sums that decide, for all patterns at once. -/
def sums : (Lamp → ZMod 2) →+ ZMod 2 × ZMod 2 where
  toFun s := (mark one ⬝ᵥ s, mark two ⬝ᵥ s)
  map_zero' := by simp
  map_add' s t := by simp [dotProduct_add]

theorem sums_surj : Function.Surjective sums := by
  rintro ⟨a, b⟩
  refine ⟨Pi.single (1, 0) a + Pi.single (0, 1) b, ?_⟩
  have h : mark one (1, 0) = 1 ∧ mark one (0, 1) = 0 ∧ mark two (1, 0) = 0 ∧
      mark two (0, 1) = 1 := by decide +kernel
  simp [sums, dotProduct_add, h]

/-- "**Of the `2²⁵` patterns one can put out exactly a quarter.**" -/
theorem quarter : Nat.card (Lamp → ZMod 2) = 2 ^ 25 ∧
    Nat.card {s : Lamp → ZMod 2 // CanPutOut Next s} = 2 ^ 23 ∧
    4 * Nat.card {s : Lamp → ZMod 2 // CanPutOut Next s} = Nat.card (Lamp → ZMod 2) := by
  have all : Nat.card (Lamp → ZMod 2) = 2 ^ 25 := by simp [Nat.card_eq_fintype_card, ZMod.card]
  have ker : Nat.card {s : Lamp → ZMod 2 // CanPutOut Next s} = Nat.card sums.ker := by
    refine Nat.card_congr (Equiv.subtypeEquivRight fun s => ?_)
    rw [board, even_iff, even_iff, ← mark_dot, ← mark_dot, AddMonoidHom.mem_ker]
    exact Prod.mk_eq_zero.symm
  have quot : Nat.card ((Lamp → ZMod 2) ⧸ sums.ker) = 4 := by
    rw [Nat.card_congr (QuotientAddGroup.quotientKerEquivOfSurjective sums sums_surj).toEquiv]
    simp
  have := AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup sums.ker
  rw [quot, ← ker] at this
  rw [all] at this ⊢
  omega

/-- "And if all lamps are on? Both sets have twelve lamps, so it can be done." -/
theorem all_on_here : one.card = 12 ∧ two.card = 12 ∧ CanPutOut Next fun _ => 1 := by
  have h : one.card = 12 ∧ two.card = 12 := by decide +kernel
  refine ⟨h.1, h.2, (board _).mpr ?_⟩
  simp only [lit, Finset.filter_true, h.1, h.2]
  decide

end Arche.Developments.Treatises.Planes2
