import Arche.Lessons.Next.N11Portraits.Shared
import Mathlib.GroupTheory.Perm.Cycle.Basic

/-!
# Two shuffles that undo themselves

Certificate for `x.grp.portrait.two-shuffles.solution`.  The places `1, …, m` are the elements
`0, …, m - 1` of `Fin m`: the place with the number `p` is `p - 1`, so an even place has an odd
value.  An order of the cards is the map that tells which card lies at each place.
-/

set_option autoImplicit false

namespace Arche.Lessons.Next.N11Portraits.TwoShuffles

open Equiv Shared

variable {m : ℕ}

/-- The partner of a place in the first shuffle: `1 ↔ 2`, `3 ↔ 4`, and so on. -/
def partnerX (i : Fin m) : Fin m :=
  if i.val % 2 = 0 then (if h : i.val + 1 < m then ⟨i + 1, h⟩ else i) else ⟨i - 1, by omega⟩

/-- The partner of a place in the second shuffle: `2 ↔ 3`, `4 ↔ 5`, and so on. -/
def partnerY (i : Fin m) : Fin m :=
  if i.val % 2 = 1 then (if h : i.val + 1 < m then ⟨i + 1, h⟩ else i) else ⟨i - 1, by omega⟩

theorem partnerX_val (i : Fin m) : (partnerX i).val =
    if i.val % 2 = 0 then (if i.val + 1 < m then i.val + 1 else i.val) else i.val - 1 := by
  unfold partnerX; split_ifs <;> rfl

theorem partnerY_val (i : Fin m) : (partnerY i).val =
    if i.val % 2 = 1 then (if i.val + 1 < m then i.val + 1 else i.val) else i.val - 1 := by
  unfold partnerY; split_ifs <;> rfl

theorem involutiveX : Function.Involutive (partnerX (m := m)) := fun i => Fin.ext (by
  have := i.2
  rw [partnerX_val, partnerX_val]; split_ifs <;> omega)

theorem involutiveY : Function.Involutive (partnerY (m := m)) := fun i => Fin.ext (by
  have := i.2
  rw [partnerY_val, partnerY_val]; split_ifs <;> omega)

/-- The shuffle `x` as a permutation of the places. -/
def x (m : ℕ) : Perm (Fin m) := involutiveX.toPerm

/-- The shuffle `y` as a permutation of the places. -/
def y (m : ℕ) : Perm (Fin m) := involutiveY.toPerm

theorem x_val (i : Fin m) : (x m i).val =
    if i.val % 2 = 0 then (if i.val + 1 < m then i.val + 1 else i.val) else i.val - 1 :=
  partnerX_val i

theorem y_val (i : Fin m) : (y m i).val =
    if i.val % 2 = 1 then (if i.val + 1 < m then i.val + 1 else i.val) else i.val - 1 :=
  partnerY_val i

theorem xx : x m * x m = 1 := Equiv.ext involutiveX

theorem yy : y m * y m = 1 := Equiv.ext involutiveY

/-- Both shuffles have order `2`, since `m ≥ 3`. -/
theorem order_x (hm : 3 ≤ m) : orderOf (x m) = 2 :=
  orderOf_eq_prime (by rw [sq, xx]) fun h => by
    have := congrArg (fun g : Perm (Fin m) => (g ⟨0, by omega⟩).val) h
    simp only [x_val, Perm.one_apply] at this
    split_ifs at this <;> omega

theorem order_y (hm : 3 ≤ m) : orderOf (y m) = 2 :=
  orderOf_eq_prime (by rw [sq, yy]) fun h => by
    have := congrArg (fun g : Perm (Fin m) => (g ⟨1, by omega⟩).val) h
    simp only [y_val, Perm.one_apply] at this
    split_ifs at this <;> omega

/-- The double shuffle `xy`: an even place `p ≤ m - 2` goes to `p + 2`, an odd place `p ≥ 3` to
`p - 2`, the place `1` to `2`, and the largest even place to the largest odd place. -/
theorem run (hm : 3 ≤ m) (i : Fin m) : ((x m * y m) i).val =
    if i.val % 2 = 1 then (if i.val + 2 < m then i.val + 2 else 2 * ((m - 1) / 2))
    else if i.val = 0 then 1 else i.val - 2 := by
  have := i.2
  rw [Perm.mul_apply, x_val, y_val]
  split_ifs <;> omega

/-! ### The places in a circle -/

/-- The position of a place in the row `2, 4, 6, …, 5, 3, 1`, counted from `0`. -/
def pos (i : Fin m) : ℕ := if i.val % 2 = 1 then i.val / 2 else m - 1 - i.val / 2

theorem pos_lt (i : Fin m) : pos i < m := by
  have := i.2
  unfold pos; split_ifs <;> omega

theorem pos_injective : Function.Injective (pos (m := m)) := fun i j h => Fin.ext (by
  have := i.2
  have := j.2
  unfold pos at h; split_ifs at h <;> omega)

/-- The places round a circle: the position as a residue modulo `m`. -/
def circle (i : Fin m) : ZMod m := pos i

theorem circle_bijective (hm : 3 ≤ m) : Function.Bijective (circle (m := m)) := by
  have : NeZero m := ⟨by omega⟩
  refine (Fintype.bijective_iff_injective_and_card _).2 ⟨fun i j h => pos_injective ?_, by simp⟩
  have := (ZMod.natCast_eq_natCast_iff' _ _ _).1 h
  rwa [Nat.mod_eq_of_lt (pos_lt i), Nat.mod_eq_of_lt (pos_lt j)] at this

/-- `xy` is the turn by one step. -/
theorem turn (hm : 3 ≤ m) (i : Fin m) : circle ((x m * y m) i) = circle i + 1 := by
  have r := run hm i
  have := i.2
  have : pos ((x m * y m) i) = pos i + 1 ∨ (pos ((x m * y m) i) = 0 ∧ pos i + 1 = m) := by
    unfold pos
    rw [r]
    split_ifs <;> omega
  unfold circle
  rcases this with h | ⟨h, h'⟩
  · rw [h, Nat.cast_add, Nat.cast_one]
  · rw [h, ← Nat.cast_one, ← Nat.cast_add, h', ZMod.natCast_self, Nat.cast_zero]

/-- `x` is a mirror of the polygon. -/
theorem mirror_x (i : Fin m) : circle (x m i) = -1 - circle i := by
  have r := x_val i
  have := i.2
  have : pos (x m i) + pos i + 1 = m := by
    unfold pos; rw [r]; split_ifs <;> omega
  have := congrArg (Nat.cast (R := ZMod m)) this
  rw [ZMod.natCast_self] at this
  push_cast at this
  unfold circle
  linear_combination this

/-- `y` is a mirror of the polygon. -/
theorem mirror_y (hm : 3 ≤ m) (i : Fin m) : circle (y m i) = -2 - circle i := by
  have r := y_val i
  have := i.2
  have : pos (y m i) + pos i + 2 = m ∨ pos (y m i) + pos i + 2 = m + m := by
    unfold pos; rw [r]; split_ifs <;> omega
  unfold circle
  rcases this with h | h <;>
  · have := congrArg (Nat.cast (R := ZMod m)) h
    push_cast at this
    rw [ZMod.natCast_self] at this
    linear_combination this

theorem turns (hm : 3 ≤ m) (k : ℕ) (i : Fin m) :
    circle (((x m * y m) ^ k) i) = circle i + k := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ', Perm.mul_apply, turn hm, ih]; push_cast; ring

/-- `xy` runs through all places. -/
theorem all_places (hm : 3 ≤ m) (i j : Fin m) : ∃ k : ℕ, ((x m * y m) ^ k) i = j := by
  have : NeZero m := ⟨by omega⟩
  refine ⟨(circle j - circle i).val, (circle_bijective hm).1 ?_⟩
  rw [turns hm, ZMod.natCast_zmod_val]; ring

theorem order_xy (hm : 3 ≤ m) : orderOf (x m * y m) = m := by
  apply Nat.dvd_antisymm
  · refine orderOf_dvd_of_pow_eq_one (Equiv.ext fun i => (circle_bijective hm).1 ?_)
    rw [turns hm, ZMod.natCast_self, add_zero, Perm.one_apply]
  · have := turns hm (orderOf (x m * y m)) ⟨0, by omega⟩
    rw [pow_orderOf_eq_one, Perm.one_apply, left_eq_add] at this
    exact (ZMod.natCast_eq_zero_iff _ _).1 this

/-- `xy` is one cycle, and it moves every place. -/
theorem one_cycle (hm : 3 ≤ m) : (x m * y m).IsCycle ∧ ∀ i, (x m * y m) i ≠ i := by
  have moves (i : Fin m) : (x m * y m) i ≠ i := fun h => by
    have : Fact (1 < m) := ⟨by omega⟩
    have := turn hm i
    rw [h, left_eq_add] at this
    exact one_ne_zero this
  refine ⟨⟨⟨0, by omega⟩, moves _, fun j _ => ?_⟩, moves⟩
  obtain ⟨k, hk⟩ := all_places hm ⟨0, by omega⟩ j
  exact ⟨k, by rw [zpow_natCast, hk]⟩

/-! ### The group and the orders of the cards -/

/-- The group generated by the two shuffles. -/
def K (m : ℕ) : Subgroup (Perm (Fin m)) := Subgroup.closure {x m, y m}

theorem x_mem : x m ∈ K m := Subgroup.subset_closure (by simp)

theorem y_mem : y m ∈ K m := Subgroup.subset_closure (by simp)

theorem dihedral (hm : 3 ≤ m) : ∃ e : DihedralGroup m ≃* K m,
    (e (.r 1) : Perm (Fin m)) = x m * y m ∧ (e (.sr 0) : Perm (Fin m)) = x m ∧
      (e (.sr 1) : Perm (Fin m)) = y m := by
  let x' : K m := ⟨x m, x_mem⟩
  let y' : K m := ⟨y m, y_mem⟩
  have gen : Subgroup.closure {x', y'} = ⊤ := by
    refine Eq.trans ?_ (Subgroup.closure_closure_coe_preimage (k := {x m, y m}))
    congr 1
    ext g
    exact or_congr Subtype.ext_iff Subtype.ext_iff
  have o1 : orderOf x' = 2 := (Subgroup.orderOf_mk _ _).trans (order_x hm)
  have o2 : orderOf y' = 2 := (Subgroup.orderOf_mk _ _).trans (order_y hm)
  have o3 : orderOf (x' * y') = m := (Subgroup.orderOf_mk _ _).trans (order_xy hm)
  have := two_involutions rfl o1 o2 gen
  rw [o3] at this
  obtain ⟨e, h1, h2, h3⟩ := this
  exact ⟨e, by rw [h1]; rfl, by rw [h2], by rw [h3]⟩

/-- The orders of the cards that can be reached: at the beginning the card `i` is at the place `i`,
and a shuffle puts at each place the card of its partner. -/
inductive Reached (m : ℕ) : (Fin m → Fin m) → Prop
  | start : Reached m id
  | shuffle_x {f} : Reached m f → Reached m (f ∘ x m)
  | shuffle_y {f} : Reached m f → Reached m (f ∘ y m)

theorem reached_iff (f : Fin m → Fin m) : Reached m f ↔ ∃ g ∈ K m, ⇑g = f := by
  constructor
  · intro h
    induction h with
    | start => exact ⟨1, one_mem _, rfl⟩
    | shuffle_x _ ih => obtain ⟨g, hg, rfl⟩ := ih; exact ⟨g * x m, mul_mem hg x_mem, rfl⟩
    | shuffle_y _ ih => obtain ⟨g, hg, rfl⟩ := ih; exact ⟨g * y m, mul_mem hg y_mem, rfl⟩
  · rintro ⟨g, hg, rfl⟩
    have key : (∀ f, Reached m f → Reached m (f ∘ g)) ∧
        ∀ f, Reached m f → Reached m (f ∘ ⇑g⁻¹) := by
      induction hg using Subgroup.closure_induction with
      | mem g h =>
        rcases h with rfl | rfl
        · rw [inv_eq_of_mul_eq_one_left xx]
          exact ⟨fun _ => .shuffle_x, fun _ => .shuffle_x⟩
        · rw [inv_eq_of_mul_eq_one_left yy]
          exact ⟨fun _ => .shuffle_y, fun _ => .shuffle_y⟩
      | one => simp
      | mul g h _ _ ig ih =>
        refine ⟨fun f hf => ih.1 _ (ig.1 f hf), fun f hf => ?_⟩
        rw [mul_inv_rev]
        exact ig.2 _ (ih.2 f hf)
      | inv g _ ih => exact ⟨ih.2, by rw [inv_inv]; exact ih.1⟩
    exact key.1 id .start

/-- Part (b): exactly `2m` orders are reached. -/
theorem count (hm : 3 ≤ m) : Nat.card (K m) = 2 * m ∧ {f | Reached m f}.ncard = 2 * m := by
  obtain ⟨e, -⟩ := dihedral hm
  have card : Nat.card (K m) = 2 * m := by rw [← Nat.card_congr e.toEquiv, DihedralGroup.nat_card]
  refine ⟨card, ?_⟩
  have : {f | Reached m f} = (fun g : Perm (Fin m) => (g : Fin m → Fin m)) '' (K m) := by
    ext f; exact reached_iff f
  rw [this, Set.ncard_image_of_injective _ DFunLike.coe_injective, ← card]
  rfl

/-- The orders that appear when `x` and `y` are done in turn, beginning with `x`. -/
def inTurn (m : ℕ) : ℕ → Fin m → Fin m
  | 0 => id
  | k + 1 => if k % 2 = 0 then inTurn m k ∘ x m else inTurn m k ∘ y m

/-- The numbers of the cards after `k` shuffles, written as a list. -/
def row (m k : ℕ) : List ℕ := List.ofFn fun i => (inTurn m k i).val + 1

/-- `x.grp.portrait.two-shuffles.solution`: parts (a), (b) and (c). -/
theorem two_shuffles :
    -- (a)
    ((List.range 11).map (row 5) =
        [[1,2,3,4,5], [2,1,4,3,5], [2,4,1,5,3], [4,2,5,1,3], [4,5,2,3,1], [5,4,3,2,1],
          [5,3,4,1,2], [3,5,1,4,2], [3,1,5,2,4], [1,3,2,5,4], [1,2,3,4,5]] ∧
      ((List.range 10).map (row 5)).Nodup) ∧
    -- (c) for `m = 5`: the pentagon with the corners `2, 4, 5, 3, 1`
    ([1, 3, 4, 2, 0] : List (Fin 5)).map circle = [0, 1, 2, 3, 4] ∧
    ∀ m, 3 ≤ m →
      -- (b)
      ({f | Reached m f}.ncard = 2 * m ∧ Nat.card (K m) = 2 * m ∧
        orderOf (x m) = 2 ∧ orderOf (y m) = 2 ∧ orderOf (x m * y m) = m ∧
        (x m * y m).IsCycle ∧ ∀ i, (x m * y m) i ≠ i) ∧
      -- (c)
      (Function.Bijective (circle (m := m)) ∧
        (∀ i, circle ((x m * y m) i) = circle i + 1) ∧
        (∀ i, circle (x m i) = -1 - circle i) ∧ (∀ i, circle (y m i) = -2 - circle i) ∧
        x m * (x m * y m) * x m = (x m * y m)⁻¹ ∧ y m * (x m * y m) * y m = (x m * y m)⁻¹ ∧
        (∃ e : DihedralGroup m ≃* K m, (e (.r 1) : Perm (Fin m)) = x m * y m ∧
          (e (.sr 0) : Perm (Fin m)) = x m ∧ (e (.sr 1) : Perm (Fin m)) = y m)) := by
  refine ⟨⟨by decide, by decide⟩, by decide, fun m hm => ⟨⟨(count hm).2, (count hm).1, order_x hm, order_y hm,
    order_xy hm, one_cycle hm⟩, ⟨circle_bijective hm, turn hm, mirror_x, mirror_y hm, ?_, ?_,
    dihedral hm⟩⟩⟩
  · rw [mul_inv_rev, inv_eq_of_mul_eq_one_left xx, inv_eq_of_mul_eq_one_left yy, ← mul_assoc, xx,
      one_mul]
  · rw [mul_inv_rev, inv_eq_of_mul_eq_one_left xx, inv_eq_of_mul_eq_one_left yy, mul_assoc,
      mul_assoc, yy, mul_one]

end Arche.Lessons.Next.N11Portraits.TwoShuffles
