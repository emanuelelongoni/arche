import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.GroupAction.Quotient
import Mathlib.GroupTheory.Index
import Mathlib.GroupTheory.Perm.Cycle.Basic
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.GroupTheory.SpecificGroups.Dihedral
import Mathlib.Tactic

/-! # Counting bracelets

The beads are the residues modulo `n`. A group acts on the beads through a homomorphism to their
permutations, and moves a colouring `f` to `f ∘ g⁻¹`. -/

namespace Arche.Lessons.Catalogue.Actions.BraceletCount

open Finset

/-! ### Colourings up to symmetry -/

section Colourings

variable {G X K : Type*} [Group G]

/-- The action on the colourings of `X`: the colour of a bead moves with the bead. -/
@[reducible] def colourAction (φ : G →* Equiv.Perm X) (K : Type*) : MulAction G (X → K) where
  smul g f := fun x => f (φ g⁻¹ x)
  one_smul f := by
    funext x
    change f (φ 1⁻¹ x) = f x
    simp
  mul_smul g h f := by
    funext x
    change f (φ (g * h)⁻¹ x) = f (φ h⁻¹ (φ g⁻¹ x))
    rw [mul_inv_rev, map_mul, Equiv.Perm.mul_apply]

/-- The number of colourings of `X` with colours from `K`, up to the symmetries in `G`. -/
noncomputable def kinds (φ : G →* Equiv.Perm X) (K : Type*) : ℕ :=
  Nat.card (@MulAction.orbitRel.Quotient G (X → K) _ (colourAction φ K))

/-- The number of cycles of a permutation, fixed points included. -/
noncomputable def cycles (σ : Equiv.Perm X) : ℕ := Nat.card (Quotient (Equiv.Perm.SameCycle.setoid σ))

/-- A colouring that `σ` does not change is constant on the cycles of `σ`. -/
lemma constant_on_cycles {σ : Equiv.Perm X} {f : X → K} (h : ∀ x, f (σ x) = f x) {x y : X}
    (s : σ.SameCycle x y) : f x = f y := by
  let S : Subgroup (Equiv.Perm X) :=
    { carrier := {τ | ∀ x, f (τ x) = f x}
      one_mem' := fun _ => rfl
      mul_mem' := fun {a b} ha hb x => (ha (b x)).trans (hb x)
      inv_mem' := fun {a} ha x => by
        have := ha (a⁻¹ x)
        rw [← Equiv.Perm.mul_apply, mul_inv_cancel] at this
        exact this.symm }
  obtain ⟨i, rfl⟩ := s
  exact ((S.zpow_mem (show σ ∈ S from h) i) x).symm

/-- The colourings fixed by `g` are the colourings of the set of cycles of `g`. -/
def fixedColourings (φ : G →* Equiv.Perm X) (g : G) :
    {f : X → K // ∀ x, f (φ g⁻¹ x) = f x} ≃
      (Quotient (Equiv.Perm.SameCycle.setoid (φ g)) → K) where
  toFun f := Quotient.lift f.1 fun x y s => constant_on_cycles (σ := φ g) (fun x => by
    have := f.2 (φ g x)
    rwa [← Equiv.Perm.mul_apply, ← map_mul, inv_mul_cancel, map_one, Equiv.Perm.one_apply,
      eq_comm] at this) s
  invFun q := ⟨fun x => q (Quotient.mk _ x), fun x => congrArg q (Quotient.sound
    (show (φ g).SameCycle (φ g⁻¹ x) x from ⟨1, by
      rw [zpow_one, ← Equiv.Perm.mul_apply, ← map_mul, mul_inv_cancel, map_one,
        Equiv.Perm.one_apply]⟩))⟩
  left_inv _ := rfl
  right_inv q := funext fun c => by
    induction c using Quotient.inductionOn with
    | _ x => rfl

/-- The counting theorem for colourings, by Burnside's lemma. -/
lemma sum_cycles [Fintype G] [Finite X] [Finite K] (φ : G →* Equiv.Perm X) :
    ∑ g : G, Nat.card K ^ cycles (φ g) = kinds φ K * Fintype.card G := by
  classical
  let _ := colourAction φ K
  have := Fintype.ofFinite (X → K)
  have := Fintype.ofFinite (MulAction.orbitRel.Quotient G (X → K))
  have : ∀ g : G, Fintype (MulAction.fixedBy (X → K) g) := fun g => Fintype.ofFinite _
  have B := MulAction.sum_card_fixedBy_eq_card_orbits_mul_card_group G (X → K)
  rw [← Nat.card_eq_fintype_card (α := MulAction.orbitRel.Quotient G (X → K))] at B
  refine Eq.trans (Finset.sum_congr rfl fun g _ => ?_) B
  rw [← Nat.card_eq_fintype_card, cycles, ← Nat.card_fun]
  refine Nat.card_congr ((fixedColourings φ g).symm.trans (Equiv.subtypeEquivRight fun f => ?_))
  exact ⟨fun h => funext h, fun h => congrFun h⟩

/-- An involution with `f` fixed points on `n` points has `(n + f) / 2` cycles, because each cycle has
one point, which is fixed, or two points, which are not. -/
lemma cycles_involution [Fintype X] [DecidableEq X] (σ : Equiv.Perm X) (h : ∀ x, σ (σ x) = x) :
    2 * cycles σ = Fintype.card X + #{x : X | σ x = x} := by
  classical
  have sq : σ ^ (2 : ℤ) = 1 := by
    ext x
    rw [zpow_ofNat, pow_two, Equiv.Perm.mul_apply, h, Equiv.Perm.one_apply]
  have same : ∀ x y, σ.SameCycle x y ↔ y = x ∨ y = σ x := by
    intro x y
    constructor
    · rintro ⟨i, rfl⟩
      obtain ⟨k, rfl | rfl⟩ := Int.even_or_odd' i
      · left; rw [zpow_mul, sq, one_zpow, Equiv.Perm.one_apply]
      · right; rw [zpow_add, zpow_mul, sq, one_zpow, one_mul, zpow_one]
    · rintro (rfl | rfl)
      · exact Equiv.Perm.SameCycle.refl σ y
      · exact ⟨1, by rw [zpow_one]⟩
  let _ : Setoid X := Equiv.Perm.SameCycle.setoid σ
  have : Fintype (Quotient (Equiv.Perm.SameCycle.setoid σ)) := Fintype.ofFinite _
  let π : X → Quotient (Equiv.Perm.SameCycle.setoid σ) := Quotient.mk _
  have a : Fintype.card X = ∑ q, #{x : X | π x = q} :=
    card_eq_sum_card_fiberwise (f := π) (s := univ) (t := univ) fun _ _ => mem_coe.mpr (mem_univ _)
  have b : #{x : X | σ x = x} = ∑ q, #{x ∈ ({x : X | σ x = x} : Finset X) | π x = q} :=
    card_eq_sum_card_fiberwise (f := π) (t := univ) fun _ _ => mem_coe.mpr (mem_univ _)
  rw [a, b, ← sum_add_distrib, sum_const_nat (m := 2), card_univ, cycles, Nat.card_eq_fintype_card,
    mul_comm]
  intro q _
  induction q using Quotient.inductionOn with
  | _ x =>
  have mem : ∀ y, π y = Quotient.mk _ x ↔ y = x ∨ y = σ x := fun y => by
    rw [← same]
    exact ⟨fun e => (Quotient.exact e : σ.SameCycle y x).symm, fun e => Quotient.sound e.symm⟩
  have one : ({y : X | π y = Quotient.mk _ x} : Finset X) = {x, σ x} := by
    ext y; simp [mem]
  have two : ({y ∈ ({x : X | σ x = x} : Finset X) | π y = Quotient.mk _ x} : Finset X) =
      if σ x = x then {x} else ∅ := by
    ext y
    split_ifs with e
    · simp only [mem_filter, mem_univ, true_and, mem, mem_singleton, e, or_self]
      exact ⟨fun h => h.2, fun h => ⟨by rw [h, e], h⟩⟩
    · simp only [mem_filter, mem_univ, true_and, mem, notMem_empty, iff_false, not_and]
      rintro hy (rfl | rfl)
      · exact e hy
      · exact e (by rw [h] at hy; exact hy.symm)
  rw [one, two]
  by_cases e : σ x = x
  · simp [e]
  · rw [ite_eq_right e, card_pair (Ne.symm e), card_empty]

end Colourings

/-! ### The rotations and the reflections -/

/-- The rotations: `j` sends bead `i` to `i + j`. This is the cyclic group of order `n`. -/
def rotations (n : ℕ) : Multiplicative (ZMod n) →* Equiv.Perm (ZMod n) where
  toFun j := Equiv.addRight j.toAdd
  map_one' := by ext x; simp
  map_mul' a b := by ext x; simp [add_comm, add_left_comm]

/-- The dihedral group on the beads: `r j` sends bead `i` to `i + j`, and `sr a` sends it to `-a - i`. -/
def dihedral (n : ℕ) : DihedralGroup n →* Equiv.Perm (ZMod n) where
  toFun
    | .r j => Equiv.addRight j
    | .sr a => Equiv.subLeft (-a)
  map_one' := by
    change Equiv.addRight (0 : ZMod n) = 1
    ext x; simp
  map_mul' g h := by
    rcases g with i | i <;> rcases h with j | j <;> ext x <;>
      simp only [DihedralGroup.r_mul_r, DihedralGroup.r_mul_sr, DihedralGroup.sr_mul_r,
        DihedralGroup.sr_mul_sr, Equiv.Perm.mul_apply, Equiv.coe_addRight, Equiv.subLeft_apply] <;>
      ring_nf

/-- The number of necklaces, as a formula. -/
noncomputable def N (n k : ℕ) : ℚ :=
  1 / n * ∑ d ∈ n.divisors, (Nat.totient d : ℚ) * (k : ℚ) ^ (n / d)

/-- The rotation by `j` has `n / d` cycles, where `d` is the order of `j`. -/
lemma cycles_rotation (n : ℕ) [NeZero n] (j : ZMod n) :
    cycles (Equiv.addRight j) = n / addOrderOf j := by
  have pow : ∀ (m : ℤ) (x : ZMod n), (Equiv.addRight j ^ m : Equiv.Perm (ZMod n)) x = x + m • j := by
    intro m x
    have := map_zpow (rotations n) (Multiplicative.ofAdd j) m
    change rotations n (Multiplicative.ofAdd j ^ m) = (Equiv.addRight j : Equiv.Perm (ZMod n)) ^ m
      at this
    rw [← this]
    rfl
  have e : cycles (Equiv.addRight j) = (AddSubgroup.zmultiples j).index := by
    rw [AddSubgroup.index_eq_card]
    refine Nat.card_congr (Quotient.congr (Equiv.refl _) fun x y => ?_)
    change (Equiv.addRight j).SameCycle x y ↔ QuotientAddGroup.leftRel _ x y
    rw [QuotientAddGroup.leftRel_apply, AddSubgroup.mem_zmultiples_iff]
    refine exists_congr fun m => ?_
    rw [pow]
    exact ⟨fun h => by rw [← h]; abel, fun h => by rw [h]; abel⟩
  have mul := (AddSubgroup.zmultiples j).card_mul_index
  rw [Nat.card_zmultiples, Nat.card_zmod] at mul
  rw [e]
  exact (Nat.div_eq_of_eq_mul_right (addOrderOf_pos j) mul.symm).symm

/-- The rotations contribute `n N(n, k)`. -/
lemma sum_rotations (n k : ℕ) [NeZero n] :
    ((∑ j : ZMod n, k ^ cycles (Equiv.addRight j) : ℕ) : ℚ) = n * N n k := by
  have hn : (n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  have maps : ∀ j ∈ (univ : Finset (ZMod n)), addOrderOf j ∈ n.divisors := fun j _ => by
    refine Nat.mem_divisors.mpr ⟨?_, NeZero.ne n⟩
    have := addOrderOf_dvd_natCard j
    rwa [Nat.card_zmod] at this
  have : ∑ j : ZMod n, k ^ cycles (Equiv.addRight j) =
      ∑ d ∈ n.divisors, Nat.totient d * k ^ (n / d) := by
    rw [← sum_fiberwise_of_maps_to maps]
    refine sum_congr rfl fun d hd => ?_
    rw [← IsAddCyclic.card_addOrderOf_eq_totient (α := ZMod n)
      (by rw [ZMod.card]; exact Nat.dvd_of_mem_divisors hd)]
    refine sum_const_nat fun j hj => ?_
    rw [cycles_rotation, (mem_filter.mp hj).2]
  rw [this, N, ← mul_assoc, mul_one_div_cancel hn, one_mul]
  push_cast
  rfl

/-- The necklace count. -/
lemma necklaces (n : ℕ) [NeZero n] (K : Type*) [Finite K] :
    (kinds (rotations n) K : ℚ) = N n (Nat.card K) := by
  have hn : (n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  have B := sum_cycles (K := K) (rotations n)
  rw [Fintype.card_multiplicative, ZMod.card] at B
  have S := sum_rotations n (Nat.card K)
  have e : ∑ j : ZMod n, Nat.card K ^ cycles (Equiv.addRight j) = kinds (rotations n) K * n :=
    (Fintype.sum_equiv Multiplicative.ofAdd _ _ fun _ => rfl).trans B
  rw [e, Nat.cast_mul, mul_comm] at S
  exact mul_left_cancel₀ hn S

/-- A reflection with `f` fixed beads has `(n + f) / 2` cycles. -/
lemma cycles_reflection (n : ℕ) [NeZero n] (a : ZMod n) :
    2 * cycles (Equiv.subLeft a) = n + #{i : ZMod n | a - i = i} := by
  have := cycles_involution (Equiv.subLeft a) fun x => by simp
  rwa [ZMod.card] at this

/-- For `n` odd every reflection fixes exactly one bead. -/
lemma fixed_odd (m : ℕ) (a : ZMod (2 * m + 1)) :
    #{i : ZMod (2 * m + 1) | a - i = i} = 1 := by
  have z : (2 : ZMod (2 * m + 1)) * m + 1 = 0 := by exact_mod_cast ZMod.natCast_self (2 * m + 1)
  refine card_eq_one.mpr ⟨(m + 1) * a, ?_⟩
  ext i
  simp only [mem_filter, mem_univ, true_and, mem_singleton]
  constructor
  · intro h
    have h : a = 2 * i := by linear_combination h
    rw [h]
    linear_combination (-i) * z
  · rintro rfl
    linear_combination (-a) * z

/-- For `n = 2m` the reflection `i ↦ 2b - i` fixes exactly the two beads `b` and `b + m`. -/
lemma fixed_even (m : ℕ) [NeZero (2 * m)] (b : ℕ) :
    #{i : ZMod (2 * m) | ((2 * b : ℕ) : ZMod (2 * m)) - i = i} = 2 := by
  have hm : 0 < m := Nat.pos_of_ne_zero fun h => NeZero.ne (2 * m) (by rw [h, mul_zero])
  have z : (2 : ZMod (2 * m)) * m = 0 := by exact_mod_cast ZMod.natCast_self (2 * m)
  have mz : (m : ZMod (2 * m)) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff]
    exact fun h => absurd (Nat.le_of_dvd hm h) (by omega)
  refine card_eq_two.mpr ⟨b, b + m, fun h => mz (by simpa using h), ?_⟩
  ext i
  simp only [mem_filter, mem_univ, true_and, mem_insert, mem_singleton]
  constructor
  · intro h
    have t : ((2 * (i - b).val : ℕ) : ZMod (2 * m)) = 0 := by
      push_cast at h ⊢
      rw [ZMod.natCast_zmod_val]
      linear_combination -h
    rw [ZMod.natCast_eq_zero_iff] at t
    obtain ⟨c, hc⟩ := Nat.dvd_of_mul_dvd_mul_left two_pos t
    have lt := ZMod.val_lt (i - (b : ZMod (2 * m)))
    have c2 : c < 2 := by
      by_contra hh
      have : m * 2 ≤ m * c := Nat.mul_le_mul_left m (by omega)
      omega
    have back := ZMod.natCast_zmod_val (i - (b : ZMod (2 * m)))
    rw [hc] at back
    interval_cases c
    · left; push_cast at back; linear_combination -back
    · right; push_cast at back; linear_combination -back
  · rintro (rfl | rfl)
    · push_cast; ring
    · push_cast; linear_combination -z

/-- For `n = 2m` the reflection `i ↦ 2b + 1 - i` fixes no bead. -/
lemma fixed_even_odd (m : ℕ) [NeZero (2 * m)] (b : ℕ) :
    #{i : ZMod (2 * m) | ((2 * b + 1 : ℕ) : ZMod (2 * m)) - i = i} = 0 := by
  refine card_eq_zero.mpr (filter_eq_empty_iff.mpr fun i _ h => ?_)
  have t : ((2 * b + 1 : ℕ) : ZMod (2 * m)) = ((2 * i.val : ℕ) : ZMod (2 * m)) := by
    rw [Nat.cast_mul, ZMod.natCast_zmod_val]
    push_cast at h ⊢
    linear_combination h
  rw [ZMod.natCast_eq_natCast_iff] at t
  have := t.of_dvd (Dvd.intro m rfl)
  unfold Nat.ModEq at this
  omega

lemma sum_residues (n : ℕ) [NeZero n] (g : ZMod n → ℕ) :
    ∑ a : ZMod n, g a = ∑ i ∈ range n, g (i : ZMod n) := by
  symm
  refine sum_bij (fun i _ => (i : ZMod n)) (fun _ _ => mem_univ _) ?_ ?_ fun _ _ => rfl
  · intro a ha b hb h
    rwa [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt (mem_range.1 ha),
      Nat.mod_eq_of_lt (mem_range.1 hb)] at h
  · intro a _
    exact ⟨a.val, mem_range.2 (ZMod.val_lt _), ZMod.natCast_zmod_val a⟩

lemma sum_evens_odds (g : ℕ → ℕ) (m : ℕ) :
    ∑ i ∈ range (2 * m), g i = ∑ i ∈ range m, (g (2 * i) + g (2 * i + 1)) := by
  induction m with
  | zero => rfl
  | succ m ih => rw [sum_range_succ, ← ih, show 2 * (m + 1) = 2 * m + 1 + 1 by ring,
      sum_range_succ, sum_range_succ, add_assoc]

/-- The contribution of the reflections for `n` odd. -/
lemma sum_reflections_odd (m k : ℕ) :
    ∑ a : ZMod (2 * m + 1), k ^ cycles (Equiv.subLeft a) = (2 * m + 1) * k ^ (m + 1) := by
  rw [sum_const_nat (m := k ^ (m + 1)), card_univ, ZMod.card]
  intro a _
  have := cycles_reflection (2 * m + 1) a
  rw [fixed_odd] at this
  rw [show cycles (Equiv.subLeft a) = m + 1 by omega]

/-- The contribution of the reflections for `n` even. -/
lemma sum_reflections_even (m k : ℕ) [NeZero (2 * m)] :
    ∑ a : ZMod (2 * m), k ^ cycles (Equiv.subLeft a) = m * (k ^ (m + 1) + k ^ m) := by
  rw [sum_residues, sum_evens_odds (fun i => k ^ cycles (Equiv.subLeft (i : ZMod (2 * m)))),
    sum_const_nat (m := k ^ (m + 1) + k ^ m), card_range]
  intro b _
  have e := cycles_reflection (2 * m) ((2 * b : ℕ) : ZMod (2 * m))
  have o := cycles_reflection (2 * m) ((2 * b + 1 : ℕ) : ZMod (2 * m))
  rw [fixed_even] at e
  rw [fixed_even_odd] at o
  rw [show cycles (Equiv.subLeft ((2 * b : ℕ) : ZMod (2 * m))) = m + 1 by omega,
    show cycles (Equiv.subLeft ((2 * b + 1 : ℕ) : ZMod (2 * m))) = m by omega]

/-- The elements of the dihedral group: `n` rotations and `n` reflections. -/
def elements (n : ℕ) : ZMod n ⊕ ZMod n ≃ DihedralGroup n where
  toFun := Sum.elim .r .sr
  invFun
    | .r j => .inl j
    | .sr j => .inr j
  left_inv := by rintro (_ | _) <;> rfl
  right_inv := by rintro (_ | _) <;> rfl

/-- The sum of the counting theorem for the dihedral group, `2n B = n N + (reflections)`. -/
lemma sum_dihedral (n : ℕ) [NeZero n] (K : Type*) [Finite K] :
    2 * (n : ℚ) * kinds (dihedral n) K = n * N n (Nat.card K) +
      ((∑ a : ZMod n, Nat.card K ^ cycles (Equiv.subLeft a) : ℕ) : ℚ) := by
  have B := sum_cycles (K := K) (dihedral n)
  rw [← (elements n).sum_comp, Fintype.sum_sum_type, DihedralGroup.card] at B
  have neg : ∑ a : ZMod n, Nat.card K ^ cycles (dihedral n (elements n (.inr a))) =
      ∑ a : ZMod n, Nat.card K ^ cycles (Equiv.subLeft a) :=
    Fintype.sum_equiv (Equiv.neg (ZMod n)) _ _ fun _ => rfl
  rw [neg] at B
  rw [← sum_rotations, ← Nat.cast_add]
  have B' : ∑ j : ZMod n, Nat.card K ^ cycles (Equiv.addRight j) +
      ∑ a : ZMod n, Nat.card K ^ cycles (Equiv.subLeft a) = kinds (dihedral n) K * (2 * n) := B
  rw [B']
  push_cast
  ring

/-- For at least three beads the `2n` rotations and reflections are different permutations. -/
lemma dihedral_injective {n : ℕ} (hn : 3 ≤ n) : Function.Injective (dihedral n) := by
  have two : (2 : ZMod n) ≠ 0 := fun h => by
    have : ((2 : ℕ) : ZMod n) = 0 := by exact_mod_cast h
    rw [ZMod.natCast_eq_zero_iff] at this
    exact absurd (Nat.le_of_dvd two_pos this) (by omega)
  have rr : ∀ i x : ZMod n, dihedral n (.r i) x = x + i := fun _ _ => rfl
  have ss : ∀ i x : ZMod n, dihedral n (.sr i) x = -i - x := fun _ _ => rfl
  rintro (i | i) (j | j) h
  · have := Equiv.ext_iff.mp h 0
    rw [rr, rr, zero_add, zero_add] at this
    rw [this]
  · have a := Equiv.ext_iff.mp h 0
    have b := Equiv.ext_iff.mp h 1
    rw [rr, ss] at a b
    exact absurd (by linear_combination b - a) two
  · have a := Equiv.ext_iff.mp h 0
    have b := Equiv.ext_iff.mp h 1
    rw [rr, ss] at a b
    exact absurd (by linear_combination a - b) two
  · have := Equiv.ext_iff.mp h 0
    rw [ss, ss, sub_zero, sub_zero, neg_inj] at this
    rw [this]

/-- The bracelet formula, for every number `n ≥ 1` of beads. -/
lemma formula (n : ℕ) [NeZero n] (K : Type*) [Finite K] :
    (Odd n → (kinds (dihedral n) K : ℚ) =
      1 / 2 * N n (Nat.card K) + 1 / 2 * (Nat.card K : ℚ) ^ ((n + 1) / 2)) ∧
    (Even n → (kinds (dihedral n) K : ℚ) =
      1 / 2 * N n (Nat.card K) +
        1 / 4 * ((Nat.card K : ℚ) ^ (n / 2) + (Nat.card K : ℚ) ^ (n / 2 + 1))) := by
  have hn : (n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  have S := sum_dihedral n K
  constructor
  · rintro ⟨m, rfl⟩
    rw [sum_reflections_odd] at S
    rw [show (2 * m + 1 + 1) / 2 = m + 1 by omega]
    refine mul_left_cancel₀ (mul_ne_zero two_ne_zero hn) (S.trans ?_)
    push_cast
    ring
  · rintro ⟨m, hm⟩
    obtain rfl : n = 2 * m := by omega
    rw [sum_reflections_even] at S
    rw [show 2 * m / 2 = m by omega]
    refine mul_left_cancel₀ (mul_ne_zero two_ne_zero hn) (S.trans ?_)
    push_cast
    ring

lemma N_one (k : ℕ) : N 1 k = k := by simp [N]

lemma N_two (k : ℕ) : N 2 k = 1 / 2 * ((k : ℚ) ^ 2 + k) := by
  rw [N, show Nat.divisors 2 = {1, 2} by decide, sum_pair (by decide)]
  norm_num

/-- Atom: `grp.actions.bracelet-count.proof-add-the-reflections-by-parity`. The first part says what
the action on the beads is, the second that `N` counts necklaces, the third is the theorem, and the
last is the remark on one and two beads. -/
theorem bracelet_count :
    (∀ n : ℕ, 3 ≤ n → Nat.card (DihedralGroup n) = 2 * n ∧
      (∀ j i : ZMod n, dihedral n (.r j) i = i + j) ∧
      (∀ a i : ZMod n, dihedral n (.sr (-a)) i = a - i) ∧ Function.Injective (dihedral n)) ∧
    (∀ (n : ℕ) [NeZero n] (K : Type*) [Finite K],
      (kinds (rotations n) K : ℚ) = N n (Nat.card K)) ∧
    (∀ (n : ℕ) (K : Type*) [Finite K], 3 ≤ n →
      (Odd n → (kinds (dihedral n) K : ℚ) =
        1 / 2 * N n (Nat.card K) + 1 / 2 * (Nat.card K : ℚ) ^ ((n + 1) / 2)) ∧
      (Even n → (kinds (dihedral n) K : ℚ) =
        1 / 2 * N n (Nat.card K) +
          1 / 4 * ((Nat.card K : ℚ) ^ (n / 2) + (Nat.card K : ℚ) ^ (n / 2 + 1)))) ∧
    (∀ n : ℕ, n = 1 ∨ n = 2 → (∀ a : ZMod n, ∃ j : ZMod n, ∀ i, a - i = i + j) ∧
      ∀ (K : Type*) [Finite K], (kinds (dihedral n) K : ℚ) = N n (Nat.card K)) ∧
    (∀ k : ℕ, N 1 k = k ∧ 1 / 2 * N 1 k + 1 / 2 * (k : ℚ) ^ 1 = N 1 k ∧
      N 2 k = 1 / 2 * ((k : ℚ) ^ 2 + k) ∧
      1 / 2 * N 2 k + 1 / 4 * ((k : ℚ) ^ 1 + (k : ℚ) ^ 2) = N 2 k) := by
  refine ⟨fun n hn => ⟨DihedralGroup.nat_card, fun _ _ => rfl, fun a i => ?_,
    dihedral_injective hn⟩, fun n _ K _ => necklaces n K, fun n K _ hn => ?_, ?_, fun k => ?_⟩
  · change - -a - i = a - i
    rw [neg_neg]
  · have : NeZero n := ⟨by omega⟩
    exact formula n K
  · rintro n (rfl | rfl)
    · refine ⟨by decide, fun K _ => ?_⟩
      rw [(formula 1 K).1 (by decide), N_one]
      norm_num
      ring
    · refine ⟨by decide, fun K _ => ?_⟩
      rw [(formula 2 K).2 (by decide), N_two]
      norm_num
      ring
  · refine ⟨N_one k, ?_, N_two k, ?_⟩
    · rw [N_one]; ring
    · rw [N_two]; ring

end Arche.Lessons.Catalogue.Actions.BraceletCount
