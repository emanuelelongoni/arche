import Mathlib.Basic.Real.Basic
import Mathlib.Data.ZMod.QuotientGroup
import Mathlib.GroupTheory.GroupAction.Quotient
import Mathlib.GroupTheory.Perm.Cycle.Concrete
import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.Tactic

set_option autoImplicit false

namespace Arche.Drills.Items.Colourings

/-!
Certificates for the drills of `library/drills/dev.grp.actions.orbit-counting.colourings.yaml`.

A colouring of `X` with colours in `C` is a map `X → C`. A symmetry takes the colours with it: the new
colour of `g • x` is the old colour of `x`. The beads of a ring with `n` beads are the elements of
`ZMod n`, and the turn by `j` places sends bead `i` to bead `j + i`.
-/

open MulAction Equiv.Perm

section General

variable {G X C : Type*} [Group G] [MulAction G X]

/-- The symmetry `g` leaves the colouring `c` unchanged. -/
def Kept (g : G) (c : X → C) : Prop := ∀ x, c (g • x) = c x

instance [Fintype X] [DecidableEq C] (g : G) (c : X → C) : Decidable (Kept g c) :=
  inferInstanceAs (Decidable (∀ x, c (g • x) = c x))

/-- The number of cycles of `g` on the points. A point that does not move is a cycle by itself. -/
noncomputable def cycles (X : Type*) [MulAction G X] (g : G) : ℕ :=
  Nat.card (Quotient (SameCycle.setoid (toPerm g : Equiv.Perm X)))

variable (G) in
/-- Two colourings are the same up to symmetry: some `g` carries the first to the second. -/
def Same (c c' : X → C) : Prop := ∃ g : G, ∀ x, c' (g • x) = c x

variable (G) in
/-- Being the same up to symmetry, among the colourings with the property `P`. -/
def kindSetoid (P : (X → C) → Prop) : Setoid {c // P c} where
  r c c' := Same G c.1 c'.1
  iseqv := {
    refl := fun _ => ⟨1, fun x => by rw [one_smul]⟩
    symm := by
      rintro c c' ⟨g, h⟩
      exact ⟨g⁻¹, fun x => by rw [← h, smul_inv_smul]⟩
    trans := by
      rintro a b c ⟨g, h⟩ ⟨g', h'⟩
      exact ⟨g' * g, fun x => by rw [mul_smul, h', h]⟩ }

variable (G) in
/-- The number of colourings with the property `P`, up to symmetry. -/
noncomputable def kinds (P : (X → C) → Prop) : ℕ := Nat.card (Quotient (kindSetoid G P))

/-- The colourings that `g` leaves unchanged are the ways to give each cycle of `g` a colour. -/
def keptEquiv (g : G) : (Quotient (SameCycle.setoid (toPerm g : Equiv.Perm X)) → C) ≃
    {c : X → C // Kept g c} where
  toFun f := ⟨fun x => f (Quotient.mk _ x), fun x =>
    congrArg f (Quotient.sound (sameCycle_apply_left.2 (SameCycle.refl (toPerm g) x)))⟩
  invFun c := Quotient.lift c.1 fun a b ⟨i, h⟩ => by
    have back (x : X) : c.1 (g⁻¹ • x) = c.1 x := by rw [← c.2, smul_inv_smul]
    have all (i : ℤ) : ∀ x, c.1 (g ^ i • x) = c.1 x := by
      induction i with
      | zero => intro x; rw [zpow_zero, one_smul]
      | succ i ih => intro x; rw [zpow_add_one, mul_smul, ih, c.2]
      | pred i ih => intro x; rw [zpow_sub_one, mul_smul, ih, back]
    rw [← h, ← toPermHom_apply, ← map_zpow, toPermHom_apply, toPerm_apply, all]
  left_inv _ := funext fun q => Quotient.inductionOn q fun _ => rfl
  right_inv _ := rfl

/-- An element leaves one colouring unchanged for each choice of a colour for each of its cycles. -/
theorem card_kept [Finite X] (g : G) :
    Nat.card {c : X → C // Kept g c} = Nat.card C ^ cycles X g := by
  rw [cycles, ← Nat.card_fun]
  exact (Nat.card_congr (keptEquiv g)).symm

/-- The orbit-counting theorem for the colourings with a property that symmetries respect. -/
theorem orbit_count [Fintype G] [Finite X] [Finite C] (P : (X → C) → Prop)
    (inv : ∀ (g : G) (c : X → C), P c → P fun x => c (g • x)) :
    Fintype.card G * kinds G P = ∑ g : G, Nat.card {c : X → C // P c ∧ Kept g c} := by
  classical
  let act : MulAction G {c : X → C // P c} := {
    smul := fun g c => ⟨fun x => c.1 (g⁻¹ • x), inv _ _ c.2⟩
    one_smul := fun c => Subtype.ext (funext fun x => by
      change c.1 ((1 : G)⁻¹ • x) = c.1 x
      rw [inv_one, one_smul])
    mul_smul := fun g h c => Subtype.ext (funext fun x => by
      change c.1 ((g * h)⁻¹ • x) = c.1 (h⁻¹ • g⁻¹ • x)
      rw [mul_inv_rev, mul_smul]) }
  have value (g : G) (c : {c : X → C // P c}) (x : X) : (g • c).1 x = c.1 (g⁻¹ • x) := rfl
  have move (g : G) (c c' : {c : X → C // P c}) : g • c = c' ↔ ∀ x, c'.1 (g • x) = c.1 x := by
    constructor
    · rintro rfl x
      rw [value, inv_smul_smul]
    · intro h
      exact Subtype.ext (funext fun x => by rw [value, ← h, smul_inv_smul])
  have := Fintype.ofFinite {c : X → C // P c}
  have := Fintype.ofFinite (Quotient (orbitRel G {c : X → C // P c}))
  have B := sum_card_fixedBy_eq_card_orbits_mul_card_group G {c : X → C // P c}
  have rel : kindSetoid G P = orbitRel G {c : X → C // P c} := by
    ext c c'
    refine Iff.trans ?_ (Setoid.comm' _)
    exact exists_congr fun g => (move g c c').symm
  rw [kinds, rel, Nat.card_eq_fintype_card, mul_comm, ← B]
  refine Finset.sum_congr rfl fun g _ => ?_
  rw [← Nat.card_eq_fintype_card]
  exact Nat.card_congr ((Equiv.subtypeEquivRight fun c => move g c c).trans
    (Equiv.subtypeSubtypeEquivSubtypeInter P (Kept g)))

/-- The number of all colourings up to symmetry, from the cycles. -/
theorem colouring_count [Fintype G] [Finite X] [Finite C] :
    Fintype.card G * kinds G (fun _ : X → C => True) = ∑ g : G, Nat.card C ^ cycles X g := by
  rw [orbit_count _ fun _ _ _ => trivial]
  refine Finset.sum_congr rfl fun g _ => ?_
  rw [← card_kept]
  exact Nat.card_congr (Equiv.subtypeEquivRight fun c => iff_of_eq (true_and _))

/-- One may divide by the number of symmetries exactly when only the identity leaves any of the
colourings in question unchanged. -/
theorem divide_iff [Fintype G] [Finite X] [Finite C] (P : (X → C) → Prop)
    (inv : ∀ (g : G) (c : X → C), P c → P fun x => c (g • x)) :
    (kinds G P : ℚ) = Nat.card {c // P c} / Fintype.card G ↔
      ∀ g : G, g ≠ 1 → ∀ c, P c → ¬ Kept g c := by
  classical
  have B := orbit_count P inv
  have one : Nat.card {c : X → C // P c ∧ Kept (1 : G) c} = Nat.card {c // P c} :=
    Nat.card_congr (Equiv.subtypeEquivRight fun c =>
      and_iff_left fun x => by rw [one_smul])
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (1 : G)), one] at B
  have pos : (Fintype.card G : ℚ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  rw [eq_div_iff pos, mul_comm, ← Nat.cast_mul, Nat.cast_inj, B, Nat.add_eq_left,
    Finset.sum_eq_zero_iff]
  refine forall_congr' fun g => ?_
  rw [Finset.mem_erase, and_iff_left (Finset.mem_univ g)]
  refine imp_congr_right fun _ => ?_
  rw [Finite.card_eq_zero_iff, isEmpty_subtype]
  exact forall_congr' fun c => not_and

/-- The number of cycles, read off from the colourings with two colours that stay. -/
theorem cycles_eq [Fintype X] [DecidableEq X] (g : G) (m : ℕ)
    (h : Fintype.card {c : X → Bool // Kept g c} = 2 ^ m) : cycles X g = m := by
  have k := card_kept (C := Bool) (X := X) g
  rw [Nat.card_eq_fintype_card, h, Nat.card_eq_fintype_card, Fintype.card_bool] at k
  exact (Nat.pow_right_injective le_rfl k).symm

end General

/-! ### Permutations -/

/-- Drill `unchanged-by-a-permutation`. The points `1, …, 7` are `0, …, 6` here, and `C` is any set of
three colours. The cycles are counted, `g² = (1 3 2)` and `g³ = (4 5)`, and the cycle through all seven
points leaves exactly the colourings in one colour unchanged. -/
theorem unchanged_by_a_permutation (C : Type*) (three : Nat.card C = 3)
    (g : Equiv.Perm (Fin 7)) (hg : g = c[0, 1, 2] * c[3, 4])
    (s : Equiv.Perm (Fin 7)) (hs : s = c[0, 1, 2, 3, 4, 5, 6]) :
    (Nat.card {c : Fin 7 → C // Kept g c} = 81 ∧
      Nat.card {c : Fin 7 → C // Kept (g ^ 2) c} = 243 ∧
      Nat.card {c : Fin 7 → C // Kept (g ^ 3) c} = 729 ∧
      Nat.card {c : Fin 7 → C // Kept s c} = 3) ∧
    (cycles (Fin 7) g = 4 ∧ cycles (Fin 7) (g ^ 2) = 5 ∧ cycles (Fin 7) (g ^ 3) = 6 ∧
      cycles (Fin 7) s = 1) ∧
    (g ^ 2 = c[0, 2, 1] ∧ g ^ 3 = c[3, 4] ∧ g 5 = 5 ∧ g 6 = 6) ∧
    ∀ c : Fin 7 → C, Kept s c ↔ ∃ a, ∀ x, c x = a := by
  subst hg hs
  have c1 := cycles_eq (X := Fin 7) (c[0, 1, 2] * c[3, 4] : Equiv.Perm (Fin 7)) 4 (by decide +kernel)
  have c2 := cycles_eq (X := Fin 7) ((c[0, 1, 2] * c[3, 4] : Equiv.Perm (Fin 7)) ^ 2) 5
    (by decide +kernel)
  have c3 := cycles_eq (X := Fin 7) ((c[0, 1, 2] * c[3, 4] : Equiv.Perm (Fin 7)) ^ 3) 6
    (by decide +kernel)
  have c4 := cycles_eq (X := Fin 7) (c[0, 1, 2, 3, 4, 5, 6] : Equiv.Perm (Fin 7)) 1
    (by decide +kernel)
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ⟨c1, c2, c3, c4⟩, by decide +kernel, fun c => ⟨fun h => ⟨c 0, ?_⟩, ?_⟩⟩
  · rw [card_kept, c1, three]; norm_num
  · rw [card_kept, c2, three]; norm_num
  · rw [card_kept, c3, three]; norm_num
  · rw [card_kept, c4, three]; norm_num
  · have h0 : c 1 = c 0 := h 0
    have h1 : c 2 = c 1 := h 1
    have h2 : c 3 = c 2 := h 2
    have h3 : c 4 = c 3 := h 3
    have h4 : c 5 = c 4 := h 4
    have h5 : c 6 = c 5 := h 5
    intro x
    fin_cases x <;> simp [h0, h1, h2, h3, h4, h5]
  · rintro ⟨a, h⟩ x
    rw [h, h]

/-! ### Rings -/

/-- The turns of a ring with `n` beads. They form a group, and `turn j` sends bead `i` to `j + i`. -/
abbrev Turns (n : ℕ) := Multiplicative (ZMod n)

/-- The turn by `j` places. -/
abbrev turn {n : ℕ} (j : ZMod n) : Turns n := Multiplicative.ofAdd j

theorem turn_smul {n : ℕ} (j i : ZMod n) : turn j • i = j + i := rfl

/-- The turn by `j` places of a ring with `n` beads has `gcd(n, j)` cycles. -/
theorem cycles_turn (n : ℕ) [NeZero n] (j : ℕ) :
    cycles (ZMod n) (turn (j : ZMod n)) = n.gcd j := by
  have rel : SameCycle.setoid (toPerm (turn (j : ZMod n)) : Equiv.Perm (ZMod n)) =
      QuotientAddGroup.leftRel (AddSubgroup.zmultiples (j : ZMod n)) := by
    ext a b
    rw [QuotientAddGroup.leftRel_apply, AddSubgroup.mem_zmultiples_iff]
    refine exists_congr fun i => ?_
    have : ((toPerm (turn (j : ZMod n)) : Equiv.Perm (ZMod n)) ^ i) a = i • (j : ZMod n) + a := by
      rw [← toPermHom_apply, ← map_zpow, toPermHom_apply, toPerm_apply, turn, ← ofAdd_zsmul]
      rfl
    rw [this, eq_neg_add_iff_add_eq, add_comm]
  have size := AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup
    (AddSubgroup.zmultiples (j : ZMod n))
  rw [Nat.card_zmultiples, ZMod.addOrderOf_coe j (NeZero.ne n), Nat.card_zmod] at size
  rw [cycles, rel]
  have pos : 0 < n / n.gcd j :=
    Nat.div_pos (Nat.gcd_le_left _ (NeZero.pos n)) (Nat.gcd_pos_of_pos_left _ (NeZero.pos n))
  refine Nat.eq_of_mul_eq_mul_right pos (size.symm.trans ?_)
  exact (Nat.mul_div_cancel' (Nat.gcd_dvd_left n j)).symm

/-- Every cycle of the turn by `j` places has `n / gcd(n, j)` beads: after that many steps, and not
before, one is back at the bead `i`. -/
theorem length_turn (n : ℕ) [NeZero n] (j : ℕ) (i : ZMod n) :
    Function.minimalPeriod (turn (j : ZMod n) • ·) i = n / n.gcd j := by
  rw [← ZMod.addOrderOf_coe j (NeZero.ne n)]
  refine Nat.dvd_antisymm ?_ ?_
  · refine Function.IsPeriodicPt.minimalPeriod_dvd ?_
    change (turn (j : ZMod n) • ·)^[_] i = i
    rw [smul_iterate, turn, ← ofAdd_nsmul, addOrderOf_nsmul_eq_zero]
    exact zero_add i
  · refine addOrderOf_dvd_of_nsmul_eq_zero ?_
    have h : (turn (j : ZMod n) • ·)^[Function.minimalPeriod (turn (j : ZMod n) • ·) i] i = i :=
      Function.iterate_minimalPeriod
    rw [smul_iterate, turn, ← ofAdd_nsmul] at h
    exact add_eq_right.1 h

/-- Drill `cycles-of-a-turn`. The third part is the general rule, for every number `n ≥ 1` of beads and
every `j`, with the length of the cycles. The turn by `4` places visits `0, 4, 8, 2, 6`. -/
theorem cycles_of_a_turn :
    (cycles (ZMod 10) (turn (3 : ZMod 10)) = 1 ∧ cycles (ZMod 10) (turn (4 : ZMod 10)) = 2 ∧
      cycles (ZMod 10) (turn (5 : ZMod 10)) = 5 ∧ cycles (ZMod 10) (turn (0 : ZMod 10)) = 10) ∧
    ((List.range 6).map (fun m => (turn (4 : ZMod 10) • ·)^[m] (0 : ZMod 10)) = [0, 4, 8, 2, 6, 0] ∧
      (∀ i : ZMod 10, turn (5 : ZMod 10) • i ≠ i ∧
        turn (5 : ZMod 10) • turn (5 : ZMod 10) • i = i) ∧
      ∀ i : ZMod 10, turn (0 : ZMod 10) • i = i) ∧
    ∀ (n : ℕ) [NeZero n] (j : ℕ), cycles (ZMod n) (turn (j : ZMod n)) = n.gcd j ∧
      ∀ i : ZMod n, Function.minimalPeriod (turn (j : ZMod n) • ·) i = n / n.gcd j :=
  ⟨⟨cycles_turn 10 3, cycles_turn 10 4, cycles_turn 10 5, by simpa using cycles_turn 10 0⟩,
    by decide +kernel, fun n _ j => ⟨cycles_turn n j, length_turn n j⟩⟩

/-- The number of necklaces with `n` beads, for every set of colours. -/
theorem necklace_count (n : ℕ) [NeZero n] (C : Type*) [Finite C] :
    n * kinds (Turns n) (fun _ : ZMod n → C => True) =
      ∑ j ∈ Finset.range n, Nat.card C ^ n.gcd j := by
  have B := colouring_count (G := Turns n) (X := ZMod n) (C := C)
  rw [Fintype.card_multiplicative, ZMod.card] at B
  rw [B]
  symm
  refine Finset.sum_bij (fun j _ => turn (j : ZMod n)) (fun _ _ => Finset.mem_univ _) ?_ ?_ ?_
  · intro a ha b hb h
    have h : (a : ZMod n) = b := h
    rwa [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt (Finset.mem_range.1 ha),
      Nat.mod_eq_of_lt (Finset.mem_range.1 hb)] at h
  · intro g _
    exact ⟨g.toAdd.val, Finset.mem_range.2 (ZMod.val_lt _), by simp [turn]⟩
  · intro j _
    rw [cycles_turn]

/-- Drill `count-necklaces`, for every set `C` of three and every set `D` of two colours. The last
parts give the numbers of cycles that the explanation uses. -/
theorem count_necklaces (C D : Type*) (three : Nat.card C = 3) (two : Nat.card D = 2) :
    (kinds (Turns 4) (fun _ : ZMod 4 → C => True) = 24 ∧
      kinds (Turns 5) (fun _ : ZMod 5 → C => True) = 51 ∧
      kinds (Turns 9) (fun _ : ZMod 9 → D => True) = 60) ∧
    (cycles (ZMod 4) (turn (0 : ZMod 4)) = 4 ∧ cycles (ZMod 4) (turn (1 : ZMod 4)) = 1 ∧
      cycles (ZMod 4) (turn (2 : ZMod 4)) = 2 ∧ cycles (ZMod 4) (turn (3 : ZMod 4)) = 1) ∧
    (∀ j : ZMod 5, j ≠ 0 → cycles (ZMod 5) (turn j) = 1) ∧
    (cycles (ZMod 9) (turn (0 : ZMod 9)) = 9 ∧
      (∀ j : ZMod 9, cycles (ZMod 9) (turn j) = 3 ↔ j ∈ ({3, 6} : Finset (ZMod 9))) ∧
      ∀ j : ZMod 9, cycles (ZMod 9) (turn j) = 1 ↔ j ∈ ({1, 2, 4, 5, 7, 8} : Finset (ZMod 9))) := by
  have : Finite C := Nat.finite_of_card_ne_zero (by omega)
  have : Finite D := Nat.finite_of_card_ne_zero (by omega)
  have a := necklace_count 4 C
  have b := necklace_count 5 C
  have c := necklace_count 9 D
  rw [three] at a b
  rw [two] at c
  have a' : ∑ j ∈ Finset.range 4, 3 ^ Nat.gcd 4 j = 96 := by decide
  have b' : ∑ j ∈ Finset.range 5, 3 ^ Nat.gcd 5 j = 255 := by decide
  have c' : ∑ j ∈ Finset.range 9, 2 ^ Nat.gcd 9 j = 540 := by decide
  have val (n : ℕ) [NeZero n] (j : ZMod n) : cycles (ZMod n) (turn j) = n.gcd j.val := by
    rw [← cycles_turn, ZMod.natCast_zmod_val]
  refine ⟨⟨by omega, by omega, by omega⟩, ?_, ?_, ?_⟩
  · simp only [val]; decide
  · simp only [val]; decide
  · simp only [val]; decide

/-! ### Reflections -/

/-- The reflection of a ring with `n` beads that sends bead `i` to bead `a - i`. Every reflection has
this form. -/
def reflection {n : ℕ} (a : ZMod n) : Equiv.Perm (ZMod n) := Equiv.subLeft a

/-- Drill `unchanged-by-a-reflection`, for every reflection of the ring. A bead lies on the axis when
it stays. Reflections of each kind exist, and the numbers of cycles are given. -/
theorem unchanged_by_a_reflection :
    (∀ a : ZMod 8, Fintype.card {i // reflection a i = i} = 2 →
      Nat.card {c : ZMod 8 → Bool // Kept (reflection a) c} = 32 ∧
        cycles (ZMod 8) (reflection a) = 5) ∧
    (∀ a : ZMod 8, Fintype.card {i // reflection a i = i} = 0 →
      Nat.card {c : ZMod 8 → Bool // Kept (reflection a) c} = 16 ∧
        cycles (ZMod 8) (reflection a) = 4) ∧
    (∀ a : ZMod 7, Fintype.card {i // reflection a i = i} = 1 ∧
      Nat.card {c : ZMod 7 → Bool // Kept (reflection a) c} = 16 ∧
        cycles (ZMod 7) (reflection a) = 4) ∧
    ((∃ a : ZMod 8, Fintype.card {i // reflection a i = i} = 2) ∧
      (∃ a : ZMod 8, Fintype.card {i // reflection a i = i} = 0) ∧
      ∀ (n : ℕ) (a i : ZMod n), reflection a (reflection a i) = i) := by
  have e1 : ∀ a : ZMod 8, Fintype.card {i // reflection a i = i} = 2 →
      Fintype.card {c : ZMod 8 → Bool // Kept (reflection a) c} = 2 ^ 5 := by decide +kernel
  have e2 : ∀ a : ZMod 8, Fintype.card {i // reflection a i = i} = 0 →
      Fintype.card {c : ZMod 8 → Bool // Kept (reflection a) c} = 2 ^ 4 := by decide +kernel
  have e3 : ∀ a : ZMod 7, Fintype.card {i // reflection a i = i} = 1 ∧
      Fintype.card {c : ZMod 7 → Bool // Kept (reflection a) c} = 2 ^ 4 := by decide +kernel
  refine ⟨fun a h => ⟨?_, cycles_eq _ _ (e1 a h)⟩, fun a h => ⟨?_, cycles_eq _ _ (e2 a h)⟩,
    fun a => ⟨(e3 a).1, ?_, cycles_eq _ _ (e3 a).2⟩, by decide +kernel, by decide +kernel,
    fun n a i => sub_sub_cancel a i⟩
  · rw [Nat.card_eq_fintype_card, e1 a h]; rfl
  · rw [Nat.card_eq_fintype_card, e2 a h]; rfl
  · rw [Nat.card_eq_fintype_card, (e3 a).2]; rfl

/-! ### Rings by the number of black beads -/

/-- The colouring has exactly `b` black points. Black is `true` and white is `false`. -/
def Black {X : Type*} [Fintype X] (b : ℕ) (c : X → Bool) : Prop :=
  Fintype.card {x // c x = true} = b

instance {X : Type*} [Fintype X] (b : ℕ) (c : X → Bool) : Decidable (Black b c) :=
  inferInstanceAs (Decidable (_ = _))

/-- A symmetry does not change the number of black points. -/
theorem black_inv {G X : Type*} [Group G] [MulAction G X] [Fintype X] (b : ℕ) (g : G)
    (c : X → Bool) (h : Black b c) : Black b fun x => c (g • x) :=
  (Fintype.card_congr ((toPerm g : Equiv.Perm X).subtypeEquiv fun _ => Iff.rfl)).trans h

/-- The number of rings with `b` black beads, from what each turn leaves unchanged. -/
theorem black_count (n : ℕ) [NeZero n] (b : ℕ) :
    n * kinds (Turns n) (Black b : (ZMod n → Bool) → Prop) =
      ∑ j : ZMod n, Fintype.card {c : ZMod n → Bool // Black b c ∧ Kept (turn j) c} := by
  have B := orbit_count (G := Turns n) (X := ZMod n) (Black b) (black_inv b)
  rw [Fintype.card_multiplicative, ZMod.card] at B
  simp only [Nat.card_eq_fintype_card] at B
  exact B.trans (Fintype.sum_equiv Multiplicative.toAdd _ _ fun _ => rfl)

/-- How many colourings with `b` black beads the turn by `j` places leaves unchanged, among eight. -/
theorem eight_table :
    (∀ j : ZMod 8, Fintype.card {c : ZMod 8 → Bool // Black 2 c ∧ Kept (turn j) c} =
      if j = 0 then 28 else if j = 4 then 4 else 0) ∧
    (∀ j : ZMod 8, Fintype.card {c : ZMod 8 → Bool // Black 3 c ∧ Kept (turn j) c} =
      if j = 0 then 56 else 0) ∧
    ∀ j : ZMod 8, Fintype.card {c : ZMod 8 → Bool // Black 4 c ∧ Kept (turn j) c} =
      if j = 0 then 70 else if j = 4 then 6 else if j = 2 ∨ j = 6 then 2 else 0 := by
  decide +kernel

/-- Drill `eight-beads-by-black`. Besides the three numbers: what each turn leaves unchanged, and that
each turn except the identity has cycles of one even length, which is `2` for the turn by `4` places
and `4` for the turns by `2` and `6`. -/
theorem eight_beads_by_black :
    (kinds (Turns 8) (Black 2 : (ZMod 8 → Bool) → Prop) = 4 ∧
      kinds (Turns 8) (Black 3 : (ZMod 8 → Bool) → Prop) = 7 ∧
      kinds (Turns 8) (Black 4 : (ZMod 8 → Bool) → Prop) = 10) ∧
    ((∀ j : ZMod 8, Fintype.card {c : ZMod 8 → Bool // Black 2 c ∧ Kept (turn j) c} =
        if j = 0 then 28 else if j = 4 then 4 else 0) ∧
      (∀ j : ZMod 8, Fintype.card {c : ZMod 8 → Bool // Black 3 c ∧ Kept (turn j) c} =
        if j = 0 then 56 else 0) ∧
      ∀ j : ZMod 8, Fintype.card {c : ZMod 8 → Bool // Black 4 c ∧ Kept (turn j) c} =
        if j = 0 then 70 else if j = 4 then 6 else if j = 2 ∨ j = 6 then 2 else 0) ∧
    (∀ j : ZMod 8, j ≠ 0 → ∃ l, Even l ∧
      ∀ i : ZMod 8, Function.minimalPeriod (turn j • ·) i = l) ∧
    ∀ i : ZMod 8, Function.minimalPeriod (turn (4 : ZMod 8) • ·) i = 2 ∧
      Function.minimalPeriod (turn (2 : ZMod 8) • ·) i = 4 ∧
      Function.minimalPeriod (turn (6 : ZMod 8) • ·) i = 4 := by
  have a := black_count 8 2
  have b := black_count 8 3
  have c := black_count 8 4
  rw [Finset.sum_congr rfl fun j _ => eight_table.1 j] at a
  rw [Finset.sum_congr rfl fun j _ => eight_table.2.1 j] at b
  rw [Finset.sum_congr rfl fun j _ => eight_table.2.2 j] at c
  have a' : (∑ j : ZMod 8, if j = 0 then 28 else if j = 4 then 4 else 0) = 32 := by decide
  have b' : (∑ j : ZMod 8, if j = 0 then 56 else 0) = 56 := by decide
  have c' : (∑ j : ZMod 8, if j = 0 then 70 else if j = 4 then 6 else
    if j = 2 ∨ j = 6 then 2 else 0) = 80 := by decide
  refine ⟨⟨by omega, by omega, by omega⟩, eight_table, fun j hj => ⟨8 / Nat.gcd 8 j.val, ?_, ?_⟩,
    fun i => ⟨length_turn 8 4 i, length_turn 8 2 i, length_turn 8 6 i⟩⟩
  · revert j; decide
  · intro i
    rw [← length_turn 8 j.val i, ZMod.natCast_zmod_val]

/-! ### Solids -/

/-- Let `v` give a direction for each face of a solid with its centre in the origin. The turns of the
solid are the permutations of the faces that come from a rotation of space, a real orthogonal matrix
with determinant `1`. -/
def solidTurns {X : Type*} (v : X → Fin 3 → ℝ) : Subgroup (Equiv.Perm X) where
  carrier := {g | ∃ A ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ, ∀ x, A.mulVec (v x) = v (g x)}
  one_mem' := ⟨1, one_mem _, fun x => Matrix.one_mulVec _⟩
  mul_mem' := by
    rintro g h ⟨A, hA, a⟩ ⟨B, hB, b⟩
    exact ⟨A * B, mul_mem hA hB, fun x => by rw [← Matrix.mulVec_mulVec, b, a]; rfl⟩
  inv_mem' := by
    rintro g ⟨A, hA, a⟩
    have o := (Matrix.mem_specialOrthogonalGroup_iff.1 hA).1
    refine ⟨star A, Matrix.mem_specialOrthogonalGroup_iff.2 ⟨Unitary.star_mem o, ?_⟩, fun x => ?_⟩
    · rw [Matrix.star_eq_conjTranspose, Matrix.det_conjTranspose,
        (Matrix.mem_specialOrthogonalGroup_iff.1 hA).2, star_one]
    · have h : A.mulVec (v (g⁻¹ x)) = v x := (a (g⁻¹ x)).trans (congrArg v (g.apply_symm_apply x))
      rw [← h, Matrix.mulVec_mulVec, o.1, Matrix.one_mulVec]

/-- The matrix `∑ v(g x) v(x)ᵀ`, for integral directions. -/
def frame {X : Type*} [Fintype X] (v : X → Fin 3 → ℤ) (g : Equiv.Perm X) :
    Matrix (Fin 3) (Fin 3) ℤ := Matrix.of fun i j => ∑ x, v (g x) i * v x j

/-- The determinant of a 3×3 matrix, written out. -/
def det3 (M : Matrix (Fin 3) (Fin 3) ℤ) : ℤ :=
  M 0 0 * M 1 1 * M 2 2 - M 0 0 * M 1 2 * M 2 1 - M 0 1 * M 1 0 * M 2 2 +
    M 0 1 * M 1 2 * M 2 0 + M 0 2 * M 1 0 * M 2 1 - M 0 2 * M 1 1 * M 2 0

/-- A condition in whole numbers for `g` to come from a rotation of space. -/
def IsTurn {X : Type*} [Fintype X] (m : ℤ) (v : X → Fin 3 → ℤ) (g : Equiv.Perm X) : Prop :=
  (∀ x i, ∑ j, frame v g i j * v x j = m * v (g x) i) ∧
    (∀ i j, ∑ k, frame v g k i * frame v g k j = if i = j then m ^ 2 else 0) ∧
    det3 (frame v g) = m ^ 3

instance {X : Type*} [Fintype X] (m : ℤ) (v : X → Fin 3 → ℤ) :
    DecidablePred (IsTurn m v) := fun _ => inferInstanceAs (Decidable (_ ∧ _ ∧ _))

/-- If `∑ v(x) v(x)ᵀ = m` with `m ≠ 0`, a rotation that carries the directions as `g` says has to be
`(1/m) ∑ v(g x) v(x)ᵀ`. -/
theorem rotation_eq {X : Type*} [Fintype X] (m : ℤ) (v : X → Fin 3 → ℤ)
    (hv : ∀ i j, ∑ x, v x i * v x j = if i = j then m else 0) (g : Equiv.Perm X)
    (A : Matrix (Fin 3) (Fin 3) ℝ)
    (h : ∀ x, A.mulVec (fun i => (v x i : ℝ)) = fun i => (v (g x) i : ℝ)) :
    (m : ℝ) • A = (frame v g).map (Int.cast : ℤ → ℝ) := by
  ext i j
  have hv' (k : Fin 3) : ∑ x, (v x k : ℝ) * v x j = if k = j then (m : ℝ) else 0 := by
    exact_mod_cast congrArg (Int.cast : ℤ → ℝ) (hv k j)
  rw [Matrix.smul_apply, Matrix.map_apply, frame, Matrix.of_apply]
  push_cast
  have e (x : X) : (v (g x) i : ℝ) * v x j = ∑ k, A i k * (v x k * v x j) := by
    rw [← congrFun (h x) i, Matrix.mulVec, dotProduct, Finset.sum_mul]
    exact Finset.sum_congr rfl fun k _ => mul_assoc _ _ _
  rw [Finset.sum_congr rfl fun x _ => e x, Finset.sum_comm]
  simp only [← Finset.mul_sum, hv', mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  rw [smul_eq_mul, mul_comm]

/-- The turns of a solid with integral directions, by the condition in whole numbers. -/
theorem mem_solidTurns {X : Type*} [Fintype X] (m : ℤ) (hm : m ≠ 0) (v : X → Fin 3 → ℤ)
    (hv : ∀ i j, ∑ x, v x i * v x j = if i = j then m else 0) (g : Equiv.Perm X) :
    g ∈ solidTurns (fun x i => (v x i : ℝ)) ↔ IsTurn m v g := by
  have hm' : (m : ℝ) ≠ 0 := Int.cast_ne_zero.2 hm
  constructor
  · rintro ⟨A, hA, h⟩
    obtain ⟨o, d⟩ := Matrix.mem_specialOrthogonalGroup_iff.1 hA
    have E := rotation_eq m v hv g A h
    have E' (i j : Fin 3) : (frame v g i j : ℝ) = m * A i j :=
      (congrFun (congrFun E i) j).symm
    refine ⟨fun x i => ?_, fun i j => ?_, ?_⟩
    · have this : ∑ j, A i j * (v x j : ℝ) = v (g x) i := congrFun (h x) i
      have key : ∑ j, (frame v g i j : ℝ) * v x j = m * v (g x) i := by
        rw [← this, Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ => by rw [E', mul_assoc]
      exact_mod_cast key
    · have := congrFun (congrFun o.1 i) j
      rw [Matrix.mul_apply, Matrix.one_apply] at this
      have this : ∑ k, A k i * A k j = if i = j then 1 else 0 := this
      have key : ∑ k, (frame v g k i : ℝ) * frame v g k j = if i = j then (m : ℝ) ^ 2 else 0 := by
        have : (m : ℝ) ^ 2 * ∑ k, A k i * A k j = if i = j then (m : ℝ) ^ 2 else 0 := by
          rw [this, mul_ite, mul_one, mul_zero]
        rw [← this, Finset.mul_sum]
        exact Finset.sum_congr rfl fun k _ => by rw [E', E']; ring
      exact_mod_cast key
    · have key : (det3 (frame v g) : ℝ) = (m : ℝ) ^ 3 := by
        rw [Matrix.det_fin_three] at d
        rw [det3]
        push_cast
        simp only [E']
        linear_combination (m : ℝ) ^ 3 * d
      exact_mod_cast key
  · rintro ⟨h1, h2, h3⟩
    have h1' (x : X) (i : Fin 3) : ∑ j, (frame v g i j : ℝ) * v x j = m * v (g x) i := by
      exact_mod_cast congrArg (Int.cast : ℤ → ℝ) (h1 x i)
    have h2' (i j : Fin 3) : ∑ k, (frame v g k i : ℝ) * frame v g k j =
        if i = j then (m : ℝ) ^ 2 else 0 := by
      exact_mod_cast congrArg (Int.cast : ℤ → ℝ) (h2 i j)
    have h3' : (det3 (frame v g) : ℝ) = (m : ℝ) ^ 3 := by exact_mod_cast h3
    refine ⟨Matrix.of fun i j => (m : ℝ)⁻¹ * (frame v g i j : ℝ), ?_, fun x => funext fun i => ?_⟩
    · refine Matrix.mem_specialOrthogonalGroup_iff.2 ⟨(Matrix.mem_orthogonalGroup_iff' _ _).2 ?_, ?_⟩
      · ext i j
        rw [Matrix.mul_apply, Matrix.one_apply]
        have : ∑ k, ((m : ℝ)⁻¹ * frame v g k i) * ((m : ℝ)⁻¹ * frame v g k j) =
            ((m : ℝ)⁻¹) ^ 2 * ∑ k, (frame v g k i : ℝ) * frame v g k j := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun k _ => by ring
        refine this.trans ?_
        rw [h2', mul_ite, mul_zero, ← mul_pow, inv_mul_cancel₀ hm', one_pow]
      · rw [Matrix.det_fin_three]
        have : ((m : ℝ)⁻¹) ^ 3 * (det3 (frame v g) : ℝ) = 1 := by
          rw [h3', ← mul_pow, inv_mul_cancel₀ hm', one_pow]
        rw [← this, det3]
        push_cast
        simp only [Matrix.of_apply]
        ring
    · change ∑ j, (m : ℝ)⁻¹ * (frame v g i j : ℝ) * (v x j : ℝ) = v (g x) i
      simp only [mul_assoc]
      rw [← Finset.mul_sum, h1', inv_mul_cancel_left₀ hm']

/-- The directions of the four faces of a regular tetrahedron with the corners `(-1, -1, -1)`,
`(-1, 1, 1)`, `(1, -1, 1)` and `(1, 1, -1)`: each points away from the opposite corner. -/
def tetra : Fin 4 → Fin 3 → ℤ := ![![1, 1, 1], ![1, -1, -1], ![-1, 1, -1], ![-1, -1, 1]]

/-- The directions of the six faces of a cube. The faces `0, 1`, the faces `2, 3` and the faces `4, 5`
are opposite to each other. -/
def cube : Fin 6 → Fin 3 → ℤ :=
  ![![1, 0, 0], ![-1, 0, 0], ![0, 1, 0], ![0, -1, 0], ![0, 0, 1], ![0, 0, -1]]

/-- The turns of the regular tetrahedron, as permutations of its faces. -/
abbrev TetraTurns := solidTurns fun x i => (tetra x i : ℝ)

/-- The turns of the cube, as permutations of its faces. -/
abbrev CubeTurns := solidTurns fun x i => (cube x i : ℝ)

theorem mem_tetra (g : Equiv.Perm (Fin 4)) : g ∈ TetraTurns ↔ IsTurn 4 tetra g :=
  mem_solidTurns 4 (by decide) tetra (by decide) g

theorem mem_cube (g : Equiv.Perm (Fin 6)) : g ∈ CubeTurns ↔ IsTurn 2 cube g :=
  mem_solidTurns 2 (by decide) cube (by decide) g

instance : DecidablePred (· ∈ TetraTurns) := fun g => decidable_of_iff _ (mem_tetra g).symm

instance : DecidablePred (· ∈ CubeTurns) := fun g => decidable_of_iff _ (mem_cube g).symm

/-- The cube can be turned in `24` ways. -/
theorem card_cube : Fintype.card CubeTurns = 24 := by
  rw [Fintype.card_congr (Equiv.subtypeEquivRight mem_cube)]
  decide +kernel

/-- The regular tetrahedron can be turned in `12` ways. -/
theorem card_tetra : Fintype.card TetraTurns = 12 := by
  rw [Fintype.card_congr (Equiv.subtypeEquivRight mem_tetra)]
  decide +kernel

/-- Each turn of the tetrahedron except the identity has two cycles on the faces. -/
theorem cycles_tetra : ∀ g : TetraTurns, g ≠ 1 → cycles (Fin 4) g = 2 := fun g hg =>
  cycles_eq g 2 (by revert g; decide +kernel)

/-- The number of paintings of the tetrahedron, up to turning, for every set of colours. -/
theorem tetra_formula (E : Type*) [Finite E] :
    12 * kinds TetraTurns (fun _ : Fin 4 → E => True) = Nat.card E ^ 4 + 11 * Nat.card E ^ 2 := by
  have cyc1 : cycles (Fin 4) (1 : TetraTurns) = 4 := cycles_eq _ 4 (by decide +kernel)
  rw [← card_tetra, colouring_count, ← Finset.add_sum_erase _ _ (Finset.mem_univ (1 : TetraTurns)),
    cyc1, Finset.sum_congr rfl fun g hg => by rw [cycles_tetra g (Finset.ne_of_mem_erase hg)],
    Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, card_tetra,
    smul_eq_mul]

/-- Drill `paint-a-tetrahedron`. The first part is what the question says: there are `12` turns, each
comes from one rotation of space, and beside the identity there are `8` of order three, which leave one
face where it is, and `3` of order two, which leave none. Then come the four numbers, the formula for
every number of colours, and, for two colours, that two paintings are of one kind exactly when they
have equally many black faces. -/
theorem paint_a_tetrahedron (C D : Type*) (two : Nat.card C = 2) (three : Nat.card D = 3) :
    (Fintype.card TetraTurns = 12 ∧
      (∀ g ∈ TetraTurns, ∃! A : Matrix (Fin 3) (Fin 3) ℝ,
        A ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ ∧
          ∀ x, A.mulVec (fun i => (tetra x i : ℝ)) = fun i => (tetra (g x) i : ℝ)) ∧
      Fintype.card {g : TetraTurns // g ^ 3 = 1 ∧ g ≠ 1} = 8 ∧
      Fintype.card {g : TetraTurns // g ^ 2 = 1 ∧ g ≠ 1} = 3 ∧
      (∀ g : TetraTurns, g ^ 3 = 1 → g ≠ 1 → Fintype.card {x : Fin 4 // g • x = x} = 1) ∧
      ∀ g : TetraTurns, g ^ 2 = 1 → g ≠ 1 → ∀ x : Fin 4, g • x ≠ x) ∧
    ((∀ g : TetraTurns, g ^ 3 = 1 → g ≠ 1 → cycles (Fin 4) g = 2) ∧
      (∀ g : TetraTurns, g ^ 2 = 1 → g ≠ 1 → cycles (Fin 4) g = 2) ∧
      kinds TetraTurns (fun _ : Fin 4 → C => True) = 5 ∧
      kinds TetraTurns (fun _ : Fin 4 → D => True) = 15) ∧
    (∀ (E : Type*) [Finite E], 12 * kinds TetraTurns (fun _ : Fin 4 → E => True) =
      Nat.card E ^ 4 + 11 * Nat.card E ^ 2) ∧
    ∀ c c' : Fin 4 → Bool, Same TetraTurns c c' ↔
      Fintype.card {x // c x = true} = Fintype.card {x // c' x = true} := by
  have : Finite C := Nat.finite_of_card_ne_zero (by omega)
  have : Finite D := Nat.finite_of_card_ne_zero (by omega)
  have c2 := tetra_formula C
  have c3 := tetra_formula D
  rw [two] at c2
  rw [three] at c3
  refine ⟨⟨card_tetra, fun g hg => ?_, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel⟩, ⟨fun g _ => cycles_tetra g, fun g _ => cycles_tetra g, by omega, by omega⟩,
    fun E _ => tetra_formula E, ?_⟩
  · obtain ⟨A, hA, h⟩ := hg
    refine ⟨A, ⟨hA, h⟩, fun B hB => ?_⟩
    have e := (rotation_eq 4 tetra (by decide) g B hB.2).trans
      (rotation_eq 4 tetra (by decide) g A h).symm
    exact smul_right_injective _ (by norm_num : ((4 : ℤ) : ℝ) ≠ 0) e
  · unfold Same
    decide +kernel

/-! ### When one may divide -/

/-- Each colour is used exactly once. -/
def EachOnce {X C : Type*} (c : X → C) : Prop := Function.Bijective c

theorem each_inv {G X C : Type*} [Group G] [MulAction G X] (g : G) (c : X → C) (h : EachOnce c) :
    EachOnce fun x => c (g • x) := h.comp (MulAction.bijective g)

/-- With as many colours as points there are `n!` colourings that use each colour once. -/
theorem card_each (X C : Type*) [Finite X] (h : Nat.card C = Nat.card X) (pos : Nat.card X ≠ 0) :
    Nat.card {c : X → C // EachOnce c} = (Nat.card X).factorial := by
  have : Finite C := Nat.finite_of_card_ne_zero (h ▸ pos)
  obtain ⟨e⟩ := Finite.card_eq.1 h
  rw [← Nat.card_perm]
  refine Nat.card_congr ⟨fun c => (Equiv.ofBijective c.1 c.2).trans e,
    fun s => ⟨s.trans e.symm, (s.trans e.symm).bijective⟩, fun c => ?_, fun s => ?_⟩
  · exact Subtype.ext (funext fun x => e.symm_apply_apply _)
  · exact Equiv.ext fun x => e.apply_symm_apply _

/-- Drill `division-is-enough`, option by option. `C` is any set of six colours. The first part is the
rule of the explanation, for every finite group that acts on a finite set and every property of
colourings that the group respects. Then, in the order of the options: six different beads, six beads
with two black ones, the cube with six different faces, seven beads with two black ones, and five beads
in black and white. The last part gives the reasons: which turns leave which rings unchanged. -/
theorem division_is_enough (C : Type*) (six : Nat.card C = 6) :
    (∀ (G X E : Type*) [Group G] [MulAction G X] [Fintype G] [Finite X] [Finite E]
      (P : (X → E) → Prop), (∀ (g : G) (c : X → E), P c → P fun x => c (g • x)) →
      ((kinds G P : ℚ) = Nat.card {c // P c} / Fintype.card G ↔
        ∀ g : G, g ≠ 1 → ∀ c, P c → ¬ Kept g c)) ∧
    ((kinds (Turns 6) (EachOnce : (ZMod 6 → C) → Prop) : ℚ) =
        Nat.card {c : ZMod 6 → C // EachOnce c} / Fintype.card (Turns 6) ∧
      (kinds (Turns 6) (Black 2 : (ZMod 6 → Bool) → Prop) : ℚ) ≠
        Nat.card {c : ZMod 6 → Bool // Black 2 c} / Fintype.card (Turns 6) ∧
      (kinds CubeTurns (EachOnce : (Fin 6 → C) → Prop) : ℚ) =
        Nat.card {c : Fin 6 → C // EachOnce c} / Fintype.card CubeTurns ∧
      (kinds (Turns 7) (Black 2 : (ZMod 7 → Bool) → Prop) : ℚ) =
        Nat.card {c : ZMod 7 → Bool // Black 2 c} / Fintype.card (Turns 7) ∧
      (kinds (Turns 5) (fun _ : ZMod 5 → Bool => True) : ℚ) ≠
        Nat.card {_c : ZMod 5 → Bool // True} / Fintype.card (Turns 5)) ∧
    (Nat.card {c : ZMod 6 → C // EachOnce c} = 720 ∧
      kinds (Turns 6) (EachOnce : (ZMod 6 → C) → Prop) = 120 ∧
      Nat.card {c : Fin 6 → C // EachOnce c} = 720 ∧ Fintype.card CubeTurns = 24 ∧
      kinds CubeTurns (EachOnce : (Fin 6 → C) → Prop) = 30 ∧
      Nat.card {c : ZMod 7 → Bool // Black 2 c} = 21 ∧
      kinds (Turns 7) (Black 2 : (ZMod 7 → Bool) → Prop) = 3) ∧
    ((∀ j : ZMod 7, j ≠ 0 → cycles (ZMod 7) (turn j) = 1) ∧
      (∀ j : ZMod 7, j ≠ 0 → ∀ c : ZMod 7 → Bool, Kept (turn j) c → ∃ a, ∀ x, c x = a) ∧
      (∀ c : ZMod 6 → Bool, Black 2 c → (Kept (turn (3 : ZMod 6)) c ↔
        ∃ i, c i = true ∧ c (i + 3) = true)) ∧
      ∀ (n : ℕ) (j : ZMod n) (E : Type*) (a : E), Kept (turn j) fun _ : ZMod n => a) := by
  have each6 : Nat.card {c : ZMod 6 → C // EachOnce c} = 720 := by
    rw [card_each _ _ (by rw [six, Nat.card_zmod]) (by rw [Nat.card_zmod]; decide), Nat.card_zmod]
    rfl
  have eachC : Nat.card {c : Fin 6 → C // EachOnce c} = 720 := by
    rw [card_each _ _ (by rw [six, Nat.card_fin]) (by rw [Nat.card_fin]; decide), Nat.card_fin]
    rfl
  have : Finite C := Nat.finite_of_card_ne_zero (by omega)
  have black7 : Nat.card {c : ZMod 7 → Bool // Black 2 c} = 21 := by
    rw [Nat.card_eq_fintype_card]; decide +kernel
  have one7 : ∀ j : ZMod 7, j ≠ 0 → ∀ c : ZMod 7 → Bool, Kept (turn j) c → ∃ a, ∀ x, c x = a := by
    decide +kernel
  have d0 := (divide_iff (G := Turns 6) (X := ZMod 6) (C := C) EachOnce each_inv).2 fun g hg c hc h =>
    hg (add_eq_right.1 (hc.1 (h 0)))
  have d1 : ¬ _ := mt (divide_iff (G := Turns 6) (X := ZMod 6) (Black 2) (black_inv 2)).1 fun h =>
    h (turn (3 : ZMod 6)) (by decide) (fun i => decide (i = 0 ∨ i = 3)) (by decide) (by decide)
  have d2 := (divide_iff (G := CubeTurns) (X := Fin 6) (C := C) EachOnce each_inv).2
    fun g hg c hc h => hg (Subtype.ext (Equiv.ext fun x => hc.1 (h x)))
  have d3 := (divide_iff (G := Turns 7) (X := ZMod 7) (Black 2) (black_inv 2)).2 (by decide +kernel)
  have d4 : ¬ _ := mt (divide_iff (G := Turns 5) (X := ZMod 5) (fun _ : ZMod 5 → Bool => True)
    fun _ _ _ => trivial).1 fun h =>
      h (turn (1 : ZMod 5)) (by decide) (fun _ => true) trivial fun _ => rfl
  refine ⟨fun G X E _ _ _ _ _ P inv => divide_iff P inv, ⟨d0, d1, d2, d3, d4⟩,
    ⟨each6, ?_, eachC, card_cube, ?_, black7, ?_⟩, fun j hj => ?_, one7, by decide +kernel,
    fun _ _ _ _ _ => rfl⟩
  · rw [each6, Fintype.card_multiplicative, ZMod.card] at d0
    norm_num at d0
    exact_mod_cast d0
  · rw [eachC, card_cube] at d2
    norm_num at d2
    exact_mod_cast d2
  · rw [black7, Fintype.card_multiplicative, ZMod.card] at d3
    norm_num at d3
    exact_mod_cast d3
  · have : cycles (ZMod 7) (turn j) = Nat.gcd 7 j.val := by
      rw [← cycles_turn, ZMod.natCast_zmod_val]
    rw [this]
    clear this
    revert j; decide

end Arche.Drills.Items.Colourings
