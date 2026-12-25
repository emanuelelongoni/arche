import Arche.Developments.SylowSimpleOrdersWhatANumberForbids.Shared
import Arche.Drills.Items.ConjugateAndCounted
import Arche.Lessons.SmallSimple.OneSixtyEight
import Mathlib.LinearAlgebra.Projectivization.PSL.PSL2

/-! Certificates for the fixed drills of `dev.grp.small-simple.one-six-eight.eight-points`. `ZMod 7` are the
residues modulo `7`, and `GL (Fin 3) (ZMod 2)` is the group of the invertible matrices with three rows and
entries modulo `2`. `ofOrder G n` is the set of the subgroups of `G` with `n` elements, and
`Q.map (MulAut.conj g)` is `gQg⁻¹`. `IsSimpleGroup G` says that `G` has more than one element and no normal
subgroups except itself and `{e}`. -/

set_option autoImplicit false

namespace Arche.Drills.Items.EightPoints

open Subgroup Equiv Matrix
open Arche.Drills.Items.BackInside (ofOrder count_prime of_order_prime)
open Arche.Drills.Items.ConjugateAndCounted (elements_of_order prime_left)
open Arche.Developments.SylowSimpleOrdersWhatANumberForbids.Shared (dvdFactorial)

/-! ### Which subgroups are possible? -/

/-- The invertible matrices with three rows and entries modulo `2`. -/
abbrev Three := GL (Fin 3) (ZMod 2)

/-- They form a simple group: it is isomorphic to the group `PSL₂` modulo `7`, which is simple. -/
theorem simple_three : IsSimpleGroup Three := by
  have s : IsSimpleGroup (ProjectiveSpecialLinearGroup (Fin 2) (ZMod 7)) :=
    ProjectiveSpecialLinearGroup.rank_two_simple (by rw [Nat.card_zmod]; norm_num)
  have c : Nat.card (ProjectiveSpecialLinearGroup (Fin 2) (ZMod 7)) = 168 :=
    (Nat.card_congr Arche.Lessons.SmallSimple.OneSixtyEight.pslEquiv.toEquiv).trans
      Arche.Lessons.SmallSimple.OneSixtyEight.card_moebius
  obtain ⟨-, ⟨e⟩, -⟩ := Arche.Lessons.SmallSimple.OneSixtyEight.one_sixty_eight _ c
  exact e.symm.isSimpleGroup

/-- The matrices that fix the vector `v`. -/
def fixing (v : Fin 3 → ZMod 2) : Subgroup Three where
  carrier := {A | A.1 *ᵥ v = v}
  one_mem' := one_mulVec v
  mul_mem' := by
    intro A B hA hB
    change (A.1 * B.1) *ᵥ v = v
    rw [← mulVec_mulVec, hB, hA]
  inv_mem' := by
    intro A hA
    have hA : A.1 *ᵥ v = v := hA
    change A⁻¹.1 *ᵥ v = v
    conv_lhs => rw [← hA]
    rw [mulVec_mulVec, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_mulVec]

/-- To count invertible matrices with a property is to count matrices with determinant other than `0`. -/
theorem count (q : Matrix (Fin 3) (Fin 3) (ZMod 2) → Prop) :
    {A : Three | q A.1}.ncard = {M : Matrix (Fin 3) (Fin 3) (ZMod 2) | M.det ≠ 0 ∧ q M}.ncard := by
  have e : {M : Matrix (Fin 3) (Fin 3) (ZMod 2) | M.det ≠ 0 ∧ q M} = Units.val '' {A : Three | q A.1} := by
    ext M
    constructor
    · rintro ⟨d, h⟩
      exact ⟨GeneralLinearGroup.mkOfDetNeZero M d, h, rfl⟩
    · rintro ⟨A, h, rfl⟩
      exact ⟨((isUnit_iff_isUnit_det _).1 A.isUnit).ne_zero, h⟩
  rw [e, Set.ncard_image_of_injective _ Units.val_injective]

/-- For every vector other than `0` there are `24` such matrices. -/
theorem card_fixing : ∀ v : Fin 3 → ZMod 2, v ≠ 0 → Nat.card (fixing v) = 24 := by
  intro v hv
  change {A : Three | A.1 *ᵥ v = v}.ncard = 24
  rw [count fun M => M *ᵥ v = v]
  simp only [det_fin_three]
  rw [Set.ncard_eq_toFinset_card']
  revert v
  decide +kernel

/-- If a simple group with `168` elements has a subgroup of index `k > 1`, then `168` divides `k!` and `k ≥ 7`. -/
theorem indices (G : Type*) [Group G] [IsSimpleGroup G] (c : Nat.card G = 168) (H : Subgroup G) :
    (1 < H.index → 168 ∣ H.index.factorial ∧ 7 ≤ H.index) ∧
      (Nat.card H = 42 → H.index = 4) ∧ (Nat.card H = 56 → H.index = 3) ∧ (Nat.card H = 84 → H.index = 2) ∧
      Nat.card H ≠ 42 ∧ Nat.card H ≠ 56 ∧ Nat.card H ≠ 84 := by
  have : Finite G := Nat.finite_of_card_ne_zero (by omega)
  have m := H.card_mul_index
  rw [c] at m
  have a : 1 < H.index → 168 ∣ H.index.factorial ∧ 7 ≤ H.index := fun h => by
    have d := dvdFactorial H h
    rw [c] at d
    refine ⟨d, ?_⟩
    by_contra! lt
    generalize H.index = k at *
    interval_cases k <;> exact absurd d (by decide)
  have b : ∀ n k, n * k = 168 → 0 < n → Nat.card H = n → H.index = k := fun n k e p h => by
    rw [h, ← e] at m
    exact Nat.eq_of_mul_eq_mul_left p m
  have b1 := b 42 4 rfl (by norm_num)
  have b2 := b 56 3 rfl (by norm_num)
  have b3 := b 84 2 rfl (by norm_num)
  refine ⟨a, b1, b2, b3, fun h => ?_, fun h => ?_, fun h => ?_⟩
  · have := b1 h; have := (a (by omega)).2; omega
  · have := b2 h; have := (a (by omega)).2; omega
  · have := b3 h; have := (a (by omega)).2; omega

/-- A simple group with `168` elements has eight subgroups of order `7`, and the normaliser of each has `21`
elements. -/
theorem twenty_one (G : Type*) [Group G] [IsSimpleGroup G] (c : Nat.card G = 168) :
    (ofOrder G 7).ncard = 8 ∧ ∀ P : Subgroup G, Nat.card P = 7 → Nat.card (normalizer (P : Set G)) = 21 := by
  have : Fact (Nat.Prime 7) := ⟨by norm_num⟩
  have : Finite G := Nat.finite_of_card_ne_zero (by omega)
  have f : (Nat.card G).factorization 7 = 1 := by
    rw [c]; exact ConjugateAndCounted.powers.2.2.2.2.2.1
  obtain ⟨S⟩ := Sylow.nonempty (p := 7) (G := G)
  have e : (ofOrder G 7).ncard = 8 :=
    (prime_left f).1.trans (Arche.Lessons.SmallSimple.OneSixtyEight.card_sylow c S).2
  refine ⟨e, fun P hP => ?_⟩
  have m := (normalizer (P : Set G)).card_mul_index
  rw [← count_prime f P hP, e, c] at m
  omega

/-- The numbers of the drill `subgroups-of-168`. -/
def order : Fin 5 → ℕ := ![21, 24, 42, 56, 84]

/-- Drill `dev.grp.small-simple.one-six-eight.eight-points/subgroups-of-168`. Of the numbers `21`, `24`, `42`,
`56`, `84` exactly `21` and `24` are orders of a subgroup of some simple group with `168` elements. The
explanation: a subgroup of index `k > 1` of a simple group with `168` elements has `k ≥ 7`, because `168` divides
`k!`; the orders `42`, `56`, `84` belong to the indices `4`, `3`, `2`. There are eight subgroups of order `7`, and
the normaliser of each has `21` elements. The invertible matrices with three rows and entries modulo `2` form a
simple group with `168` elements, and `24` of them fix a given vector other than `0`. -/
theorem subgroups_of_168 :
    (∀ i : Fin 5, (∃ (G : Type) (_ : Group G), IsSimpleGroup G ∧ Nat.card G = 168 ∧
      ∃ H : Subgroup G, Nat.card H = order i) ↔ i = 0 ∨ i = 1) ∧
    (∀ (G : Type*) [Group G] [IsSimpleGroup G], Nat.card G = 168 →
      (∀ H : Subgroup G,
        (1 < H.index → 168 ∣ H.index.factorial ∧ 7 ≤ H.index) ∧
          (Nat.card H = 42 → H.index = 4) ∧ (Nat.card H = 56 → H.index = 3) ∧ (Nat.card H = 84 → H.index = 2) ∧
          Nat.card H ≠ 42 ∧ Nat.card H ≠ 56 ∧ Nat.card H ≠ 84) ∧
      (ofOrder G 7).ncard = 8 ∧ ∀ P : Subgroup G, Nat.card P = 7 → Nat.card (normalizer (P : Set G)) = 21) ∧
    (∀ k : ℕ, 7 ∣ k.factorial → 7 ≤ k) ∧
    IsSimpleGroup Three ∧ Nat.card Three = 168 ∧
      ∀ v : Fin 3 → ZMod 2, v ≠ 0 → Nat.card (fixing v) = 24 := by
  have s := simple_three
  have c : Nat.card Three = 168 := ConjugateAndCounted.matrices.1
  have : Fact (Nat.Prime 7) := ⟨by norm_num⟩
  refine ⟨fun i => ?_, fun G _ _ c => ⟨fun H => indices G c H, twenty_one G c⟩,
    fun k h => (Nat.Prime.dvd_factorial (by norm_num)).1 h, s, c, card_fixing⟩
  fin_cases i
  · obtain ⟨x, hx⟩ := exists_prime_orderOf_dvd_card' (G := Three) 7 (by rw [c]; norm_num)
    exact iff_of_true ⟨_, _, s, c, _, (twenty_one Three c).2 (zpowers x) ((Nat.card_zpowers x).trans hx)⟩ (by decide)
  · exact iff_of_true ⟨_, _, s, c, fixing 1, card_fixing 1 (by decide)⟩ (by decide)
  · exact iff_of_false (fun ⟨G, _, _, c, H, h⟩ => (indices G c H).2.2.2.2.1 h) (by decide)
  · exact iff_of_false (fun ⟨G, _, _, c, H, h⟩ => (indices G c H).2.2.2.2.2.1 h) (by decide)
  · exact iff_of_false (fun ⟨G, _, _, c, H, h⟩ => (indices G c H).2.2.2.2.2.2 h) (by decide)

/-! ### From a cycle to a formula -/

/-- The map `z ↦ z + 1` of the residues modulo `7`. -/
def p : Perm (ZMod 7) := Equiv.addRight 1

/-- Drill `dev.grp.small-simple.one-six-eight.eight-points/read-the-formula`. If `upu⁻¹ = p³` and `u(0) = 2`,
then `u(1) = 5`, `u(4) = 0`, and `6` is the only residue with `u(z) = z`. The steps: `u(z + 1) = u(z) + 3` and
`u(z) = 3z + 2`. There is such a permutation. -/
theorem read_the_formula :
    (∀ u : Perm (ZMod 7), u * p * u⁻¹ = p ^ 3 → u 0 = 2 →
      (u 1 = 5 ∧ u 4 = 0 ∧ ∀ z, u z = z ↔ z = 6) ∧ (∀ z, u (z + 1) = u z + 3) ∧ ∀ z, u z = 3 * z + 2) ∧
    ∃ u : Perm (ZMod 7), u * p * u⁻¹ = p ^ 3 ∧ u 0 = 2 := by
  refine ⟨fun u h h0 => ?_, ⟨⟨fun z => 3 * z + 2, fun z => 5 * z + 4, by decide, by decide⟩, ?_, by decide⟩⟩
  · have step : ∀ z, u (z + 1) = u z + 3 := fun z => by
      have k := Perm.congr_fun (mul_inv_eq_iff_eq_mul.1 h) z
      have e : ∀ y : ZMod 7, (p ^ 3) y = y + 3 := by decide
      rw [Perm.mul_apply, Perm.mul_apply, e] at k
      exact k
    have u1 : u 1 = 5 := by rw [show (1 : ZMod 7) = 0 + 1 by decide, step, h0]; decide
    have u2 : u 2 = 1 := by rw [show (2 : ZMod 7) = 1 + 1 by decide, step, u1]; decide
    have u3 : u 3 = 4 := by rw [show (3 : ZMod 7) = 2 + 1 by decide, step, u2]; decide
    have u4 : u 4 = 0 := by rw [show (4 : ZMod 7) = 3 + 1 by decide, step, u3]; decide
    have u5 : u 5 = 3 := by rw [show (5 : ZMod 7) = 4 + 1 by decide, step, u4]; decide
    have u6 : u 6 = 6 := by rw [show (6 : ZMod 7) = 5 + 1 by decide, step, u5]; decide
    have all : ∀ z, u z = 3 * z + 2 := by
      intro z
      have : z = 0 ∨ z = 1 ∨ z = 2 ∨ z = 3 ∨ z = 4 ∨ z = 5 ∨ z = 6 := by revert z; decide
      rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [h0, u1, u2, u3, u4, u5, u6]
    refine ⟨⟨u1, u4, fun z => ?_⟩, step, all⟩
    rw [all]
    revert z
    decide
  · refine mul_inv_eq_iff_eq_mul.2 (Equiv.ext ?_)
    decide

/-! ### Points that stay -/

/-- Drill `dev.grp.small-simple.one-six-eight.eight-points/fixed-points-are-kept`. The answer is yes, for every
group, finite or not, every action, and every subgroup `Q` that fixes exactly the two points `x` and `y`: if
`gQg⁻¹ = Q`, then `g` carries the set `{x, y}` to itself. The explanation: `Q` fixes `gx` and `gy`, each of them
is `x` or `y`, and they are different. -/
theorem fixed_points_are_kept (G X : Type*) [Group G] [MulAction G X] (Q : Subgroup G) (x y : X) (ne : x ≠ y)
    (two : ∀ z : X, (∀ q ∈ Q, q • z = z) ↔ z = x ∨ z = y) (g : G)
    (h : Q.map (MulAut.conj g).toMonoidHom = Q) :
    (fun z => g • z) '' {x, y} = {x, y} ∧ (∀ z : X, (∀ q ∈ Q, q • z = z) → ∀ q ∈ Q, q • g • z = g • z) ∧
      (g • x = x ∨ g • x = y) ∧ (g • y = x ∨ g • y = y) ∧ g • x ≠ g • y := by
  have keep : ∀ z : X, (∀ q ∈ Q, q • z = z) → ∀ q ∈ Q, q • g • z = g • z := fun z hz q hq => by
    rw [← h] at hq
    obtain ⟨r, hr, rfl⟩ := hq
    change (g * r * g⁻¹) • g • z = g • z
    rw [mul_smul, mul_smul, inv_smul_smul, hz r hr]
  have a := (two _).1 (keep x ((two x).2 (.inl rfl)))
  have b := (two _).1 (keep y ((two y).2 (.inr rfl)))
  have d : g • x ≠ g • y := fun k => ne (MulAction.injective g k)
  refine ⟨?_, keep, a, b, d⟩
  rw [Set.image_pair]
  rcases a with a | a <;> rcases b with b | b
  · exact (d (a.trans b.symm)).elim
  · rw [a, b]
  · rw [a, b, Set.pair_comm]
  · exact (d (a.trans b.symm)).elim

instance : Fact (Nat.Prime 7) := ⟨by norm_num⟩

/-- The residues modulo `7` other than `0`. -/
abbrev Nonzero := {z : ZMod 7 // z ≠ 0}

/-- Drill `dev.grp.small-simple.one-six-eight.eight-points/from-one-value`. If a permutation `t` of the non-zero
residues modulo `7` satisfies `t(2z) = t(z)/2` for all `z` and `t(1) = 5`, then `t(2) = 6`, `t(4) = 3`, and
`t(z) = 5/z` for `z = 1, 2, 4`. One half is `4`. There is such a permutation, `z ↦ 5/z`. -/
theorem from_one_value :
    (∀ t : Perm Nonzero, (∀ z w : Nonzero, w.1 = 2 * z.1 → (t w).1 = (t z).1 / 2) →
      (∀ z : Nonzero, z.1 = 1 → (t z).1 = 5) →
        (∀ z : Nonzero, z.1 = 2 → (t z).1 = 6) ∧ (∀ z : Nonzero, z.1 = 4 → (t z).1 = 3) ∧
        ∀ z : Nonzero, z.1 = 1 ∨ z.1 = 2 ∨ z.1 = 4 → (t z).1 = 5 / z.1) ∧
    (1 / 2 : ZMod 7) = 4 ∧
    ∃ t : Perm Nonzero, (∀ z, (t z).1 = 5 / z.1) ∧ ∀ z w : Nonzero, w.1 = 2 * z.1 → (t w).1 = (t z).1 / 2 := by
  refine ⟨fun t h h1 => ?_, by decide +kernel, ?_⟩
  · have a1 := h1 ⟨1, by decide⟩ rfl
    have a2 : (t ⟨2, by decide⟩).1 = 6 := by
      rw [h ⟨1, by decide⟩ ⟨2, by decide⟩ (by decide), a1]; decide +kernel
    have a4 : (t ⟨4, by decide⟩).1 = 3 := by
      rw [h ⟨2, by decide⟩ ⟨4, by decide⟩ (by decide), a2]; decide +kernel
    refine ⟨?_, ?_, ?_⟩
    · rintro ⟨_, _⟩ rfl; exact a2
    · rintro ⟨_, _⟩ rfl; exact a4
    · rintro ⟨_, _⟩ (rfl | rfl | rfl)
      · rw [a1]
        change (5 : ZMod 7) = 5 / 1
        decide +kernel
      · rw [a2]
        change (6 : ZMod 7) = 5 / 2
        decide +kernel
      · rw [a4]
        change (3 : ZMod 7) = 5 / 4
        decide +kernel
  · have back : ∀ z : ZMod 7, z ≠ 0 → 5 / (5 / z) = z := by decide +kernel
    have five : ∀ z : ZMod 7, z ≠ 0 → 5 / z ≠ 0 := by decide +kernel
    refine ⟨⟨fun z => ⟨5 / z.1, five _ z.2⟩, fun z => ⟨5 / z.1, five _ z.2⟩, fun z => Subtype.ext (back _ z.2),
      fun z => Subtype.ext (back _ z.2)⟩, fun z => rfl, ?_⟩
    rintro ⟨z, hz⟩ ⟨_, _⟩ rfl
    change 5 / (2 * z) = 5 / z / 2
    rw [div_div, mul_comm]

/-! ### How large are the normalisers? -/

/-- The group of the permutations of five things. -/
abbrev Five := Perm (Fin 5)

/-- It has `120` elements. -/
theorem card_five : Nat.card Five = 120 := by
  rw [Nat.card_eq_fintype_card, Fintype.card_perm]; rfl

/-- The powers of `2`, `3` and `5` in `120`. -/
theorem powers_five : (Nat.card Five).factorization 2 = 3 ∧ (Nat.card Five).factorization 3 = 1 ∧
    (Nat.card Five).factorization 5 = 1 := by
  rw [card_five]
  refine ⟨?_, ?_, ?_⟩
  · rw [show 120 = 2 ^ 3 * 15 by norm_num, Nat.factorization_mul (by norm_num) (by norm_num), add_apply,
      Nat.prime_two.factorization_pow, Finsupp.single_eq_same, Nat.factorization_eq_zero_of_not_dvd (by norm_num)]
  · rw [show 120 = 3 * 40 by norm_num, Nat.factorization_mul (by norm_num) (by norm_num), add_apply,
      Nat.prime_three.factorization_self, Nat.factorization_eq_zero_of_not_dvd (by norm_num)]
  · rw [show 120 = 5 * 24 by norm_num, Nat.factorization_mul (by norm_num) (by norm_num), add_apply,
      Nat.prime_five.factorization_self, Nat.factorization_eq_zero_of_not_dvd (by norm_num)]

/-- The permutations of `0, 1, 2, 3, 4` that commute with `(0 1)(2 3)`. -/
def square : Subgroup Five := centralizer {swap 0 1 * swap 2 3}

/-- Membership as an equation that can be decided. -/
theorem mem_square (x : Five) : x ∈ square ↔ x * (swap 0 1 * swap 2 3) = swap 0 1 * swap 2 3 * x :=
  mem_centralizer_singleton_iff

/-- There are eight of them. -/
theorem card_square : Nat.card square = 8 := by
  have e : (square : Set Five) = {x : Five | x * (swap 0 1 * swap 2 3) = swap 0 1 * swap 2 3 * x} :=
    Set.ext mem_square
  change (square : Set Five).ncard = 8
  rw [e, Set.ncard_eq_toFinset_card']
  decide +kernel

/-- This subgroup is its own normaliser. -/
theorem normalizer_square : normalizer (square : Set Five) = square := by
  refine le_antisymm (fun g hg => ?_) le_normalizer
  have k : ∀ g : Five, (∀ h ∈ [swap 0 1, swap 0 2 * swap 1 3],
      g * h * g⁻¹ * (swap 0 1 * swap 2 3) = swap 0 1 * swap 2 3 * (g * h * g⁻¹)) →
      g * (swap 0 1 * swap 2 3) = swap 0 1 * swap 2 3 * g := by decide +kernel
  refine (mem_square g).2 (k g fun h hh => (mem_square _).1 ((mem_normalizer_iff.1 hg h).1 ((mem_square h).2 ?_)))
  revert h
  decide +kernel

/-- The numbers of Sylow subgroups of the group of the permutations of five things. -/
theorem numbers_five : Nat.card (Sylow 2 Five) = 15 ∧ Nat.card (Sylow 3 Five) = 10 ∧
    Nat.card (Sylow 5 Five) = 6 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
  obtain ⟨f2, f3, f5⟩ := powers_five
  refine ⟨?_, ?_, ?_⟩
  · let S : Sylow 2 Five := Sylow.ofCard square (by rw [card_square, f2]; rfl)
    have e : normalizer (S : Set Five) = square := normalizer_square
    have m := square.card_mul_index
    rw [card_square, card_five] at m
    rw [S.card_eq_index_normalizer, e]
    omega
  · have el := elements_of_order (G := Five) 3
    have e : {x : Five | orderOf x = 3} = {x : Five | x * (x * x) = 1 ∧ x ≠ 1} := by
      ext x
      rw [Set.mem_ofPred_eq, orderOf_eq_prime_iff, pow_succ', pow_two]
      rfl
    have n : {x : Five | x * (x * x) = 1 ∧ x ≠ 1}.ncard = 20 := by
      rw [Set.ncard_eq_toFinset_card']
      decide +kernel
    rw [e, n, (prime_left f3).1] at el
    omega
  · have el := elements_of_order (G := Five) 5
    have e : {x : Five | orderOf x = 5} = {x : Five | x * (x * (x * (x * x))) = 1 ∧ x ≠ 1} := by
      ext x
      rw [Set.mem_ofPred_eq, orderOf_eq_prime_iff, pow_succ', pow_succ', pow_succ', pow_two]
      rfl
    have n : {x : Five | x * (x * (x * (x * x))) = 1 ∧ x ≠ 1}.ncard = 24 := by
      rw [Set.ncard_eq_toFinset_card']
      decide +kernel
    rw [e, n, (prime_left f5).1] at el
    omega

/-- Drill `dev.grp.small-simple.one-six-eight.eight-points/normalisers-in-s5`. The group of all permutations of five
things has `120` elements, and `15`, `10` and `6` Sylow subgroups for the primes `2`, `3` and `5`. The normaliser of
every one of them has `8`, `12` and `20` elements, and for the prime `2` it is the Sylow subgroup itself. In every
finite group the number of Sylow subgroups is the index of the normaliser of each. -/
theorem normalisers_in_s5 :
    (Nat.card (Perm (Fin 5)) = 120 ∧ Nat.card (Sylow 2 (Perm (Fin 5))) = 15 ∧
      Nat.card (Sylow 3 (Perm (Fin 5))) = 10 ∧ Nat.card (Sylow 5 (Perm (Fin 5))) = 6) ∧
    (∀ S : Sylow 2 (Perm (Fin 5)), Nat.card (normalizer (S : Set (Perm (Fin 5)))) = 8 ∧
      normalizer (S : Set (Perm (Fin 5))) = S) ∧
    (∀ S : Sylow 3 (Perm (Fin 5)), Nat.card (normalizer (S : Set (Perm (Fin 5)))) = 12) ∧
    (∀ S : Sylow 5 (Perm (Fin 5)), Nat.card (normalizer (S : Set (Perm (Fin 5)))) = 20) ∧
    ∀ (G : Type*) [Group G] [Finite G] (p : ℕ) [Fact p.Prime] (S : Sylow p G),
      Nat.card (Sylow p G) = (normalizer (S : Set G)).index := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
  obtain ⟨n2, n3, n5⟩ := numbers_five
  have key : ∀ (q : ℕ) [Fact q.Prime] (S : Sylow q Five),
      Nat.card (normalizer (S : Set Five)) * Nat.card (Sylow q Five) = 120 := fun q _ S => by
    rw [S.card_eq_index_normalizer, card_mul_index, card_five]
  refine ⟨⟨card_five, n2, n3, n5⟩, fun S => ?_, fun S => ?_, fun S => ?_,
    fun G _ _ p _ S => S.card_eq_index_normalizer⟩
  · have k := key 2 S
    rw [n2] at k
    have e : Nat.card (normalizer (S : Set Five)) = 8 := by omega
    have cS : Nat.card S = 8 := by rw [S.card_eq_multiplicity, powers_five.1]; rfl
    exact ⟨e, (eq_of_le_of_card_ge le_normalizer (e.trans cS.symm).le).symm⟩
  · have k := key 3 S
    rw [n3] at k
    have e : Nat.card (normalizer (S : Set Five)) = 12 := by omega
    exact e
  · have k := key 5 S
    rw [n5] at k
    have e : Nat.card (normalizer (S : Set Five)) = 20 := by omega
    exact e

end Arche.Drills.Items.EightPoints
