import Mathlib.GroupTheory.Index
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.GroupTheory.Perm.Cycle.Concrete
import Mathlib.GroupTheory.SpecificGroups.Alternating
import Mathlib.GroupTheory.SpecificGroups.Dihedral
import Mathlib.Algebra.Order.Positive.Field
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.Tactic

/-!
Certificates for the drills of
`library/drills/dev.grp.cosets.index-two.one-other-coset.yaml`.

`H.index` is the number of left cosets of `H`, and `0` when there are infinitely many. The index of
`K ∩ H` in `K` is `(K ⊓ H).relIndex K`. The points `1, 2, 3, …` of a permutation are `0, 1, 2, …`,
and the products `f * g` of permutations are read from right to left. In `DihedralGroup 4`, the
eight symmetries of a square, `r i` are the rotations and `sr i` the reflections. In a group written
with a plus sign `AddSubgroup` stands for `Subgroup`.
-/

set_option autoImplicit false

namespace Arche.Drills.Items.OneOtherCoset

/-! ### Shared -/

section Shared

variable {G : Type*} [Group G]

/-- Two different subgroups of index `2` meet in a subgroup of index `4`. -/
theorem two_halves (H K : Subgroup G) (hH : H.index = 2) (hK : K.index = 2) (ne : H ≠ K) :
    (H ⊓ K).index = 4 := by
  have t := Subgroup.relIndex_mul_index (inf_le_right : H ⊓ K ≤ K)
  have b : (H ⊓ K).index ≤ H.index * K.index := Subgroup.index_inf_le
  have n0 : (H ⊓ K).index ≠ 0 := Subgroup.index_inf_ne_zero (by omega) (by omega)
  rw [hK] at t
  have n1 : (H ⊓ K).relIndex K ≠ 1 := by
    intro h
    have le : K ≤ H := (Subgroup.relIndex_eq_one.1 h).trans inf_le_left
    have t' := Subgroup.relIndex_mul_index le
    rw [hH, hK] at t'
    exact ne (le_antisymm (Subgroup.relIndex_eq_one.1 (by omega)) le)
  rw [hH, hK] at b
  omega

/-- The subgroup `{e, s}` for an element `s` with `s² = e`. -/
def pair (s : G) (hs : s * s = 1) : Subgroup G where
  carrier := {1, s}
  one_mem' := Or.inl rfl
  mul_mem' := by
    rintro x y (rfl | rfl) (rfl | rfl) <;> simp [hs]
  inv_mem' := by
    rintro x (rfl | rfl)
    · simp
    · exact Or.inr (inv_eq_of_mul_eq_one_left hs)

theorem mem_pair (s : G) (hs : s * s = 1) (x : G) : x ∈ pair s hs ↔ x = 1 ∨ x = s := Iff.rfl

theorem card_pair (s : G) (hs : s * s = 1) (h : s ≠ 1) : Nat.card (pair s hs) = 2 := by
  change ({1, s} : Set G).ncard = 2
  exact Set.ncard_pair h.symm

/-- `gHg⁻¹ = H` for a subgroup of index `2`. -/
theorem fixed (H : Subgroup G) (h : H.index = 2) (g : G) :
    (fun x => g * x * g⁻¹) '' (H : Set G) = H := by
  have n := Subgroup.normal_of_index_eq_two h
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact n.conj_mem y hy g
  · intro hx
    exact ⟨g⁻¹ * x * g, by simpa using n.conj_mem x hx g⁻¹, by group⟩

end Shared

/-! ### Left against right -/

/-- The elements `a` with `aH = Ha`, for a finite set `H`. -/
def agree {G : Type*} [Group G] [Fintype G] [DecidableEq G] (H : Finset G) : Finset G :=
  Finset.univ.filter fun a => H.image (fun h => a * h) = H.image (fun h => h * a)

/-- The elements `a` with `a + H = H + a`, for a finite set `H` in a group written with a plus
sign. -/
def addAgree {G : Type*} [AddGroup G] [Fintype G] [DecidableEq G] (H : Finset G) : Finset G :=
  Finset.univ.filter fun a => H.image (fun h => a + h) = H.image (fun h => h + a)

/-- Drill `dev.grp.cosets.index-two.one-other-coset/how-often-left-is-right`. The numbers of
elements `a` with `aH = Ha` are `2`, `6`, `4` (for each of the four reflections `s`) and `12`. In
the first group these are the elements of `H`; `(1 3)H` contains `(1 2 3)` and not `(1 3 2)`, and
`H(1 3)` contains `(1 3 2)` and not `(1 2 3)`. The second subgroup is the group of even
permutations, of index `2`. In the third group `aH = Ha` says that `as = sa`, and this holds for
`e, s, r², r²s` and nothing else. The last subgroup is that of the multiples of `4`; it has index
`4`. The second and the last are normal. -/
theorem how_often_left_is_right :
    ((agree ({1, c[0, 1]} : Finset (Equiv.Perm (Fin 3)))).card = 2 ∧
      (agree ({1, c[0, 1, 2], c[0, 2, 1]} : Finset (Equiv.Perm (Fin 3)))).card = 6 ∧
      (∀ i : ZMod 4, (agree ({1, .sr i} : Finset (DihedralGroup 4))).card = 4) ∧
      (addAgree ({0, 4, 8} : Finset (ZMod 12))).card = 12) ∧
    (agree ({1, c[0, 1]} : Finset (Equiv.Perm (Fin 3))) = {1, c[0, 1]} ∧
      (c[0, 2] * c[0, 1] : Equiv.Perm (Fin 3)) = c[0, 1, 2] ∧
      (c[0, 1] * c[0, 2] : Equiv.Perm (Fin 3)) = c[0, 2, 1] ∧
      c[0, 2, 1] ∉ ({1, c[0, 1]} : Finset (Equiv.Perm (Fin 3))).image (fun h => c[0, 2] * h) ∧
      c[0, 1, 2] ∉ ({1, c[0, 1]} : Finset (Equiv.Perm (Fin 3))).image (fun h => h * c[0, 2])) ∧
    (((alternatingGroup (Fin 3) : Set (Equiv.Perm (Fin 3))) = {1, c[0, 1, 2], c[0, 2, 1]}) ∧
      (alternatingGroup (Fin 3)).index = 2 ∧ (alternatingGroup (Fin 3)).Normal) ∧
    (∀ i : ZMod 4, (∀ a : DihedralGroup 4, a ∈ agree ({1, .sr i} : Finset (DihedralGroup 4)) ↔
        a * .sr i = .sr i * a) ∧
      agree ({1, .sr i} : Finset (DihedralGroup 4)) = {1, .sr i, .r 1 ^ 2, .r 1 ^ 2 * .sr i}) ∧
    ((AddSubgroup.zmultiples (4 : ZMod 12) : Set (ZMod 12)) = {0, 4, 8} ∧
      (AddSubgroup.zmultiples (4 : ZMod 12)).index = 4 ∧
      (AddSubgroup.zmultiples (4 : ZMod 12)).Normal) := by
  have z : (AddSubgroup.zmultiples (4 : ZMod 12) : Set (ZMod 12)) = {0, 4, 8} := by
    ext x
    rw [SetLike.mem_coe, ← mem_multiples_iff_mem_zmultiples, mem_multiples_iff_mem_range_addOrderOf]
    have o : addOrderOf (4 : ZMod 12) = 3 := addOrderOf_eq_prime (by decide) (by decide)
    rw [o]
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    revert x; decide
  refine ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩,
    ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩,
    ⟨?_, alternatingGroup.index_eq_two, inferInstance⟩, by decide +kernel, z, ?_, inferInstance⟩
  · ext x
    rw [SetLike.mem_coe, Equiv.Perm.mem_alternatingGroup]
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    revert x; decide +kernel
  · have c := (AddSubgroup.zmultiples (4 : ZMod 12)).card_mul_index
    rw [Nat.card_zmultiples, addOrderOf_eq_prime (p := 3) (by decide) (by decide),
      Nat.card_zmod] at c
    omega

/-! ### Even and odd factors -/

/-- A product lies in a subgroup of index `2` exactly when an even number of its factors lie
outside. -/
theorem count_outside {G : Type*} [Group G] (H : Subgroup G) (hH : H.index = 2)
    [DecidablePred (· ∈ H)] (l : List G) :
    l.prod ∈ H ↔ Even (l.countP fun x => decide (x ∉ H)) := by
  induction l with
  | nil => simp
  | cons x l ih =>
    rw [List.prod_cons, Subgroup.mul_mem_iff_of_index_two hH, ih, List.countP_cons]
    by_cases hx : x ∈ H
    · simp [hx]
    · simp [hx, Nat.even_add_one]

/-- Drill `dev.grp.cosets.index-two.one-other-coset/count-the-odd-factors`. Let `H` have index `2`
in any group, `a ∈ H`, `b ∉ H`, `c ∉ H`. Then `bac`, `bab⁻¹` and `b⁻¹c` lie in `H`, and `abcb` and
`b³a` do not. In general a product lies in `H` exactly when an even number of its factors lie
outside `H`, and `x⁻¹` lies in `H` exactly when `x` does. Such `H`, `a`, `b`, `c` exist. -/
theorem count_the_odd_factors :
    (∀ (G : Type*) [Group G] (H : Subgroup G) (a b c : G), H.index = 2 → a ∈ H → b ∉ H → c ∉ H →
      b * a * c ∈ H ∧ b * a * b⁻¹ ∈ H ∧ a * b * c * b ∉ H ∧ b⁻¹ * c ∈ H ∧ b ^ 3 * a ∉ H) ∧
    (∀ (G : Type*) [Group G] (H : Subgroup G) [DecidablePred (· ∈ H)], H.index = 2 →
      (∀ l : List G, l.prod ∈ H ↔ Even (l.countP fun x => decide (x ∉ H))) ∧
      ∀ x : G, x⁻¹ ∈ H ↔ x ∈ H) ∧
    (∃ (G : Type) (_ : Group G) (H : Subgroup G) (a b c : G),
      H.index = 2 ∧ a ∈ H ∧ b ∉ H ∧ c ∉ H) := by
  refine ⟨fun G _ H a b c h ha hb hc => ?_,
    fun G _ H _ h => ⟨count_outside H h, fun x => inv_mem_iff⟩,
    Equiv.Perm (Fin 3), inferInstance, alternatingGroup (Fin 3), 1, c[0, 1], c[0, 1],
    alternatingGroup.index_eq_two, one_mem _, ?_, ?_⟩
  · simp only [pow_succ, pow_zero, one_mul, Subgroup.mul_mem_iff_of_index_two h, inv_mem_iff]
    tauto
  all_goals rw [Equiv.Perm.mem_alternatingGroup]; decide +kernel

/-- The product of two residues modulo `2`, written as a product. -/
abbrev V : Type := Multiplicative (ZMod 2 × ZMod 2)

theorem index_pair_V (s : V) (h : s ≠ 1) : (pair s (by revert s; decide)).index = 2 := by
  have c := (pair s (by revert s; decide)).card_mul_index
  have v : Nat.card V = 4 := by rw [Nat.card_eq_fintype_card]; rfl
  rw [card_pair _ _ h, v] at c
  omega

/-- Drill `dev.grp.cosets.index-two.one-other-coset/conjugate-halves`. In no group are there two
different subgroups `H` and `K` of index `2` with `K = gHg⁻¹`. A subgroup of index `2` is normal,
and `gHg⁻¹ = H` for every `g`. A group can have several subgroups of index `2`. -/
theorem conjugate_halves :
    (∀ (G : Type*) [Group G], ¬ ∃ (H K : Subgroup G) (g : G), H.index = 2 ∧ K.index = 2 ∧ H ≠ K ∧
      (K : Set G) = (fun x => g * x * g⁻¹) '' (H : Set G)) ∧
    (∀ (G : Type*) [Group G] (H : Subgroup G), H.index = 2 →
      H.Normal ∧ ∀ g : G, (fun x => g * x * g⁻¹) '' (H : Set G) = H) ∧
    (∃ H K : Subgroup V, H.index = 2 ∧ K.index = 2 ∧ H ≠ K) := by
  refine ⟨?_, fun G _ H h => ⟨Subgroup.normal_of_index_eq_two h, fixed H h⟩,
    pair (.ofAdd (1, 0)) (by decide), pair (.ofAdd (0, 1)) (by decide),
    index_pair_V _ (by decide), index_pair_V _ (by decide), fun e => ?_⟩
  · rintro G _ ⟨H, K, g, hH, -, ne, e⟩
    exact ne (SetLike.coe_injective (by rw [e, fixed H hH]))
  · have : (.ofAdd (1, 0) : V) ∈ pair (.ofAdd (0, 1) : V) (by decide) := e ▸ Or.inr rfl
    rw [mem_pair] at this
    revert this; decide

/-! ### No room for a half -/

/-- If every element is a square, no subgroup has index `2`. -/
@[to_additive no_half_add /-- If every element is twice some element, no subgroup has index `2`. -/]
theorem no_half {G : Type*} [Group G] (h : ∀ x : G, ∃ y : G, y * y = x) (H : Subgroup G) :
    H.index ≠ 2 := by
  intro hH
  have t : H = ⊤ := by
    rw [eq_top_iff]
    intro x _
    obtain ⟨y, rfl⟩ := h x
    exact Subgroup.mul_self_mem_of_index_two hH y
  rw [t, Subgroup.index_top] at hH
  omega

/-- The positive numbers among the real numbers other than `0`. -/
def positive : Subgroup ℝˣ where
  carrier := {x | 0 < (x : ℝ)}
  one_mem' := by simp
  mul_mem' := by
    intro x y hx hy
    change 0 < ((x * y : ℝˣ) : ℝ)
    rw [Units.val_mul]; exact mul_pos hx hy
  inv_mem' := by
    intro x hx
    change 0 < ((x⁻¹ : ℝˣ) : ℝ)
    rw [Units.val_inv_eq_inv_val]; exact inv_pos.2 hx

/-- Drill `dev.grp.cosets.index-two.one-other-coset/no-half-at-all`. Options 0, 2, 4: the residues
modulo `15`, the rational numbers under addition, and the positive real numbers under
multiplication have no subgroup of index `2`. Options 1 and 3 have one: the even integers in `ℤ`,
and the positive numbers among the real numbers other than `0`. In any group in which every element
is a square there is no subgroup of index `2`. Modulo `15`, `x = 2 · 8x`; a rational number is
twice its half; a positive real number is the square of a positive one. -/
theorem no_half_at_all :
    ((¬ ∃ H : AddSubgroup (ZMod 15), H.index = 2) ∧ (∃ H : AddSubgroup ℤ, H.index = 2) ∧
      (¬ ∃ H : AddSubgroup ℚ, H.index = 2) ∧ (∃ H : Subgroup ℝˣ, H.index = 2) ∧
      (¬ ∃ H : Subgroup {x : ℝ // 0 < x}, H.index = 2)) ∧
    (∀ (G : Type*) [Group G], (∀ x : G, ∃ y : G, y * y = x) → ∀ H : Subgroup G, H.index ≠ 2) ∧
    ((∀ x : ZMod 15, x = 2 * (8 * x)) ∧ (∀ x : ℚ, x / 2 + x / 2 = x) ∧
      ∀ x : {x : ℝ // 0 < x}, ∃ y : {x : ℝ // 0 < x}, y * y = x) ∧
    ((AddSubgroup.zmultiples (2 : ℤ)).index = 2 ∧
      (∀ x : ℤ, x ∈ AddSubgroup.zmultiples (2 : ℤ) ↔ Even x) ∧ positive.index = 2 ∧
      ∀ x : ℝˣ, x ∈ positive ↔ 0 < (x : ℝ)) := by
  have fifteen : ∀ x : ZMod 15, x = 2 * (8 * x) := by decide
  have root : ∀ x : {x : ℝ // 0 < x}, ∃ y : {x : ℝ // 0 < x}, y * y = x := fun x =>
    ⟨⟨√x, Real.sqrt_pos.2 x.2⟩, Subtype.ext (Real.mul_self_sqrt x.2.le)⟩
  have even : (AddSubgroup.zmultiples (2 : ℤ)).index = 2 := Int.index_zmultiples 2
  have pos : positive.index = 2 := by
    rw [Subgroup.index_eq_two_iff_exists_notMem_and]
    refine ⟨-1, fun h => ?_, fun b => ?_⟩
    · have h' : 0 < (((-1 : ℝˣ)) : ℝ) := h
      norm_num at h'
    · rcases lt_or_gt_of_ne b.ne_zero with h | h
      · left
        change 0 < ((b * -1 : ℝˣ) : ℝ)
        simpa using h
      · exact Or.inr h
  refine ⟨⟨?_, ⟨_, even⟩, ?_, ⟨_, pos⟩, ?_⟩, fun G _ => no_half, ⟨fifteen, fun x => by ring, root⟩,
    even, fun x => ?_, pos, fun x => Iff.rfl⟩
  · rintro ⟨H, h⟩
    exact no_half_add (fun x => ⟨8 * x, by rw [← two_mul, ← fifteen]⟩) H h
  · rintro ⟨H, h⟩
    exact no_half_add (fun x => ⟨x / 2, by ring⟩) H h
  · rintro ⟨H, h⟩
    exact no_half root H h
  · rw [Int.mem_zmultiples_iff, even_iff_two_dvd]

/-! ### What a subgroup sees -/

/-- The odd permutations among the powers of `σ`. -/
def oddPowers {α : Type*} [Fintype α] [DecidableEq α] (σ : Equiv.Perm α) : Set (Equiv.Perm α) :=
  {τ | τ ∈ Subgroup.zpowers σ ∧ Equiv.Perm.sign τ = -1}

theorem oddPowers_even {α : Type*} [Fintype α] [DecidableEq α] (σ : Equiv.Perm α)
    (h : Equiv.Perm.sign σ = 1) : (oddPowers σ).ncard = 0 := by
  rw [Set.ncard_eq_zero, Set.eq_empty_iff_forall_notMem]
  rintro τ ⟨ht, s⟩
  obtain ⟨n, rfl⟩ := Subgroup.mem_zpowers_iff.1 ht
  rw [map_zpow, h, one_zpow] at s
  revert s; decide

theorem oddPowers_odd {α : Type*} [Fintype α] [DecidableEq α] (σ : Equiv.Perm α)
    (h : Equiv.Perm.sign σ = -1) : 2 * (oddPowers σ).ncard = orderOf σ := by
  have mem : ∀ {τ}, τ ∈ Subgroup.zpowers σ → σ * τ ∈ Subgroup.zpowers σ := fun ht =>
    Subgroup.mul_mem _ (Subgroup.mem_zpowers σ) ht
  have split : (Subgroup.zpowers σ : Set (Equiv.Perm α)) =
      oddPowers σ ∪ (fun τ => σ * τ) '' oddPowers σ := by
    ext τ
    constructor
    · intro ht
      rcases Int.units_eq_one_or (Equiv.Perm.sign τ) with s | s
      · exact Or.inr ⟨σ⁻¹ * τ, ⟨Subgroup.mul_mem _ (inv_mem (Subgroup.mem_zpowers σ)) ht, by
          rw [map_mul, Equiv.Perm.sign_inv, h, s, mul_one]⟩, mul_inv_cancel_left σ τ⟩
      · exact Or.inl ⟨ht, s⟩
    · rintro (⟨ht, -⟩ | ⟨ρ, ⟨hr, -⟩, rfl⟩)
      · exact ht
      · exact mem hr
  have dis : Disjoint (oddPowers σ) ((fun τ => σ * τ) '' oddPowers σ) := by
    rw [Set.disjoint_left]
    rintro _ ⟨-, s⟩ ⟨ρ, ⟨-, s'⟩, rfl⟩
    simp only [map_mul, h, s'] at s
    revert s; decide
  rw [← Nat.card_zpowers]
  change _ = (Subgroup.zpowers σ : Set (Equiv.Perm α)).ncard
  rw [split, Set.ncard_union_eq dis, Set.ncard_image_of_injective _ (mul_right_injective σ),
    two_mul]

/-- Drill `dev.grp.cosets.index-two.one-other-coset/odd-powers`. The numbers of different odd
powers are `2`, `0`, `3`, `0`. For every permutation of a finite set: if it is even, all its powers
are even, and if it is odd, exactly half of its powers are odd. A cycle that moves `k` points is
odd exactly when `k` is even. The first and the third permutation are odd and have `4` and `6`
powers; the other two are even. The second is a product of two even cycles, the last of two odd
ones. The four permutations are
taken as permutations of six points. -/
theorem odd_powers :
    ((oddPowers (c[0, 1, 2, 3] : Equiv.Perm (Fin 6))).ncard = 2 ∧
      (oddPowers (c[0, 1, 2] * c[3, 4, 5] : Equiv.Perm (Fin 6))).ncard = 0 ∧
      (oddPowers (c[0, 1, 2, 3, 4, 5] : Equiv.Perm (Fin 6))).ncard = 3 ∧
      (oddPowers (c[0, 1] * c[2, 3, 4, 5] : Equiv.Perm (Fin 6))).ncard = 0) ∧
    (∀ (α : Type*) [Fintype α] [DecidableEq α] (σ : Equiv.Perm α),
      (Equiv.Perm.sign σ = 1 → ∀ τ ∈ Subgroup.zpowers σ, Equiv.Perm.sign τ = 1) ∧
      (Equiv.Perm.sign σ = -1 → 2 * (oddPowers σ).ncard = Nat.card (Subgroup.zpowers σ)) ∧
      (σ.IsCycle → (Equiv.Perm.sign σ = -1 ↔ Even σ.supportFinset.card))) ∧
    (Equiv.Perm.sign (c[0, 1, 2, 3] : Equiv.Perm (Fin 6)) = -1 ∧
      Nat.card (Subgroup.zpowers (c[0, 1, 2, 3] : Equiv.Perm (Fin 6))) = 4 ∧
      Equiv.Perm.sign (c[0, 1, 2, 3, 4, 5] : Equiv.Perm (Fin 6)) = -1 ∧
      Nat.card (Subgroup.zpowers (c[0, 1, 2, 3, 4, 5] : Equiv.Perm (Fin 6))) = 6 ∧
      Equiv.Perm.sign (c[0, 1, 2] : Equiv.Perm (Fin 6)) = 1 ∧
      Equiv.Perm.sign (c[3, 4, 5] : Equiv.Perm (Fin 6)) = 1 ∧
      Equiv.Perm.sign (c[0, 1] : Equiv.Perm (Fin 6)) = -1 ∧
      Equiv.Perm.sign (c[2, 3, 4, 5] : Equiv.Perm (Fin 6)) = -1) := by
  have s4 : Equiv.Perm.sign (c[0, 1, 2, 3] : Equiv.Perm (Fin 6)) = -1 := by decide +kernel
  have s6 : Equiv.Perm.sign (c[0, 1, 2, 3, 4, 5] : Equiv.Perm (Fin 6)) = -1 := by decide +kernel
  have o4 : orderOf (c[0, 1, 2, 3] : Equiv.Perm (Fin 6)) = 4 :=
    (orderOf_eq_iff (by norm_num)).2 (by decide +kernel)
  have o6 : orderOf (c[0, 1, 2, 3, 4, 5] : Equiv.Perm (Fin 6)) = 6 :=
    (orderOf_eq_iff (by norm_num)).2 (by decide +kernel)
  have n4 := oddPowers_odd _ s4
  have n6 := oddPowers_odd _ s6
  rw [o4] at n4
  rw [o6] at n6
  refine ⟨⟨by omega, oddPowers_even _ (by decide +kernel), by omega,
    oddPowers_even _ (by decide +kernel)⟩,
    fun α _ _ σ => ⟨fun h τ ht => ?_, fun h => ?_, fun h => ?_⟩,
    s4, by rw [Nat.card_zpowers, o4], s6, by rw [Nat.card_zpowers, o6], by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel⟩
  · obtain ⟨n, rfl⟩ := Subgroup.mem_zpowers_iff.1 ht
    rw [map_zpow, h, one_zpow]
  · rw [oddPowers_odd σ h, Nat.card_zpowers]
  · rw [h.sign]
    rcases Nat.even_or_odd σ.supportFinset.card with e | o
    · rw [e.neg_one_pow]; simp only [e]
    · rw [o.neg_one_pow]
      simp only [neg_neg, Nat.not_even_iff_odd.2 o, iff_false]
      decide +revert

/-- `[K : K ∩ H]` is the number of left cosets of `H` that contain an element of `K`. -/
theorem cosets_met {G : Type*} [Group G] (H K : Subgroup G) :
    (K ⊓ H).relIndex K = {q : G ⧸ H | ∃ k ∈ K, (k : G ⧸ H) = q}.ncard := by
  rw [Subgroup.inf_relIndex_left]
  have e : QuotientGroup.leftRel (H.subgroupOf K) =
      Setoid.ker (fun k : K => ((k : G) : G ⧸ H)) := by
    ext x y
    rw [QuotientGroup.leftRel_apply, Setoid.ker_def, QuotientGroup.eq, Subgroup.mem_subgroupOf]
    rfl
  have r : {q : G ⧸ H | ∃ k ∈ K, (k : G ⧸ H) = q} = Set.range (fun k : K => ((k : G) : G ⧸ H)) := by
    ext q; simp
  rw [r]
  change Nat.card (Quotient (QuotientGroup.leftRel (H.subgroupOf K))) = Nat.card _
  rw [e]
  exact Nat.card_congr (Setoid.quotientKerEquivRange _)

/-- Drill `dev.grp.cosets.index-two.one-other-coset/at-index-three`. If `H` has index `3` in any
group and `K` is any subgroup, then the index of `K ∩ H` in `K` is `1`, `2` or `3`, and so not `4`
or `6`. It is the number of left cosets of `H` that contain an element of `K`, since `k` and `k'`
lie in the same left coset of `K ∩ H` exactly when `kH = k'H`. All three numbers occur among the
permutations of `1, 2, 3` with `H = {e, (1 2)}`: `1` for `K = H`, and also for `K = {e}`, which is
different from `H`; `2` for `K = {e, (1 3)}`; and `3` for the whole group. -/
theorem at_index_three :
    (∀ (G : Type*) [Group G] (H K : Subgroup G), H.index = 3 →
      ((K ⊓ H).relIndex K = 1 ∨ (K ⊓ H).relIndex K = 2 ∨ (K ⊓ H).relIndex K = 3) ∧
      (K ⊓ H).relIndex K ≠ 4 ∧ (K ⊓ H).relIndex K ≠ 6) ∧
    (∀ (G : Type*) [Group G] (H K : Subgroup G),
      (K ⊓ H).relIndex K = {q : G ⧸ H | ∃ k ∈ K, (k : G ⧸ H) = q}.ncard ∧
      ∀ k ∈ K, ∀ k' ∈ K, (k : G ⧸ K ⊓ H) = k' ↔ (k : G ⧸ H) = k') ∧
    (∃ H K : Subgroup (Equiv.Perm (Fin 3)),
      (H : Set (Equiv.Perm (Fin 3))) = {1, c[0, 1]} ∧
      (K : Set (Equiv.Perm (Fin 3))) = {1, c[0, 2]} ∧
      H.index = 3 ∧ (H ⊓ H).relIndex H = 1 ∧ (K ⊓ H).relIndex K = 2 ∧ (⊤ ⊓ H).relIndex ⊤ = 3 ∧
      H ≠ ⊥ ∧ (⊥ ⊓ H).relIndex ⊥ = 1) := by
  refine ⟨fun G _ H K h => ?_, fun G _ H K => ⟨cosets_met H K, fun k hk k' hk' => ?_⟩,
    pair c[0, 1] (by decide +kernel), pair c[0, 2] (by decide +kernel), rfl, rfl, ?_⟩
  · have n0 : H.relIndex ⊤ ≠ 0 := by rw [Subgroup.relIndex_top_right]; omega
    have le := Subgroup.relIndex_le_of_le_right (le_top : K ≤ ⊤) n0
    have ne : H.relIndex K ≠ 0 := fun e => n0 (Subgroup.relIndex_eq_zero_of_le_right le_top e)
    rw [Subgroup.relIndex_top_right] at le
    rw [Subgroup.inf_relIndex_left]
    omega
  · rw [QuotientGroup.eq, QuotientGroup.eq, Subgroup.mem_inf]
    exact and_iff_right (K.mul_mem (K.inv_mem hk) hk')
  · have six : Nat.card (Equiv.Perm (Fin 3)) = 6 := by
      rw [Nat.card_eq_fintype_card, Fintype.card_perm]; rfl
    have c1 := card_pair (c[0, 1] : Equiv.Perm (Fin 3)) (by decide +kernel) (by decide +kernel)
    have c2 := card_pair (c[0, 2] : Equiv.Perm (Fin 3)) (by decide +kernel) (by decide +kernel)
    have i := (pair (c[0, 1] : Equiv.Perm (Fin 3)) (by decide +kernel)).card_mul_index
    rw [c1, six] at i
    refine ⟨by omega, by rw [inf_idem, Subgroup.relIndex_self], ?_, ?_, fun e => ?_, ?_⟩
    · have b : pair (c[0, 2] : Equiv.Perm (Fin 3)) (by decide +kernel) ⊓
          pair (c[0, 1] : Equiv.Perm (Fin 3)) (by decide +kernel) = ⊥ := by
        rw [eq_bot_iff]
        rintro x ⟨h1, h2⟩
        rcases (mem_pair _ _ x).1 h1 with rfl | rfl
        · exact Subgroup.one_mem _
        · exact absurd ((mem_pair _ _ _).1 h2) (by decide +kernel)
      rw [b, Subgroup.relIndex_bot_left, c2]
    · rw [top_inf_eq, Subgroup.relIndex_top_right]; omega
    · rw [e, Subgroup.card_bot] at c1; omega
    · exact Subgroup.relIndex_bot_right _

/-! ### Multiply two signs -/

/-- The positive ones among the rational numbers other than `0`. -/
def IsPos (x : ℚ) : Prop := 0 < x

/-- The prime `2` occurs in `x` with an even exponent. -/
def EvenAtTwo (x : ℚ) : Prop := Even (padicValRat 2 x)

/-- `x` lies in both or in neither. -/
def InL (x : ℚ) : Prop := (IsPos x ∧ EvenAtTwo x) ∨ (¬ IsPos x ∧ ¬ EvenAtTwo x)

/-- The exponent of `2` in `2^k u` is `k` if `u` is an odd integer. -/
theorem exponent (k u : ℤ) (hu : ¬ (2 : ℤ) ∣ u) : padicValRat 2 (2 ^ k * u) = k := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have u0 : (u : ℚ) ≠ 0 := by
    intro h; exact hu (by rw [Int.cast_eq_zero.1 h]; exact dvd_zero _)
  have two : padicValRat 2 (2 : ℚ) = 1 := by exact_mod_cast padicValRat.self (p := 2) (by norm_num)
  rw [padicValRat.mul (zpow_ne_zero _ two_ne_zero) u0, padicValRat.zpow, two,
    padicValRat.of_int, padicValInt.eq_zero_of_not_dvd (by exact_mod_cast hu)]
  simp

/-- Drill `dev.grp.cosets.index-two.one-other-coset/the-third-sign`. `3`, `-6` and `-8` lie in `L`,
and `-3` and `½` do not. `3` lies in both of `H` and `K`; `-6` and `-8` lie in neither; `-3` lies
only in `K`, and `½` only in `H`. The exponents of `2` in `3`, `-3`, `-6`, `½`, `-8`, `¾` are `0`,
`0`, `1`, `-1`, `3`, `-2`. The product of two numbers in `L` lies in `L`. -/
theorem the_third_sign :
    (InL 3 ∧ ¬ InL (-3) ∧ InL (-6) ∧ ¬ InL (1 / 2) ∧ InL (-8)) ∧
    ((IsPos 3 ∧ EvenAtTwo 3) ∧ (¬ IsPos (-3) ∧ EvenAtTwo (-3)) ∧ (¬ IsPos (-6) ∧ ¬ EvenAtTwo (-6)) ∧
      (IsPos (1 / 2) ∧ ¬ EvenAtTwo (1 / 2)) ∧ (¬ IsPos (-8) ∧ ¬ EvenAtTwo (-8))) ∧
    (padicValRat 2 3 = 0 ∧ padicValRat 2 (-3) = 0 ∧ padicValRat 2 (-6) = 1 ∧
      padicValRat 2 (1 / 2) = -1 ∧ padicValRat 2 (-8) = 3 ∧ padicValRat 2 (3 / 4) = -2) ∧
    (∀ x y : ℚ, x ≠ 0 → y ≠ 0 → InL x → InL y → InL (x * y)) := by
  have v1 : padicValRat 2 3 = 0 := by
    have := exponent 0 3 (by decide); norm_num at this ⊢; exact this
  have v2 : padicValRat 2 (-3) = 0 := by
    have := exponent 0 (-3) (by decide); norm_num at this ⊢; exact this
  have v3 : padicValRat 2 (-6) = 1 := by
    have := exponent 1 (-3) (by decide); norm_num at this ⊢; exact this
  have v4 : padicValRat 2 (1 / 2) = -1 := by
    have := exponent (-1) 1 (by decide); norm_num at this ⊢; exact this
  have v5 : padicValRat 2 (-8) = 3 := by
    have := exponent 3 (-1) (by decide); norm_num at this ⊢; exact this
  have v6 : padicValRat 2 (3 / 4) = -2 := by
    have := exponent (-2) 3 (by decide)
    rwa [show (2 : ℚ) ^ (-2 : ℤ) * ((3 : ℤ) : ℚ) = 3 / 4 by norm_num] at this
  have places : (IsPos 3 ∧ EvenAtTwo 3) ∧ (¬ IsPos (-3) ∧ EvenAtTwo (-3)) ∧
      (¬ IsPos (-6) ∧ ¬ EvenAtTwo (-6)) ∧ (IsPos (1 / 2) ∧ ¬ EvenAtTwo (1 / 2)) ∧
      (¬ IsPos (-8) ∧ ¬ EvenAtTwo (-8)) := by
    unfold IsPos EvenAtTwo
    rw [v1, v2, v3, v4, v5]
    refine ⟨⟨by norm_num, by decide⟩, ⟨by norm_num, by decide⟩, ⟨by norm_num, by decide⟩,
      ⟨by norm_num, by decide⟩, ⟨by norm_num, by decide⟩⟩
  refine ⟨?_, places, ⟨v1, v2, v3, v4, v5, v6⟩, fun x y hx hy h1 h2 => ?_⟩
  · unfold InL; tauto
  · have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    unfold InL IsPos EvenAtTwo at *
    rw [padicValRat.mul hx hy, Int.even_add]
    rcases h1 with ⟨a, b⟩ | ⟨a, b⟩ <;> rcases h2 with ⟨c, d⟩ | ⟨c, d⟩
    · exact Or.inl ⟨mul_pos a c, by tauto⟩
    · exact Or.inr ⟨fun h => c ((mul_pos_iff_of_pos_left a).1 h), by tauto⟩
    · exact Or.inr ⟨fun h => a ((mul_pos_iff_of_pos_right c).1 h), by tauto⟩
    · exact Or.inl ⟨mul_pos_of_neg_of_neg (lt_of_le_of_ne (not_lt.1 a) hx)
        (lt_of_le_of_ne (not_lt.1 c) hy), by tauto⟩

/-- `n` is the order of some group that has two different subgroups of index `2`. -/
def HasTwoHalves (n : ℕ) : Prop :=
  ∃ (G : Type) (_ : Group G) (H K : Subgroup G),
    Nat.card G = n ∧ H.index = 2 ∧ K.index = 2 ∧ H ≠ K

/-- The rotations of the square. -/
def turns : Subgroup (DihedralGroup 4) := Subgroup.zpowers (.r 1)

/-- The subgroup `{e, r², s, r²s}` of the symmetries of a square, for the reflection `s = sr i`. -/
def around (i : ZMod 4) : Subgroup (DihedralGroup 4) where
  carrier := {1, .r 2, .sr i, .r 2 * .sr i}
  one_mem' := Or.inl rfl
  mul_mem' := by
    rintro x y (rfl | rfl | rfl | rfl) (rfl | rfl | rfl | rfl) <;>
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] <;> revert i <;> decide
  inv_mem' := by
    rintro x (rfl | rfl | rfl | rfl) <;>
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] <;> revert i <;> decide

theorem index_turns : turns.index = 2 := by
  have c := turns.card_mul_index
  rw [turns, Nat.card_zpowers, DihedralGroup.orderOf_r_one, DihedralGroup.nat_card] at c
  change (Subgroup.zpowers _).index = 2
  omega

theorem index_around (i : ZMod 4) : (around i).index = 2 := by
  have e : Nat.card (around i) = 4 := by
    change ({1, .r 2, .sr i, .r 2 * .sr i} : Set (DihedralGroup 4)).ncard = 4
    have : ({1, .r 2, .sr i, .r 2 * .sr i} : Set (DihedralGroup 4)) =
        (({1, .r 2, .sr i, .r 2 * .sr i} : Finset (DihedralGroup 4)) : Set _) := by
      push_cast; rfl
    rw [this, Set.ncard_coe_finset]
    clear this
    revert i; decide
  have c := (around i).card_mul_index
  rw [e, DihedralGroup.nat_card] at c
  omega

/-- A subgroup of index `2` of the symmetries of a square is known if one knows whether it contains
the quarter turn and whether it contains one reflection. -/
theorem known_from_two (H K : Subgroup (DihedralGroup 4)) (hH : H.index = 2) (hK : K.index = 2)
    (h1 : .r 1 ∈ H ↔ .r 1 ∈ K) (h2 : .sr 0 ∈ H ↔ .sr 0 ∈ K) : H = K := by
  have gen : ∀ x : DihedralGroup 4, ∃ i j : Fin 4, x = .r 1 ^ (i : ℕ) * .sr 0 ^ (j : ℕ) := by decide
  have pow : ∀ x : DihedralGroup 4, (x ∈ H ↔ x ∈ K) → ∀ n : ℕ, x ^ n ∈ H ↔ x ^ n ∈ K := by
    intro x hx n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ, Subgroup.mul_mem_iff_of_index_two hH, Subgroup.mul_mem_iff_of_index_two hK, ih,
        hx]
  ext x
  obtain ⟨i, j, rfl⟩ := gen x
  rw [Subgroup.mul_mem_iff_of_index_two hH, Subgroup.mul_mem_iff_of_index_two hK, pow _ h1,
    pow _ h2]

/-- The symmetries of a square have exactly three subgroups of index `2`. -/
theorem halves_of_square :
    {H : Subgroup (DihedralGroup 4) | H.index = 2} = {turns, around 0, around 1} ∧
    turns ≠ around 0 ∧ turns ≠ around 1 ∧ around 0 ≠ around 1 := by
  have t1 : .r 1 ∈ turns := Subgroup.mem_zpowers _
  have t2 : .sr 0 ∉ turns := by
    intro h
    obtain ⟨n, hn⟩ := Subgroup.mem_zpowers_iff.1 h
    rw [DihedralGroup.r_one_zpow] at hn
    exact absurd hn (by simp)
  have mem : ∀ (i : ZMod 4) (x : DihedralGroup 4),
      x ∈ around i ↔ x = 1 ∨ x = .r 2 ∨ x = .sr i ∨ x = .r 2 * .sr i := fun _ _ => Iff.rfl
  have a1 : .r 1 ∉ around 0 := by rw [mem]; decide
  have a2 : .sr 0 ∈ around 0 := by rw [mem]; decide
  have b1 : .r 1 ∉ around 1 := by rw [mem]; decide
  have b2 : .sr 0 ∉ around 1 := by rw [mem]; decide
  refine ⟨?_, fun e => a1 (e ▸ t1), fun e => b1 (e ▸ t1), fun e => b2 (e ▸ a2)⟩
  ext H
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · intro (hH : H.index = 2)
    by_cases h1 : .r 1 ∈ H <;> by_cases h2 : .sr 0 ∈ H
    · exfalso
      have top : H = ⊤ := by
        rw [eq_top_iff]
        intro x _
        have gen : ∀ x : DihedralGroup 4, ∃ i j : Fin 4, x = .r 1 ^ (i : ℕ) * .sr 0 ^ (j : ℕ) := by
          decide
        obtain ⟨i, j, rfl⟩ := gen x
        exact H.mul_mem (H.pow_mem h1 _) (H.pow_mem h2 _)
      rw [top, Subgroup.index_top] at hH
      omega
    · exact Or.inl (known_from_two _ _ hH index_turns (by tauto) (by tauto))
    · exact Or.inr (Or.inl (known_from_two _ _ hH (index_around 0) (by tauto) (by tauto)))
    · exact Or.inr (Or.inr (known_from_two _ _ hH (index_around 1) (by tauto) (by tauto)))
  · rintro (rfl | rfl | rfl)
    · exact index_turns
    · exact index_around 0
    · exact index_around 1

/-- The pairs of a residue modulo `2` and a residue modulo `6`, with the addition written as a
product. -/
abbrev W : Type := Multiplicative (ZMod 2 × ZMod 6)

/-- The pairs with first entry `0`. -/
def firstZero : Subgroup W where
  carrier := {x | x.toAdd.1 = 0}
  one_mem' := rfl
  mul_mem' := by
    intro x y hx hy
    change x.toAdd.1 + y.toAdd.1 = 0
    rw [show x.toAdd.1 = 0 from hx, show y.toAdd.1 = 0 from hy, add_zero]
  inv_mem' := by
    intro x hx
    change -x.toAdd.1 = 0
    rw [show x.toAdd.1 = 0 from hx, neg_zero]

/-- The pairs with an even second entry. -/
def secondEven : Subgroup W where
  carrier := {x | Even x.toAdd.2}
  one_mem' := ⟨0, rfl⟩
  mul_mem' := fun hx hy => Even.add hx hy
  inv_mem' := fun hx => Even.neg hx

theorem halves_of_twelve :
    Nat.card W = 12 ∧ firstZero.index = 2 ∧ secondEven.index = 2 ∧ firstZero ≠ secondEven := by
  refine ⟨by rw [Nat.card_eq_fintype_card]; rfl, ?_, ?_, fun e => ?_⟩
  · rw [Subgroup.index_eq_two_iff_exists_notMem_and]
    refine ⟨.ofAdd (1, 0), ?_, ?_⟩
    · change ¬ ((1 : ZMod 2) = 0); decide
    · change ∀ x : W, x.toAdd.1 + 1 = 0 ∨ x.toAdd.1 = 0; decide
  · rw [Subgroup.index_eq_two_iff_exists_notMem_and]
    refine ⟨.ofAdd (0, 1), ?_, ?_⟩
    · change ¬ ∃ y : ZMod 6, 1 = y + y; decide
    · change ∀ x : W, (∃ y : ZMod 6, x.toAdd.2 + 1 = y + y) ∨ ∃ y : ZMod 6, x.toAdd.2 = y + y
      decide
  · have m : (.ofAdd (0, 1) : W) ∈ firstZero := rfl
    rw [e] at m
    exact absurd (show ∃ y : ZMod 6, 1 = y + y from m) (by decide)

/-- Drill `dev.grp.cosets.index-two.one-other-coset/orders-with-two-halves`. `8` and `12` are orders
of groups with two different subgroups of index `2`, and `6`, `10`, `14` are not. In any group two
different subgroups of index `2` meet in a subgroup of index `4`, and so `4` divides the order of a
finite group that has them. The eight symmetries of a square have exactly three subgroups of index
`2`. Among the `12` pairs of a residue modulo `2` and a residue modulo `6`, those with first entry
`0` form one, and those with an even second entry another. -/
theorem orders_with_two_halves :
    (¬ HasTwoHalves 6 ∧ HasTwoHalves 8 ∧ ¬ HasTwoHalves 10 ∧ HasTwoHalves 12 ∧
      ¬ HasTwoHalves 14) ∧
    (∀ (G : Type*) [Group G] (H K : Subgroup G), H.index = 2 → K.index = 2 → H ≠ K →
      (H ⊓ K).index = 4 ∧ 4 ∣ Nat.card G) ∧
    (Nat.card (DihedralGroup 4) = 8 ∧
      {H : Subgroup (DihedralGroup 4) | H.index = 2}.ncard = 3) ∧
    (Nat.card W = 12 ∧ firstZero.index = 2 ∧ secondEven.index = 2 ∧ firstZero ≠ secondEven) := by
  have no : ∀ n, HasTwoHalves n → 4 ∣ n := by
    rintro n ⟨G, _, H, K, rfl, hH, hK, ne⟩
    exact two_halves H K hH hK ne ▸ (H ⊓ K).index_dvd_card
  obtain ⟨sq, n1, n2, n3⟩ := halves_of_square
  refine ⟨⟨fun h => ?_, ⟨_, _, turns, around 0, DihedralGroup.nat_card, index_turns, index_around 0,
    n1⟩, fun h => ?_, ⟨_, _, _, _, halves_of_twelve⟩, fun h => ?_⟩, fun G _ H K hH hK ne => ?_,
    ⟨DihedralGroup.nat_card, ?_⟩, halves_of_twelve⟩
  · have := no _ h; omega
  · have := no _ h; omega
  · have := no _ h; omega
  · have := two_halves H K hH hK ne
    exact ⟨this, this ▸ (H ⊓ K).index_dvd_card⟩
  · rw [sq, Set.ncard_eq_three]
    exact ⟨_, _, _, n1, n2, n3, rfl⟩

end Arche.Drills.Items.OneOtherCoset
