import Mathlib
import Arche.Lessons.Cosets.DoubleCosetFibres

/-! Certificates for the fixed drills of `library/drills/dev.grp.cosets.double-cosets.count.yaml`.
The points `1, 2, 3, …` of a drill are `0, 1, 2, …` here. Products of permutations are read from
right to left. Sizes of sets are `Set.ncard`, sizes of subgroups `Nat.card`; both are `0` for an
infinite set. -/

set_option autoImplicit false

open scoped Pointwise

namespace Arche.Drills.Items.DoubleCosets

/-- The double coset `HgK`: all products `hgk` with `h ∈ H` and `k ∈ K`. -/
def double {G : Type*} [Group G] (H K : Subgroup G) (g : G) : Set G :=
  {x | ∃ h ∈ H, ∃ k ∈ K, h * g * k = x}

/-- The left coset `gK`. -/
def left {G : Type*} [Group G] (K : Subgroup G) (g : G) : Set G := {x | ∃ k ∈ K, g * k = x}

/-- The right coset `Hg`. -/
def right {G : Type*} [Group G] (H : Subgroup G) (g : G) : Set G := {x | ∃ h ∈ H, h * g = x}

/-- The conjugate `gKg⁻¹`. -/
def conj {G : Type*} [Group G] (g : G) (K : Subgroup G) : Subgroup G := K.map (MulAut.conj g)

section General

variable {G : Type*} [Group G] (H K : Subgroup G)

theorem mem_conj (g x : G) : x ∈ conj g K ↔ g⁻¹ * x * g ∈ K := by
  constructor
  · rintro ⟨k, hk, rfl⟩
    simpa [mul_assoc] using hk
  · intro h
    exact ⟨_, h, by simp [mul_assoc]⟩

/-- `gKg⁻¹` is as large as `K`. -/
theorem card_conj (g : G) : Nat.card (conj g K) = Nat.card K :=
  (Nat.card_congr (K.equivMapOfInjective _ (MulAut.conj g).injective).toEquiv).symm

/-- An element lies in its double coset. -/
theorem self_mem (g : G) : g ∈ double H K g := ⟨1, H.one_mem, 1, K.one_mem, by simp⟩

/-- Two double cosets with a common element are equal: the double cosets cut the group into
disjoint pieces. -/
theorem mem_iff (g x : G) : x ∈ double H K g ↔ double H K x = double H K g := by
  constructor
  · rintro ⟨h, hh, k, hk, rfl⟩
    ext y
    constructor
    · rintro ⟨a, ha, b, hb, rfl⟩
      exact ⟨a * h, H.mul_mem ha hh, k * b, K.mul_mem hk hb, by group⟩
    · rintro ⟨a, ha, b, hb, rfl⟩
      exact ⟨a * h⁻¹, H.mul_mem ha (H.inv_mem hh), k⁻¹ * b, K.mul_mem (K.inv_mem hk) hb, by group⟩
  · intro e
    exact e ▸ self_mem H K x

/-- `|HgK| · |H ∩ gKg⁻¹| = |H| · |K|` for finite `H` and `K`. -/
theorem size [Finite H] [Finite K] (g : G) :
    (double H K g).ncard * Nat.card (H ⊓ conj g K : Subgroup G) = Nat.card H * Nat.card K := by
  have h := (Arche.Lessons.Cosets.DoubleCosetFibres.finiteSize H K g).1
  have e1 : Set.range (Arche.Lessons.Cosets.DoubleCosetFibres.productMap H K g) =
      double H K g := by
    ext x
    constructor
    · rintro ⟨⟨a, b⟩, rfl⟩
      exact ⟨a, a.2, b, b.2, rfl⟩
    · rintro ⟨a, ha, b, hb, rfl⟩
      exact ⟨(⟨a, ha⟩, ⟨b, hb⟩), rfl⟩
  have e2 : Arche.Lessons.Cosets.DoubleCosetFibres.overlap H K g = H ⊓ conj g K := by
    ext x
    rw [Subgroup.mem_inf, mem_conj]
    rfl
  rw [e1, e2, Nat.card_coe_set_eq] at h
  exact h.symm

/-- `|HgK|` is a multiple of `|K|`. -/
theorem right_dvd [Finite H] [Finite K] (g : G) : Nat.card K ∣ (double H K g).ncard := by
  have d : Nat.card (H ⊓ conj g K : Subgroup G) ∣ Nat.card H := Subgroup.card_dvd_of_le inf_le_left
  obtain ⟨m, hm⟩ := d
  have s := size H K g
  have pos : 0 < Nat.card (H ⊓ conj g K : Subgroup G) :=
    Nat.pos_of_ne_zero fun h => Nat.card_pos.ne' (by rw [hm, h, zero_mul] : Nat.card H = 0)
  refine ⟨m, Nat.eq_of_mul_eq_mul_right pos ?_⟩
  rw [s, hm]; ring

/-- `|HgK|` is a multiple of `|H|`. -/
theorem left_dvd [Finite H] [Finite K] (g : G) : Nat.card H ∣ (double H K g).ncard := by
  have d : Nat.card (H ⊓ conj g K : Subgroup G) ∣ Nat.card K :=
    card_conj K g ▸ Subgroup.card_dvd_of_le inf_le_right
  obtain ⟨m, hm⟩ := d
  have s := size H K g
  have pos : 0 < Nat.card (H ⊓ conj g K : Subgroup G) :=
    Nat.pos_of_ne_zero fun h => Nat.card_pos.ne' (by rw [hm, h, zero_mul] : Nat.card K = 0)
  refine ⟨m, Nat.eq_of_mul_eq_mul_right pos ?_⟩
  rw [s, hm]; ring

/-- The elements whose double coset has `n` elements number `n` times the double cosets with `n`
elements. -/
theorem count [Finite G] (n : ℕ) :
    {g : G | (double H K g).ncard = n}.ncard =
      {D : Set G | (∃ g, double H K g = D) ∧ D.ncard = n}.ncard * n := by
  classical
  have := Fintype.ofFinite G
  have e1 : {g : G | (double H K g).ncard = n} =
      ((Finset.univ.filter fun g : G => (double H K g).ncard = n : Finset G) : Set G) := by
    ext; simp
  have e2 : {D : Set G | (∃ g, double H K g = D) ∧ D.ncard = n} =
      (((Finset.univ.filter fun g : G => (double H K g).ncard = n).image (double H K) :
        Finset (Set G)) : Set (Set G)) := by
    ext D
    simp only [Set.mem_ofPred_eq, Finset.coe_image, Finset.coe_filter, Finset.mem_univ, true_and,
      Set.mem_image]
    constructor
    · rintro ⟨⟨g, rfl⟩, h⟩
      exact ⟨g, h, rfl⟩
    · rintro ⟨g, h, rfl⟩
      exact ⟨⟨g, rfl⟩, h⟩
  rw [e1, e2, Set.ncard_coe_finset, Set.ncard_coe_finset, Finset.card_eq_sum_card_image (double H K)]
  refine Finset.sum_const_nat fun D hD => ?_
  obtain ⟨g, hg, rfl⟩ := Finset.mem_image.1 hD
  have hg' : (double H K g).ncard = n := (Finset.mem_filter.1 hg).2
  rw [← Set.ncard_coe_finset]
  refine Eq.trans (congrArg Set.ncard ?_) hg'
  ext x
  simp only [Finset.coe_filter, Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq]
  rw [mem_iff]
  exact ⟨fun h => h.2, fun h => ⟨h ▸ hg', h⟩⟩

end General

/-! ### What is in a double coset? -/

/-- The permutations of `1, 2, 3`. -/
abbrev S3 := Equiv.Perm (Fin 3)

/-- `{e, (1 2)}` as a subgroup of `S₃`: the permutations that leave `3` in its place. -/
def H3 : Subgroup S3 := MulAction.stabilizer S3 (2 : Fin 3)

theorem mem_H3 (x : S3) : x ∈ H3 ↔ x = 1 ∨ x = Equiv.swap 0 1 := by
  change x • (2 : Fin 3) = 2 ↔ _
  revert x; decide

/-- For `H = K = {e, (1 2)}` and `g = (1 3)` the double coset is everything but `e` and `(1 2)`. -/
theorem double_H3 :
    double H3 H3 (Equiv.swap 0 2) = {x : S3 | x ≠ 1 ∧ x ≠ Equiv.swap 0 1} := by
  ext x
  simp only [double, mem_H3, Set.mem_ofPred_eq]
  revert x; decide

/-- `dev.grp.cosets.double-cosets.count/contained-in-a-double-coset`: in every group `HgK` contains
`g`, the left coset `gK` and the right coset `Hg`. It need not be a left coset of `K` and need not be
a subgroup. Both fail in `S₃` for `H = K = {e, (1 2)}` and `g = (1 3)`: there `HgK` consists of the
four permutations other than `e` and `(1 2)`, it does not contain `e`, and every left coset of `K`
has two elements. -/
theorem contained_in_a_double_coset :
    (∀ (G : Type*) [Group G] (H K : Subgroup G) (g : G),
      g ∈ double H K g ∧ left K g ⊆ double H K g ∧ right H g ⊆ double H K g) ∧
    (¬ ∀ (G : Type) [Group G] (H K : Subgroup G) (g : G), ∃ a, double H K g = left K a) ∧
    (¬ ∀ (G : Type) [Group G] (H K : Subgroup G) (g : G), ∃ S : Subgroup G, double H K g = S) ∧
    ((H3 : Set S3) = {1, Equiv.swap 0 1} ∧
      double H3 H3 (Equiv.swap 0 2) = {x : S3 | x ≠ 1 ∧ x ≠ Equiv.swap 0 1} ∧
      (double H3 H3 (Equiv.swap 0 2)).ncard = 4 ∧
      1 ∉ double H3 H3 (Equiv.swap 0 2) ∧
      ∀ a : S3, (left H3 a).ncard = 2) := by
  have four : (double H3 H3 (Equiv.swap 0 2)).ncard = 4 := by
    rw [double_H3, ← Nat.card_coe_set_eq]
    change Nat.card {x : S3 // x ≠ 1 ∧ x ≠ Equiv.swap 0 1} = 4
    rw [Nat.card_eq_fintype_card]
    decide
  have none : 1 ∉ double H3 H3 (Equiv.swap 0 2) := by rw [double_H3]; simp
  have two : ∀ a : S3, (left H3 a).ncard = 2 := by
    intro a
    have : left H3 a = {a, a * Equiv.swap 0 1} := by
      ext x
      simp only [left, mem_H3, Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
      revert a x; decide
    rw [this, Set.ncard_pair]
    clear this
    revert a; decide
  refine ⟨fun G _ H K g => ⟨self_mem H K g, ?_, ?_⟩, fun h => ?_, fun h => ?_,
    ?_, double_H3, four, none, two⟩
  · rintro _ ⟨k, hk, rfl⟩
    exact ⟨1, H.one_mem, k, hk, by simp⟩
  · rintro _ ⟨a, ha, rfl⟩
    exact ⟨a, ha, 1, K.one_mem, by simp⟩
  · obtain ⟨a, ha⟩ := h S3 H3 H3 (Equiv.swap 0 2)
    have := two a
    rw [← ha, four] at this
    omega
  · obtain ⟨S, hS⟩ := h S3 H3 H3 (Equiv.swap 0 2)
    exact none (hS ▸ S.one_mem)
  · ext x; exact mem_H3 x

/-! ### Follow the points -/

/-- The permutations of `1, 2, 3, 4`. -/
abbrev S4 := Equiv.Perm (Fin 4)

/-- The permutations of `1, 2, 3, 4` that leave `4` in its place. -/
def K4 : Subgroup S4 := MulAction.stabilizer S4 (3 : Fin 4)

theorem mem_K4 (x : S4) : x ∈ K4 ↔ x 3 = 3 := Iff.rfl

/-- `gK` consists of the permutations that carry `4` to `g(4)`. -/
theorem left_K4 (g : S4) : left K4 g = {x : S4 | x 3 = g 3} := by
  ext x
  constructor
  · rintro ⟨k, hk, rfl⟩
    change g (k 3) = g 3
    rw [(mem_K4 k).1 hk]
  · intro h
    refine ⟨g⁻¹ * x, ?_, by simp⟩
    change g⁻¹ (x 3) = 3
    rw [show x 3 = g 3 from h]; simp

/-- The permutations of `1, 2, 3, 4` that carry `{1, 2}` to itself. -/
def H4 : Subgroup S4 := MulAction.stabilizer S4 ({0, 1} : Set (Fin 4))

/-- They are `e`, `(1 2)`, `(3 4)` and `(1 2)(3 4)`. -/
theorem mem_H4 (x : S4) : x ∈ H4 ↔
    x = 1 ∨ x = Equiv.swap 0 1 ∨ x = Equiv.swap 2 3 ∨ x = Equiv.swap 0 1 * Equiv.swap 2 3 := by
  have e : x ∈ H4 ↔ ∀ i, (i = 0 ∨ i = 1) ↔ (x i = 0 ∨ x i = 1) := by
    rw [H4, MulAction.mem_stabilizer_iff, ← inv_smul_eq_iff.trans eq_comm, Set.ext_iff]
    refine forall_congr' fun i => ?_
    rw [Set.mem_inv_smul_set_iff]
    exact Iff.comm
  rw [e]
  clear e
  revert x; decide +kernel

/-- `x` lies in `HgK` exactly when `x(4)` and `g(4)` lie both in `{1, 2}` or both in `{3, 4}`. -/
theorem double_H4 (g : S4) :
    double H4 K4 g = {x : S4 | (x 3 = 0 ∨ x 3 = 1) ↔ (g 3 = 0 ∨ g 3 = 1)} := by
  have key : ∀ a b : Fin 4, (∃ h : S4, (h = 1 ∨ h = Equiv.swap 0 1 ∨ h = Equiv.swap 2 3 ∨
      h = Equiv.swap 0 1 * Equiv.swap 2 3) ∧ h b = a) ↔
      ((a = 0 ∨ a = 1) ↔ (b = 0 ∨ b = 1)) := by decide +kernel
  ext x
  refine Iff.trans ?_ (key (x 3) (g 3))
  constructor
  · rintro ⟨h, hh, k, hk, rfl⟩
    refine ⟨h, (mem_H4 h).1 hh, ?_⟩
    change h (g 3) = h (g (k 3))
    rw [(mem_K4 k).1 hk]
  · rintro ⟨h, hh, e⟩
    refine ⟨h, (mem_H4 h).2 hh, (h * g)⁻¹ * x, ?_, by group⟩
    change (h * g)⁻¹ (x 3) = 3
    rw [Equiv.Perm.inv_eq_iff_eq]
    exact e.symm

/-- `dev.grp.cosets.double-cosets.count/two-pairs-of-points`: `H` consists of the four permutations
of `1, 2, 3, 4` that carry `{1, 2}` to itself, `K` of the six that leave `4` in its place, and `gK`
consists of the permutations that carry `4` to `g(4)`. So `h` in `H` carries `gK` to the left coset
that belongs to the point `h(g(4))`. The orbits of `H` on the points are `{1, 2}` and `{3, 4}`, and
`x` lies in `HgK` exactly when `x(4)` and `g(4)` lie in the same orbit. There are `2` double cosets.
The double coset `HK` of `e` consists of `2` left cosets of `K` and has `12` elements, and so has
every other `HgK`; a left coset of `K` has `6`. For `g = (2 4)` the conjugate `gKg⁻¹` consists of the
permutations that leave `2` in its place, `H ∩ gKg⁻¹` is `{e, (3 4)}`, with `2` elements, and
`|HgK| = |H| · |K| / |H ∩ gKg⁻¹| = 4 · 6 / 2 = 12`. -/
theorem two_pairs_of_points :
    ((∀ x : S4, x ∈ H4 ↔ x '' {0, 1} = {0, 1}) ∧ Nat.card H4 = 4 ∧
      (∀ x : S4, x ∈ K4 ↔ x 3 = 3) ∧ Nat.card K4 = 6) ∧
    ((∀ g : S4, left K4 g = {x : S4 | x 3 = g 3}) ∧
      ∀ h g : S4, (fun x => h * x) '' left K4 g = {x : S4 | x 3 = h (g 3)}) ∧
    {D : Set S4 | ∃ g, double H4 K4 g = D}.ncard = 2 ∧
    {C : Set S4 | (∃ a, left K4 a = C) ∧ C ⊆ double H4 K4 1}.ncard = 2 ∧
    (double H4 K4 1 = {x : S4 | ∃ h ∈ H4, ∃ k ∈ K4, h * k = x} ∧ (double H4 K4 1).ncard = 12) ∧
    Nat.card (H4 ⊓ conj (Equiv.swap 1 3) K4 : Subgroup S4) = 2 ∧
    (MulAction.orbit H4 (0 : Fin 4) = {0, 1} ∧ MulAction.orbit H4 (3 : Fin 4) = {2, 3} ∧
      ∀ g x : S4, x ∈ double H4 K4 g ↔ x 3 ∈ MulAction.orbit H4 (g 3)) ∧
    ((∀ g, (left K4 g).ncard = 6) ∧ ∀ g,
      {C : Set S4 | (∃ a, left K4 a = C) ∧ C ⊆ double H4 K4 g}.ncard = 2 ∧
      (double H4 K4 g).ncard = 12) ∧
    ((conj (Equiv.swap 1 3) K4 : Set S4) = {x : S4 | x 1 = 1} ∧
      ((H4 ⊓ conj (Equiv.swap 1 3) K4 : Subgroup S4) : Set S4) = {1, Equiv.swap 2 3} ∧
      (double H4 K4 (Equiv.swap 1 3)).ncard =
        Nat.card H4 * Nat.card K4 / Nat.card (H4 ⊓ conj (Equiv.swap 1 3) K4 : Subgroup S4) ∧
      4 * 6 / 2 = 12) := by
  have six (i : Fin 4) : {x : S4 | x 3 = i}.ncard = 6 := by
    rw [← Nat.card_coe_set_eq]
    change Nat.card {x : S4 // x 3 = i} = 6
    rw [Nat.card_eq_fintype_card]
    revert i; decide +kernel
  have cK : Nat.card K4 = 6 := six 3
  have cH : Nat.card H4 = 4 := by
    rw [Nat.card_congr (Equiv.subtypeEquivRight mem_H4), Nat.card_eq_fintype_card]
    decide +kernel
  have twelve (g : S4) : (double H4 K4 g).ncard = 12 := by
    rw [double_H4, ← Nat.card_coe_set_eq]
    change Nat.card {x : S4 // (x 3 = 0 ∨ x 3 = 1) ↔ (g 3 = 0 ∨ g 3 = 1)} = 12
    rw [Nat.card_eq_fintype_card]
    generalize g 3 = i
    revert i; decide +kernel
  have fibre : Function.Injective fun i : Fin 4 => {x : S4 | x 3 = i} := by
    intro i j h
    have t : Equiv.swap i 3 ∈ {x : S4 | x 3 = i} := Equiv.swap_apply_right i 3
    have t' := (show {x : S4 | x 3 = i} = {x : S4 | x 3 = j} from h) ▸ t
    exact (Equiv.swap_apply_right i 3).symm.trans t'
  have cosets (g : S4) :
      {C : Set S4 | (∃ a, left K4 a = C) ∧ C ⊆ double H4 K4 g}.ncard = 2 := by
    have e : {C : Set S4 | (∃ a, left K4 a = C) ∧ C ⊆ double H4 K4 g} =
        (fun i : Fin 4 => {x : S4 | x 3 = i}) ''
          {i | (i = 0 ∨ i = 1) ↔ (g 3 = 0 ∨ g 3 = 1)} := by
      rw [double_H4]
      ext C
      constructor
      · rintro ⟨⟨a, rfl⟩, h⟩
        exact ⟨a 3, h ⟨1, K4.one_mem, mul_one a⟩, (left_K4 a).symm⟩
      · rintro ⟨i, hi, rfl⟩
        refine ⟨⟨Equiv.swap i 3, by rw [left_K4]; simp⟩, fun x (hx : x 3 = i) => ?_⟩
        change (x 3 = 0 ∨ x 3 = 1) ↔ _
        rw [hx]; exact hi
    rw [e, Set.ncard_image_of_injective _ fibre, ← Nat.card_coe_set_eq]
    change Nat.card {i : Fin 4 // (i = 0 ∨ i = 1) ↔ (g 3 = 0 ∨ g 3 = 1)} = 2
    rw [Nat.card_eq_fintype_card]
    generalize g 3 = j
    revert j; decide
  have two : {D : Set S4 | ∃ g, double H4 K4 g = D}.ncard = 2 := by
    have all : {D : Set S4 | ∃ g, double H4 K4 g = D} =
        {double H4 K4 1, double H4 K4 (Equiv.swap 1 3)} := by
      ext D
      constructor
      · rintro ⟨g, rfl⟩
        by_cases h : g 3 = 0 ∨ g 3 = 1
        · right; rw [Set.mem_singleton_iff, double_H4, double_H4]; simp [h]
        · left; rw [double_H4, double_H4]; simp [h]
      · rintro (rfl | rfl)
        · exact ⟨_, rfl⟩
        · exact ⟨_, rfl⟩
    rw [all, Set.ncard_pair]
    intro h
    have t := self_mem H4 K4 1
    rw [h, double_H4] at t
    revert t
    change ¬ (((1 : S4) 3 = 0 ∨ (1 : S4) 3 = 1) ↔
      ((Equiv.swap 1 3 : S4) 3 = 0 ∨ (Equiv.swap 1 3 : S4) 3 = 1))
    decide
  have orb (i j : Fin 4) :
      j ∈ MulAction.orbit H4 i ↔ ((j = 0 ∨ j = 1) ↔ (i = 0 ∨ i = 1)) := by
    have key : ∀ i j : Fin 4, (∃ h : S4, (h = 1 ∨ h = Equiv.swap 0 1 ∨ h = Equiv.swap 2 3 ∨
        h = Equiv.swap 0 1 * Equiv.swap 2 3) ∧ h i = j) ↔
        ((j = 0 ∨ j = 1) ↔ (i = 0 ∨ i = 1)) := by decide +kernel
    rw [MulAction.mem_orbit_iff, ← key i j]
    exact ⟨fun ⟨h, e⟩ => ⟨h.1, (mem_H4 _).1 h.2, e⟩, fun ⟨h, a, e⟩ => ⟨⟨h, (mem_H4 _).2 a⟩, e⟩⟩
  have cJ : (conj (Equiv.swap 1 3) K4 : Set S4) = {x : S4 | x 1 = 1} := by
    ext x
    rw [SetLike.mem_coe, mem_conj, mem_K4]
    change (Equiv.swap 1 3 : S4)⁻¹ (x ((Equiv.swap 1 3 : S4) 3)) = 3 ↔ x 1 = 1
    rw [Equiv.Perm.inv_eq_iff_eq]
    simp
  have ov : ((H4 ⊓ conj (Equiv.swap 1 3) K4 : Subgroup S4) : Set S4) = {1, Equiv.swap 2 3} := by
    rw [Subgroup.coe_inf, cJ]
    ext x
    refine (and_congr_left' (mem_H4 x)).trans ?_
    change _ ∧ x 1 = 1 ↔ (x = 1 ∨ x = Equiv.swap 2 3)
    revert x; decide +kernel
  have cO : Nat.card (H4 ⊓ conj (Equiv.swap 1 3) K4 : Subgroup S4) = 2 := by
    change Nat.card ((H4 ⊓ conj (Equiv.swap 1 3) K4 : Subgroup S4) : Set S4) = 2
    rw [Nat.card_coe_set_eq, ov, Set.ncard_pair (by decide)]
  refine ⟨⟨fun _ => Iff.rfl, cH, mem_K4, cK⟩, ⟨left_K4, fun h g => ?_⟩, two, cosets 1,
    ⟨by simp [double], twelve 1⟩, cO, ⟨?_, ?_, fun g x => ?_⟩,
    ⟨fun g => by rw [left_K4]; exact six _, fun g => ⟨cosets g, twelve g⟩⟩,
    ⟨cJ, ov, by rw [twelve, cH, cK, cO], rfl⟩⟩
  · rw [show {x : S4 | x 3 = h (g 3)} = left K4 (h * g) from (left_K4 (h * g)).symm]
    ext x
    constructor
    · rintro ⟨_, ⟨k, hk, rfl⟩, rfl⟩
      exact ⟨k, hk, mul_assoc h g k⟩
    · rintro ⟨k, hk, rfl⟩
      exact ⟨g * k, ⟨k, hk, rfl⟩, (mul_assoc h g k).symm⟩
  · ext j
    rw [orb]
    change _ ↔ (j = 0 ∨ j = 1)
    revert j; decide
  · ext j
    rw [orb]
    change _ ↔ (j = 2 ∨ j = 3)
    revert j; decide
  · rw [orb, double_H4]; rfl

/-! ### Fill up the sum -/

/-- The even permutations of `1, 2, 3, 4, 5`. -/
abbrev A5 := alternatingGroup (Fin 5)

/-- `(1 2 3 4 5)`. -/
def five : A5 := ⟨[0, 1, 2, 3, 4].formPerm, Equiv.Perm.mem_alternatingGroup.mpr (by decide +kernel)⟩

theorem order_five : orderOf five = 5 :=
  have : Fact (Nat.Prime 5) := ⟨by norm_num⟩
  orderOf_eq_prime (by decide +kernel) (by decide +kernel)

theorem mem_five (x : A5) : x ∈ Subgroup.zpowers five ↔ ∃ i : Fin 5, five ^ (i : ℕ) = x := by
  classical
  rw [mem_zpowers_iff_mem_range_orderOf, order_five, Finset.mem_image]
  exact ⟨fun ⟨n, hn, e⟩ => ⟨⟨n, Finset.mem_range.1 hn⟩, e⟩,
    fun ⟨i, e⟩ => ⟨i, Finset.mem_range.2 i.2, e⟩⟩

/-- `gHg⁻¹ = H` for a finite cyclic `H = ⟨c⟩` says that `gcg⁻¹` lies in `H`. -/
theorem conj_zpowers {G : Type*} [Group G] (c : G) [Finite (Subgroup.zpowers c)] (g : G) :
    conj g (Subgroup.zpowers c) = Subgroup.zpowers c ↔ g * c * g⁻¹ ∈ Subgroup.zpowers c := by
  constructor
  · intro h
    rw [← h]
    exact ⟨c, Subgroup.mem_zpowers c, rfl⟩
  · intro h
    refine Subgroup.eq_of_le_of_card_ge ?_ (card_conj _ g).ge
    rw [conj, MonoidHom.map_zpowers, Subgroup.zpowers_le]
    exact h

/-- `dev.grp.cosets.double-cosets.count/five-and-twenty-five`: in every group `G` with `60` elements
and every subgroup `H` with `5` elements for which exactly `10` elements satisfy `gHg⁻¹ = H`, there
are `2` double cosets `HgH` with `5` elements and `2` with `25`, and no others. If `gHg⁻¹ = H`, the
overlap `H ∩ gHg⁻¹` has `5` elements and `HgH` has `5`; if not, they have `1` and `25`. So `HgH` has
`5` elements for `10` elements `g`, and `25` for the other `50`. The even permutations of
`1, 2, 3, 4, 5` with `H` generated by `(1 2 3 4 5)` meet the hypotheses. -/
theorem five_and_twenty_five :
    (∀ (G : Type*) [Group G] (H : Subgroup G), Nat.card G = 60 → Nat.card H = 5 →
      {g : G | conj g H = H}.ncard = 10 →
      {D : Set G | (∃ g, double H H g = D) ∧ D.ncard = 5}.ncard = 2 ∧
      {D : Set G | (∃ g, double H H g = D) ∧ D.ncard = 25}.ncard = 2 ∧
      (∀ g, (conj g H = H ∧ Nat.card (H ⊓ conj g H : Subgroup G) = 5 ∧
          (double H H g).ncard = 5) ∨
        (conj g H ≠ H ∧ Nat.card (H ⊓ conj g H : Subgroup G) = 1 ∧
          (double H H g).ncard = 25)) ∧
      {g : G | (double H H g).ncard = 5}.ncard = 10 ∧
      {g : G | (double H H g).ncard = 25}.ncard = 50) ∧
    (Nat.card A5 = 60 ∧ Nat.card (Subgroup.zpowers five) = 5 ∧
      {g : A5 | conj g (Subgroup.zpowers five) = Subgroup.zpowers five}.ncard = 10) := by
  refine ⟨?_, ?_, by rw [Nat.card_zpowers, order_five], ?_⟩
  · intro G _ H hG hH h10
    have : Finite G := Nat.finite_of_card_ne_zero (by rw [hG]; decide)
    have dich : ∀ g, (conj g H = H ∧ Nat.card (H ⊓ conj g H : Subgroup G) = 5 ∧
          (double H H g).ncard = 5) ∨
        (conj g H ≠ H ∧ Nat.card (H ⊓ conj g H : Subgroup G) = 1 ∧
          (double H H g).ncard = 25) := by
      intro g
      have s := size H H g
      rw [hH] at s
      by_cases h : conj g H = H
      · left
        have c : Nat.card (H ⊓ conj g H : Subgroup G) = 5 := by rw [h, inf_idem, hH]
        rw [c] at s
        exact ⟨h, c, by omega⟩
      · right
        have d : Nat.card (H ⊓ conj g H : Subgroup G) ∣ 5 :=
          hH ▸ Subgroup.card_dvd_of_le inf_le_left
        rcases (Nat.dvd_prime (by norm_num)).1 d with c | c
        · rw [c] at s
          exact ⟨h, c, by omega⟩
        · exfalso
          have e1 : H ⊓ conj g H = H :=
            Subgroup.eq_of_le_of_card_ge inf_le_left (by rw [c, hH])
          have e2 : H ≤ conj g H := inf_eq_left.1 e1
          exact h (Subgroup.eq_of_le_of_card_ge e2 (card_conj H g).le).symm
    have s5 : {g : G | (double H H g).ncard = 5} = {g : G | conj g H = H} := by
      ext g
      rcases dich g with ⟨a, -, b⟩ | ⟨a, -, b⟩ <;> simp [a, b]
    have s25 : {g : G | (double H H g).ncard = 25} = {g : G | conj g H = H}ᶜ := by
      ext g
      rcases dich g with ⟨a, -, b⟩ | ⟨a, -, b⟩ <;> simp [a, b]
    have c5 : {g : G | (double H H g).ncard = 5}.ncard = 10 := by rw [s5, h10]
    have c25 : {g : G | (double H H g).ncard = 25}.ncard = 50 := by
      have := Set.ncard_add_ncard_compl {g : G | conj g H = H}
      rw [h10, hG] at this
      rw [s25]; omega
    have k5 := count H H 5
    have k25 := count H H 25
    rw [c5] at k5
    rw [c25] at k25
    exact ⟨by omega, by omega, dich, c5, c25⟩
  · rw [Nat.card_eq_fintype_card]; decide +kernel
  · simp only [conj_zpowers, mem_five]
    rw [← Nat.card_coe_set_eq]
    change Nat.card {g : A5 // ∃ i : Fin 5, five ^ (i : ℕ) = g * five * g⁻¹} = 10
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    decide +kernel

/-! ### Sizes that can occur -/

/-- The elements of a commutative group with `x ^ n = 1`. -/
def torsion (G : Type) [CommGroup G] (n : ℕ) : Subgroup G := (powMonoidHom n : G →* G).ker

/-- The residues modulo `12`, written multiplicatively. -/
abbrev C12 := Multiplicative (ZMod 12)

/-- The pairs of a residue modulo `4` and a residue modulo `6`. -/
abbrev C46 := Multiplicative (ZMod 4) × Multiplicative (ZMod 6)

/-- `dev.grp.cosets.double-cosets.count/sizes-for-four-and-six`: if `H` has `4` elements and `K` has
`6`, in any group, then `|HgK|` is a multiple of `4`, of `6` and of `12` and divides `24`, so it is
`12` or `24`, and not `4`, `6` or `18`. Both sizes occur for `g = e`: `12` for the subgroups with `4`
and `6` elements of the residues modulo `12`, where `HK` is everything, and `24` for the pairs
`(x, 0)` and the pairs `(0, y)` with `x` modulo `4` and `y` modulo `6`. -/
theorem sizes_for_four_and_six :
    (∀ (G : Type*) [Group G] (H K : Subgroup G) (g : G), Nat.card H = 4 → Nat.card K = 6 →
      (4 ∣ (double H K g).ncard ∧ 6 ∣ (double H K g).ncard ∧ 12 ∣ (double H K g).ncard ∧
        (double H K g).ncard ∣ 24) ∧
      ((double H K g).ncard = 12 ∨ (double H K g).ncard = 24) ∧
      (double H K g).ncard ≠ 4 ∧ (double H K g).ncard ≠ 6 ∧ (double H K g).ncard ≠ 18) ∧
    (∃ H K : Subgroup C12, Nat.card H = 4 ∧ Nat.card K = 6 ∧
      double H K 1 = Set.univ ∧ (double H K 1).ncard = 12) ∧
    (Nat.card (Subgroup.prod ⊤ ⊥ : Subgroup C46) = 4 ∧
      Nat.card (Subgroup.prod ⊥ ⊤ : Subgroup C46) = 6 ∧
      (double (Subgroup.prod ⊤ ⊥ : Subgroup C46) (Subgroup.prod ⊥ ⊤) 1).ncard = 24) := by
  refine ⟨?_, ⟨torsion C12 4, torsion C12 6, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩
  · intro G _ H K g hH hK
    have : Finite H := Nat.finite_of_card_ne_zero (by rw [hH]; decide)
    have : Finite K := Nat.finite_of_card_ne_zero (by rw [hK]; decide)
    have a := left_dvd H K g
    have b := right_dvd H K g
    have c : (double H K g).ncard ∣ 24 := ⟨_, by rw [size H K g, hH, hK]⟩
    rw [hH] at a
    rw [hK] at b
    generalize (double H K g).ncard = n at a b c
    have hn : n ≤ 24 := Nat.le_of_dvd (by norm_num) c
    interval_cases n <;> revert a b c <;> decide
  · change Nat.card {x : C12 // x ^ 4 = 1} = 4
    rw [Nat.card_eq_fintype_card]; decide
  · change Nat.card {x : C12 // x ^ 6 = 1} = 6
    rw [Nat.card_eq_fintype_card]; decide
  · have u : double (torsion C12 4) (torsion C12 6) 1 = Set.univ := by
      rw [Set.eq_univ_iff_forall]
      change ∀ x : C12, ∃ h : C12, h ^ 4 = 1 ∧ ∃ k : C12, k ^ 6 = 1 ∧ h * 1 * k = x
      decide +kernel
    refine ⟨u, ?_⟩
    rw [u, Set.ncard_univ]; simp
  · rw [Nat.card_congr (Subgroup.prodEquiv _ _).toEquiv, Nat.card_prod]; simp
  · rw [Nat.card_congr (Subgroup.prodEquiv _ _).toEquiv, Nat.card_prod]; simp
  · have u : double (Subgroup.prod ⊤ ⊥ : Subgroup C46) (Subgroup.prod ⊥ ⊤) 1 = Set.univ := by
      rw [Set.eq_univ_iff_forall]
      rintro ⟨x, y⟩
      exact ⟨(x, 1), by simp [Subgroup.mem_prod], (1, y), by simp [Subgroup.mem_prod], by simp⟩
    rw [u, Set.ncard_univ]; simp

/-- The even permutations of `1, 2, 3, 4`. -/
abbrev A4 := alternatingGroup (Fin 4)

/-- `(1 2 3)`. -/
def three : A4 := ⟨[0, 1, 2].formPerm, Equiv.Perm.mem_alternatingGroup.mpr (by decide +kernel)⟩

/-- `(1 2)(3 4)`. -/
def twoTwo : A4 :=
  ⟨Equiv.swap 0 1 * Equiv.swap 2 3, Equiv.Perm.mem_alternatingGroup.mpr (by decide +kernel)⟩

/-- If `|H|` and `|K|` have no common divisor but `1`, every overlap is trivial and every double coset
has `|H| · |K|` elements. -/
theorem coprime {G : Type*} [Group G] (H K : Subgroup G) [Finite H] [Finite K]
    (h : (Nat.card H).Coprime (Nat.card K)) (g : G) :
    H ⊓ conj g K = ⊥ ∧ (double H K g).ncard = Nat.card H * Nat.card K := by
  have b : H ⊓ conj g K = ⊥ :=
    disjoint_iff.1 (Subgroup.disjoint_of_coprime_natCard (by rwa [card_conj]))
  have s := size H K g
  rw [b, Subgroup.card_bot, mul_one] at s
  exact ⟨b, s⟩

/-- `dev.grp.cosets.double-cosets.count/equal-without-normal`: no. In the even permutations of
`1, 2, 3, 4` let `H` be generated by `(1 2 3)` and `K` by `(1 2)(3 4)`. Neither is normal, `H` has
`3` elements and each conjugate of `K` has `2`, every overlap `H ∩ gKg⁻¹` is trivial, and every
double coset has `6` elements. -/
theorem equal_without_normal :
    (¬ ∀ (G : Type) [Group G] [Finite G] (H K : Subgroup G),
      (∀ g g' : G, (double H K g).ncard = (double H K g').ncard) → H.Normal ∨ K.Normal) ∧
    (¬ (Subgroup.zpowers three).Normal ∧ ¬ (Subgroup.zpowers twoTwo).Normal ∧
      Nat.card (Subgroup.zpowers three) = 3 ∧
      ∀ g : A4, Nat.card (conj g (Subgroup.zpowers twoTwo)) = 2 ∧
        Subgroup.zpowers three ⊓ conj g (Subgroup.zpowers twoTwo) = ⊥ ∧
        (double (Subgroup.zpowers three) (Subgroup.zpowers twoTwo) g).ncard = 6) := by
  have o3 : orderOf three = 3 :=
    have : Fact (Nat.Prime 3) := ⟨by norm_num⟩
    orderOf_eq_prime (by decide +kernel) (by decide +kernel)
  have o2 : orderOf twoTwo = 2 := orderOf_eq_prime (by decide +kernel) (by decide +kernel)
  have c3 : Nat.card (Subgroup.zpowers three) = 3 := by rw [Nat.card_zpowers, o3]
  have c2 : Nat.card (Subgroup.zpowers twoTwo) = 2 := by rw [Nat.card_zpowers, o2]
  have n3 : ¬ (Subgroup.zpowers three).Normal := by
    intro n
    have h := n.conj_mem three (Subgroup.mem_zpowers _) twoTwo
    rw [mem_zpowers_iff_mem_range_orderOf, o3] at h
    revert h; decide +kernel
  have n2 : ¬ (Subgroup.zpowers twoTwo).Normal := by
    intro n
    have h := n.conj_mem twoTwo (Subgroup.mem_zpowers _) three
    rw [mem_zpowers_iff_mem_range_orderOf, o2] at h
    revert h; decide +kernel
  have key (g : A4) := coprime (Subgroup.zpowers three) (Subgroup.zpowers twoTwo)
    (by rw [c3, c2]; decide) g
  have six (g : A4) :
      (double (Subgroup.zpowers three) (Subgroup.zpowers twoTwo) g).ncard = 6 := by
    rw [(key g).2, c3, c2]
  exact ⟨fun h => (h A4 _ _ fun g g' => by rw [six g, six g']).elim n3 n2, n3, n2, c3,
    fun g => ⟨by rw [card_conj, c2], (key g).1, six g⟩⟩

end Arche.Drills.Items.DoubleCosets
