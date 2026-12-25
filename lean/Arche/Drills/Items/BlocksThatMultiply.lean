import Mathlib.Basic.Real.Basic
import Mathlib.Data.Fintype.Perm
import Mathlib.GroupTheory.Coset.Basic
import Mathlib.GroupTheory.Perm.Cycle.Concrete
import Mathlib.GroupTheory.QuotientGroup.Defs
import Mathlib.Order.Setoid.Partition
import Mathlib.Tactic

/-!
Certificates for the drills of
`library/drills/dev.grp.cosets.normal-subgroups.blocks-that-multiply.yaml`.

A cut of `G` into blocks is a set `C` of subsets of `G` with `Setoid.IsPartition C`: no block is
empty, and every element lies in exactly one block. The points `1, 2, 3` of a permutation are
`0, 1, 2`, and the products `f * g` of permutations are read from right to left. The residues modulo
`n` are `ZMod n`, and the real numbers other than `0` are `ℝˣ`. In a group written with a plus sign
`AddSubgroup` stands for `Subgroup`.
-/

set_option autoImplicit false

namespace Arche.Drills.Items.BlocksThatMultiply

/-! ### One block or more? -/

/-- The left cosets of `H` in which the products `ab` with `a ∈ A` and `b ∈ B` lie. -/
def hit {G : Type*} [Group G] (H : Subgroup G) (A B : Set G) : Set (G ⧸ H) :=
  {q | ∃ a ∈ A, ∃ b ∈ B, ((a * b : G) : G ⧸ H) = q}

/-- The left coset `aH`. -/
def coset {G : Type*} [Group G] (a : G) (H : Subgroup G) : Set G := (fun h => a * h) '' H

/-- The products of the members of `aH` and `bH` lie in the cosets of `ahb` with `h ∈ H`. -/
theorem hit_eq {G : Type*} [Group G] (H : Subgroup G) (a b : G) :
    hit H (coset a H) (coset b H) = (fun h => ((a * h * b : G) : G ⧸ H)) '' H := by
  ext q
  constructor
  · rintro ⟨_, ⟨h, hh, rfl⟩, _, ⟨k, hk, rfl⟩, rfl⟩
    refine ⟨h, hh, QuotientGroup.eq.2 ?_⟩
    have e : (a * h * b)⁻¹ * (a * h * (b * k)) = k := by group
    exact e.symm ▸ hk
  · rintro ⟨h, hh, rfl⟩
    exact ⟨a * h, ⟨h, hh, rfl⟩, b, ⟨1, H.one_mem, mul_one b⟩, rfl⟩

/-- The permutations `e`, `(1 2 3)`, `(1 3 2)` form a subgroup. -/
theorem three_cycles : ∃ H : Subgroup (Equiv.Perm (Fin 3)),
    (H : Set (Equiv.Perm (Fin 3))) = {1, c[0, 1, 2], c[0, 2, 1]} := by
  refine ⟨⟨⟨⟨{1, c[0, 1, 2], c[0, 2, 1]}, ?_⟩, ?_⟩, ?_⟩, rfl⟩
  · intro x y hx hy
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at *
    revert x y; decide +kernel
  · simp
  · intro x hx
    change x ∈ ({1, c[0, 1, 2], c[0, 2, 1]} : Set (Equiv.Perm (Fin 3))) at hx
    change x⁻¹ ∈ ({1, c[0, 1, 2], c[0, 2, 1]} : Set (Equiv.Perm (Fin 3)))
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at *
    revert x; decide +kernel

/-- Drill `dev.grp.cosets.normal-subgroups.blocks-that-multiply/blocks-hit`. For the subgroup
`H = {e, (1 3)}` the products lie in `2`, `1`, `2` left cosets of `H` in the first three rows, and
for `H = {e, (1 2 3), (1 3 2)}` in `1` in the last. Both subgroups exist. In every group the
products of the members of `aH` and `bH` lie in the cosets of the elements `ahb` with `h ∈ H`, and
a factor from `H` at the end does not change the left coset. The products that the explanation
computes are right. -/
theorem blocks_hit :
    (∀ H : Subgroup (Equiv.Perm (Fin 3)), (H : Set (Equiv.Perm (Fin 3))) = {1, c[0, 2]} →
      (hit H (coset c[0, 1] H) (coset c[0, 1] H)).ncard = 2 ∧
      (hit H (coset c[0, 1] H) H).ncard = 1 ∧
      (hit H H (coset c[0, 1] H)).ncard = 2) ∧
    (∀ H : Subgroup (Equiv.Perm (Fin 3)),
      (H : Set (Equiv.Perm (Fin 3))) = {1, c[0, 1, 2], c[0, 2, 1]} →
      (hit H (coset c[0, 2] H) (coset c[0, 2] H)).ncard = 1) ∧
    ((∃ H : Subgroup (Equiv.Perm (Fin 3)), (H : Set (Equiv.Perm (Fin 3))) = {1, c[0, 2]}) ∧
      ∃ H : Subgroup (Equiv.Perm (Fin 3)),
        (H : Set (Equiv.Perm (Fin 3))) = {1, c[0, 1, 2], c[0, 2, 1]}) ∧
    (∀ (G : Type*) [Group G] (H : Subgroup G) (a b : G),
      hit H (coset a H) (coset b H) = (fun h => ((a * h * b : G) : G ⧸ H)) '' H ∧
      ∀ k ∈ H, ((a * k : G) : G ⧸ H) = a) ∧
    ((c[0, 1] * c[0, 1] : Equiv.Perm (Fin 3)) = 1 ∧
      (c[0, 1] * c[0, 2] * c[0, 1] : Equiv.Perm (Fin 3)) = c[1, 2] ∧
      (c[0, 2] * c[0, 1] : Equiv.Perm (Fin 3)) = c[0, 1, 2] ∧
      (c[1, 2] * c[0, 2] : Equiv.Perm (Fin 3)) = c[0, 1, 2]) := by
  have self : ∀ H : Subgroup (Equiv.Perm (Fin 3)), (H : Set (Equiv.Perm (Fin 3))) = coset 1 H :=
    fun H => by simp [coset]
  have mem : ∀ (H : Subgroup (Equiv.Perm (Fin 3))) (S : Set (Equiv.Perm (Fin 3))),
      (H : Set (Equiv.Perm (Fin 3))) = S → ∀ x, x ∈ H ↔ x ∈ S := fun H S h x => by
    rw [← h, SetLike.mem_coe]
  refine ⟨fun H h => ⟨?_, ?_, ?_⟩, fun H h => ?_, ⟨⟨⟨⟨⟨{1, c[0, 2]}, ?_⟩, ?_⟩, ?_⟩, rfl⟩,
    three_cycles⟩, fun G _ H a b => ⟨hit_eq H a b, ?_⟩,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  · rw [hit_eq, h, Set.image_pair, Set.ncard_pair]
    rw [Ne, QuotientGroup.eq, mem H _ h]
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    decide +kernel
  · have e := hit_eq H c[0, 1] 1
    rw [← self H] at e
    rw [e, h, Set.image_pair, Set.ncard_eq_one]
    refine ⟨((c[0, 1] * 1 * 1 : Equiv.Perm (Fin 3)) : _ ⧸ H), ?_⟩
    rw [← QuotientGroup.eq.2 ((mem H _ h ((c[0, 1] * 1 * 1)⁻¹ * (c[0, 1] * c[0, 2] * 1))).2 ?_),
      Set.pair_eq_singleton]
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    decide +kernel
  · have e := hit_eq H 1 c[0, 1]
    rw [← self H] at e
    rw [e, h, Set.image_pair, Set.ncard_pair]
    rw [Ne, QuotientGroup.eq, mem H _ h]
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    decide +kernel
  · rw [hit_eq, Set.ncard_eq_one]
    refine ⟨((1 : Equiv.Perm (Fin 3)) : _ ⧸ H), Set.eq_singleton_iff_unique_mem.2 ⟨?_, ?_⟩⟩
    · refine ⟨1, H.one_mem, congrArg _ ?_⟩
      decide +kernel
    · rintro _ ⟨x, hx, rfl⟩
      rw [h] at hx
      refine (QuotientGroup.eq.2 ((mem H _ h _).2 ?_)).symm
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx ⊢
      revert x; decide +kernel
  · intro x y hx hy
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at *
    revert x y; decide +kernel
  · simp
  · intro x hx
    change x ∈ ({1, c[0, 2]} : Set (Equiv.Perm (Fin 3))) at hx
    change x⁻¹ ∈ ({1, c[0, 2]} : Set (Equiv.Perm (Fin 3)))
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at *
    revert x; decide +kernel
  · intro k hk
    exact (QuotientGroup.eq.2 (by simpa using hk)).symm

/-! ### Another name, the same answer? -/

/-- The rule `f`, stated through integers `p` and `q > 0`, depends only on the number `p / q`. -/
def OnlyOnTheNumber {β : Type*} (f : ℤ → ℤ → β) : Prop :=
  ∀ p q p' q' : ℤ, 0 < q → 0 < q' → (p : ℚ) / q = p' / q' → f p q = f p' q'

/-- Drill `dev.grp.cosets.normal-subgroups.blocks-that-multiply/names-of-a-fraction`. The rules
`p²/q²`, `(p + q)/q` and "is `p > q`?" depend only on the number `x = p/q`; they give `x²`, `x + 1`
and whether `x > 1`. The rules `p + q` and `(p + 1)/(q + 1)` do not: `1/2 = 2/4`, and they give `3`
and `6`, and `2/3` and `3/5`. -/
theorem names_of_a_fraction :
    (OnlyOnTheNumber (fun p q => (p : ℚ) ^ 2 / (q : ℚ) ^ 2) ∧
      ¬ OnlyOnTheNumber (fun p q => p + q) ∧
      OnlyOnTheNumber (fun p q => ((p : ℚ) + q) / q) ∧
      ¬ OnlyOnTheNumber (fun p q => ((p : ℚ) + 1) / (q + 1)) ∧
      OnlyOnTheNumber (fun p q => p > q)) ∧
    (∀ p q : ℤ, 0 < q → (p : ℚ) ^ 2 / (q : ℚ) ^ 2 = ((p : ℚ) / q) ^ 2 ∧
      ((p : ℚ) + q) / q = (p : ℚ) / q + 1 ∧ (p > q ↔ (p : ℚ) / q > 1)) ∧
    ((1 : ℚ) / 2 = 2 / 4 ∧ (1 : ℤ) + 2 = 3 ∧ (2 : ℤ) + 4 = 6 ∧
      ((1 : ℚ) + 1) / (2 + 1) = 2 / 3 ∧ ((2 : ℚ) + 1) / (4 + 1) = 3 / 5 ∧ (2 : ℚ) / 3 ≠ 3 / 5) := by
  have key : ∀ p q : ℤ, 0 < q → (p : ℚ) ^ 2 / (q : ℚ) ^ 2 = ((p : ℚ) / q) ^ 2 ∧
      ((p : ℚ) + q) / q = (p : ℚ) / q + 1 ∧ (p > q ↔ (p : ℚ) / q > 1) := by
    intro p q hq
    have h : (0 : ℚ) < q := by exact_mod_cast hq
    refine ⟨(div_pow _ _ _).symm, by rw [add_div, div_self h.ne'], ?_⟩
    rw [gt_iff_lt, gt_iff_lt, one_lt_div h, Int.cast_lt]
  refine ⟨⟨?_, fun h => ?_, ?_, fun h => ?_, ?_⟩, key, by norm_num⟩
  · intro p q p' q' hq hq' e
    simp only [(key p q hq).1, (key p' q' hq').1, e]
  · have := h 1 2 2 4 (by norm_num) (by norm_num) (by norm_num)
    norm_num at this
  · intro p q p' q' hq hq' e
    simp only [(key p q hq).2.1, (key p' q' hq').2.1, e]
  · have := h 1 2 2 4 (by norm_num) (by norm_num) (by norm_num)
    norm_num at this
  · intro p q p' q' hq hq' e
    exact propext ((key p q hq).2.2.trans (e ▸ (key p' q' hq').2.2.symm))

/-! ### Carry it past -/

/-- Drill `dev.grp.cosets.normal-subgroups.blocks-that-multiply/carry-past-a-swap`. The set
`N = {e, (1 2 3), (1 3 2)}` is a normal subgroup, and the only `n` with `(1 2)(1 2 3) = n (1 2)` is
`(1 3 2)`, which lies in `N`. So `(1 2 3)` and `e` are wrong, and so is "for no `n` in `N`". The
swap is its own inverse, `(1 2)(1 2 3)(1 2) = (1 3 2)`, and this sends `1` to `3`, `3` to `2` and
`2` to `1`. -/
theorem carry_past_a_swap :
    (∃ N : Subgroup (Equiv.Perm (Fin 3)), N.Normal ∧
      (N : Set (Equiv.Perm (Fin 3))) = {1, c[0, 1, 2], c[0, 2, 1]} ∧
      (∀ n ∈ N, c[0, 1] * c[0, 1, 2] = n * c[0, 1] ↔ n = c[0, 2, 1]) ∧
      ∃ n ∈ N, c[0, 1] * c[0, 1, 2] = n * c[0, 1]) ∧
    ((c[0, 1] * c[0, 1, 2] : Equiv.Perm (Fin 3)) = c[0, 2, 1] * c[0, 1] ∧
      (c[0, 1] * c[0, 1, 2] : Equiv.Perm (Fin 3)) ≠ c[0, 1, 2] * c[0, 1] ∧
      (c[0, 1] * c[0, 1, 2] : Equiv.Perm (Fin 3)) ≠ 1 * c[0, 1]) ∧
    ((c[0, 1] : Equiv.Perm (Fin 3))⁻¹ = c[0, 1] ∧
      (c[0, 1] * c[0, 1, 2] * c[0, 1] : Equiv.Perm (Fin 3)) = c[0, 2, 1] ∧
      (c[0, 2, 1] : Equiv.Perm (Fin 3)) 0 = 2 ∧ (c[0, 2, 1] : Equiv.Perm (Fin 3)) 2 = 1 ∧
      (c[0, 2, 1] : Equiv.Perm (Fin 3)) 1 = 0) := by
  obtain ⟨N, hN⟩ := three_cycles
  have mem : ∀ x, x ∈ N ↔ x = 1 ∨ x = c[0, 1, 2] ∨ x = c[0, 2, 1] := fun x => by
    rw [← SetLike.mem_coe, hN]; rfl
  refine ⟨⟨N, ⟨fun n hn g => ?_⟩, hN, fun n hn => ?_, c[0, 2, 1], (mem _).2 (Or.inr (Or.inr rfl)),
    by decide +kernel⟩, by decide +kernel, by decide +kernel⟩
  · rw [mem] at *
    revert n g; decide +kernel
  · clear hn mem hN
    revert n; decide +kernel

/-! ### Which form fits? -/

/-- If `ab ≠ ba` and `c = (ab)⁻¹`, then `abc = e`, but `acb` and `cba` are not `e`. -/
theorem not_turned {G : Type*} [Group G] (a b c : G) (ne : a * b ≠ b * a) (hc : c = (a * b)⁻¹) :
    a * b * c = 1 ∧ a * c * b = a * b⁻¹ * a⁻¹ * b ∧ c * b * a = b⁻¹ * a⁻¹ * b * a ∧
      a * c * b ∉ (⊥ : Subgroup G) ∧ c * b * a ∉ (⊥ : Subgroup G) := by
  subst hc
  refine ⟨by group, by group, by group, fun h => ne ?_, fun h => ne ?_⟩
  · rw [Subgroup.mem_bot] at h
    calc a * b = a * b * a⁻¹ * (a * (a * b)⁻¹ * b) * a := by rw [h]; group
      _ = b * a := by group
  · rw [Subgroup.mem_bot] at h
    calc a * b = a * b * ((a * b)⁻¹ * b * a) := by rw [h, mul_one]
      _ = b * a := by group

/-- Drill `dev.grp.cosets.normal-subgroups.blocks-that-multiply/turn-a-product-round`. If `H` is a
normal subgroup of any group and `abc ∈ H`, then `bca`, `cab` and `c⁻¹b⁻¹a⁻¹` lie in `H`; the first
two are conjugates of `abc`, and the third is its inverse. In every group with `ab ≠ ba`, take
`H = {e}` and `c = (ab)⁻¹`: then `abc` lies in `H`, and `acb = ab⁻¹a⁻¹b` and `cba = b⁻¹a⁻¹ba` do
not.
There are such `a` and `b`, so `acb` and `cba` are not sure to lie in `H`. -/
theorem turn_a_product_round :
    (∀ (G : Type*) [Group G] (H : Subgroup G) (a b c : G), H.Normal → a * b * c ∈ H →
      b * c * a ∈ H ∧ c * a * b ∈ H ∧ c⁻¹ * b⁻¹ * a⁻¹ ∈ H) ∧
    (∀ (G : Type*) [Group G] (a b c : G), b * c * a = a⁻¹ * (a * b * c) * a ∧
      c * a * b = c * (a * b * c) * c⁻¹ ∧ c⁻¹ * b⁻¹ * a⁻¹ = (a * b * c)⁻¹) ∧
    (∀ (G : Type*) [Group G] (a b c : G), a * b ≠ b * a → c = (a * b)⁻¹ →
      a * b * c = 1 ∧ a * c * b = a * b⁻¹ * a⁻¹ * b ∧ c * b * a = b⁻¹ * a⁻¹ * b * a ∧
      a * c * b ∉ (⊥ : Subgroup G) ∧ c * b * a ∉ (⊥ : Subgroup G)) ∧
    (∃ (G : Type) (_ : Group G) (H : Subgroup G) (a b c : G),
      H.Normal ∧ a * b * c ∈ H ∧ a * c * b ∉ H ∧ c * b * a ∉ H) := by
  refine ⟨fun G _ H a b c n h => ⟨?_, ?_, ?_⟩, fun G _ a b c => ⟨by group, by group, by group⟩,
    fun G _ => not_turned,
    Equiv.Perm (Fin 3), inferInstance, ⊥, c[0, 1], c[0, 2], (c[0, 1] * c[0, 2])⁻¹,
    inferInstance, ?_⟩
  · have := n.conj_mem _ h a⁻¹
    rwa [show a⁻¹ * (a * b * c) * a⁻¹⁻¹ = b * c * a by group] at this
  · have := n.conj_mem _ h c
    rwa [show c * (a * b * c) * c⁻¹ = c * a * b by group] at this
  · have := H.inv_mem h
    rwa [show (a * b * c)⁻¹ = c⁻¹ * b⁻¹ * a⁻¹ by group] at this
  · obtain ⟨h1, -, -, h2, h3⟩ :=
      not_turned (c[0, 1] : Equiv.Perm (Fin 3)) c[0, 2] _ (by decide +kernel) rfl
    exact ⟨by rw [h1]; exact one_mem _, h2, h3⟩

/-! ### Cuts that work -/

/-- The block of a sum depends only on the blocks of the two summands: for any two blocks `A` and
`B` there is one block that contains all sums `a + b` with `a ∈ A` and `b ∈ B`. -/
def BlocksAdd {G : Type*} [Add G] (C : Set (Set G)) : Prop :=
  ∀ A ∈ C, ∀ B ∈ C, ∃ D ∈ C, ∀ a ∈ A, ∀ b ∈ B, a + b ∈ D

/-- The block of a product depends only on the blocks of the two factors: for any two blocks `A` and
`B` there is one block that contains all products `ab` with `a ∈ A` and `b ∈ B`. -/
@[to_additive existing BlocksAdd]
def BlocksMultiply {G : Type*} [Mul G] (C : Set (Set G)) : Prop :=
  ∀ A ∈ C, ∀ B ∈ C, ∃ D ∈ C, ∀ a ∈ A, ∀ b ∈ B, a * b ∈ D

/-- Two blocks of a cut with a common element are equal. -/
theorem same_block {X : Type*} {C : Set (Set X)} (hC : Setoid.IsPartition C) {A B : Set X} {x : X}
    (hA : A ∈ C) (hB : B ∈ C) (xA : x ∈ A) (xB : x ∈ B) : A = B :=
  (hC.2 x).unique ⟨hA, xA⟩ ⟨hB, xB⟩

/-- If the blocks multiply, the block of `a` is `aN`, where `N` is the block of `e`. -/
@[to_additive block_eq_add /-- If the blocks can be added, the block of `a` is
`a + N`, where `N` is the block of `0`. -/]
theorem block_eq {G : Type*} [Group G] {C : Set (Set G)} (hC : Setoid.IsPartition C)
    (hm : BlocksMultiply C) {N A : Set G} (hN : N ∈ C) (one : 1 ∈ N) (hA : A ∈ C) {a : G}
    (ha : a ∈ A) : A = (fun n => a * n) '' N := by
  ext b
  constructor
  · intro hb
    obtain ⟨I, ⟨hI, i⟩, -⟩ := hC.2 a⁻¹
    obtain ⟨D, hD, d⟩ := hm I hI A hA
    have e : D = N := same_block hC hD hN (inv_mul_cancel a ▸ d _ i _ ha) one
    exact ⟨a⁻¹ * b, e ▸ d _ i _ hb, mul_inv_cancel_left a b⟩
  · rintro ⟨n, hn, rfl⟩
    obtain ⟨D, hD, d⟩ := hm A hA N hN
    have e : D = A := same_block hC hD hA (mul_one a ▸ d _ ha _ one) ha
    exact e ▸ d _ ha _ hn

/-- If the blocks multiply, the block of `e` is a normal subgroup, and the blocks are its cosets. -/
@[to_additive normal_of_blocks_add /-- If the blocks can be added, the block of `0` is a normal
subgroup, and the blocks are its cosets. -/]
theorem normal_of_blocks {G : Type*} [Group G] {C : Set (Set G)} (hC : Setoid.IsPartition C)
    (hm : BlocksMultiply C) {A : Set G} (hA : A ∈ C) (one : 1 ∈ A) :
    ∃ N : Subgroup G, N.Normal ∧ (N : Set G) = A ∧
      C = Set.range fun a : G => (fun n => a * n) '' (N : Set G) := by
  have inv : ∀ g : G, ∀ B ∈ C, g ∈ B → ∀ x ∈ B, x * g⁻¹ ∈ A := by
    intro g B hB hg x hx
    obtain ⟨I, ⟨hI, i⟩, -⟩ := hC.2 g⁻¹
    obtain ⟨D, hD, d⟩ := hm B hB I hI
    have e : D = A := same_block hC hD hA (mul_inv_cancel g ▸ d _ hg _ i) one
    exact e ▸ d _ hx _ i
  let N : Subgroup G :=
    { carrier := A
      one_mem' := one
      mul_mem' := by
        intro x y hx hy
        obtain ⟨D, hD, d⟩ := hm A hA A hA
        have e : D = A := same_block hC hD hA (mul_one (1 : G) ▸ d _ one _ one) one
        exact e ▸ d _ hx _ hy
      inv_mem' := by
        intro x hx
        exact one_mul x⁻¹ ▸ inv x A hA hx 1 one }
  refine ⟨N, ⟨fun n hn g => ?_⟩, rfl, ?_⟩
  · obtain ⟨B, ⟨hB, b⟩, -⟩ := hC.2 g
    refine inv g B hB b _ ?_
    rw [block_eq hC hm hA one hB b]
    exact ⟨n, hn, rfl⟩
  · ext B
    constructor
    · intro hB
      obtain ⟨b, hb⟩ := Set.ne_empty_iff_nonempty.1 fun h => hC.1 (h ▸ hB)
      exact ⟨b, (block_eq hC hm hA one hB hb).symm⟩
    · rintro ⟨a, rfl⟩
      obtain ⟨B, ⟨hB, b⟩, -⟩ := hC.2 a
      change (fun n => a * n) '' A ∈ C
      rw [← block_eq hC hm hA one hB b]
      exact hB

/-- The cosets of a normal subgroup cut the group into blocks that multiply. -/
@[to_additive blocks_of_normal_add /-- The cosets of a normal subgroup cut the group into blocks
that can be added. -/]
theorem blocks_of_normal {G : Type*} [Group G] (N : Subgroup G) (hN : N.Normal) :
    Setoid.IsPartition (Set.range fun a : G => (fun n => a * n) '' (N : Set G)) ∧
      BlocksMultiply (Set.range fun a : G => (fun n => a * n) '' (N : Set G)) := by
  refine ⟨⟨?_, fun a => ⟨(fun n => a * n) '' (N : Set G),
    ⟨⟨a, rfl⟩, 1, N.one_mem, mul_one a⟩, ?_⟩⟩, ?_⟩
  · rintro ⟨a, h⟩
    exact Set.notMem_empty (a * 1) (h ▸ ⟨1, N.one_mem, rfl⟩)
  · rintro _ ⟨⟨b, rfl⟩, n, hn, rfl⟩
    ext x
    constructor
    · rintro ⟨m, hm, rfl⟩
      exact ⟨n⁻¹ * m, N.mul_mem (N.inv_mem hn) hm, by simp [mul_assoc]⟩
    · rintro ⟨m, hm, rfl⟩
      exact ⟨n * m, N.mul_mem hn hm, by simp [mul_assoc]⟩
  · rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩
    refine ⟨_, ⟨a * b, rfl⟩, ?_⟩
    rintro _ ⟨n, hn, rfl⟩ _ ⟨m, hm, rfl⟩
    refine ⟨b⁻¹ * n * b * m, N.mul_mem ?_ hm, by simp [mul_assoc]⟩
    simpa using hN.conj_mem n hn b⁻¹

/-- The sets on which a map onto `I` is constant are the blocks of a cut. -/
theorem cut_of_colours {X I : Type*} (f : X → I) (hf : Function.Surjective f) :
    Setoid.IsPartition (Set.range fun i => f ⁻¹' {i}) := by
  refine ⟨?_, fun x => ⟨f ⁻¹' {f x}, ⟨⟨_, rfl⟩, rfl⟩, ?_⟩⟩
  · rintro ⟨i, h⟩
    obtain ⟨x, hx⟩ := hf i
    exact Set.notMem_empty x (h ▸ hx)
  · rintro _ ⟨⟨i, rfl⟩, h⟩
    rw [show f x = i from h]

/-- The integers: the negative ones, `{0}`, the positive ones. -/
def signs : Set (Set ℤ) := {{x | x < 0}, {0}, {x | 0 < x}}

/-- The residues modulo `6`: `{0, 3}`, `{1, 4}`, `{2, 5}`. -/
def opposite : Set (Set (ZMod 6)) := {{0, 3}, {1, 4}, {2, 5}}

/-- The residues modulo `6`: `{0, 1}`, `{2, 3}`, `{4, 5}`. -/
def neighbours : Set (Set (ZMod 6)) := {{0, 1}, {2, 3}, {4, 5}}

/-- The real numbers other than `0`: the positive ones, the negative ones. -/
def realSigns : Set (Set ℝˣ) := {{x : ℝˣ | 0 < (x : ℝ)}, {x : ℝˣ | (x : ℝ) < 0}}

/-- The residues modulo `4`: `{0}`, `{2}`, `{1, 3}`. -/
def oddTogether : Set (Set (ZMod 4)) := {{0}, {2}, {1, 3}}

/-- Three sets are the blocks of a cut if they are the fibres of a map onto three colours. -/
theorem cut_of_three {X : Type*} (f : X → Fin 3) (hf : Function.Surjective f) {A B D : Set X}
    (hA : ∀ x, x ∈ A ↔ f x = 0) (hB : ∀ x, x ∈ B ↔ f x = 1) (hD : ∀ x, x ∈ D ↔ f x = 2) :
    Setoid.IsPartition ({A, B, D} : Set (Set X)) := by
  have h := cut_of_colours f hf
  have e : (Set.range fun i => f ⁻¹' {i}) = {A, B, D} := by
    rw [show A = f ⁻¹' {0} from Set.ext hA, show B = f ⁻¹' {1} from Set.ext hB,
      show D = f ⁻¹' {2} from Set.ext hD]
    ext y
    simp only [Set.mem_range, Fin.exists_fin_succ, Set.mem_insert_iff, Set.mem_singleton_iff]
    simp [eq_comm]
  rwa [e] at h

theorem signs_partition : Setoid.IsPartition signs := by
  refine cut_of_three (fun x : ℤ => if x < 0 then (0 : Fin 3) else if x = 0 then 1 else 2) ?_
    (fun x => ?_) (fun x => ?_) (fun x => ?_)
  · intro i
    fin_cases i
    exacts [⟨-1, by simp⟩, ⟨0, by simp⟩, ⟨1, by simp⟩]
  all_goals
    rcases lt_trichotomy x 0 with h | h | h
    · simp [h, h.ne, h.le]
    · simp [h]
    · simp [h, h.ne', not_lt.2 h.le]

theorem opposite_partition : Setoid.IsPartition opposite := by
  let f : ZMod 6 → Fin 3 := fun x =>
    if x = 0 ∨ x = 3 then 0 else if x = 1 ∨ x = 4 then 1 else 2
  have h0 : ∀ x : ZMod 6, (x = 0 ∨ x = 3) ↔ f x = 0 := by decide
  have h1 : ∀ x : ZMod 6, (x = 1 ∨ x = 4) ↔ f x = 1 := by decide
  have h2 : ∀ x : ZMod 6, (x = 2 ∨ x = 5) ↔ f x = 2 := by decide
  exact cut_of_three f (by decide) h0 h1 h2

theorem neighbours_partition : Setoid.IsPartition neighbours := by
  let f : ZMod 6 → Fin 3 := fun x =>
    if x = 0 ∨ x = 1 then 0 else if x = 2 ∨ x = 3 then 1 else 2
  have h0 : ∀ x : ZMod 6, (x = 0 ∨ x = 1) ↔ f x = 0 := by decide
  have h1 : ∀ x : ZMod 6, (x = 2 ∨ x = 3) ↔ f x = 1 := by decide
  have h2 : ∀ x : ZMod 6, (x = 4 ∨ x = 5) ↔ f x = 2 := by decide
  exact cut_of_three f (by decide) h0 h1 h2

theorem oddTogether_partition : Setoid.IsPartition oddTogether := by
  let f : ZMod 4 → Fin 3 := fun x =>
    if x = 0 then 0 else if x = 2 then 1 else 2
  have h0 : ∀ x : ZMod 4, (x = 0) ↔ f x = 0 := by decide
  have h1 : ∀ x : ZMod 4, (x = 2) ↔ f x = 1 := by decide
  have h2 : ∀ x : ZMod 4, (x = 1 ∨ x = 3) ↔ f x = 2 := by decide
  exact cut_of_three f (by decide) h0 h1 h2

/-- The residues `0` and `3` modulo `6`. -/
def zeroThree : AddSubgroup (ZMod 6) where
  carrier := {0, 3}
  zero_mem' := Or.inl rfl
  add_mem' := by
    intro x y hx hy
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at *
    revert x y; decide
  neg_mem' := by
    intro x hx
    change x ∈ ({0, 3} : Set (ZMod 6)) at hx
    change -x ∈ ({0, 3} : Set (ZMod 6))
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at *
    revert x; decide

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

theorem opposite_cosets :
    opposite = Set.range fun a : ZMod 6 => (fun n => a + n) '' (zeroThree : Set (ZMod 6)) := by
  have im : ∀ a : ZMod 6, (fun n => a + n) '' (zeroThree : Set (ZMod 6)) = {a, a + 3} := by
    intro a
    change (fun n => a + n) '' ({0, 3} : Set (ZMod 6)) = _
    rw [Set.image_pair, add_zero]
  simp only [im]
  have three : ∀ a : ZMod 6, ({a + 3, a + 3 + 3} : Set (ZMod 6)) = {a, a + 3} := by
    intro a
    rw [Set.pair_comm, show a + 3 + 3 = a by revert a; decide]
  ext B
  simp only [opposite, Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_range]
  constructor
  · rintro (rfl | rfl | rfl)
    exacts [⟨0, rfl⟩, ⟨1, rfl⟩, ⟨2, rfl⟩]
  · rintro ⟨a, rfl⟩
    have six : ∀ a : ZMod 6, a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 0 + 3 ∨ a = 1 + 3 ∨ a = 2 + 3 := by decide
    rcases six a with rfl | rfl | rfl | rfl | rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr rfl)
    · exact Or.inl (three 0)
    · exact Or.inr (Or.inl (three 1))
    · exact Or.inr (Or.inr (three 2))

theorem realSigns_cosets :
    realSigns = Set.range fun a : ℝˣ => (fun n => a * n) '' (positive : Set ℝˣ) := by
  have im : ∀ a x : ℝˣ, x ∈ (fun n => a * n) '' (positive : Set ℝˣ) ↔
      0 < (a : ℝ)⁻¹ * x := by
    intro a x
    constructor
    · rintro ⟨n, hn, rfl⟩
      have : 0 < (n : ℝ) := hn
      simpa using this
    · intro h
      refine ⟨a⁻¹ * x, ?_, by simp⟩
      change 0 < ((a⁻¹ * x : ℝˣ) : ℝ)
      simpa using h
  have pos : ∀ a : ℝˣ, 0 < (a : ℝ) → (fun n => a * n) '' (positive : Set ℝˣ) =
      {x : ℝˣ | 0 < (x : ℝ)} := by
    intro a ha
    ext x
    rw [im, mul_pos_iff_of_pos_left (inv_pos.2 ha)]; rfl
  have neg : ∀ a : ℝˣ, (a : ℝ) < 0 → (fun n => a * n) '' (positive : Set ℝˣ) =
      {x : ℝˣ | (x : ℝ) < 0} := by
    intro a ha
    ext x
    rw [im]
    exact ⟨fun h => neg_of_mul_pos_right h (inv_lt_zero.2 ha).le,
      fun h => mul_pos_of_neg_of_neg (inv_lt_zero.2 ha) h⟩
  ext B
  simp only [realSigns, Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_range]
  constructor
  · rintro (rfl | rfl)
    exacts [⟨1, pos 1 (by simp)⟩, ⟨-1, neg (-1) (by simp)⟩]
  · rintro ⟨a, rfl⟩
    rcases lt_or_gt_of_ne a.ne_zero with h | h
    exacts [Or.inr (neg a h), Or.inl (pos a h)]

/-- Two sums with summands from the same blocks and different blocks for the results spoil a cut. -/
theorem spoiled {G : Type*} [AddGroup G] {C : Set (Set G)} (hC : Setoid.IsPartition C)
    {A B D : Set G} (hA : A ∈ C) (hB : B ∈ C) (hD : D ∈ C) {a a' b b' : G} (ha : a ∈ A)
    (ha' : a' ∈ A) (hb : b ∈ B) (hb' : b' ∈ B) (h : a + b ∈ D) (h' : a' + b' ∉ D) :
    ¬ BlocksAdd C := by
  intro hm
  obtain ⟨E, hE, e⟩ := hm A hA B hB
  exact h' (same_block hC hE hD (e _ ha _ hb) h ▸ e _ ha' _ hb')

/-- Drill `dev.grp.cosets.normal-subgroups.blocks-that-multiply/which-cuts-multiply`. All five are
cuts into blocks. In the second and in the fourth the block of a product depends only on the blocks
of the two factors, and in the other three it does not. In every group the blocks of a cut multiply
exactly when they are the cosets of a normal subgroup. In the second case these are the cosets of
`{0, 3}`, and in the fourth those of the positive numbers. The sums that the explanation compares
are right. `{0, 1}` is not a subgroup modulo `6`; modulo `4`, `{0}` is one, and `{1, 3}` is none of
its cosets. -/
theorem which_cuts_multiply :
    (Setoid.IsPartition signs ∧ Setoid.IsPartition opposite ∧ Setoid.IsPartition neighbours ∧
      Setoid.IsPartition realSigns ∧ Setoid.IsPartition oddTogether) ∧
    (¬ BlocksAdd signs ∧ BlocksAdd opposite ∧ ¬ BlocksAdd neighbours ∧ BlocksMultiply realSigns ∧
      ¬ BlocksAdd oddTogether) ∧
    (∀ (G : Type*) [Group G] (C : Set (Set G)), Setoid.IsPartition C →
      (BlocksMultiply C ↔ ∃ N : Subgroup G, N.Normal ∧
        C = Set.range fun a : G => (fun n => a * n) '' (N : Set G))) ∧
    (((zeroThree : Set (ZMod 6)) = {0, 3} ∧
        opposite = Set.range fun a : ZMod 6 => (fun n => a + n) '' (zeroThree : Set (ZMod 6))) ∧
      ((positive : Set ℝˣ) = {x : ℝˣ | 0 < (x : ℝ)} ∧
        realSigns = Set.range fun a : ℝˣ => (fun n => a * n) '' (positive : Set ℝˣ))) ∧
    (((1 : ℤ) + (-1) = 0 ∧ (1 : ℤ) + (-2) = -1) ∧
      ((0 : ZMod 6) + 1 = 1 ∧ (1 : ZMod 6) + 1 = 2) ∧
      ((1 : ZMod 4) + 1 = 2 ∧ (1 : ZMod 4) + 3 = 0)) ∧
    ((¬ ∃ N : AddSubgroup (ZMod 6), (N : Set (ZMod 6)) = {0, 1}) ∧
      (∃ N : AddSubgroup (ZMod 4), (N : Set (ZMod 4)) = {0}) ∧
      ∀ a : ZMod 4, (fun n => a + n) '' ({0} : Set (ZMod 4)) ≠ {1, 3}) := by
  have o := blocks_of_normal_add zeroThree inferInstance
  have r := blocks_of_normal positive inferInstance
  rw [← opposite_cosets] at o
  rw [← realSigns_cosets] at r
  refine ⟨⟨signs_partition, o.1, neighbours_partition, r.1, oddTogether_partition⟩,
    ⟨?_, o.2, ?_, r.2, ?_⟩, fun G _ C hC => ⟨fun hm => ?_, ?_⟩,
    ⟨⟨rfl, opposite_cosets⟩, rfl, realSigns_cosets⟩, by decide, ?_, ⟨⊥, by simp⟩, fun a h => ?_⟩
  · exact spoiled signs_partition (A := {x | 0 < x}) (B := {x | x < 0}) (D := {0})
      (a := 1) (a' := 1) (b := -1) (b' := -2) (by simp [signs]) (by simp [signs]) (by simp [signs])
      (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
  · exact spoiled neighbours_partition (A := {0, 1}) (B := {0, 1}) (D := {0, 1})
      (a := 0) (a' := 1) (b := 1) (b' := 1) (by simp [neighbours]) (by simp [neighbours])
      (by simp [neighbours]) (by simp) (by simp) (by simp) (by simp) (by simp)
      (by simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; decide)
  · exact spoiled oddTogether_partition (A := {1, 3}) (B := {1, 3}) (D := {2})
      (a := 1) (a' := 1) (b := 1) (b' := 3) (by simp [oddTogether]) (by simp [oddTogether])
      (by simp [oddTogether]) (by simp) (by simp) (by simp) (by simp)
      (by simp only [Set.mem_singleton_iff]; decide) (by simp only [Set.mem_singleton_iff]; decide)
  · obtain ⟨A, ⟨hA, one⟩, -⟩ := hC.2 1
    obtain ⟨N, n, -, e⟩ := normal_of_blocks hC hm hA one
    exact ⟨N, n, e⟩
  · rintro ⟨N, n, rfl⟩
    exact (blocks_of_normal N n).2
  · rintro ⟨N, h⟩
    have one : (1 : ZMod 6) ∈ (N : Set (ZMod 6)) := h ▸ Or.inr rfl
    have two : (1 + 1 : ZMod 6) ∈ (N : Set (ZMod 6)) := N.add_mem one one
    rw [h] at two
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at two
    revert two; decide
  · rw [Set.image_singleton] at h
    have h1 : (1 : ZMod 4) ∈ ({a + 0} : Set (ZMod 4)) := h ▸ Or.inl rfl
    have h3 : (3 : ZMod 4) ∈ ({a + 0} : Set (ZMod 4)) := h ▸ Or.inr rfl
    rw [Set.mem_singleton_iff] at h1 h3
    exact absurd (h1.trans h3.symm) (by decide)

/-- If the blocks multiply, any two of them are in bijection. -/
theorem same_size {G : Type*} [Group G] {C : Set (Set G)} (hC : Setoid.IsPartition C)
    (hm : BlocksMultiply C) {A B : Set G} (hA : A ∈ C) (hB : B ∈ C) : Nonempty (A ≃ B) := by
  obtain ⟨N, ⟨hN, one⟩, -⟩ := hC.2 1
  have each : ∀ D ∈ C, Nonempty (N ≃ D) := by
    intro D hD
    obtain ⟨d, hd⟩ := Set.ne_empty_iff_nonempty.1 fun h => hC.1 (h ▸ hD)
    rw [block_eq hC hm hN one hD hd]
    exact ⟨Equiv.Set.image _ N (mul_right_injective d)⟩
  exact ⟨(each A hA).some.symm.trans (each B hB).some⟩

/-- Drill `dev.grp.cosets.normal-subgroups.blocks-that-multiply/blocks-of-different-size`. If the
blocks of a cut of a finite group multiply, any two blocks have the same number of elements. In any
group, finite or not, the block of `a` is then `aN`, where `N` is the block of `e`, and any two
blocks are in bijection. Such cuts exist: the cosets of any normal subgroup. -/
theorem blocks_of_different_size :
    (∀ (G : Type*) [Group G] [Finite G] (C : Set (Set G)), Setoid.IsPartition C →
      BlocksMultiply C → ¬ ∃ A ∈ C, ∃ B ∈ C, A.ncard ≠ B.ncard) ∧
    (∀ (G : Type*) [Group G] (C : Set (Set G)), Setoid.IsPartition C → BlocksMultiply C →
      (∀ N ∈ C, 1 ∈ N → ∀ A ∈ C, ∀ a ∈ A, A = (fun n => a * n) '' N) ∧
      ∀ A ∈ C, ∀ B ∈ C, Nonempty (A ≃ B)) ∧
    (∀ (G : Type*) [Group G] (N : Subgroup G), N.Normal →
      Setoid.IsPartition (Set.range fun a : G => (fun n => a * n) '' (N : Set G)) ∧
      BlocksMultiply (Set.range fun a : G => (fun n => a * n) '' (N : Set G))) := by
  refine ⟨?_, fun G _ C hC hm => ⟨fun N hN one A hA a ha => block_eq hC hm hN one hA ha,
    fun A hA B hB => same_size hC hm hA hB⟩, fun G _ N hN => blocks_of_normal N hN⟩
  rintro G _ _ C hC hm ⟨A, hA, B, hB, ne⟩
  exact ne (Nat.card_congr (same_size hC hm hA hB).some)

end Arche.Drills.Items.BlocksThatMultiply
