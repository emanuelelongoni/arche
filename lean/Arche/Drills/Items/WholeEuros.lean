import Mathlib.Algebra.Module.ZMod
import Mathlib.GroupTheory.NoncommCoprod
import Mathlib.GroupTheory.Perm.Closure
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.GroupTheory.SpecificGroups.Alternating
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.Tactic

set_option autoImplicit false

namespace Arche.Drills.Items.WholeEuros

/-!
Certificates for the drills of `library/drills/dev.cat.universal.unique.whole-euros.yaml`.

The groups `ℤ`, `ℤ/n` and their products have an addition. `Multiplicative` says that Lean writes it as a
product; `Multiplicative.ofAdd n` is the number `n` as an element of this group.
-/

universe u v w

/-! ### Smallest allowed elements -/

/-- `c` is the smallest allowed element above `p`, for the order `le` and the set `C` of the allowed
elements. -/
def SmallestAbove {P : Type u} (le : P → P → Prop) (C : Set P) (p c : P) : Prop :=
  (c ∈ C ∧ le p c) ∧ ∀ x ∈ C, le p x → le c x

/-- For every element there is a smallest allowed element above it. -/
def Always {P : Type u} (le : P → P → Prop) (C : Set P) : Prop :=
  ∀ p, ∃ c, SmallestAbove le C p c

/-- Divisibility orders the positive integers. -/
theorem divides_order : IsPartialOrder ℕ+ (· ∣ ·) where
  refl := dvd_refl
  trans _ _ _ := dvd_trans
  antisymm _ _ := PNat.dvd_antisymm

/-- The even numbers among the positive integers. -/
def Evens : Set ℕ+ := {a | 2 ∣ a}

/-- The even multiples of an odd `p` are the multiples of `2p`. -/
theorem odd_case {p a : ℕ+} (hp : ¬ 2 ∣ p) : (p ∣ a ∧ 2 ∣ a) ↔ 2 * p ∣ a := by
  simp only [PNat.dvd_iff, PNat.mul_coe, PNat.val_ofNat] at hp ⊢
  have coprime : Nat.Coprime 2 p := (Nat.Prime.coprime_iff_not_dvd Nat.prime_two).2 hp
  exact ⟨fun h => coprime.mul_dvd_of_dvd_of_dvd h.2 h.1,
    fun h => ⟨(Dvd.intro_left _ rfl).trans h, (Dvd.intro _ rfl).trans h⟩⟩

theorem evens_infinite : Evens.Infinite := by
  refine Set.infinite_of_injective_forall_mem (f := fun n : ℕ+ => 2 * n) ?_ fun n => Dvd.intro _ rfl
  exact fun a b h => mul_left_cancel h

/-- Drill `dev.cat.universal.unique.whole-euros/always-a-smallest`. There is always a smallest allowed
element for the integers among the real numbers and for the even numbers with divisibility, and not
always for the fractions, the positive real numbers and the finite sets. -/
theorem always_a_smallest :
    -- the answers
    (Always (fun x y : ℝ => x ≤ y) (Set.range ((↑) : ℤ → ℝ)) ∧
      ¬ Always (fun x y : ℝ => x ≤ y) (Set.range ((↑) : ℚ → ℝ)) ∧
      ¬ Always (fun x y : ℝ => x ≤ y) {x | 0 < x} ∧
      (IsPartialOrder ℕ+ (· ∣ ·) ∧ Always (fun a b : ℕ+ => a ∣ b) Evens) ∧
      ¬ Always (fun M L : Set ℕ+ => M ⊆ L) {M | M.Finite}) ∧
    -- for a real number one rounds up
    (∀ p : ℝ, SmallestAbove (fun x y : ℝ => x ≤ y) (Set.range ((↑) : ℤ → ℝ)) p ⌈p⌉) ∧
    -- above `√2` there are fractions, and between `√2` and each of them there is a smaller one
    ((∃ q : ℚ, √2 ≤ q) ∧ ∀ q : ℚ, √2 ≤ q → ∃ r : ℚ, √2 ≤ r ∧ r < q) ∧
    -- above `0` there is no smallest positive number
    (∀ x : ℝ, 0 < x → ∃ y : ℝ, 0 < y ∧ y < x) ∧
    -- the even multiples of `p` are the multiples of `p` if `p` is even, and of `2p` if `p` is odd; so
    -- `p` or `2p` is the smallest one
    (∀ p : ℕ+, (2 ∣ p → (∀ a, (p ∣ a ∧ 2 ∣ a) ↔ p ∣ a) ∧ SmallestAbove (· ∣ ·) Evens p p) ∧
      (¬ 2 ∣ p → (∀ a, (p ∣ a ∧ 2 ∣ a) ↔ 2 * p ∣ a) ∧ SmallestAbove (· ∣ ·) Evens p (2 * p))) ∧
    -- no finite set contains all even numbers
    ∀ M : Set ℕ+, M.Finite → ¬ Evens ⊆ M := by
  have round : ∀ p : ℝ,
      SmallestAbove (fun x y : ℝ => x ≤ y) (Set.range ((↑) : ℤ → ℝ)) p ⌈p⌉ := by
    refine fun p => ⟨⟨⟨_, rfl⟩, Int.le_ceil p⟩, ?_⟩
    rintro _ ⟨n, rfl⟩ h
    exact Int.cast_le.2 (Int.ceil_le.2 h)
  have fractions : ∀ q : ℚ, √2 ≤ q → ∃ r : ℚ, √2 ≤ r ∧ r < q := by
    intro q hq
    have ne : √2 ≠ q := fun e => irrational_sqrt_two ⟨q, e.symm⟩
    obtain ⟨r, h1, h2⟩ := exists_rat_btwn (lt_of_le_of_ne hq ne)
    exact ⟨r, h1.le, Rat.cast_lt.1 h2⟩
  have positive : ∀ x : ℝ, 0 < x → ∃ y : ℝ, 0 < y ∧ y < x :=
    fun x hx => ⟨x / 2, half_pos hx, half_lt_self hx⟩
  have even : ∀ p : ℕ+, 2 ∣ p → SmallestAbove (· ∣ ·) Evens p p :=
    fun p hp => ⟨⟨hp, dvd_refl p⟩, fun _ _ h => h⟩
  have odd : ∀ p : ℕ+, ¬ 2 ∣ p → SmallestAbove (· ∣ ·) Evens p (2 * p) :=
    fun p hp => ⟨⟨Dvd.intro _ rfl, Dvd.intro_left _ rfl⟩, fun a ha h => (odd_case hp).1 ⟨h, ha⟩⟩
  have infinite : ∀ M : Set ℕ+, M.Finite → ¬ Evens ⊆ M :=
    fun M hM h => evens_infinite (hM.subset h)
  refine ⟨⟨fun p => ⟨_, round p⟩, fun h => ?_, fun h => ?_, ⟨divides_order, fun p => ?_⟩, fun h => ?_⟩,
    round, ⟨(exists_rat_gt √2).imp fun _ => le_of_lt, fractions⟩, positive,
    fun p => ⟨fun hp => ⟨fun a => ⟨And.left, fun h => ⟨h, hp.trans h⟩⟩, even p hp⟩,
      fun hp => ⟨fun a => odd_case hp, odd p hp⟩⟩, infinite⟩
  · obtain ⟨_, ⟨⟨q, rfl⟩, hq⟩, least⟩ := h √2
    obtain ⟨r, hr, lt⟩ := fractions q hq
    exact absurd (least r ⟨r, rfl⟩ hr) (not_le.2 (Rat.cast_lt.2 lt))
  · obtain ⟨c, ⟨hc, -⟩, least⟩ := h 0
    obtain ⟨y, hy, lt⟩ := positive c hc
    exact absurd (least y hy hy.le) (not_le.2 lt)
  · by_cases hp : 2 ∣ p
    · exact ⟨p, even p hp⟩
    · exact ⟨2 * p, odd p hp⟩
  · obtain ⟨M, ⟨hM, above⟩, -⟩ := h Evens
    exact infinite M hM above

/-! ### A group with a marked element -/

/-- For every group `B` and every element `b` of `B` there is exactly one homomorphism `h : X → B` with
`h(x) = b`. The groups `B` are those of the universe `v`. -/
def MarkedBest {X : Type u} [Group X] (x : X) : Prop :=
  ∀ (B : Type v) [Group B] (b : B), ∃! h : X →* B, h x = b

/-- The group of the integers. -/
abbrev Z : Type := Multiplicative ℤ

/-- The integer `n` in the group of the integers. -/
abbrev int (n : ℤ) : Z := Multiplicative.ofAdd n

/-- The group `ℤ/n`. -/
abbrev Zmod (n : ℕ) : Type := Multiplicative (ZMod n)

/-- The class of `k` in the group `ℤ/n`. -/
abbrev cls {n : ℕ} (k : ZMod n) : Zmod n := Multiplicative.ofAdd k

/-- A copy of a group in a larger universe gives the property for the group itself. -/
theorem MarkedBest.small {X : Type u} [Group X] {x : X} (hx : MarkedBest.{u, v} x) (B : Type)
    [Group B] (b : B) : ∃! h : X →* B, h x = b := by
  obtain ⟨h, hh, only⟩ := hx (ULift.{v} B) ⟨b⟩
  refine ⟨(MulEquiv.ulift : ULift.{v} B ≃* B).toMonoidHom.comp h, congrArg ULift.down hh, fun k hk => ?_⟩
  have e := only ((MulEquiv.ulift : ULift.{v} B ≃* B).symm.toMonoidHom.comp k) (congrArg ULift.up hk)
  rw [← e]
  rfl

/-- A homomorphism from the integers is `n ↦ bⁿ`, with `b` the image of `1`. -/
theorem int_hom {B : Type v} [Group B] (h : Z →* B) (n : ℤ) : h (int n) = h (int 1) ^ n := by
  rw [← map_zpow, ← ofAdd_zsmul, smul_eq_mul, mul_one]

/-- Drill `dev.cat.universal.unique.whole-euros/group-with-mark`. The integers with `1` and with `-1`
have the property, the other three do not. -/
theorem group_with_mark :
    -- the answers
    (MarkedBest.{0, v} (int 1) ∧ MarkedBest.{0, v} (int (-1)) ∧ ¬ MarkedBest.{0, v} (int 2) ∧
      ¬ MarkedBest.{0, v} (cls 1 : Zmod 2) ∧ ¬ MarkedBest.{0, v} ((int 1, int 0) : Z × Z)) ∧
    -- the only homomorphism is `n ↦ bⁿ` for the element `1` and `n ↦ b⁻ⁿ` for the element `-1`
    (∀ (B : Type v) [Group B] (b : B) (h : Z →* B),
      (h (int 1) = b ↔ ∀ n, h (int n) = b ^ n) ∧ (h (int (-1)) = b ↔ ∀ n, h (int n) = b ^ (-n))) ∧
    -- with `2` in the integers: `h(2) = 2 h(1)` is even, so it is never `1`
    ((∀ h : Z →* Z, (h (int 2)).toAdd = 2 * (h (int 1)).toAdd) ∧ ∀ h : Z →* Z, h (int 2) ≠ int 1) ∧
    -- in `ℤ/2` one has `1 + 1 = 0`, so the image `b` of `1` satisfies `b² = e`; in the integers `1` does
    -- not
    ((1 + 1 : ZMod 2) = 0 ∧
      (∀ (B : Type v) [Group B] (h : Zmod 2 →* B), h (cls 1) ^ 2 = 1) ∧ int 1 ^ 2 ≠ 1) ∧
    -- from `ℤ × ℤ` there are always homomorphisms, whatever the image `c` of `(0, 1)` is, if it commutes
    -- with `b`; for `b = 0` in the integers both `(m, n) ↦ 0` and `(m, n) ↦ n` do it
    ((∀ (B : Type v) [Group B] (b c : B), b * c = c * b →
        ∃ h : Z × Z →* B, h (int 1, int 0) = b ∧ h (int 0, int 1) = c) ∧
      (1 : Z × Z →* Z) (int 1, int 0) = int 0 ∧ MonoidHom.snd Z Z (int 1, int 0) = int 0 ∧
      (∀ m n, (1 : Z × Z →* Z) (int m, int n) = int 0 ∧ MonoidHom.snd Z Z (int m, int n) = int n) ∧
      (1 : Z × Z →* Z) ≠ MonoidHom.snd Z Z) := by
  have plus : ∀ (B : Type v) [Group B] (b : B) (h : Z →* B),
      h (int 1) = b ↔ ∀ n, h (int n) = b ^ n := by
    refine fun B _ b h => ⟨?_, fun e => (e 1).trans (zpow_one b)⟩
    rintro rfl n
    exact int_hom h n
  have minus : ∀ (B : Type v) [Group B] (b : B) (h : Z →* B),
      h (int (-1)) = b ↔ ∀ n, h (int n) = b ^ (-n) := by
    refine fun B _ b h => ⟨?_, fun e => (e (-1)).trans (by simp)⟩
    rintro rfl n
    rw [int_hom h n, int_hom h (-1), ← zpow_mul]
    simp
  have two : ∀ h : Z →* Z, (h (int 2)).toAdd = 2 * (h (int 1)).toAdd := by
    intro h
    rw [int_hom h 2, toAdd_zpow, smul_eq_mul]
  have odd : ∀ h : Z →* Z, h (int 2) ≠ int 1 := by
    intro h e
    have e2 := two h
    rw [e, toAdd_ofAdd] at e2
    omega
  have square : ∀ (B : Type v) [Group B] (h : Zmod 2 →* B), h (cls 1) ^ 2 = 1 := by
    intro B _ h
    rw [← map_pow, show (cls 1 : Zmod 2) ^ 2 = 1 by decide, map_one]
  have one_two : int 1 ^ 2 ≠ 1 := by decide
  have differ : (1 : Z × Z →* Z) ≠ MonoidHom.snd Z Z := fun e =>
    absurd (DFunLike.congr_fun e (int 0, int 1)) (by decide)
  refine ⟨⟨fun B _ b => ?_, fun B _ b => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩,
    fun B _ b h => ⟨plus B b h, minus B b h⟩, ⟨two, odd⟩, ⟨by decide, square, one_two⟩,
    fun B _ b c hbc => ?_, rfl, rfl, fun _ _ => ⟨rfl, rfl⟩, differ⟩
  · refine ⟨zpowersHom B b, by simp, fun h hh => MonoidHom.ext fun n => ?_⟩
    exact ((plus B b h).1 hh n.toAdd).trans (by simp)
  · refine ⟨zpowersHom B b⁻¹, by simp, fun h hh => MonoidHom.ext fun n => ?_⟩
    exact ((minus B b h).1 hh n.toAdd).trans (by simp)
  · obtain ⟨k, hk, -⟩ := h.small Z (int 1)
    exact odd k hk
  · obtain ⟨k, hk, -⟩ := h.small Z (int 1)
    have e : k (cls 1) ^ 2 = 1 := by
      rw [← map_pow, show (cls 1 : Zmod 2) ^ 2 = 1 by decide, map_one]
    rw [hk] at e
    exact one_two e
  · exact differ ((h.small Z (int 0)).unique rfl rfl)
  · refine ⟨(zpowersHom B b).noncommCoprod (zpowersHom B c) fun m n => ?_, by simp, by simp⟩
    simpa using (show Commute b c from hbc).zpow_zpow m.toAdd n.toAdd

/-! ### The best group with a condition -/

/-- A condition on the groups of the universe `w`. -/
abbrev Condition := ∀ (G : Type w) [Group G], Prop

/-- The group is commutative. -/
def Commutative : Condition.{w} := fun G _ => ∀ a b : G, a * b = b * a

/-- `xⁿ = e` for all `x`. -/
def Power (n : ℕ) : Condition.{w} := fun G _ => ∀ x : G, x ^ n = 1

/-- `u : H → X` is the best homomorphism from `H` to a group with the condition: `X` satisfies the
condition, and every homomorphism from `H` to a group that satisfies it is `u`, followed by exactly one
homomorphism from `X`. -/
def Best (P : Condition.{w}) {H : Type v} [Group H] {X : Type w} [Group X] (q : H →* X) : Prop :=
  P X ∧ ∀ (B : Type w) [Group B], P B → ∀ f : H →* B, ∃! h : X →* B, f = h.comp q

/-- Two best groups are isomorphic. -/
theorem Best.equiv {P : Condition.{w}} {H : Type v} [Group H] {X Y : Type w} [Group X] [Group Y]
    {q : H →* X} {r : H →* Y} (hq : Best P q) (hr : Best P r) : Nonempty (X ≃* Y) := by
  obtain ⟨k, hk, -⟩ := hq.2 Y hr.1 r
  obtain ⟨l, hl, -⟩ := hr.2 X hq.1 q
  refine ⟨MonoidHom.toMulEquiv k l ?_ ?_⟩
  · refine (hq.2 X hq.1 q).unique ?_ rfl
    rw [MonoidHom.comp_assoc, ← hk, ← hl]
  · refine (hr.2 Y hr.1 r).unique ?_ rfl
    rw [MonoidHom.comp_assoc, ← hl, ← hk]

/-- A surjective `q : H → X`, whose kernel every homomorphism to a group with the condition sends to the
neutral element, is best. -/
theorem best_of_ker {P : Condition.{w}} {H : Type v} [Group H] {X : Type w} [Group X] (q : H →* X)
    (hX : P X) (onto : Function.Surjective q)
    (ker : ∀ (B : Type w) [Group B], P B → ∀ (f : H →* B) (x : H), q x = 1 → f x = 1) : Best P q := by
  refine ⟨hX, fun B _ hB f => ?_⟩
  have le : q.ker ≤ f.ker := fun x hx => ker B hB f x hx
  refine ⟨q.liftOfSurjective onto ⟨f, le⟩, ?_, fun h hh => ?_⟩
  · exact (MonoidHom.liftOfRightInverse_comp q _ (Function.rightInverse_surjInv onto) ⟨f, le⟩).symm
  · refine MonoidHom.ext fun y => ?_
    obtain ⟨x, rfl⟩ := onto y
    rw [← MonoidHom.comp_apply, ← hh]
    exact (MonoidHom.liftOfRightInverse_comp_apply q _ (Function.rightInverse_surjInv onto)
      ⟨f, le⟩ x).symm

/-- From one group `X₀` with `n` elements that is best one knows the number for all: a best one exists,
and each has `n` elements. `X₀` is copied into the universe `w`. -/
theorem number {P : Condition.{w}} {H : Type v} [Group H] {X₀ : Type} [Group X₀] (q : H →* X₀)
    (hX : P (ULift.{w} X₀)) (onto : Function.Surjective q)
    (ker : ∀ (B : Type w) [Group B], P B → ∀ (f : H →* B) (x : H), q x = 1 → f x = 1) :
    (∃ (X : Type w) (_ : Group X) (r : H →* X), Best P r) ∧
      ∀ (X : Type w) [Group X] (r : H →* X), Best P r → Nat.card X = Nat.card X₀ := by
  have best : Best P ((MulEquiv.ulift : ULift.{w} X₀ ≃* X₀).symm.toMonoidHom.comp q) := by
    refine best_of_ker _ hX ((MulEquiv.ulift : ULift.{w} X₀ ≃* X₀).symm.surjective.comp onto) fun B _ hB f x hx => ?_
    exact ker B hB f x (congrArg ULift.down hx)
  refine ⟨⟨_, _, _, best⟩, fun X _ r hr => ?_⟩
  obtain ⟨e⟩ := hr.equiv best
  exact (Nat.card_congr e.toEquiv).trans (Nat.card_ulift _)

/-- The group of the rearrangements of three things. -/
abbrev S3 : Type := Equiv.Perm (Fin 3)

/-- The quotient by the smallest normal subgroup that contains everything that has to become neutral,
for a condition that says that the elements of `S G` are neutral. -/
theorem quotient_best (P : Condition.{w}) (S : ∀ (G : Type w) [Group G], Set G)
    (meaning : ∀ (G : Type w) [Group G], P G ↔ ∀ g ∈ S G, g = 1)
    (image : ∀ (G B : Type w) [Group G] [Group B] (f : G →* B), ∀ g ∈ S G, f g ∈ S B)
    (lifts : ∀ (G B : Type w) [Group G] [Group B] (f : G →* B), Function.Surjective f →
      ∀ b ∈ S B, ∃ g ∈ S G, f g = b)
    (H : Type w) [Group H] : Best P (QuotientGroup.mk' (Subgroup.normalClosure (S H))) := by
  have onto := QuotientGroup.mk'_surjective (Subgroup.normalClosure (S H))
  refine best_of_ker _ ((meaning _).2 fun b hb => ?_) onto fun B _ hB f x hx => ?_
  · obtain ⟨g, hg, rfl⟩ := lifts _ _ _ onto b hb
    exact (QuotientGroup.eq_one_iff g).2 (Subgroup.subset_normalClosure hg)
  · have le : Subgroup.normalClosure (S H) ≤ f.ker :=
      Subgroup.normalClosure_le_normal fun g hg => (meaning B).1 hB _ (image _ _ f g hg)
    exact le ((QuotientGroup.eq_one_iff x).1 hx)

/-- Drill `dev.cat.universal.unique.whole-euros/best-with-condition`. In the four cases there is a best
homomorphism, and every group `X` with a best homomorphism has `2`, `4`, `9` and `1` elements. -/
theorem best_with_condition :
    -- the numbers
    ((∃ (X : Type w) (_ : Group X) (q : S3 →* X), Best Commutative q) ∧
      ∀ (X : Type w) [Group X] (q : S3 →* X), Best Commutative q → Nat.card X = 2) ∧
    ((∃ (X : Type w) (_ : Group X) (q : Zmod 12 →* X), Best (Power 8) q) ∧
      ∀ (X : Type w) [Group X] (q : Zmod 12 →* X), Best (Power 8) q → Nat.card X = 4) ∧
    ((∃ (X : Type w) (_ : Group X) (q : Z × Z →* X), Best (Power 3) q) ∧
      ∀ (X : Type w) [Group X] (q : Z × Z →* X), Best (Power 3) q → Nat.card X = 9) ∧
    ((∃ (X : Type w) (_ : Group X) (q : S3 →* X), Best (Power 3) q) ∧
      ∀ (X : Type w) [Group X] (q : S3 →* X), Best (Power 3) q → Nat.card X = 1) ∧
    -- for every group `H` the quotient by the smallest normal subgroup that contains all `xyx⁻¹y⁻¹`, or
    -- all `xⁿ`, is best
    (∀ (H : Type w) [Group H],
      Best Commutative (QuotientGroup.mk'
        (Subgroup.normalClosure {g : H | ∃ x y : H, x * y * x⁻¹ * y⁻¹ = g})) ∧
      ∀ n : ℕ, Best (Power n) (QuotientGroup.mk'
        (Subgroup.normalClosure {g : H | ∃ x : H, x ^ n = g}))) ∧
    -- in `S₃` the elements `xyx⁻¹y⁻¹` generate a subgroup with three elements
    Nat.card (Subgroup.closure {g : S3 | ∃ x y : S3, x * y * x⁻¹ * y⁻¹ = g}) = 3 ∧
    -- in `ℤ/12` the multiples `8x` are `0, 4, 8`
    {y : ZMod 12 | ∃ x, 8 * x = y} = {0, 4, 8} ∧
    -- in `ℤ × ℤ` the elements `3x` are the `(3m, 3n)`
    {y : ℤ × ℤ | ∃ x, 3 • x = y} = {y | ∃ m n, y = (3 * m, 3 * n)} ∧
    -- in `S₃` each exchange `t` of two things satisfies `t³ = t`, and the exchanges generate the group
    ((∀ t : S3, t.IsSwap → t ^ 3 = t) ∧ Subgroup.closure {t : S3 | t.IsSwap} = ⊤) := by
  refine ⟨?_, ?_, ?_, ?_, fun H _ => ⟨?_, fun n => ?_⟩, ?_, ?_, ?_, ?_, Equiv.Perm.closure_isSwap⟩
  · -- the quotient of `S₃` is the group of the signs
    have all : ∀ x : S3, Equiv.Perm.sign x = 1 → ∃ y z, x = y * z * y⁻¹ * z⁻¹ := by decide
    have h := number.{0, w} (P := Commutative) (Equiv.Perm.sign : S3 →* ℤˣ)
      (fun a b => mul_comm a b) (Equiv.Perm.sign_surjective _) fun B _ hB f x hx => by
        obtain ⟨y, z, rfl⟩ := all x hx
        rw [map_mul, map_mul, map_mul, hB (f y) (f z), map_inv, map_inv]
        group
    simpa using h
  · -- the quotient of `ℤ/12` is `ℤ/4`
    let q : Zmod 12 →* Zmod 4 :=
      (ZMod.castHom (by decide : 4 ∣ 12) (ZMod 4)).toAddMonoidHom.toMultiplicative
    have power : ∀ x : Zmod 4, x ^ 8 = 1 := by decide
    have onto : Function.Surjective q := by decide
    have all : ∀ x : Zmod 12, q x = 1 → ∃ y, x = y ^ 8 := by decide
    have h := number.{0, w} (P := Power 8) q (fun x => congrArg ULift.up (power x.down)) onto
      fun B _ hB f x hx => by
        obtain ⟨y, rfl⟩ := all x hx
        rw [map_pow, hB]
    simpa using h
  · -- the quotient of `ℤ × ℤ` is `ℤ/3 × ℤ/3`
    let c : Z →* Zmod 3 := (Int.castAddHom (ZMod 3)).toMultiplicative
    have hc : ∀ x : Z, c x = 1 → ∃ y, x = y ^ 3 := by
      intro x hx
      obtain ⟨m, hm⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd x.toAdd 3).1 hx
      refine ⟨int m, Multiplicative.toAdd.injective ?_⟩
      simpa using hm
    have ontoc : Function.Surjective c := ZMod.intCast_surjective
    have power : ∀ x : Zmod 3 × Zmod 3, x ^ 3 = 1 := by decide
    have h := number.{0, w} (P := Power 3) (c.prodMap c) (fun x => congrArg ULift.up (power x.down))
      (ontoc.prodMap ontoc) fun B _ hB f x hx => by
        obtain ⟨y, hy⟩ := hc x.1 (congrArg Prod.fst hx)
        obtain ⟨z, hz⟩ := hc x.2 (congrArg Prod.snd hx)
        have e : x = (y, z) ^ 3 := Prod.ext hy hz
        rw [e, map_pow, hB]
    simpa using h
  · -- every element of `S₃` is a product of two third powers
    have all : ∀ x : S3, ∃ y z, x = y ^ 3 * z ^ 3 := by decide
    have h := number.{0, w} (P := Power 3) (1 : S3 →* Unit) (fun _ => rfl) (fun _ => ⟨1, rfl⟩)
      fun B _ hB f x _ => by
        obtain ⟨y, z, rfl⟩ := all x
        rw [map_mul, map_pow, map_pow, hB, hB, one_mul]
    simpa using h
  · refine quotient_best Commutative (fun G _ => {g : G | ∃ x y : G, x * y * x⁻¹ * y⁻¹ = g})
      (fun G _ => ⟨?_, fun h a b => ?_⟩) ?_ ?_ H
    · rintro h _ ⟨x, y, rfl⟩
      rw [h x y]
      group
    · exact mul_inv_eq_iff_eq_mul.1 (mul_inv_eq_one.1 (h _ ⟨a, b, rfl⟩))
    · rintro G B _ _ f _ ⟨x, y, rfl⟩
      exact ⟨f x, f y, by simp⟩
    · rintro G B _ _ f onto _ ⟨x, y, rfl⟩
      obtain ⟨x, rfl⟩ := onto x
      obtain ⟨y, rfl⟩ := onto y
      exact ⟨_, ⟨x, y, rfl⟩, by simp⟩
  · refine quotient_best (Power n) (fun G _ => {g : G | ∃ x : G, x ^ n = g})
      (fun G _ => ⟨?_, fun h x => h _ ⟨x, rfl⟩⟩) ?_ ?_ H
    · rintro h _ ⟨x, rfl⟩
      exact h x
    · rintro G B _ _ f _ ⟨x, rfl⟩
      exact ⟨f x, (map_pow f x n).symm⟩
    · rintro G B _ _ f onto _ ⟨x, rfl⟩
      obtain ⟨x, rfl⟩ := onto x
      exact ⟨_, ⟨x, rfl⟩, map_pow f x n⟩
  · have e : Subgroup.closure {g : S3 | ∃ x y : S3, x * y * x⁻¹ * y⁻¹ = g} =
        alternatingGroup (Fin 3) := by
      refine le_antisymm ((Subgroup.closure_le _).2 ?_) fun x hx => Subgroup.subset_closure ?_
      · rintro _ ⟨x, y, rfl⟩
        exact (by decide : ∀ x y : S3, Equiv.Perm.sign (x * y * x⁻¹ * y⁻¹) = 1) x y
      · exact (by decide : ∀ x : S3, Equiv.Perm.sign x = 1 → ∃ y z, y * z * y⁻¹ * z⁻¹ = x) x hx
    rw [e, Nat.card_eq_fintype_card]
    decide
  · ext y
    exact (by decide : ∀ y : ZMod 12, (∃ x, 8 * x = y) ↔ y = 0 ∨ y = 4 ∨ y = 8) y
  · ext y
    constructor
    · rintro ⟨x, rfl⟩
      exact ⟨x.1, x.2, by simp [Prod.ext_iff]⟩
    · rintro ⟨m, n, rfl⟩
      exact ⟨(m, n), by simp⟩
  · rintro _ ⟨a, b, -, rfl⟩
    rw [pow_succ, sq, Equiv.swap_mul_self, one_mul]

/-! ### Counting the markings -/

/-- The element `x` of `X`, with `xⁿ = e`, is marked so that every element `b` with `bⁿ = e` in any group
comes from it by exactly one homomorphism. The groups `B` are those of the universe `v`. -/
def PowerMark (n : ℕ) {X : Type u} [Group X] (x : X) : Prop :=
  x ^ n = 1 ∧ ∀ (B : Type v) [Group B] (b : B), b ^ n = 1 → ∃! h : X →* B, h x = b

/-- The first and the second vector of `X` are marked so that any two vectors, a first and a second one,
in any vector space over the field `K` come from them by exactly one linear map. -/
def PairMark (K : Type) [Field K] {X : Type u} [AddCommGroup X] [Module K X] (p : X × X) : Prop :=
  ∀ (V : Type v) [AddCommGroup V] [Module K V] (a b : V), ∃! h : X →ₗ[K] V, h p.1 = a ∧ h p.2 = b

/-- In `ℤ/n` the element `k` can be marked exactly if some multiple of it is `1`. -/
theorem powerMark_iff (n : ℕ) [NeZero n] (k : ZMod n) : PowerMark.{0, v} n (cls k) ↔ IsUnit k := by
  have torsion : ∀ x : Zmod n, x ^ n = 1 := fun x => by
    apply Multiplicative.toAdd.injective
    simp
  have power : ∀ a : ZMod n, cls a = cls 1 ^ a.val := fun a => by
    apply Multiplicative.toAdd.injective
    simp
  constructor
  · rintro ⟨-, h⟩
    obtain ⟨f, hf, -⟩ := h (ULift.{v} (Zmod n)) ⟨cls 1⟩ (congrArg ULift.up (torsion _))
    rw [power k, map_pow] at hf
    have e : k * (f (cls 1)).down.toAdd = 1 := by
      have := congrArg (fun z : ULift.{v} (Zmod n) => z.down.toAdd) hf
      simpa using this
    exact IsUnit.of_mul_eq_one _ e
  · rintro ⟨⟨k, l, hkl, hlk⟩, rfl⟩
    have gen : ∀ x : Zmod n, x = cls k ^ (l * x.toAdd).val := fun x => by
      apply Multiplicative.toAdd.injective
      simp only [toAdd_pow, toAdd_ofAdd, nsmul_eq_mul, ZMod.natCast_val, ZMod.cast_id', id_eq]
      rw [mul_right_comm, hlk, one_mul]
    refine ⟨torsion _, fun B _ b hb => ?_⟩
    have mod : ∀ i j : ℕ, (i : ZMod n) = j → b ^ i = b ^ j := fun i j hij =>
      pow_eq_pow_iff_modEq.2 (((ZMod.natCast_eq_natCast_iff _ _ _).1 hij).of_dvd
        (orderOf_dvd_of_pow_eq_one hb))
    refine ⟨{ toFun := fun x => b ^ (l * x.toAdd).val, map_one' := by simp, map_mul' := fun x y => ?_ },
      ?_, fun h hh => MonoidHom.ext fun x => ?_⟩
    · rw [← pow_add]
      exact mod _ _ (by simp [mul_add])
    · change b ^ (l * k).val = b
      rw [← pow_one b, ← pow_mul, one_mul]
      exact mod _ _ (by simp [hlk])
    · change h x = b ^ (l * x.toAdd).val
      conv_lhs => rw [gen x]
      rw [map_pow, hh]

/-- The field with two elements. -/
abbrev F2 : Type := ZMod 2

instance : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

/-- Two vectors of the space of all pairs over the field with two elements can be marked exactly if the
first is not `0` and the second is neither `0` nor the first. -/
theorem pairMark_iff (p : (F2 × F2) × (F2 × F2)) :
    PairMark.{0, v} F2 p ↔ p.1 ≠ 0 ∧ p.2 ≠ 0 ∧ p.2 ≠ p.1 := by
  constructor
  · intro h
    have ne : (⟨1⟩ : ULift.{v} F2) ≠ 0 := fun e => absurd (congrArg ULift.down e) (by decide)
    obtain ⟨f, ⟨f1, f2⟩, -⟩ := h (ULift.{v} F2) ⟨1⟩ 0
    obtain ⟨g, ⟨-, g2⟩, -⟩ := h (ULift.{v} F2) 0 ⟨1⟩
    refine ⟨fun e => ne ?_, fun e => ne ?_, fun e => ne ?_⟩
    · rw [← f1, e, map_zero]
    · rw [← g2, e, map_zero]
    · rw [← f1, ← e, f2]
  · obtain ⟨⟨p, q⟩, r, s⟩ := p
    intro hp V _ _ a b
    -- the coordinates of a vector in the basis
    have coords : ∀ p q r s : F2, ((p, q) ≠ (0 : F2 × F2) ∧ (r, s) ≠ (0 : F2 × F2) ∧ (r, s) ≠ (p, q)) →
        (s * p + r * q = 1 ∧ q * p + p * q = 0) ∧ (s * r + r * s = 0 ∧ q * r + p * s = 1) ∧
        ∀ x y : F2, (x, y) = (s * x + r * y) • (p, q) + (q * x + p * y) • (r, s) := by decide
    obtain ⟨⟨h1, h2⟩, ⟨h3, h4⟩, h5⟩ := coords p q r s hp
    refine ⟨((s • LinearMap.fst F2 F2 F2 + r • LinearMap.snd F2 F2 F2).smulRight a) +
      ((q • LinearMap.fst F2 F2 F2 + p • LinearMap.snd F2 F2 F2).smulRight b), ⟨?_, ?_⟩, ?_⟩
    · simp [h1, h2]
    · simp [h3, h4]
    · rintro h ⟨ha, hb⟩
      refine LinearMap.ext fun x => ?_
      have e := congrArg h (h5 x.1 x.2)
      rw [map_add, map_smul, map_smul, ha, hb] at e
      simpa using e

/-- Drill `dev.cat.universal.unique.whole-euros/count-marks`. There are `2`, `4`, `6` and `1` ways. -/
theorem count_marks :
    -- the numbers
    {x : Zmod 6 | PowerMark.{0, v} 6 x}.ncard = 2 ∧
    {x : Zmod 5 | PowerMark.{0, v} 5 x}.ncard = 4 ∧
    {p : (F2 × F2) × (F2 × F2) | PairMark.{0, v} F2 p}.ncard = 6 ∧
    (∀ (X : Type u) [Group X], Nat.card X = 1 →
      {x : X | x = 1 ∧ ∀ (B : Type v) [Group B] (b : B), b = 1 → ∃! h : X →* B, h x = b}.ncard = 1) ∧
    -- in `ℤ/6` they are `1` and `5`; the symmetries are `n ↦ n` and `n ↦ -n`
    ({x : Zmod 6 | PowerMark.{0, v} 6 x} = {cls 1, cls 5} ∧
      (∀ f : ZMod 6 ≃+ ZMod 6, f = AddEquiv.refl _ ∨ f = AddEquiv.neg _) ∧
      AddEquiv.refl (ZMod 6) ≠ AddEquiv.neg _) ∧
    -- in `ℤ/5` they are the elements except `0`, and each of them is the image of `1` under exactly one
    -- symmetry
    ({x : Zmod 5 | PowerMark.{0, v} 5 x} = {x | x ≠ cls 0} ∧
      ∀ k : ZMod 5, k ≠ 0 → ∃! f : ZMod 5 ≃+ ZMod 5, f 1 = k) ∧
    -- in the third line the pair is a basis: every vector is in exactly one way `cp₁ + dp₂`; there are
    -- three vectors for the first place, and after each of them two for the second
    ((∀ p : (F2 × F2) × (F2 × F2), PairMark.{0, v} F2 p ↔
        ∀ x : F2 × F2, ∃! c : F2 × F2, x = c.1 • p.1 + c.2 • p.2) ∧
      {x : F2 × F2 | x ≠ 0}.ncard = 3 ∧
      ∀ x : F2 × F2, x ≠ 0 → {y | PairMark.{0, v} F2 (x, y)}.ncard = 2) := by
  have six : {x : Zmod 6 | PowerMark.{0, v} 6 x} = {cls 1, cls 5} := by
    ext x
    exact (powerMark_iff 6 x.toAdd).trans
      ((by decide : ∀ k : ZMod 6, IsUnit k ↔ cls k = cls 1 ∨ cls k = cls 5) x.toAdd)
  have five : {x : Zmod 5 | PowerMark.{0, v} 5 x} = {x | x ≠ cls 0} := by
    ext x
    exact (powerMark_iff 5 x.toAdd).trans
      ((by decide : ∀ k : ZMod 5, IsUnit k ↔ cls k ≠ cls 0) x.toAdd)
  have pairs : {p : (F2 × F2) × (F2 × F2) | PairMark.{0, v} F2 p} =
      {p | p.1 ≠ 0 ∧ p.2 ≠ 0 ∧ p.2 ≠ p.1} := Set.ext pairMark_iff
  -- a symmetry of `ℤ/n` is known from the image of `1`
  have known : ∀ (n : ℕ) [NeZero n] (f g : ZMod n ≃+ ZMod n), f 1 = g 1 → f = g := by
    intro n _ f g h
    refine AddEquiv.ext fun x => ?_
    have e : x = x.val • (1 : ZMod n) := by simp
    rw [e, map_nsmul, map_nsmul, h]
  refine ⟨?_, ?_, ?_, fun X _ hX => ?_, ⟨six, fun f => ?_, fun e => ?_⟩, ⟨five, fun k hk => ?_⟩,
    fun p => ?_, ?_, fun x hx => ?_⟩
  · rw [six]
    exact Set.ncard_pair (by decide)
  · rw [five, Set.ncard_eq_toFinset_card']
    decide
  · rw [pairs, Set.ncard_eq_toFinset_card']
    decide
  · have : Subsingleton X := (Nat.card_eq_one_iff_unique.1 hX).1
    refine Set.ncard_eq_one.2 ⟨1, Set.ext fun x => ⟨And.left, fun hx => ⟨hx, ?_⟩⟩⟩
    rintro B _ _ rfl
    refine ⟨1, rfl, fun h _ => MonoidHom.ext fun y => ?_⟩
    rw [Subsingleton.elim y 1, map_one, map_one]
  · -- the image of `1` generates, so it is `1` or `5`
    have unit : f 1 * f.symm 1 = 1 := by
      have e : f.symm 1 = (f.symm 1).val • (1 : ZMod 6) := by simp
      have h := f.apply_symm_apply 1
      rw [e, map_nsmul, nsmul_eq_mul, ZMod.natCast_zmod_val] at h
      rw [mul_comm]
      exact h
    rcases (by decide : ∀ a b : ZMod 6, a * b = 1 → a = 1 ∨ a = -1) _ _ unit with h | h
    · exact .inl (known 6 _ _ h)
    · exact .inr (known 6 _ _ h)
  · exact absurd (DFunLike.congr_fun e (1 : ZMod 6)) (by decide)
  · obtain ⟨l, hl⟩ := (by decide : ∀ k : ZMod 5, k ≠ 0 → ∃ l, k * l = 1) k hk
    let f : ZMod 5 ≃+ ZMod 5 :=
      { toFun := fun x => k * x
        invFun := fun x => l * x
        left_inv := fun x => by beta_reduce; rw [← mul_assoc, mul_comm l, hl, one_mul]
        right_inv := fun x => by beta_reduce; rw [← mul_assoc, hl, one_mul]
        map_add' := mul_add k }
    exact ⟨f, mul_one k, fun g hg => known 5 _ _ (hg.trans (mul_one k).symm)⟩
  · exact (pairMark_iff p).trans ((by decide : ∀ p : (F2 × F2) × (F2 × F2),
      (p.1 ≠ 0 ∧ p.2 ≠ 0 ∧ p.2 ≠ p.1) ↔
        ∀ x : F2 × F2, ∃ c : F2 × F2, x = c.1 • p.1 + c.2 • p.2 ∧
          ∀ d : F2 × F2, x = d.1 • p.1 + d.2 • p.2 → d = c) p)
  · rw [Set.ncard_eq_toFinset_card']
    decide
  · have e : {y | PairMark.{0, v} F2 (x, y)} = {y | y ≠ 0 ∧ y ≠ x} := by
      ext y
      exact (pairMark_iff (x, y)).trans ⟨And.right, fun h => ⟨hx, h⟩⟩
    rw [e, Set.ncard_eq_toFinset_card']
    clear e
    revert x
    decide

end Arche.Drills.Items.WholeEuros
