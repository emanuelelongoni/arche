import Arche.Lessons.Next.N11Quiet.FourElements
import Arche.Lessons.Next.N11Quiet.OneElementTest
import Mathlib.GroupTheory.SpecificGroups.Dihedral
import Mathlib.GroupTheory.SpecificGroups.Cyclic

/-!
# The games `y, [y, x], [[y, x], x], …` that never end

The game of `x` and `y` is the sequence `seq x y` of `OneElementTest`: `y₀ = y` and
`yᵢ₊₁ = [yᵢ, x] = yᵢ⁻¹x⁻¹yᵢx`. In `A₄` and in the groups `D_n` with `n` odd one round decides.
-/

namespace Arche.Lessons.Next.N11Quiet.GamesWithoutEnd

open Subgroup OneElementTest FourElements

variable {G : Type*} [Group G]

/-- The game never ends: `e` does not appear. -/
def Endless (x y : G) : Prop := ∀ i, seq x y i ≠ 1

theorem com_eq_one {a b : G} : com a b = 1 ↔ a * b = b * a := by
  rw [com, mul_assoc, ← mul_inv_rev, inv_mul_eq_one, eq_comm]

/-! ### Step 1: the common pattern -/

/-- `A` is a commutative normal subgroup with a commutative quotient, and an element outside `A`
commutes with no element of `A` except `1`. -/
structure Pattern (A : Subgroup G) [A.Normal] : Prop where
  comm : ∀ a ∈ A, ∀ b ∈ A, a * b = b * a
  quot : ∀ p q : G ⧸ A, p * q = q * p
  free : ∀ x ∉ A, ∀ a ∈ A, a * x = x * a → a = 1

section

variable {A : Subgroup G} [A.Normal] (P : Pattern A)
include P

/-- `[y, x]` lies in `A`, since the quotient is commutative. -/
theorem com_mem (y x : G) : com y x ∈ A := by
  rw [← QuotientGroup.eq_one_iff]
  have : ((com y x : G) : G ⧸ A) = com (y : G ⧸ A) (x : G ⧸ A) := rfl
  rw [this, com_eq_one]
  exact P.quot _ _

/-- All entries from `y₁` on lie in `A`. -/
theorem seq_succ_mem (x y : G) (i : ℕ) : seq x y (i + 1) ∈ A := com_mem P _ _

/-- For `x ∈ A` the entry `y₂` is `1`. -/
theorem ends_of_mem {x : G} (hx : x ∈ A) (y : G) : seq x y 2 = 1 :=
  com_eq_one.2 (P.comm _ (seq_succ_mem P x y 0) x hx)

/-- If `x ∉ A` and `y₁ ≠ 1`, then no later entry is `1`. -/
theorem later {x y : G} (hx : x ∉ A) (h : seq x y 1 ≠ 1) (i : ℕ) : seq x y (i + 1) ≠ 1 := by
  induction i with
  | zero => exact h
  | succ i ih => exact fun e => ih (P.free x hx _ (seq_succ_mem P x y i) (com_eq_one.1 e))

/-- One round decides: the game never ends exactly if `x ∉ A` and `y` does not commute with `x`. -/
theorem endless_iff (x y : G) : Endless x y ↔ x ∉ A ∧ y * x ≠ x * y := by
  refine ⟨fun h => ⟨fun hx => h 2 (ends_of_mem P hx y), fun e => h 1 (com_eq_one.2 e)⟩, ?_⟩
  rintro ⟨hx, ne⟩ (_ | i)
  · -- if `y = 1`, then `y` commutes with `x`
    intro e
    have e : y = 1 := e
    exact ne (by rw [e, one_mul, mul_one])
  · exact later P hx (mt com_eq_one.1 ne) i

/-- Two elements of one coset of `A` that commute with `x ∉ A` are equal. So at most `[G : A]`
elements commute with `x`. If `x` has the order `[G : A]`, they are the powers of `x`. -/
theorem centralizer_eq [Finite G] {x : G} (hx : x ∉ A) (o : orderOf x = A.index) :
    centralizer {x} = zpowers x := by
  have inj : Function.Injective fun y : centralizer {x} => (y.1 : G ⧸ A) := fun y y' e => by
    have k : (y : G)⁻¹ * y' ∈ centralizer {x} := mul_mem (inv_mem y.2) y'.2
    exact Subtype.ext (inv_mul_eq_one.1
      (P.free x hx _ (QuotientGroup.eq.1 e) (mem_centralizer_singleton_iff.1 k)))
  have le : zpowers x ≤ centralizer {x} :=
    zpowers_le.2 (mem_centralizer_singleton_iff.2 rfl)
  refine (eq_of_le_of_card_ge le ?_).symm
  rw [Nat.card_zpowers, o, index_eq_card]
  exact Nat.card_le_card_of_injective _ inj

/-- The number of the games without end: for each `x ∉ A` there remain `|G| - [G : A]` elements. -/
theorem count [Finite G] (o : ∀ x ∉ A, orderOf x = A.index) :
    Nat.card {p : G × G // Endless p.1 p.2} =
      (Nat.card G - Nat.card A) * (Nat.card G - A.index) := by
  classical
  have := Fintype.ofFinite G
  have compl (B : Subgroup G) : Nat.card {y : G // y ∉ B} = Nat.card G - Nat.card B := by
    have := Nat.card_congr (Equiv.sumCompl fun y : G => y ∈ B)
    rw [Nat.card_sum] at this
    exact Nat.eq_sub_of_add_eq' this
  have e : {p : G × G // Endless p.1 p.2} ≃
      Σ x : {x : G // x ∉ A}, {y : G // y ∉ centralizer {x.1}} :=
    { toFun := fun p => ⟨⟨p.1.1, ((endless_iff P _ _).1 p.2).1⟩, p.1.2,
        fun h => ((endless_iff P _ _).1 p.2).2 (mem_centralizer_singleton_iff.1 h)⟩
      invFun := fun a => ⟨(a.1.1, a.2.1), (endless_iff P _ _).2
        ⟨a.1.2, fun h => a.2.2 (mem_centralizer_singleton_iff.2 h)⟩⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [Nat.card_congr e, Nat.card_sigma, Finset.sum_congr rfl fun x _ => by
    rw [compl, centralizer_eq P x.2 (o _ x.2), Nat.card_zpowers, o _ x.2]]
  rw [Finset.sum_const, Finset.card_univ, ← Nat.card_eq_fintype_card, compl, smul_eq_mul]

end

/-- A quotient with a prime number of elements is commutative. -/
theorem quot_comm {A : Subgroup G} [A.Normal] {p : ℕ} (hp : p.Prime) (h : A.index = p)
    (a b : G ⧸ A) : a * b = b * a := by
  have := Fact.mk hp
  have cyc : IsCyclic (G ⧸ A) := isCyclic_of_prime_card (p := p) (by rw [← index_eq_card, h])
  obtain ⟨g, hg⟩ := cyc.exists_generator
  obtain ⟨i, rfl⟩ := hg a
  obtain ⟨j, rfl⟩ := hg b
  exact (Commute.refl g).zpow_zpow i j

/-! ### Step 2: the group `A₄` -/

theorem index_VA : VA.index = 3 := by
  have := VA.index_mul_card
  rw [card_VA, card_A4] at this
  omega

/-- An element of `A₄` outside `V` is a cycle of three letters. It permutes the three elements of `V`
other than `1` in a cycle. -/
theorem cycle : ∀ x : S4, Equiv.Perm.sign x = 1 → x ∉ V → x ^ 3 = 1 ∧ ∀ a ∈ V, a ≠ 1 →
    x * a * x⁻¹ ≠ a ∧ x * (x * a * x⁻¹) * x⁻¹ ≠ a := by decide +kernel

theorem pattern_A4 : Pattern VA where
  comm a ha b hb := Subtype.ext ((by decide +kernel : ∀ a : S4, a ∈ V → ∀ b : S4, b ∈ V →
    a * b = b * a) a ha b hb)
  quot := quot_comm Nat.prime_three index_VA
  free x hx a ha e := by
    by_contra ne
    refine ((cycle x x.2 hx).2 a ha fun h => ne (Subtype.ext h)).1 ?_
    exact mul_inv_eq_iff_eq_mul.2 (congrArg Subtype.val e).symm

theorem order_A4 (x : A4) (hx : x ∉ VA) : orderOf x = VA.index := by
  have := Fact.mk Nat.prime_three
  rw [index_VA]
  exact orderOf_eq_prime (Subtype.ext (cycle x x.2 hx).1) fun h => hx (h ▸ one_mem _)

theorem count_A4 : Nat.card {p : A4 × A4 // Endless p.1 p.2} = 72 := by
  rw [count pattern_A4 order_A4, card_A4, card_VA, index_VA]

/-! ### Step 3: the group `D_n` -/

open DihedralGroup

/-- The group of the rotations. -/
def Rot (n : ℕ) : Subgroup (DihedralGroup n) where
  carrier := Set.range r
  one_mem' := ⟨0, rfl⟩
  mul_mem' := by rintro _ _ ⟨i, rfl⟩ ⟨j, rfl⟩; exact ⟨i + j, (r_mul_r i j).symm⟩
  inv_mem' := by rintro _ ⟨i, rfl⟩; exact ⟨-i, (inv_r i).symm⟩

variable {n : ℕ}

theorem card_Rot : Nat.card (Rot n) = n := by
  have : Function.Injective (r : ZMod n → DihedralGroup n) := fun _ _ h => r.inj h
  exact (Nat.card_congr (Equiv.ofInjective _ this).symm).trans (Nat.card_zmod n)

theorem index_Rot (hn : 0 < n) : (Rot n).index = 2 := by
  have := (Rot n).index_mul_card
  rw [card_Rot, DihedralGroup.nat_card] at this
  exact Nat.eq_of_mul_eq_mul_right hn this

/-- For a reflection `x` and a rotation `a` we have `x⁻¹ax = a⁻¹`. -/
theorem reflect (i j : ZMod n) : (sr i)⁻¹ * r j * sr i = (r j)⁻¹ := by
  simp [sr_mul_r, sr_mul_sr]

instance normal_Rot : (Rot n).Normal where
  conj_mem := by
    rintro _ ⟨j, rfl⟩ (i | i)
    · exact ⟨j, by simp [r_mul_r]⟩
    · exact ⟨-j, by simp [sr_mul_r, sr_mul_sr]⟩

theorem pattern_D (hn : Odd n) : Pattern (Rot n) where
  comm := by
    rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩
    rw [r_mul_r, r_mul_r, add_comm]
  quot := quot_comm Nat.prime_two (index_Rot hn.pos)
  free := by
    rintro (i | i) hx _ ⟨j, rfl⟩ e
    · exact absurd ⟨i, rfl⟩ hx
    · -- `a = x⁻¹ax = a⁻¹`, so `a² = 1`, and the order of `a` divides the odd number `n`
      have h : (r j)⁻¹ = r j := by
        rw [← reflect i j, mul_assoc, e, inv_mul_cancel_left]
      have h2 : r j ^ 2 = 1 := by rw [pow_two]; nth_rw 1 [← h]; exact inv_mul_cancel _
      have hn' : r j ^ n = 1 := by
        rw [r_pow, ZMod.natCast_self, mul_zero]; rfl
      have := Nat.dvd_gcd (orderOf_dvd_of_pow_eq_one h2) (orderOf_dvd_of_pow_eq_one hn')
      rw [(Nat.coprime_two_left.2 hn : Nat.gcd 2 n = 1), Nat.dvd_one, orderOf_eq_one_iff] at this
      exact this

theorem order_D (hn : 0 < n) (x : DihedralGroup n) (hx : x ∉ Rot n) :
    orderOf x = (Rot n).index := by
  rw [index_Rot hn]
  rcases x with i | i
  · exact absurd ⟨i, rfl⟩ hx
  · exact orderOf_sr i

theorem count_D (hn : Odd n) :
    Nat.card {p : DihedralGroup n × DihedralGroup n // Endless p.1 p.2} = 2 * n * (n - 1) := by
  have := NeZero.of_pos hn.pos
  rw [count (pattern_D hn) (order_D hn.pos), DihedralGroup.nat_card, card_Rot, index_Rot hn.pos,
    two_mul, Nat.add_sub_cancel, ← two_mul, mul_comm 2 n, mul_assoc, Nat.mul_sub 2 n 1, mul_one,
    mul_comm n 2]

/-! ### Step 4: the comparison -/

/-- The share of the games without end. -/
noncomputable def share (G : Type*) [Group G] : ℚ :=
  Nat.card {p : G × G // Endless p.1 p.2} / Nat.card (G × G)

theorem share_D (hn : Odd n) : share (DihedralGroup n) = 1 / 2 * (1 - 1 / n) := by
  have n0 : (n : ℚ) ≠ 0 := Nat.cast_ne_zero.2 hn.pos.ne'
  rw [share, count_D hn, Nat.card_prod, DihedralGroup.nat_card]
  push_cast [Nat.cast_sub (show 1 ≤ n from hn.pos)]
  field_simp

/-- Certifies `x.grp.quiet.games-without-end.solution`. The game of `x` and `y` is
`seq x y 0 = y`, `seq x y (i + 1) = (seq x y i)⁻¹ * x⁻¹ * seq x y i * x`, and `Endless x y` says that
no entry is `1`. -/
theorem games_without_end :
    -- (a)
    (Nat.card (A4 × A4) = 144 ∧ Nat.card {p : A4 × A4 // Endless p.1 p.2} = 72) ∧
    -- (b)
    (∀ n, 3 ≤ n → Odd n → Nat.card (DihedralGroup n × DihedralGroup n) = 4 * n ^ 2 ∧
      Nat.card {p : DihedralGroup n × DihedralGroup n // Endless p.1 p.2} = 2 * n * (n - 1)) ∧
    -- (c) the game never ends exactly if `x` lies outside `A` and `y` does not commute with `x`
    ((∀ x y : A4, Endless x y ↔ x ∉ VA ∧ y * x ≠ x * y) ∧
      ∀ n, 3 ≤ n → Odd n → ∀ x y : DihedralGroup n,
        Endless x y ↔ x ∉ Rot n ∧ y * x ≠ x * y) ∧
    -- the shares
    share A4 = 1 / 2 ∧
    (∀ n, 3 ≤ n → Odd n → share (DihedralGroup n) = 1 / 2 * (1 - 1 / n) ∧
      share (DihedralGroup n) < 1 / 2) ∧
    ∀ ε : ℚ, 0 < ε → ∃ N, ∀ n, N ≤ n → 3 ≤ n → Odd n →
      1 / 2 - ε < share (DihedralGroup n) := by
  have c4 : Nat.card (A4 × A4) = 144 := by rw [Nat.card_prod, card_A4]
  refine ⟨⟨c4, count_A4⟩, fun n _ hn => ⟨?_, count_D hn⟩,
    ⟨endless_iff pattern_A4, fun n _ hn => endless_iff (pattern_D hn)⟩, ?_, fun n _ hn => ?_,
    fun ε hε => ?_⟩
  · rw [Nat.card_prod, DihedralGroup.nat_card]; ring
  · rw [share, c4, count_A4]; norm_num
  · have : (0 : ℚ) < 1 / n := one_div_pos.2 (Nat.cast_pos.2 hn.pos)
    exact ⟨share_D hn, by rw [share_D hn]; linarith⟩
  · obtain ⟨N, hN⟩ := exists_nat_gt (1 / ε)
    refine ⟨N, fun n h _ hn => ?_⟩
    have n0 : (0 : ℚ) < n := Nat.cast_pos.2 hn.pos
    have : 1 / (n : ℚ) < ε :=
      (one_div_lt n0 hε).2 (hN.trans_le (Nat.cast_le.2 h))
    rw [share_D hn]
    linarith

end Arche.Lessons.Next.N11Quiet.GamesWithoutEnd
