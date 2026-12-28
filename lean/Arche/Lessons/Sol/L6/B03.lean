import Mathlib
import Arche.Lessons.Astra.PgroupsOrderPSquared1.Abelian
import Arche.Lessons.Astra.PgroupsOrderPSquared1.Subgroups

/-!
Worked solutions of the exercises `x.grp.pgroups.order-p-squared.{09,10,12,13,14,15,16,17}`.
-/

namespace Arche.Lessons.Sol.L6.B03

open Subgroup
open scoped Pointwise
open Arche.Lessons.Astra.PgroupsOrderPSquared1

/-! ### Common lemmas -/

theorem comm_of_cyclic_central_quotient {G : Type*} [Group G]
    (h : IsCyclic (G ⧸ center G)) : ∀ a b : G, a * b = b * a := by
  have := isMulCommutative_of_isCyclic_quotient_center_self G
  intro a b
  exact this.is_comm.comm a b

theorem subsingleton_of_cyclic_central_quotient {G : Type*} [Group G]
    (h : IsCyclic (G ⧸ center G)) : Subsingleton (G ⧸ center G) := by
  have ht : center G = ⊤ := by
    rw [eq_top_iff]
    intro x _
    exact mem_center_iff.mpr fun y => comm_of_cyclic_central_quotient h y x
  exact QuotientGroup.subsingleton_iff.mpr ht

theorem quotient_square {H : Type*} [Group H] {p : ℕ} [Fact p.Prime]
    (h : Nat.card H = p ^ 2) (hn : ¬ IsCyclic H) :
    Nonempty (H ≃* Multiplicative (ZMod p) × Multiplicative (ZMod p)) := by
  refine (Abelian.two_normal h).2 fun g hg => hn ?_
  have : Finite H := Nat.finite_of_card_ne_zero
    (h.trans_ne (pow_ne_zero _ (Fact.out : p.Prime).ne_zero))
  exact isCyclic_of_orderOf_eq_card g (hg.trans h.symm)

/-- The Heisenberg group over `ZMod n`, with the product of the atom. -/
@[ext] structure Heis (n : ℕ) where
  a : ZMod n
  b : ZMod n
  c : ZMod n
deriving DecidableEq

instance (n : ℕ) : Group (Heis n) where
  mul x y := ⟨x.a + y.a, x.b + y.b, x.c + y.c + x.a * y.b⟩
  one := ⟨0, 0, 0⟩
  inv x := ⟨-x.a, -x.b, -x.c + x.a * x.b⟩
  mul_assoc x y z := by
    refine Heis.ext ?_ ?_ ?_
    · show x.a + y.a + z.a = x.a + (y.a + z.a); ring
    · show x.b + y.b + z.b = x.b + (y.b + z.b); ring
    · show x.c + y.c + x.a * y.b + z.c + (x.a + y.a) * z.b
        = x.c + (y.c + z.c + y.a * z.b) + x.a * (y.b + z.b)
      ring
  one_mul x := by
    refine Heis.ext ?_ ?_ ?_
    · show 0 + x.a = x.a; ring
    · show 0 + x.b = x.b; ring
    · show 0 + x.c + 0 * x.b = x.c; ring
  mul_one x := by
    refine Heis.ext ?_ ?_ ?_
    · show x.a + 0 = x.a; ring
    · show x.b + 0 = x.b; ring
    · show x.c + 0 + x.a * 0 = x.c; ring
  inv_mul_cancel x := by
    refine Heis.ext ?_ ?_ ?_
    · show -x.a + x.a = 0; ring
    · show -x.b + x.b = 0; ring
    · show -x.c + x.a * x.b + x.c + -x.a * x.b = 0; ring

theorem Heis.mul_def {n : ℕ} (x y : Heis n) :
    x * y = ⟨x.a + y.a, x.b + y.b, x.c + y.c + x.a * y.b⟩ := rfl

def Heis.equiv (n : ℕ) : Heis n ≃ ZMod n × ZMod n × ZMod n where
  toFun x := (x.a, x.b, x.c)
  invFun t := ⟨t.1, t.2.1, t.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance (n : ℕ) [NeZero n] : Fintype (Heis n) := Fintype.ofEquiv _ (Heis.equiv n).symm

theorem Heis.card (n : ℕ) [NeZero n] : Nat.card (Heis n) = n ^ 3 := by
  rw [Nat.card_congr (Heis.equiv n), Nat.card_prod, Nat.card_prod, Nat.card_zmod]
  ring

theorem Heis.not_comm (n : ℕ) [Fact (1 < n)] : ¬ ∀ x y : Heis n, x * y = y * x := by
  intro h
  have := congrArg Heis.c (h ⟨1, 0, 0⟩ ⟨0, 1, 0⟩)
  simp [Heis.mul_def] at this

theorem Heis.mem_center {n : ℕ} (x : Heis n) : x ∈ center (Heis n) ↔ x.a = 0 ∧ x.b = 0 := by
  rw [mem_center_iff]
  constructor
  · intro h
    have h1 := congrArg Heis.c (h ⟨1, 0, 0⟩)
    have h2 := congrArg Heis.c (h ⟨0, 1, 0⟩)
    simp [Heis.mul_def] at h1 h2
    exact ⟨h2, h1⟩
  · rintro ⟨ha, hb⟩ y
    refine Heis.ext ?_ ?_ ?_
    · simp [Heis.mul_def, ha]
    · simp [Heis.mul_def, hb]
    · simp [Heis.mul_def, ha, hb, add_comm]

theorem Heis.card_center (n : ℕ) [NeZero n] : Nat.card (center (Heis n)) = n := by
  have e : center (Heis n) ≃ ZMod n :=
    { toFun := fun x => x.1.c
      invFun := fun c => ⟨⟨0, 0, c⟩, (Heis.mem_center _).mpr ⟨rfl, rfl⟩⟩
      left_inv := fun x => by
        have h := (Heis.mem_center x.1).mp x.2
        exact Subtype.ext (Heis.ext h.1.symm h.2.symm rfl)
      right_inv := fun _ => rfl }
  rw [Nat.card_congr e, Nat.card_zmod]

/-! ### Exercise 9 -/

theorem no_cyclic_central_quotient (n : ℕ) (hn : 1 < n) (G : Type*) [Group G] :
    ¬ Nonempty (G ⧸ center G ≃* Multiplicative (ZMod n)) := by
  rintro ⟨e⟩
  have : Fact (1 < n) := ⟨hn⟩
  have : IsCyclic (G ⧸ center G) := isCyclic_of_surjective e.symm e.symm.surjective
  have := subsingleton_of_cyclic_central_quotient this
  have : Subsingleton (Multiplicative (ZMod n)) := e.symm.injective.subsingleton
  have : Subsingleton (ZMod n) := Multiplicative.ofAdd.injective.subsingleton
  exact one_ne_zero (Subsingleton.elim (1 : ZMod n) 0)

theorem d4_center : ∀ x : DihedralGroup 4,
    x ∈ center (DihedralGroup 4) ↔ x = 1 ∨ x = DihedralGroup.r 2 := by
  intro x
  rw [mem_center_iff]
  revert x
  decide

theorem d4_card_center : Nat.card (center (DihedralGroup 4)) = 2 := by
  rw [Nat.card_eq_fintype_card]
  decide

theorem quotient_of_center_two {G : Type*} [Group G] [Finite G] (h : Nat.card G = 8)
    (hz : Nat.card (center G) = 2) (hn : ¬ ∀ a b : G, a * b = b * a) :
    Nonempty (G ⧸ center G ≃* Multiplicative (ZMod 2) × Multiplicative (ZMod 2)) := by
  have hq : Nat.card (G ⧸ center G) = 2 ^ 2 := by
    have := (center G).card_eq_card_quotient_mul_card_subgroup
    rw [h, hz] at this
    omega
  exact quotient_square hq fun c => hn (comm_of_cyclic_central_quotient c)

/-- `x.grp.pgroups.order-p-squared.09.solution` -/
theorem sol09 :
    (∀ (G : Type*) [Group G], IsCyclic (G ⧸ center G) → Subsingleton (G ⧸ center G)) ∧
    (∀ x : DihedralGroup 4,
      x ∈ center (DihedralGroup 4) ↔ x = 1 ∨ x = DihedralGroup.r 2) ∧
    (∀ (G : Type*) [Group G], ¬ Nonempty (G ⧸ center G ≃* Multiplicative (ZMod 5))) ∧
    Nonempty (DihedralGroup 4 ⧸ center (DihedralGroup 4) ≃*
      Multiplicative (ZMod 2) × Multiplicative (ZMod 2)) ∧
    Nonempty (QuaternionGroup 2 ⧸ center (QuaternionGroup 2) ≃*
      Multiplicative (ZMod 2) × Multiplicative (ZMod 2)) ∧
    ((∀ x : Heis 3, x ∈ center (Heis 3) ↔ x.a = 0 ∧ x.b = 0) ∧
      Nat.card (center (Heis 3)) = 3 ∧
      Nonempty (Heis 3 ⧸ center (Heis 3) ≃*
        Multiplicative (ZMod 3) × Multiplicative (ZMod 3))) ∧
    (∀ (G : Type*) [Group G], ¬ Nonempty (G ⧸ center G ≃* Multiplicative (ZMod 4))) ∧
    (Nat.card (Multiplicative (ZMod 2) × DihedralGroup 4) = 16 ∧
      center (Multiplicative (ZMod 2) × DihedralGroup 4) =
        (⊤ : Subgroup (Multiplicative (ZMod 2))).prod (center (DihedralGroup 4)) ∧
      Nat.card (center (Multiplicative (ZMod 2) × DihedralGroup 4)) = 4) := by
  have hp : center (Multiplicative (ZMod 2) × DihedralGroup 4) =
      (⊤ : Subgroup (Multiplicative (ZMod 2))).prod (center (DihedralGroup 4)) := by
    ext ⟨a, x⟩
    simp only [mem_prod, mem_top, true_and, mem_center_iff]
    constructor
    · intro h y
      exact congrArg Prod.snd (h (1, y))
    · rintro h ⟨b, y⟩
      exact Prod.ext (mul_comm _ _) (h y)
  refine ⟨fun G _ h => subsingleton_of_cyclic_central_quotient h, d4_center,
    fun G _ => no_cyclic_central_quotient 5 (by norm_num) G, ?_, ?_, ⟨Heis.mem_center, Heis.card_center 3, ?_⟩,
    fun G _ => no_cyclic_central_quotient 4 (by norm_num) G, ?_, hp, ?_⟩
  · refine quotient_of_center_two ?_ d4_card_center ?_
    · rw [DihedralGroup.nat_card]
    · decide
  · refine quotient_of_center_two ?_ ?_ ?_
    · rw [Nat.card_eq_fintype_card, QuaternionGroup.card]
    · rw [Nat.card_eq_fintype_card]
      decide
    · decide
  · have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
    have : Fact (1 < 3) := ⟨by norm_num⟩
    have hq : Nat.card (Heis 3 ⧸ center (Heis 3)) = 3 ^ 2 := by
      have := (center (Heis 3)).card_eq_card_quotient_mul_card_subgroup
      rw [Heis.card, Heis.card_center] at this
      omega
    exact quotient_square hq fun c => Heis.not_comm 3 (comm_of_cyclic_central_quotient c)
  · rw [Nat.card_prod, DihedralGroup.nat_card]
    simp
  · rw [hp, Nat.card_congr ((prodEquiv _ _).toEquiv), Nat.card_prod, d4_card_center, card_top]
    simp

/-! ### Exercise 10 -/

/-- `x.grp.pgroups.order-p-squared.10.solution` -/
theorem sol10 :
    (∀ (p : ℕ) [Fact p.Prime] (G : Type*) [Group G], Nat.card G = p ^ 2 →
      -- F
      (∀ g : G, orderOf g = p ^ 2 → IsCyclic G ∧ ∀ a b : G, a * b = b * a) ∧
      ((∀ g : G, orderOf g ≠ p ^ 2) →
        -- A
        (∀ g : G, g ≠ 1 → orderOf g = p) ∧
        -- B
        (∀ x : G, x ≠ 1 → Nat.card (zpowers x) = p) ∧
        ∀ x : G, x ≠ 1 →
          -- E
          (∃ y : G, y ∉ zpowers x) ∧
          ∀ y : G, y ∉ zpowers x →
            Nat.card (zpowers y) = p ∧ zpowers y ≠ zpowers x ∧
            -- C
            zpowers x ⊓ zpowers y = ⊥ ∧
            -- H
            Nat.card ((zpowers x : Set G) * (zpowers y : Set G) : Set G) = p ^ 2 ∧
            (zpowers x : Set G) * (zpowers y : Set G) = Set.univ ∧
            -- G
            (zpowers x).index = p ∧ (zpowers y).index = p ∧ p = (p ^ 2).minFac ∧
            (zpowers x).Normal ∧ (zpowers y).Normal ∧
            Nonempty (G ≃* Multiplicative (ZMod p) × Multiplicative (ZMod p)) ∧
            ∀ a b : G, a * b = b * a)) ∧
    -- line I is false
    (zpowers (Multiplicative.ofAdd (1 : ZMod 4)) ⊓ zpowers (Multiplicative.ofAdd (2 : ZMod 4)) ≠ ⊥) := by
  constructor
  · intro p hpF G _ h
    have hp : p.Prime := Fact.out
    have : Finite G := Nat.finite_of_card_ne_zero (h.trans_ne (pow_ne_zero _ hp.ne_zero))
    constructor
    · intro g hg
      have : IsCyclic G := isCyclic_of_orderOf_eq_card g (hg.trans h.symm)
      exact ⟨this, fun a b => (IsCyclic.isMulCommutative (α := G)).is_comm.comm a b⟩
    intro no
    have A : ∀ g : G, g ≠ 1 → orderOf g = p := by
      intro x hx
      have d := orderOf_dvd_natCard x
      rw [h] at d
      exact ((Abelian.sizes d).resolve_left (mt orderOf_eq_one_iff.mp hx)).resolve_right (no x)
    have B : ∀ x : G, x ≠ 1 → Nat.card (zpowers x) = p := fun x hx => by
      rw [Nat.card_zpowers, A x hx]
    refine ⟨A, B, fun x hx => ?_⟩
    have hs := B x hx
    have hn : zpowers x ≠ ⊤ := by
      intro ht
      rw [ht, card_top, h] at hs
      have := Nat.pow_right_injective hp.two_le (hs.trans (pow_one p).symm)
      omega
    constructor
    · by_contra! h'
      exact hn (top_unique fun g _ => h' g)
    intro y hy
    have ks : Nat.card (zpowers y) = p := B y (by rintro rfl; exact hy (one_mem _))
    have ne : zpowers y ≠ zpowers x := fun e => hy (e ▸ mem_zpowers y)
    have dis : Disjoint (zpowers x) (zpowers y) := by
      have dv : Nat.card (zpowers x ⊓ zpowers y : Subgroup G) ∣ Nat.card (zpowers y) :=
        card_dvd_of_le inf_le_right
      rw [ks] at dv
      rcases (Nat.dvd_prime hp).mp dv with e | e
      · exact disjoint_iff.mpr (card_eq_one.mp e)
      · have eq : zpowers x ⊓ zpowers y = zpowers y :=
          eq_of_le_of_card_ge inf_le_right (by rw [ks, e])
        exact False.elim (hy ((inf_eq_right.mp eq) (mem_zpowers y)))
    have cover : (zpowers x).IsComplement' (zpowers y) :=
      isComplement'_of_card_mul_and_disjoint (by rw [hs, ks, h, sq]) dis
    have univ : (zpowers x : Set G) * (zpowers y : Set G) = Set.univ := by
      refine Set.eq_univ_of_forall fun g => ?_
      obtain ⟨⟨a, b⟩, e⟩ := cover.2 g
      exact ⟨a.1, a.2, b.1, b.2, e⟩
    have hmin : p = (p ^ 2).minFac := (hp.pow_minFac two_ne_zero).symm
    obtain ⟨comm, iso⟩ := Abelian.two_normal h
    refine ⟨ks, ne, disjoint_iff.mp dis, ?_, univ, Abelian.index_p h hs, Abelian.index_p h ks,
      hmin, Abelian.normal h hs, Abelian.normal h ks, iso no, fun a b => comm.is_comm.comm a b⟩
    rw [univ, Nat.card_univ, h]
  · intro h
    have h2 : Multiplicative.ofAdd (2 : ZMod 4) ∈
        zpowers (Multiplicative.ofAdd (1 : ZMod 4)) ⊓ zpowers (Multiplicative.ofAdd (2 : ZMod 4)) :=
      ⟨⟨2, by decide⟩, mem_zpowers _⟩
    rw [h, mem_bot] at h2
    exact absurd h2 (by decide)

/-! ### Exercise 12 -/

theorem cube_center {p : ℕ} [hpF : Fact p.Prime] {G : Type*} [Group G]
    (h : Nat.card G = p ^ 3) (hn : ¬ ∀ a b : G, a * b = b * a) :
    Nat.card (center G) = p ∧ Nat.card (G ⧸ center G) = p ^ 2 ∧
      ¬ IsCyclic (G ⧸ center G) := by
  have hp : p.Prime := Fact.out
  have : Finite G := Nat.finite_of_card_ne_zero (h.trans_ne (pow_ne_zero _ hp.ne_zero))
  have : Nontrivial G := Finite.one_lt_card_iff_nontrivial.mp
    (by rw [h]; exact Nat.one_lt_pow (by norm_num) hp.one_lt)
  have nc : ¬ IsCyclic (G ⧸ center G) := fun c => hn (comm_of_cyclic_central_quotient c)
  have hz := (center G).card_eq_card_quotient_mul_card_subgroup
  rw [h] at hz
  obtain ⟨k, hk, e⟩ := (Nat.dvd_prime_pow hp).mp (h ▸ (center G).card_subgroup_dvd_card)
  have k0 : 0 < k := by
    have hpg : IsPGroup p G := IsPGroup.of_card h
    have := hpg.center_nontrivial
    have := Finite.one_lt_card (α := center G)
    rw [e] at this
    rcases Nat.eq_zero_or_pos k with rfl | h0
    · simp at this
    · exact h0
  have : k = 1 := by
    rcases (by omega : k = 1 ∨ k = 2 ∨ k = 3) with rfl | rfl | rfl
    · rfl
    · rw [e] at hz
      have q : Nat.card (G ⧸ center G) = p :=
        Nat.eq_of_mul_eq_mul_right (pow_pos hp.pos 2) (by rw [← hz]; ring)
      exact absurd (isCyclic_of_prime_card q) nc
    · have t : center G = ⊤ := (center G).eq_top_of_card_eq (e.trans h.symm)
      exact absurd (fun a b : G => mem_center_iff.mp (t ▸ mem_top b : b ∈ center G) a) hn
  subst this
  rw [pow_one] at e
  refine ⟨e, ?_, nc⟩
  rw [e] at hz
  exact Nat.eq_of_mul_eq_mul_right hp.pos (by rw [← hz]; ring)

/-- `x.grp.pgroups.order-p-squared.12.solution` -/
theorem sol12 (p : ℕ) [Fact p.Prime] (G : Type*) [Group G] (h : Nat.card G = p ^ 3)
    (hn : ¬ ∀ a b : G, a * b = b * a) :
    Nat.card (center G) = p ∧
      Nonempty (G ⧸ center G ≃* Multiplicative (ZMod p) × Multiplicative (ZMod p)) := by
  obtain ⟨h1, h2, h3⟩ := cube_center h hn
  exact ⟨h1, quotient_square h2 h3⟩

/-! ### Exercise 13 -/

theorem sol13_general (p : ℕ) [hpF : Fact p.Prime] (G : Type*) [Group G]
    (h : Nat.card G = p ^ 4) :
    Nat.card (center G) = p ∨ Nat.card (center G) = p ^ 2 ∨ Nat.card (center G) = p ^ 4 := by
  have hp : p.Prime := Fact.out
  have : Finite G := Nat.finite_of_card_ne_zero (h.trans_ne (pow_ne_zero _ hp.ne_zero))
  have : Nontrivial G := Finite.one_lt_card_iff_nontrivial.mp
    (by rw [h]; exact Nat.one_lt_pow (by norm_num) hp.one_lt)
  have hz := (center G).card_eq_card_quotient_mul_card_subgroup
  rw [h] at hz
  obtain ⟨k, hk, e⟩ := (Nat.dvd_prime_pow hp).mp (h ▸ (center G).card_subgroup_dvd_card)
  have k0 : k ≠ 0 := by
    rintro rfl
    have := (IsPGroup.of_card h).center_nontrivial
    have := Finite.one_lt_card (α := center G)
    rw [e] at this
    simp at this
  have k3 : k ≠ 3 := by
    rintro rfl
    rw [e] at hz
    have q : Nat.card (G ⧸ center G) = p :=
      Nat.eq_of_mul_eq_mul_right (pow_pos hp.pos 3) (by rw [← hz]; ring)
    have c : IsCyclic (G ⧸ center G) := isCyclic_of_prime_card q
    have t : center G = ⊤ := by
      rw [eq_top_iff]
      intro x _
      exact mem_center_iff.mpr fun y => comm_of_cyclic_central_quotient c y x
    rw [t, card_top, h] at e
    have := Nat.pow_right_injective hp.two_le e
    omega
  rw [e]
  rcases (by omega : k = 1 ∨ k = 2 ∨ k = 4) with rfl | rfl | rfl
  · exact Or.inl (pow_one p)
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr rfl)

/-- `x.grp.pgroups.order-p-squared.13.solution` -/
theorem sol13 :
    (∀ (p : ℕ) [Fact p.Prime] (G : Type*) [Group G], Nat.card G = p ^ 4 →
      Nat.card (center G) = p ∨ Nat.card (center G) = p ^ 2 ∨ Nat.card (center G) = p ^ 4) ∧
    (Nat.card (Multiplicative (ZMod 16)) = 16 ∧
      Nat.card (center (Multiplicative (ZMod 16))) = 16) ∧
    (Nat.card (Multiplicative (ZMod 2) × DihedralGroup 4) = 16 ∧
      center (Multiplicative (ZMod 2) × DihedralGroup 4) =
        (⊤ : Subgroup (Multiplicative (ZMod 2))).prod (center (DihedralGroup 4)) ∧
      (∀ x : DihedralGroup 4, x ∈ center (DihedralGroup 4) ↔ x = 1 ∨ x = DihedralGroup.r 2) ∧
      Nat.card (center (Multiplicative (ZMod 2) × DihedralGroup 4)) = 4) ∧
    (Nat.card (DihedralGroup 8) = 16 ∧
      (∀ x : DihedralGroup 8, x ∈ center (DihedralGroup 8) ↔ x = 1 ∨ x = DihedralGroup.r 4) ∧
      Nat.card (center (DihedralGroup 8)) = 2) := by
  have h9 := sol09.{0, 0, 0}.2.2.2.2.2.2.2
  refine ⟨fun p _ G _ h => sol13_general p G h, ⟨by simp, ?_⟩,
    ⟨h9.1, h9.2.1, d4_center, h9.2.2⟩, ?_, ?_, ?_⟩
  · rw [CommGroup.center_eq_top, card_top]
    simp
  · rw [DihedralGroup.nat_card]
  · intro x
    rw [mem_center_iff]
    revert x
    decide
  · rw [Nat.card_eq_fintype_card]
    decide

/-! ### Exercise 14 -/

theorem not_sq_dvd_factorial {p n : ℕ} (hp : p.Prime) (hn : n < 2 * p) : ¬ p ^ 2 ∣ n.factorial := by
  have : Fact p.Prime := ⟨hp⟩
  intro h
  have hlog : Nat.log p n < 2 := by
    refine Nat.log_lt_of_lt_pow' two_ne_zero ?_
    calc n < 2 * p := hn
      _ ≤ p * p := Nat.mul_le_mul_right p hp.two_le
      _ = p ^ 2 := (sq p).symm
  have h2 := (padicValNat_dvd_iff_le (Nat.factorial_ne_zero n)).mp h
  rw [padicValNat_factorial hlog] at h2
  have : n / p < 2 := (Nat.div_lt_iff_lt_mul hp.pos).mpr hn
  simp at h2
  omega

theorem few_points {p : ℕ} (hp : p.Prime) (G : Type*) [Group G] (h : Nat.card G = p ^ 2)
    (X : Type*) [Finite X] [MulAction G X] (hX : Nat.card X < 2 * p) : ¬ FaithfulSMul G X := by
  intro hf
  have inj : Function.Injective (MulAction.toPermHom G X) := MulAction.toPerm_injective
  have d := card_dvd_of_injective _ inj
  rw [h, Nat.card_perm] at d
  exact not_sq_dvd_factorial hp hX d

theorem cyclic_points {p : ℕ} (hp : p.Prime) (G : Type*) [Group G] [IsCyclic G]
    (h : Nat.card G = p ^ 2) (X : Type*) [Finite X] [MulAction G X] [FaithfulSMul G X] :
    p ^ 2 ≤ Nat.card X := by
  classical
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨g, hg⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := G)
  rw [h] at hg
  have gp : g ^ p ≠ 1 := by
    apply pow_ne_one_of_lt_orderOf hp.ne_zero
    rw [hg]
    nlinarith [hp.one_lt]
  obtain ⟨x, hx⟩ : ∃ x : X, g ^ p • x ≠ x := by
    by_contra! hc
    exact gp (FaithfulSMul.eq_of_smul_eq_smul (α := X) fun x => by rw [hc x, one_smul])
  have per : Function.minimalPeriod (g • · : X → X) x = p ^ 2 := by
    have d : MulAction.period g x ∣ p ^ 2 := hg ▸ MulAction.period_dvd_orderOf g x
    obtain ⟨k, hk, e⟩ := (Nat.dvd_prime_pow hp).mp d
    rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2) with rfl | rfl | rfl
    · exact absurd (MulAction.pow_smul_eq_iff_period_dvd.mpr (by rw [e]; simp)) hx
    · exact absurd (MulAction.pow_smul_eq_iff_period_dvd.mpr (by rw [e]; simp)) hx
    · exact e
  have c : Nat.card (MulAction.orbit (zpowers g) x) = p ^ 2 := by
    rw [Nat.card_congr (MulAction.orbitZPowersEquiv g x), Nat.card_zmod, per]
  rw [← c]
  exact Nat.card_le_card_of_injective _ Subtype.val_injective

/-- `x.grp.pgroups.order-p-squared.14.solution` -/
theorem sol14 (p : ℕ) [Fact p.Prime] :
    -- (a)
    (∀ (G : Type*) [Group G], Nat.card G = p ^ 2 →
      ∀ (X : Type*) [Finite X] [MulAction G X], Nat.card X < 2 * p → ¬ FaithfulSMul G X) ∧
    -- (b)
    (∃ _ : MulAction (Multiplicative (ZMod p) × Multiplicative (ZMod p)) (ZMod p ⊕ ZMod p),
      (∀ (g : Multiplicative (ZMod p) × Multiplicative (ZMod p)) (i : ZMod p),
        g • (Sum.inl i : ZMod p ⊕ ZMod p) = Sum.inl (i + g.1.toAdd) ∧
        g • (Sum.inr i : ZMod p ⊕ ZMod p) = Sum.inr (i + g.2.toAdd)) ∧
      FaithfulSMul (Multiplicative (ZMod p) × Multiplicative (ZMod p)) (ZMod p ⊕ ZMod p) ∧
      Nat.card (ZMod p ⊕ ZMod p) = 2 * p) ∧
    -- (c)
    (∀ (G : Type*) [Group G] [IsCyclic G], Nat.card G = p ^ 2 →
      (∀ (X : Type*) [Finite X] [MulAction G X], Nat.card X < p ^ 2 → ¬ FaithfulSMul G X) ∧
      FaithfulSMul G G) ∧
    -- comparison of the bounds
    (2 * p = p ^ 2 ↔ p = 2) ∧ (3 ≤ p → 2 * p < p ^ 2) := by
  have hp : p.Prime := Fact.out
  refine ⟨fun G _ h X _ _ hX => few_points hp G h X hX, ?_, ?_, ?_, ?_⟩
  · let act : MulAction (Multiplicative (ZMod p) × Multiplicative (ZMod p)) (ZMod p ⊕ ZMod p) :=
      { smul := fun g x => Sum.map (· + g.1.toAdd) (· + g.2.toAdd) x
        one_smul := fun x => by
          show Sum.map (· + (0 : ZMod p)) (· + (0 : ZMod p)) x = x
          cases x <;> simp
        mul_smul := fun g g' x => by
          show Sum.map (· + (g.1.toAdd + g'.1.toAdd)) (· + (g.2.toAdd + g'.2.toAdd)) x
            = Sum.map (· + g.1.toAdd) (· + g.2.toAdd)
              (Sum.map (· + g'.1.toAdd) (· + g'.2.toAdd) x)
          cases x <;> simp [add_comm, add_left_comm] }
    refine ⟨act, fun g i => ⟨rfl, rfl⟩, ⟨fun {g g'} e => ?_⟩, ?_⟩
    · have h1 : (Sum.inl (0 + g.1.toAdd) : ZMod p ⊕ ZMod p) = Sum.inl (0 + g'.1.toAdd) :=
        e (Sum.inl 0)
      have h2 : (Sum.inr (0 + g.2.toAdd) : ZMod p ⊕ ZMod p) = Sum.inr (0 + g'.2.toAdd) :=
        e (Sum.inr 0)
      rw [zero_add, zero_add] at h1 h2
      exact Prod.ext (Multiplicative.toAdd.injective (Sum.inl.inj h1))
        (Multiplicative.toAdd.injective (Sum.inr.inj h2))
    · rw [Nat.card_sum, Nat.card_zmod, two_mul]
  · intro G _ _ h
    refine ⟨fun X _ _ hX hf => ?_, inferInstance⟩
    exact absurd (cyclic_points hp G h X) (not_le.mpr hX)
  · rw [sq]
    exact ⟨fun h => (Nat.eq_of_mul_eq_mul_right hp.pos h).symm, fun h => by rw [h]⟩
  · intro h
    rw [sq]
    exact Nat.mul_lt_mul_of_pos_right (by omega) hp.pos

/-! ### Exercise 15 -/

theorem move_e1 {p : ℕ} [Fact p.Prime] (u : ZMod p × ZMod p) (hu : u ≠ 0) :
    ∃ f : (ZMod p × ZMod p) ≃+ (ZMod p × ZMod p), f (1, 0) = u := by
  obtain ⟨a, b⟩ := u
  by_cases ha : a = 0
  · have hb : b ≠ 0 := fun hb => hu (by rw [ha, hb]; rfl)
    refine ⟨{ toFun := fun x => (x.2, b * x.1)
              invFun := fun y => (b⁻¹ * y.2, y.1)
              left_inv := fun x => by
                refine Prod.ext ?_ rfl
                show b⁻¹ * (b * x.1) = x.1
                rw [← mul_assoc, inv_mul_cancel₀ hb, one_mul]
              right_inv := fun y => by
                refine Prod.ext rfl ?_
                show b * (b⁻¹ * y.2) = y.2
                rw [← mul_assoc, mul_inv_cancel₀ hb, one_mul]
              map_add' := fun x y => by
                refine Prod.ext rfl ?_
                show b * (x.1 + y.1) = b * x.1 + b * y.1
                ring }, ?_⟩
    show ((0 : ZMod p), b * 1) = (a, b)
    rw [ha, mul_one]
  · refine ⟨{ toFun := fun x => (a * x.1, b * x.1 + x.2)
              invFun := fun y => (a⁻¹ * y.1, y.2 - b * (a⁻¹ * y.1))
              left_inv := fun x => by
                have e : a⁻¹ * (a * x.1) = x.1 := by
                  rw [← mul_assoc, inv_mul_cancel₀ ha, one_mul]
                refine Prod.ext e ?_
                show b * x.1 + x.2 - b * (a⁻¹ * (a * x.1)) = x.2
                rw [e]; ring
              right_inv := fun y => by
                refine Prod.ext ?_ ?_
                · show a * (a⁻¹ * y.1) = y.1
                  rw [← mul_assoc, mul_inv_cancel₀ ha, one_mul]
                · show b * (a⁻¹ * y.1) + (y.2 - b * (a⁻¹ * y.1)) = y.2
                  ring
              map_add' := fun x y => by
                refine Prod.ext ?_ ?_
                · show a * (x.1 + y.1) = a * x.1 + a * y.1
                  ring
                · show b * (x.1 + y.1) + (x.2 + y.2) = (b * x.1 + x.2) + (b * y.1 + y.2)
                  ring }, ?_⟩
    show (a * 1, b * 1 + 0) = (a, b)
    rw [mul_one, mul_one, add_zero]

theorem card_aut_plane (p : ℕ) [Fact p.Prime] :
    Nat.card ((ZMod p × ZMod p) ≃+ (ZMod p × ZMod p)) = (p ^ 2 - 1) * (p ^ 2 - p) := by
  have e1 : ((ZMod p × ZMod p) ≃+ (ZMod p × ZMod p)) ≃
      ((Fin 2 → ZMod p) ≃ₗ[ZMod p] (Fin 2 → ZMod p)) :=
    let c : (ZMod p × ZMod p) ≃+ (Fin 2 → ZMod p) :=
      (LinearEquiv.finTwoArrow (ZMod p) (ZMod p)).symm.toAddEquiv
    { toFun := fun f =>
        { (c.symm.trans (f.trans c)) with
          map_smul' := fun k x =>
            ZMod.map_smul (c.symm.trans (f.trans c)).toAddMonoidHom k x }
      invFun := fun g => c.trans (g.toAddEquiv.trans c.symm)
      left_inv := fun f => by
        ext x <;> simp
      right_inv := fun g => by
        apply LinearEquiv.ext
        intro x
        show c (c.symm (g (c (c.symm x)))) = g x
        rw [c.apply_symm_apply, c.apply_symm_apply] }
  have e2 : GL (Fin 2) (ZMod p) ≃ ((Fin 2 → ZMod p) ≃ₗ[ZMod p] (Fin 2 → ZMod p)) :=
    (Matrix.GeneralLinearGroup.toLin.trans
      (LinearMap.GeneralLinearGroup.generalLinearEquiv (ZMod p) (Fin 2 → ZMod p))).toEquiv
  rw [Nat.card_congr (e1.trans e2.symm), Matrix.card_GL_field, Fin.prod_univ_two, ZMod.card]
  simp

theorem unit_times {p : ℕ} (hp : p.Prime) (x : ZMod (p ^ 2)) (hx : x ≠ 0) :
    (∃ u : (ZMod (p ^ 2))ˣ, x = (u : ZMod (p ^ 2))) ∨
      (∃ u : (ZMod (p ^ 2))ˣ, x = (u : ZMod (p ^ 2)) * (p : ZMod (p ^ 2))) := by
  have : NeZero (p ^ 2) := ⟨pow_ne_zero _ hp.ne_zero⟩
  have unit_of : ∀ n : ℕ, ¬ p ∣ n → ∃ u : (ZMod (p ^ 2))ˣ, (n : ZMod (p ^ 2)) = (u : ZMod (p ^ 2)) := by
    intro n hn
    have c : Nat.Coprime n (p ^ 2) :=
      Nat.Coprime.pow_right 2 ((Nat.coprime_comm.mp (hp.coprime_iff_not_dvd.mpr hn)))
    exact ⟨ZMod.unitOfCoprime n c, (ZMod.coe_unitOfCoprime n c).symm⟩
  have hx' : ((x.val : ℕ) : ZMod (p ^ 2)) = x := ZMod.natCast_zmod_val x
  by_cases h : p ∣ x.val
  · obtain ⟨j, hj⟩ := h
    have j0 : j ≠ 0 := by
      rintro rfl
      exact hx ((ZMod.val_eq_zero x).mp (by simpa using hj))
    have jp : j < p := by
      have := ZMod.val_lt x
      rw [hj, sq] at this
      exact Nat.lt_of_mul_lt_mul_left this
    obtain ⟨u, hu⟩ := unit_of j (Nat.not_dvd_of_pos_of_lt (Nat.pos_of_ne_zero j0) jp)
    right
    refine ⟨u, ?_⟩
    rw [← hx', hj, Nat.cast_mul, hu, mul_comm]
  · obtain ⟨u, hu⟩ := unit_of _ h
    left
    exact ⟨u, hx'.symm.trans hu⟩

/-- `x.grp.pgroups.order-p-squared.15.solution` -/
theorem sol15 (p : ℕ) [Fact p.Prime] :
    -- (a)
    (∀ u u' : ZMod p × ZMod p, u ≠ 0 → u' ≠ 0 →
      ∃ f : (ZMod p × ZMod p) ≃+ (ZMod p × ZMod p), f u = u') ∧
    -- (b)
    Nat.card ((ZMod p × ZMod p) ≃+ (ZMod p × ZMod p)) = (p ^ 2 - 1) * (p ^ 2 - p) ∧
    ((2 ^ 2 - 1) * (2 ^ 2 - 2) = 6 ∧ (3 ^ 2 - 1) * (3 ^ 2 - 3) = 48) ∧
    -- (c)
    (Nat.card (ZMod (p ^ 2) ≃+ ZMod (p ^ 2)) = p * (p - 1) ∧
      (1 : ZMod (p ^ 2)) ≠ 0 ∧ (p : ZMod (p ^ 2)) ≠ 0 ∧
      (¬ ∃ f : ZMod (p ^ 2) ≃+ ZMod (p ^ 2), f p = 1) ∧
      ∀ x : ZMod (p ^ 2), x ≠ 0 →
        (∃ f : ZMod (p ^ 2) ≃+ ZMod (p ^ 2), f 1 = x) ∨
        (∃ f : ZMod (p ^ 2) ≃+ ZMod (p ^ 2), f p = x)) := by
  have hp : p.Prime := Fact.out
  have : NeZero (p ^ 2) := ⟨pow_ne_zero _ hp.ne_zero⟩
  have lt : p < p ^ 2 := by nlinarith [hp.one_lt]
  have : Fact (1 < p ^ 2) := ⟨hp.one_lt.trans lt⟩
  have p0 : (p : ZMod (p ^ 2)) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff]
    exact Nat.not_dvd_of_pos_of_lt hp.pos lt
  refine ⟨?_, card_aut_plane p, by norm_num, ?_, one_ne_zero, p0, ?_, ?_⟩
  · intro u u' hu hu'
    obtain ⟨f, hf⟩ := move_e1 u hu
    obtain ⟨g, hg⟩ := move_e1 u' hu'
    refine ⟨f.symm.trans g, ?_⟩
    rw [AddEquiv.trans_apply, ← hf, f.symm_apply_apply, hg]
  · rw [Nat.card_congr ((ZMod.AddAutEquivUnits (p ^ 2)).toEquiv.trans Additive.toMul),
      Nat.card_eq_fintype_card,
      ZMod.card_units_eq_totient, Nat.totient_prime_pow hp two_pos]
    simp
  · rintro ⟨f, hf⟩
    have h0 : p • (p : ZMod (p ^ 2)) = 0 := by
      rw [nsmul_eq_mul, ← Nat.cast_mul, ← sq, ZMod.natCast_self]
    have := congrArg f h0
    rw [map_nsmul, hf, map_zero, nsmul_one] at this
    exact p0 this
  · intro x hx
    have mulU : ∀ (u : (ZMod (p ^ 2))ˣ) (y : ZMod (p ^ 2)),
        ∃ f : ZMod (p ^ 2) ≃+ ZMod (p ^ 2), f y = (u : ZMod (p ^ 2)) * y := by
      intro u y
      exact ⟨{ toFun := fun z => (u : ZMod (p ^ 2)) * z
               invFun := fun z => ((u⁻¹ : (ZMod (p ^ 2))ˣ) : ZMod (p ^ 2)) * z
               left_inv := fun z => u.inv_mul_cancel_left z
               right_inv := fun z => u.mul_inv_cancel_left z
               map_add' := fun a b => mul_add _ a b }, rfl⟩
    rcases unit_times hp x hx with ⟨u, hu⟩ | ⟨u, hu⟩
    · obtain ⟨f, hf⟩ := mulU u 1
      exact Or.inl ⟨f, by rw [hf, mul_one, hu]⟩
    · obtain ⟨f, hf⟩ := mulU u p
      exact Or.inr ⟨f, by rw [hf, hu]⟩

/-! ### Exercise 16 -/

/-- There is a non-abelian group of order `n`. -/
def NonAb (n : ℕ) : Prop :=
  ∃ (G : Type) (_ : Group G), Nat.card G = n ∧ ¬ ∀ a b : G, a * b = b * a

theorem nonAb_mul {n d : ℕ} (hn : 0 < n) (hd : d ∣ n) (h : NonAb d) : NonAb n := by
  obtain ⟨H, _, hc, hna⟩ := h
  refine ⟨H × Multiplicative (ZMod (n / d)), inferInstance, ?_, fun c => hna fun a b => ?_⟩
  · have : Nat.card (Multiplicative (ZMod (n / d))) = n / d := Nat.card_zmod _
    rw [Nat.card_prod, hc, this, Nat.mul_div_cancel' hd]
  · exact congrArg Prod.fst (c (a, 1) (b, 1))

theorem nonAb_dihedral (k : ℕ) (hk : 3 ≤ k) : NonAb (2 * k) := by
  refine ⟨DihedralGroup k, inferInstance, DihedralGroup.nat_card, fun c => ?_⟩
  have h := c (.r 1) (.sr 0)
  rw [DihedralGroup.r_mul_sr, DihedralGroup.sr_mul_r] at h
  have h' := DihedralGroup.sr.inj h
  have h2 : ((2 : ℕ) : ZMod k) = 0 := by
    push_cast
    linear_combination -h'
  rw [ZMod.natCast_eq_zero_iff] at h2
  have := Nat.le_of_dvd two_pos h2
  omega

theorem nonAb_cube (p : ℕ) (hp : p.Prime) : NonAb (p ^ 3) := by
  have : NeZero p := ⟨hp.ne_zero⟩
  have : Fact (1 < p) := ⟨hp.one_lt⟩
  exact ⟨Heis p, inferInstance, Heis.card p, Heis.not_comm p⟩

theorem nonAb_semidirect (A : Type) [CommGroup A] (q : ℕ) (hq : q.Prime)
    (f : MulAut A) (hf : orderOf f = q) : NonAb (Nat.card A * q) := by
  have : Fact q.Prime := ⟨hq⟩
  have hz : Nat.card (zpowers f) = q := by rw [Nat.card_zpowers, hf]
  have hc : Nat.card (Multiplicative (ZMod q)) = q := Nat.card_zmod q
  let e : Multiplicative (ZMod q) ≃* zpowers f := mulEquivOfPrimeCardEq hc hz
  let φ : Multiplicative (ZMod q) →* MulAut A := (zpowers f).subtype.comp e.toMonoidHom
  refine ⟨A ⋊[φ] Multiplicative (ZMod q), inferInstance, ?_, fun c => ?_⟩
  · rw [SemidirectProduct.card, hc]
  have hg : φ (e.symm ⟨f, mem_zpowers f⟩) = f := by
    show ((e (e.symm ⟨f, mem_zpowers f⟩) : zpowers f) : MulAut A) = f
    rw [e.apply_symm_apply]
  have f1 : f = 1 := by
    refine MulEquiv.ext fun a => ?_
    have h := congrArg SemidirectProduct.left
      (c (SemidirectProduct.inr (e.symm ⟨f, mem_zpowers f⟩)) (SemidirectProduct.inl a))
    simpa [SemidirectProduct.mul_left, hg] using h
  rw [f1, orderOf_one] at hf
  exact hq.ne_one hf.symm

theorem nonAb_pq (p q : ℕ) (hp : p.Prime) (hq : q.Prime) (h : q ∣ p - 1) : NonAb (p * q) := by
  have : Fact p.Prime := ⟨hp⟩
  have : Fact q.Prime := ⟨hq⟩
  obtain ⟨u, hu⟩ := exists_prime_orderOf_dvd_card (G := (ZMod p)ˣ) q (by rwa [ZMod.card_units])
  let g : (ZMod p)ˣ →* MulAut (Multiplicative (ZMod p)) :=
    (MulAutMultiplicative (ZMod p)).symm.toMonoidHom.comp
      (DistribMulAction.toAddAut (ZMod p)ˣ (ZMod p))
  have inj : Function.Injective g := by
    intro a b e
    have := congrArg (fun F : MulAut (Multiplicative (ZMod p)) =>
      (F (Multiplicative.ofAdd 1)).toAdd) e
    change a • (1 : ZMod p) = b • (1 : ZMod p) at this
    exact Units.ext (by simpa [Units.smul_def] using this)
  have := nonAb_semidirect (Multiplicative (ZMod p)) q hq (g u)
    (by rw [orderOf_injective g inj, hu])
  rwa [show Nat.card (Multiplicative (ZMod p)) = p from Nat.card_zmod p] at this

theorem comm_of_two_normal {G : Type*} [Group G] [Finite G] (H K : Subgroup G)
    [H.Normal] [K.Normal] (hcard : Nat.card H * Nat.card K = Nat.card G)
    (co : Nat.Coprime (Nat.card H) (Nat.card K))
    (hH : ∀ a b : H, a * b = b * a) (hK : ∀ a b : K, a * b = b * a) :
    ∀ a b : G, a * b = b * a := by
  have dis : Disjoint H K := by
    refine disjoint_iff.mpr (card_eq_one.mp (Nat.eq_one_of_dvd_coprimes co ?_ ?_))
    · exact card_dvd_of_le inf_le_left
    · exact card_dvd_of_le inf_le_right
  have cover : H.IsComplement' K := isComplement'_of_card_mul_and_disjoint hcard dis
  intro a b
  obtain ⟨⟨h, k⟩, e⟩ := cover.2 a
  obtain ⟨⟨h', k'⟩, e'⟩ := cover.2 b
  dsimp only at e e'
  have cr : ∀ (x : H) (y : K), Commute (x : G) y := fun x y =>
    commute_of_normal_of_disjoint H K inferInstance inferInstance dis _ _ x.2 y.2
  have hh : Commute (h : G) h' := congrArg Subtype.val (hH h h')
  have kk : Commute (k : G) k' := congrArg Subtype.val (hK k k')
  have : Commute ((h : G) * k) ((h' : G) * k') :=
    Commute.mul_left (Commute.mul_right hh (cr h k'))
      (Commute.mul_right (cr h' k).symm kk)
  rw [← e, ← e']
  exact this.eq

theorem normal_sylow (G : Type*) [Group G] [Finite G] (p e m : ℕ) [Fact p.Prime]
    (h : Nat.card G = p ^ e * m) (hm : ¬ p ∣ m)
    (uniq : ∀ d, d ∣ m → d % p = 1 → d = 1) :
    ∃ H : Subgroup G, H.Normal ∧ Nat.card H = p ^ e := by
  have hp : p.Prime := Fact.out
  obtain ⟨P⟩ : Nonempty (Sylow p G) := inferInstance
  have m0 : m ≠ 0 := by rintro rfl; exact hm (dvd_zero p)
  have cP : Nat.card P = p ^ e := by
    rw [P.card_eq_multiplicity, h, Nat.factorization_mul (pow_ne_zero _ hp.ne_zero) m0,
      add_apply, Nat.factorization_pow_self hp, Nat.factorization_eq_zero_of_not_dvd hm,
      add_zero]
  have idx : (P : Subgroup G).index = m := by
    have := (P : Subgroup G).card_mul_index
    rw [cP, h] at this
    exact Nat.eq_of_mul_eq_mul_left (pow_pos hp.pos _) this
  have one : Nat.card (Sylow p G) = 1 := by
    refine uniq _ (idx ▸ P.card_dvd_index) ?_
    have := card_sylow_modEq_one p G
    rwa [Nat.ModEq, Nat.one_mod_eq_one.mpr hp.ne_one] at this
  have : Subsingleton (Sylow p G) := (Nat.card_eq_one_iff_unique.mp one).1
  exact ⟨P, P.normal_of_subsingleton, cP⟩

theorem comm_prime {p : ℕ} (hp : p.Prime) (G : Type*) [Group G] (h : Nat.card G = p) :
    ∀ a b : G, a * b = b * a := by
  have : Fact p.Prime := ⟨hp⟩
  have : IsCyclic G := isCyclic_of_prime_card h
  exact fun a b => (IsCyclic.isMulCommutative (α := G)).is_comm.comm a b

theorem comm_prime_sq {p : ℕ} (hp : p.Prime) (G : Type*) [Group G] (h : Nat.card G = p ^ 2) :
    ∀ a b : G, a * b = b * a := by
  have : Fact p.Prime := ⟨hp⟩
  exact fun a b => (Abelian.quotient h).is_comm.comm a b

theorem comm15 (G : Type*) [Group G] (h : Nat.card G = 15) : ∀ a b : G, a * b = b * a := by
  have : Finite G := Nat.finite_of_card_ne_zero (by omega)
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
  obtain ⟨H, _, cH⟩ := normal_sylow G 3 1 5 (by rw [h]; norm_num) (by norm_num) (by
    intro d hd hm
    rcases (Nat.dvd_prime Nat.prime_five).mp hd with rfl | rfl <;> omega)
  obtain ⟨K, _, cK⟩ := normal_sylow G 5 1 3 (by rw [h]; norm_num) (by norm_num) (by
    intro d hd hm
    rcases (Nat.dvd_prime Nat.prime_three).mp hd with rfl | rfl <;> omega)
  rw [pow_one] at cH cK
  exact comm_of_two_normal H K (by rw [cH, cK, h]) (by rw [cH, cK]; norm_num)
    (comm_prime Nat.prime_three H cH) (comm_prime Nat.prime_five K cK)

theorem comm45 (G : Type*) [Group G] (h : Nat.card G = 45) : ∀ a b : G, a * b = b * a := by
  have : Finite G := Nat.finite_of_card_ne_zero (by omega)
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
  obtain ⟨H, _, cH⟩ := normal_sylow G 3 2 5 (by rw [h]; norm_num) (by norm_num) (by
    intro d hd hm
    rcases (Nat.dvd_prime Nat.prime_five).mp hd with rfl | rfl <;> omega)
  obtain ⟨K, _, cK⟩ := normal_sylow G 5 1 9 (by rw [h]; norm_num) (by norm_num) (by
    intro d hd hm
    have := Nat.le_of_dvd (by norm_num) hd
    interval_cases d <;> omega)
  rw [pow_one] at cK
  exact comm_of_two_normal H K (by rw [cH, cK, h]; norm_num) (by rw [cH, cK]; norm_num)
    (comm_prime_sq Nat.prime_three H cH) (comm_prime Nat.prime_five K cK)

/-- The action of `A = (0 -1; 1 -1)` on the plane over `ZMod 5`. -/
def matA : (ZMod 5 × ZMod 5) ≃+ (ZMod 5 × ZMod 5) where
  toFun x := (-x.2, x.1 - x.2)
  invFun y := (y.2 - y.1, -y.1)
  left_inv := by decide
  right_inv := by decide
  map_add' := by decide

theorem nonAb75 : NonAb 75 ∧ orderOf matA.toMultiplicative = 3 := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have ho : orderOf matA.toMultiplicative = 3 := by
    refine orderOf_eq_prime ?_ ?_
    · refine MulEquiv.ext fun a => ?_
      revert a
      decide
    · intro c
      have := congrArg (fun F : MulAut (Multiplicative (ZMod 5 × ZMod 5)) =>
        F (Multiplicative.ofAdd (1, 0))) c
      exact absurd this (by decide)
  have := nonAb_semidirect (Multiplicative (ZMod 5 × ZMod 5)) 3 Nat.prime_three _ ho
  have c : Nat.card (Multiplicative (ZMod 5 × ZMod 5)) = 25 := by
    rw [Nat.card_eq_fintype_card]
    decide
  rw [c] at this
  exact ⟨this, ho⟩

theorem no_order_three (n : ℕ) [NeZero n] (h : ¬ 3 ∣ n.totient) (f : AddAut (ZMod n)) :
    addOrderOf f ≠ 3 := by
  intro e
  have d := addOrderOf_dvd_natCard f
  rw [e, Nat.card_congr ((ZMod.AddAutEquivUnits n).toEquiv.trans Additive.toMul),
    Nat.card_eq_fintype_card, ZMod.card_units_eq_totient] at d
  exact h d

def abList : Finset ℕ := {1, 2, 3, 4, 5, 7, 9, 11, 13, 15, 17, 19, 23, 25, 29}

/-- The first guess. -/
def Guess (n : ℕ) : Prop :=
  (∀ p, p.Prime → ¬ p ^ 3 ∣ n) ∧
    ∀ p q : ℕ, p.Prime → q.Prime → p ∣ n → q ∣ n → ¬ q ∣ p - 1

/-- The corrected rule (only evaluated here, not proved to be the right one). -/
def Rule (n : ℕ) : Prop :=
  (∀ p, p.Prime → ¬ p ^ 3 ∣ n) ∧
    ∀ p q : ℕ, p.Prime → q.Prime → p ∣ n → q ∣ n →
      ¬ (q ∣ p - 1 ∨ (p ^ 2 ∣ n ∧ q ∣ p ^ 2 - 1))

def GuessB (B n : ℕ) : Prop :=
  (∀ p ∈ Finset.range B, p.Prime → ¬ p ^ 3 ∣ n) ∧
    ∀ p ∈ Finset.range B, ∀ q ∈ Finset.range B,
      p.Prime → q.Prime → p ∣ n → q ∣ n → ¬ q ∣ p - 1

def RuleB (B n : ℕ) : Prop :=
  (∀ p ∈ Finset.range B, p.Prime → ¬ p ^ 3 ∣ n) ∧
    ∀ p ∈ Finset.range B, ∀ q ∈ Finset.range B, p.Prime → q.Prime → p ∣ n → q ∣ n →
      ¬ (q ∣ p - 1 ∨ (p ^ 2 ∣ n ∧ q ∣ p ^ 2 - 1))

instance (B n : ℕ) : Decidable (GuessB B n) := by unfold GuessB; infer_instance
instance (B n : ℕ) : Decidable (RuleB B n) := by unfold RuleB; infer_instance

theorem guess_iff {B n : ℕ} (hn : 0 < n) (hB : n < B) :
    (Guess n ↔ GuessB B n) ∧ (Rule n ↔ RuleB B n) := by
  have le : ∀ p, p ∣ n → p ∈ Finset.range B := fun p h =>
    Finset.mem_range.mpr ((Nat.le_of_dvd hn h).trans_lt hB)
  have le3 : ∀ p, p ^ 3 ∣ n → p ∈ Finset.range B := fun p h =>
    le p ((dvd_pow_self p three_ne_zero).trans h)
  constructor
  · constructor
    · exact fun h => ⟨fun p _ => h.1 p, fun p _ q _ => h.2 p q⟩
    · exact fun h => ⟨fun p hp d => h.1 p (le3 p d) hp d,
        fun p q hp hq a b => h.2 p (le p a) q (le q b) hp hq a b⟩
  · constructor
    · exact fun h => ⟨fun p _ => h.1 p, fun p _ q _ => h.2 p q⟩
    · exact fun h => ⟨fun p hp d => h.1 p (le3 p d) hp d,
        fun p q hp hq a b => h.2 p (le p a) q (le q b) hp hq a b⟩

theorem rule_exact_power (n : ℕ) (hn : n ≠ 0) (h3 : ∀ p, p.Prime → ¬ p ^ 3 ∣ n)
    (p q : ℕ) (hp : p.Prime) (hq : q.Prime) (hpn : p ∣ n) :
    (q ∣ p - 1 ∨ (p ^ 2 ∣ n ∧ q ∣ p ^ 2 - 1)) ↔ q ∣ p ^ n.factorization p - 1 := by
  have h1 : 1 ≤ n.factorization p := (hp.dvd_iff_one_le_factorization hn).mp hpn
  have h2 : ¬ 3 ≤ n.factorization p := fun h =>
    h3 p hp ((hp.pow_dvd_iff_le_factorization hn).mpr h)
  have sq_iff : p ^ 2 ∣ n ↔ 2 ≤ n.factorization p := hp.pow_dvd_iff_le_factorization hn
  have d : p - 1 ∣ p ^ 2 - 1 := by
    simpa using Nat.sub_dvd_pow_sub_pow p 1 2
  rcases (by omega : n.factorization p = 1 ∨ n.factorization p = 2) with e | e
  · rw [e, pow_one, sq_iff, e]
    simp
  · rw [e, sq_iff, e]
    exact ⟨fun h => h.elim (fun a => a.trans d) (fun a => a.2), fun h => Or.inr ⟨le_rfl, h⟩⟩

/-- `x.grp.pgroups.order-p-squared.16.solution` -/
theorem sol16 :
    -- (a) the list
    (∀ n ∈ abList, ∀ (G : Type*) [Group G], Nat.card G = n → ∀ a b : G, a * b = b * a) ∧
    (∀ n, 1 ≤ n → n ≤ 30 → n ∉ abList → NonAb n) ∧
    -- reasons
    (∀ n d : ℕ, 0 < n → d ∣ n → NonAb d → NonAb n) ∧
    (NonAb 6 ∧ NonAb 10 ∧ NonAb 14 ∧ NonAb 22 ∧ NonAb 26 ∧ NonAb 8 ∧ NonAb 21 ∧ NonAb 27) ∧
    -- (b) the rule
    (∀ n, 1 ≤ n → n ≤ 30 →
      (n ∈ abList ↔ n = 1 ∨ n.Prime ∨ (∃ p, p.Prime ∧ n = p ^ 2) ∨ n = 15) ∧
      (n ∈ abList ↔ Guess n)) ∧
    (∀ n p : ℕ, 0 < n → p.Prime → p ^ 3 ∣ n → NonAb n) ∧
    (∀ n p q : ℕ, 0 < n → p.Prime → q.Prime → p ∣ n → q ∣ n → q ∣ p - 1 → NonAb n) ∧
    -- (c) 45
    (Guess 45 ∧ ∀ (G : Type*) [Group G], Nat.card G = 45 → ∀ a b : G, a * b = b * a) ∧
    -- (c) 75
    (Guess 75 ∧ NonAb 75 ∧
      (!![0, -1; 1, -1] : Matrix (Fin 2) (Fin 2) (ZMod 5)) ^ 2 + !![0, -1; 1, -1] + 1 = 0 ∧
      (!![0, -1; 1, -1] : Matrix (Fin 2) (Fin 2) (ZMod 5)) ^ 3 = 1 ∧
      (!![0, -1; 1, -1] : Matrix (Fin 2) (Fin 2) (ZMod 5)) ≠ 1 ∧
      orderOf matA.toMultiplicative = 3 ∧
      (3 ∣ 5 ^ 2 - 1 ∧ ¬ 3 ∣ 5 - 1) ∧
      (∀ f : AddAut (ZMod 5), addOrderOf f ≠ 3) ∧ (∀ f : AddAut (ZMod 25), addOrderOf f ≠ 3)) ∧
    -- the corrected rule, evaluated
    ((∀ n, 1 ≤ n → n ≤ 30 → (n ∈ abList ↔ Rule n)) ∧ Rule 45 ∧ ¬ Rule 75 ∧
      ∀ n, n ≠ 0 → (∀ p, p.Prime → ¬ p ^ 3 ∣ n) → ∀ p q : ℕ, p.Prime → q.Prime → p ∣ n →
        ((q ∣ p - 1 ∨ (p ^ 2 ∣ n ∧ q ∣ p ^ 2 - 1)) ↔ q ∣ p ^ n.factorization p - 1)) := by
  have mulAb : ∀ n d : ℕ, 0 < n → d ∣ n → NonAb d → NonAb n := fun n d => nonAb_mul
  have d6 : NonAb 6 := nonAb_dihedral 3 (by norm_num)
  have d8 : NonAb 8 := nonAb_dihedral 4 (by norm_num)
  have d10 : NonAb 10 := nonAb_dihedral 5 (by norm_num)
  have d14 : NonAb 14 := nonAb_dihedral 7 (by norm_num)
  have d22 : NonAb 22 := nonAb_dihedral 11 (by norm_num)
  have d26 : NonAb 26 := nonAb_dihedral 13 (by norm_num)
  have d21 : NonAb 21 := nonAb_pq 7 3 (by norm_num) Nat.prime_three (by norm_num)
  have d27 : NonAb 27 := nonAb_cube 3 Nat.prime_three
  have lists : ∀ n ∈ Finset.Icc 1 30,
      (n ∈ abList ↔ n = 1 ∨ n.Prime ∨ (∃ p ∈ Finset.range 6, p.Prime ∧ n = p ^ 2) ∨ n = 15) ∧
      (n ∈ abList ↔ GuessB 31 n) ∧ (n ∈ abList ↔ RuleB 31 n) := by
    unfold abList
    decide +kernel
  refine ⟨?_, ?_, mulAb, ⟨d6, d10, d14, d22, d26, d8, d21, d27⟩, ?_, ?_, ?_,
    ⟨?_, fun G _ h => comm45 G h⟩,
    ⟨?_, nonAb75.1, by decide, by decide, by decide, nonAb75.2, by norm_num,
      fun f => no_order_three 5 (by decide) f, fun f => no_order_three 25 (by decide) f⟩,
    ?_, ?_, ?_, fun n hn h3 p q hp hq hpn => rule_exact_power n hn h3 p q hp hq hpn⟩
  · intro n hn G _ h
    simp only [abList, Finset.mem_insert, Finset.mem_singleton] at hn
    rcases hn with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl
    · have := (Nat.card_eq_one_iff_unique.mp h).1
      exact fun a b => Subsingleton.elim _ _
    · exact comm_prime Nat.prime_two G h
    · exact comm_prime Nat.prime_three G h
    · exact comm_prime_sq Nat.prime_two G h
    · exact comm_prime Nat.prime_five G h
    · exact comm_prime (by norm_num) G h
    · exact comm_prime_sq Nat.prime_three G h
    · exact comm_prime (by norm_num) G h
    · exact comm_prime (by norm_num) G h
    · exact comm15 G h
    · exact comm_prime (by norm_num) G h
    · exact comm_prime (by norm_num) G h
    · exact comm_prime (by norm_num) G h
    · exact comm_prime_sq Nat.prime_five G h
    · exact comm_prime (by norm_num) G h
  · intro n h1 h30 hn
    have h0 : 0 < n := h1
    have key : ∀ m ∈ Finset.Icc 1 30, m ∉ abList →
        6 ∣ m ∨ 8 ∣ m ∨ 10 ∣ m ∨ 14 ∣ m ∨ 22 ∣ m ∨ 26 ∣ m ∨ 21 ∣ m ∨ 27 ∣ m := by
      unfold abList
      decide
    rcases key n (Finset.mem_Icc.mpr ⟨h1, h30⟩) hn with d | d | d | d | d | d | d | d
    · exact mulAb n 6 h0 d d6
    · exact mulAb n 8 h0 d d8
    · exact mulAb n 10 h0 d d10
    · exact mulAb n 14 h0 d d14
    · exact mulAb n 22 h0 d d22
    · exact mulAb n 26 h0 d d26
    · exact mulAb n 21 h0 d d21
    · exact mulAb n 27 h0 d d27
  · intro n h1 h30
    have h := lists n (Finset.mem_Icc.mpr ⟨h1, h30⟩)
    refine ⟨h.1.trans ?_, h.2.1.trans (guess_iff h1 (by omega)).1.symm⟩
    refine or_congr_right (or_congr_right (or_congr_left ⟨?_, ?_⟩))
    · rintro ⟨p, _, hp⟩
      exact ⟨p, hp⟩
    · rintro ⟨p, hp, e⟩
      refine ⟨p, Finset.mem_range.mpr ?_, hp, e⟩
      by_contra hc
      have := Nat.pow_le_pow_left (show 6 ≤ p by omega) 2
      omega
  · intro n p hn hp d
    exact mulAb n _ hn d (nonAb_cube p hp)
  · intro n p q hn hp hq a b d
    have lt : q < p := by
      have := Nat.le_of_dvd (by have := hp.two_le; omega) d
      have := hp.two_le
      omega
    have co : Nat.Coprime p q :=
      (Nat.coprime_primes hp hq).mpr (Nat.ne_of_gt lt)
    exact mulAb n _ hn (co.mul_dvd_of_dvd_of_dvd a b) (nonAb_pq p q hp hq d)
  · refine (guess_iff (B := 46) (by norm_num) (by norm_num)).1.mpr ?_
    decide +kernel
  · refine (guess_iff (B := 76) (by norm_num) (by norm_num)).1.mpr ?_
    decide +kernel
  · intro n h1 h30
    exact (lists n (Finset.mem_Icc.mpr ⟨h1, h30⟩)).2.2.trans (guess_iff h1 (by omega)).2.symm
  · refine (guess_iff (B := 46) (by norm_num) (by norm_num)).2.mpr ?_
    decide +kernel
  · intro h
    exact h.2 5 3 Nat.prime_five Nat.prime_three (by norm_num) (by norm_num)
      (Or.inr (by norm_num))

/-! ### Exercise 17 -/

theorem sol17_general : ∀ (p : ℕ) [Fact p.Prime] (G : Type*) [Group G], Nat.card G = p ^ 3 →
      (¬ ∀ a b : G, a * b = b * a) →
      Nat.card (center G) = p ∧
      (∀ x : G, x ∉ center G →
        Nat.card (centralizer ({x} : Set G)) = p ^ 2 ∧ Nat.card {y : G // IsConj x y} = p) ∧
      Nat.card (ConjClasses G) = p ^ 2 + p - 1 ∧
      (∀ M : Subgroup G, Nat.card M = p ^ 2 →
        (∀ a ∈ M, ∀ b ∈ M, a * b = b * a) ∧ M.Normal ∧ center G ≤ M) ∧
      Nat.card {M : Subgroup G // Nat.card M = p ^ 2} = p + 1 ∧
      (∀ x : G, x ∉ center G → ∀ M : Subgroup G,
        (Nat.card M = p ^ 2 ∧ x ∈ M) ↔ M = centralizer ({x} : Set G)) := by
  intro p _ G _ h hn
  classical
  have hp : p.Prime := Fact.out
  have : Finite G := Nat.finite_of_card_ne_zero (h.trans_ne (pow_ne_zero _ hp.ne_zero))
  let _ := Fintype.ofFinite G
  obtain ⟨zc, qc, qn⟩ := cube_center h hn
  have cent : ∀ x : G, x ∉ center G → Nat.card (centralizer ({x} : Set G)) = p ^ 2 := by
    intro x hx
    have lower : center G < centralizer ({x} : Set G) :=
      lt_of_le_of_ne (center_le_centralizer _) fun e =>
        hx (by rw [e]; exact mem_centralizer_singleton_iff.mpr (Commute.refl x))
    have upper : centralizer ({x} : Set G) ≠ ⊤ := fun e => hx (mem_center_iff.mpr fun y =>
      mem_centralizer_singleton_iff.mp
        (show y ∈ centralizer ({x} : Set G) by rw [e]; exact mem_top _))
    obtain ⟨k, hk, e⟩ := (Nat.dvd_prime_pow hp).mp
      (h ▸ (centralizer ({x} : Set G)).card_subgroup_dvd_card)
    have d := card_dvd_of_le lower.le
    rw [zc, e] at d
    rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3) with rfl | rfl | rfl | rfl
    · rw [pow_zero] at d
      exact absurd (Nat.dvd_one.mp d) hp.ne_one
    · exact absurd (eq_of_le_of_card_ge lower.le (by rw [zc, e, pow_one])) lower.ne
    · exact e
    · exact absurd ((centralizer ({x} : Set G)).eq_top_of_card_eq (e.trans h.symm)) upper
  have idx : ∀ (H : Subgroup G), Nat.card H = p ^ 2 → H.index = p := by
    intro H e
    have := H.index_mul_card
    rw [h, e] at this
    exact Nat.eq_of_mul_eq_mul_right (pow_pos hp.pos 2) (by rw [this]; ring)
  have cls : ∀ x : G, x ∉ center G → Nat.card {y : G // IsConj x y} = p := by
    intro x hx
    have e : {y : G // IsConj x y} ≃ MulAction.orbit (ConjAct G) x :=
      Equiv.subtypeEquivRight fun y => by
        rw [ConjAct.mem_orbit_conjAct, isConj_comm]
    have s : (MulAction.stabilizer (ConjAct G) x).index = p := by
      have : MulAction.stabilizer (ConjAct G) x =
          (centralizer ({x} : Set G)).map (ConjAct.toConjAct : G ≃* ConjAct G).toMonoidHom := by
        ext g
        rw [MulAction.mem_stabilizer_iff, mem_map_equiv, mem_centralizer_singleton_iff,
          ConjAct.smul_def, mul_inv_eq_iff_eq_mul]
        rfl
      rw [this, index_map_of_bijective
        (ConjAct.toConjAct : G ≃* ConjAct G).bijective]
      exact idx _ (cent x hx)
    rw [Nat.card_congr e, Nat.card_coe_set_eq, ← MulAction.index_stabilizer, s]
  have mb : ∀ M : Subgroup G, Nat.card M = p ^ 2 →
      (∀ a ∈ M, ∀ b ∈ M, a * b = b * a) ∧ M.Normal ∧ center G ≤ M := by
    intro M hM
    have ab : ∀ a ∈ M, ∀ b ∈ M, a * b = b * a := by
      intro a ha b hb
      have := (Abelian.quotient hM).is_comm.comm ⟨a, ha⟩ ⟨b, hb⟩
      exact congrArg Subtype.val this
    have nm : M.Normal := by
      apply normal_of_index_eq_minFac_card
      rw [idx M hM, h, hp.pow_minFac (by norm_num)]
    refine ⟨ab, nm, ?_⟩
    by_contra zm
    have dis : Disjoint (center G) M := by
      have dv : Nat.card (center G ⊓ M : Subgroup G) ∣ Nat.card (center G) :=
        card_dvd_of_le inf_le_left
      rw [zc] at dv
      rcases (Nat.dvd_prime hp).mp dv with e | e
      · exact disjoint_iff.mpr (card_eq_one.mp e)
      · have eq : center G ⊓ M = center G :=
          eq_of_le_of_card_ge inf_le_left (by rw [zc, e])
        exact absurd (inf_eq_left.mp eq) zm
    have cover : (center G).IsComplement' M :=
      isComplement'_of_card_mul_and_disjoint (by rw [zc, hM, h]; ring) dis
    apply hn
    intro a b
    obtain ⟨⟨z, m⟩, e⟩ := cover.2 a
    obtain ⟨⟨z', m'⟩, e'⟩ := cover.2 b
    dsimp only at e e'
    have cz : ∀ (w : center G) (g : G), Commute (w : G) g := fun w g =>
      (mem_center_iff.mp w.2 g).symm
    have mm : Commute (m : G) (m' : G) := ab _ m.2 _ m'.2
    have : Commute ((z : G) * m) ((z' : G) * m') :=
      Commute.mul_left (cz z _)
        (Commute.mul_right (cz z' m.1).symm mm)
    rw [← e, ← e']
    exact this.eq
  have dd : ∀ x : G, x ∉ center G → ∀ M : Subgroup G,
      (Nat.card M = p ^ 2 ∧ x ∈ M) ↔ M = centralizer ({x} : Set G) := by
    intro x hx M
    constructor
    · rintro ⟨hM, xM⟩
      refine eq_of_le_of_card_ge (fun m hm => ?_) (by rw [hM, cent x hx])
      exact mem_centralizer_singleton_iff.mpr ((mb M hM).1 m hm x xM)
    · rintro rfl
      exact ⟨cent x hx, mem_centralizer_singleton_iff.mpr rfl⟩
  refine ⟨zc, fun x hx => ⟨cent x hx, cls x hx⟩, ?_, mb, ?_, dd⟩
  · -- (a): count commuting pairs
    have c1 := card_comm_eq_card_conjClasses_mul_card G
    have c2 : Nat.card {q : G × G // Commute q.1 q.2} =
        ∑ x : G, Nat.card (centralizer ({x} : Set G)) := by
      rw [Nat.card_congr (Equiv.subtypeProdEquivSigmaSubtype (fun a b : G => Commute a b)),
        Nat.card_sigma]
      refine Finset.sum_congr rfl fun x _ => Nat.card_congr (Equiv.subtypeEquivRight fun y => ?_)
      rw [mem_centralizer_singleton_iff]
      exact ⟨fun c => c.eq.symm, fun c => c.symm⟩
    have s : ∑ x : G, Nat.card (centralizer ({x} : Set G)) =
        p * p ^ 3 + (p ^ 3 - p) * p ^ 2 := by
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun x => x ∈ center G)]
      have a : (Finset.univ.filter fun x => x ∈ center G).card = p := by
        rw [← zc, Nat.card_eq_fintype_card, Fintype.card_subtype]
      have b : (Finset.univ.filter fun x => x ∉ center G).card = p ^ 3 - p := by
        have := Finset.card_filter_add_card_filter_not (s := Finset.univ)
          (fun x : G => x ∈ center G)
        rw [a, Finset.card_univ, ← Nat.card_eq_fintype_card, h] at this
        omega
      congr 1
      · rw [Finset.sum_congr rfl (g := fun _ => p ^ 3), Finset.sum_const, a, smul_eq_mul]
        intro x hx
        have : centralizer ({x} : Set G) = ⊤ := by
          rw [centralizer_eq_top_iff_subset, Set.singleton_subset_iff]
          exact (Finset.mem_filter.mp hx).2
        rw [this, card_top, h]
      · rw [Finset.sum_congr rfl (g := fun _ => p ^ 2), Finset.sum_const, b, smul_eq_mul]
        intro x hx
        exact cent x (Finset.mem_filter.mp hx).2
    rw [c2, s, h] at c1
    have le : p ≤ p ^ 3 := Nat.le_self_pow (by norm_num) p
    have le2 : 1 ≤ p ^ 2 + p := by have := hp.pos; omega
    refine Nat.eq_of_mul_eq_mul_right (pow_pos hp.pos 3) (c1.symm.trans ?_)
    zify [le, le2]
    ring
  · -- (c): correspondence with the subgroups of order p of G/Z
    obtain ⟨φ⟩ := quotient_square qc qn
    have count : Nat.card (Subgroups.Subs (G ⧸ center G) p) = p + 1 := by
      have e : Subgroups.Subs (G ⧸ center G) p ≃
          Subgroups.Subs (Subgroups.C p × Subgroups.C p) p :=
        Equiv.subtypeEquiv φ.mapSubgroup.toEquiv fun H => by
          have : Nat.card (φ.mapSubgroup H) = Nat.card H :=
            (Nat.card_congr (φ.subgroupMap H).toEquiv).symm
          show _ ↔ Nat.card (φ.mapSubgroup H) = p
          rw [this]
      rw [Nat.card_congr e]
      exact (Subgroups.certificate.{0} p hp).2.1.2.1
    have iq : ∀ H : Subgroup (G ⧸ center G),
        Nat.card H = p ↔ Nat.card (H.comap (QuotientGroup.mk' (center G))) = p ^ 2 := by
      intro H
      have i := index_comap_of_surjective H (QuotientGroup.mk'_surjective (center G))
      have a := H.index_mul_card
      have b := (H.comap (QuotientGroup.mk' (center G))).index_mul_card
      rw [qc] at a
      rw [i, h] at b
      have i0 : H.index ≠ 0 := Subgroup.index_ne_zero_of_finite
      constructor
      · intro e
        rw [e] at a
        have hi : H.index = p := Nat.eq_of_mul_eq_mul_right hp.pos (by rw [a, sq])
        rw [hi] at b
        exact Nat.eq_of_mul_eq_mul_left hp.pos (by rw [b]; ring)
      · intro e
        rw [e] at b
        have hi : H.index = p :=
          Nat.eq_of_mul_eq_mul_right (pow_pos hp.pos 2) (by rw [b]; ring)
        rw [hi, sq] at a
        exact Nat.eq_of_mul_eq_mul_left hp.pos a
    have e : Subgroups.Subs (G ⧸ center G) p ≃ {M : Subgroup G // Nat.card M = p ^ 2} :=
      Equiv.ofBijective
        (fun H => ⟨H.1.comap (QuotientGroup.mk' (center G)), (iq H.1).mp H.2⟩) <| by
        constructor
        · intro H K e
          exact Subtype.ext (comap_injective (QuotientGroup.mk'_surjective _)
            (congrArg Subtype.val e))
        · rintro ⟨M, hM⟩
          have c : (M.map (QuotientGroup.mk' (center G))).comap (QuotientGroup.mk' (center G))
              = M := by
            rw [comap_map_eq, QuotientGroup.ker_mk', sup_eq_left.mpr (mb M hM).2.2]
          exact ⟨⟨M.map (QuotientGroup.mk' (center G)), (iq _).mpr (by rw [c]; exact hM)⟩,
            Subtype.ext c⟩
    rw [← Nat.card_congr e, count]

/-- `x.grp.pgroups.order-p-squared.17.solution` -/
theorem sol17 :
    (∀ (p : ℕ) [Fact p.Prime] (G : Type*) [Group G], Nat.card G = p ^ 3 →
      (¬ ∀ a b : G, a * b = b * a) →
      Nat.card (center G) = p ∧
      (∀ x : G, x ∉ center G →
        Nat.card (centralizer ({x} : Set G)) = p ^ 2 ∧ Nat.card {y : G // IsConj x y} = p) ∧
      -- (a)
      Nat.card (ConjClasses G) = p ^ 2 + p - 1 ∧
      -- (b)
      (∀ M : Subgroup G, Nat.card M = p ^ 2 →
        (∀ a ∈ M, ∀ b ∈ M, a * b = b * a) ∧ M.Normal ∧ center G ≤ M) ∧
      -- (c)
      Nat.card {M : Subgroup G // Nat.card M = p ^ 2} = p + 1 ∧
      -- (d)
      (∀ x : G, x ∉ center G → ∀ M : Subgroup G,
        (Nat.card M = p ^ 2 ∧ x ∈ M) ↔ M = centralizer ({x} : Set G))) ∧
    -- the check on D4
    (Nat.card (ConjClasses (DihedralGroup 4)) = 5 ∧
      (∀ x y : DihedralGroup 4, (∃ c, c * x * c⁻¹ = y) ↔
        (x = y ∨ (x = .r 1 ∧ y = .r 3) ∨ (x = .r 3 ∧ y = .r 1) ∨
          (x = .sr 0 ∧ y = .sr 2) ∨ (x = .sr 2 ∧ y = .sr 0) ∨
          (x = .sr 3 ∧ y = .sr 1) ∨ (x = .sr 1 ∧ y = .sr 3))) ∧
      Nat.card {M : Subgroup (DihedralGroup 4) // Nat.card M = 4} = 3 ∧
      ∀ S : Set (DihedralGroup 4),
        S = {.r 0, .r 1, .r 2, .r 3} ∨ S = {.r 0, .r 2, .sr 0, .sr 2} ∨
          S = {.r 0, .r 2, .sr 3, .sr 1} →
        ∃ M : Subgroup (DihedralGroup 4), (M : Set _) = S ∧ Nat.card M = 4) := by
  refine ⟨sol17_general, ?_⟩
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have d4 := sol17_general 2 (DihedralGroup 4) (by rw [DihedralGroup.nat_card]; norm_num) (by decide)
  have mk : ∀ S : Finset (DihedralGroup 4), (1 : DihedralGroup 4) ∈ S →
      (∀ a ∈ S, ∀ b ∈ S, a * b ∈ S) → (∀ a ∈ S, a⁻¹ ∈ S) → S.card = 4 →
      ∃ M : Subgroup (DihedralGroup 4),
        (M : Set (DihedralGroup 4)) = (S : Set (DihedralGroup 4)) ∧ Nat.card M = 4 := by
    intro S h1 hm hi hc
    refine ⟨{ carrier := S
              one_mem' := h1
              mul_mem' := fun ha hb => hm _ ha _ hb
              inv_mem' := fun ha => hi _ ha }, rfl, ?_⟩
    show Nat.card (S : Set (DihedralGroup 4)) = 4
    rw [Nat.card_coe_set_eq, Set.ncard_coe_finset, hc]
  refine ⟨d4.2.2.1, by decide, d4.2.2.2.2.1, ?_⟩
  rintro S (rfl | rfl | rfl)
  · simpa using mk {.r 0, .r 1, .r 2, .r 3} (by decide) (by decide) (by decide) (by decide)
  · simpa using mk {.r 0, .r 2, .sr 0, .sr 2} (by decide) (by decide) (by decide) (by decide)
  · simpa using mk {.r 0, .r 2, .sr 3, .sr 1} (by decide) (by decide) (by decide) (by decide)

end Arche.Lessons.Sol.L6.B03
