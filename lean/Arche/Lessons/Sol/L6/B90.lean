import Arche.Lessons.Sol.L6.B06
import Arche.Lessons.Sol.L6.B11

/-!
Certificates for `x.grp.pgroups.unique-subgroup-of-order-p.{03,06,16}.solution` and
`grp.nilpotent.false-jacobi-without-conjugates.witness`, completing theorems of the files
`B06` and `B11` where the atom says more than they did.
-/

namespace Arche.Lessons.Sol.L6.B90

section PGroups

open Subgroup Finset
open Arche.Lessons.PGroups
open CyclicIndexModels CyclicIndexNormalForm
open Arche.Lessons.Astra.PgroupsOrderPSquared1
open Arche.Lessons.Astra.PgroupsUniqueSubgroupOfOrderP1
open Arche.Lessons.Sol.L6.B06

/-- x.grp.pgroups.unique-subgroup-of-order-p.03.solution -/
theorem unique_subgroup_03 :(
    -- (a) false
    (IsPGroup 2 (QuaternionGroup 2) ∧ ¬ IsCyclic (QuaternionGroup 2) ∧
      (∀ H : Subgroup (QuaternionGroup 2), (∀ a ∈ H, ∀ b ∈ H, a * b = b * a) → IsCyclic H) ∧
      (∀ H : Subgroup (QuaternionGroup 2), (∀ a ∈ H, ∀ b ∈ H, a * b = b * a) ↔ H ≠ ⊤) ∧
      Nat.card {H : Subgroup (QuaternionGroup 2) // H ≠ ⊤} = 5) ∧
    -- (b) true
    (∀ (p n : ℕ) [Fact p.Prime] (G : Type*) [Group G], Nat.card G = p ^ n → 1 ≤ n →
      (∃! M : Subgroup G, M.index = p) → IsCyclic G) ∧
    -- (c) false
    ((Nat.card (DihedralGroup 4) = 2 ^ 3 ∧ IsCyclic (center (DihedralGroup 4)) ∧
        (∀ g, g ∈ center (DihedralGroup 4) ↔ g = 1 ∨ g = .r 2) ∧
        nsub (DihedralGroup 4) 2 = 5) ∧
      (Nat.card (Modular 2 4 (by omega)) = 2 ^ 4 ∧ IsCyclic (center (Modular 2 4 (by omega))) ∧
        Nat.card (center (Modular 2 4 (by omega))) = 4 ∧ nsub (Modular 2 4 (by omega)) 2 = 3)) ∧
    -- (d) true
    (∀ (p : ℕ) [Fact p.Prime] (G : Type*) [Group G] [Finite G] [Nontrivial G], IsPGroup p G →
      ((∃! P : Subgroup G, Nat.card P = p) ↔
        IsCyclic (center G) ∧ ∀ g : G, orderOf g = p → g ∈ center G)) ∧
    -- (e) false: true for subgroups, false for quotients
    ((∀ (p : ℕ) [Fact p.Prime] (G : Type*) [Group G], IsPGroup p G →
        (∃! P : Subgroup G, Nat.card P = p) → ∀ H : Subgroup G, H ≠ ⊥ →
        ∃! P : Subgroup H, Nat.card P = p) ∧
      (∃! P : Subgroup (QuaternionGroup 2), Nat.card P = 2) ∧
      (∃ (N : Subgroup (QuaternionGroup 2)) (_ : N.Normal),
        (∀ g, g ∈ N ↔ g = 1 ∨ g = .a 2) ∧
        Nonempty (QuaternionGroup 2 ⧸ N ≃* Multiplicative (ZMod 2) × Multiplicative (ZMod 2)) ∧
        nsub (QuaternionGroup 2 ⧸ N) 2 = 3) ∧
      (∀ n, 3 ≤ n → ∀ (N : Subgroup (QuaternionGroup (2 ^ (n - 2)))) [N.Normal], N ≠ ⊥ →
        (∃! P : Subgroup (QuaternionGroup (2 ^ (n - 2)) ⧸ N), Nat.card P = 2) →
        Nat.card (QuaternionGroup (2 ^ (n - 2)) ⧸ N) ≤ 2))) ∧
    -- the centre of the second witness of (c)
    (∃ x : Modular 2 4 (by omega), orderOf x = 8 ∧
      center (Modular 2 4 (by omega)) = zpowers (x ^ 2)) := by
  obtain ⟨a, b, c, d, -, e⟩ := Arche.Lessons.Sol.L6.B06.unique_subgroup_03.{_, _, 0}
  refine ⟨⟨a, b, c, d, ?_, e⟩, ?_⟩
  · intro p _ G _ pg h H hH
    obtain ⟨P, hP, hu⟩ := h
    have pr : p.Prime := Fact.out
    obtain ⟨g, hg, g1⟩ := H.bot_or_exists_ne_one.resolve_left hH
    obtain ⟨k, hk⟩ := IsPGroup.iff_orderOf.1 pg g
    have k0 : k ≠ 0 := by
      rintro rfl
      exact g1 (orderOf_eq_one_iff.1 (by simpa using hk))
    have o : orderOf (g ^ p ^ (k - 1)) = p := by
      rw [orderOf_pow_of_dvd (pow_ne_zero _ pr.ne_zero)
        (hk ▸ pow_dvd_pow p (Nat.sub_le k 1)), hk, Nat.pow_div (Nat.sub_le k 1) pr.pos,
        show k - (k - 1) = 1 by omega, pow_one]
    have eq : zpowers (g ^ p ^ (k - 1)) = P := hu _ ((Nat.card_zpowers _).trans o)
    have le : P ≤ H := eq ▸ zpowers_le.2 (pow_mem hg _)
    refine ⟨P.subgroupOf H, (Nat.card_congr (subgroupOfEquivOfLe le).toEquiv).trans hP,
      fun Q hQ => ?_⟩
    have : Q.map H.subtype = P := hu _ ((card_map_of_injective H.subtype_injective).trans hQ)
    rw [← this, subgroupOf, comap_map_eq_self_of_injective H.subtype_injective]
  · obtain ⟨size, x, y, hy⟩ := ModularGroupProperties.exists_pair (p := 2) (n := 4) (by omega)
    have : Finite (Modular 2 4 (by omega)) := Nat.finite_of_card_ne_zero (by rw [size]; norm_num)
    obtain ⟨-, -, ⟨hz, -, -⟩, -⟩ := ModularGroupProperties.part_one (p := 2) (by omega) size hy
    exact ⟨x, hy.order, hz⟩

/-- x.grp.pgroups.unique-subgroup-of-order-p.06.solution -/
theorem unique_subgroup_06 :(
    -- (a)
    ((∀ (G : Type*) [Group G], Nat.card G = 16 →
        (Nat.card {g : G // orderOf g = 2} = 1 ↔
          IsCyclic G ∨ Nonempty (G ≃* QuaternionGroup 4))) ∧
      (Nat.card (Multiplicative (ZMod 16)) = 16 ∧
        Nat.card {g : Multiplicative (ZMod 16) // orderOf g = 2} = 1) ∧
      (Nat.card (QuaternionGroup 4) = 16 ∧ Nat.card {g : QuaternionGroup 4 // orderOf g = 2} = 1) ∧
      ¬ IsCyclic (QuaternionGroup 4)) ∧
    -- (b): orders and involutions
    ((Nat.card (Multiplicative (ZMod 8) × Multiplicative (ZMod 2)) = 16 ∧
        Nat.card {g : Multiplicative (ZMod 8) × Multiplicative (ZMod 2) // orderOf g = 2} = 3) ∧
      (Nat.card (Multiplicative (ZMod 4) × Multiplicative (ZMod 4)) = 16 ∧
        Nat.card {g : Multiplicative (ZMod 4) × Multiplicative (ZMod 4) // orderOf g = 2} = 3) ∧
      (Nat.card (Modular 2 4 (by omega)) = 16 ∧
        Nat.card {g : Modular 2 4 (by omega) // orderOf g = 2} = 3) ∧
      (Nat.card C4C4 = 16 ∧ Nat.card {g : C4C4 // orderOf g = 2} = 3 ∧
        Nat.card {g : C4C4 // orderOf g = 1} = 1 ∧ Nat.card {g : C4C4 // orderOf g = 4} = 12) ∧
      (Nat.card (Multiplicative (ZMod 2) × QuaternionGroup 2) = 16 ∧
        Nat.card {g : Multiplicative (ZMod 2) × QuaternionGroup 2 // orderOf g = 2} = 3)) ∧
    -- (b): no two are isomorphic
    (IsEmpty (Multiplicative (ZMod 8) × Multiplicative (ZMod 2) ≃*
        Multiplicative (ZMod 4) × Multiplicative (ZMod 4)) ∧
      IsEmpty (Multiplicative (ZMod 8) × Multiplicative (ZMod 2) ≃* Modular 2 4 (by omega)) ∧
      IsEmpty (Multiplicative (ZMod 8) × Multiplicative (ZMod 2) ≃* C4C4) ∧
      IsEmpty (Multiplicative (ZMod 8) × Multiplicative (ZMod 2) ≃*
        Multiplicative (ZMod 2) × QuaternionGroup 2) ∧
      IsEmpty (Multiplicative (ZMod 4) × Multiplicative (ZMod 4) ≃* Modular 2 4 (by omega)) ∧
      IsEmpty (Multiplicative (ZMod 4) × Multiplicative (ZMod 4) ≃* C4C4) ∧
      IsEmpty (Multiplicative (ZMod 4) × Multiplicative (ZMod 4) ≃*
        Multiplicative (ZMod 2) × QuaternionGroup 2) ∧
      IsEmpty (Modular 2 4 (by omega) ≃* C4C4) ∧
      IsEmpty (Modular 2 4 (by omega) ≃* Multiplicative (ZMod 2) × QuaternionGroup 2) ∧
      IsEmpty (C4C4 ≃* Multiplicative (ZMod 2) × QuaternionGroup 2)) ∧
    -- (c)
    (∀ (G : Type*) [Group G], IsPGroup 2 G → Nat.card {g : G // orderOf g = 2} = 3 →
      ∃ V : Subgroup G, V.Normal ∧ (∀ g, g ∈ V ↔ g = 1 ∨ orderOf g = 2) ∧ IsKleinFour V)) ∧
    -- the invariants used to tell the five groups apart
    ((∃ g : Multiplicative (ZMod 8) × Multiplicative (ZMod 2), orderOf g = 8) ∧
      (∀ g : Multiplicative (ZMod 4) × Multiplicative (ZMod 4), orderOf g ≠ 8) ∧
      (∃ g : Modular 2 4 (by omega), orderOf g = 8) ∧
      (∀ g : C4C4, orderOf g ≠ 8) ∧
      (∀ g : Multiplicative (ZMod 2) × QuaternionGroup 2, orderOf g ≠ 8)) ∧
    ((∀ g : Multiplicative (ZMod 2) × QuaternionGroup 2,
        orderOf g = 4 → g ^ 2 = (1, .a 2)) ∧
      Nat.card (Set.range fun g : Multiplicative (ZMod 2) × QuaternionGroup 2 => g ^ 2) = 2 ∧
      (∀ (u : Multiplicative (ZMod 2)) (q : QuaternionGroup 2),
        (u, q) ^ 2 = 1 ↔ q = 1 ∨ q = .a 2)) ∧
    (let a : C4C4 := SemidirectProduct.inl (.ofAdd 1)
     let b : C4C4 := SemidirectProduct.inr (.ofAdd 1)
     orderOf a = 4 ∧ orderOf b = 4 ∧ b * a * b⁻¹ = a⁻¹ ∧ zpowers a ⊓ zpowers b = ⊥ ∧
       (1 : C4C4) ≠ a ^ 2 ∧ (1 : C4C4) ≠ b ^ 2 ∧ a ^ 2 ≠ b ^ 2) := by
  have n8 {G : Type} [Group G] (h : ∀ g : G, g ^ 4 = 1) (g : G) : orderOf g ≠ 8 := by
    intro o
    have := Nat.le_of_dvd (by norm_num) (orderOf_dvd_of_pow_eq_one (h g))
    omega
  have o4 {G : Type} [Group G] (g : G) (h4 : g ^ 4 = 1) (h2 : g ^ 2 ≠ 1) : orderOf g = 4 :=
    orderOf_eq_prime_pow (p := 2) (n := 1) h2 h4
  refine ⟨Arche.Lessons.Sol.L6.B06.unique_subgroup_06, ⟨?_, n8 (by decide +kernel), ?_,
    n8 (by decide +kernel), n8 (by decide +kernel)⟩, ⟨?_, ?_, ?_⟩, ?_⟩
  · refine ⟨(.ofAdd 1, 1), orderOf_eq_prime_pow (p := 2) (n := 2) (by decide +kernel)
      (by decide +kernel)⟩
  · obtain ⟨_, x, y, hy⟩ := ModularGroupProperties.exists_pair (p := 2) (n := 4) (by omega)
    exact ⟨x, hy.order⟩
  · have key : ∀ g : Multiplicative (ZMod 2) × QuaternionGroup 2,
        g ^ 2 ≠ 1 → g ^ 2 = (1, .a 2) := by decide +kernel
    intro g hg
    refine key g fun h => ?_
    have := Nat.le_of_dvd (by norm_num) (orderOf_dvd_of_pow_eq_one h)
    omega
  · have e : (Set.range fun g : Multiplicative (ZMod 2) × QuaternionGroup 2 => g ^ 2) =
        {1, (1, .a 2)} := by
      ext h
      rw [Set.mem_range, Set.mem_insert_iff, Set.mem_singleton_iff]
      revert h
      decide +kernel
    rw [e, Nat.card_coe_set_eq, Set.ncard_pair (by decide)]
  · decide +kernel
  · intro a b
    have meet : ∀ g : C4C4, g ∈ zpowers a → g ∈ zpowers b → g = 1 := by
      intro g ha hb
      have l : zpowers a ≤ (SemidirectProduct.rightHom : C4C4 →* _).ker :=
        zpowers_le.2 rfl
      have r : zpowers b ≤ (SemidirectProduct.inr : _ →* C4C4).range :=
        zpowers_le.2 ⟨_, rfl⟩
      obtain ⟨t, rfl⟩ := r hb
      have : t = 1 := l ha
      rw [this, map_one]
    refine ⟨o4 a (by decide +kernel) (by decide +kernel),
      o4 b (by decide +kernel) (by decide +kernel), by decide +kernel,
      eq_bot_iff.2 fun g hg => meet g hg.1 hg.2, by decide +kernel, by decide +kernel,
      by decide +kernel⟩

end PGroups

/-! ### `x.grp.pgroups.unique-subgroup-of-order-p.16` -/

section Field

lemma roots_bound {F : Type*} [Field F] (G : Subgroup Fˣ) [Finite G] [Fintype G] [DecidableEq G]
    (k : ℕ) (hk : 0 < k) : (Finset.univ.filter fun g : G => g ^ k = 1).card ≤ k := by
  classical
  have : (Finset.univ.filter fun g : G => g ^ k = 1).card ≤
      (Polynomial.nthRoots k (1 : F)).toFinset.card := by
    refine Finset.card_le_card_of_injOn (fun g => ((g : Fˣ) : F)) (fun g hg => ?_) ?_
    · rw [Finset.mem_coe, Finset.mem_filter] at hg
      rw [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_nthRoots hk]
      have := congrArg (fun h : G => ((h : Fˣ) : F)) hg.2
      simpa using this
    · intro a _ b _ h
      exact Subtype.ext (Units.ext h)
  exact this.trans ((Multiset.toFinset_card_le _).trans (Polynomial.card_nthRoots _ _))

/-- Part (a), with the counts used in the proof. -/
def PartA : Prop :=
  ∀ (F : Type*) [Field F] (G : Subgroup Fˣ) [Finite G] (p n : ℕ), p.Prime → Nat.card G = p ^ n →
    IsCyclic G ∧ (∀ a b : G, a * b = b * a) ∧
    (1 ≤ n → Nat.card {g : G // g ^ p = 1} ≤ p ∧ Nat.card {g : G // orderOf g = p} ≤ p - 1 ∧
      (∃! P : Subgroup G, Nat.card P = p) ∧
      Nat.card {g : G // g ^ p ^ (n - 1) = 1} < p ^ n)

lemma partA : PartA.{u} := by
  intro F _ G _ p n hp hG
  classical
  have := Fintype.ofFinite G
  have pos (k : ℕ) (hk : 0 < k) : Nat.card {g : G // g ^ k = 1} ≤ k := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    exact roots_bound G k hk
  have cyc : IsCyclic G := isCyclic_of_card_pow_eq_one_le fun k hk => roots_bound G k hk
  refine ⟨cyc, fun a b => mul_comm a b, fun hn => ?_⟩
  have h1 := pos p hp.pos
  have h2 : Nat.card {g : G // orderOf g = p} ≤ p - 1 := by
    have : Fact p.Prime := ⟨hp⟩
    have e : (Finset.univ.filter fun g : G => orderOf g = p) ⊆
        (Finset.univ.filter fun g : G => g ^ p = 1).erase 1 := by
      intro g hg
      rw [Finset.mem_filter] at hg
      rw [Finset.mem_erase, Finset.mem_filter]
      refine ⟨fun h => ?_, Finset.mem_univ _, ?_⟩
      · rw [h, orderOf_one] at hg
        exact hp.one_lt.ne hg.2
      · exact (congrArg (g ^ ·) hg.2).symm.trans (pow_orderOf_eq_one g)
    have := Finset.card_le_card e
    rw [Finset.card_erase_of_mem (by simp)] at this
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    have := roots_bound G p hp.pos
    omega
  have h3 : ∃! P : Subgroup G, Nat.card P = p := by
    have : Fact p.Prime := ⟨hp⟩
    obtain ⟨z, hz⟩ := exists_prime_orderOf_dvd_card' (G := G) p
      (hG ▸ dvd_pow_self p (by omega))
    have cz : Nat.card (Subgroup.zpowers z) = p := by rw [Nat.card_zpowers, hz]
    refine ⟨_, cz, fun Q hQ => ?_⟩
    have le : Q ≤ Subgroup.zpowers z := by
      intro g hg
      have gp : g ^ p = 1 := by
        have h := pow_card_eq_one' (G := Q) (x := ⟨g, hg⟩)
        rw [hQ] at h
        exact congrArg Subtype.val h
      have all : (Finset.univ.filter fun x : G => x ∈ Subgroup.zpowers z) =
          Finset.univ.filter fun x : G => x ^ p = 1 := by
        refine Finset.eq_of_subset_of_card_le (fun x hx => ?_) ?_
        · rw [Finset.mem_filter] at hx ⊢
          refine ⟨hx.1, ?_⟩
          have h := pow_card_eq_one' (G := Subgroup.zpowers z) (x := ⟨x, hx.2⟩)
          rw [cz] at h
          exact congrArg Subtype.val h
        · rw [← Fintype.card_subtype fun x : G => x ∈ Subgroup.zpowers z,
            ← Nat.card_eq_fintype_card, cz]
          exact roots_bound G p hp.pos
      have : g ∈ Finset.univ.filter fun x : G => x ∈ Subgroup.zpowers z := by
        rw [all, Finset.mem_filter]; exact ⟨Finset.mem_univ _, gp⟩
      exact (Finset.mem_filter.1 this).2
    exact Subgroup.eq_of_le_of_card_ge le (by rw [hQ, cz])
  refine ⟨h1, h2, h3, (pos _ (pow_pos hp.pos _)).trans_lt ?_⟩
  exact Nat.pow_lt_pow_right hp.one_lt (by omega)

end Field

/-! #### The quaternions -/

section Quat
open scoped Quaternion
open QuaternionGroup Subgroup

noncomputable def zeta : ℍ[ℝ] := ⟨√2 / 2, √2 / 2, 0, 0⟩
def jj : ℍ[ℝ] := ⟨0, 0, 1, 0⟩

lemma sq_one_iff (q : ℍ[ℝ]) : q ^ 2 = 1 ↔ q = 1 ∨ q = -1 := by
  rw [sq]
  exact mul_self_eq_one_iff

set_option linter.unusedSimpArgs false in
lemma sq_neg_one (b c d : ℝ) (h : b ^ 2 + c ^ 2 + d ^ 2 = 1) :
    (⟨0, b, c, d⟩ : ℍ[ℝ]) ^ 2 = -1 := by
  rw [sq]
  ext <;> simp [Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul]
  · linear_combination -h
  all_goals ring

lemma infinitely_many : {q : ℍ[ℝ] | q ^ 2 = -1}.Infinite := by
  have : Set.InjOn (fun t : ℝ => (⟨0, t, √(1 - t ^ 2), 0⟩ : ℍ[ℝ])) (Set.Icc 0 1) :=
    fun a _ b _ h => congrArg (fun q : ℍ[ℝ] => q.imI) h
  refine ((Set.Icc_infinite (zero_lt_one' ℝ)).image this).mono ?_
  rintro q ⟨t, ⟨t0, t1⟩, rfl⟩
  refine sq_neg_one t _ 0 ?_
  rw [Real.sq_sqrt (by nlinarith)]
  ring

lemma zeta_sq : zeta ^ 2 = ⟨0, 1, 0, 0⟩ := by
  have h : (√2 : ℝ) * √2 = 2 := Real.mul_self_sqrt (by norm_num)
  rw [sq]
  ext <;> simp [zeta, Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul,
    Quaternion.imK_mul]
  all_goals linear_combination (1 / 2 : ℝ) * h

lemma zeta_four : zeta ^ 4 = -1 := by
  rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, zeta_sq, sq]
  ext <;> simp [Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul]

lemma jj_sq : jj ^ 2 = -1 := sq_neg_one 0 1 0 (by norm_num)

lemma zeta_jj : zeta * jj = jj * zeta ^ 7 := by
  have e : zeta ^ 7 = -(zeta ^ 2 * zeta) := by
    rw [show (7 : ℕ) = 4 + 3 from rfl, pow_add, zeta_four, neg_one_mul, pow_succ zeta 2]
  rw [e, zeta_sq]
  ext <;> simp [zeta, jj, Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul,
    Quaternion.imK_mul]

lemma units_data : ∃ z j : ℍ[ℝ]ˣ, (z : ℍ[ℝ]) = zeta ∧ (j : ℍ[ℝ]) = jj := by
  have z0 : zeta ≠ 0 := by
    intro h
    have := zeta_four
    rw [h] at this
    norm_num at this
  have j0 : jj ≠ 0 := by
    intro h
    have := jj_sq
    rw [h] at this
    norm_num at this
  exact ⟨Units.mk0 _ z0, Units.mk0 _ j0, rfl, rfl⟩

/-- `ζ` and `j` generate a copy of the quaternion group of order 16. -/
lemma model (z j : ℍ[ℝ]ˣ) (hz : (z : ℍ[ℝ]) = zeta) (hj : (j : ℍ[ℝ]) = jj) :
    ∃ φ : QuaternionGroup 4 →* ℍ[ℝ]ˣ, Function.Injective φ ∧ φ.range = Subgroup.closure {z, j} ∧
      (∀ i : ZMod 8, φ (a i) = z ^ i.val) ∧ (∀ i : ZMod 8, φ (xa i) = j * z ^ i.val) := by
  have z4 : z ^ 4 = -1 := Units.ext (by
    rw [Units.val_pow_eq_pow_val, hz, zeta_four, Units.val_neg, Units.val_one])
  have j2 : j ^ 2 = -1 := Units.ext (by
    rw [Units.val_pow_eq_pow_val, hj, jj_sq, Units.val_neg, Units.val_one])
  have ne : (-1 : ℍ[ℝ]ˣ) ≠ 1 := by
    intro h
    have := congrArg (fun u : ℍ[ℝ]ˣ => (u : ℍ[ℝ]).re) h
    norm_num at this
  have z8 : z ^ 8 = 1 := by
    rw [show (8 : ℕ) = 4 * 2 from rfl, pow_mul, z4, neg_one_sq]
  have oz : orderOf z = 8 :=
    orderOf_eq_prime_pow (p := 2) (n := 2) (by change ¬ z ^ 4 = 1; rw [z4]; exact ne) z8
  have zj : z * j = j * z ^ 7 := Units.ext (by
    rw [Units.val_mul, Units.val_mul, Units.val_pow_eq_pow_val, hz, hj, zeta_jj])
  have red (m : ℕ) : z ^ m = z ^ (m % 8) := by rw [← oz, pow_mod_orderOf]
  have zpj (m : ℕ) : z ^ m * j = j * z ^ (7 * m) := by
    have h : SemiconjBy j (z ^ 7) z := zj.symm
    rw [pow_mul]
    exact (h.pow_right m).eq.symm
  have vadd (x y : ZMod 8) : z ^ (x + y).val = z ^ x.val * z ^ y.val := by
    rw [ZMod.val_add, ← red, pow_add]
  have key (x y : ZMod 8) : z ^ x.val * j = j * z ^ (-x).val := by
    rw [zpj, red, red (-x).val]
    congr 2
    have : ∀ x : ZMod 8, 7 * x.val % 8 = (-x).val % 8 := by decide
    rw [this]
  let f : QuaternionGroup 4 → ℍ[ℝ]ˣ := fun g =>
    match g with
    | a i => z ^ (show ZMod 8 from i).val
    | xa i => j * z ^ (show ZMod 8 from i).val
  have sub (x y : ZMod 8) : j * z ^ (y - x).val = j * z ^ (-x).val * z ^ y.val := by
    rw [mul_assoc, ← vadd, neg_add_eq_sub]
  have hm : ∀ g h : QuaternionGroup 4, f (g * h) = f g * f h := by
    rintro (x | x) (y | y)
    · exact vadd x y
    · change j * z ^ (show ZMod 8 from y - x).val =
        z ^ (show ZMod 8 from x).val * (j * z ^ (show ZMod 8 from y).val)
      rw [← mul_assoc, key x 0]
      exact sub x y
    · change j * z ^ (show ZMod 8 from x + y).val =
        j * z ^ (show ZMod 8 from x).val * z ^ (show ZMod 8 from y).val
      rw [mul_assoc, ← vadd]
    · change z ^ (show ZMod 8 from 4 + y - x).val =
        j * z ^ (show ZMod 8 from x).val * (j * z ^ (show ZMod 8 from y).val)
      rw [mul_assoc, ← mul_assoc (z ^ _) j, key x 0, mul_assoc, ← mul_assoc j j, ← sq, j2, ← z4]
      have four : z ^ 4 = z ^ (4 : ZMod 8).val := rfl
      rw [four, ← vadd, ← vadd]
      congr 2
      change (4 : ZMod 8) + y - x = 4 + (-x + y)
      ring
  let φ := MonoidHom.mk' f hm
  have inj : Function.Injective φ := by
    rw [injective_iff_map_eq_one]
    rintro (x | x) h
    · have h' : z ^ (show ZMod 8 from x).val = 1 := h
      have d : 8 ∣ (show ZMod 8 from x).val := by
        have := orderOf_dvd_of_pow_eq_one h'
        rwa [oz] at this
      have : ∀ x : ZMod 8, 8 ∣ x.val → x = 0 := by decide
      rw [this x d]
      rfl
    · exfalso
      have e : j * z ^ (show ZMod 8 from x).val = 1 := h
      have c : Commute j z := by
        have : j = (z ^ (show ZMod 8 from x).val)⁻¹ := eq_inv_of_mul_eq_one_left e
        rw [this]
        exact (Commute.refl z).pow_left _ |>.inv_left
      have : z * j = j * z := c.eq.symm
      rw [zj] at this
      have h76 : z ^ 6 = 1 := by
        have := mul_left_cancel this
        rw [pow_succ] at this
        exact mul_right_cancel (this.trans (one_mul z).symm)
      have := Nat.le_of_dvd (by norm_num) (orderOf_dvd_of_pow_eq_one h76)
      omega
  refine ⟨φ, inj, ?_, fun _ => rfl, fun _ => rfl⟩
  have zm : z ∈ Subgroup.closure ({z, j} : Set ℍ[ℝ]ˣ) := subset_closure (Set.mem_insert _ _)
  have jm : j ∈ Subgroup.closure ({z, j} : Set ℍ[ℝ]ˣ) :=
    subset_closure (Set.mem_insert_of_mem _ rfl)
  apply le_antisymm
  · rintro _ ⟨g | g, rfl⟩
    · exact pow_mem zm _
    · exact mul_mem jm (pow_mem zm _)
  · rw [Subgroup.closure_le]
    rintro u (rfl | rfl)
    · refine ⟨a (1 : ZMod 8), ?_⟩
      change u ^ (1 : ZMod 8).val = u
      exact pow_one u
    · refine ⟨xa (0 : ZMod 8), ?_⟩
      change u * z ^ (0 : ZMod 8).val = u
      rw [ZMod.val_zero, pow_zero, mul_one]

/-- `x.grp.pgroups.unique-subgroup-of-order-p.16.solution` -/
theorem unique_subgroup_16 :
    -- (a), for every field
    PartA.{u} ∧
    -- (b): the group `Q₁₆` inside the quaternions
    (∃ z j : ℍ[ℝ]ˣ, (z : ℍ[ℝ]) = ⟨√2 / 2, √2 / 2, 0, 0⟩ ∧ (j : ℍ[ℝ]) = ⟨0, 0, 1, 0⟩ ∧
      let Q : Subgroup ℍ[ℝ]ˣ := Subgroup.closure {z, j}
      Nat.card Q = 16 ∧ Nonempty (QuaternionGroup 4 ≃* Q) ∧
      Nat.card {q : Q // q ^ 4 = 1} = 12 ∧ Nat.card {q : Q // q ^ 2 = 1} = 2 ∧
      (∀ q : ℍ[ℝ]ˣ, (q ∈ Q ∧ q ^ 4 = 1) ↔
        q = 1 ∨ q = -1 ∨ q = z ^ 2 ∨ q = z ^ 6 ∨ ∃ k : Fin 8, q = z ^ (k : ℕ) * j) ∧
      (z : ℍ[ℝ]) ^ 2 = ⟨0, 1, 0, 0⟩ ∧ (z : ℍ[ℝ]) ^ 6 = -⟨0, 1, 0, 0⟩ ∧
      (∀ k : Fin 8, (z ^ (k : ℕ) * j) ^ 2 = -1) ∧
      Function.Injective (fun k : Fin 8 => z ^ (k : ℕ) * j) ∧
      (∀ q : Q, orderOf q = 2 ↔ (q : ℍ[ℝ]ˣ) = -1) ∧
      ¬ ∀ a b : Q, a * b = b * a) ∧
    -- the root bound fails over the quaternions
    (∀ q : ℍ[ℝ], q ^ 2 = 1 ↔ q = 1 ∨ q = -1) ∧
    (∀ q : ℍ[ℝ], q ^ 4 = 1 → q ≠ 1 → q ≠ -1 → q ^ 2 = -1) ∧
    (∀ b c d : ℝ, b ^ 2 + c ^ 2 + d ^ 2 = 1 → (⟨0, b, c, d⟩ : ℍ[ℝ]) ^ 2 = -1) ∧
    {q : ℍ[ℝ] | q ^ 2 = -1}.Infinite ∧
    -- non-trivial finite 2-subgroups of the non-zero quaternions
    (∀ (K : Subgroup ℍ[ℝ]ˣ) [Finite K] (m : ℕ), 1 ≤ m → Nat.card K = 2 ^ m →
      Nat.card {g : K // orderOf g = 2} = 1 ∧ ∃! P : Subgroup K, Nat.card P = 2) := by
  have neg_ne : (-1 : ℍ[ℝ]ˣ) ≠ 1 := by
    intro h
    have := congrArg (fun u : ℍ[ℝ]ˣ => (u : ℍ[ℝ]).re) h
    norm_num at this
  have usq (u : ℍ[ℝ]ˣ) : u ^ 2 = 1 ↔ u = 1 ∨ u = -1 := by
    rw [Units.ext_iff, Units.val_pow_eq_pow_val, Units.val_one, sq_one_iff, Units.ext_iff,
      Units.ext_iff, Units.val_neg, Units.val_one]
  have inv2 (K : Subgroup ℍ[ℝ]ˣ) (g : K) : orderOf g = 2 ↔ (g : ℍ[ℝ]ˣ) = -1 := by
    rw [← Subgroup.orderOf_coe]
    constructor
    · intro h
      have h2 : (g : ℍ[ℝ]ˣ) ^ 2 = 1 := by rw [← h]; exact pow_orderOf_eq_one _
      rcases (usq _).1 h2 with e | e
      · rw [e, orderOf_one] at h; omega
      · exact e
    · intro h
      rw [h]
      exact orderOf_eq_prime neg_one_sq neg_ne
  refine ⟨partA, ?_, sq_one_iff, ?_, sq_neg_one, infinitely_many, ?_⟩
  · obtain ⟨z, j, hz, hj⟩ := units_data
    obtain ⟨φ, inj, rg, fa, fx⟩ := model z j hz hj
    refine ⟨z, j, hz, hj, ?_⟩
    intro Q
    let e : QuaternionGroup 4 ≃* Q := (MonoidHom.ofInjective inj).trans (MulEquiv.subgroupCongr rg)
    have ev (g : QuaternionGroup 4) : (e g : ℍ[ℝ]ˣ) = φ g := rfl
    have cQ : Nat.card Q = 16 := by
      rw [← Nat.card_congr e.toEquiv, Nat.card_eq_fintype_card, QuaternionGroup.card]
    have count (n c : ℕ) (h : Nat.card {g : QuaternionGroup 4 // g ^ n = 1} = c) :
        Nat.card {q : Q // q ^ n = 1} = c := by
      rw [← h]
      refine (Nat.card_congr (e.toEquiv.subtypeEquiv fun g => ?_)).symm
      change g ^ n = 1 ↔ (e g) ^ n = 1
      rw [← map_pow, map_eq_one_iff e e.injective]
    have nab : ¬ ∀ a b : Q, a * b = b * a := by
      intro h
      have n : ¬ ∀ a b : QuaternionGroup 4, a * b = b * a := by decide
      exact n fun a b => e.injective (by rw [map_mul, map_mul, h])
    have xpow (k : ℕ) : z ^ k * j = φ (xa ((7 * k : ℕ) : ZMod 8)) := by
      have oz : z ^ 8 = 1 := by
        refine Units.ext ?_
        rw [Units.val_pow_eq_pow_val, hz, Units.val_one, show (8 : ℕ) = 4 * 2 from rfl, pow_mul,
          zeta_four, neg_one_sq]
      have zj : SemiconjBy j (z ^ 7) z := Units.ext (by
        rw [Units.val_mul, Units.val_mul, Units.val_pow_eq_pow_val, hz, hj, zeta_jj])
      rw [fx, ZMod.val_natCast, ← pow_eq_pow_mod _ oz, pow_mul]
      exact (zj.pow_right k).eq.symm
    have vals : φ 1 = 1 ∧ φ (a (4 : ZMod 8)) = -1 ∧ φ (a (2 : ZMod 8)) = z ^ 2 ∧
        φ (a (6 : ZMod 8)) = z ^ 6 := by
      refine ⟨map_one _, ?_, by rw [fa]; rfl, by rw [fa]; rfl⟩
      rw [fa]
      refine Units.ext ?_
      change ((z ^ 4 : ℍ[ℝ]ˣ) : ℍ[ℝ]) = _
      rw [Units.val_pow_eq_pow_val, hz, zeta_four, Units.val_neg, Units.val_one]
    have sqx (k : ℕ) : (z ^ k * j) ^ 2 = -1 := by
      have h : ∀ i : ZMod 8, (xa i : QuaternionGroup 4) ^ 2 = a (4 : ZMod 8) := by decide
      rw [xpow, ← map_pow, h, vals.2.1]
    refine ⟨cQ, ⟨e⟩, count 4 12 ?_, count 2 2 ?_, fun q => ?_, ?_, ?_, fun k => sqx k, ?_,
      inv2 Q, nab⟩
    · rw [Nat.card_eq_fintype_card]; decide
    · rw [Nat.card_eq_fintype_card]; decide
    · have four : ∀ g : QuaternionGroup 4, g ^ 4 = 1 ↔
          g = 1 ∨ g = a (4 : ZMod 8) ∨ g = a (2 : ZMod 8) ∨ g = a (6 : ZMod 8) ∨
          ∃ k : Fin 8, g = xa ((7 * (k : ℕ) : ℕ) : ZMod 8) := by decide
      constructor
      · rintro ⟨hq, h4⟩
        rw [show Q = φ.range from rg.symm] at hq
        obtain ⟨g, rfl⟩ := hq
        rw [← map_pow, map_eq_one_iff φ inj, four] at h4
        rcases h4 with h | h | h | h | ⟨k, h⟩
        · exact Or.inl (h ▸ vals.1)
        · exact Or.inr (Or.inl (h ▸ vals.2.1))
        · exact Or.inr (Or.inr (Or.inl (h ▸ vals.2.2.1)))
        · exact Or.inr (Or.inr (Or.inr (Or.inl (h ▸ vals.2.2.2))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨k, by rw [h, xpow]⟩)))
      · intro h
        have mem (g : QuaternionGroup 4) (hg : g ^ 4 = 1) (hq : q = φ g) : q ∈ Q ∧ q ^ 4 = 1 := by
          subst hq
          refine ⟨?_, by rw [← map_pow, hg, map_one]⟩
          rw [show Q = φ.range from rg.symm]
          exact ⟨g, rfl⟩
        rcases h with h | h | h | h | ⟨k, h⟩
        · exact mem 1 (one_pow 4) (h.trans vals.1.symm)
        · exact mem _ ((four _).2 (Or.inr (Or.inl rfl))) (h.trans vals.2.1.symm)
        · exact mem _ ((four _).2 (Or.inr (Or.inr (Or.inl rfl)))) (h.trans vals.2.2.1.symm)
        · exact mem _ ((four _).2 (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
            (h.trans vals.2.2.2.symm)
        · exact mem _ ((four _).2 (Or.inr (Or.inr (Or.inr (Or.inr ⟨k, rfl⟩)))))
            (h.trans (xpow k))
    · rw [hz, zeta_sq]
    · rw [hz, show (6 : ℕ) = 4 + 2 from rfl, pow_add, zeta_four, zeta_sq, neg_one_mul]
    · intro k l h
      simp only [xpow] at h
      have h' := QuaternionGroup.xa.inj (inj h)
      have : ∀ k l : Fin 8, ((7 * (k : ℕ) : ℕ) : ZMod 8) = ((7 * (l : ℕ) : ℕ) : ZMod 8) → k = l := by
        decide
      exact this k l h'
  · intro q h4 h1 hm
    have : (q ^ 2) ^ 2 = 1 := by rw [← pow_mul]; exact h4
    rcases (sq_one_iff _).1 this with h | h
    · rcases (sq_one_iff _).1 h with h | h
      exacts [absurd h h1, absurd h hm]
    · exact h
  · intro K _ m hm hK
    have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    obtain ⟨g, hg⟩ := exists_prime_orderOf_dvd_card' (G := K) 2
      (hK ▸ dvd_pow_self 2 (by omega))
    have uniq (h : K) (o : orderOf h = 2) : h = g :=
      Subtype.ext (((inv2 K h).1 o).trans ((inv2 K g).1 hg).symm)
    refine ⟨Nat.card_eq_one_iff_unique.2 ⟨⟨fun a b => Subtype.ext ((uniq a a.2).trans
      (uniq b b.2).symm)⟩, ⟨⟨g, hg⟩⟩⟩, Subgroup.zpowers g, (Nat.card_zpowers g).trans hg, ?_⟩
    intro P hP
    obtain ⟨x, hx⟩ := exists_prime_orderOf_dvd_card' (G := P) 2 (hP ▸ dvd_rfl)
    have xg : (x : K) = g := uniq _ (by rw [Subgroup.orderOf_coe, hx])
    have le : Subgroup.zpowers g ≤ P := Subgroup.zpowers_le.2 (xg ▸ x.2)
    have : Finite P := Nat.finite_of_card_ne_zero (by omega)
    exact (Subgroup.eq_of_le_of_card_ge le (by rw [hP, Nat.card_zpowers, hg])).symm

end Quat

/-! ### `grp.nilpotent.false-jacobi-without-conjugates.witness` -/

section Jacobi

open Equiv Subgroup
open scoped commutatorElement
open Arche.Lessons.Sol.L6.B11

set_option maxRecDepth 4000

/-- The product with the inverses kept and the conjugations dropped. -/
def jacInv {G : Type*} [Group G] (x y z : G) : G :=
  cm (cm x y⁻¹) z * cm (cm y z⁻¹) x * cm (cm z x⁻¹) y

lemma second_le_fourth (G : Type*) [Group G] :
    Subgroup.derivedSeries G 2 ≤ (⊤ : Subgroup G).lowerCentralSeries 3 := by
  set N := (⊤ : Subgroup G).lowerCentralSeries 3 with hN
  have key : ⁅⁅(⊤ : Subgroup G), (⊤ : Subgroup G)⁆, ⁅(⊤ : Subgroup G), (⊤ : Subgroup G)⁆⁆ ≤ N := by
    have : N.Normal := by rw [hN]; infer_instance
    let f := QuotientGroup.mk' N
    have top : (⊤ : Subgroup G).map f = ⊤ :=
      map_top_of_surjective f (QuotientGroup.mk'_surjective N)
    have bot : ⁅⁅⁅(⊤ : Subgroup (G ⧸ N)), (⊤ : Subgroup (G ⧸ N))⁆, (⊤ : Subgroup (G ⧸ N))⁆, (⊤ : Subgroup (G ⧸ N))⁆ = ⊥ := by
      have h : ⁅⁅⁅(⊤ : Subgroup G), (⊤ : Subgroup G)⁆, (⊤ : Subgroup G)⁆, (⊤ : Subgroup G)⁆ = N := by
        rw [hN]
        rfl
      have := congrArg (map f) h
      rw [map_commutator, map_commutator, map_commutator, top, QuotientGroup.map_mk'_self] at this
      exact this
    have three : ⁅⁅(⊤ : Subgroup (G ⧸ N)), (⊤ : Subgroup (G ⧸ N))⁆, ⁅(⊤ : Subgroup (G ⧸ N)), (⊤ : Subgroup (G ⧸ N))⁆⁆ = ⊥ := by
      refine commutator_commutator_eq_bot_of_rotate (H₁ := (⊤ : Subgroup (G ⧸ N))) (H₂ := (⊤ : Subgroup (G ⧸ N)))
        (H₃ := ⁅(⊤ : Subgroup (G ⧸ N)), (⊤ : Subgroup (G ⧸ N))⁆) ?_ ?_
      · rw [commutator_comm (⊤ : Subgroup (G ⧸ N)) ⁅(⊤ : Subgroup (G ⧸ N)), (⊤ : Subgroup (G ⧸ N))⁆]
        exact bot
      · exact bot
    have : (⁅⁅(⊤ : Subgroup G), (⊤ : Subgroup G)⁆, ⁅(⊤ : Subgroup G), (⊤ : Subgroup G)⁆⁆).map f = ⊥ := by
      rw [map_commutator, map_commutator, top]
      exact three
    rw [Subgroup.map_eq_bot_iff, QuotientGroup.ker_mk'] at this
    exact this
  exact key

lemma mem_second (G : Type*) [Group G] (x y z : G) : jac x y z ∈ Subgroup.derivedSeries G 2 := by
  let N := Subgroup.derivedSeries G 2
  let f := QuotientGroup.mk' N
  have d : (Subgroup.derivedSeries G 1).map f = Subgroup.derivedSeries (G ⧸ N) 1 :=
    Subgroup.map_derivedSeries_eq (QuotientGroup.mk'_surjective N) 1
  have mab : Meta (G ⧸ N) := by
    have h : Subgroup.derivedSeries (G ⧸ N) 2 = ⊥ := by
      rw [← Subgroup.map_derivedSeries_eq (QuotientGroup.mk'_surjective N) 2, Subgroup.map_eq_bot_iff,
        QuotientGroup.ker_mk']
    rw [Subgroup.derivedSeries_succ, Subgroup.derivedSeries_one, commutator_eq_bot_iff_le_centralizer] at h
    intro a ha b hb
    exact (mem_centralizer_iff.1 (h hb) a ha)
  have := jac_of_meta mab (f x) (f y) (f z)
  have e : f (jac x y z) = jac (f x) (f y) (f z) := by
    simp [jac, cm]
  rw [← e] at this
  exact (QuotientGroup.eq_one_iff _).1 this

lemma factor_mem (G : Type*) [Group G] (x y z : G) :
    cj (cm (cm x y⁻¹) z) y * cm (cm x y) z ∈ Subgroup.derivedSeries G 2 := by
  let N := Subgroup.derivedSeries G 2
  let f := QuotientGroup.mk' N
  have mab : Meta (G ⧸ N) := by
    have h : Subgroup.derivedSeries (G ⧸ N) 2 = ⊥ := by
      rw [← Subgroup.map_derivedSeries_eq (QuotientGroup.mk'_surjective N) 2, Subgroup.map_eq_bot_iff,
        QuotientGroup.ker_mk']
    rw [Subgroup.derivedSeries_succ, Subgroup.derivedSeries_one, commutator_eq_bot_iff_le_centralizer] at h
    intro a ha b hb
    exact (mem_centralizer_iff.1 (h hb) a ha)
  have general : ∀ {H : Type _} [Group H], Meta H → ∀ x y z : H,
      cj (cm (cm x y⁻¹) z) y * cm (cm x y) z = 1 := by
    intro H _ m x y z
    have mem (u v : H) : cm u v ∈ _root_.commutator H := by
      have : cm u v = ⁅u⁻¹, v⁻¹⁆ := by
        rw [commutatorElement_def, inv_inv, inv_inv]; rfl
      rw [this, _root_.commutator_def]
      exact commutator_mem_commutator (mem_top _) (mem_top _)
    set c := cm x y with hc
    have c' : c ∈ _root_.commutator H := mem x y
    have e1 : cj (cm (cm x y⁻¹) z) y = cm c⁻¹ (cj z y) := by
      rw [hc]; simp only [cm, cj]; group
    have e2 : cm c⁻¹ (cj z y) = cm c⁻¹ (cm z y) * cj (cm c⁻¹ z) (cm z y) := by
      simp only [cm, cj]; group
    have e3 : cm c⁻¹ (cm z y) = 1 := by
      have := m _ (inv_mem c') _ (mem z y)
      unfold cm at this ⊢
      rw [mul_assoc, this]; group
    have e4 : cj (cm c⁻¹ z) (cm z y) = cm c⁻¹ z := by
      have h : cm c⁻¹ z ∈ _root_.commutator H := mem _ _
      unfold cj
      rw [mul_assoc, m _ h _ (mem z y), inv_mul_cancel_left]
    have e5 : cm c⁻¹ z * cm c z = 1 := by
      have h := m _ (inv_mem c') _ (mem c z)
      have e : cm c⁻¹ z = c * (cm c z)⁻¹ * c⁻¹ := by simp only [cm]; group
      have hc2 : c * (cm c z)⁻¹ = (cm c z)⁻¹ * c :=
        m _ c' _ (inv_mem (mem c z))
      rw [e, hc2, mul_inv_cancel_right, inv_mul_cancel]
    rw [e1, e2, e3, one_mul, e4, e5]
  have := general mab (f x) (f y) (f z)
  have e : f (cj (cm (cm x y⁻¹) z) y * cm (cm x y) z) =
      cj (cm (cm (f x) (f y)⁻¹) (f z)) (f y) * cm (cm (f x) (f y)) (f z) := by
    simp [cj, cm]
  rw [← e] at this
  exact (QuotientGroup.eq_one_iff _).1 this

abbrev S4 := Perm (Fin 4)

def klein : Finset S4 := {1, swap 0 1 * swap 2 3, swap 0 2 * swap 1 3, swap 0 3 * swap 1 2}

lemma s4_terms :
    (∀ g : S4, g ∈ (⊤ : Subgroup S4).lowerCentralSeries 3 ↔ g ∈ alternatingGroup (Fin 4)) ∧
    (∀ g : S4, g ∈ Subgroup.derivedSeries S4 2 ↔ g ∈ klein) := by
  have even : ∀ u v : S4, ⁅u, v⁆ ∈ alternatingGroup (Fin 4) := by
    intro u v
    rw [Perm.mem_alternatingGroup]
    rw [map_commutatorElement]
    exact commutatorElement_eq_one_iff_commute.2 (Commute.all _ _)
  have one : Subgroup.derivedSeries S4 1 ≤ alternatingGroup (Fin 4) := by
    rw [Subgroup.derivedSeries_one, _root_.commutator_def, commutator_le]
    intro a _ b _
    exact even a b
  have onto : ∀ a : S4, Perm.sign a = 1 → ∃ c : S4, Perm.sign c = 1 ∧ ∃ t : S4, ⁅c, t⁆ = a := by
    decide +kernel
  have lcs (n : ℕ) : alternatingGroup (Fin 4) ≤ (⊤ : Subgroup S4).lowerCentralSeries n := by
    induction n with
    | zero => exact le_top
    | succ n ih =>
      intro g hg
      obtain ⟨c, hc, t, rfl⟩ := onto g (Perm.mem_alternatingGroup.1 hg)
      exact commutator_mem_commutator (ih (Perm.mem_alternatingGroup.2 hc)) (mem_top t)
  refine ⟨fun g => ⟨fun h => ?_, fun h => lcs 3 h⟩, fun g => ⟨fun h => ?_, fun h => ?_⟩⟩
  · have : (⊤ : Subgroup S4).lowerCentralSeries 3 ≤ (⊤ : Subgroup S4).lowerCentralSeries 1 :=
      Subgroup.lowerCentralSeries_antitone _ (by omega)
    have l1 : (⊤ : Subgroup S4).lowerCentralSeries 1 ≤ alternatingGroup (Fin 4) := by
      change ⁅(⊤ : Subgroup S4), ⊤⁆ ≤ _
      rw [commutator_le]
      intro a _ b _
      exact even a b
    exact l1 (this h)
  · have vk : ∀ a b : S4, Perm.sign a = 1 → Perm.sign b = 1 → ⁅a, b⁆ ∈ klein := by
      decide +kernel
    let K : Subgroup S4 :=
      { carrier := klein
        one_mem' := by decide
        mul_mem' := fun {a b} ha hb => by
          have : ∀ a ∈ klein, ∀ b ∈ klein, a * b ∈ klein := by decide +kernel
          exact this a ha b hb
        inv_mem' := fun {a} ha => by
          have : ∀ a ∈ klein, a⁻¹ ∈ klein := by decide +kernel
          exact this a ha }
    have : Subgroup.derivedSeries S4 2 ≤ K := by
      rw [Subgroup.derivedSeries_succ, commutator_le]
      intro a ha b hb
      exact vk a b (Perm.mem_alternatingGroup.1 (one ha)) (Perm.mem_alternatingGroup.1 (one hb))
    exact this h
  · have com : ∀ a : S4, Perm.sign a = 1 → a ∈ Subgroup.derivedSeries S4 1 := by
      intro a ha
      obtain ⟨c, -, t, rfl⟩ := onto a ha
      rw [Subgroup.derivedSeries_one, _root_.commutator_def]
      exact commutator_mem_commutator (mem_top _) (mem_top _)
    have w : ∀ v ∈ klein, ∃ a : S4, Perm.sign a = 1 ∧ ∃ b : S4, Perm.sign b = 1 ∧ ⁅a, b⁆ = v := by
      decide +kernel
    obtain ⟨a, ha, b, hb, rfl⟩ := w g h
    rw [Subgroup.derivedSeries_succ]
    exact commutator_mem_commutator (com a ha) (com b hb)

/-- grp.nilpotent.false-jacobi-without-conjugates.witness -/
theorem jacobi_without_conjugates :(
    (let x : Perm (Fin 4) := c[0, 1, 2, 3]
     let z : Perm (Fin 4) := swap 0 3
     cm (cm x x) z = 1 ∧ cm (cm x z) x = c[0, 3, 1] ∧ cm (cm z x) x = c[0, 2, 1] ∧
     (c[0, 3, 1] : Perm (Fin 4)) * c[0, 2, 1] = swap 0 2 * swap 1 3 ∧
     jac x x z = swap 0 2 * swap 1 3 ∧ jac x x z ≠ 1) ∧
    jac (swap 0 1 : Perm (Fin 4)) (swap 0 2) (swap 0 3) ≠ 1 ∧
    Nat.card (Perm (Fin 4)) = 24 ∧
    (∀ (G : Type*) [Group G] [Finite G], Nat.card G < 24 → ∀ x y z : G, jac x y z = 1) ∧
    (let x : Perm (Fin 3) := swap 0 2
     let z : Perm (Fin 3) := c[0, 2, 1]
     cm x x = 1 ∧ cm x z = c[0, 1, 2] ∧ cm (cm x z) x = c[0, 1, 2] ∧ cm z x = c[0, 2, 1] ∧
     cm (cm z x) x = c[0, 2, 1] ∧ jacConj x x z = c[0, 2, 1] ∧ jacConj x x z ≠ 1) ∧
    Nat.card (Perm (Fin 3)) = 6 ∧
    (∀ (G : Type*) [Group G] [Finite G], Nat.card G < 6 → ∀ x y z : G, jacConj x y z = 1) ∧
    ¬ ∀ (G : Type) [Group G] (x y z : G), jac x y z = 1) ∧
    -- the witnesses also fail the identity when only the conjugations are dropped
    jacInv (c[0, 1, 2, 3] : Perm (Fin 4)) c[0, 1, 2, 3] (swap 0 3) ≠ 1 ∧
    jacInv (swap 0 1 : Perm (Fin 4)) (swap 0 2) (swap 0 3) ≠ 1 ∧
    -- where the argument fails
    (∀ (G : Type*) [Group G] (x y z : G),
      cj (cm (cm x y⁻¹) z) y * cm (cm x y) z ∈ Subgroup.derivedSeries G 2 ⊓
        (⊤ : Subgroup G).lowerCentralSeries 3 ∧
      jac x y z ∈ (⊤ : Subgroup G).lowerCentralSeries 3 ⊓ Subgroup.derivedSeries G 2) ∧
    (∀ g : Perm (Fin 4),
      (g ∈ (⊤ : Subgroup (Perm (Fin 4))).lowerCentralSeries 3 ↔ g ∈ alternatingGroup (Fin 4)) ∧
      (g ∈ Subgroup.derivedSeries (Perm (Fin 4)) 2 ↔
        g = 1 ∨ g = swap 0 1 * swap 2 3 ∨ g = swap 0 2 * swap 1 3 ∨ g = swap 0 3 * swap 1 2) ∧
      (g ∈ (⊤ : Subgroup (Perm (Fin 4))).lowerCentralSeries 3 ⊓ Subgroup.derivedSeries (Perm (Fin 4)) 2 ↔
        g ∈ Subgroup.derivedSeries (Perm (Fin 4)) 2)) ∧
    jac (c[0, 1, 2, 3] : Perm (Fin 4)) c[0, 1, 2, 3] (swap 0 3) ∈
      Subgroup.derivedSeries (Perm (Fin 4)) 2 := by
  refine ⟨Arche.Lessons.Sol.L6.B11.jacobi_without_conjugates, by decide, by decide,
    fun G _ x y z => ?_, fun g => ?_, mem_second _ _ _ _⟩
  · exact ⟨⟨factor_mem G x y z, second_le_fourth G (factor_mem G x y z)⟩,
      second_le_fourth G (mem_second G x y z), mem_second G x y z⟩
  · have t := s4_terms
    refine ⟨t.1 g, ?_, ⟨fun h => h.2, fun h => ⟨second_le_fourth _ h, h⟩⟩⟩
    rw [t.2]
    simp [klein]

end Jacobi

end Arche.Lessons.Sol.L6.B90
