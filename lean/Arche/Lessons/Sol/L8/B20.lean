import Mathlib
import Arche.Lessons.Astra.ZooDihedralSubgroupsAndCentre1.Normal
import Arche.Lessons.Astra.ZooDihedralSubgroupsAndCentre2.Count

/-!
Certificates for worked solutions of exercises on the subgroups and the centre of `D_n`.
-/

namespace Arche.Lessons.Sol.L8.B20

open DihedralGroup Subgroup
open Arche.Lessons.Astra.ZooDihedralSubgroupsAndCentre1.Subgroups
open Arche.Lessons.Astra.ZooDihedralSubgroupsAndCentre1

/-- x.grp.zoo.dihedral-subgroups-and-centre.06.solution (the named subgroup for `n = 4`) -/
lemma four_subgroup :
    (H 4 2 0 : Set (DihedralGroup 4)) = {1, r 2, sr 0, sr 2} ∧
    (H 4 2 0).Normal ∧ (H 4 2 0).index = 2 := by
  have h2 : 2 ∣ 4 := by decide
  refine ⟨?_, normal_of_index_eq_two (Normal.sizes h2 0).2, (Normal.sizes h2 0).2⟩
  ext g
  cases g with
  | r i =>
    rw [SetLike.mem_coe, r_mem_H h2]
    have key : ∀ j : ZMod 4, ZMod.castHom (show 2 ∣ 4 by decide) (ZMod 2) j = 0 ↔
        (r j : DihedralGroup 4) ∈ ({1, r 2, sr 0, sr 2} : Set (DihedralGroup 4)) := by
      intro j
      obtain ⟨v, hv, rfl⟩ : ∃ v : ℕ, v < 4 ∧ (v : ZMod 4) = j :=
        ⟨j.val, j.val_lt, ZMod.natCast_zmod_val j⟩
      rw [map_natCast]
      interval_cases v <;> simp [one_def, -r_zero] <;> decide
    exact key i
  | sr i =>
    rw [SetLike.mem_coe, sr_mem_H h2, map_zero]
    have key : ∀ j : ZMod 4, ZMod.castHom (show 2 ∣ 4 by decide) (ZMod 2) j = 0 ↔
        (sr j : DihedralGroup 4) ∈ ({1, r 2, sr 0, sr 2} : Set (DihedralGroup 4)) := by
      intro j
      obtain ⟨v, hv, rfl⟩ : ∃ v : ℕ, v < 4 ∧ (v : ZMod 4) = j :=
        ⟨j.val, j.val_lt, ZMod.natCast_zmod_val j⟩
      rw [map_natCast]
      interval_cases v <;> simp [one_def, -r_zero] <;> decide
    exact key i

/-- x.grp.zoo.dihedral-subgroups-and-centre.06.solution -/
theorem normal_klein_four (n : ℕ) [NeZero n] :
    (∃ N : Subgroup (DihedralGroup n), N.Normal ∧
      Nonempty (N ≃* Multiplicative (ZMod 2) × Multiplicative (ZMod 2))) ↔ n = 2 ∨ n = 4 := by
  have hV : Nat.card (Multiplicative (ZMod 2) × Multiplicative (ZMod 2)) = 4 := by
    simp
  have hV2 : ∀ x : Multiplicative (ZMod 2) × Multiplicative (ZMod 2), x * x = 1 := by decide
  have hVc : ¬ IsCyclic (Multiplicative (ZMod 2) × Multiplicative (ZMod 2)) := by
    intro h
    have he : Monoid.exponent (Multiplicative (ZMod 2) × Multiplicative (ZMod 2)) ∣ 2 :=
      Monoid.exponent_dvd_of_forall_pow_eq_one (fun x => by rw [pow_two]; exact hV2 x)
    rw [IsCyclic.exponent_eq_card, hV] at he
    exact absurd (Nat.le_of_dvd two_pos he) (by decide)
  have build : ∀ N : Subgroup (DihedralGroup n), Nat.card N = 4 → (∀ x ∈ N, x * x = 1) →
      Nonempty (N ≃* Multiplicative (ZMod 2) × Multiplicative (ZMod 2)) := by
    intro N hc h2
    have h2' : ∀ x : N, x * x = 1 := fun x => Subtype.ext (h2 x.1 x.2)
    have : IsKleinFour N := by
      refine ⟨hc, ?_⟩
      have hd : Monoid.exponent N ∣ 2 :=
        Monoid.exponent_dvd_of_forall_pow_eq_one (fun x => by rw [pow_two]; exact h2' x)
      rcases (Nat.dvd_prime Nat.prime_two).mp hd with h | h
      · have : Subsingleton N := Monoid.exp_eq_one_iff.mp h
        have := Nat.card_of_subsingleton (1 : N)
        omega
      · exact h
    have : IsKleinFour (Multiplicative (ZMod 2) × Multiplicative (ZMod 2)) := by
      refine ⟨hV, ?_⟩
      have hd : Monoid.exponent (Multiplicative (ZMod 2) × Multiplicative (ZMod 2)) ∣ 2 :=
        Monoid.exponent_dvd_of_forall_pow_eq_one (fun x => by rw [pow_two]; exact hV2 x)
      rcases (Nat.dvd_prime Nat.prime_two).mp hd with h | h
      · have := Monoid.exp_eq_one_iff.mp h
        have := Nat.card_of_subsingleton (1 : Multiplicative (ZMod 2) × Multiplicative (ZMod 2))
        omega
      · exact h
    let e₀ : N ≃ Multiplicative (ZMod 2) × Multiplicative (ZMod 2) :=
      (Finite.equivFinOfCardEq hc).trans (Finite.equivFinOfCardEq hV).symm
    exact ⟨IsKleinFour.mulEquiv (e₀.trans (Equiv.swap (e₀ 1) 1)) (Equiv.swap_apply_left _ _)⟩
  constructor
  · rintro ⟨N, hN, ⟨e⟩⟩
    have hc : Nat.card N = 4 := (Nat.card_congr e.toEquiv).trans hV
    rcases (Normal.generators_iff N).mp hN with ⟨d, _, rfl⟩ | rfl | ⟨h2, h | h⟩
    · have : IsCyclic (R n d) := isCyclic_zpowers _
      exact absurd (isCyclic_of_surjective e e.surjective) hVc
    · rw [Subgroup.card_top, DihedralGroup.nat_card] at hc
      omega
    · subst h
      rw [(Normal.sizes h2 0).1] at hc
      exact Or.inr hc
    · subst h
      rw [(Normal.sizes h2 1).1] at hc
      exact Or.inr hc
  · rintro (rfl | rfl)
    · refine ⟨⊤, inferInstance, build ⊤ ?_ ?_⟩
      · rw [Subgroup.card_top, DihedralGroup.nat_card]
      · have all : ∀ x : DihedralGroup 2, x * x = 1 := by decide
        exact fun x _ => all x
    · have h2 : 2 ∣ 4 := by decide
      refine ⟨H 4 2 0, ?_, build _ (Normal.sizes h2 0).1 ?_⟩
      · exact normal_of_index_eq_two (Normal.sizes h2 0).2
      · rintro (i | i) hi
        · rw [r_mem_H h2] at hi
          have key : ∀ j : ZMod 4,
              ZMod.castHom (show 2 ∣ 4 by decide) (ZMod 2) j = 0 → j + j = 0 := by
            intro j hj
            obtain ⟨v, hv, rfl⟩ : ∃ v : ℕ, v < 4 ∧ (v : ZMod 4) = j :=
              ⟨j.val, j.val_lt, ZMod.natCast_zmod_val j⟩
            rw [map_natCast, ZMod.natCast_eq_zero_iff] at hj
            rw [← Nat.cast_add, ZMod.natCast_eq_zero_iff]
            omega
          rw [r_mul_r, key i hi, r_zero]
        · exact sr_mul_self i

/-- x.grp.zoo.dihedral-subgroups-and-centre.07.solution -/
theorem flawed_count (n : ℕ) [NeZero n] :
    (∀ S : Subgroup (DihedralGroup n), ∃! d : ℕ, d ∣ n ∧ S ⊓ R n 1 = R n d) ∧
    (∀ S : Subgroup (DihedralGroup n), (¬ ∃ k, sr k ∈ S) → ∃ d : ℕ, d ∣ n ∧ S = R n d) ∧
    Nat.card {S : Subgroup (DihedralGroup n) // S ≤ R n 1} = n.divisors.card ∧
    (∀ (S : Subgroup (DihedralGroup n)) (d : ℕ), d ∣ n → S ⊓ R n 1 = R n d →
      ∀ k, sr k ∈ S → S = H n d k) ∧
    (∀ d : ℕ, d ∣ n →
      (∀ k j : ZMod n, sr (k + (d : ZMod n) * j) ∈ H n d k) ∧
      (∀ k l : ZMod n, H n d k = H n d l ↔ (k.cast : ZMod d) = (l.cast : ZMod d)) ∧
      (Set.range (fun k : ZMod n => H n d k)).ncard = d ∧
      (∀ k : ZMod n, {l : ZMod n | H n d l = H n d k}.ncard = n / d)) ∧
    Nat.card (Subgroup (DihedralGroup n)) = n.divisors.card + ∑ d ∈ n.divisors, d ∧
    (n.divisors.card + ∑ d ∈ n.divisors, d = n.divisors.card + n * n.divisors.card ↔ n = 1) ∧
    (n = 6 → n.divisors.card + n * n.divisors.card = 28 ∧
      Nat.card (Subgroup (DihedralGroup n)) = 16) := by
  have count := Arche.Lessons.Astra.ZooDihedralSubgroupsAndCentre2.Count.certificate n
  have total : Nat.card (Subgroup (DihedralGroup n)) = n.divisors.card + ∑ d ∈ n.divisors, d :=
    count.1
  refine ⟨?_, ?_, count.2.1, ?_, ?_, total, ?_, ?_⟩
  · intro S
    obtain ⟨d, hd, h⟩ := rotation_part S
    exact ⟨d, ⟨hd, h⟩, fun e he => R_eq he.1 hd (he.2.symm.trans h)⟩
  · intro S hS
    obtain ⟨d, hd, rfl | ⟨k, _, rfl⟩⟩ := classify S
    · exact ⟨d, hd, rfl⟩
    · exact (hS ⟨_, sr_self n d k⟩).elim
  · intro S d hd h k hk
    have hR : R n d ≤ S := h ▸ inf_le_left
    apply le_antisymm
    · rintro (i | i) hi
      · apply R_le_H
        rw [← h]
        exact ⟨hi, rot i⟩
      · have hsub : r (i - k) ∈ R n d := by
          rw [← h]
          exact ⟨by simpa using S.mul_mem hk hi, rot _⟩
        have eq := (r_mem_R hd _).mp hsub
        rw [map_sub, sub_eq_zero] at eq
        exact (sr_mem_H hd _ _).mpr eq
    · rw [H, closure_le]
      rintro _ (rfl | rfl)
      · exact hR (mem_zpowers _)
      · exact hk
  · intro d hd
    have hn := NeZero.ne n
    have : NeZero d := ⟨(Nat.pos_of_dvd_of_pos hd (NeZero.pos n)).ne'⟩
    have eqv : ∀ k l : ZMod n, H n d k = H n d l ↔ (k.cast : ZMod d) = (l.cast : ZMod d) :=
      fun k l => H_eq hd k l
    refine ⟨?_, eqv, ?_, ?_⟩
    · intro k j
      rw [sr_mem_H hd, map_add, map_mul, map_natCast, ZMod.natCast_self, zero_mul, add_zero]
    · have lift : ∀ x : ZMod d, red hd ((x.val : ℕ) : ZMod n) = x := fun x => by
        rw [map_natCast, ZMod.natCast_zmod_val]
      have E : Set.range (fun k : ZMod n => H n d k) =
          Set.range (fun x : ZMod d => H n d ((x.val : ℕ) : ZMod n)) := by
        ext S
        constructor
        · rintro ⟨k, rfl⟩
          exact ⟨red hd k, (H_eq hd _ _).mpr (lift _)⟩
        · rintro ⟨x, rfl⟩
          exact ⟨_, rfl⟩
      have inj : Function.Injective (fun x : ZMod d => H n d ((x.val : ℕ) : ZMod n)) := by
        intro x y h
        have := (H_eq hd _ _).mp h
        rwa [lift, lift] at this
      rw [E, ← Nat.card_coe_set_eq, Nat.card_range_of_injective inj, Nat.card_zmod]
    · intro k
      have E : {l : ZMod n | H n d l = H n d k} = (fun x => k + x) '' {x | r x ∈ R n d} := by
        ext l
        rw [Set.mem_ofPred_eq, H_eq hd]
        constructor
        · intro h
          refine ⟨l - k, (r_mem_R hd _).mpr (by rw [map_sub, h, sub_self]), by simp⟩
        · rintro ⟨x, hx, rfl⟩
          rw [map_add, (r_mem_R hd _).mp hx, add_zero]
      have E2 : r '' {x : ZMod n | r x ∈ R n d} = (R n d : Set (DihedralGroup n)) := by
        ext g
        constructor
        · rintro ⟨x, hx, rfl⟩; exact hx
        · intro hg
          cases g with
          | r i => exact ⟨i, hg, rfl⟩
          | sr i => exact (no_sr n d i hg).elim
      rw [E, Set.ncard_image_of_injective _ (add_right_injective k),
        ← Set.ncard_image_of_injective _ (fun a b h => r.inj h : Function.Injective (r (n := n))),
        E2, ← Nat.card_coe_set_eq]
      exact card_R hd
  · have hn := NeZero.ne n
    constructor
    · intro h
      have h' : ∑ d ∈ n.divisors, d = ∑ _d ∈ n.divisors, n := by
        rw [Finset.sum_const, smul_eq_mul, mul_comm]
        omega
      have all := (Finset.sum_eq_sum_iff_of_le
        (fun d hd => Nat.divisor_le hd)).mp h'
      exact (all 1 (Nat.one_mem_divisors.mpr hn)).symm
    · rintro rfl
      decide
  · rintro rfl
    refine ⟨by decide, ?_⟩
    rw [total]
    decide

/-- x.grp.zoo.dihedral-subgroups-and-centre.08.solution -/
theorem normal_with_reflection (n : ℕ) (h3 : 3 ≤ n) (ho : Odd n) :
    (∀ N : Subgroup (DihedralGroup n), N.Normal → ∀ k : ZMod n, sr k ∈ N →
      sr (k - 2) ∈ N ∧ r (-2) ∈ N ∧ zpowers (r (2 : ZMod n)) ≤ N ∧
      orderOf (r (2 : ZMod n)) = n ∧ zpowers (r (2 : ZMod n)) = zpowers (r 1) ∧
      zpowers (r 1) ≤ N ∧ sr 0 = sr k * r (-k) ∧ N = ⊤) ∧
    (∀ N : Subgroup (DihedralGroup n), Nat.card N ∣ 2 * n) ∧
    (∃ N : Subgroup (DihedralGroup n), N.Normal ∧ ¬ Nat.card N ∣ n) ∧
    (∃ H : Subgroup (DihedralGroup n), Even (Nat.card H) ∧ H ≠ ⊤ ∧
      (H : Set (DihedralGroup n)) = {1, sr 0}) := by
  have : NeZero n := ⟨by omega⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro N hN k hk
    have h1 : sr (k - 2) ∈ N := by
      have := hN.conj_mem _ hk (r 1)
      rwa [(Normal.conjS k).1] at this
    have h2 : r (-2) ∈ N := by
      have := N.mul_mem hk h1
      rwa [sr_mul_sr, show k - 2 - k = -2 by ring] at this
    have h3' : zpowers (r (2 : ZMod n)) ≤ N := by
      rw [zpowers_le]
      have := N.inv_mem h2
      rwa [inv_r, neg_neg] at this
    have h4 : orderOf (r (2 : ZMod n)) = n := by
      rw [← Nat.cast_ofNat, ← r_one_pow, orderOf_pow, orderOf_r_one,
        show n.gcd 2 = 1 from ho.coprime_two_right, Nat.div_one]
    have h5 : zpowers (r (2 : ZMod n)) = zpowers (r 1) := by
      refine Subgroup.eq_of_le_of_card_ge ?_ ?_
      · rw [zpowers_le, ← one_add_one_eq_two, ← r_mul_r]
        exact mul_mem (mem_zpowers _) (mem_zpowers _)
      · rw [Nat.card_zpowers, Nat.card_zpowers, h4, orderOf_r_one]
    have h6 : zpowers (r (1 : ZMod n)) ≤ N := h5 ▸ h3'
    have h7 : sr 0 = sr k * r (-k) := by rw [sr_mul_r, add_neg_cancel]
    have rot : ∀ i : ZMod n, r i ∈ N := by
      intro i
      obtain ⟨j, rfl⟩ := ZMod.intCast_surjective i
      rw [← r_one_zpow]
      exact h6 (zpow_mem (mem_zpowers _) j)
    refine ⟨h1, h2, h3', h4, h5, h6, h7, ?_⟩
    rw [eq_top_iff]
    rintro (i | i) -
    · exact rot i
    · have := N.mul_mem hk (rot (i - k))
      rwa [sr_mul_r, add_sub_cancel] at this
  · intro N
    rw [← DihedralGroup.nat_card]
    exact card_subgroup_dvd_card N
  · refine ⟨⊤, inferInstance, ?_⟩
    rw [Subgroup.card_top, DihedralGroup.nat_card]
    intro h
    have := Nat.le_of_dvd (by omega) h
    omega
  · have hc : Nat.card (zpowers (sr (0 : ZMod n))) = 2 := by
      rw [Nat.card_zpowers, orderOf_sr]
    refine ⟨zpowers (sr 0), by rw [hc]; exact even_two, ?_, ?_⟩
    · intro h
      rw [h, Subgroup.card_top, DihedralGroup.nat_card] at hc
      omega
    · ext g
      constructor
      · rintro ⟨j, rfl⟩
        rcases Int.even_or_odd' j with ⟨m, rfl | rfl⟩
        · left
          simp only [zpow_mul, zpow_ofNat, pow_two, sr_mul_self, one_zpow]
        · right
          simp only [zpow_add, zpow_mul, zpow_ofNat, pow_two, sr_mul_self, one_zpow, one_mul,
            pow_one, Set.mem_singleton_iff]
      · rintro (rfl | rfl)
        · exact one_mem _
        · exact mem_zpowers _

/-- x.grp.zoo.dihedral-subgroups-and-centre.09.solution -/
theorem commutator_step (n : ℕ) :
    sr (0 : ZMod n) * (r 1)⁻¹ * sr 0 = (sr 0 * r 1 * sr 0)⁻¹ ∧
    sr (0 : ZMod n) * r 1 * sr 0 = (r 1)⁻¹ ∧
    sr (0 : ZMod n) * (r 1)⁻¹ * sr 0 = r 1 ∧
    (∀ k : ℤ, r (1 : ZMod n) ^ k * sr 0 * r 1 ^ (-k) * (sr 0)⁻¹ = r 1 ^ (2 * k)) ∧
    r (1 : ZMod n) ^ 2 ∈ commutator (DihedralGroup n) := by
  have h2 : sr (0 : ZMod n) * r 1 * sr 0 = (r 1)⁻¹ := by
    rw [sr_mul_r, sr_mul_sr, inv_r, zero_sub, zero_add]
  have h3 : sr (0 : ZMod n) * (r 1)⁻¹ * sr 0 = r 1 := by
    rw [inv_r, sr_mul_r, sr_mul_sr, zero_sub, zero_add, neg_neg]
  have h4 : ∀ k : ℤ,
      r (1 : ZMod n) ^ k * sr 0 * r 1 ^ (-k) * (sr 0)⁻¹ = r 1 ^ (2 * k) := by
    intro k
    simp only [r_one_zpow, inv_sr, r_mul_sr, sr_mul_r, sr_mul_sr]
    congr 1
    push_cast
    ring
  refine ⟨?_, h2, h3, h4, ?_⟩
  · rw [h3, h2, inv_inv]
  · have := h4 1
    rw [zpow_one, zpow_neg_one, mul_one] at this
    rw [show r (1 : ZMod n) ^ 2 = r 1 ^ (2 : ℤ) from (zpow_natCast _ 2).symm, ← this,
      commutator_def]
    exact commutator_mem_commutator (mem_top _) (mem_top _)

/-- x.grp.zoo.dihedral-subgroups-and-centre.10.solution -/
theorem odd_order_subgroup (n : ℕ) [NeZero n] (A : Subgroup (DihedralGroup n))
    (ho : Odd (Nat.card A)) : IsCyclic A ∧ A.Normal := by
  obtain ⟨d, hd, rfl | ⟨k, _, rfl⟩⟩ := classify A
  · exact ⟨isCyclic_zpowers _, Normal.classR d⟩
  · rw [card_H hd] at ho
    exact absurd ho (by simp [parity_simps])

/-- x.grp.zoo.dihedral-subgroups-and-centre.11.solution -/
theorem split_centre (m : ℕ) :
    (Odd m →
      Nonempty (DihedralGroup (2 * m) ≃* Multiplicative (ZMod 2) × DihedralGroup m) ∧
      ∃ Z K : Subgroup (DihedralGroup (2 * m)),
        Z = zpowers (r (m : ZMod (2 * m))) ∧ K = closure {r 2, sr 0} ∧
        (Z : Set (DihedralGroup (2 * m))) = {1, r (m : ZMod (2 * m))} ∧
        Z ≤ center (DihedralGroup (2 * m)) ∧ Nat.card K = 2 * m ∧
        Nonempty (K ≃* DihedralGroup m) ∧ Z.Normal ∧ K.Normal ∧ K.index = 2 ∧
        Z ⊓ K = ⊥ ∧ Z ⊔ K = ⊤ ∧ Nonempty (Z ≃* Multiplicative (ZMod 2)) ∧
        (3 ≤ m → center (DihedralGroup (2 * m)) = Z)) ∧
    (Even m → m ≠ 0 →
      r (m : ZMod (2 * m)) ∈ closure {r (2 : ZMod (2 * m)), sr 0} ∧
      (∃ x : DihedralGroup (2 * m), orderOf x = 2 * m) ∧
      (∀ y : Multiplicative (ZMod 2) × DihedralGroup m, orderOf y ≠ 2 * m) ∧
      ¬ Nonempty (DihedralGroup (2 * m) ≃* Multiplicative (ZMod 2) × DihedralGroup m)) := by
  have cast2 : ((2 : ℕ) : ZMod (2 * m)) = 2 := Nat.cast_ofNat
  have hK : H (2 * m) 2 0 = closure {r 2, sr 0} := by rw [H, cast2]
  have h2 : 2 ∣ 2 * m := dvd_mul_right _ _
  constructor
  · intro hm
    have hm0 : m ≠ 0 := by rintro rfl; simp at hm
    have : NeZero (2 * m) := ⟨by omega⟩
    have : NeZero m := ⟨hm0⟩
    have hmm : (m : ZMod (2 * m)) + m = 0 := by
      rw [← Nat.cast_add, ← two_mul, ZMod.natCast_self]
    have hm1 : (m : ZMod (2 * m)) ≠ 0 := by
      rw [Ne, ZMod.natCast_eq_zero_iff]
      intro h
      have := Nat.le_of_dvd (by omega) h
      omega
    have zr : r (m : ZMod (2 * m)) ^ 2 = 1 := by rw [pow_two, r_mul_r, hmm, r_zero]
    have zne : r (m : ZMod (2 * m)) ≠ 1 := fun h => hm1 (r.inj (h.trans one_def))
    have zo : orderOf (r (m : ZMod (2 * m))) = 2 := orderOf_eq_prime zr zne
    let Z := zpowers (r (m : ZMod (2 * m)))
    let K := H (2 * m) 2 0
    have Zc : Nat.card Z = 2 := by rw [Nat.card_zpowers, zo]
    have Zset : (Z : Set (DihedralGroup (2 * m))) = {1, r (m : ZMod (2 * m))} := by
      symm
      refine Set.eq_of_subset_of_ncard_le ?_ ?_ (Set.toFinite _)
      · rintro x (rfl | rfl)
        exacts [one_mem _, mem_zpowers _]
      · rw [← Nat.card_coe_set_eq, Set.ncard_pair zne.symm]
        exact Zc.le
    have Zcen : Z ≤ center (DihedralGroup (2 * m)) := by
      rw [zpowers_le]
      exact (Shared.rot_centre _).mpr (neg_eq_of_add_eq_zero_left hmm)
    have Kc : Nat.card K = 2 * m := (Normal.sizes h2 0).1
    have Kiso : Nonempty (K ≃* DihedralGroup m) := by
      have h := iso h2 (0 : ZMod (2 * m))
      rwa [show 2 * m / 2 = m by omega] at h
    have Zn : Z.Normal := by
      constructor
      intro x hx g
      rwa [mem_center_iff.mp (Zcen hx) g, mul_inv_cancel_right]
    have Kn : K.Normal := normal_of_index_eq_two (Normal.sizes h2 0).2
    have zK : r (m : ZMod (2 * m)) ∉ K := by
      intro h
      rw [r_mem_H h2, map_natCast, ZMod.natCast_eq_zero_iff_even] at h
      exact (Nat.not_even_iff_odd.mpr hm) h
    have disj : Disjoint Z K := by
      rw [Subgroup.disjoint_def]
      intro x hx hxK
      have hx' : x ∈ (Z : Set (DihedralGroup (2 * m))) := hx
      rw [Zset] at hx'
      rcases hx' with rfl | rfl
      · rfl
      · exact (zK hxK).elim
    have comm : ∀ (a : Z) (b : K), Commute (a : DihedralGroup (2 * m)) b :=
      fun a b => (mem_center_iff.mp (Zcen a.2) b).symm
    let f : Z × K →* DihedralGroup (2 * m) := MonoidHom.noncommCoprod Z.subtype K.subtype comm
    have inj : Function.Injective f :=
      (MonoidHom.noncommCoprod_injective _ _ comm).mpr
        ⟨Subtype.val_injective, Subtype.val_injective, by simpa using disj⟩
    have bij : Function.Bijective f := by
      rw [Nat.bijective_iff_injective_and_card]
      exact ⟨inj, by rw [Nat.card_prod, Zc, Kc, DihedralGroup.nat_card]⟩
    let e := MulEquiv.ofBijective f bij
    have Zi : Z ≃* Multiplicative (ZMod 2) :=
      mulEquivOfPrimeCardEq (p := 2) Zc (by simp)
    obtain ⟨k⟩ := Kiso
    refine ⟨⟨e.symm.trans (MulEquiv.prodCongr Zi k)⟩, Z, K, rfl, hK, Zset, Zcen, Kc,
      ⟨k⟩, Zn, Kn, (Normal.sizes h2 0).2, disj.eq_bot, ?_, ⟨Zi⟩, ?_⟩
    swap
    · intro h3
      refine le_antisymm (fun x hx => ?_) Zcen
      have c := (Shared.centre (n := 2 * m)).2.2.2.1 (by omega) x
      rcases c.mp hx with rfl | ⟨_, rfl⟩
      · exact one_mem _
      · rw [show 2 * m / 2 = m by omega]
        exact mem_zpowers _
    rw [eq_top_iff]
    intro x _
    obtain ⟨⟨a, b⟩, rfl⟩ := bij.surjective x
    exact mul_mem (Subgroup.mem_sup_left a.2) (Subgroup.mem_sup_right b.2)
  · intro hm hm0
    have : NeZero (2 * m) := ⟨by omega⟩
    have mem : r (m : ZMod (2 * m)) ∈ closure {r (2 : ZMod (2 * m)), sr 0} := by
      rw [← hK, r_mem_H h2, map_natCast, ZMod.natCast_eq_zero_iff_even]
      exact hm
    have big : orderOf (r (1 : ZMod (2 * m))) = 2 * m := orderOf_r_one
    have small : ∀ y : Multiplicative (ZMod 2) × DihedralGroup m, orderOf y ≠ 2 * m := by
      intro y h
      have key : y ^ m = 1 := by
        obtain ⟨a, b⟩ := y
        have ha : a ^ m = 1 := by
          obtain ⟨t, ht⟩ := hm
          have : ∀ c : Multiplicative (ZMod 2), c * c = 1 := by decide
          rw [ht, pow_add, ← mul_pow, this, one_pow]
        have hb : b ^ m = 1 := by
          apply orderOf_dvd_iff_pow_eq_one.mp
          have h1 : orderOf b ∣ Monoid.exponent (DihedralGroup m) := Monoid.order_dvd_exponent b
          rw [DihedralGroup.exponent] at h1
          exact h1.trans (lcm_dvd dvd_rfl hm.two_dvd)
        exact Prod.ext ha hb
      have := orderOf_dvd_of_pow_eq_one key
      rw [h] at this
      have := Nat.le_of_dvd (by omega) this
      omega
    refine ⟨mem, ⟨_, big⟩, small, ?_⟩
    rintro ⟨e⟩
    exact small (e (r 1)) ((e.orderOf_eq _).trans big)

/-- x.grp.zoo.dihedral-subgroups-and-centre.13.solution -/
theorem rotations_characteristic :
    (∀ n : ℕ, 3 ≤ n →
      (∀ x : DihedralGroup n, x ∉ zpowers (r (1 : ZMod n)) → orderOf x = 2) ∧
      orderOf (r (1 : ZMod n)) = n ∧
      (∀ A : Subgroup (DihedralGroup n), IsCyclic A → Nat.card A = n → A = zpowers (r 1)) ∧
      (zpowers (r (1 : ZMod n))).Characteristic) ∧
    (∃ f : MulAut (DihedralGroup 2), f 1 = 1 ∧ f (sr 1) = sr 1 ∧ f (r 1) = sr 0 ∧
      f (sr 0) = r 1 ∧ (zpowers (r (1 : ZMod 2))).map f.toMonoidHom = zpowers (sr 0) ∧
      zpowers (sr (0 : ZMod 2)) ≠ zpowers (r 1)) ∧
    ¬ (zpowers (r (1 : ZMod 2))).Characteristic ∧
    (∀ x : DihedralGroup 2, x ≠ 1 → orderOf x = 2) ∧
    (∀ x y : DihedralGroup 2, x ≠ 1 → y ≠ 1 → x ≠ y → x * y ≠ 1 ∧ x * y ≠ x ∧ x * y ≠ y) := by
  have part2 : ∃ f : MulAut (DihedralGroup 2), f 1 = 1 ∧ f (sr 1) = sr 1 ∧ f (r 1) = sr 0 ∧
      f (sr 0) = r 1 ∧ (zpowers (r (1 : ZMod 2))).map f.toMonoidHom = zpowers (sr 0) ∧
      zpowers (sr (0 : ZMod 2)) ≠ zpowers (r 1) := by
    let f : MulAut (DihedralGroup 2) := IsKleinFour.mulEquiv (Equiv.swap (r 1) (sr 0))
      (Equiv.swap_apply_of_ne_of_ne (by decide) (by decide))
    have val : ∀ x, f x = Equiv.swap (r (1 : ZMod 2)) (sr 0) x := fun _ => rfl
    have hr : f (r 1) = sr 0 := by rw [val, Equiv.swap_apply_left]
    refine ⟨f, map_one f, ?_, hr, ?_, ?_, ?_⟩
    · rw [val, Equiv.swap_apply_of_ne_of_ne (by decide) (by decide)]
    · rw [val, Equiv.swap_apply_right]
    · rw [MonoidHom.map_zpowers]
      exact congrArg zpowers hr
    · intro h
      have : sr (0 : ZMod 2) ∈ zpowers (r (1 : ZMod 2)) := h ▸ mem_zpowers _
      obtain ⟨j, hj⟩ := this
      simp only [r_one_zpow] at hj
      cases hj
  refine ⟨?_, part2, ?_, ?_, by decide⟩
  · intro n h3
    have : NeZero n := ⟨by omega⟩
    have rot : ∀ i : ZMod n, r i ∈ zpowers (r (1 : ZMod n)) := by
      intro i
      obtain ⟨j, rfl⟩ := ZMod.intCast_surjective i
      rw [← r_one_zpow]
      exact zpow_mem (mem_zpowers _) j
    have out : ∀ x : DihedralGroup n, x ∉ zpowers (r (1 : ZMod n)) → orderOf x = 2 := by
      rintro (i | i) h
      · exact (h (rot i)).elim
      · exact orderOf_sr i
    have gen : ∀ x : DihedralGroup n, orderOf x = n → x ∈ zpowers (r (1 : ZMod n)) := by
      intro x hx
      by_contra h
      have := out x h
      omega
    have cyc : ∀ A : Subgroup (DihedralGroup n), IsCyclic A → Nat.card A = n →
        A = zpowers (r 1) := by
      intro A hA hc
      obtain ⟨g, hg⟩ := A.isCyclic_iff_exists_zpowers_eq.mp hA
      have ho : orderOf g = n := by rw [← Nat.card_zpowers, hg, hc]
      refine Subgroup.eq_of_le_of_card_ge ?_ ?_
      · rw [← hg, zpowers_le]
        exact gen g ho
      · rw [Nat.card_zpowers, orderOf_r_one, hc]
    refine ⟨out, orderOf_r_one, cyc, ?_⟩
    rw [characteristic_iff_map_le]
    intro f
    rw [MonoidHom.map_zpowers, zpowers_le]
    exact gen _ ((f.orderOf_eq _).trans orderOf_r_one)
  · intro h
    obtain ⟨f, -, -, -, -, hm, hne⟩ := part2
    exact hne (hm.symm.trans (characteristic_iff_map_eq.mp h f))
  · intro x hx
    have sq : ∀ y : DihedralGroup 2, y ^ 2 = 1 := by decide
    exact orderOf_eq_prime (sq x) hx

end Arche.Lessons.Sol.L8.B20
