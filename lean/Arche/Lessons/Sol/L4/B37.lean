import Mathlib
import Arche.Lessons.Astra.LinearPslSimple1.Shared
import Arche.Lessons.Astra.LinearPslSimple1.InfiniteFields
import Arche.Lessons.Astra.LinearPslSimple1.Orders
import Arche.Lessons.Astra.LinearPslSimple1.Small
import Arche.Lessons.CertFour.LinIwasawa.SL2Integers
import Arche.Lessons.CertFour.LinIwasawa.Transitivity
import Arche.Lessons.GroupSeries.CyclicCompositionSeries
import Arche.Lessons.GroupSeries.JordanHolder
import Arche.Lessons.Astra.SolvableOrdersAndSymmetricGroups1.Orders

/-!
Worked solutions of exercises 10 to 17 on the simplicity of `PSLₙ` (exercise 13 is left out).
-/

set_option linter.unusedSectionVars false

namespace Arche.Lessons.Sol.L4.B37

open Matrix Matrix.SpecialLinearGroup Subgroup
open Arche.Lessons.Astra.LinearPslSimple1
open scoped MatrixGroups commutatorElement

/-! ### Exercise 10 -/

/-- x.grp.linear.psl-simple.10.solution -/
theorem psl10 :
    (∀ (G : Type) [Group G] [Finite G] [Nontrivial G], commutator G = ⊤ → ¬ IsSimpleGroup G →
      120 ≤ Nat.card G) ∧
    Nat.card SL(2, ZMod 5) = 120 ∧ commutator SL(2, ZMod 5) = ⊤ ∧
    Nontrivial SL(2, ZMod 5) ∧ ¬ IsSimpleGroup SL(2, ZMod 5) ∧
    Nat.card (center SL(2, ZMod 5)) = 2 := by
  have : Fact (Nat.Prime 5) := ⟨by norm_num⟩
  have card : Nat.card SL(2, ZMod 5) = 120 := by
    rw [Matrix.card_SL_field]; simp [Fin.prod_univ_two]
  have perf : commutator SL(2, ZMod 5) = ⊤ :=
    Shared.perfect (by norm_num) (by intro _; simp)
  have nt : Nontrivial SL(2, ZMod 5) := by
    apply Finite.one_lt_card_iff_nontrivial.mp
    omega
  have cz : Nat.card (center SL(2, ZMod 5)) = 2 := by
    have h := ((Arche.Lessons.CertFour.LinBasics.Centre.byTransvections (ZMod 5) 2 (by norm_num)).2.2
      inferInstance).2
    rw [h, Nat.card_zmod]
    decide
  refine ⟨?_, card, perf, nt, ?_, cz⟩
  swap
  · intro hs
    rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal (center SL(2, ZMod 5)) with h | h
    · rw [h] at cz; simp at cz
    · rw [h, card_top, card] at cz; omega
  intro G _ _ _ perfect notSimple
  have : ∃ M : Subgroup G, M.Normal ∧ M ≠ ⊥ ∧ M ≠ ⊤ := by
    by_contra h
    apply notSimple
    refine IsSimpleGroup.mk fun M hM => ?_
    by_contra h'
    rw [not_or] at h'
    exact h ⟨M, hM, h'.1, h'.2⟩
  obtain ⟨M, hM, hM0, hM1⟩ := this
  let s : Set (Subgroup G) := {N | N.Normal ∧ M ≤ N ∧ N ≠ ⊤}
  obtain ⟨N, hN⟩ := s.toFinite.exists_maximal ⟨M, hM, le_rfl, hM1⟩
  obtain ⟨⟨hNn, hMN, hNt⟩, hmax⟩ := hN
  have hs : IsSimpleGroup (G ⧸ N) := by
    have : Nontrivial (G ⧸ N) := by
      apply Finite.one_lt_card_iff_nontrivial.mp
      change 1 < N.index
      exact one_lt_index_of_ne_top hNt
    refine IsSimpleGroup.mk fun K hK => ?_
    let K' := K.comap (QuotientGroup.mk' N)
    have hK' : K'.Normal := hK.comap _
    have le : N ≤ K' := by
      intro x hx
      change (QuotientGroup.mk' N x) ∈ K
      rw [show QuotientGroup.mk' N x = 1 from (QuotientGroup.eq_one_iff x).mpr hx]
      exact one_mem _
    have back : K'.map (QuotientGroup.mk' N) = K :=
      map_comap_eq_self_of_surjective (QuotientGroup.mk'_surjective N) K
    by_cases h : K' = ⊤
    · right
      rw [← back, h]
      exact map_top_of_surjective _ (QuotientGroup.mk'_surjective N)
    · left
      have : K' ≤ N := hmax ⟨hK', hMN.trans le, h⟩ le
      rw [← back, le_antisymm this le, QuotientGroup.map_mk'_self]
  have qperf : commutator (G ⧸ N) = ⊤ := by
    have := map_commutator_eq (G := G) (QuotientGroup.mk' N)
    rw [perfect, map_top_of_surjective _ (QuotientGroup.mk'_surjective N),
      MonoidHom.range_eq_top.mpr (QuotientGroup.mk'_surjective N)] at this
    exact this.symm
  have big : 60 ≤ Nat.card (G ⧸ N) := by
    by_contra h
    have sol := Arche.Lessons.Astra.SolvableOrdersAndSymmetricGroups1.Orders.minimal (G ⧸ N)
      (by omega)
    have comm := (IsSimpleGroup.comm_iff_isSolvable (G := G ⧸ N)).mpr sol
    have : commutator (G ⧸ N) = ⊥ := by
      rw [commutator_eq_bot_iff_center_eq_top, eq_top_iff]
      intro x _
      exact mem_center_iff.mpr fun y => comm y x
    rw [qperf] at this
    exact top_ne_bot this
  have two : 2 ≤ Nat.card N := by
    have h1 : 1 < Nat.card M := M.one_lt_card_iff_ne_bot.mpr hM0
    have h2 := Nat.le_of_dvd Nat.card_pos (card_dvd_of_le hMN)
    omega
  rw [card_eq_card_quotient_mul_card_subgroup N]
  calc 120 = 60 * 2 := rfl
    _ ≤ _ := Nat.mul_le_mul big two

/-! ### Exercise 14 -/

lemma good_of_four {F : Type*} [Field F] (h : 3 < ENat.card F) (n : ℕ) : Shared.Good n F := by
  intro _
  have key : ∀ k : ℕ, k ≠ 0 → k ≤ 3 → Nat.card F ≠ k := by
    intro k k0 k3 e
    have : Finite F := Nat.finite_of_card_ne_zero (by omega)
    rw [ENat.card_eq_coe_natCard, e] at h
    have : 3 < k := by exact_mod_cast h
    omega
  exact ⟨key 2 (by norm_num) (by norm_num), key 3 (by norm_num) le_rfl⟩

lemma center_two (F : Type*) [CommRing F] [IsDomain F] (A : SL(2, F)) :
    A ∈ center SL(2, F) ↔ A = 1 ∨ A = -1 := by
  constructor
  · intro h
    obtain ⟨r, hr, e⟩ := Matrix.SpecialLinearGroup.mem_center_iff.mp h
    rw [Fintype.card_fin, sq_eq_one_iff] at hr
    rcases hr with rfl | rfl
    · left; ext i j; rw [← e]; simp
    · right; ext i j; rw [← e]; fin_cases i <;> fin_cases j <;> simp
  · rintro (rfl | rfl)
    · exact one_mem _
    · exact Subgroup.mem_center_iff.mpr fun B => by simp

lemma neg_one_ne {F : Type*} [CommRing F] (h : (-1 : F) ≠ 1) : (-1 : SL(2, F)) ≠ 1 := by
  intro e
  apply h
  have := congrArg (fun A : SL(2, F) => A 0 0) e
  simpa using this

/-- x.grp.linear.psl-simple.14.solution -/
theorem psl14 :
    (∀ n : ℕ, 2 ≤ n → (IsSimpleGroup SL(n, ℚ) ↔ Odd n)) ∧
    (Infinite (RatFunc (ZMod 2)) ∧ (-1 : RatFunc (ZMod 2)) = 1 ∧
      IsSimpleGroup SL(2, RatFunc (ZMod 2))) ∧
    (¬ ∀ (F : Type) [Field F] [Infinite F], ¬ IsSimpleGroup SL(2, F)) ∧
    (∀ (F : Type*) [Field F], (-1 : F) ≠ 1 → ¬ IsSimpleGroup SL(2, F) ∧
      (Subgroup.zpowers (-1 : SL(2, F))).Normal ∧
      Nat.card (Subgroup.zpowers (-1 : SL(2, F))) = 2) ∧
    (∀ (F : Type*) [Field F], 3 < ENat.card F → ∀ N : Subgroup SL(2, F), N.Normal → N ≠ ⊤ →
      (N : Set SL(2, F)) ⊆ {1, -1} ∧ (N : Set SL(2, F)).encard ≤ 2) := by
  have witness : Infinite (RatFunc (ZMod 2)) ∧ (-1 : RatFunc (ZMod 2)) = 1 ∧
      IsSimpleGroup SL(2, RatFunc (ZMod 2)) := by
    have : CharP (RatFunc (ZMod 2)) 2 :=
      charP_of_injective_algebraMap (algebraMap (ZMod 2) (RatFunc (ZMod 2))).injective 2
    have : Infinite (RatFunc (ZMod 2)) :=
      Infinite.of_injective (algebraMap (Polynomial (ZMod 2)) (RatFunc (ZMod 2)))
        (RatFunc.algebraMap_injective _)
    have good : Shared.Good 2 (RatFunc (ZMod 2)) := by
      intro _; simp
    refine ⟨this, CharTwo.neg_eq _, ?_⟩
    rw [InfiniteFields.sl_iff le_rfl good, InfiniteFields.center_iff _ le_rfl]
    intro a ha
    rcases sq_eq_one_iff.mp ha with h1 | h1
    · exact h1
    · rw [h1, CharTwo.neg_eq]
  refine ⟨?_, witness, ?_, ?_, ?_⟩
  · intro n hn
    have good : Shared.Good n ℚ := by intro _; simp [Nat.card_eq_zero_of_infinite]
    rw [InfiniteFields.sl_iff hn good, InfiniteFields.center_iff ℚ hn]
    constructor
    · intro h
      rcases Nat.even_or_odd n with e | o
      · have := h (-1) (e.neg_one_pow)
        norm_num at this
      · exact o
    · intro o a ha
      exact o.strictMono_pow.injective (ha.trans (one_pow n).symm)
  · intro h
    have := witness.1
    exact h (RatFunc (ZMod 2)) witness.2.2
  · intro F _ h
    refine ⟨?_, ?_, ?_⟩
    swap
    · apply Subgroup.normal_of_le_center
      rw [zpowers_le]
      exact (center_two F _).mpr (Or.inr rfl)
    swap
    · rw [Nat.card_zpowers]
      have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
      exact orderOf_eq_prime (by simp) (neg_one_ne h)
    intro hs
    have mem : (-1 : SL(2, F)) ∈ center SL(2, F) := (center_two F _).mpr (Or.inr rfl)
    rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal (center SL(2, F)) with e | e
    · rw [e, mem_bot] at mem
      exact neg_one_ne h mem
    · let T : SL(2, F) := ⟨!![1, 1; 0, 1], by simp [Matrix.det_fin_two]⟩
      have : T ∈ center SL(2, F) := e ▸ mem_top _
      rcases (center_two F _).mp this with t | t
      · have := congrArg (fun A : SL(2, F) => A 0 1) t
        simp [T] at this
      · have := congrArg (fun A : SL(2, F) => A 0 1) t
        simp [T] at this
  · intro F _ h N hN hNt
    have good := good_of_four h 2
    have le : N ≤ center SL(2, F) := by
      rcases Shared.dichotomy le_rfl N with h1 | h1
      · exact h1
      · rw [Shared.perfect le_rfl good] at h1
        exact absurd (top_le_iff.mp h1) hNt
    have : (N : Set SL(2, F)) ⊆ {1, -1} := fun A hA => by
      simpa using (center_two F A).mp (le hA)
    refine ⟨this, (Set.encard_le_encard this).trans ?_⟩
    exact (Set.encard_insert_le _ _).trans (by rw [Set.encard_singleton]; rfl)

/-! ### Exercise 15 -/

lemma example_data (F : Type*) [Field F] [Finite F] (n : ℕ) (hn : 2 ≤ n) (good : Shared.Good n F) :
    Finite SL(n, F) ∧ commutator SL(n, F) = ⊤ ∧
    Nat.card (center SL(n, F)) = n.gcd (Nat.card F - 1) ∧
    IsSimpleGroup (SL(n, F) ⧸ center SL(n, F)) := by
  refine ⟨inferInstance, Shared.perfect hn good, ?_, Shared.simple hn good⟩
  exact ((Arche.Lessons.CertFour.LinBasics.Centre.byTransvections F n (by omega)).2.2
    inferInstance).2

/-- x.grp.linear.psl-simple.15.solution -/
theorem psl15 :
    (∀ (F : Type) [Field F] [Finite F], Nat.card F = 5 →
      Nat.card SL(2, F) = 120 ∧ commutator SL(2, F) = ⊤ ∧ Nat.card (center SL(2, F)) = 2 ∧
      IsSimpleGroup (SL(2, F) ⧸ center SL(2, F))) ∧
    (∀ (F : Type) [Field F] [Finite F], Nat.card F = 4 →
      Nat.card SL(3, F) = 60480 ∧ commutator SL(3, F) = ⊤ ∧ Nat.card (center SL(3, F)) = 3 ∧
      IsSimpleGroup (SL(3, F) ⧸ center SL(3, F))) ∧
    (∀ (F : Type) [Field F] [Finite F], Nat.card F = 5 →
      Nat.card SL(4, F) = 29016000000 ∧ commutator SL(4, F) = ⊤ ∧
      Nat.card (center SL(4, F)) = 4 ∧ IsSimpleGroup (SL(4, F) ⧸ center SL(4, F))) ∧
    (∃ (F : Type) (_ : Field F) (_ : Finite F), Nat.card F = 4) ∧
    (∃ (F : Type) (_ : Field F) (_ : Finite F), Nat.card F = 5) ∧
    (∀ (F : Type) [Field F] [Finite F], Odd (Nat.card F) → 5 ≤ Nat.card F →
      commutator SL(2, F) = ⊤ ∧ Nat.card (center SL(2, F)) = 2 ∧
      IsSimpleGroup (SL(2, F) ⧸ center SL(2, F))) ∧
    (∀ (F : Type) [Field F] [Finite F], Nat.card F = 7 →
      commutator SL(3, F) = ⊤ ∧ Nat.card (center SL(3, F)) = 3 ∧
      IsSimpleGroup (SL(3, F) ⧸ center SL(3, F))) ∧
    (∀ (F : Type) [Field F] [Finite F], Nat.card F = 9 →
      commutator SL(4, F) = ⊤ ∧ Nat.card (center SL(4, F)) = 4 ∧
      IsSimpleGroup (SL(4, F) ⧸ center SL(4, F))) ∧
    (Infinite SL(5, ℂ) ∧ commutator SL(5, ℂ) = ⊤ ∧ Nat.card (center SL(5, ℂ)) = 5 ∧
      IsSimpleGroup (SL(5, ℂ) ⧸ center SL(5, ℂ))) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro F _ _ h
    obtain ⟨_, a, b, c⟩ := example_data F 2 le_rfl (by intro _; omega)
    refine ⟨?_, a, by rw [b, h]; decide, c⟩
    have := Fintype.ofFinite F
    rw [Matrix.card_SL_field, ← Nat.card_eq_fintype_card, h]; simp [Fin.prod_univ_two]
  · intro F _ _ h
    obtain ⟨_, a, b, c⟩ := example_data F 3 (by norm_num) (by intro e; omega)
    refine ⟨?_, a, by rw [b, h]; decide, c⟩
    have := Fintype.ofFinite F
    rw [Matrix.card_SL_field, ← Nat.card_eq_fintype_card, h]; simp [Fin.prod_univ_three]
  · intro F _ _ h
    obtain ⟨_, a, b, c⟩ := example_data F 4 (by norm_num) (by intro e; omega)
    refine ⟨?_, a, by rw [b, h]; decide, c⟩
    have := Fintype.ofFinite F
    rw [Matrix.card_SL_field, ← Nat.card_eq_fintype_card, h]; simp [Fin.prod_univ_four]
  · have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    exact ⟨GaloisField 2 2, inferInstance, inferInstance, by
      rw [GaloisField.card 2 2 (by norm_num)]; rfl⟩
  · have : Fact (Nat.Prime 5) := ⟨by norm_num⟩
    exact ⟨ZMod 5, inferInstance, inferInstance, by simp⟩
  · intro F _ _ odd h
    obtain ⟨_, a, b, c⟩ := example_data F 2 le_rfl (by intro _; omega)
    refine ⟨a, ?_, c⟩
    rw [b]
    have : 2 ∣ Nat.card F - 1 := by
      obtain ⟨k, hk⟩ := odd
      omega
    exact Nat.gcd_eq_left this
  · intro F _ _ h
    obtain ⟨_, a, b, c⟩ := example_data F 3 (by norm_num) (by intro e; omega)
    exact ⟨a, by rw [b, h]; decide, c⟩
  · intro F _ _ h
    obtain ⟨_, a, b, c⟩ := example_data F 4 (by norm_num) (by intro e; omega)
    exact ⟨a, by rw [b, h]; decide, c⟩
  · have good : Shared.Good 5 ℂ := by intro e; omega
    refine ⟨?_, Shared.perfect (by norm_num) good, ?_, Shared.simple (by norm_num) good⟩
    · let f : ℂ → SL(5, ℂ) := fun a =>
        Matrix.SpecialLinearGroup.transvection (i := (0 : Fin 5)) (j := 1) (by decide) a
      refine Infinite.of_injective f fun a b e => ?_
      have := congrArg (fun A : SL(5, ℂ) => A 0 1) e
      simpa [f, Matrix.SpecialLinearGroup.transvection_coe, Matrix.transvection] using this
    · obtain ⟨e⟩ := InfiniteFields.center_root (n := 5) ℂ (by norm_num)
      rw [Nat.card_congr e.toEquiv]
      exact Complex.card_rootsOfUnity 5

/-! ### Exercise 16 -/

open Arche.Lessons.CertFour.LinIwasawa.SL2Integers in
/-- x.grp.linear.psl-simple.16.solution -/
theorem psl16 :
    let Γ : ℕ → Subgroup SL(2, ℤ) := fun p => (red p).ker
    (∀ (p : ℕ) (A : SL(2, ℤ)), A ∈ Γ p ↔
      ∀ i j, (p : ℤ) ∣ A i j - (1 : Matrix (Fin 2) (Fin 2) ℤ) i j) ∧
    (∀ p : ℕ, p.Prime → (Γ p).Normal ∧ (Γ p).index = p * (p ^ 2 - 1)) ∧
    (⨅ (p : ℕ) (_ : p.Prime), Γ p) = ⊥ ∧
    (∀ A : SL(2, ℤ), A ∈ center SL(2, ℤ) ↔ A = 1 ∨ A = -1) ∧
    (∀ p : ℕ, p.Prime → Odd p → (Γ p ⊔ center SL(2, ℤ)).index * 2 = p * (p ^ 2 - 1)) ∧
    Infinite {N : Subgroup (SL(2, ℤ) ⧸ center SL(2, ℤ)) // N.Normal} ∧
    (∀ A : SL(2, ℤ), A ≠ 1 → ∃ N : Subgroup SL(2, ℤ), N.Normal ∧ N.FiniteIndex ∧ A ∉ N) ∧
    IsSimpleGroup (SL(2, ℚ) ⧸ center SL(2, ℚ)) := by
  intro Γ
  have mem : ∀ (p : ℕ) (A : SL(2, ℤ)), A ∈ Γ p ↔
      ∀ i j, (p : ℤ) ∣ A i j - (1 : Matrix (Fin 2) (Fin 2) ℤ) i j := by
    intro p A
    change red p A = 1 ↔ _
    have key : ∀ i j, (p : ℤ) ∣ A i j - (1 : Matrix (Fin 2) (Fin 2) ℤ) i j ↔
        (red p A) i j = (1 : SL(2, ZMod p)) i j := by
      intro i j
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, sub_eq_zero]
      have e1 : (red p A) i j = ((A i j : ℤ) : ZMod p) := rfl
      have e2 : (((1 : Matrix (Fin 2) (Fin 2) ℤ) i j : ℤ) : ZMod p) =
          (1 : SL(2, ZMod p)) i j := by
        rw [Matrix.SpecialLinearGroup.coe_one, Matrix.one_apply, Matrix.one_apply]
        split_ifs <;> simp
      rw [e1, e2]
    constructor
    · intro h i j
      rw [key, h]
    · intro h
      ext i j
      exact (key i j).mp (h i j)
  have index : ∀ p : ℕ, p.Prime → (Γ p).index = p * (p ^ 2 - 1) := by
    intro p hp
    have : Fact p.Prime := ⟨hp⟩
    have sur : Function.Surjective (red p) := red_surjective p hp.two_le
    rw [show (Γ p).index = Nat.card (red p).range from index_ker (red p),
      MonoidHom.range_eq_top.mpr sur, card_top, Matrix.card_SL_field]
    rw [Fin.prod_univ_two, ZMod.card]
    have h1 := hp.two_le
    have e : p ^ 2 - p = p * (p - 1) := by rw [Nat.mul_sub, mul_one, sq]
    simp only [Fin.val_zero, Fin.val_one, pow_zero, pow_one]
    rw [e, ← mul_assoc, Nat.mul_div_cancel _ (by omega : 0 < p - 1), mul_comm]
  have trivialInter : (⨅ (p : ℕ) (_ : p.Prime), Γ p) = ⊥ := by
    rw [eq_bot_iff]
    intro A hA
    rw [mem_bot]
    ext i j
    simp only [mem_iInf] at hA
    obtain ⟨p, hle, hp⟩ := Nat.exists_infinite_primes
      ((A i j - (1 : Matrix (Fin 2) (Fin 2) ℤ) i j).natAbs + 1)
    have h := (mem p A).mp (hA p hp) i j
    have h0 : A i j - (1 : Matrix (Fin 2) (Fin 2) ℤ) i j = 0 :=
      Int.eq_zero_of_dvd_of_natAbs_lt_natAbs h (by simp; omega)
    rw [Matrix.SpecialLinearGroup.coe_one]
    omega
  have normal : ∀ p, (Γ p).Normal := fun p => MonoidHom.normal_ker _
  have cen := center_two ℤ
  have neg : ∀ p : ℕ, p.Prime → Odd p → (-1 : SL(2, ℤ)) ∉ Γ p := by
    intro p hp odd h
    have h00 := (mem p _).mp h 0 0
    have : (p : ℤ) ∣ 2 := by
      have e : (-1 : SL(2, ℤ)) 0 0 - (1 : Matrix (Fin 2) (Fin 2) ℤ) 0 0 = -2 := by simp
      rw [e, dvd_neg] at h00
      exact h00
    have : p ∣ 2 := by exact_mod_cast this
    have := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp this
    subst this
    exact absurd odd (by decide)
  have half : ∀ p : ℕ, p.Prime → Odd p →
      (Γ p ⊔ center SL(2, ℤ)).index * 2 = p * (p ^ 2 - 1) := by
    intro p hp odd
    rw [← index p hp, ← relIndex_mul_index (le_sup_left : Γ p ≤ Γ p ⊔ center SL(2, ℤ)), mul_comm]
    congr 1
    have := normal p
    symm
    rw [relIndex_sup_left, ← inf_relIndex_right]
    have inf : Γ p ⊓ center SL(2, ℤ) = ⊥ := by
      rw [eq_bot_iff]
      rintro A ⟨h1, h2⟩
      rcases (cen A).mp h2 with rfl | rfl
      · exact one_mem _
      · exact absurd h1 (neg p hp odd)
    rw [inf, relIndex_bot_left]
    have : (-1 : SL(2, ℤ)) ≠ 1 := neg_one_ne (by norm_num)
    rw [Nat.subtype_card ({1, -1} : Finset SL(2, ℤ)) (fun A => by rw [cen]; simp),
      Finset.card_pair this.symm]
  refine ⟨mem, fun p hp => ⟨normal p, index p hp⟩, trivialInter, cen, half, ?_, ?_, ?_⟩
  · let I := {p : ℕ // p.Prime ∧ Odd p}
    have : Infinite I := by
      have h : Set.Infinite {p : ℕ | p.Prime ∧ Odd p} := by
        apply Set.infinite_of_forall_exists_gt
        intro n
        obtain ⟨p, hle, hp⟩ := Nat.exists_infinite_primes (n + 3)
        exact ⟨p, ⟨hp, hp.odd_of_ne_two (by omega)⟩, by omega⟩
      exact h.to_subtype
    let q := QuotientGroup.mk' (center SL(2, ℤ))
    have sur : Function.Surjective q := QuotientGroup.mk'_surjective _
    let f : I → {N : Subgroup (SL(2, ℤ) ⧸ center SL(2, ℤ)) // N.Normal} := fun p =>
      ⟨(Γ p.1 ⊔ center SL(2, ℤ)).map q,
        Normal.map (by have := normal p.1; infer_instance) q sur⟩
    refine Infinite.of_injective f fun a b e => ?_
    have idx : ∀ p : ℕ, ((Γ p ⊔ center SL(2, ℤ)).map q).index =
        (Γ p ⊔ center SL(2, ℤ)).index := fun p =>
      index_map_eq _ sur (by rw [QuotientGroup.ker_mk']; exact le_sup_right)
    have h : ((Γ a.1 ⊔ center SL(2, ℤ)).map q).index = ((Γ b.1 ⊔ center SL(2, ℤ)).map q).index := by
      rw [show (Γ a.1 ⊔ center SL(2, ℤ)).map q = (Γ b.1 ⊔ center SL(2, ℤ)).map q from
        congrArg Subtype.val e]
    rw [idx, idx] at h
    have h' : a.1 * (a.1 ^ 2 - 1) = b.1 * (b.1 ^ 2 - 1) := by
      rw [← half a.1 a.2.1 a.2.2, ← half b.1 b.2.1 b.2.2, h]
    have mono : StrictMonoOn (fun p : ℕ => p * (p ^ 2 - 1)) (Set.Ici 2) := by
      intro x hx y _ hxy
      have hx2 : 2 ≤ x := hx
      have h1 : x ^ 2 < y ^ 2 := Nat.pow_lt_pow_left hxy two_ne_zero
      have h2 : 4 ≤ x ^ 2 := by nlinarith
      exact Nat.mul_lt_mul'' hxy (by omega)
    exact Subtype.ext (mono.injOn a.2.1.two_le b.2.1.two_le h')
  · intro A hA
    have : ∃ p : ℕ, p.Prime ∧ A ∉ Γ p := by
      by_contra h
      apply hA
      have : A ∈ (⨅ (p : ℕ) (_ : p.Prime), Γ p) := by
        simp only [mem_iInf]
        intro p hp
        by_contra h'
        exact h ⟨p, hp, h'⟩
      rwa [trivialInter, mem_bot] at this
    obtain ⟨p, hp, h⟩ := this
    refine ⟨Γ p, normal p, ⟨?_⟩, h⟩
    rw [index p hp]
    have h1 := hp.two_le
    have h2 : 4 ≤ p ^ 2 := by nlinarith
    exact Nat.mul_ne_zero (by omega) (by omega)
  · exact Shared.simple le_rfl (by intro _; simp [Nat.card_eq_zero_of_infinite])


/-! ### Exercise 17 -/

def fixes (A : SL(2, ZMod 7)) : OnePoint (ZMod 7) → Prop
  | OnePoint.some z => A 1 0 * z + A 1 1 ≠ 0 ∧ A 0 0 * z + A 0 1 = z * (A 1 0 * z + A 1 1)
  | OnePoint.infty => A 1 0 = 0

instance seven : Fact (Nat.Prime 7) := ⟨by decide⟩

instance (A : SL(2, ZMod 7)) : DecidablePred (fixes A) := fun z =>
  match z with
  | OnePoint.some z => inferInstanceAs (Decidable
      (A 1 0 * z + A 1 1 ≠ 0 ∧ A 0 0 * z + A 0 1 = z * (A 1 0 * z + A 1 1)))
  | OnePoint.infty => inferInstanceAs (Decidable (A 1 0 = 0))

instance : Fintype (OnePoint (ZMod 7)) := inferInstanceAs (Fintype (Option (ZMod 7)))
instance : DecidableEq (OnePoint (ZMod 7)) := inferInstanceAs (DecidableEq (Option (ZMod 7)))

lemma fixes_iff (A : SL(2, ZMod 7)) (z : OnePoint (ZMod 7)) :
    (toGL A : GL (Fin 2) (ZMod 7)) • z = z ↔ fixes A z := by
  induction z using OnePoint.rec with
  | infty =>
      rw [OnePoint.smul_infty_eq_self_iff]
      rfl
  | coe z =>
      rw [OnePoint.smul_some_eq_ite]
      change (if A 1 0 * z + A 1 1 = 0 then (OnePoint.infty : OnePoint (ZMod 7))
        else (((A 0 0 * z + A 0 1) / (A 1 0 * z + A 1 1) : ZMod 7) : OnePoint (ZMod 7)))
          = (z : OnePoint (ZMod 7)) ↔ (_ ∧ _)
      split_ifs with h
      · simp [h]
      · rw [OnePoint.coe_eq_coe, div_eq_iff h]
        exact ⟨fun e => ⟨h, e⟩, fun e => e.2⟩

def Y : SL(2, ZMod 7) := ⟨!![2, 0; 0, 4], by rw [det_fin_two]; decide⟩

set_option maxRecDepth 100000 in
lemma seven_count :
    ∀ A : SL(2, ZMod 7), ((A ^ 7 = 1 ∨ A ^ 7 = -1) ∧ ¬(A = 1 ∨ A = -1)) ↔
      (Finset.univ.filter (fixes A)).card = 1 := by decide +kernel

set_option maxRecDepth 100000 in
lemma three_count :
    ∀ A : SL(2, ZMod 7), ((A ^ 3 = 1 ∨ A ^ 3 = -1) ∧ ¬(A = 1 ∨ A = -1)) ↔
      (Finset.univ.filter (fixes A)).card = 2 := by decide +kernel

set_option maxRecDepth 100000 in
lemma seven_total : (Finset.univ.filter fun A : SL(2, ZMod 7) =>
    (A ^ 7 = 1 ∨ A ^ 7 = -1) ∧ ¬(A = 1 ∨ A = -1)).card = 96 := by decide +kernel

set_option maxRecDepth 100000 in
lemma three_total : (Finset.univ.filter fun A : SL(2, ZMod 7) =>
    (A ^ 3 = 1 ∨ A ^ 3 = -1) ∧ ¬(A = 1 ∨ A = -1)).card = 112 := by decide +kernel

set_option maxRecDepth 100000 in
lemma three_conj : ∀ A : SL(2, ZMod 7), ((A ^ 3 = 1 ∨ A ^ 3 = -1) ∧ ¬(A = 1 ∨ A = -1)) →
    ∃ g : SL(2, ZMod 7), g * Y * g⁻¹ = A ∨ g * Y * g⁻¹ = -A := by decide +kernel

/-- x.grp.linear.psl-simple.17.solution -/
theorem psl17 :
    let π : SL(2, ZMod 7) →* PGL(2, ZMod 7) :=
      (Matrix.ProjGenLinGroup.mk : GL (Fin 2) (ZMod 7) →* PGL(2, ZMod 7)).comp toGL
    let G := π.range
    Nat.card G = 168 ∧
    (∀ A : SL(2, ZMod 7), orderOf (π A) = 7 ↔
      Nat.card {z : OnePoint (ZMod 7) // (toGL A : GL (Fin 2) (ZMod 7)) • z = z} = 1) ∧
    (∀ A : SL(2, ZMod 7), orderOf (π A) = 3 ↔
      Nat.card {z : OnePoint (ZMod 7) // (toGL A : GL (Fin 2) (ZMod 7)) • z = z} = 2) ∧
    Nat.card {g : G // orderOf g = 7} = 48 ∧
    Nat.card {g : G // orderOf g = 3} = 56 ∧
    (∀ g h : G, orderOf g = 3 → orderOf h = 3 → IsConj g h) ∧
    (∀ N : Subgroup G, N.Normal → 7 ∣ Nat.card N → ∀ g : G, orderOf g = 7 → g ∈ N) ∧
    (∀ N : Subgroup G, N.Normal → 3 ∣ Nat.card N → ∀ g : G, orderOf g = 3 → g ∈ N) ∧
    (∀ N : Subgroup G, N.Normal → N ≠ ⊥ → N ≠ ⊤ → ∃ T : Subgroup G, T.Normal ∧ Nat.card T = 8) ∧
    (∀ T : Subgroup G, T.Normal → Nat.card T ≠ 8) ∧
    IsSimpleGroup G := by
  intro π G
  have kerπ : ∀ A, π A = 1 ↔ A = 1 ∨ A = -1 := fun A =>
    Arche.Lessons.CertFour.LinIwasawa.Transitivity.ker_sl (F := ZMod 7) A
  have ker : π.ker = center SL(2, ZMod 7) := by
    ext A
    rw [MonoidHom.mem_ker, kerπ, center_two]
  have simple : IsSimpleGroup G := by
    have : IsSimpleGroup PSL(2, ZMod 7) := Shared.simple le_rfl (by intro _; simp)
    exact ((QuotientGroup.quotientMulEquivOfEq ker.symm).trans
      (QuotientGroup.quotientKerEquivRange π)).symm.isSimpleGroup
  let f : SL(2, ZMod 7) →* G := π.rangeRestrict
  have fs : Function.Surjective f := π.rangeRestrict_surjective
  have ne : (-1 : SL(2, ZMod 7)) ≠ 1 := by decide
  have fker : Nat.card f.ker = 2 := by
    rw [show f.ker = π.ker from π.ker_rangeRestrict]
    rw [Nat.subtype_card ({1, -1} : Finset SL(2, ZMod 7))
      (fun A => by rw [MonoidHom.mem_ker, kerπ]; simp), Finset.card_pair ne.symm]
  have pre : ∀ s : Set G, Nat.card (f ⁻¹' s) = 2 * Nat.card s := by
    intro s
    let e := QuotientGroup.quotientKerEquivOfSurjective f fs
    have h1 : f ⁻¹' s = (QuotientGroup.mk : SL(2, ZMod 7) → SL(2, ZMod 7) ⧸ f.ker) ⁻¹' (e ⁻¹' s) :=
      rfl
    rw [h1, Nat.card_congr (QuotientGroup.preimageMkEquivSubgroupProdSet _ _), Nat.card_prod, fker,
      Nat.card_preimage_of_injective e.injective (fun x _ => e.surjective x)]
  have card : Nat.card G = 168 := by
    have h := pre Set.univ
    rw [Set.preimage_univ, Nat.card_univ, Nat.card_univ, Matrix.card_SL_field] at h
    have e : 2 * Nat.card G = 336 := h.symm.trans (by
      simp only [ZMod.card]; decide)
    omega
  have ord : ∀ (p : ℕ) [Fact p.Prime] (A : SL(2, ZMod 7)), orderOf (f A) = p ↔
      (A ^ p = 1 ∨ A ^ p = -1) ∧ ¬(A = 1 ∨ A = -1) := by
    intro p _ A
    rw [orderOf_eq_prime_iff, ← map_pow]
    have h : ∀ B, f B = 1 ↔ B = 1 ∨ B = -1 := fun B => by
      rw [← kerπ]; exact Subtype.ext_iff
    rw [h, Ne, h]
  have three : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have ordπ : ∀ A : SL(2, ZMod 7), orderOf (π A) = orderOf (f A) := fun A =>
    Subgroup.orderOf_coe (f A)
  have fixcard : ∀ A : SL(2, ZMod 7),
      Nat.card {z : OnePoint (ZMod 7) // (toGL A : GL (Fin 2) (ZMod 7)) • z = z} =
        (Finset.univ.filter (fixes A)).card := by
    intro A
    rw [Nat.card_congr (Equiv.subtypeEquivRight (fixes_iff A)), Nat.card_eq_fintype_card,
      Fintype.card_subtype]
  have count : ∀ (p n : ℕ) [Fact p.Prime], (Finset.univ.filter fun A : SL(2, ZMod 7) =>
      (A ^ p = 1 ∨ A ^ p = -1) ∧ ¬(A = 1 ∨ A = -1)).card = n * 2 →
      Nat.card {g : G // orderOf g = p} = n := by
    intro p n _ h
    have h1 := pre {g : G | orderOf g = p}
    have h2 : Nat.card (f ⁻¹' {g : G | orderOf g = p}) = n * 2 := by
      rw [← h, ← Nat.card_eq_finsetCard]
      apply Nat.card_congr
      exact Equiv.subtypeEquivRight fun A => by
        rw [Set.mem_preimage, Set.mem_ofPred_eq, ord p, Finset.mem_filter]
        simp
    have h3 : Nat.card {g : G | orderOf g = p} = Nat.card {g : G // orderOf g = p} := rfl
    omega
  have inN : ∀ (N : Subgroup G), N.Normal → ∀ p : ℕ, p.Prime → p ∣ Nat.card N → N = ⊤ := by
    intro N hN p hp h
    have := hN
    have := simple
    rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal N with e | e
    · rw [e, card_bot, Nat.dvd_one] at h
      exact absurd h hp.ne_one
    · exact e
  refine ⟨card, ?_, ?_, count 7 48 (by rw [seven_total]), count 3 56 (by rw [three_total]),
    ?_, ?_, ?_, ?_, ?_, simple⟩
  · intro A
    rw [ordπ, ord 7, fixcard, seven_count]
  · intro A
    rw [ordπ, ord 3, fixcard, three_count]
  · have key : ∀ g : G, orderOf g = 3 → IsConj (f Y) g := by
      intro g hg
      obtain ⟨A, rfl⟩ := fs g
      obtain ⟨b, hb⟩ := three_conj A ((ord 3 A).mp hg)
      apply isConj_iff.mpr
      refine ⟨f b, ?_⟩
      rw [← map_inv, ← map_mul, ← map_mul]
      rcases hb with h | h
      · rw [h]
      · rw [h]
        apply Subtype.ext
        change π (-A) = π A
        have : π (-1) = 1 := (kerπ _).mpr (Or.inr rfl)
        rw [← neg_one_mul, map_mul, this, one_mul]
    exact fun g h hg hh => (key g hg).symm.trans (key h hh)
  · intro N hN h g _
    rw [inN N hN 7 (by norm_num) h]; trivial
  · intro N hN h g _
    rw [inN N hN 3 Nat.prime_three h]; trivial
  · intro N hN h0 h1
    have := hN
    have := simple
    rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal N with e | e
    · exact absurd e h0
    · exact absurd e h1
  · intro T hT h
    have := hT
    have := simple
    rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal T with e | e
    · rw [e, card_bot] at h; omega
    · rw [e, card_top, card] at h; omega

/-! ### Exercise 11 -/

open Arche.Lessons.GroupSeries.Defs Arche.Lessons.GroupSeries.Tools

abbrev S3 := SL(2, ZMod 3)
abbrev G3 := GL (Fin 2) (ZMod 3)

def I3 : S3 := ⟨!![0, -1; 1, 0], by rw [det_fin_two]; decide⟩

instance three3 : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩

set_option maxRecDepth 100000 in
lemma f1 : ∀ x : S3, ¬(x = 1 ∨ x = -1) →
    ∃ g : S3, (x * g * x⁻¹ * g⁻¹) ^ 2 = -1 ∨ x ^ 2 = -1 := by decide +kernel

set_option maxRecDepth 100000 in
lemma f2 : ∀ a : S3, a ^ 2 = -1 → ∀ b : S3, b ^ 2 = -1 → ∃ g : S3, g * a * g⁻¹ = b := by
  decide +kernel

set_option maxRecDepth 100000 in
lemma f3 : ∀ x : S3, x ^ 4 = 1 → x = 1 ∨ x = -1 ∨ x ^ 2 = -1 := by decide +kernel

set_option maxRecDepth 100000 in
lemma f4 : ∀ a : S3, a ^ 4 = 1 → ∀ b : S3, b ^ 4 = 1 → (a * b) ^ 4 = 1 := by decide +kernel

def Q : Subgroup S3 where
  carrier := {x | x ^ 4 = 1}
  one_mem' := one_pow 4
  mul_mem' := fun {a b} ha hb => f4 a ha b hb
  inv_mem' := fun {a} (ha : a ^ 4 = 1) => show a⁻¹ ^ 4 = 1 by rw [inv_pow, ha, inv_one]

lemma memQ (x : S3) : x ∈ Q ↔ x ^ 4 = 1 := Iff.rfl

instance : DecidablePred (· ∈ Q) := fun x => decidable_of_iff (x ^ 4 = 1) Iff.rfl

def Z : Subgroup S3 := zpowers (-1)
def C : Subgroup S3 := zpowers I3

lemma cardS : Nat.card S3 = 24 := by
  rw [Nat.card_eq_fintype_card]; decide +kernel

lemma cardQ : Nat.card Q = 8 := by
  rw [Nat.card_eq_fintype_card]; decide +kernel

lemma cardZ : Nat.card Z = 2 := by
  rw [Z, Nat.card_zpowers]
  exact orderOf_eq_prime (by decide) (by decide)

lemma cardC : Nat.card C = 4 := by
  rw [C, Nat.card_zpowers]
  exact orderOf_eq_prime_pow (p := 2) (n := 1) (by decide) (by decide)

lemma centerS : center S3 = Z := by
  ext x
  rw [center_two]
  constructor
  · rintro (rfl | rfl)
    · exact one_mem _
    · exact mem_zpowers _
  · rintro ⟨n, rfl⟩
    rcases Int.even_or_odd n with h | h
    · left; exact h.neg_one_zpow
    · right; exact h.neg_one_zpow

lemma ZleC : Z ≤ C := by
  rw [Z, zpowers_le]
  exact ⟨2, by decide⟩

lemma CleQ : C ≤ Q := by
  rw [C, zpowers_le, memQ]; decide

lemma Q_le (N : Subgroup S3) (hN : N.Normal) (h : ¬ N ≤ Z) : Q ≤ N := by
  obtain ⟨x, hx, hz⟩ := not_le_iff_exists_mem_notMem.mp h
  have hx' : ¬(x = 1 ∨ x = -1) := by rwa [← center_two, centerS]
  obtain ⟨y, hy, y2⟩ : ∃ y ∈ N, y ^ 2 = -1 := by
    obtain ⟨g, hg | hg⟩ := f1 x hx'
    · refine ⟨_, ?_, hg⟩
      have : x * g * x⁻¹ * g⁻¹ = x * (g * x⁻¹ * g⁻¹) := by group
      rw [this]
      exact mul_mem hx (hN.conj_mem _ (inv_mem hx) g)
    · exact ⟨x, hx, hg⟩
  have all : ∀ b : S3, b ^ 2 = -1 → b ∈ N := by
    intro b hb
    obtain ⟨g, rfl⟩ := f2 y y2 b hb
    exact hN.conj_mem _ hy g
  intro q hq
  rcases f3 q hq with rfl | rfl | h2
  · exact one_mem _
  · exact y2 ▸ pow_mem hy 2
  · exact all q h2

lemma normalS (N : Subgroup S3) : N.Normal ↔ N = ⊥ ∨ N = Z ∨ N = Q ∨ N = ⊤ := by
  have Zn : Z.Normal := by rw [← centerS]; infer_instance
  have Qn : Q.Normal := ⟨fun x (hx : x ^ 4 = 1) g => show (g * x * g⁻¹) ^ 4 = 1 by
    rw [conj_pow, hx, mul_one, mul_inv_cancel]⟩
  constructor
  · intro hN
    by_cases h : N ≤ Z
    · have d : Nat.card N ∣ 2 := (card_dvd_of_le h).trans (dvd_of_eq cardZ)
      rcases (Nat.dvd_prime Nat.prime_two).mp d with e | e
      · exact Or.inl (card_eq_one.mp e)
      · exact Or.inr (Or.inl (eq_of_le_of_card_ge h (by rw [e, cardZ])))
    · have le := Q_le N hN h
      have d1 : 8 ∣ Nat.card N := (dvd_of_eq cardQ.symm).trans (card_dvd_of_le le)
      have d2 : Nat.card N ∣ 24 := (card_subgroup_dvd_card N).trans (dvd_of_eq cardS)
      obtain ⟨k, hk⟩ := d1
      have k3 : k ∣ 3 := by
        rw [hk] at d2
        exact Nat.dvd_of_mul_dvd_mul_left (by norm_num : 0 < 8) d2
      rcases (Nat.dvd_prime Nat.prime_three).mp k3 with e | e
      · exact Or.inr (Or.inr (Or.inl (eq_of_le_of_card_ge le (by rw [hk, e, cardQ])).symm))
      · exact Or.inr (Or.inr (Or.inr (eq_top_of_card_eq N (by rw [hk, e, cardS]))))
  · rintro (rfl | rfl | rfl | rfl)
    · infer_instance
    · exact Zn
    · exact Qn
    · infer_instance

abbrev ι : S3 →* G3 := toGL

lemma ιinj : Function.Injective ι := toGL_injective

def SG : Subgroup G3 := ι.range

lemma SGker : SG = (GeneralLinearGroup.det : G3 →* (ZMod 3)ˣ).ker := range_toGL_eq_ker_det

lemma detsur : Function.Surjective (GeneralLinearGroup.det : G3 →* (ZMod 3)ˣ) := by
  intro u
  have h : det (!![(u : ZMod 3), 0; 0, 1]) ≠ 0 := by
    rw [det_fin_two_of]; simp
  refine ⟨GeneralLinearGroup.mkOfDetNeZero _ h, Units.ext ?_⟩
  change det (!![(u : ZMod 3), 0; 0, 1]) = u
  rw [det_fin_two_of]; simp

lemma SGindex : SG.index = 2 := by
  rw [SGker, index_ker, MonoidHom.range_eq_top.mpr detsur, card_top, Nat.card_eq_fintype_card,
    ZMod.card_units]

lemma cardG : Nat.card G3 = 48 := by
  rw [← SG.card_mul_index, SGindex, SG, ← Nat.card_congr (MonoidHom.ofInjective ιinj).toEquiv,
    cardS]

lemma cardmap (H : Subgroup S3) : Nat.card (H.map ι) = Nat.card H :=
  (Nat.card_congr (H.equivMapOfInjective ι ιinj).toEquiv).symm

set_option maxRecDepth 100000 in
lemma f5 : ∀ a b c d : ZMod 3, a * d - b * c = -1 →
    ∃ p q r s : ZMod 3, p * s - q * r = 1 ∧
      (!![a, b; c, d] * !![p, q; r, s] * -!![d, -b; -c, a] * !![s, -q; -r, p]) ^ 4 ≠ 1 := by
  decide +kernel

lemma f6 (x : G3) (hx : x ∉ SG) : ∃ g : S3, (x * ι g * x⁻¹ * (ι g)⁻¹) ^ 4 ≠ 1 := by
  have dx : det (x : Matrix (Fin 2) (Fin 2) (ZMod 3)) = -1 := by
    have h1 : det (x : Matrix (Fin 2) (Fin 2) (ZMod 3)) ≠ 0 := x.det_ne_zero
    have h2 : det (x : Matrix (Fin 2) (Fin 2) (ZMod 3)) ≠ 1 := by
      intro e
      apply hx
      rw [SGker, MonoidHom.mem_ker]
      exact Units.ext e
    revert h1 h2
    generalize det (x : Matrix (Fin 2) (Fin 2) (ZMod 3)) = t
    revert t; decide
  have ex := eta_fin_two (x : Matrix (Fin 2) (Fin 2) (ZMod 3))
  rw [det_fin_two] at dx
  obtain ⟨p, q, r, s, e1, e2⟩ := f5 _ _ _ _ dx
  let g : S3 := ⟨!![p, q; r, s], by rw [det_fin_two_of]; exact e1⟩
  refine ⟨g, fun h => e2 ?_⟩
  have h' := congrArg (fun y : G3 => (y : Matrix (Fin 2) (Fin 2) (ZMod 3))) h
  have xi : ((x⁻¹ : G3) : Matrix (Fin 2) (Fin 2) (ZMod 3)) =
      -!![x 1 1, -x 0 1; -x 1 0, x 0 0] := by
    rw [coe_units_inv, inv_def, det_fin_two, dx, adjugate_fin_two]
    have : Ring.inverse (-1 : ZMod 3) = -1 := by
      rw [show (-1 : ZMod 3) = ((-1 : (ZMod 3)ˣ) : ZMod 3) by simp, Ring.inverse_unit]
      simp
    rw [this, neg_one_smul]
  have gi : (((ι g)⁻¹ : G3) : Matrix (Fin 2) (Fin 2) (ZMod 3)) = !![s, -q; -r, p] := by
    rw [← map_inv]
    change ((g⁻¹ : S3) : Matrix (Fin 2) (Fin 2) (ZMod 3)) = _
    rw [Matrix.SpecialLinearGroup.coe_inv, adjugate_fin_two]
    rfl
  simp only [Units.val_pow_eq_pow_val, Units.val_mul, Units.val_one, xi, gi] at h'
  rw [← ex]
  exact h'

def ZG : Subgroup G3 := Z.map ι
def CG : Subgroup G3 := C.map ι
def QG : Subgroup G3 := Q.map ι

lemma normG (H : Subgroup S3)
    (h : ∀ (g : G3) (x : S3), x ∈ H → ∃ y ∈ H, ι y = g * ι x * g⁻¹) : (H.map ι).Normal := by
  refine ⟨?_⟩
  rintro _ ⟨x, hx, rfl⟩ g
  obtain ⟨y, hy, e⟩ := h g x hx
  exact ⟨y, hy, e⟩

lemma conjS (g : G3) (x : S3) : ∃ y : S3, ι y = g * ι x * g⁻¹ := by
  have : SG.Normal := SGker ▸ inferInstance
  exact this.conj_mem _ ⟨x, rfl⟩ g

lemma QGn : QG.Normal := normG Q fun g x (hx : x ^ 4 = 1) => by
  obtain ⟨y, hy⟩ := conjS g x
  refine ⟨y, ?_, hy⟩
  apply ιinj
  rw [map_pow, hy, conj_pow, ← map_pow, hx, map_one, mul_one, mul_inv_cancel]

lemma ZGn : ZG.Normal := normG Z fun g x hx => by
  refine ⟨x, hx, ?_⟩
  rw [← centerS, center_two] at hx
  rcases hx with rfl | rfl
  · simp
  · have : ι (-1) = -1 := by
      apply Units.ext
      rfl
    rw [this, mul_neg, mul_one, neg_mul, mul_inv_cancel]

lemma normalG (N : Subgroup G3) :
    N.Normal ↔ N = ⊥ ∨ N = ZG ∨ N = QG ∨ N = SG ∨ N = ⊤ := by
  have SGn : SG.Normal := SGker ▸ inferInstance
  constructor
  · intro hN
    have M : (N.comap ι).Normal := hN.comap ι
    by_cases top : N.comap ι = ⊤
    · have le : SG ≤ N := by
        rintro _ ⟨y, rfl⟩
        exact (show y ∈ N.comap ι from top ▸ mem_top y)
      have h := relIndex_mul_index le
      rw [SGindex] at h
      rcases (Nat.dvd_prime Nat.prime_two).mp (Dvd.intro_left _ h) with e | e
      · exact Or.inr (Or.inr (Or.inr (Or.inr (index_eq_one.mp e))))
      · rw [e] at h
        have : SG.relIndex N = 1 := by omega
        exact Or.inr (Or.inr (Or.inr (Or.inl (le_antisymm (relIndex_eq_one.mp this) le))))
    · have MQ : N.comap ι ≤ Q := by
        rcases (normalS _).mp M with e | e | e | e
        · rw [e]; exact bot_le
        · rw [e]; exact ZleC.trans CleQ
        · rw [e]
        · exact absurd e top
      have le : N ≤ SG := by
        intro x hx
        by_contra hxS
        obtain ⟨g, hg⟩ := f6 x hxS
        apply hg
        have mem : x * ι g * x⁻¹ * (ι g)⁻¹ ∈ N := by
          have : x * ι g * x⁻¹ * (ι g)⁻¹ = x * (ι g * x⁻¹ * (ι g)⁻¹) := by group
          rw [this]
          exact mul_mem hx (hN.conj_mem _ (inv_mem hx) _)
        have memS : x * ι g * x⁻¹ * (ι g)⁻¹ ∈ SG := by
          have : ι g⁻¹ = (ι g)⁻¹ := map_inv ι g
          exact mul_mem (SGn.conj_mem _ ⟨g, rfl⟩ x) (this ▸ ⟨g⁻¹, rfl⟩)
        obtain ⟨y, hy⟩ := memS
        have y4 : y ^ 4 = 1 := MQ (show ι y ∈ N from hy ▸ mem)
        rw [← hy, ← map_pow, y4, map_one]
      have eN : N = (N.comap ι).map ι := (map_comap_eq_self le).symm
      rcases (normalS _).mp M with e | e | e | e
      · rw [e, Subgroup.map_bot] at eN; exact Or.inl eN
      · rw [e] at eN; exact Or.inr (Or.inl eN)
      · rw [e] at eN; exact Or.inr (Or.inr (Or.inl eN))
      · exact absurd e top
  · rintro (rfl | rfl | rfl | rfl | rfl)
    · infer_instance
    · exact ZGn
    · exact QGn
    · exact SGn
    · infer_instance

set_option maxRecDepth 100000 in
lemma g1 : ∀ a b : S3, ⁅a, b⁆ ^ 4 = 1 := by decide +kernel
set_option maxRecDepth 100000 in
lemma g2 : ∃ a b : S3, ¬(⁅a, b⁆ = 1 ∨ ⁅a, b⁆ = -1) := by decide +kernel
set_option maxRecDepth 100000 in
lemma g3 : ∀ a : S3, a ^ 4 = 1 → ∀ b : S3, b ^ 4 = 1 → ⁅a, b⁆ = 1 ∨ ⁅a, b⁆ = -1 := by
  decide +kernel
set_option maxRecDepth 100000 in
lemma g4 : ∃ a b : S3, a ^ 4 = 1 ∧ b ^ 4 = 1 ∧ ⁅a, b⁆ = -1 := by decide +kernel

def A0 : G3 := GeneralLinearGroup.mkOfDetNeZero !![1, 1; 0, 1] (by rw [det_fin_two_of]; decide)
def B0 : G3 := GeneralLinearGroup.mkOfDetNeZero !![0, 1; 1, 0] (by rw [det_fin_two_of]; decide)

lemma g5 : ⁅A0, B0⁆ ^ 4 ≠ 1 := by
  have key : ∃ c : S3, ⁅A0, B0⁆ = ι c ∧ c ^ 4 ≠ 1 := by
    have a : ((A0⁻¹ : G3) : Matrix (Fin 2) (Fin 2) (ZMod 3)) = !![1, -1; 0, 1] := by
      rw [coe_units_inv]
      apply inv_eq_right_inv
      change !![(1 : ZMod 3), 1; 0, 1] * !![1, -1; 0, 1] = 1
      decide
    have b : ((B0⁻¹ : G3) : Matrix (Fin 2) (Fin 2) (ZMod 3)) = !![0, 1; 1, 0] := by
      rw [coe_units_inv]
      apply inv_eq_right_inv
      change !![(0 : ZMod 3), 1; 1, 0] * !![0, 1; 1, 0] = 1
      decide
    let c : S3 := ⟨!![1, 1; 0, 1] * !![0, 1; 1, 0] * !![1, -1; 0, 1] * !![0, 1; 1, 0], by
      rw [det_fin_two]; decide⟩
    refine ⟨c, ?_, by decide⟩
    apply Units.ext
    rw [commutatorElement_def]
    simp only [Units.val_mul, a, b]
    rfl
  obtain ⟨c, e, h⟩ := key
  rw [e, ← map_pow]
  intro k
  exact h (ιinj (k.trans (map_one ι).symm))

lemma dS1 : commutator S3 = Q := by
  have le : commutator S3 ≤ Q := by
    rw [commutator_def, commutator_le]
    exact fun a _ b _ => g1 a b
  obtain ⟨a, b, h⟩ := g2
  have : ¬ commutator S3 ≤ Z := fun h' => by
    have : ⁅a, b⁆ ∈ commutator S3 := commutator_mem_commutator (mem_top a) (mem_top b)
    have := h' this
    rw [← centerS, center_two] at this
    exact h this
  exact le_antisymm le (Q_le _ inferInstance this)

lemma dQ : ⁅Q, Q⁆ = Z := by
  apply le_antisymm
  · rw [commutator_le]
    intro a ha b hb
    rw [← centerS, center_two]
    exact g3 a ha b hb
  · rw [Z, zpowers_le]
    obtain ⟨a, b, ha, hb, e⟩ := g4
    exact e ▸ commutator_mem_commutator ha hb

lemma dZ : ⁅Z, Z⁆ = ⊥ := by
  rw [commutator_eq_bot_iff_le_centralizer, ← centerS]
  exact center_le_centralizer _

lemma dG1 : commutator G3 = SG := by
  apply le_antisymm
  · rw [SGker]
    exact Group.Abelianization.commutator_le_ker _
  · have M : ((commutator G3).comap ι).Normal := inferInstance
    have Qle : QG ≤ commutator G3 := by
      rw [QG, ← dS1, commutator_def, commutator_def, map_commutator]
      exact commutator_mono le_top le_top
    have c : ⁅A0, B0⁆ ∈ commutator G3 := commutator_mem_commutator (mem_top _) (mem_top _)
    have cS : ⁅A0, B0⁆ ∈ SG := by
      rw [SGker]
      exact Group.Abelianization.commutator_le_ker _ c
    obtain ⟨y, hy⟩ := cS
    have top : (commutator G3).comap ι = ⊤ := by
      have Qle' : Q ≤ (commutator G3).comap ι := map_le_iff_le_comap.mp Qle
      have y4 : y ∉ Q := fun h => by
        apply g5
        rw [← hy, ← map_pow, (memQ y).mp h, map_one]
      have ym : y ∈ (commutator G3).comap ι := show ι y ∈ commutator G3 from hy ▸ c
      rcases (normalS _).mp M with e | e | e | e
      · rw [e] at ym; exact absurd (mem_bot.mp ym ▸ one_mem Q) y4
      · rw [e] at ym; exact absurd ((ZleC.trans CleQ) ym) y4
      · rw [e] at ym; exact absurd ym y4
      · exact e
    rintro _ ⟨z, rfl⟩
    exact (show z ∈ (commutator G3).comap ι from top ▸ mem_top z)

/-- A step of a series: `K` is normal in `H` with index the prime `p`. -/
lemma step {G : Type} [Group G] {H K : Subgroup G} (le : K ≤ H) (n : (K.subgroupOf H).Normal)
    (p : ℕ) [Fact p.Prime] (c : Nat.card H = p * Nat.card K) [Finite G] :
    FactorHas (fun R _ => Nonempty (R ≃* Multiplicative (ZMod p))) H K := by
  refine ⟨n, ?_⟩
  have h : Nat.card (H ⧸ K.subgroupOf H) = p := by
    have h1 := (K.subgroupOf H).index_mul_card
    rw [Nat.card_congr (subgroupOfEquivOfLe le).toEquiv, c] at h1
    exact Nat.eq_of_mul_eq_mul_right Nat.card_pos h1
  have : IsCyclic (Factor H K) := isCyclic_of_prime_card h
  refine ⟨mulEquivOfCyclicCardEq ?_⟩
  rw [show Nat.card (Factor H K) = p from h, Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]

lemma nZ_S (H : Subgroup S3) : (Z.subgroupOf H).Normal := by
  have : Z.Normal := by rw [← centerS]; infer_instance
  infer_instance

lemma CnQ : (C.subgroupOf Q).Normal := by
  apply normal_of_index_eq_two
  change C.relIndex Q = 2
  have h := Arche.Lessons.GroupSeries.CyclicCompositionSeries.relIndex_mul_card CleQ
  rw [cardC, cardQ] at h
  omega

def fS : ℕ → Subgroup S3 := fun i => [⊤, Q, C, Z, ⊥].getD i ⊥

def seriesS : Series S3 :=
  mkSeries 4 fS rfl rfl (fun i hi => by
    interval_cases i
    · exact le_top
    · exact CleQ
    · exact ZleC
    · exact bot_le)

lemma tS (i : ℕ) (h : i ≤ 4) : tm seriesS i = fS i := tm_mkSeries h

def qS : List ℕ := [3, 2, 2, 2]

lemma factS : ∀ (i : ℕ) (hi : i < qS.length),
    FactorHas (fun R _ => Nonempty (R ≃* Multiplicative (ZMod qS[i])))
      (tm seriesS i) (tm seriesS (i + 1)) := by
  intro i hi
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hi' : i < 4 := hi
  rw [tS _ (by omega), tS _ (by omega)]
  interval_cases i
  · exact step (H := ⊤) (K := Q) le_top ((normalS Q).mpr (by tauto) |>.subgroupOf _) 3
      (by rw [card_top, cardS, cardQ])
  · exact step CleQ CnQ 2 (by rw [cardQ, cardC])
  · exact step ZleC (nZ_S C) 2 (by rw [cardC, cardZ])
  · exact step (H := Z) (K := ⊥) bot_le (by infer_instance) 2 (by rw [cardZ, card_bot])

def fG : ℕ → Subgroup G3 := fun i => [⊤, SG, QG, CG, ZG, ⊥].getD i ⊥

def seriesG : Series G3 :=
  mkSeries 5 fG rfl rfl (fun i hi => by
    interval_cases i
    · exact le_top
    · change QG ≤ SG
      rintro _ ⟨x, _, rfl⟩
      exact ⟨x, rfl⟩
    · exact map_mono CleQ
    · exact map_mono ZleC
    · exact bot_le)

lemma tG (i : ℕ) (h : i ≤ 5) : tm seriesG i = fG i := tm_mkSeries h

def qG : List ℕ := [2, 3, 2, 2, 2]

lemma factG : ∀ (i : ℕ) (hi : i < qG.length),
    FactorHas (fun R _ => Nonempty (R ≃* Multiplicative (ZMod qG[i])))
      (tm seriesG i) (tm seriesG (i + 1)) := by
  intro i hi
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hi' : i < 5 := hi
  rw [tG _ (by omega), tG _ (by omega)]
  have cS : Nat.card SG = 24 := by
    rw [SG, ← Nat.card_congr (MonoidHom.ofInjective ιinj).toEquiv, cardS]
  have cQ : Nat.card QG = 8 := (cardmap Q).trans cardQ
  have cC : Nat.card CG = 4 := (cardmap C).trans cardC
  have cZ : Nat.card ZG = 2 := (cardmap Z).trans cardZ
  have SGn : SG.Normal := SGker ▸ inferInstance
  have QS : QG ≤ SG := by
    rintro _ ⟨x, _, rfl⟩
    exact ⟨x, rfl⟩
  interval_cases i
  · exact step (H := ⊤) (K := SG) le_top (SGn.subgroupOf _) 2 (by rw [card_top, cardG, cS])
  · exact step QS (QGn.subgroupOf _) 3 (by rw [cS, cQ])
  · refine step (H := QG) (K := CG) (map_mono CleQ) ?_ 2 (by rw [cQ, cC])
    apply normal_of_index_eq_two
    change CG.relIndex QG = 2
    have h := Arche.Lessons.GroupSeries.CyclicCompositionSeries.relIndex_mul_card
      (show CG ≤ QG from map_mono CleQ)
    rw [cC, cQ] at h
    omega
  · exact step (H := CG) (K := ZG) (map_mono ZleC) (ZGn.subgroupOf _) 2 (by rw [cC, cZ])
  · exact step (H := ZG) (K := ⊥) bot_le (by infer_instance) 2 (by rw [cZ, card_bot])

lemma simpleFactors {G : Type} [Group G] (S : Series G) (q : List ℕ) (len : S.length = q.length)
    (prime : ∀ r ∈ q, r.Prime)
    (fac : ∀ (i : ℕ) (hi : i < q.length),
      FactorHas (fun R _ => Nonempty (R ≃* Multiplicative (ZMod q[i]))) (tm S i) (tm S (i + 1))) :
    S.IsComposition := by
  apply factorsHave_iff.2
  intro i hi
  obtain ⟨n, ⟨e⟩⟩ := fac i (len ▸ hi)
  refine ⟨n, ?_⟩
  have : Fact (q[i]'(len ▸ hi)).Prime := ⟨prime _ (List.getElem_mem _)⟩
  have : IsSimpleGroup (Multiplicative (ZMod (q[i]'(len ▸ hi)))) :=
    isSimpleGroup_of_prime_card (p := q[i]'(len ▸ hi))
      (by rw [Nat.card_congr Multiplicative.toAdd, Nat.card_zmod])
  exact e.isSimpleGroup

lemma compS : seriesS.IsComposition :=
  simpleFactors seriesS qS rfl (by decide) factS

lemma compG : seriesG.IsComposition :=
  simpleFactors seriesG qG rfl (by decide) factG

lemma centerG : center G3 = Z.map toGL := by
  ext x
  constructor
  · intro hx
    have comm : ∀ y : G3, y * x = x * y := Subgroup.mem_center_iff.mp hx
    have xS : x ∈ SG := by
      by_contra h
      obtain ⟨g, hg⟩ := f6 x h
      apply hg
      rw [← comm (ι g), mul_inv_cancel_right, mul_inv_cancel, one_pow]
    obtain ⟨y, rfl⟩ := xS
    refine ⟨y, ?_, rfl⟩
    change y ∈ Z
    rw [← centerS, Subgroup.mem_center_iff]
    intro b
    apply ιinj
    rw [map_mul, map_mul]
    exact comm (ι b)
  · rintro ⟨y, hy, rfl⟩
    have hy' : y ∈ center S3 := centerS ▸ hy
    rcases (center_two _ y).mp hy' with rfl | rfl
    · rw [map_one]; exact one_mem _
    · have : ι (-1) = -1 := by
        apply Units.ext
        rfl
      rw [this, Subgroup.mem_center_iff]
      intro b
      rw [mul_neg, mul_one, neg_mul, one_mul]

set_option maxRecDepth 100000 in
lemma involution : ∀ x : S3, (x ^ 2 = 1 ∧ x ≠ 1) ↔ x = -1 := by decide +kernel

/-- x.grp.linear.psl-simple.11.solution -/
theorem psl11 :
    center G3 = Z.map toGL ∧ (∀ x : S3, orderOf x = 2 ↔ x = -1) ∧
    center S3 = Z ∧ Z = zpowers (-1) ∧ Q = commutator S3 ∧ (∀ x : S3, x ∈ Q ↔ x ^ 4 = 1) ∧
    (∀ N : Subgroup S3, N.Normal ↔ N = ⊥ ∨ N = Z ∨ N = Q ∨ N = ⊤) ∧
    (Nat.card (⊥ : Subgroup S3) = 1 ∧ Nat.card Z = 2 ∧ Nat.card Q = 8 ∧ Nat.card S3 = 24) ∧
    (∀ N : Subgroup G3, N.Normal ↔ N = ⊥ ∨ N = Z.map toGL ∨ N = Q.map toGL ∨
      N = (toGL : S3 →* G3).range ∨ N = ⊤) ∧
    (Nat.card (⊥ : Subgroup G3) = 1 ∧ Nat.card (Z.map (toGL : S3 →* G3)) = 2 ∧
      Nat.card (Q.map (toGL : S3 →* G3)) = 8 ∧ Nat.card (toGL : S3 →* G3).range = 24 ∧
      Nat.card G3 = 48) ∧
    (Subgroup.derivedSeries S3 1 = Q ∧ Subgroup.derivedSeries S3 2 = Z ∧ Subgroup.derivedSeries S3 3 = ⊥ ∧
      Subgroup.derivedSeries S3 2 ≠ ⊥) ∧
    (Subgroup.derivedSeries G3 1 = (toGL : S3 →* G3).range ∧ Subgroup.derivedSeries G3 2 = Q.map toGL ∧
      Subgroup.derivedSeries G3 3 = Z.map toGL ∧ Subgroup.derivedSeries G3 4 = ⊥ ∧ Subgroup.derivedSeries G3 3 ≠ ⊥) ∧
    (∃ C : Subgroup S3, (∃ x : S3, ((x : Matrix (Fin 2) (Fin 2) (ZMod 3))).trace = 0 ∧
        C = zpowers x) ∧ Nat.card C = 4 ∧ C.relIndex Q = 2 ∧ ¬ C.Normal ∧
      (∃ S : Series S3, S.IsComposition ∧ S.length = 4 ∧ tm S 0 = ⊤ ∧ tm S 1 = Q ∧ tm S 2 = C ∧
        tm S 3 = Z ∧ tm S 4 = ⊥ ∧ ∀ (i : ℕ) (hi : i < [3, 2, 2, 2].length),
        FactorHas (fun R _ => Nonempty (R ≃* Multiplicative (ZMod [3, 2, 2, 2][i])))
          (tm S i) (tm S (i + 1))) ∧
      (∃ S : Series G3, S.IsComposition ∧ S.length = 5 ∧ tm S 0 = ⊤ ∧
        tm S 1 = (toGL : S3 →* G3).range ∧ tm S 2 = Q.map toGL ∧ tm S 3 = C.map toGL ∧
        tm S 4 = Z.map toGL ∧ tm S 5 = ⊥ ∧ ∀ (i : ℕ) (hi : i < [2, 3, 2, 2, 2].length),
        FactorHas (fun R _ => Nonempty (R ≃* Multiplicative (ZMod [2, 3, 2, 2, 2][i])))
          (tm S i) (tm S (i + 1)))) := by
  have cS : Nat.card SG = 24 := by
    rw [SG, ← Nat.card_congr (MonoidHom.ofInjective ιinj).toEquiv, cardS]
  have s1 : Subgroup.derivedSeries S3 1 = Q := by rw [Subgroup.derivedSeries_one, dS1]
  have s2 : Subgroup.derivedSeries S3 2 = Z := by rw [Subgroup.derivedSeries_succ, s1, dQ]
  have s3 : Subgroup.derivedSeries S3 3 = ⊥ := by rw [Subgroup.derivedSeries_succ, s2, dZ]
  have Zne : Z ≠ ⊥ := fun h => by
    have := cardZ; rw [h, card_bot] at this; omega
  have t1 : Subgroup.derivedSeries G3 1 = SG := by rw [Subgroup.derivedSeries_one, dG1]
  have SGmap : SG = (⊤ : Subgroup S3).map ι := MonoidHom.range_eq_map ι
  have t2 : Subgroup.derivedSeries G3 2 = QG := by
    rw [Subgroup.derivedSeries_succ, t1, SGmap, ← map_commutator, ← commutator_def, dS1, QG]
  have t3 : Subgroup.derivedSeries G3 3 = ZG := by
    rw [Subgroup.derivedSeries_succ, t2, QG, ← map_commutator, dQ, ZG]
  have t4 : Subgroup.derivedSeries G3 4 = ⊥ := by
    rw [Subgroup.derivedSeries_succ, t3, ZG, ← map_commutator, dZ, Subgroup.map_bot]
  have inv : ∀ x : S3, orderOf x = 2 ↔ x = -1 := fun x => by
    have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    rw [orderOf_eq_prime_iff, involution]
  refine ⟨centerG, inv, centerS, rfl, dS1.symm, memQ, normalS, ⟨card_bot, cardZ, cardQ, cardS⟩, normalG,
    ⟨card_bot, (cardmap Z).trans cardZ, (cardmap Q).trans cardQ, cS, cardG⟩,
    ⟨s1, s2, s3, s2 ▸ Zne⟩, ⟨t1, t2, t3, t4, ?_⟩, C, ⟨I3, ?_, rfl⟩, cardC, ?_, ?_, ?_, ?_⟩
  · rw [t3]
    intro h
    have : Nat.card ZG = 2 := (cardmap Z).trans cardZ
    rw [h, card_bot] at this
    omega
  · change trace (!![0, -1; 1, 0] : Matrix (Fin 2) (Fin 2) (ZMod 3)) = 0
    simp [trace_fin_two]
  · have h := Arche.Lessons.GroupSeries.CyclicCompositionSeries.relIndex_mul_card CleQ
    rw [cardC, cardQ] at h
    omega
  · intro h
    have key : ∃ g : S3, g * I3 * g⁻¹ ∉ ({1, I3, I3 ^ 2, I3 ^ 3} : Finset S3) := by decide +kernel
    obtain ⟨g, hg⟩ := key
    apply hg
    have m := h.conj_mem I3 (mem_zpowers I3) g
    have o : orderOf I3 = 4 := by rw [← Nat.card_zpowers]; exact cardC
    have fin : IsOfFinOrder I3 := isOfFinOrder_of_finite _
    rw [C, fin.mem_zpowers_iff_mem_range_orderOf, o] at m
    simp [Finset.range_add_one, eq_comm] at m ⊢
    tauto
  · refine ⟨seriesS, compS, rfl, ?_, ?_, ?_, ?_, ?_, factS⟩
    all_goals (rw [tS _ (by omega)]; rfl)
  · refine ⟨seriesG, compG, rfl, ?_, ?_, ?_, ?_, ?_, ?_, factG⟩
    all_goals (rw [tG _ (by omega)]; rfl)

/-! ### Exercise 12 -/


abbrev Cy (p : ℕ) := Multiplicative (ZMod p)

lemma cardCy (p : ℕ) : Nat.card (Cy p) = p := by
  rw [Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]

/-- The factor `H / K` is `Q0` or cyclic of prime order. -/
def Kind (Q0 : Type) [Group Q0] {G : Type} [Group G] (H K : Subgroup G) : Prop :=
  FactorHas (fun R _ => Nonempty (R ≃* Q0) ∨ ∃ p : ℕ, p.Prime ∧ Nonempty (R ≃* Cy p)) H K

/-- The factors of the composition series `S`: `b` copies of `Q0`, `a p` copies of `C_p`, nothing
else. -/
def Shape (Q0 : Type) [Group Q0] {G : Type} [Group G] (S : Series G) (a : ℕ → ℕ) (b : ℕ) : Prop :=
  (∀ i < S.length, Kind Q0 (tm S i) (tm S (i + 1))) ∧
    (∀ p : ℕ, p.Prime → Arche.Lessons.GroupSeries.JordanHolder.multiplicity S (Cy p) = a p) ∧ Arche.Lessons.GroupSeries.JordanHolder.multiplicity S Q0 = b

def Has (Q0 : Type) [Group Q0] (G : Type) [Group G] (a : ℕ → ℕ) (b : ℕ) : Prop :=
  ∃ S : Series G, S.IsComposition ∧ Shape Q0 S a b

lemma mult_eq {G : Type} [Group G] (S : Series G) (R : Type) [Group R] :
    Arche.Lessons.GroupSeries.JordanHolder.multiplicity S R = Nat.card {i : Fin S.length //
      FactorHas (fun X _ => Nonempty (X ≃* R)) (tm S i) (tm S (i + 1))} := by
  change Nat.card {i : Fin S.length // FactorHas (fun X _ => Nonempty (X ≃* R))
      (S.term i.castSucc) (S.term i.succ)} = _
  exact Nat.card_congr (Equiv.subtypeEquivRight fun i => by rw [term_castSucc, term_succ])

lemma has_iso {G G' : Type} [Group G] [Group G'] {H K : Subgroup G} {H' K' : Subgroup G'}
    (h : FactorIso H K H' K') (R : Type) [Group R] :
    FactorHas (fun X _ => Nonempty (X ≃* R)) H K ↔
      FactorHas (fun X _ => Nonempty (X ≃* R)) H' K' :=
  ⟨factorHas_of_iso (fun _ _ _ _ ⟨e⟩ ⟨f⟩ => ⟨e.symm.trans f⟩) h,
    factorHas_of_iso (fun _ _ _ _ ⟨e⟩ ⟨f⟩ => ⟨e.symm.trans f⟩) (factorIso_symm h)⟩

lemma kind_iso (Q0 : Type) [Group Q0] {G G' : Type} [Group G] [Group G'] {H K : Subgroup G}
    {H' K' : Subgroup G'} (h : FactorIso H K H' K') (k : Kind Q0 H K) : Kind Q0 H' K' := by
  refine factorHas_of_iso (fun _ _ _ _ ⟨e⟩ k => ?_) h k
  rcases k with ⟨⟨f⟩⟩ | ⟨p, hp, ⟨f⟩⟩
  · exact Or.inl ⟨e.symm.trans f⟩
  · exact Or.inr ⟨p, hp, ⟨e.symm.trans f⟩⟩

lemma shape_of_equiv (Q0 : Type) [Group Q0] {G G' : Type} [Group G] [Group G'] (S : Series G)
    (T : Series G') (σ : Fin S.length ≃ Fin T.length)
    (h : ∀ i : Fin S.length, FactorIso (tm S i) (tm S (i + 1)) (tm T (σ i)) (tm T (σ i + 1)))
    (a : ℕ → ℕ) (b : ℕ) (hS : Shape Q0 S a b) : Shape Q0 T a b := by
  have m : ∀ (R : Type) [Group R], Arche.Lessons.GroupSeries.JordanHolder.multiplicity T R = Arche.Lessons.GroupSeries.JordanHolder.multiplicity S R := by
    intro R _
    rw [mult_eq, mult_eq]
    exact (Nat.card_congr (σ.subtypeEquiv fun i => has_iso (h i) R)).symm
  refine ⟨fun j hj => ?_, fun p hp => (m _).trans (hS.2.1 p hp), (m _).trans hS.2.2⟩
  have := kind_iso Q0 (h (σ.symm ⟨j, hj⟩)) (hS.1 _ (σ.symm ⟨j, hj⟩).2)
  rwa [σ.apply_symm_apply] at this

lemma has_transport (Q0 : Type) [Group Q0] {G G' : Type} [Group G] [Group G'] (e : G ≃* G')
    {a : ℕ → ℕ} {b : ℕ} (h : Has Q0 G a b) : Has Q0 G' a b := by
  obtain ⟨S, hc, hs⟩ := h
  refine ⟨transport S e, transport_factorsHave (fun _ _ _ _ ⟨f⟩ s => by
    have := s
    exact f.symm.isSimpleGroup) hc e, ?_⟩
  exact shape_of_equiv Q0 S (transport S e) (Equiv.refl _)
    (fun i => transport_factor (isSubnormal_of_factorsHave hc) e i.2) a b hs

lemma has_extension (Q0 : Type) [Group Q0] {G : Type} [Group G] (N : Subgroup G) [N.Normal]
    {a a' : ℕ → ℕ} {b b' : ℕ} (hN : Has Q0 N a b) (hQ : Has Q0 (G ⧸ N) a' b') :
    Has Q0 G (fun p => a' p + a p) (b' + b) := by
  obtain ⟨T, tc, ts⟩ := hN
  obtain ⟨Q, qc, qs⟩ := hQ
  have qsub := isSubnormal_of_factorsHave qc
  have tsub := isSubnormal_of_factorsHave tc
  refine ⟨splice Q T, splice_factorsHave (fun _ _ _ _ ⟨f⟩ s => by
    have := s
    exact f.symm.isSimpleGroup) qc tc, ?_⟩
  have m : ∀ (R : Type) [Group R], Arche.Lessons.GroupSeries.JordanHolder.multiplicity (splice Q T) R =
      Arche.Lessons.GroupSeries.JordanHolder.multiplicity Q R + Arche.Lessons.GroupSeries.JordanHolder.multiplicity T R := by
    intro R _
    rw [mult_eq, mult_eq, mult_eq, ← Nat.card_sum]
    have len : (splice Q T).length = Q.length + T.length := rfl
    refine Nat.card_congr (((finSumFinEquiv.trans (finCongr len.symm)).subtypeEquiv
      (q := fun i : Fin (splice Q T).length =>
        FactorHas (fun X _ => Nonempty (X ≃* R)) (tm (splice Q T) i) (tm (splice Q T) (i + 1)))
      (p := Sum.elim
        (fun i : Fin Q.length => FactorHas (fun X _ => Nonempty (X ≃* R)) (tm Q i) (tm Q (i + 1)))
        (fun j : Fin T.length => FactorHas (fun X _ => Nonempty (X ≃* R)) (tm T j) (tm T (j + 1))))
      fun x => ?_).symm.trans (Equiv.subtypeSum))
    rcases x with i | j
    · exact (has_iso (splice_factor_left qsub T i.2) R).symm
    · exact (has_iso (splice_factor_right Q tsub j.2) R).symm
  refine ⟨splice_forall (p := fun i => Kind Q0 (tm (splice Q T) i) (tm (splice Q T) (i + 1)))
    (fun i h => kind_iso Q0 (factorIso_symm (splice_factor_left qsub T h)) (qs.1 i h))
    (fun j h => kind_iso Q0 (factorIso_symm (splice_factor_right Q tsub h)) (ts.1 j h)),
    fun p hp => ?_, ?_⟩
  · rw [m, qs.2.1 p hp, ts.2.1 p hp]
  · rw [m, qs.2.2, ts.2.2]

lemma count_get (p : ℕ) : ∀ q : List ℕ, Nat.card {i : Fin q.length // q[i] = p} = q.count p := by
  intro q
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype, Finset.card_filter]
  induction q with
  | nil => simp
  | cons x q ih =>
      change (∑ i : Fin (q.length + 1), if (x :: q)[i] = p then 1 else 0) = _
      rw [Fin.sum_univ_succ, List.count_cons]
      simp only [Fin.getElem_fin, Fin.val_zero, List.getElem_cons_zero, Fin.val_succ,
        List.getElem_cons_succ, beq_iff_eq] at ih ⊢
      rw [ih, add_comm]
      congr 1

/-- A composition series whose factors are cyclic of the prime orders in `q`. -/
lemma shape_of_list (Q0 : Type) [Group Q0] (h0 : ¬ (Nat.card Q0).Prime) {G : Type} [Group G]
    (S : Series G) (q : List ℕ) (len : S.length = q.length) (prime : ∀ r ∈ q, r.Prime)
    (fac : ∀ (i : ℕ) (hi : i < q.length),
      FactorHas (fun R _ => Nonempty (R ≃* Cy q[i])) (tm S i) (tm S (i + 1))) :
    Shape Q0 S (fun p => q.count p) 0 := by
  have qp : ∀ (i : ℕ) (hi : i < q.length), (q[i]).Prime := fun i hi =>
    prime _ (List.getElem_mem _)
  refine ⟨fun i hi => ?_, fun p hp => ?_, ?_⟩
  · obtain ⟨n, ⟨e⟩⟩ := fac i (len ▸ hi)
    exact ⟨n, Or.inr ⟨_, qp i (len ▸ hi), ⟨e⟩⟩⟩
  · change _ = q.count p
    rw [mult_eq, ← count_get p q]
    refine Nat.card_congr ((finCongr len).subtypeEquiv fun i => ?_)
    have hi : (i : ℕ) < q.length := len ▸ i.2
    obtain ⟨n, ⟨e⟩⟩ := fac i hi
    change _ ↔ q[(i : ℕ)] = p
    constructor
    · rintro ⟨_, ⟨f⟩⟩
      have := Nat.card_congr (e.symm.trans f).toEquiv
      rwa [cardCy, cardCy] at this
    · rintro rfl
      exact ⟨n, ⟨e⟩⟩
  · rw [mult_eq]
    refine Nat.card_eq_zero.mpr (Or.inl ⟨fun ⟨i, h⟩ => ?_⟩)
    have hi : (i : ℕ) < q.length := len ▸ i.2
    obtain ⟨n, ⟨e⟩⟩ := fac i hi
    obtain ⟨_, ⟨f⟩⟩ := h
    have := Nat.card_congr (e.symm.trans f).toEquiv
    rw [cardCy] at this
    exact h0 (this ▸ qp i hi)

lemma has_cyclic (Q0 : Type) [Group Q0] (h0 : ¬ (Nat.card Q0).Prime) (G : Type) [Group G]
    [IsCyclic G] [Finite G] : Has Q0 G (fun p => (Nat.card G).factorization p) 0 := by
  let q := (Nat.card G).primeFactorsList
  have prime : ∀ r ∈ q, r.Prime := fun r hr => Nat.prime_of_mem_primeFactorsList hr
  have hq : Arche.Lessons.GroupSeries.CyclicCompositionSeries.IsFactorisation G q :=
    ⟨prime, Nat.prod_primeFactorsList Nat.card_pos.ne'⟩
  obtain ⟨S, hc, ar, fac⟩ := Arche.Lessons.GroupSeries.CyclicCompositionSeries.exists_series hq
  refine ⟨S, hc, ?_⟩
  have h := shape_of_list Q0 h0 S q ar.1 prime fac
  have e : (fun p => q.count p) = fun p => (Nat.card G).factorization p := by
    funext p
    exact Nat.primeFactorsList_count_eq
  rwa [e] at h

lemma has_simple (Q0 : Type) [Group Q0] [IsSimpleGroup Q0] (h0 : ¬ (Nat.card Q0).Prime) :
    Has Q0 Q0 (fun _ => 0) 1 := by
  have f : FactorHas (fun R _ => Nonempty (R ≃* Q0)) (tm (oneStep Q0) 0) (tm (oneStep Q0) 1) := by
    rw [tm_zero, tm_oneStep_one]
    refine ⟨inferInstance, ⟨?_⟩⟩
    have b : (⊥ : Subgroup Q0).subgroupOf ⊤ = ⊥ := bot_subgroupOf _
    exact (QuotientGroup.quotientMulEquivOfEq b).trans
      (QuotientGroup.quotientBot.trans Subgroup.topEquiv)
  have fi : ∀ i < (oneStep Q0).length,
      FactorHas (fun R _ => Nonempty (R ≃* Q0)) (tm (oneStep Q0) i) (tm (oneStep Q0) (i + 1)) := by
    intro i hi
    obtain rfl : i = 0 := Nat.lt_one_iff.mp hi
    exact f
  have comp : (oneStep Q0).IsComposition := by
    apply factorsHave_iff.2
    intro i hi
    obtain ⟨n, ⟨e⟩⟩ := fi i hi
    exact ⟨n, e.isSimpleGroup⟩
  refine ⟨oneStep Q0, comp, fun i hi => ?_, fun p hp => ?_, ?_⟩
  · obtain ⟨n, e⟩ := fi i hi
    exact ⟨n, Or.inl e⟩
  · rw [mult_eq]
    refine Nat.card_eq_zero.mpr (Or.inl ⟨fun ⟨i, h⟩ => ?_⟩)
    obtain ⟨_, ⟨e⟩⟩ := fi i i.2
    obtain ⟨_, ⟨g⟩⟩ := h
    have := Nat.card_congr (e.symm.trans g).toEquiv
    rw [cardCy] at this
    exact h0 (this ▸ hp)
  · rw [mult_eq]
    have : ∀ i : Fin (oneStep Q0).length, FactorHas (fun R _ => Nonempty (R ≃* Q0))
        (tm (oneStep Q0) i) (tm (oneStep Q0) (i + 1)) := fun i => fi i i.2
    rw [Nat.card_congr (Equiv.subtypeUnivEquiv this), Nat.card_eq_fintype_card, Fintype.card_fin]
    rfl

/-- Every composition series has the shape found for one of them (Jordan–Hölder). -/
lemma every (Q0 : Type) [Group Q0] {G : Type} [Group G] [Finite G] {a : ℕ → ℕ} {b : ℕ}
    (h : Has Q0 G a b) :
    (∃ S : Series G, S.IsComposition) ∧ ∀ T : Series G, T.IsComposition → Shape Q0 T a b := by
  obtain ⟨S, hc, hs⟩ := h
  refine ⟨⟨S, hc⟩, fun T tc => ?_⟩
  obtain ⟨σ, hσ⟩ := (Arche.Lessons.GroupSeries.JordanHolder.by_order S T hc tc).equivalent
  refine shape_of_equiv Q0 S T σ (fun i => ?_) a b hs
  have := hσ i
  rwa [term_castSucc, term_succ, term_castSucc, term_succ] at this

lemma psl_not_prime (n : ℕ) (F : Type) [Field F] (hn : 2 ≤ n) (good : Shared.Good n F) :
    ¬ (Nat.card PSL(n, F)).Prime := by
  intro h
  have := Shared.simple hn good
  have : Fact (Nat.card PSL(n, F)).Prime := ⟨h⟩
  have cyc : IsCyclic PSL(n, F) := isCyclic_of_prime_card rfl
  have bot : commutator PSL(n, F) = ⊥ := by
    rw [commutator_eq_bot_iff_center_eq_top, eq_top_iff]
    intro x _
    exact mem_center_iff.mpr fun y =>
      (IsCyclic.isMulCommutative (α := PSL(n, F))).is_comm.comm y x
  have top : commutator PSL(n, F) = ⊤ := by
    have sur := QuotientGroup.mk'_surjective (center SL(n, F))
    have := map_commutator_eq (G := SL(n, F)) (QuotientGroup.mk' (center SL(n, F)))
    rw [Shared.perfect hn good, map_top_of_surjective _ sur, MonoidHom.range_eq_top.mpr sur] at this
    exact this.symm
  rw [bot] at top
  exact bot_ne_top top

lemma det_sur (n : ℕ) (F : Type) [Field F] (hn : 0 < n) :
    Function.Surjective (GeneralLinearGroup.det : GL (Fin n) F →* Fˣ) := by
  intro u
  let i : Fin n := ⟨0, hn⟩
  have d : det (diagonal (Function.update (1 : Fin n → F) i u)) = u := by
    rw [det_diagonal, Finset.prod_update_of_mem (Finset.mem_univ i)]
    simp
  refine ⟨GeneralLinearGroup.mkOfDetNeZero _ (d ▸ u.ne_zero), Units.ext ?_⟩
  exact d

lemma has_gl (n : ℕ) (F : Type) [Field F] [Finite F] (hn : 2 ≤ n) (good : Shared.Good n F) :
    Has PSL(n, F) (GL (Fin n) F)
      (fun p => (Nat.card F - 1).factorization p + (n.gcd (Nat.card F - 1)).factorization p) 1 := by
  have np := psl_not_prime n F hn good
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  have : IsSimpleGroup PSL(n, F) := Shared.simple hn good
  have cz : Nat.card (center SL(n, F)) = n.gcd (Nat.card F - 1) :=
    ((Arche.Lessons.CertFour.LinBasics.Centre.byTransvections F n (by omega)).2.2 inferInstance).2
  have cyc : IsCyclic (center SL(n, F)) := by
    obtain ⟨e⟩ := InfiniteFields.center_root (n := n) F hn
    have : NeZero n := ⟨by omega⟩
    exact isCyclic_of_surjective e.symm e.symm.surjective
  have hz := has_cyclic PSL(n, F) np (center SL(n, F))
  rw [cz] at hz
  have hsl := has_extension PSL(n, F) (center SL(n, F)) hz (has_simple PSL(n, F) np)
  let D := (GeneralLinearGroup.det : GL (Fin n) F →* Fˣ)
  have sur : Function.Surjective D := det_sur n F (by omega)
  have k : (toGL : SL(n, F) →* GL (Fin n) F).range = D.ker := range_toGL_eq_ker_det
  let e1 : SL(n, F) ≃* D.ker :=
    (MonoidHom.ofInjective toGL_injective).trans (MulEquiv.subgroupCongr k)
  have hN := has_transport PSL(n, F) e1 hsl
  have hF := has_cyclic PSL(n, F) np Fˣ
  rw [Nat.card_units] at hF
  have hQ := has_transport PSL(n, F) (QuotientGroup.quotientKerEquivOfSurjective D sur).symm hF
  have h := has_extension PSL(n, F) D.ker hN hQ
  have e : (fun p => (Nat.card F - 1).factorization p +
      (0 + (n.gcd (Nat.card F - 1)).factorization p)) =
      fun p => (Nat.card F - 1).factorization p + (n.gcd (Nat.card F - 1)).factorization p := by
    funext p
    rw [zero_add]
  rw [e] at h
  exact h

lemma psl_card (n : ℕ) (F : Type) [Field F] [Finite F] (hn : 2 ≤ n) (q m : ℕ) (hq : Nat.card F = q)
    (h : Orders.ord n q = m) : Nat.card PSL(n, F) = m := by
  rw [(Orders.formula F hn).2, hq, h]

lemma gl23 : Has PSL(2, ZMod 5) G3 (fun p => qG.count p) 0 := by
  have : Fact (Nat.Prime 5) := ⟨by norm_num⟩
  have np := psl_not_prime 2 (ZMod 5) le_rfl (by intro _; simp)
  exact ⟨seriesG, compG, shape_of_list _ np seriesG qG rfl (by decide) factG⟩

/-- x.grp.linear.psl-simple.12.solution -/
theorem psl12 :
    (∀ (n : ℕ) (F : Type) [Field F] [Finite F], 2 ≤ n → Shared.Good n F →
      (GeneralLinearGroup.det : GL (Fin n) F →* Fˣ).ker = (toGL : SL(n, F) →* GL (Fin n) F).range ∧
      Function.Surjective (GeneralLinearGroup.det : GL (Fin n) F →* Fˣ) ∧
      IsCyclic Fˣ ∧ Nat.card Fˣ = Nat.card F - 1 ∧ IsCyclic (center SL(n, F)) ∧
      Nat.card (center SL(n, F)) = n.gcd (Nat.card F - 1) ∧ IsSimpleGroup PSL(n, F) ∧
      (∃ S : Series (GL (Fin n) F), S.IsComposition) ∧
      ∀ S : Series (GL (Fin n) F), S.IsComposition → Shape PSL(n, F) S
        (fun p => (Nat.card F - 1).factorization p + (n.gcd (Nat.card F - 1)).factorization p) 1) ∧
    (∀ (F : Type) [Field F] [Finite F], Nat.card F = 5 →
      Nat.card PSL(2, F) = 60 ∧ Nat.card (GL (Fin 2) F) = 480 ∧
      ∀ S : Series (GL (Fin 2) F), S.IsComposition →
        Shape PSL(2, F) S (fun p => if p = 2 then 3 else 0) 1) ∧
    (∀ (F : Type) [Field F] [Finite F], Nat.card F = 9 →
      Nat.card PSL(2, F) = 360 ∧ Nat.card (GL (Fin 2) F) = 5760 ∧
      ∀ S : Series (GL (Fin 2) F), S.IsComposition →
        Shape PSL(2, F) S (fun p => if p = 2 then 4 else 0) 1) ∧
    (∀ (F : Type) [Field F] [Finite F], Nat.card F = 4 →
      Nat.card PSL(3, F) = 20160 ∧ Nat.card (GL (Fin 3) F) = 181440 ∧
      ∀ S : Series (GL (Fin 3) F), S.IsComposition →
        Shape PSL(3, F) S (fun p => if p = 3 then 2 else 0) 1) ∧
    (∀ (F : Type) [Field F] [Finite F], Nat.card F = 2 →
      Nat.card PSL(3, F) = 168 ∧ Nonempty (PSL(3, F) ≃* GL (Fin 3) F) ∧
      ∀ S : Series (GL (Fin 3) F), S.IsComposition →
        Shape PSL(3, F) S (fun _ => 0) 1) ∧
    (¬ IsSimpleGroup PSL(2, ZMod 3) ∧ Group.IsSolvable (GL (Fin 2) (ZMod 3)) ∧
      (∃ S : Series (GL (Fin 2) (ZMod 3)), S.IsComposition) ∧
      ∀ S : Series (GL (Fin 2) (ZMod 3)), S.IsComposition →
        (∀ i < S.length, FactorHas (fun R _ => ∃ p : ℕ, (p = 2 ∨ p = 3) ∧ Nonempty (R ≃* Cy p))
          (tm S i) (tm S (i + 1))) ∧
        Arche.Lessons.GroupSeries.JordanHolder.multiplicity S (Cy 2) = 4 ∧ Arche.Lessons.GroupSeries.JordanHolder.multiplicity S (Cy 3) = 1) := by
  have general : ∀ (n : ℕ) (F : Type) [Field F] [Finite F], 2 ≤ n → Shared.Good n F →
      ∀ S : Series (GL (Fin n) F), S.IsComposition → Shape PSL(n, F) S
        (fun p => (Nat.card F - 1).factorization p + (n.gcd (Nat.card F - 1)).factorization p) 1 :=
    fun n F _ _ hn good => (every PSL(n, F) (has_gl n F hn good)).2
  have glcard : ∀ (n : ℕ) (F : Type) [Field F] [Finite F] (q : ℕ), Nat.card F = q →
      Nat.card (GL (Fin n) F) = ∏ i : Fin n, (q ^ n - q ^ (i : ℕ)) := by
    intro n F _ _ q h
    have := Fintype.ofFinite F
    rw [Matrix.card_GL_field, ← Nat.card_eq_fintype_card, h]
  have special : ∀ (n q c : ℕ) (a : ℕ → ℕ) (F : Type) [Field F] [Finite F], 2 ≤ n →
      Nat.card F = q → Shared.Good n F →
      (∀ p, (q - 1).factorization p + (n.gcd (q - 1)).factorization p = a p) →
      ∀ S : Series (GL (Fin n) F), S.IsComposition → Shape PSL(n, F) S a 1 := by
    intro n q _ a F _ _ hn h good ha S hS
    have k := general n F hn good S hS
    rw [h] at k
    have e : (fun p => (q - 1).factorization p + (n.gcd (q - 1)).factorization p) = a := funext ha
    rwa [e] at k
  have pow : ∀ (l k p : ℕ), l.Prime → (l ^ k).factorization p = if p = l then k else 0 := by
    intro l k p hl
    rw [hl.factorization_pow, Finsupp.single_apply]
  refine ⟨fun n F _ _ hn good => ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have : NeZero n := ⟨by omega⟩
    have cyc : IsCyclic (center SL(n, F)) := by
      obtain ⟨e⟩ := InfiniteFields.center_root (n := n) F hn
      exact isCyclic_of_surjective e.symm e.symm.surjective
    exact ⟨(range_toGL_eq_ker_det).symm, det_sur n F (by omega), inferInstance, Nat.card_units F, cyc,
      ((Arche.Lessons.CertFour.LinBasics.Centre.byTransvections F n (by omega)).2.2
        inferInstance).2, Shared.simple hn good, (every PSL(n, F) (has_gl n F hn good)).1,
      general n F hn good⟩
  · intro F _ _ h
    refine ⟨psl_card 2 F le_rfl 5 60 h (by decide), by rw [glcard 2 F 5 h]; decide,
      special 2 5 0 _ F le_rfl h (by intro _; omega) fun p => ?_⟩
    rw [show 5 - 1 = 2 ^ 2 from rfl, show Nat.gcd 2 (2 ^ 2) = 2 ^ 1 by decide,
      pow 2 2 p Nat.prime_two, pow 2 1 p Nat.prime_two]
    split_ifs <;> rfl
  · intro F _ _ h
    refine ⟨psl_card 2 F le_rfl 9 360 h (by decide), by rw [glcard 2 F 9 h]; decide,
      special 2 9 0 _ F le_rfl h (by intro _; omega) fun p => ?_⟩
    rw [show 9 - 1 = 2 ^ 3 from rfl, show Nat.gcd 2 (2 ^ 3) = 2 ^ 1 by decide,
      pow 2 3 p Nat.prime_two, pow 2 1 p Nat.prime_two]
    split_ifs <;> rfl
  · intro F _ _ h
    refine ⟨psl_card 3 F (by norm_num) 4 20160 h (by decide), by rw [glcard 3 F 4 h]; decide,
      special 3 4 0 _ F (by norm_num) h (by intro e; omega) fun p => ?_⟩
    rw [show 4 - 1 = 3 ^ 1 from rfl, show Nat.gcd 3 (3 ^ 1) = 3 ^ 1 by decide,
      pow 3 1 p Nat.prime_three]
    split_ifs <;> rfl
  · intro F _ _ h
    have c1 : Nat.card PSL(3, F) = 168 := psl_card 3 F (by norm_num) 2 168 h (by decide)
    refine ⟨c1, ?_, special 3 2 0 _ F (by norm_num) h (by intro e; omega) fun p => ?_⟩
    swap
    · simp
    have cz : center SL(3, F) = ⊥ := by
      apply card_eq_one.mp
      rw [((Arche.Lessons.CertFour.LinBasics.Centre.byTransvections F 3 (by omega)).2.2
        inferInstance).2, h]
      decide
    have u : Nat.card Fˣ = 1 := by rw [Nat.card_units, h]
    have : Subsingleton Fˣ := (Nat.card_eq_one_iff_unique.mp u).1
    have sur : Function.Surjective (toGL : SL(3, F) →* GL (Fin 3) F) := by
      rw [← MonoidHom.range_eq_top, range_toGL_eq_ker_det, eq_top_iff]
      intro x _
      exact Subsingleton.elim _ _
    exact ⟨((QuotientGroup.quotientMulEquivOfEq cz).trans QuotientGroup.quotientBot).trans
      (MulEquiv.ofBijective toGL ⟨toGL_injective, sur⟩)⟩
  · have : Fact (Nat.Prime 5) := ⟨by norm_num⟩
    refine ⟨Small.bad (F := ZMod 3) (Or.inr (by simp)), ?_, ⟨seriesG, compG⟩, fun S hS => ?_⟩
    · have d : Subgroup.derivedSeries G3 4 = ⊥ := psl11.2.2.2.2.2.2.2.2.2.2.2.1.2.2.2.1
      exact ⟨⟨4, d⟩⟩
    have k := (every _ gl23).2 S hS
    refine ⟨fun i hi => ?_, ?_, ?_⟩
    swap
    · rw [k.2.1 2 Nat.prime_two]; decide
    swap
    · rw [k.2.1 3 Nat.prime_three]; decide
    obtain ⟨n, h⟩ := k.1 i hi
    refine ⟨n, ?_⟩
    rcases h with ⟨⟨e⟩⟩ | ⟨p, hp, ⟨e⟩⟩
    · have : Arche.Lessons.GroupSeries.JordanHolder.multiplicity S PSL(2, ZMod 5) ≠ 0 := by
        rw [mult_eq]
        have : Nonempty {j : Fin S.length // FactorHas (fun X _ => Nonempty (X ≃* PSL(2, ZMod 5)))
            (tm S j) (tm S (j + 1))} := ⟨⟨⟨i, hi⟩, n, ⟨e⟩⟩⟩
        exact Nat.card_pos.ne'
      exact absurd k.2.2 this
    · refine ⟨p, ?_, ⟨e⟩⟩
      have pos : Arche.Lessons.GroupSeries.JordanHolder.multiplicity S (Cy p) ≠ 0 := by
        rw [mult_eq]
        have : Nonempty {j : Fin S.length // FactorHas (fun X _ => Nonempty (X ≃* Cy p))
            (tm S j) (tm S (j + 1))} := ⟨⟨⟨i, hi⟩, n, ⟨e⟩⟩⟩
        exact Nat.card_pos.ne'
      rw [k.2.1 p hp] at pos
      have mem := List.count_pos_iff.mp (Nat.pos_of_ne_zero pos)
      simp [qG] at mem
      tauto

end Arche.Lessons.Sol.L4.B37
