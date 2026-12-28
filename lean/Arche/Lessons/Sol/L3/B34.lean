import Mathlib.GroupTheory.Perm.Centralizer
import Mathlib.GroupTheory.SpecificGroups.Alternating
import Arche.Lessons.Permutations.ClassSplitting
import Arche.Lessons.Permutations.AutOfS6
import Arche.Lessons.CertFour.PermSmall.Shared
import Arche.Lessons.Astra.PermutationsClassSplitting1.Inverse
import Arche.Lessons.Astra.PermutationsConjugacy1.Powers

/-!
Certificates for the worked solutions of exercises 7 to 14 on class splitting.
Points `1, 2, ...` of the atoms are `0, 1, ...` here.
-/

namespace Arche.Lessons.Sol.L3.B34

open Equiv Equiv.Perm Equiv.Perm.OnCycleFactors
open Arche.Lessons.Permutations Arche.Lessons.Permutations.ClassSplitting
open Arche.Lessons.CertFour.PermSmall.Shared

lemma primeCycle {n p : ℕ} (hp : Nat.Prime p) (σ : Perm (Fin n)) (h1 : σ ^ p = 1) (h2 : σ ≠ 1)
    (h3 : σ.supportFinset.card < 2 * p) : σ.IsCycle := by
  have : Fact p.Prime := ⟨hp⟩
  have o : orderOf σ = p := orderOf_eq_prime h1 h2
  exact isCycle_of_prime_order (o.symm ▸ hp) (o.symm ▸ h3)

/-- x.grp.permutations.class-splitting.07.solution -/
theorem ex07 :
    -- the conjugators form a coset of the centraliser
    (∀ x y σ g : Perm (Fin 4), σ * x * σ⁻¹ = y →
      (g * x * g⁻¹ = y ↔ ∃ c : Subgroup.centralizer ({x} : Set (Perm (Fin 4))), g = σ * c.val)) ∧
    -- (a)
    (let x : Perm (Fin 4) := swap 0 1
     let y : Perm (Fin 4) := swap 2 3
     let σ : Perm (Fin 4) := swap 0 2 * swap 1 3
     x ≠ y ∧ sign σ = 1 ∧ y = σ * x * σ⁻¹ ∧ sign x = -1 ∧
       σ * x = c[0, 3, 1, 2] ∧ sign (σ * x) = -1 ∧ y = (σ * x) * x * (σ * x)⁻¹) ∧
    -- (b)
    (let x : Perm (Fin 4) := c[0, 1, 2]
     let y : Perm (Fin 4) := c[0, 2, 1]
     x ≠ y ∧ (∀ g : Perm (Fin 4), y = g * x * g⁻¹ ↔ g = swap 0 1 ∨ g = swap 0 2 ∨ g = swap 1 2) ∧
       (∀ g : Perm (Fin 4), y = g * x * g⁻¹ → sign g = -1)) ∧
    -- (c)
    (let x : Perm (Fin 4) := c[0, 1, 2]
     let y : Perm (Fin 4) := c[0, 2, 3]
     let σ : Perm (Fin 4) := c[1, 2, 3]
     x ≠ y ∧ sign σ = 1 ∧ y = σ * x * σ⁻¹ ∧
       (∀ g : Perm (Fin 4), y = g * x * g⁻¹ → sign g = 1) ∧
       Subgroup.centralizer ({x} : Set (Perm (Fin 4))) = Subgroup.zpowers x) ∧
    -- (d)
    (∀ x : Perm (Fin 4),
      ((∀ y ∈ snClass x, EvenlyConj x y ∧ OddlyConj x y) ↔ CommutesWithOdd x) ∧
      (CommutesWithOdd x ↔ x.cycleType ≠ {3})) := by
  refine ⟨fun x y σ g h => Conjugacy.conjugacyAllConjugatorsCoset x y σ g h, ?_, ?_, ?_, ?_⟩
  · refine ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩
  · refine ⟨by decide, by decide +kernel, ?_⟩
    have : ∀ g : Perm (Fin 4), c[0, 2, 1] = g * c[0, 1, 2] * g⁻¹ → sign g = -1 := by
      decide +kernel
    exact this
  · have all : ∀ g : Perm (Fin 4), c[0, 2, 3] = g * c[0, 1, 2] * g⁻¹ → sign g = 1 := by
      decide +kernel
    refine ⟨by decide, by decide, by decide, all, ?_⟩
    refine Conjugacy.conjLongCycleCentralizerByFollowing _ ?_ (by decide)
    exact primeCycle Nat.prime_three _ (by decide) (by decide) (by decide)
  · intro x
    have type : ∀ x : Perm (Fin 4), DistinctOdd 4 x.cycleType ↔ x.cycleType = {3} := by
      decide +kernel
    refine ⟨⟨fun h => ?_, fun h y hy => ?_⟩, ?_⟩
    · exact (oddSelf x).mp (h x (selfSn x)).2
    · obtain ⟨σ, rfl⟩ := hy
      exact (cosetSigns x _ σ rfl).1 h
    · rw [commutesWithOdd_iff, type]

lemma small (n : ℕ) (h5 : 5 ≤ n) (h7 : n ≤ 7) (x : alternatingGroup (Fin n)) :
    DistinctOdd n x.val.cycleType ↔ x.val.cycleType = if n = 7 then {7} else {5} := by
  obtain ⟨⟨hs, h2⟩, -⟩ := type_even x
  have key : ∀ m ∈ parts7.powerset, ∀ k ∈ ({5, 6, 7} : Finset ℕ), m.sum ≤ k →
      (∀ a ∈ m, 2 ≤ a) → (DistinctOdd k m ↔ m = if k = 7 then {7} else {5}) := by
    decide +kernel
  exact key _ (le_parts7 _ (le_trans hs h7) h2) n
    (by simp only [Finset.mem_insert, Finset.mem_singleton]; omega) hs h2

/-- x.grp.permutations.class-splitting.08.solution -/
theorem ex08 :
    (∀ n : ℕ, 2 ≤ n → ∀ x : alternatingGroup (Fin n),
      (¬ IsConj x x⁻¹ ↔ DistinctOdd n x.val.cycleType ∧
        Odd (x.val.cycleType.countP (fun k => k % 4 = 3)))) ∧
    (∀ x : alternatingGroup (Fin 5),
      (DistinctOdd 5 x.val.cycleType ↔ x.val.cycleType = {5}) ∧ IsConj x x⁻¹) ∧
    (∀ x : alternatingGroup (Fin 6),
      (DistinctOdd 6 x.val.cycleType ↔ x.val.cycleType = {5}) ∧ IsConj x x⁻¹) ∧
    (∀ x : alternatingGroup (Fin 7),
      (DistinctOdd 7 x.val.cycleType ↔ x.val.cycleType = {7}) ∧
      (x.val.cycleType = {7} → ¬ IsConj x x⁻¹)) ∧
    (let x : Perm (Fin 7) := c[0, 1, 2, 3, 4, 5, 6]
     let r : Perm (Fin 7) := swap 1 6 * swap 2 5 * swap 3 4
     x ∈ alternatingGroup (Fin 7) ∧ x.cycleType = {7} ∧ r 0 = 0 ∧ sign r = -1 ∧
       r * x * r⁻¹ = c[0, 6, 5, 4, 3, 2, 1] ∧ x⁻¹ = c[0, 6, 5, 4, 3, 2, 1] ∧
       Subgroup.centralizer ({x} : Set (Perm (Fin 7))) = Subgroup.zpowers x ∧
       Subgroup.zpowers x ≤ alternatingGroup (Fin 7) ∧
       (∀ g : Perm (Fin 7), g * x * g⁻¹ = x⁻¹ → sign g = -1) ∧
       (∀ h : x ∈ alternatingGroup (Fin 7),
         ¬ IsConj (⟨x, h⟩ : alternatingGroup (Fin 7)) ⟨x, h⟩⁻¹)) := by
  have inv := Arche.Lessons.Astra.PermutationsClassSplitting1.Inverse.certificate
  have crit : ∀ n : ℕ, 2 ≤ n → ∀ x : alternatingGroup (Fin n),
      (¬ IsConj x x⁻¹ ↔ DistinctOdd n x.val.cycleType ∧
        Odd (x.val.cycleType.countP (fun k => k % 4 = 3))) := by
    intro n hn x
    obtain ⟨a, b⟩ := inv.1 n hn x
    rw [← Nat.not_even_iff_odd]
    by_cases d : DistinctOdd n x.val.cycleType
    · rw [b d]
      exact ⟨fun h => ⟨d, h⟩, fun h => h.2⟩
    · exact ⟨fun h => (h (a d)).elim, fun h => (d h.1).elim⟩
  have low : ∀ n : ℕ, 5 ≤ n → n ≤ 6 → ∀ x : alternatingGroup (Fin n),
      (DistinctOdd n x.val.cycleType ↔ x.val.cycleType = {5}) ∧ IsConj x x⁻¹ := by
    intro n h5 h6 x
    have s := small n h5 (by omega) x
    rw [ite_eq_right (by omega)] at s
    refine ⟨s, by_contra fun no => ?_⟩
    obtain ⟨d, o⟩ := (crit n (by omega) x).mp no
    rw [s.mp d] at o
    exact absurd o (by decide)
  have seven : ∀ x : alternatingGroup (Fin 7), x.val.cycleType = {7} → ¬ IsConj x x⁻¹ :=
    inv.2.2.1
  refine ⟨crit, low 5 le_rfl (by omega), low 6 (by omega) le_rfl,
    fun x => ⟨by simpa using small 7 (by omega) le_rfl x, seven x⟩, ?_⟩
  intro x r
  have cyc : x.IsCycle := primeCycle (p := 7) (by norm_num) _ (by decide +kernel) (by decide) (by decide +kernel)
  have type : x.cycleType = {7} := by
    rw [cyc.cycleType, show x.supportFinset.card = 7 by decide +kernel]
  have mem : x ∈ alternatingGroup (Fin 7) := by
    rw [mem_alternatingGroup]; decide +kernel
  have C : Subgroup.centralizer ({x} : Set (Perm (Fin 7))) = Subgroup.zpowers x :=
    Conjugacy.conjLongCycleCentralizerByFollowing _ cyc (by
      rw [show x.supportFinset.card = 7 by decide +kernel, Fintype.card_fin]; omega)
  have odd : sign r = -1 := by decide +kernel
  have carry : r * x * r⁻¹ = x⁻¹ := by decide +kernel
  have no : ¬ CommutesWithOdd x := by
    rw [commutesWithOdd_iff, type, not_not]; decide
  refine ⟨mem, type, by decide, odd, by decide +kernel, by decide +kernel, C,
    Subgroup.zpowers_le.mpr mem, fun g hg => ?_, fun h => seven ⟨x, h⟩ type⟩
  exact ((cosetSigns x x⁻¹ r carry.symm).2 no g hg.symm).trans odd

/-- x.grp.permutations.class-splitting.09.solution -/
theorem ex09 :
    let x : Perm (Fin 5) := c[0, 1, 2]
    ∃ hx : x ∈ alternatingGroup (Fin 5),
    let a : alternatingGroup (Fin 5) := ⟨x, hx⟩
    -- step 1
    (x ∈ alternatingGroup (Fin 5) ∧ x.cycleType = {3} ∧ x 3 = 3 ∧ x 4 = 4) ∧
    -- step 2 is wrong
    (swap 3 4 * x = x * swap 3 4 ∧ ∀ k : ℤ, x ^ k ≠ swap 3 4) ∧
    -- step 3 follows from step 2
    ((∀ g : Perm (Fin 5), g * x = x * g → ∃ k : ℤ, g = x ^ k) →
      ∀ g : Perm (Fin 5), g * x = x * g → sign g = 1) ∧
    -- step 4 follows from step 3
    ((∀ g : Perm (Fin 5), g * x = x * g → sign g = 1) →
      (¬ ∃ g : Perm (Fin 5), sign g = -1 ∧ g * x = x * g) ∧ TwoClasses a (snClass x)) ∧
    -- step 5 follows from step 4 and the count
    (snClass x = {y : Perm (Fin 5) | y.cycleType = {3}} ∧ (snClass x).ncard = 20 ∧
      (TwoClasses a (snClass x) → ∀ C ∈ pieces (snClass x), C.ncard = 10)) ∧
    -- the conclusions of steps 3, 4, 5 are false, and so is the claim
    ((¬ ∀ g : Perm (Fin 5), g * x = x * g → sign g = 1) ∧
      ¬ TwoClasses a (snClass x) ∧
      {y : Perm (Fin 5) | y.cycleType = {3}} = anClass a ∧ (anClass a).ncard = 20 ∧
      pieces (snClass x) = {anClass a}) ∧
    -- the corrected step 2
    (Nat.card (Subgroup.centralizer ({x} : Set (Perm (Fin 5)))) = 3 * 1 ^ 2 * Nat.factorial 2 ∧
      swap 3 4 ∈ Subgroup.centralizer ({x} : Set (Perm (Fin 5)))) := by
  intro x
  have hx : x ∈ alternatingGroup (Fin 5) := by
    rw [mem_alternatingGroup]; decide +kernel
  refine ⟨hx, ?_⟩
  intro a
  have cyc : x.IsCycle := primeCycle Nat.prime_three _ (by decide +kernel) (by decide) (by decide +kernel)
  have type : x.cycleType = {3} := by
    rw [cyc.cycleType, show x.supportFinset.card = 3 by decide +kernel]
  have comm : swap 3 4 * x = x * swap 3 4 := by decide +kernel
  have odd : sign (swap (3 : Fin 5) 4) = -1 := sign_swap (by decide)
  have yes : CommutesWithOdd x := ⟨_, odd, comm⟩
  have even : sign x = 1 := mem_alternatingGroup.mp hx
  have set : snClass x = {y : Perm (Fin 5) | y.cycleType = {3}} := by
    ext y
    rw [mem_snClass, type]
    rfl
  have size : (snClass x).ncard = 20 := by
    rw [ncard_snClass, type]; decide
  have whole : snClass x = anClass a := repair a yes
  have one : pieces (snClass x) = {anClass a} := by
    ext C
    constructor
    · rintro ⟨y, hy, rfl⟩
      rw [whole] at hy
      exact (sameClass (x := a) (y := y) (inClass.mp hy)).symm
    · rintro (rfl : C = anClass a)
      exact ⟨a, selfSn _, rfl⟩
  have notTwo : ¬ TwoClasses a (snClass x) := by
    intro h
    have two := h.2.1
    rw [one, Set.ncard_singleton] at two
    omega
  refine ⟨⟨hx, type, by decide +kernel, by decide +kernel⟩, ⟨comm, fun k h => ?_⟩,
    fun all g hg => ?_, fun all => ?_, ⟨set, size, fun two C hC => ?_⟩,
    ⟨fun all => ?_, notTwo, set ▸ whole, by rw [← whole, size], one⟩, ?_,
    Subgroup.mem_centralizer_singleton_iff.mpr comm⟩
  · have : sign (x ^ k) = -1 := by rw [h, odd]
    rw [map_zpow, even, one_zpow] at this
    exact signsDiffer this
  · obtain ⟨k, rfl⟩ := all g hg
    rw [map_zpow, even, one_zpow]
  · have no : ¬ CommutesWithOdd x := by
      rintro ⟨g, hg, c⟩
      exact signsDiffer ((all g c).symm.trans hg)
    exact ⟨no, twoClasses (by omega) a no⟩
  · obtain ⟨t, ht⟩ := oddExists (n := 5) (by omega)
    obtain ⟨-, p, -, -, -, -, c, d, -⟩ := two.2.2 t ht
    rw [p] at hC
    change 2 * (anClass a).ncard = (snClass x).ncard at c
    rcases hC with rfl | rfl <;> omega
  · exact signsDiffer ((all _ comm).symm.trans odd)
  · have h := (counts (n := 5) (by omega) a).1
    change (snClass x).ncard * Nat.card (Subgroup.centralizer ({x} : Set (Perm (Fin 5)))) =
      Nat.factorial 5 at h
    rw [size, show Nat.factorial 5 = 120 from rfl] at h
    rw [show Nat.factorial 2 = 2 from rfl]
    omega

/-- With pairwise distinct cycle lengths, fixed points included, the centraliser consists of
the products of powers of the cycles. -/
lemma powersOfCycles {n : ℕ} (x : Perm (Fin n)) (d : DistinctOdd n x.cycleType)
    (g : Perm (Fin n)) :
    g * x = x * g ↔
      ∃ v : (c : x.cycleFactorsFinset) → Subgroup.zpowers c.val,
        g = Subgroup.noncommPiCoprod x.pairwise_commute_of_mem_zpowers v := by
  have fixed : Subsingleton (Function.fixedPoints x) := by
    apply Fintype.card_le_one_iff_subsingleton.mp
    rw [card_fixedPoints, Fintype.card_fin]
    have := d.2.1
    omega
  have image (v : (c : x.cycleFactorsFinset) → Subgroup.zpowers c.val) :
      kerParam x (1, v) = Subgroup.noncommPiCoprod x.pairwise_commute_of_mem_zpowers v := by
    rw [kerParam, MonoidHom.noncommCoprod_apply, map_one, one_mul]
  constructor
  · intro h
    let k : Subgroup.centralizer {x} := ⟨g, Subgroup.mem_centralizer_singleton_iff.mpr h⟩
    have triv : k ∈ (toPermHom x).ker := by
      rw [MonoidHom.mem_ker]
      refine Equiv.ext fun c => ?_
      have card : (toPermHom x k c).val.supportFinset.card = c.val.supportFinset.card := by
        rw [coe_toPermHom, card_supportFinset_conj]
      have nd := d.2.2
      rw [cycleType_def] at nd
      exact Subtype.ext (Multiset.inj_on_of_nodup_map nd _ (toPermHom x k c).2 _ c.2 card)
    have mem : g ∈ (kerParam x).range := by
      rw [kerParam_range_eq]
      exact ⟨k, triv, rfl⟩
    obtain ⟨⟨u, v⟩, e⟩ := mem
    have u1 : u = 1 := Equiv.ext fun _ => Subsingleton.elim _ _
    exact ⟨v, by rw [← e, u1, image]⟩
  · rintro ⟨v, rfl⟩
    rw [← image]
    exact Subgroup.mem_centralizer_singleton_iff.mp
      (kerParam_range_le_centralizer (MonoidHom.mem_range.mpr ⟨(1, v), rfl⟩))

/-- x.grp.permutations.class-splitting.10.solution -/
theorem ex10 :
    (∀ n : ℕ, 2 ≤ n → ∀ x : alternatingGroup (Fin n), DistinctOdd n x.val.cycleType →
      -- B: the cycles have odd length and there is at most one fixed point
      ((∀ c ∈ x.val.cycleFactorsFinset, Odd c.supportFinset.card) ∧
        Fintype.card (Function.fixedPoints x.val) ≤ 1) ∧
      -- F
      (∀ g : Perm (Fin n), g * x.val = x.val * g ↔
        ∃ v : (c : x.val.cycleFactorsFinset) → Subgroup.zpowers c.val,
          g = Subgroup.noncommPiCoprod x.val.pairwise_commute_of_mem_zpowers v) ∧
      -- D
      (∀ c ∈ x.val.cycleFactorsFinset, ∀ e : ℤ, sign (c ^ e) = 1) ∧
      -- A
      (Subgroup.centralizer ({x.val} : Set (Perm (Fin n))) ≤ alternatingGroup (Fin n) ∧
        ¬ CommutesWithOdd x.val) ∧
      -- E
      TwoClasses x (snClass x.val)) ∧
    -- C is false in general
    (∀ x : alternatingGroup (Fin 4), x.val.cycleType = {3} →
      Odd (orderOf x) ∧ ¬ IsConj x x⁻¹) ∧
    -- such a 3-cycle exists in A4, so line C fails there
    (∃ x : alternatingGroup (Fin 4), x.val = c[0, 1, 2] ∧ x.val.cycleType = {3} ∧
      Odd (orderOf x) ∧ ¬ IsConj x x⁻¹) := by
  have lineC : ∀ x : alternatingGroup (Fin 4), x.val.cycleType = {3} →
      Odd (orderOf x) ∧ ¬ IsConj x x⁻¹ := by
    intro x h
    refine ⟨?_, Arche.Lessons.Astra.PermutationsClassSplitting1.Inverse.certificate.2.1 x h⟩
    rw [← Subgroup.orderOf_coe, ← lcm_cycleType, h, Multiset.lcm_singleton]
    decide
  have three : (c[0, 1, 2] : Perm (Fin 4)).cycleType = {3} := by decide +kernel
  refine ⟨?_, lineC, ⟨⟨c[0, 1, 2], by rw [mem_alternatingGroup]; decide +kernel⟩, rfl, three,
    lineC _ three⟩⟩
  · intro n hn x d
    have odd : ∀ c ∈ x.val.cycleFactorsFinset, Odd c.supportFinset.card := by
      intro c hc
      apply d.1
      rw [cycleType_def]
      exact Multiset.mem_map_of_mem _ hc
    have even : ∀ c ∈ x.val.cycleFactorsFinset, ∀ e : ℤ, sign (c ^ e) = 1 := by
      intro c hc e
      rw [map_zpow, (mem_cycleFactorsFinset_iff.mp hc).1.sign, (odd c hc).neg_one_pow,
        neg_neg, one_zpow]
    have no : ¬ CommutesWithOdd x.val := by
      rw [commutesWithOdd_iff]; exact not_not.mpr d
    refine ⟨⟨odd, ?_⟩, powersOfCycles x.val d, even, ⟨fun g hg => ?_, no⟩,
      twoClasses hn x no⟩
    · rw [card_fixedPoints, Fintype.card_fin]
      have := d.2.1
      omega
    · rw [mem_alternatingGroup]
      rcases Int.units_eq_one_or (sign g) with h | h
      · exact h
      · exact (no ⟨g, h, Subgroup.mem_centralizer_singleton_iff.mp hg⟩).elim

/-- x.grp.permutations.class-splitting.11.solution -/
theorem ex11 (n : ℕ) (_hn : 2 ≤ n) (x : alternatingGroup (Fin n)) (t : Perm (Fin n))
    (_ht : sign t = -1) :
    -- the missing step, with its reason
    (∀ g ∈ alternatingGroup (Fin n),
      sign (t * g * t⁻¹) = sign t * sign g * (sign t)⁻¹ ∧ sign t * sign g * (sign t)⁻¹ = sign g ∧
      sign g = 1 ∧ t * g * t⁻¹ ∈ alternatingGroup (Fin n)) ∧
    (alternatingGroup (Fin n)).Normal ∧
    -- the conclusion, and that conjugation by `t` is a bijection of the two classes
    Set.BijOn (MulAut.conj t) (anClass x) (anClass (moved x t)) ∧
    (anClass x).ncard = (anClass (moved x t)).ncard := by
  have onto := ontoClass x t
  refine ⟨fun g hg => ?_, inferInstance, ?_, ?_⟩
  · have one := mem_alternatingGroup.mp hg
    refine ⟨by rw [map_mul, map_mul, map_inv], by rw [mul_comm (sign t), mul_inv_cancel_right],
      one, ?_⟩
    rw [mem_alternatingGroup, conjSign, one]
  · rw [← onto]
    exact (MulAut.conj t).injective.injOn.bijOn_image
  · rw [← onto, Set.ncard_image_of_injective _ (MulAut.conj t).injective]

/-- x.grp.permutations.class-splitting.12.solution -/
theorem ex12 :
    let a : Perm (Fin 6) := c[0, 1, 2]
    let s : Perm (Fin 6) := c[3, 4, 5]
    let b : Perm (Fin 6) := a * s
    let w : Perm (Fin 6) := swap 0 3 * swap 1 4 * swap 2 5
    ∃ (ha : a ∈ alternatingGroup (Fin 6)) (hb : b ∈ alternatingGroup (Fin 6)),
    let A : alternatingGroup (Fin 6) := ⟨a, ha⟩
    let B : alternatingGroup (Fin 6) := ⟨b, hb⟩
    -- (a)
    ((∀ y : Perm (Fin 6), orderOf y = 3 ↔ y.cycleType = {3} ∨ y.cycleType = {3, 3}) ∧
      {y : Perm (Fin 6) | y ∈ alternatingGroup (Fin 6) ∧ orderOf y = 3} = anClass A ∪ anClass B ∧
      {y : Perm (Fin 6) | y ∈ alternatingGroup (Fin 6) ∧ orderOf y = 3}.ncard = 80 ∧
      Disjoint (anClass A) (anClass B) ∧ (anClass A).ncard = 40 ∧ (anClass B).ncard = 40 ∧
      anClass A = {y | y.cycleType = {3}} ∧ anClass B = {y | y.cycleType = {3, 3}}) ∧
    -- (b)
    (∀ g : Perm (Fin 6),
      ((g ∈ alternatingGroup (Fin 6) ∧ g * a = a * g) ↔ ∃ i j : Fin 3, g = a ^ i.val * s ^ j.val) ∧
      ((g ∈ alternatingGroup (Fin 6) ∧ g * b = b * g) ↔ ∃ i j : Fin 3, g = a ^ i.val * s ^ j.val)) ∧
    Nat.card {p : Perm (Fin 6) // ∃ i j : Fin 3, p = a ^ i.val * s ^ j.val} = 9 ∧
    360 / 9 = 40 ∧
    -- the centralisers in S6
    (Nat.card (Subgroup.centralizer ({a} : Set (Perm (Fin 6)))) = 18 ∧
      Nat.card (Subgroup.centralizer ({b} : Set (Perm (Fin 6)))) = 18 ∧
      (∀ g : Perm (Fin 6), g * a = a * g ↔
        ∃ i j : Fin 3, ∃ k : Fin 2, g = a ^ i.val * (s ^ j.val * (swap 3 4) ^ k.val)) ∧
      (∀ g : Perm (Fin 6), g * b = b * g ↔
        ∃ i j : Fin 3, ∃ k : Fin 2, g = a ^ i.val * s ^ j.val * w ^ k.val) ∧
      w * b = b * w ∧ sign w = -1) ∧
    -- not conjugate, but exchanged by an outer automorphism
    (¬ IsConj a b ∧ ¬ IsConj A B ∧
      ∃ φ : MulAut (Perm (Fin 6)), φ ∉ (MulAut.conj : Perm (Fin 6) →* _).range ∧
        ∀ g : Perm (Fin 6), (g.cycleType = {3} ↔ (φ g).cycleType = {3, 3}) ∧
          (g.cycleType = {3, 3} ↔ (φ g).cycleType = {3})) := by
  intro a s b w
  have ha : a ∈ alternatingGroup (Fin 6) := by
    rw [mem_alternatingGroup]; decide +kernel
  have hb : b ∈ alternatingGroup (Fin 6) := by
    rw [mem_alternatingGroup]; decide +kernel
  refine ⟨ha, hb, ?_⟩
  intro A B
  have ta : a.cycleType = {3} := by
    have cyc : a.IsCycle := primeCycle Nat.prime_three _ (by decide +kernel) (by decide) (by decide +kernel)
    rw [cyc.cycleType, show a.supportFinset.card = 3 by decide +kernel]
  have ts : s.cycleType = {3} := by
    have cyc : s.IsCycle := primeCycle Nat.prime_three _ (by decide +kernel) (by decide) (by decide +kernel)
    rw [cyc.cycleType, show s.supportFinset.card = 3 by decide +kernel]
  have tb : b.cycleType = {3, 3} := by
    have d : a.Disjoint s := by
      have : ∀ z, a z = z ∨ s z = z := by decide +kernel
      exact this
    rw [show b = a * s from rfl, d.cycleType_mul, ta, ts]
    rfl
  have order (y : Perm (Fin 6)) :
      orderOf y = 3 ↔ y.cycleType = {3} ∨ y.cycleType = {3, 3} := by
    rw [← lcm_cycleType]
    constructor
    · intro h
      have all : ∀ k ∈ y.cycleType, k = 3 := by
        intro k hk
        have dvd : k ∣ 3 := h ▸ Multiset.dvd_lcm hk
        rcases (Nat.dvd_prime Nat.prime_three).mp dvd with e | e
        · have := two_le_of_mem_cycleType hk
          omega
        · exact e
      have rep := Multiset.eq_replicate_card.mpr all
      have le : y.cycleType.sum ≤ 6 := by
        have := (exists_with_cycleType_iff (Fin 6)).mp ⟨y, rfl⟩
        simpa using this.1
      have sum : y.cycleType.sum = y.cycleType.card * 3 := by
        conv_lhs => rw [rep]
        rw [Multiset.sum_replicate, smul_eq_mul]
      have pos : y.cycleType.card ≠ 0 := by
        intro z
        rw [Multiset.card_eq_zero.mp z, Multiset.lcm_zero] at h
        exact absurd h (by decide)
      have : y.cycleType.card = 1 ∨ y.cycleType.card = 2 := by omega
      rcases this with e | e <;> rw [e] at rep
      · exact Or.inl rep
      · exact Or.inr rep
    · rintro (h | h) <;> rw [h] <;> decide
  have noA : ¬ ¬ CommutesWithOdd a := by
    rw [not_not, commutesWithOdd_iff, ta]; decide
  have noB : ¬ ¬ CommutesWithOdd b := by
    rw [not_not, commutesWithOdd_iff, tb]; decide
  have wholeA : snClass a = anClass A := repair A (not_not.mp noA)
  have wholeB : snClass b = anClass B := repair B (not_not.mp noB)
  have sizeA : (snClass a).ncard = 40 := by rw [ncard_snClass, ta]; decide
  have sizeB : (snClass b).ncard = 40 := by rw [ncard_snClass, tb]; decide
  have setA : anClass A = {y | y.cycleType = {3}} := by
    rw [← wholeA]; ext y; rw [mem_snClass, ta]; rfl
  have setB : anClass B = {y | y.cycleType = {3, 3}} := by
    rw [← wholeB]; ext y; rw [mem_snClass, tb]; rfl
  have disj : Disjoint (anClass A) (anClass B) := by
    rw [setA, setB, Set.disjoint_left]
    intro y h1 h2
    exact absurd (h1.symm.trans h2) (by decide)
  have union : {y : Perm (Fin 6) | y ∈ alternatingGroup (Fin 6) ∧ orderOf y = 3} =
      anClass A ∪ anClass B := by
    ext y
    constructor
    · rintro ⟨-, h⟩
      rw [setA, setB]
      exact (order y).mp h
    · intro h
      rw [setA, setB] at h
      refine ⟨?_, (order y).mpr h⟩
      rw [mem_alternatingGroup, sign_of_cycleType]
      rcases h with h | h <;>
        (change y.cycleType = _ at h; rw [h]; decide)
  have total : {y : Perm (Fin 6) | y ∈ alternatingGroup (Fin 6) ∧ orderOf y = 3}.ncard = 80 := by
    rw [union, Set.ncard_union_eq disj, ← wholeA, ← wholeB, sizeA, sizeB]
  -- centralisers
  let P : Fin 3 × Fin 3 → Perm (Fin 6) := fun p => a ^ p.1.val * s ^ p.2.val
  have injP : Function.Injective P := by
    have : ∀ p q, P p = P q → p = q := by decide +kernel
    exact this
  have nine : (Set.range P).ncard = 9 := by
    rw [← Set.image_univ, Set.ncard_image_of_injective _ injP, Set.ncard_univ,
      Nat.card_eq_fintype_card]
    rfl
  have inA : ∀ p, sign (P p) = 1 ∧ P p * a = a * P p ∧ P p * b = b * P p := by decide +kernel
  have cent (x : alternatingGroup (Fin 6)) (size : (snClass x.val).ncard = 40)
      (whole : snClass x.val = anClass x)
      (comm : ∀ p, P p * x.val = x.val * P p) :
      (∀ g : Perm (Fin 6), (g ∈ alternatingGroup (Fin 6) ∧ g * x.val = x.val * g) ↔
        ∃ i j : Fin 3, g = a ^ i.val * s ^ j.val) ∧
      Nat.card (Subgroup.centralizer ({x.val} : Set (Perm (Fin 6)))) = 18 := by
    obtain ⟨amb, int⟩ := counts (n := 6) (by omega) x
    rw [show Nat.factorial 6 = 720 from rfl] at amb int
    rw [← whole, size] at int
    rw [size] at amb
    have nineCard : Nat.card (Subgroup.centralizer ({x} : Set (alternatingGroup (Fin 6)))) = 9 := by
      have int' : 2 * (40 * Nat.card (Subgroup.centralizer ({x} : Set (alternatingGroup (Fin 6))))) =
        720 := int
      omega
    have sub : Set.range P ⊆ (((Subgroup.centralizer ({x} : Set (alternatingGroup (Fin 6)))).map
        (alternatingGroup (Fin 6)).subtype : Subgroup (Perm (Fin 6))) : Set (Perm (Fin 6))) := by
      rintro _ ⟨p, rfl⟩
      rw [centralIntersection]
      exact ⟨Subgroup.mem_centralizer_singleton_iff.mpr (comm p),
        mem_alternatingGroup.mpr (inA p).1⟩
    have eq := Set.eq_of_subset_of_ncard_le sub (by
      rw [nine, ← Nat.card_coe_set_eq]
      change Nat.card ((Subgroup.centralizer ({x} : Set (alternatingGroup (Fin 6)))).map
        (alternatingGroup (Fin 6)).subtype) ≤ 9
      rw [Subgroup.card_map_of_injective (alternatingGroup (Fin 6)).subtype_injective, nineCard])
      (Set.toFinite _)
    refine ⟨fun g => ?_, ?_⟩
    have : g ∈ Set.range P ↔ g ∈ Subgroup.centralizer {x.val} ⊓ alternatingGroup (Fin 6) := by
      rw [eq, centralIntersection]; rfl
    rw [Subgroup.mem_inf, Subgroup.mem_centralizer_singleton_iff] at this
    refine and_comm.trans (this.symm.trans ?_)
    · constructor
      · rintro ⟨p, rfl⟩
        exact ⟨p.1, p.2, rfl⟩
      · rintro ⟨i, j, rfl⟩
        exact ⟨(i, j), rfl⟩
    · have amb' : 40 * Nat.card (Subgroup.centralizer ({x.val} : Set (Perm (Fin 6)))) = 720 := amb
      omega
  obtain ⟨cA, nA⟩ := cent A sizeA wholeA (fun p => (inA p).2.1)
  obtain ⟨cB, nB⟩ := cent B sizeB wholeB (fun p => (inA p).2.2)
  have full (x : Perm (Fin 6)) (card : Nat.card (Subgroup.centralizer ({x} : Set (Perm (Fin 6)))) = 18)
      (Q : Fin 3 × Fin 3 × Fin 2 → Perm (Fin 6)) (inj : Function.Injective Q)
      (comm : ∀ q, Q q * x = x * Q q) (g : Perm (Fin 6)) :
      g * x = x * g ↔ ∃ q, Q q = g := by
    have sub : Set.range Q ⊆ (Subgroup.centralizer ({x} : Set (Perm (Fin 6))) : Set _) := by
      rintro _ ⟨q, rfl⟩
      exact Subgroup.mem_centralizer_singleton_iff.mpr (comm q)
    have eq := Set.eq_of_subset_of_ncard_le sub (by
      rw [← Nat.card_coe_set_eq]
      change Nat.card (Subgroup.centralizer ({x} : Set (Perm (Fin 6)))) ≤ _
      rw [card, ← Set.image_univ, Set.ncard_image_of_injective _ inj, Set.ncard_univ,
        Nat.card_eq_fintype_card]
      decide) (Set.toFinite _)
    have h : g ∈ Subgroup.centralizer ({x} : Set (Perm (Fin 6))) ↔ g * x = x * g :=
      Subgroup.mem_centralizer_singleton_iff
    rw [← h, ← SetLike.mem_coe, ← eq]
    rfl
  let Q : Fin 3 × Fin 3 × Fin 2 → Perm (Fin 6) :=
    fun q => a ^ q.1.val * (s ^ q.2.1.val * (swap 3 4) ^ q.2.2.val)
  let R : Fin 3 × Fin 3 × Fin 2 → Perm (Fin 6) :=
    fun q => a ^ q.1.val * s ^ q.2.1.val * w ^ q.2.2.val
  have injQ : Function.Injective Q := by
    have : ∀ p q, Q p = Q q → p = q := by decide +kernel
    exact this
  have injR : Function.Injective R := by
    have : ∀ p q, R p = R q → p = q := by decide +kernel
    exact this
  have commQ : ∀ q, Q q * a = a * Q q := by decide +kernel
  have commR : ∀ q, R q * b = b * R q := by decide +kernel
  have notConj : ¬ IsConj a b := by
    rw [isConj_iff_cycleType_eq, ta, tb]; decide
  refine ⟨⟨order, union, total, disj, wholeA ▸ sizeA, wholeB ▸ sizeB, setA, setB⟩,
    fun g => ⟨cA g, cB g⟩, ?_, by norm_num, ⟨nA, nB, fun g => ?_, fun g => ?_, by decide +kernel,
    by decide +kernel⟩, notConj, fun h => notConj ?_, ?_⟩
  · rw [← nine, ← Nat.card_coe_set_eq]
    refine Nat.card_congr (Equiv.subtypeEquivRight fun p => ?_)
    constructor
    · rintro ⟨i, j, rfl⟩
      exact ⟨(i, j), rfl⟩
    · rintro ⟨q, rfl⟩
      exact ⟨q.1, q.2, rfl⟩
  · rw [full a nA Q injQ commQ]
    constructor
    · rintro ⟨q, rfl⟩
      exact ⟨q.1, q.2.1, q.2.2, rfl⟩
    · rintro ⟨i, j, k, rfl⟩
      exact ⟨(i, j, k), rfl⟩
  · rw [full b nB R injR commR]
    constructor
    · rintro ⟨q, rfl⟩
      exact ⟨q.1, q.2.1, q.2.2, rfl⟩
    · rintro ⟨i, j, k, rfl⟩
      exact ⟨(i, j, k), rfl⟩
  · exact (alternatingGroup (Fin 6)).subtype.map_isConj h
  · have o := Arche.Lessons.Permutations.AutOfS6.outerAutomorphismOfS6
    obtain ⟨φ, hφ⟩ := o.1
    have r1 := (o.2.1.2 ({3}, {3, 3}, 40) (by decide)).2 φ hφ
    have r2 := (o.2.1.2 ({3, 3}, {3}, 40) (by decide)).2 φ hφ
    exact ⟨φ, hφ, fun g => ⟨r1 g, r2 g⟩⟩

/-- The class of `x` in `Sₙ` splits in `Aₙ`: it consists of two classes of `Aₙ`. -/
def Splits {n : ℕ} (x : alternatingGroup (Fin n)) : Prop := (pieces (snClass x.val)).ncard = 2

lemma splits_iff {n : ℕ} (hn : 2 ≤ n) (x : alternatingGroup (Fin n)) :
    Splits x ↔ ¬ CommutesWithOdd x.val := by
  constructor
  · intro h yes
    have one : pieces (snClass x.val) = {anClass x} := by
      ext C
      constructor
      · rintro ⟨y, hy, rfl⟩
        rw [repair x yes] at hy
        exact (sameClass (x := x) (y := y) (inClass.mp hy)).symm
      · rintro (rfl : C = anClass x)
        exact ⟨x, selfSn _, rfl⟩
    unfold Splits at h
    rw [one, Set.ncard_singleton] at h
    omega
  · exact fun no => (twoClasses hn x no).2.1

/-- x.grp.permutations.class-splitting.13.solution -/
theorem ex13 :
    -- (a) is false
    (∃ x : alternatingGroup (Fin 5), x.val = c[0, 1, 2, 3, 4] ∧ Splits x ∧
      (∃ g : alternatingGroup (Fin 5), g.val = swap 1 4 * swap 2 3 ∧ g * x * g⁻¹ = x⁻¹) ∧
      IsConj x x⁻¹) ∧
    -- (b), (c), (d) are true
    (∀ n : ℕ, 2 ≤ n → ∀ x : alternatingGroup (Fin n), ¬ IsConj x x⁻¹ → Splits x) ∧
    (∀ n : ℕ, 2 ≤ n → ∀ x : alternatingGroup (Fin n),
      (Subgroup.centralizer ({x} : Set (alternatingGroup (Fin n)))).map
          (alternatingGroup (Fin n)).subtype = Subgroup.centralizer ({x.val} : Set (Perm (Fin n))) →
      Splits x) ∧
    (∀ n : ℕ, 2 ≤ n → ∀ x : alternatingGroup (Fin n), Splits x → Splits (x ^ 2)) ∧
    -- (e) is false
    (∃ x : alternatingGroup (Fin 4), x.val = c[0, 1, 2] ∧ Splits x ∧ x ^ 3 = 1 ∧
      ¬ Splits (x ^ 3)) := by
  refine ⟨?_, fun n hn x h => ?_, fun n hn x h => ?_, fun n hn x h => ?_, ?_⟩
  · let x : alternatingGroup (Fin 5) := ⟨c[0, 1, 2, 3, 4], by rw [mem_alternatingGroup]; decide⟩
    let g : alternatingGroup (Fin 5) :=
      ⟨swap 1 4 * swap 2 3, by rw [mem_alternatingGroup]; decide⟩
    have inv : g * x * g⁻¹ = x⁻¹ := by decide +kernel
    refine ⟨x, rfl, ?_, ⟨g, rfl, inv⟩, isConj_iff.mpr ⟨g, inv⟩⟩
    rw [splits_iff (by omega), commutesWithOdd_iff, not_not,
      show x.val.cycleType = {5} by decide +kernel]
    decide
  · rw [splits_iff hn]
    intro yes
    have whole := repair x yes
    have mem : (x⁻¹).val ∈ snClass x.val := by
      rw [mem_snClass, Subgroup.coe_inv, cycleType_inv]
    rw [whole] at mem
    obtain ⟨g, hg, e⟩ := inClass.mp mem
    exact h (isConj_iff.mpr ⟨⟨g, mem_alternatingGroup.mpr hg⟩, Subtype.ext e.symm⟩)
  · rw [splits_iff hn]
    rintro ⟨t, ht, comm⟩
    have mem : t ∈ Subgroup.centralizer ({x.val} : Set (Perm (Fin n))) :=
      Subgroup.mem_centralizer_singleton_iff.mpr comm
    rw [← h, centralIntersection] at mem
    exact signsDiffer ((mem_alternatingGroup.mp mem.2).symm.trans ht)
  · rw [splits_iff hn, commutesWithOdd_iff, not_not] at h ⊢
    have odd : Odd (orderOf x.val) := by
      rw [← lcm_cycleType, ← Nat.not_even_iff_odd, even_iff_two_dvd]
      intro two
      have : x.val.cycleType.lcm ∣ x.val.cycleType.prod :=
        Multiset.lcm_dvd.mpr fun k hk => Multiset.dvd_prod hk
      obtain ⟨k, hk, d⟩ := Nat.prime_two.prime.exists_mem_multiset_dvd (two.trans this)
      exact (Nat.not_even_iff_odd.mpr (h.1 k hk)) (even_iff_two_dvd.mpr d)
    have cop : (2 : ℤ).gcd (orderOf x.val) = 1 := by
      change Nat.gcd 2 (orderOf x.val) = 1
      exact Nat.Coprime.symm (Nat.coprime_two_right.mpr odd)
    have type := ((Arche.Lessons.Astra.PermutationsConjugacy1.Powers.certificate x.val).1 2 cop).1
    have e : (x ^ 2).val = x.val ^ (2 : ℤ) := by rw [zpow_ofNat]; rfl
    rw [e, type]
    exact h
  · let x : alternatingGroup (Fin 4) := ⟨c[0, 1, 2], by rw [mem_alternatingGroup]; decide⟩
    have cube : x ^ 3 = 1 := by decide +kernel
    refine ⟨x, rfl, ?_, cube, ?_⟩
    · rw [splits_iff (by omega), commutesWithOdd_iff, not_not,
        show x.val.cycleType = {3} by decide +kernel]
      decide
    · rw [cube, splits_iff (by omega), not_not, commutesWithOdd_iff, OneMemClass.coe_one,
        cycleType_one]
      decide

/-- x.grp.permutations.class-splitting.14.solution -/
theorem ex14.{u} {G : Type u} [Group G] (H : Subgroup G) (two : H.index = 2) (x : G) (hx : x ∈ H) :
    let GK : Set G := {y | ∃ g : G, y = g * x * g⁻¹}
    let K : G → Set G := fun z => {y | ∃ h ∈ H, y = h * z * h⁻¹}
    -- the multiplication of inside and outside elements
    (H.Normal ∧ ∀ a b : G, a * b ∈ H ↔ (a ∈ H ↔ b ∈ H)) ∧
    -- (a)
    GK ⊆ H ∧
    -- (b)
    ((∃ t, t ∉ H ∧ t * x = x * t) → GK = K x) ∧
    -- (c)
    ((¬ ∃ t, t ∉ H ∧ t * x = x * t) → ∀ t, t ∉ H →
      GK = K x ∪ K (t * x * t⁻¹) ∧ K x ≠ K (t * x * t⁻¹) ∧ Disjoint (K x) (K (t * x * t⁻¹)) ∧
      Set.BijOn (MulAut.conj t) (K x) (K (t * x * t⁻¹)) ∧
      Set.BijOn (MulAut.conj t) (K (t * x * t⁻¹)) (K x) ∧
      Cardinal.mk (K x) = Cardinal.mk (K (t * x * t⁻¹))) := by
  intro GK K
  have normal : H.Normal := Subgroup.normal_of_index_eq_two two
  have mul : ∀ a b : G, a * b ∈ H ↔ (a ∈ H ↔ b ∈ H) :=
    fun a b => Subgroup.mul_mem_iff_of_index_two two
  have sub : K x ⊆ GK := fun y ⟨h, _, e⟩ => ⟨h, e⟩
  refine ⟨⟨normal, mul⟩, ?_, ?_, ?_⟩
  · rintro y ⟨g, rfl⟩
    exact normal.conj_mem x hx g
  · rintro ⟨t, ht, comm⟩
    refine Set.Subset.antisymm ?_ sub
    rintro y ⟨σ, rfl⟩
    by_cases hσ : σ ∈ H
    · exact ⟨σ, hσ, rfl⟩
    · refine ⟨σ * t, (mul _ _).mpr (iff_of_false hσ ht), ?_⟩
      rw [mul_inv_rev, mul_assoc σ t x, comm]
      group
  · intro no t ht
    have hti : t⁻¹ ∉ H := fun h => ht (inv_mem_iff.mp h)
    have union : GK = K x ∪ K (t * x * t⁻¹) := by
      refine Set.Subset.antisymm ?_ (Set.union_subset sub ?_)
      · rintro y ⟨σ, rfl⟩
        by_cases hσ : σ ∈ H
        · exact Or.inl ⟨σ, hσ, rfl⟩
        · exact Or.inr ⟨σ * t⁻¹, (mul _ _).mpr (iff_of_false hσ hti), by group⟩
      · rintro y ⟨h, -, rfl⟩
        exact ⟨h * t, by group⟩
    have disj : Disjoint (K x) (K (t * x * t⁻¹)) := by
      rw [Set.disjoint_left]
      rintro y ⟨g, hg, rfl⟩ ⟨h, hh, e⟩
      have fixes : (g⁻¹ * h * t) * x * (g⁻¹ * h * t)⁻¹ = x := by
        calc _ = g⁻¹ * (h * (t * x * t⁻¹) * h⁻¹) * g := by group
          _ = _ := by rw [← e]; group
      refine no ⟨g⁻¹ * h * t, fun m => ht ?_, mul_inv_eq_iff_eq_mul.mp fixes⟩
      exact (H.mul_mem_cancel_left (mul_mem (inv_mem hg) hh)).mp m
    have ne : K x ≠ K (t * x * t⁻¹) := by
      intro e
      have m : x ∈ K x := ⟨1, one_mem _, by group⟩
      exact Set.disjoint_left.mp disj m (e ▸ m)
    have into (u z : G) : Set.MapsTo (MulAut.conj u) (K z) (K (u * z * u⁻¹)) := by
      rintro y ⟨g, hg, rfl⟩
      exact ⟨u * g * u⁻¹, normal.conj_mem g hg u, by rw [MulAut.conj_apply]; group⟩
    have back : t⁻¹ * (t * x * t⁻¹) * t⁻¹⁻¹ = x := by group
    have first : Set.BijOn (MulAut.conj t) (K x) (K (t * x * t⁻¹)) := by
      refine ⟨into t x, (MulAut.conj t).injective.injOn, fun y hy => ?_⟩
      have h := into t⁻¹ _ hy
      rw [back] at h
      exact ⟨_, h, by simp only [MulAut.conj_apply]; group⟩
    have whole : Set.BijOn (MulAut.conj t) GK GK := by
      have maps (u : G) : Set.MapsTo (MulAut.conj u) GK GK := by
        rintro y ⟨g, rfl⟩
        exact ⟨u * g, by rw [MulAut.conj_apply]; group⟩
      refine ⟨maps t, (MulAut.conj t).injective.injOn, fun y hy => ?_⟩
      exact ⟨_, maps t⁻¹ hy, by simp only [MulAut.conj_apply]; group⟩
    have second : Set.BijOn (MulAut.conj t) (K (t * x * t⁻¹)) (K x) := by
      have maps : Set.MapsTo (MulAut.conj t) (K (t * x * t⁻¹)) (K x) := by
        intro y hy
        have mem := whole.mapsTo (show y ∈ GK from union ▸ Or.inr hy)
        rw [union] at mem
        rcases mem with h | h
        · exact h
        · obtain ⟨z, hz, e⟩ := first.surjOn h
          have := (MulAut.conj t).injective e
          exact (Set.disjoint_left.mp disj (this ▸ hz) hy).elim
      refine ⟨maps, (MulAut.conj t).injective.injOn, fun y hy => ?_⟩
      obtain ⟨z, hz, e⟩ := whole.surjOn (show y ∈ GK from sub hy)
      rw [union] at hz
      rcases hz with h | h
      · have m := first.mapsTo h
        rw [e] at m
        exact (Set.disjoint_left.mp disj hy m).elim
      · exact ⟨z, h, e⟩
    exact ⟨union, ne, disj, first, second,
      Cardinal.mk_congr (first.equiv _)⟩

end Arche.Lessons.Sol.L3.B34
