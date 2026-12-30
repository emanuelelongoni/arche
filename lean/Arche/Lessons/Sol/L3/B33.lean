import Mathlib
import Arche.Lessons.CertFour.PermCycles.TwiceOdd
import Arche.Lessons.CertFour.PermSmall.Classes
import Arche.Lessons.Astra.PermutationsClassSplitting1.Split
import Arche.Lessons.Astra.PermutationsClassSplitting1.Total
import Arche.Lessons.Astra.PermutationsConjugacy2.Partitions

/-!
Certificates for worked solutions in the permutations cluster: Cayley 20 and 21,
class splitting 01 to 06.
-/

namespace Arche.Lessons.Sol.L3.B33

open Equiv Equiv.Perm
open Arche.Lessons.CertFour.PermSmall.Shared
open Arche.Lessons.Permutations.ClassSplitting

universe u v

/-! ### Cayley 20 -/

theorem unique_odd (m : ℕ) (hm : Odd m) : ∀ (a : ℕ) (G : Type u) [Group G] [Finite G],
    Nat.card G = 2 ^ a * m → (∃ g : G, orderOf g = 2 ^ a) →
    ∃ M : Subgroup G, Nat.card M = m ∧ ∀ L : Subgroup G, Nat.card L = m → L = M := by
  intro a
  induction a with
  | zero =>
    intro G _ _ card _
    rw [pow_zero, one_mul] at card
    refine ⟨⊤, by rw [Subgroup.card_top, card], fun L hL => ?_⟩
    exact Subgroup.eq_top_of_card_eq L (hL.trans card.symm)
  | succ a ih =>
    intro G _ _ card ⟨g, hg⟩
    classical
    have := Fintype.ofFinite G
    obtain ⟨K, -, hN, hi⟩ :=
      (Arche.Lessons.CertFour.PermCycles.TwiceOdd.signOfTheRegularRepresentation (G := G)).1
        (a + 1) m (by omega) hm card ⟨g, hg⟩
    have cK : Nat.card K = 2 ^ a * m := by
      have h := K.card_mul_index
      rw [hi, card, pow_succ] at h
      have : Nat.card K * 2 = (2 ^ a * m) * 2 := by rw [h]; ring
      omega
    have hg2 : g ^ 2 ∈ K := Subgroup.sq_mem_of_index_two hi g
    have o2 : orderOf (⟨g ^ 2, hg2⟩ : K) = 2 ^ a := by
      rw [Subgroup.orderOf_mk, orderOf_pow' g two_ne_zero, hg,
        Nat.gcd_eq_right (dvd_pow_self 2 (by omega)), pow_succ, Nat.mul_div_cancel _ two_pos]
    obtain ⟨M, cM, uniq⟩ := ih K cK ⟨_, o2⟩
    have inK : ∀ L : Subgroup G, Nat.card L = m → L ≤ K := by
      intro L hL
      let f : L →* G ⧸ K := (QuotientGroup.mk' K).comp L.subtype
      have d1 : Nat.card f.range ∣ m := hL ▸ Subgroup.card_range_dvd f
      have d2 : Nat.card f.range ∣ 2 := by
        have := f.range.card_subgroup_dvd_card
        rwa [← Subgroup.index_eq_card, hi] at this
      have one : Nat.card f.range = 1 :=
        Nat.eq_one_of_dvd_coprimes (Nat.coprime_two_right.mpr hm) d1 d2
      intro x hx
      have : f ⟨x, hx⟩ ∈ f.range := ⟨_, rfl⟩
      rw [Subgroup.card_eq_one.mp one, Subgroup.mem_bot] at this
      exact (QuotientGroup.eq_one_iff x).mp this
    have sub : ∀ L : Subgroup G, Nat.card L = m → L.subgroupOf K = M := by
      intro L hL
      apply uniq
      rw [Nat.card_congr (Subgroup.subgroupOfEquivOfLe (inK L hL)).toEquiv, hL]
    refine ⟨M.map K.subtype, ?_, fun L hL => ?_⟩
    · rw [Subgroup.card_map_of_injective K.subtype_injective, cM]
    · rw [← sub L hL, Subgroup.map_subgroupOf_eq_of_le (inK L hL)]

theorem normal_odd (a m : ℕ) (hm : Odd m) (G : Type u) [Group G] [Finite G]
    (card : Nat.card G = 2 ^ a * m) (hg : ∃ g : G, orderOf g = 2 ^ a) :
    ∃ N : Subgroup G, N.Normal ∧ Nat.card N = m ∧ ∀ L : Subgroup G, Nat.card L = m → L = N := by
  obtain ⟨M, cM, uniq⟩ := unique_odd m hm a G card hg
  refine ⟨M, ⟨fun x hx g => ?_⟩, cM, uniq⟩
  have h : M.map (MulAut.conj g).toMonoidHom = M := by
    apply uniq
    rw [Subgroup.card_map_of_injective (MulAut.conj g).injective, cM]
  rw [← h]
  exact ⟨x, hx, rfl⟩

theorem a4_data : (∀ x : alternatingGroup (Fin 4), x ^ 4 = 1 → x ^ 2 = 1) ∧
    (∀ x : alternatingGroup (Fin 4), x ≠ 1 → x ^ 3 = 1 →
      3 < (insert 1 (Finset.univ.image fun g : alternatingGroup (Fin 4) => g * x * g⁻¹)).card) := by
  decide +kernel

/-- x.grp.permutations.cayley.20.solution -/
theorem cayley20 :
    (∀ (a m : ℕ), Odd m → ∀ (G : Type u) [Group G] [Finite G], Nat.card G = 2 ^ a * m →
      (∃ g : G, orderOf g = 2 ^ a) →
      ∃ N : Subgroup G, N.Normal ∧ Nat.card N = m ∧ ∀ L : Subgroup G, Nat.card L = m → L = N) ∧
    (∃ N : Subgroup (QuaternionGroup 3), N.Normal ∧ Nat.card N = 3 ∧
      ∀ L : Subgroup (QuaternionGroup 3), Nat.card L = 3 → L = N) ∧
    (Nat.card (alternatingGroup (Fin 4)) = 4 * 3 ∧
      (¬ ∃ g : alternatingGroup (Fin 4), orderOf g = 4) ∧
      ¬ ∃ N : Subgroup (alternatingGroup (Fin 4)), N.Normal ∧ Nat.card N = 3) := by
  refine ⟨fun a m hm G _ _ => normal_odd a m hm G, ?_, ?_, ?_, ?_⟩
  · refine normal_odd 2 3 (by decide) _ ?_ ⟨QuaternionGroup.xa 0, QuaternionGroup.orderOf_xa 0⟩
    rw [Nat.card_eq_fintype_card, QuaternionGroup.card]
    rfl
  · rw [alternatingGroup.card_of_card_eq_four (Nat.card_fin 4)]
  · rintro ⟨g, hg⟩
    have h4 : g ^ 4 = 1 := by
      have := pow_orderOf_eq_one g
      rwa [hg] at this
    have := orderOf_dvd_of_pow_eq_one (a4_data.1 g h4)
    rw [hg] at this
    exact absurd (Nat.le_of_dvd two_pos this) (by omega)
  · rintro ⟨N, hN, c⟩
    classical
    have ne : N ≠ ⊥ := by
      intro h
      rw [h, Subgroup.card_bot] at c
      omega
    obtain ⟨x, hx, x1⟩ := N.bot_or_exists_ne_one.resolve_left ne
    have x3 : x ^ 3 = 1 := by
      have : (⟨x, hx⟩ : N) ^ 3 = 1 := c ▸ pow_card_eq_one'
      exact congrArg Subtype.val this
    have sub : insert 1 (Finset.univ.image fun g : alternatingGroup (Fin 4) => g * x * g⁻¹) ⊆
        (N : Set (alternatingGroup (Fin 4))).toFinset := by
      intro y hy
      rw [Set.mem_toFinset]
      rcases Finset.mem_insert.mp hy with rfl | hy
      · exact N.one_mem
      obtain ⟨g, -, rfl⟩ := Finset.mem_image.mp hy
      exact hN.conj_mem x hx g
    have := Finset.card_le_card sub
    rw [Set.toFinset_card, ← Nat.card_eq_fintype_card] at this
    have e : Nat.card (N : Set (alternatingGroup (Fin 4))) = 3 := c
    have := a4_data.2 x x1 x3
    omega

/-! ### Cayley 21 -/

/-- x.grp.permutations.cayley.21.solution -/
theorem cayley21 :
    (∀ (n : ℕ), 1 ≤ n → ∀ (ι : Type v) (G : ι → Type u) [∀ i, Group (G i)],
      (∀ i, Nat.card (G i) = n) → (∀ i j, Nonempty (G i ≃* G j) → i = j) →
      Finite ι ∧ Nat.card ι ≤ n.factorial.choose n ∧ Nat.card ι ≤ n ^ (n ^ 2)) ∧
    (Nat.factorial 3).choose 3 = 20 ∧ 3 ^ (3 ^ 2) = 19683 ∧
    (∃ G : Type, ∃ _ : Group G, Nat.card G = 3) ∧
    (∀ (G H : Type u) [Group G] [Group H], Nat.card G = 3 → Nat.card H = 3 →
      Nonempty (G ≃* H)) := by
  refine ⟨?_, by decide, by decide,
    ⟨Multiplicative (ZMod 3), inferInstance, by
      rw [Nat.card_eq_fintype_card]; rfl⟩, ?_⟩
  swap
  · intro G H _ _ hG hH
    have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
    have := isCyclic_of_prime_card hG
    have := isCyclic_of_prime_card hH
    exact ⟨mulEquivOfCyclicCardEq (hG.trans hH.symm)⟩
  intro n hn ι G _ card distinct
  classical
  have fin : ∀ i, Finite (G i) := fun i => Nat.finite_of_card_ne_zero (by rw [card]; omega)
  have e : ∀ i, G i ≃ Fin n := fun i => Finite.equivFinOfCardEq (card i)
  -- the Cayley embedding into `Sₙ`
  let f : ∀ i, G i →* Perm (Fin n) := fun i =>
    (e i).permCongrHom.toMonoidHom.comp (MulAction.toPermHom (G i) (G i))
  have finj : ∀ i, Function.Injective (f i) := fun i =>
    (e i).permCongrHom.injective.comp (MulAction.toPerm_injective (α := G i) (β := G i))
  let S : ι → {s : Finset (Perm (Fin n)) // s ∈ Finset.powersetCard n Finset.univ} := fun i =>
    ⟨(f i).range.carrier.toFinset, by
      rw [Finset.mem_powersetCard]
      refine ⟨Finset.subset_univ _, ?_⟩
      rw [Set.toFinset_card, ← Nat.card_eq_fintype_card]
      exact (Nat.card_range_of_injective (finj i)).trans (card i)⟩
  have Sinj : Function.Injective S := by
    intro i j h
    apply distinct
    have h' : (f i).range = (f j).range := by
      apply SetLike.coe_injective
      exact Set.toFinset_inj.mp (congrArg Subtype.val h)
    exact ⟨(MonoidHom.ofInjective (finj i)).trans
      ((MulEquiv.subgroupCongr h').trans (MonoidHom.ofInjective (finj j)).symm)⟩
  -- multiplication tables
  let T : ι → (Fin n → Fin n → Fin n) := fun i x y => e i ((e i).symm x * (e i).symm y)
  have Tinj : Function.Injective T := by
    intro i j h
    apply distinct
    refine ⟨{ (e i).trans (e j).symm with map_mul' := fun a b => ?_ }⟩
    have := congrFun (congrFun h (e i a)) (e i b)
    simp only [T, Equiv.symm_apply_apply] at this
    change (e j).symm (e i (a * b)) = (e j).symm (e i a) * (e j).symm (e i b)
    rw [this, Equiv.symm_apply_apply]
  have finι : Finite ι := Finite.of_injective T Tinj
  refine ⟨finι, ?_, ?_⟩
  · refine (Nat.card_le_card_of_injective S Sinj).trans (le_of_eq ?_)
    rw [Nat.card_eq_fintype_card, Fintype.card_coe, Finset.card_powersetCard, Finset.card_univ,
      Fintype.card_perm, Fintype.card_fin]
  · refine (Nat.card_le_card_of_injective T Tinj).trans (le_of_eq ?_)
    rw [Nat.card_fun, Nat.card_fun, Nat.card_fin, ← pow_mul, sq]

/-! ### Class splitting -/

open Arche.Lessons.Astra.PermutationsClassSplitting1 in
theorem splits_iff {n : ℕ} (hn : 2 ≤ n) (x : alternatingGroup (Fin n)) :
    (pieces (snClass x.val)).ncard = 2 ↔ DistinctOdd n x.val.cycleType :=
  (Split.certificate hn x).1.trans (Split.flags x.val)

theorem type_bounds {n : ℕ} (x : Perm (Fin n)) :
    x.cycleType.sum ≤ n ∧ ∀ a ∈ x.cycleType, 2 ≤ a := by
  refine ⟨?_, fun a h => two_le_of_mem_cycleType h⟩
  rw [sum_cycleType]
  exact (Finset.card_le_univ _).trans (by simp)

theorem exists_type (n : ℕ) (m : Multiset ℕ) (h : m.sum ≤ n ∧ ∀ a ∈ m, 2 ≤ a)
    (ev : Even (m.sum + m.card)) : ∃ x : alternatingGroup (Fin n), x.val.cycleType = m := by
  obtain ⟨g, rfl⟩ := (exists_with_cycleType_iff (Fin n)).mpr (by simpa using h)
  exact ⟨⟨g, mem_alternatingGroup.mpr (by rw [sign_of_cycleType, ev.neg_one_pow])⟩, rfl⟩

theorem list89 : ∀ s ∈ (Finset.range 10).powerset, (∀ c ∈ s, Odd c ∧ 2 ≤ c) →
    (8 ≤ s.val.sum + 1 → s.val.sum ≤ 8 → s.val = {7} ∨ s.val = {5, 3}) ∧
    (9 ≤ s.val.sum + 1 → s.val.sum ≤ 9 → s.val = {9} ∨ s.val = {5, 3}) := by
  decide +kernel

theorem as_set {n : ℕ} (hn : n ≤ 9) {m : Multiset ℕ} (h : m.sum ≤ n ∧ ∀ a ∈ m, 2 ≤ a)
    (d : DistinctOdd n m) :
    ∃ s ∈ (Finset.range 10).powerset, (∀ c ∈ s, Odd c ∧ 2 ≤ c) ∧ s.val = m := by
  refine ⟨⟨m, d.2.2⟩, ?_, fun c hc => ⟨d.1 c hc, h.2 c hc⟩, rfl⟩
  rw [Finset.mem_powerset]
  intro c hc
  have := Multiset.le_sum_of_mem (show c ∈ m from hc)
  rw [Finset.mem_range]
  omega

open Arche.Lessons.Astra.PermutationsClassSplitting1 in
theorem row (n : ℕ) (hn : 2 ≤ n) (m : Multiset ℕ) (h : m.sum ≤ n ∧ ∀ a ∈ m, 2 ≤ a)
    (ev : Even (m.sum + m.card)) (d : DistinctOdd n m) (c half : ℕ) (hc : countS n m = c)
    (hh : c / 2 = half) :
    (∃ x : alternatingGroup (Fin n), x.val.cycleType = m) ∧
    ∀ x : alternatingGroup (Fin n), x.val.cycleType = m →
      (snClass x.val).ncard = c ∧ (pieces (snClass x.val)).ncard = 2 ∧
      ∀ C ∈ pieces (snClass x.val), C.ncard = half := by
  refine ⟨exists_type n m h ev, fun x hx => ?_⟩
  have s : (snClass x.val).ncard = c := by rw [ncard_snClass, hx, hc]
  have two := (splits_iff hn x).mpr (hx ▸ d)
  refine ⟨s, two, fun C hC => ?_⟩
  have good := (Split.flags x.val).mpr (hx ▸ d)
  rw [((Split.certificate hn x).2.1 good).2 C hC, ← Split.size x.val (hx ▸ d), s, hh]

open Arche.Lessons.Astra.PermutationsClassSplitting1 in
/-- x.grp.permutations.class-splitting.01.solution -/
theorem splitting01 :
    (∀ x : alternatingGroup (Fin 8), (pieces (snClass x.val)).ncard = 2 ↔
      x.val.cycleType = {7} ∨ x.val.cycleType = {5, 3}) ∧
    (∀ x : alternatingGroup (Fin 9), (pieces (snClass x.val)).ncard = 2 ↔
      x.val.cycleType = {9} ∨ x.val.cycleType = {5, 3}) ∧
    (∀ (n : ℕ) (m : Multiset ℕ) (c half : ℕ),
      (n, m, c, half) ∈ ([(8, {7}, 5760, 2880), (8, {5, 3}, 2688, 1344),
        (9, {9}, 40320, 20160), (9, {5, 3}, 24192, 12096)] : List (ℕ × Multiset ℕ × ℕ × ℕ)) →
      (∃ x : alternatingGroup (Fin n), x.val.cycleType = m) ∧
      ∀ x : alternatingGroup (Fin n), x.val.cycleType = m →
        (snClass x.val).ncard = c ∧ (pieces (snClass x.val)).ncard = 2 ∧
        ∀ C ∈ pieces (snClass x.val), C.ncard = half) := by
  refine ⟨fun x => ?_, fun x => ?_, fun n m c half h => ?_⟩
  · rw [splits_iff (by omega)]
    constructor
    · intro d
      obtain ⟨s, hs, hp, e⟩ := as_set (by omega) (type_bounds x.val) d
      rw [← e]
      exact (list89 s hs hp).1 (e ▸ d.2.1) (e ▸ (type_bounds x.val).1)
    · rintro (h | h) <;> rw [h] <;> decide
  · rw [splits_iff (by omega)]
    constructor
    · intro d
      obtain ⟨s, hs, hp, e⟩ := as_set (by omega) (type_bounds x.val) d
      rw [← e]
      exact (list89 s hs hp).2 (e ▸ d.2.1) (e ▸ (type_bounds x.val).1)
    · rintro (h | h) <;> rw [h] <;> decide
  · simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
    rcases h with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ |
      ⟨rfl, rfl, rfl, rfl⟩ <;>
    exact row _ (by omega) _ (by decide) (by decide) (by decide) _ _ (by decide +kernel) rfl

def y2 : Perm (Fin 5) := c[0, 1, 2, 4, 3]
def x2 : Perm (Fin 5) := c[0, 1, 2, 3, 4]
def five : Finset (Perm (Fin 5)) :=
  {c[3, 4], c[0, 1, 2, 3], c[0, 2, 4] * c[1, 3], c[0, 3, 2] * c[1, 4], c[0, 4, 2, 1]}

theorem data02 :
    (∀ s : Perm (Fin 5), s * y2 * s⁻¹ = x2 ↔ s ∈ five) ∧ five.card = 5 ∧
    (∀ s ∈ five, sign s = -1) ∧ sign x2 = 1 ∧ sign y2 = 1 ∧
    (∀ s : Perm (Fin 5), s ∈ five ↔ ∃ j : Fin 5, s = c[3, 4] * y2 ^ j.val) ∧
    (∀ s : Perm (Fin 5), s * y2 = y2 * s ↔ ∃ j : Fin 5, s = y2 ^ j.val) ∧
    (∀ j : Fin 5, sign (y2 ^ j.val) = 1) := by
  decide +kernel

/-- x.grp.permutations.class-splitting.02.solution -/
theorem splitting02 :
    (∀ s : Perm (Fin 5), s * y2 * s⁻¹ = x2 ↔ s ∈ five) ∧ five.card = 5 ∧
    (∀ s ∈ five, sign s = -1) ∧ sign x2 = 1 ∧ sign y2 = 1 ∧
    (∀ s : Perm (Fin 5), s ∈ five ↔ ∃ j : Fin 5, s = c[3, 4] * y2 ^ j.val) ∧
    (∀ s : Perm (Fin 5), s * y2 = y2 * s ↔ ∃ j : Fin 5, s = y2 ^ j.val) ∧
    (∀ j : Fin 5, sign (y2 ^ j.val) = 1) ∧
    IsConj y2 x2 ∧ (¬ ∃ s ∈ alternatingGroup (Fin 5), s * y2 * s⁻¹ = x2) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := data02
  refine ⟨h1, h2, h3, h4, h5, h6, h7, h8, ?_, ?_⟩
  · exact isConj_iff.mpr ⟨c[3, 4], (h1 _).mpr (by decide)⟩
  · rintro ⟨s, hs, e⟩
    have := h3 s ((h1 s).mp e)
    rw [mem_alternatingGroup.mp hs] at this
    exact absurd this (by decide)

theorem odd_conjugator {n : ℕ} {x y : Perm (Fin n)} (central : ∀ t, t * x = x * t → sign t = 1)
    {h : Perm (Fin n)} (hh : h * x * h⁻¹ = y) (hs : sign h = -1) :
    ∀ g : Perm (Fin n), g * x * g⁻¹ = y → sign g = -1 := by
  intro g hg
  have comm : (h⁻¹ * g) * x = x * (h⁻¹ * g) := by
    have e : g * x * g⁻¹ = h * x * h⁻¹ := hg.trans hh.symm
    calc (h⁻¹ * g) * x = h⁻¹ * (g * x * g⁻¹) * g := by group
      _ = h⁻¹ * (h * x * h⁻¹) * g := by rw [e]
      _ = x * (h⁻¹ * g) := by group
  have := central _ comm
  rw [map_mul, map_inv, hs] at this
  rcases Int.units_eq_one_or (sign g) with q | q
  · rw [q] at this
    exact absurd this (by decide)
  · exact q

open Arche.Lessons.Astra.PermutationsClassSplitting1 in
theorem central_even {n : ℕ} {x : Perm (Fin n)} (d : DistinctOdd n x.cycleType) :
    ∀ t, t * x = x * t → sign t = 1 := by
  intro t ht
  rcases Int.units_eq_one_or (sign t) with q | q
  · exact q
  · exact absurd d ((commutesWithOdd_iff x).mp ⟨t, q, ht⟩)

theorem centraliser_card {n : ℕ} (x : Perm (Fin n)) (m : Multiset ℕ) (h : x.cycleType = m) :
    Nat.card (Subgroup.centralizer {x}) =
      (n - m.sum).factorial * m.prod * ∏ a ∈ m.toFinset, (m.count a).factorial := by
  rw [nat_card_centralizer, Fintype.card_fin, h]

theorem powers_eq_centraliser {n k : ℕ} {x : Perm (Fin n)} (ho : orderOf x = k)
    (hc : Nat.card (Subgroup.centralizer {x}) = k) :
    Subgroup.centralizer {x} = Subgroup.zpowers x := by
  symm
  apply Subgroup.eq_of_le_of_card_ge
  · rw [Subgroup.zpowers_le, Subgroup.mem_centralizer_singleton_iff]
    exact Commute.refl _
  · rw [Nat.card_zpowers, ho, hc]

def w5 : Perm (Fin 6) := c[0, 1, 2, 3, 4]

theorem w5_data : w5.cycleType = {5} ∧ orderOf w5 = 5 := by
  have h : w5.cycleType = {5} := by decide +kernel
  exact ⟨h, by rw [← lcm_cycleType, h]; rfl⟩

theorem w5_central : Nat.card (Subgroup.centralizer {w5}) = 5 ∧
    Subgroup.centralizer {w5} = Subgroup.zpowers w5 ∧
    ∀ t, t * w5 = w5 * t → sign t = 1 := by
  have c : Nat.card (Subgroup.centralizer {w5}) = 5 := by
    rw [centraliser_card w5 {5} w5_data.1]
    decide
  exact ⟨c, powers_eq_centraliser w5_data.2 c,
    central_even (by rw [w5_data.1]; decide)⟩

open Arche.Lessons.Astra.PermutationsClassSplitting1 in
theorem n_cycles (n : ℕ) (hn : 3 ≤ n) (ho : Odd n) :
    {C : Set (Perm (Fin n)) | ∃ x : alternatingGroup (Fin n), x.val.cycleType = {n} ∧
      C = anClass x}.ncard = 2 ∧
    ∃ k, ∀ C ∈ {C : Set (Perm (Fin n)) | ∃ x : alternatingGroup (Fin n), x.val.cycleType = {n} ∧
      C = anClass x}, C.ncard = k := by
  obtain ⟨x, hx⟩ := exists_type n {n} ⟨by simp, by simp; omega⟩ (by
    rw [Multiset.sum_singleton, Multiset.card_singleton]
    exact ho.add_one)
  have d : DistinctOdd n x.val.cycleType := by
    rw [hx]
    exact ⟨by simpa using ho, by simp, Multiset.nodup_singleton _⟩
  have e : {C : Set (Perm (Fin n)) | ∃ x : alternatingGroup (Fin n), x.val.cycleType = {n} ∧
      C = anClass x} = pieces (snClass x.val) := by
    ext C
    constructor
    · rintro ⟨y, hy, rfl⟩
      refine ⟨y, ?_, rfl⟩
      obtain ⟨g, hg⟩ := isConj_iff.mp
        (isConj_iff_cycleType_eq.mpr (hx.trans hy.symm) : IsConj x.val y.val)
      exact ⟨g, hg.symm⟩
    · rintro ⟨y, ⟨g, hg⟩, rfl⟩
      exact ⟨y, by rw [hg, cycleType_conj, hx], rfl⟩
  rw [e]
  have good := (Split.flags x.val).mpr d
  exact ⟨(splits_iff (by omega) x).mpr d, _, ((Split.certificate (by omega) x).2.1 good).2⟩

def a3 : Perm (Fin 5) := c[0, 1, 2]
def b6 : Perm (Fin 6) := c[1, 0, 2, 3, 4]
def c7 : Perm (Fin 7) := c[0, 1, 2] * c[3, 4, 5]
def d9 : Perm (Fin 9) := c[0, 1, 2, 3, 4] * c[5, 6, 7]
def f8 : Perm (Fin 8) := c[0, 1, 2, 3] * c[4, 5]

theorem b6_odd : ∀ g : Perm (Fin 6), g * w5 * g⁻¹ = b6 → sign g = -1 :=
  odd_conjugator w5_central.2.2 (h := c[0, 1]) (by decide +kernel) (by decide)

open Arche.Lessons.Astra.PermutationsClassSplitting1 in
/-- x.grp.permutations.class-splitting.03.solution -/
theorem splitting03 :
    -- (a) true
    (sign (c[1, 2] * c[3, 4] : Perm (Fin 5)) = 1 ∧
      (c[1, 2] * c[3, 4]) * a3 * (c[1, 2] * c[3, 4])⁻¹ = c[0, 2, 1] ∧
      a3.cycleType = {3} ∧ ¬ DistinctOdd 5 {3} ∧ (pieces (snClass a3)).ncard ≠ 2) ∧
    -- (b) false
    (w5.cycleType = {5} ∧ b6.cycleType = {5} ∧ DistinctOdd 6 {5} ∧
      (pieces (snClass w5)).ncard = 2 ∧
      c[0, 1] * w5 * (c[0, 1])⁻¹ = b6 ∧ Nat.card (Subgroup.centralizer {w5}) = 5 ∧
      Subgroup.centralizer {w5} = Subgroup.zpowers w5 ∧
      (∀ g : Perm (Fin 6), g * w5 * g⁻¹ = b6 → sign g = -1) ∧
      ¬ ∀ x y : Perm (Fin 6), x.cycleType = {5} → y.cycleType = {5} →
        ∃ g ∈ alternatingGroup (Fin 6), g * x * g⁻¹ = y) ∧
    -- (c) false
    (c7.cycleType = {3, 3} ∧ sign (c[0, 3] * c[1, 4] * c[2, 5] : Perm (Fin 7)) = -1 ∧
      (c[0, 3] * c[1, 4] * c[2, 5]) * c7 = c7 * (c[0, 3] * c[1, 4] * c[2, 5]) ∧
      (pieces (snClass c7)).ncard ≠ 2) ∧
    -- (d) true
    (d9.cycleType = {5, 3} ∧ (pieces (snClass d9)).ncard = 2) ∧
    -- (e) true
    (∀ n, 3 ≤ n → Odd n →
      {C : Set (Perm (Fin n)) | ∃ x : alternatingGroup (Fin n), x.val.cycleType = {n} ∧
        C = anClass x}.ncard = 2 ∧
      ∃ k, ∀ C ∈ {C : Set (Perm (Fin n)) | ∃ x : alternatingGroup (Fin n), x.val.cycleType = {n} ∧
        C = anClass x}, C.ncard = k) ∧
    -- (f) false
    (f8.cycleType = {4, 2} ∧ sign f8 = 1 ∧ sign (c[0, 1, 2, 3] : Perm (Fin 8)) = -1 ∧
      c[0, 1, 2, 3] * f8 = f8 * c[0, 1, 2, 3] ∧ (pieces (snClass f8)).ncard ≠ 2) := by
  have ta : a3.cycleType = {3} := by decide +kernel
  have tb : b6.cycleType = {5} := by decide +kernel
  have tc : c7.cycleType = {3, 3} := by decide +kernel
  have td : d9.cycleType = {5, 3} := by decide +kernel
  have tf : f8.cycleType = {4, 2} := by decide +kernel
  have ea : a3 ∈ alternatingGroup (Fin 5) := by
    rw [mem_alternatingGroup, sign_of_cycleType, ta]; decide
  have ew : w5 ∈ alternatingGroup (Fin 6) := by
    rw [mem_alternatingGroup, sign_of_cycleType, w5_data.1]; decide
  have na : (pieces (snClass a3)).ncard ≠ 2 := by
    intro h
    have := (splits_iff (by omega) ⟨a3, ea⟩).mp h
    rw [ta] at this
    exact absurd this (by decide)
  have sw : (pieces (snClass w5)).ncard = 2 :=
    (splits_iff (by omega) ⟨w5, ew⟩).mpr (show DistinctOdd 6 w5.cycleType by
      rw [w5_data.1]; decide)
  have ec : c7 ∈ alternatingGroup (Fin 7) := by
    rw [mem_alternatingGroup, sign_of_cycleType, tc]; decide
  have ed : d9 ∈ alternatingGroup (Fin 9) := by
    rw [mem_alternatingGroup, sign_of_cycleType, td]; decide
  have ef : f8 ∈ alternatingGroup (Fin 8) := by
    rw [mem_alternatingGroup, sign_of_cycleType, tf]; decide
  refine ⟨⟨by decide, by decide +kernel, ta, by decide, na⟩,
    ⟨w5_data.1, tb, by decide, sw, by decide +kernel, w5_central.1, w5_central.2.1, b6_odd, ?_⟩,
    ⟨tc, by decide, by decide +kernel, ?_⟩, ⟨td, ?_⟩, n_cycles,
    ⟨tf, mem_alternatingGroup.mp ef, by decide, by decide +kernel, ?_⟩⟩
  · intro h
    obtain ⟨g, hg, e⟩ := h w5 b6 w5_data.1 tb
    have := b6_odd g e
    rw [mem_alternatingGroup.mp hg] at this
    exact absurd this (by decide)
  · intro h
    have := (splits_iff (by omega) ⟨c7, ec⟩).mp h
    rw [tc] at this
    exact absurd this (by decide)
  · exact (splits_iff (by omega) ⟨d9, ed⟩).mpr (show DistinctOdd 9 d9.cycleType by rw [td]; decide)
  · intro h
    have := (splits_iff (by omega) ⟨f8, ef⟩).mp h
    rw [tf] at this
    exact absurd this (by decide)

abbrev A5 := alternatingGroup (Fin 5)
def t22 : Perm (Fin 5) := c[0, 1] * c[2, 3]
def t3 : Perm (Fin 5) := c[0, 1, 2]

/-- Order of the centraliser in `S₅`. -/
def cS (g : Perm (Fin 5)) : ℕ := (Finset.univ.filter fun h => h * g = g * h).card
/-- Order of the centraliser in `A₅`. -/
def cA (g : Perm (Fin 5)) : ℕ :=
  (Finset.univ.filter fun h : Perm (Fin 5) => h * g = g * h ∧ sign h = 1).card
/-- Size of the class in `A₅`. -/
def kA (g : Perm (Fin 5)) : ℕ := (Finset.univ.image fun h : A5 => h.val * g * h.val⁻¹).card

theorem card_cent (g : Perm (Fin 5)) : Nat.card (Subgroup.centralizer {g}) = cS g := by
  unfold cS
  rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card]
  exact Nat.card_congr (Equiv.subtypeEquivRight fun h => by
    rw [Subgroup.mem_centralizer_singleton_iff]; rfl)

theorem card_centA (g : A5) : Nat.card (Subgroup.centralizer {g}) = cA g.val := by
  unfold cA
  rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card]
  refine Nat.card_congr ((Equiv.subtypeEquivRight fun h : A5 => ?_).trans
    ((Equiv.subtypeSubtypeEquivSubtypeInter (fun h : Perm (Fin 5) => h ∈ alternatingGroup (Fin 5))
      (fun h => h * g.val = g.val * h)).trans (Equiv.subtypeEquivRight fun h => ?_)))
  · rw [Subgroup.mem_centralizer_singleton_iff]
    exact Subtype.ext_iff
  · rw [mem_alternatingGroup, and_comm]

theorem data04 :
    (cS 1 = 120 ∧ cA 1 = 60 ∧ kA 1 = 1) ∧
    (cS t22 = 8 ∧ cA t22 = 4 ∧ kA t22 = 15) ∧
    (cS t3 = 6 ∧ cA t3 = 3 ∧ kA t3 = 20) ∧
    (cS x2 = 5 ∧ cA x2 = 5 ∧ kA x2 = 12) ∧
    (∀ h : Perm (Fin 5), h * x2 = x2 * h → sign h = 1) ∧
    (∀ h : Perm (Fin 5), h * x2 = x2 * h ↔ ∃ j : Fin 5, h = x2 ^ j.val) ∧
    (∀ h : Perm (Fin 5), h * t22 = t22 * h ↔
      h ∈ ({1, c[0, 1], c[2, 3], c[0, 1] * c[2, 3], c[0, 2] * c[1, 3], c[0, 3] * c[1, 2],
        c[0, 2, 1, 3], c[0, 3, 1, 2]} : Finset (Perm (Fin 5)))) ∧
    (∀ h : Perm (Fin 5), h * t22 = t22 * h ∧ sign h = 1 ↔
      h ∈ ({1, c[0, 1] * c[2, 3], c[0, 2] * c[1, 3], c[0, 3] * c[1, 2]} :
        Finset (Perm (Fin 5)))) := by
  decide +kernel

/-- x.grp.permutations.class-splitting.04.solution -/
theorem splitting04 :
    (Nat.card (Subgroup.centralizer {(1 : Perm (Fin 5))}) = 120 ∧
      Nat.card (Subgroup.centralizer {t22}) = 8 ∧ Nat.card (Subgroup.centralizer {t3}) = 6 ∧
      Nat.card (Subgroup.centralizer {x2}) = 5) ∧
    (sign (c[0, 1] : Perm (Fin 5)) = -1 ∧ c[0, 1] * t22 = t22 * c[0, 1] ∧
      sign (c[3, 4] : Perm (Fin 5)) = -1 ∧ c[3, 4] * t3 = t3 * c[3, 4] ∧
      (∀ h : Perm (Fin 5), h * x2 = x2 * h → sign h = 1) ∧
      (∀ h : Perm (Fin 5), h * x2 = x2 * h ↔ ∃ j : Fin 5, h = x2 ^ j.val)) ∧
    (∀ a b c d : A5, a.val = 1 → b.val = t22 → c.val = t3 → d.val = x2 →
      (Nat.card (Subgroup.centralizer {a}) = 60 ∧ (ConjClasses.mk a).carrier.ncard = 1 ∧
        60 * 1 = 60) ∧
      (Nat.card (Subgroup.centralizer {b}) = 4 ∧ (ConjClasses.mk b).carrier.ncard = 15 ∧
        4 * 15 = 60) ∧
      (Nat.card (Subgroup.centralizer {c}) = 3 ∧ (ConjClasses.mk c).carrier.ncard = 20 ∧
        3 * 20 = 60) ∧
      (Nat.card (Subgroup.centralizer {d}) = 5 ∧ (ConjClasses.mk d).carrier.ncard = 12 ∧
        5 * 12 = 60)) ∧
    (∀ h : Perm (Fin 5), h * t22 = t22 * h ↔
      h ∈ ({1, c[0, 1], c[2, 3], c[0, 1] * c[2, 3], c[0, 2] * c[1, 3], c[0, 3] * c[1, 2],
        c[0, 2, 1, 3], c[0, 3, 1, 2]} : Finset (Perm (Fin 5)))) ∧
    (∀ h : Perm (Fin 5), h * t22 = t22 * h ∧ sign h = 1 ↔
      h ∈ ({1, c[0, 1] * c[2, 3], c[0, 2] * c[1, 3], c[0, 3] * c[1, 2]} :
        Finset (Perm (Fin 5)))) := by
  obtain ⟨⟨a1, a2, a3⟩, ⟨b1, b2, b3⟩, ⟨c1, c2, c3⟩, ⟨d1, d2, d3⟩, e, f, g, h⟩ := data04
  have size : ∀ x : A5, (ConjClasses.mk x).carrier.ncard = kA x.val := by
    intro x
    have e1 : (ConjClasses.mk x).carrier =
        ((Finset.univ.image fun k : A5 => k * x * k⁻¹ : Finset A5) : Set A5) := by
      ext z
      rw [ConjClasses.mem_carrier_iff_mk_eq, ConjClasses.mk_eq_mk_iff_isConj, Finset.coe_image,
        Finset.coe_univ, Set.image_univ, Set.mem_range, isConj_comm, isConj_iff]
    have e2 : kA x.val = ((Finset.univ.image fun k : A5 => k * x * k⁻¹).image Subtype.val).card := by
      unfold kA
      rw [Finset.image_image]
      rfl
    rw [e1, Set.ncard_coe_finset, e2, Finset.card_image_of_injective _ Subtype.val_injective]
  refine ⟨⟨by rw [card_cent, a1], by rw [card_cent, b1], by rw [card_cent, c1],
      by rw [card_cent, d1]⟩,
    ⟨by decide, by decide +kernel, by decide, by decide +kernel, e, f⟩, ?_, g, h⟩
  intro a b c d ha hb hc hd
  rw [card_centA, card_centA, card_centA, card_centA, size, size, size, size, ha, hb, hc, hd]
  exact ⟨⟨a2, a3, rfl⟩, ⟨b2, b3, rfl⟩, ⟨c2, c3, rfl⟩, ⟨d2, d3, rfl⟩⟩

def twelve : Finset (Multiset ℕ) :=
  ({{1, 1, 1, 1, 1, 1, 1, 1}, {2, 2, 1, 1, 1, 1}, {2, 2, 2, 2}, {3, 1, 1, 1, 1, 1},
      {3, 2, 2, 1}, {3, 3, 1, 1}, {4, 2, 1, 1}, {4, 4}, {5, 1, 1, 1}, {5, 3}, {6, 2},
      {7, 1}} : Finset (Multiset ℕ))

theorem twelve_data : twelve.card = 12 ∧ ∀ m ∈ twelve,
    (∀ a ∈ m, 0 < a) ∧ m.sum = 8 ∧ Even (m.filter Even).card := by
  decide +kernel

theorem odd_twelve : twelve.filter (fun m => (∀ a ∈ m, Odd a) ∧ m.Nodup) =
    {{7, 1}, {5, 3}} := by
  decide +kernel

theorem even8 : (Finset.univ.filter fun p : Nat.Partition 8 =>
      Even (p.parts.filter Even).card).image (·.parts) = twelve := by
  have c : (Finset.univ.filter fun p : Nat.Partition 8 =>
      Even (p.parts.filter Even).card).card = 12 := by
    have h := (Arche.Lessons.Astra.PermutationsClassSplitting1.Total.certificate.2 6).1
    unfold Arche.Lessons.Astra.PermutationsClassSplitting1.Total.evenTypes at h
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype] at h
    exact h
  symm
  apply Finset.eq_of_subset_of_card_le
  · intro m hm
    obtain ⟨pos, sum, ev⟩ := twelve_data.2 m hm
    rw [Finset.mem_image]
    exact ⟨⟨m, fun h => pos _ h, sum⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ev⟩, rfl⟩
  · rw [twelve_data.1]
    exact Finset.card_image_le.trans c.le

/-- x.grp.permutations.class-splitting.05.solution -/
theorem splitting05 :
    (∀ i : Fin 7, Nat.card (ConjClasses (alternatingGroup (Fin (i.val + 2)))) =
      (![1, 3, 4, 5, 7, 9, 14] : Fin 7 → ℕ) i) ∧
    (∀ i : Fin 7, Nat.card (ConjClasses (Perm (Fin (i.val + 1)))) =
        Nat.card (Nat.Partition (i.val + 1)) ∧
      Nat.card (ConjClasses (Perm (Fin (i.val + 1)))) = (![1, 2, 3, 5, 7, 11, 15] : Fin 7 → ℕ) i) ∧
    (∀ i : Fin 7, Nat.card (ConjClasses (Perm (Fin (i.val + 1)))) <
        Nat.card (ConjClasses (alternatingGroup (Fin (i.val + 2)))) ↔
      i.val + 2 = 3 ∨ i.val + 2 = 4) ∧
    Nat.card (Nat.Partition 8) = 22 ∧
    ((Finset.univ.filter fun p : Nat.Partition 8 =>
      Even (p.parts.filter Even).card).image (·.parts) =
    ({{1, 1, 1, 1, 1, 1, 1, 1}, {2, 2, 1, 1, 1, 1}, {2, 2, 2, 2}, {3, 1, 1, 1, 1, 1},
      {3, 2, 2, 1}, {3, 3, 1, 1}, {4, 2, 1, 1}, {4, 4}, {5, 1, 1, 1}, {5, 3}, {6, 2},
      {7, 1}} : Finset (Multiset ℕ))) ∧
    twelve.filter (fun m => (∀ a ∈ m, Odd a) ∧ m.Nodup) = {{7, 1}, {5, 3}} := by
  have an := fun i => (Arche.Lessons.Astra.PermutationsClassSplitting1.Total.certificate.2 i).2.2
  obtain ⟨-, cl, p1, p2, p3, p4, p5, p6, p7, p8⟩ :=
    Arche.Lessons.Astra.PermutationsConjugacy2.Partitions.certificate.{0}
  have sn : ∀ i : Fin 7, Nat.card (ConjClasses (Perm (Fin (i.val + 1)))) =
      Nat.card (Nat.Partition (i.val + 1)) := fun i => cl _
  have sn' : ∀ i : Fin 7, Nat.card (ConjClasses (Perm (Fin (i.val + 1)))) =
      (![1, 2, 3, 5, 7, 11, 15] : Fin 7 → ℕ) i := by
    intro i
    rw [sn]
    fin_cases i
    exacts [p1, p2, p3, p4, p5, p6, p7]
  refine ⟨an, fun i => ⟨sn i, sn' i⟩, fun i => ?_, p8, even8, odd_twelve⟩
  rw [an, sn']
  revert i
  decide

def x6 : Perm (Fin 7) := c[0, 1, 2, 3, 4]
def y6 : Perm (Fin 7) := c[0, 1, 2, 4, 3]
def y5 : Perm (Fin 6) := c[0, 1, 2, 4, 3]
def p : Perm (Fin 6) := c[0, 1, 2] * c[3, 4, 5]
def q : Perm (Fin 6) := c[0, 2, 1] * c[3, 4, 5]
def r : Perm (Fin 8) := c[0, 1, 2] * c[3, 4, 5, 6, 7]

theorem r_type : r.cycleType = {5, 3} := by decide +kernel

theorem r_products : (∀ a : Fin 3, ∀ b : Fin 5,
      (c[0, 1, 2] ^ a.val * c[3, 4, 5, 6, 7] ^ b.val : Perm (Fin 8)) * r =
        r * (c[0, 1, 2] ^ a.val * c[3, 4, 5, 6, 7] ^ b.val)) ∧
    Function.Injective (fun z : Fin 3 × Fin 5 =>
      (c[0, 1, 2] ^ z.1.val * c[3, 4, 5, 6, 7] ^ z.2.val : Perm (Fin 8))) := by
  decide +kernel

theorem r_centraliser : Nat.card (Subgroup.centralizer {r}) = 15 ∧
    ∀ t : Perm (Fin 8), t * r = r * t ↔
      ∃ a : Fin 3, ∃ b : Fin 5, t = c[0, 1, 2] ^ a.val * c[3, 4, 5, 6, 7] ^ b.val := by
  have c15 : Nat.card (Subgroup.centralizer {r}) = 15 := by
    rw [centraliser_card r {5, 3} r_type]
    decide
  refine ⟨c15, fun t => ⟨fun ht => ?_, ?_⟩⟩
  · let f : Fin 3 × Fin 5 → Subgroup.centralizer {r} := fun z =>
      ⟨_, Subgroup.mem_centralizer_singleton_iff.mpr (r_products.1 z.1 z.2)⟩
    have inj : Function.Injective f := fun a b h => r_products.2 (congrArg Subtype.val h)
    have bij : Function.Bijective f := inj.bijective_of_nat_card_le (by rw [c15]; simp)
    obtain ⟨z, hz⟩ := bij.surjective ⟨t, Subgroup.mem_centralizer_singleton_iff.mpr ht⟩
    exact ⟨z.1, z.2, (congrArg Subtype.val hz).symm⟩
  · rintro ⟨a, b, rfl⟩
    exact r_products.1 a b

/-- x.grp.permutations.class-splitting.06.solution -/
theorem splitting06 :
    -- (a)
    (sign (c[3, 4] : Perm (Fin 6)) = -1 ∧ c[3, 4] * w5 * (c[3, 4])⁻¹ = y5 ∧
      Nat.card (Subgroup.centralizer {w5}) = 5 ∧
      Subgroup.centralizer {w5} = Subgroup.zpowers w5 ∧
      (∀ g : Perm (Fin 6), g * w5 * g⁻¹ = y5 → sign g = -1) ∧
      ¬ ∃ g ∈ alternatingGroup (Fin 6), g * w5 * g⁻¹ = y5) ∧
    -- (b)
    (c[5, 6] * x6 = x6 * c[5, 6] ∧
      (c[3, 4] * c[5, 6] : Perm (Fin 7)) ∈ alternatingGroup (Fin 7) ∧
      (c[3, 4] * c[5, 6]) * x6 * (c[3, 4] * c[5, 6])⁻¹ = y6) ∧
    -- (c)
    ((c[0, 3] * c[1, 4, 2, 5] : Perm (Fin 6)) ∈ alternatingGroup (Fin 6) ∧
      (c[0, 3] * c[1, 4, 2, 5]) * p * (c[0, 3] * c[1, 4, 2, 5])⁻¹ = q ∧
      sign (c[1, 2] : Perm (Fin 6)) = -1 ∧ c[1, 2] * p * (c[1, 2])⁻¹ = q) ∧
    -- (d)
    (r.cycleType = {5, 3} ∧ Nat.card (Subgroup.centralizer {r}) = 15 ∧
      (∀ t : Perm (Fin 8), t * r = r * t ↔
        ∃ a : Fin 3, ∃ b : Fin 5, t = c[0, 1, 2] ^ a.val * c[3, 4, 5, 6, 7] ^ b.val) ∧
      (∀ t : Perm (Fin 8), t * r = r * t → sign t = 1) ∧
      sign (c[1, 2] * c[4, 7] * c[5, 6] : Perm (Fin 8)) = -1 ∧
      (c[1, 2] * c[4, 7] * c[5, 6]) * r * (c[1, 2] * c[4, 7] * c[5, 6])⁻¹ = r⁻¹ ∧
      (∀ g : Perm (Fin 8), g * r * g⁻¹ = r⁻¹ → sign g = -1) ∧
      ¬ ∃ g ∈ alternatingGroup (Fin 8), g * r * g⁻¹ = r⁻¹) := by
  have no : ∀ {n : ℕ} {x y : Perm (Fin n)}, (∀ g : Perm (Fin n), g * x * g⁻¹ = y → sign g = -1) →
      ¬ ∃ g ∈ alternatingGroup (Fin n), g * x * g⁻¹ = y := by
    rintro n x y h ⟨g, hg, e⟩
    have := h g e
    rw [mem_alternatingGroup.mp hg] at this
    exact absurd this (by decide)
  have a1 : c[3, 4] * w5 * (c[3, 4])⁻¹ = y5 := by decide +kernel
  have a2 := odd_conjugator w5_central.2.2 a1 (by decide)
  have dc : ∀ t : Perm (Fin 8), t * r = r * t → sign t = 1 :=
    central_even (by rw [r_type]; decide)
  have d1 : (c[1, 2] * c[4, 7] * c[5, 6]) * r * (c[1, 2] * c[4, 7] * c[5, 6])⁻¹ = r⁻¹ := by
    decide +kernel
  have d2 := odd_conjugator dc d1 (by decide)
  exact ⟨⟨by decide, a1, w5_central.1, w5_central.2.1, a2, no a2⟩,
    ⟨by decide +kernel, mem_alternatingGroup.mpr (by decide), by decide +kernel⟩,
    ⟨mem_alternatingGroup.mpr (by decide), by decide +kernel, by decide, by decide +kernel⟩,
    ⟨r_type, r_centraliser.1, r_centraliser.2, dc, by decide, d1, d2, no d2⟩⟩

end Arche.Lessons.Sol.L3.B33
