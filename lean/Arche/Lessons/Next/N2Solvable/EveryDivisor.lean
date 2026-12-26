import Arche.Lessons.Next.N2Solvable.EveryDivisorSteps
import Arche.Lessons.Actions.SmallestPrimeIndex
import Mathlib.GroupTheory.SpecificGroups.Alternating

/-!
# Every divisor in every subgroup

A finite group is supersolvable exactly if each subgroup `H` has a subgroup of every order that
divides `|H|`. Steps 3 to 5 of the proof are in `EveryDivisorSteps`, the cited theorems on
supersolvable groups in `EveryDivisorSupersolvable`.
-/

set_option autoImplicit false

namespace Arche.Lessons.Next.N2Solvable.EveryDivisor

open Subgroup Arche.Lessons.Fusion Supersolvable EveryDivisorSupersolvable EveryDivisorSteps

variable {G : Type*} [Group G]

/-- Condition (b): for each subgroup `H` and each divisor `d` of `|H|` there is a subgroup of `H`
with `d` elements. -/
def AllDivisors (G : Type*) [Group G] : Prop :=
  ∀ H : Subgroup G, ∀ d, d ∣ Nat.card H → ∃ K : Subgroup G, K ≤ H ∧ Nat.card K = d

/-- Condition (b) passes to subgroups. -/
theorem AllDivisors.subgroup (h : AllDivisors G) (U : Subgroup G) : AllDivisors U := by
  intro H d hd
  have e : Nat.card (H.map U.subtype) = Nat.card H := card_map_of_injective U.subtype_injective
  obtain ⟨K, hK, hc⟩ := h (H.map U.subtype) d (e.symm ▸ hd)
  have hKU : K ≤ U := hK.trans (map_subtype_le H)
  refine ⟨K.subgroupOf U, fun x hx => ?_,
    (Nat.card_congr (subgroupOfEquivOfLe hKU).toEquiv).trans hc⟩
  obtain ⟨y, hy, e⟩ := hK hx
  exact (Subtype.ext e : y = x) ▸ hy

/-- Step 1: (a) implies (b). -/
theorem step1 [Finite G] (h : IsSupersolvable G) : AllDivisors G := fun H d hd => by
  obtain ⟨K, hK⟩ := exists_card _ H rfl (of_injective H.subtype H.subtype_injective h) d hd
  exact ⟨K.map H.subtype, map_subtype_le K, by
    rw [card_map_of_injective H.subtype_injective, hK]⟩

/-- Steps 3 to 5 together: `[G : M]` is a prime. -/
theorem index_prime_of [Finite G] [Group.IsSolvable G] {p : ℕ} [hp : Fact p.Prime]
    (hb : AllDivisors G) (hprop : ∀ U : Subgroup G, U ≠ ⊤ → IsSupersolvable U) {P : Subgroup G}
    [hPn : P.Normal] (hP : IsPGroup p P) (hP1 : P ≠ ⊥) (hi : ¬ p ∣ P.index) {M : Subgroup G}
    (hM : IsCoatom M) : M.index.Prime := by
  -- a complement `Q` of `P` in `G`
  obtain ⟨Q, h1, h2, -⟩ := complement hp.out P hP hi
  by_cases hPM : P ≤ M
  · exact step3 h2 (hprop Q fun e => hP1 (by rwa [e, inf_top_eq] at h1)) hM hPM
  have hDn := normal_D hP hM hPM
  -- a subgroup `K` of index `p`
  have hpG : p ∣ Nat.card G := by
    obtain ⟨n, hn⟩ := hP.exists_card_eq
    refine dvd_trans ?_ P.card_subgroup_dvd_card
    rw [hn]
    refine dvd_pow_self p fun h => hP1 (card_eq_one.1 ?_)
    rw [hn, h, pow_zero]
  obtain ⟨m, hm⟩ := hpG
  obtain ⟨K, -, hK⟩ := hb ⊤ m (by rw [card_top, hm]; exact dvd_mul_left _ _)
  have hKi : K.index = p := by
    have := K.card_mul_index
    rw [hK, hm, mul_comm p] at this
    exact Nat.eq_of_mul_eq_mul_left (hK ▸ Nat.card_pos) this
  obtain ⟨-, hEi, hEn⟩ := normal_E hP hi hKi
  rw [index_eq_relIndex P M (hM.2 _ (right_lt_sup.2 hPM)), ← inf_relIndex_left,
    step5 hP (inf_lt_left.2 hPM) (between hM hPM) inf_le_left hEi h2 h1 hprop]
  exact hp.out

/-- Step 2: (b) implies (a), by induction on `|G|`. -/
theorem step2 (n : ℕ) : ∀ (G : Type*) [Group G] [Finite G], Nat.card G = n → AllDivisors G →
    IsSupersolvable G := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro G _ _ hn hb
  -- all proper subgroups are supersolvable
  have hprop (U : Subgroup G) (hU : U ≠ ⊤) : IsSupersolvable U := by
    refine ih _ ?_ U rfl (hb.subgroup U)
    rw [← hn]
    exact lt_of_le_of_ne (card_le_card_group U) fun e => hU (U.eq_top_of_card_eq e)
  by_cases hpp : ∃ p k, p.Prime ∧ Nat.card G = p ^ k
  · obtain ⟨p, k, hp, hk⟩ := hpp
    have := Fact.mk hp
    exact of_pGroup _ G rfl (IsPGroup.of_card hk)
  have h1 : 1 < Nat.card G := by
    have : 0 < Nat.card G := Nat.card_pos
    by_contra h
    exact hpp ⟨2, 0, Nat.prime_two, by omega⟩
  -- the smallest prime `q` and the largest prime `p`
  have hq : (Nat.card G).minFac.Prime := Nat.minFac_prime h1.ne'
  obtain ⟨p, hpm, hmax⟩ := (Nat.card G).primeFactors.exists_max_image id (Nat.nonempty_primeFactors.2 h1)
  have hmax' (r : ℕ) (hr : r.Prime) (hd : r ∣ Nat.card G) : r ≤ p :=
    hmax r (Nat.mem_primeFactors.2 ⟨hr, hd, by omega⟩)
  have hp : p.Prime := Nat.prime_of_mem_primeFactors hpm
  have hpd : p ∣ Nat.card G := Nat.dvd_of_mem_primeFactors hpm
  have := Fact.mk hp
  have hqp : (Nat.card G).minFac ≠ p := fun e => hpp ⟨p, _, hp,
    Nat.eq_prime_pow_of_unique_prime_dvd (by omega) fun {r} hr hd =>
      le_antisymm (hmax' r hr hd) (e ▸ Nat.minFac_le_of_dvd hr.two_le hd)⟩
  -- the normal subgroup `H` of index `q`
  obtain ⟨m, hm⟩ := (Nat.card G).minFac_dvd
  obtain ⟨H, -, hH⟩ := hb ⊤ m (by rw [card_top]; exact Dvd.intro_left _ hm.symm)
  have hHi : H.index = (Nat.card G).minFac := by
    have := H.card_mul_index
    rw [hH] at this
    refine Nat.eq_of_mul_eq_mul_left (hH ▸ Nat.card_pos : 0 < m) (this.trans ?_)
    rw [mul_comm]; exact hm
  have hHn : H.Normal := Arche.Lessons.Actions.SmallestPrimeIndex.primeCore H h1 _ rfl hHi
  have hHs := hprop H fun e => hq.ne_one (by rw [← hHi, e, index_top])
  have hpH : p ∣ Nat.card H := by
    rw [← H.card_mul_index, hHi] at hpd
    exact (hp.dvd_mul.1 hpd).resolve_right fun h => hqp ((Nat.prime_dvd_prime_iff_eq hp hq).1 h).symm
  -- its Sylow subgroup `P` is normal in `H`, so characteristic in `H` and normal in `G`
  obtain ⟨S⟩ : Nonempty (Sylow p H) := inferInstance
  have hSn := sylow_normal hHs (fun r hr hd => hmax' r hr (hd.trans H.card_subgroup_dvd_card)) S
  have hSc : (S : Subgroup H).Characteristic := S.characteristic_of_normal hSn
  let P : Subgroup G := (S : Subgroup H).map H.subtype
  have hPn : P.Normal := inferInstance
  have hP : IsPGroup p P := S.isPGroup.map H.subtype
  have hi : ¬ p ∣ P.index := by
    change ¬ p ∣ ((S : Subgroup H).map H.subtype).index
    rw [index_map_subtype, hHi, hp.dvd_mul]
    rintro (h | h)
    · exact S.not_dvd_index h
    · exact hqp ((Nat.prime_dvd_prime_iff_eq hp hq).1 h).symm
  have hP1 : P ≠ ⊥ := fun e => S.ne_bot_of_dvd_card hpH
    ((map_eq_bot_iff_of_injective _ H.subtype_injective).1 e)
  -- `G` is solvable
  have hsol : Group.IsSolvable G := by
    have a1 : Group.IsSolvable H := isSolvable hHs
    have := Fact.mk hq
    have a2 : IsCyclic (G ⧸ H) := isCyclic_of_prime_card (p := (Nat.card G).minFac) hHi
    have a3 : Group.IsSolvable (G ⧸ H) := inferInstance
    exact Group.isSolvable_of_subgroup_quotient H
  exact HuppertConverse.huppertConverse G fun M hM => index_prime_of hb hprop hP hP1 hi hM

/-! ### The example -/

/-- `A₄` has no subgroup with `6` elements: it would have index `2` and contain the squares, but
the `9` elements with `x³ = 1` are squares. -/
theorem no_six (K : Subgroup (alternatingGroup (Fin 4))) : Nat.card K ≠ 6 := by
  intro h
  have c : Nat.card (alternatingGroup (Fin 4)) = 12 := by
    rw [Nat.card_eq_fintype_card]; decide +kernel
  have hi : K.index = 2 := by
    have := K.card_mul_index
    rw [h, c] at this
    omega
  have c9 : Nat.card {x : alternatingGroup (Fin 4) // x ^ 3 = 1} = 9 := by
    rw [Nat.card_eq_fintype_card]; decide +kernel
  have hsq (x : alternatingGroup (Fin 4)) (hx : x ^ 3 = 1) : x ∈ K := by
    have h2 := sq_mem_of_index_two hi (x ^ 2)
    have e : (x ^ 2) ^ 2 = x := by
      rw [← pow_mul, show 2 * 2 = 3 + 1 from rfl, pow_succ, hx, one_mul]
    rwa [e] at h2
  have := Nat.card_le_card_of_injective
    (fun x : {x : alternatingGroup (Fin 4) // x ^ 3 = 1} => (⟨x.1, hsq x.1 x.2⟩ : K))
    fun a b e => Subtype.ext (congrArg (fun t : K => (t : alternatingGroup (Fin 4))) e)
  omega

/-- `S₄` has subgroups with `1, 2, 3, 4, 6, 8, 12, 24` elements. -/
theorem orders_S4 : ∀ d ∈ ({1, 2, 3, 4, 6, 8, 12, 24} : Set ℕ),
    ∃ K : Subgroup (Equiv.Perm (Fin 4)), Nat.card K = d := by
  have c : Nat.card (Equiv.Perm (Fin 4)) = 24 := by
    rw [Nat.card_eq_fintype_card]; decide +kernel
  have two := Fact.mk Nat.prime_two
  have three := Fact.mk Nat.prime_three
  rintro d (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl)
  · exact ⟨⊥, card_bot⟩
  · exact Sylow.exists_subgroup_card_pow_prime (n := 1) 2 (by rw [c]; norm_num)
  · exact Sylow.exists_subgroup_card_pow_prime (n := 1) 3 (by rw [c]; norm_num)
  · exact Sylow.exists_subgroup_card_pow_prime (n := 2) 2 (by rw [c]; norm_num)
  · refine ⟨MulAction.stabilizer (Equiv.Perm (Fin 4)) (0 : Fin 4), ?_⟩
    rw [Nat.card_eq_fintype_card]; decide +kernel
  · exact Sylow.exists_subgroup_card_pow_prime (n := 3) 2 (by rw [c]; norm_num)
  · refine ⟨alternatingGroup (Fin 4), ?_⟩
    rw [Nat.card_eq_fintype_card]; decide +kernel
  · exact ⟨⊤, by rw [card_top, c]⟩

/-- Certifies `grp.layers.every-divisor.proof`. A finite group is supersolvable if and only if each
subgroup `H` has a subgroup of every order `d` that divides `|H|`. It is not enough to ask this for
`H = G`: the group `S₄`, of order `24`, has a subgroup of each order that divides `24`, namely
`1, 2, 3, 4, 6, 8, 12, 24`, but its subgroup `A₄`, of order `12`, has none with `6` elements; so `S₄`
does not satisfy (b) and is not supersolvable. -/
theorem everyDivisor :
    (∀ (G : Type*) [Group G] [Finite G], IsSupersolvable G ↔
      ∀ H : Subgroup G, ∀ d, d ∣ Nat.card H → ∃ K : Subgroup G, K ≤ H ∧ Nat.card K = d) ∧
    (Nat.card (Equiv.Perm (Fin 4)) = 24 ∧ (∀ d, d ∣ 24 ↔ d ∈ ({1, 2, 3, 4, 6, 8, 12, 24} : Set ℕ)) ∧
      (∀ d ∈ ({1, 2, 3, 4, 6, 8, 12, 24} : Set ℕ),
        ∃ K : Subgroup (Equiv.Perm (Fin 4)), Nat.card K = d) ∧
      Nat.card (alternatingGroup (Fin 4)) = 12 ∧
      (¬ ∃ K : Subgroup (Equiv.Perm (Fin 4)), K ≤ alternatingGroup (Fin 4) ∧ Nat.card K = 6) ∧
      ¬ IsSupersolvable (Equiv.Perm (Fin 4))) := by
  have c : Nat.card (alternatingGroup (Fin 4)) = 12 := by
    rw [Nat.card_eq_fintype_card]; decide +kernel
  have h6 : ¬ ∃ K : Subgroup (Equiv.Perm (Fin 4)), K ≤ alternatingGroup (Fin 4) ∧ Nat.card K = 6 := by
    rintro ⟨K, hK, h⟩
    exact no_six (K.subgroupOf (alternatingGroup (Fin 4)))
      ((Nat.card_congr (subgroupOfEquivOfLe hK).toEquiv).trans h)
  refine ⟨fun G _ _ => ⟨step1, step2 _ G rfl⟩, ?_, fun d => ⟨fun h => ?_, ?_⟩, orders_S4, c, h6,
    fun h => h6 (step1 h _ 6 (by rw [c]; norm_num))⟩
  · rw [Nat.card_eq_fintype_card]; decide +kernel
  · have := Nat.le_of_dvd (by norm_num) h
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    interval_cases d <;> revert h <;> decide
  · rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) <;> norm_num

end Arche.Lessons.Next.N2Solvable.EveryDivisor
