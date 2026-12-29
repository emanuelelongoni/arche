import Mathlib
import Arche.Lessons.GroupProofs.Order.SubsetLattices

/-!
Solutions of the mixed sheet on subgroup lattices, exercises 10 to 16 and 18.
-/

set_option linter.unusedSectionVars false
set_option linter.style.longLine false

namespace Arche.Lessons.Sol.L2.B21

open Subgroup
open Arche.Lessons.GroupProofs.Foundations.LatticeOfCyclicGroup
open Arche.Lessons.GroupProofs.Order.SubsetLattices

/-! ### Cyclic groups -/

theorem cyclic_eq_of_index (G : Type*) [Group G] [Finite G] [IsCyclic G] (M N : Subgroup G)
    (h : M.index = N.index) : M = N := by
  obtain ⟨θ, hθ⟩ := subgroups_iso_divisors G
  apply θ.injective
  apply DivisorsOf.ext
  rw [hθ, hθ]
  have h1 := M.card_mul_index
  have h2 := N.card_mul_index
  rw [h] at h1
  have : N.index ≠ 0 := N.index_ne_zero_of_finite
  exact Nat.eq_of_mul_eq_mul_right (Nat.pos_of_ne_zero this) (h1.trans h2.symm)

theorem cyclic_exists_index (G : Type*) [Group G] [Finite G] [IsCyclic G] (p : ℕ)
    (hp : p ∣ Nat.card G) : ∃ M : Subgroup G, M.index = p := by
  obtain ⟨θ, hθ⟩ := subgroups_iso_divisors G
  refine ⟨θ.symm ⟨Nat.card G / p, Nat.div_dvd_of_dvd hp⟩, ?_⟩
  have h := (θ.symm ⟨Nat.card G / p, Nat.div_dvd_of_dvd hp⟩).card_mul_index
  rw [← hθ, θ.apply_symm_apply] at h
  change Nat.card G / p * _ = Nat.card G at h
  have hpos : 0 < Nat.card G / p :=
    Nat.div_pos (Nat.le_of_dvd Nat.card_pos hp) (Nat.pos_of_dvd_of_pos hp Nat.card_pos)
  exact Nat.eq_of_mul_eq_mul_left hpos (h.trans (Nat.div_mul_cancel hp).symm)

theorem cyclic_coatom_iff (G : Type*) [Group G] [Finite G] [IsCyclic G] (M : Subgroup G) :
    IsCoatom M ↔ M.index.Prime := by
  obtain ⟨θ, hθ⟩ := subgroups_iso_divisors G
  constructor
  · intro hM
    have h1 : M.index ≠ 1 := fun h => hM.1 (index_eq_one.mp h)
    have hp := Nat.minFac_prime h1
    obtain ⟨K, hK⟩ := cyclic_exists_index G _ ((Nat.minFac_dvd _).trans M.index_dvd_card)
    have hle : M ≤ K := by
      rw [← θ.le_iff_le, le_iff, hθ, hθ]
      have a := M.card_mul_index
      have b := K.card_mul_index
      obtain ⟨c, hc⟩ := Nat.minFac_dvd M.index
      rw [← hK] at hc
      have : Nat.card K = Nat.card M * c := by
        have e : Nat.card K * K.index = (Nat.card M * c) * K.index := by
          rw [b, ← a, hc]; ring
        exact Nat.eq_of_mul_eq_mul_right (Nat.pos_of_ne_zero K.index_ne_zero_of_finite) e
      exact this ▸ dvd_mul_right _ _
    rcases hM.le_iff.mp hle with h | h
    · rw [h, index_top] at hK
      exact absurd hK.symm hp.ne_one
    · rw [← h, hK]; exact hp
  · intro hp
    refine ⟨fun h => hp.ne_one (index_eq_one.mpr h), fun L hL => ?_⟩
    rcases (Nat.dvd_prime hp).mp (index_dvd_of_le hL.le) with h | h
    · exact index_eq_one.mp h
    · exact absurd (cyclic_eq_of_index G L M h) hL.ne'

/-- A finite cyclic group of order `n` has `ω(n)` maximal subgroups. -/
theorem cyclic_ncard_coatoms (G : Type*) [Group G] [Finite G] [IsCyclic G] :
    {M : Subgroup G | IsCoatom M}.ncard = (Nat.card G).primeFactors.card := by
  rw [← Set.ncard_coe_finset]
  refine Set.ncard_congr (fun M _ => M.index) ?_ ?_ ?_
  · intro M hM
    exact Nat.mem_primeFactors.mpr ⟨(cyclic_coatom_iff G M).mp hM, M.index_dvd_card, Nat.card_pos.ne'⟩
  · intro M N _ _ h
    exact cyclic_eq_of_index G M N h
  · intro p hp
    have hp' := Nat.mem_primeFactors.mp hp
    obtain ⟨M, hM⟩ := cyclic_exists_index G p hp'.2.1
    exact ⟨M, (cyclic_coatom_iff G M).mpr (hM ▸ hp'.1), hM⟩

theorem primeFactors_two {p q a b : ℕ} (hp : p.Prime) (hq : q.Prime) (ha : 1 ≤ a) (hb : 1 ≤ b) :
    (p ^ a * q ^ b).primeFactors = {p, q} := by
  rw [Nat.primeFactors_mul (pow_ne_zero _ hp.ne_zero) (pow_ne_zero _ hq.ne_zero),
    Nat.primeFactors_prime_pow (by omega) hp, Nat.primeFactors_prime_pow (by omega) hq]
  rfl

/-- Atom `x.grp.order.mixed-sheet.10.solution`. -/
theorem two_maximal (G : Type*) [Group G] [Finite G] :
    ({M : Subgroup G | IsCoatom M}.ncard = 2 →
      IsCyclic G ∧ ∃ p q a b : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ 1 ≤ a ∧ 1 ≤ b ∧
        Nat.card G = p ^ a * q ^ b) ∧
    (∀ p q a b : ℕ, p.Prime → q.Prime → p ≠ q → 1 ≤ a → 1 ≤ b → IsCyclic G →
      Nat.card G = p ^ a * q ^ b →
      {M : Subgroup G | IsCoatom M}.ncard = 2 ∧
      (∃ M N : Subgroup G, {M : Subgroup G | IsCoatom M} = {M, N} ∧ M.index = p ∧ N.index = q)) := by
  constructor
  · intro h
    obtain ⟨M1, M2, hne, hS⟩ := Set.ncard_eq_two.mp h
    have h1 : IsCoatom M1 := by
      have : M1 ∈ ({M1, M2} : Set (Subgroup G)) := Or.inl rfl
      rwa [← hS] at this
    have h2 : IsCoatom M2 := by
      have : M2 ∈ ({M1, M2} : Set (Subgroup G)) := Or.inr rfl
      rwa [← hS] at this
    have hx : ∃ x : G, x ∉ M1 ∧ x ∉ M2 := by
      by_contra hc
      push Not at hc
      have a1 : ¬ M1 ≤ M2 := fun hle => by
        rcases h1.le_iff.mp hle with h | h
        · exact h2.1 h
        · exact hne h.symm
      have a2 : ¬ M2 ≤ M1 := fun hle => by
        rcases h2.le_iff.mp hle with h | h
        · exact h1.1 h
        · exact hne h
      obtain ⟨a, ha1, ha2⟩ := not_le_iff_exists_mem_notMem.mp a1
      obtain ⟨b, hb2, hb1⟩ := not_le_iff_exists_mem_notMem.mp a2
      by_cases hab : a * b ∈ M1
      · exact hb1 ((M1.mul_mem_cancel_left ha1).mp hab)
      · exact ha2 ((M2.mul_mem_cancel_right hb2).mp (hc _ hab))
    obtain ⟨x, x1, x2⟩ := hx
    have htop : zpowers x = ⊤ := by
      rcases eq_top_or_exists_le_coatom (zpowers x) with h' | ⟨M, hM, hle⟩
      · exact h'
      have hm : M ∈ ({M1, M2} : Set (Subgroup G)) := by rw [← hS]; exact hM
      rcases hm with rfl | rfl
      · exact absurd (hle (mem_zpowers x)) x1
      · exact absurd (hle (mem_zpowers x)) x2
    have hcyc : IsCyclic G := ⟨⟨x, fun y => by
      change y ∈ zpowers x
      rw [htop]; exact mem_top y⟩⟩
    refine ⟨hcyc, ?_⟩
    rw [cyclic_ncard_coatoms] at h
    obtain ⟨p, q, hpq, hpf⟩ := Finset.card_eq_two.mp h
    have hp : p ∈ (Nat.card G).primeFactors := by rw [hpf]; simp
    have hq : q ∈ (Nat.card G).primeFactors := by rw [hpf]; simp
    have hn : Nat.card G ≠ 0 := Nat.card_pos.ne'
    refine ⟨p, q, (Nat.card G).factorization p, (Nat.card G).factorization q,
      Nat.prime_of_mem_primeFactors hp, Nat.prime_of_mem_primeFactors hq, hpq,
      (Nat.prime_of_mem_primeFactors hp).factorization_pos_of_dvd hn (Nat.dvd_of_mem_primeFactors hp),
      (Nat.prime_of_mem_primeFactors hq).factorization_pos_of_dvd hn (Nat.dvd_of_mem_primeFactors hq), ?_⟩
    conv_lhs => rw [← Nat.prod_factorization_pow_eq_self hn]
    rw [Finsupp.prod, Nat.support_factorization, hpf, Finset.prod_pair hpq]
  · intro p q a b hp hq hpq ha hb _ hcard
    have h2 : {M : Subgroup G | IsCoatom M}.ncard = 2 := by
      rw [cyclic_ncard_coatoms, hcard, primeFactors_two hp hq ha hb, Finset.card_pair hpq]
    refine ⟨h2, ?_⟩
    obtain ⟨M, hM⟩ := cyclic_exists_index G p (hcard ▸ dvd_mul_of_dvd_left (dvd_pow_self p (by omega)) _)
    obtain ⟨N, hN⟩ := cyclic_exists_index G q (hcard ▸ dvd_mul_of_dvd_right (dvd_pow_self q (by omega)) _)
    refine ⟨M, N, ?_, hM, hN⟩
    refine (Set.eq_of_subset_of_ncard_le ?_ ?_ (Set.toFinite _)).symm
    · rintro K (rfl | rfl)
      · exact (cyclic_coatom_iff G _).mpr (hM ▸ hp)
      · exact (cyclic_coatom_iff G _).mpr (hN ▸ hq)
    · rw [h2, Set.ncard_pair]
      intro h
      exact hpq (by rw [← hM, ← hN, h])

/-! ### Three maximal subgroups -/

abbrev V4 := Multiplicative (ZMod 2) × Multiplicative (ZMod 2)

/-- A group given by a multiplication table: its maximal subgroups counted by bit masks. -/
def isSub {n : ℕ} (t : Fin n → Fin n → Fin n) (o : Fin n) (m : ℕ) : Bool :=
  m.testBit o.val && (List.finRange n).all fun i => (!m.testBit i.val) ||
    (List.finRange n).all fun j => (!m.testBit j.val) || m.testBit (t i j).val

def maxMasks {n : ℕ} (t : Fin n → Fin n → Fin n) (o : Fin n) : List ℕ :=
  let subs := (List.range (2 ^ n)).filter (isSub t o)
  subs.filter fun m => (m != 2 ^ n - 1) && subs.all fun k => (!(k &&& m == m)) || k == m || k == 2 ^ n - 1

theorem ncard_coatoms_table {G : Type*} [Group G] {n : ℕ} (e : Fin n → G) (he : Function.Bijective e)
    (t : Fin n → Fin n → Fin n) (ht : ∀ i j, e (t i j) = e i * e j) (o : Fin n) (ho : e o = 1) :
    {M : Subgroup G | IsCoatom M}.ncard = (maxMasks t o).length := by
  classical
  have : Finite G := Finite.of_surjective e he.2
  let code : Subgroup G → ℕ := fun M => Nat.ofBits fun i => decide (e i ∈ M)
  have hbit : ∀ (M : Subgroup G) (i : Fin n), (code M).testBit i.val = true ↔ e i ∈ M := by
    intro M i
    simp [code, i.isLt]
  have hlt : ∀ M, code M < 2 ^ n := fun M => Nat.ofBits_lt_two_pow _
  have hsub : ∀ M, isSub t o (code M) = true := by
    intro M
    simp only [isSub, Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true']
    refine ⟨(hbit M o).mpr (ho ▸ one_mem M), fun i _ => ?_⟩
    by_cases hi : (code M).testBit i.val = true
    · right
      intro j _
      by_cases hj : (code M).testBit j.val = true
      · right
        rw [hbit, ht]
        exact mul_mem ((hbit M i).mp hi) ((hbit M j).mp hj)
      · left; simpa using hj
    · left; simpa using hi
  have hof : ∀ m < 2 ^ n, isSub t o m = true → ∃ M : Subgroup G, code M = m := by
    intro m hm h
    simp only [isSub, Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at h
    obtain ⟨h1, h2⟩ := h
    let S : Submonoid G :=
      { carrier := {x | ∃ i : Fin n, e i = x ∧ m.testBit i.val = true}
        one_mem' := ⟨o, ho, h1⟩
        mul_mem' := by
          rintro _ _ ⟨i, rfl, hi⟩ ⟨j, rfl, hj⟩
          refine ⟨t i j, ht i j, ?_⟩
          rcases h2 i (List.mem_finRange _) with h | h
          · simp [hi] at h
          rcases h j (List.mem_finRange _) with h | h
          · simp [hj] at h
          exact h }
    let M : Subgroup G :=
      { S with
        inv_mem' := by
          intro x hx
          have : x⁻¹ ∈ Submonoid.powers x := by
            rw [mem_powers_iff_mem_zpowers]
            exact inv_mem (mem_zpowers x)
          obtain ⟨k, hk⟩ := this
          change x⁻¹ ∈ S
          rw [← hk]
          exact pow_mem hx k }
    refine ⟨M, Nat.eq_of_testBit_eq fun k => ?_⟩
    by_cases hk : k < n
    · have := hbit M ⟨k, hk⟩
      rw [Bool.eq_iff_iff, this]
      constructor
      · rintro ⟨i, hi, h⟩
        rwa [he.1 hi] at h
      · exact fun h => ⟨_, rfl, h⟩
    · have hk' : 2 ^ n ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) (by omega)
      rw [Nat.testBit_lt_two_pow ((hlt M).trans_le hk'), Nat.testBit_lt_two_pow (hm.trans_le hk')]
  have htop : code ⊤ = 2 ^ n - 1 := by
    apply Nat.eq_of_testBit_eq
    intro k
    simp [code, Nat.testBit_ofBits, Nat.testBit_two_pow_sub_one]
  have hle : ∀ M N : Subgroup G, code N &&& code M = code M ↔ M ≤ N := by
    intro M N
    constructor
    · intro h x hx
      obtain ⟨i, rfl⟩ := he.2 x
      have h1 := (hbit M i).mpr hx
      rw [← h, Nat.testBit_and, Bool.and_eq_true] at h1
      exact (hbit N i).mp h1.1
    · intro h
      apply Nat.eq_of_testBit_eq
      intro k
      rw [Nat.testBit_and]
      by_cases hk : k < n
      · have a := hbit M ⟨k, hk⟩
        have b := hbit N ⟨k, hk⟩
        simp only at a b
        cases hM : (code M).testBit k
        · simp
        · rw [b.mpr (h (a.mp hM))]; rfl
      · have hk' : 2 ^ n ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) (by omega)
        rw [Nat.testBit_lt_two_pow ((hlt M).trans_le hk')]
        simp
  have hinj : Function.Injective code := by
    intro M N h
    apply le_antisymm
    · exact (hle M N).mp (by rw [h, Nat.and_self])
    · exact (hle N M).mp (by rw [h, Nat.and_self])
  have hnd : (maxMasks t o).Nodup := (List.nodup_range.filter _).filter _
  rw [← List.toFinset_card_of_nodup hnd, ← Set.ncard_coe_finset]
  refine Set.ncard_congr (fun M _ => code M) ?_ (fun _ _ _ _ h => hinj h) ?_
  · intro M hM
    simp only [maxMasks, List.coe_toFinset, Set.mem_ofPred_eq, List.mem_filter, List.mem_range,
      Bool.and_eq_true, bne_iff_ne, List.all_eq_true, and_imp]
    refine ⟨⟨hlt M, hsub M⟩, ?_, fun k hk hks => ?_⟩
    · rw [← htop]; exact fun h => hM.1 (hinj h)
    · obtain ⟨N, rfl⟩ := hof k hk hks
      simp only [Bool.or_eq_true, Bool.not_eq_true', beq_eq_false_iff_ne, beq_iff_eq]
      by_cases h : M ≤ N
      · rcases hM.le_iff.mp h with rfl | rfl
        · exact Or.inr htop
        · exact Or.inl (Or.inr rfl)
      · exact Or.inl (Or.inl fun h' => h ((hle M N).mp h'))
  · intro m hm
    simp only [maxMasks, List.coe_toFinset, Set.mem_ofPred_eq, List.mem_filter, List.mem_range,
      Bool.and_eq_true, bne_iff_ne, List.all_eq_true] at hm
    obtain ⟨⟨hm1, hm2⟩, hm3, hm4⟩ := hm
    obtain ⟨M, rfl⟩ := hof m hm1 hm2
    refine ⟨M, ⟨fun h => hm3 (h ▸ htop), fun N hN => ?_⟩, rfl⟩
    have := hm4 (code N) ⟨hlt N, hsub N⟩
    simp only [Bool.or_eq_true, Bool.not_eq_true', beq_eq_false_iff_ne, beq_iff_eq] at this
    rcases this with (h | h) | h
    · exact absurd ((hle M N).mpr hN.le) h
    · exact absurd (hinj h) hN.ne'
    · exact hinj (h.trans htop.symm)

def tS3 : Fin 6 → Fin 6 → Fin 6 := ![![0,1,2,3,4,5], ![1,0,4,5,2,3], ![2,3,0,1,5,4], ![3,2,5,4,0,1], ![4,5,1,0,3,2], ![5,4,3,2,1,0]]

def eS3 : Fin 6 → Equiv.Perm (Fin 3) := ![1, Equiv.swap 1 2, Equiv.swap 0 1, Equiv.swap 0 1 * Equiv.swap 1 2, Equiv.swap 0 2 * Equiv.swap 2 1, Equiv.swap 0 2]

set_option maxRecDepth 100000 in
theorem countS3 : {M : Subgroup (Equiv.Perm (Fin 3)) | IsCoatom M}.ncard = 4 := by
  rw [ncard_coatoms_table eS3 (by rw [Fintype.bijective_iff_injective_and_card]; decide) tS3 (by decide) 0 (by decide)]
  decide +kernel

def tC3V4 : Fin 12 → Fin 12 → Fin 12 := ![![0,1,2,3,4,5,6,7,8,9,10,11], ![1,0,3,2,5,4,7,6,9,8,11,10], ![2,3,0,1,6,7,4,5,10,11,8,9], ![3,2,1,0,7,6,5,4,11,10,9,8], ![4,5,6,7,8,9,10,11,0,1,2,3], ![5,4,7,6,9,8,11,10,1,0,3,2], ![6,7,4,5,10,11,8,9,2,3,0,1], ![7,6,5,4,11,10,9,8,3,2,1,0], ![8,9,10,11,0,1,2,3,4,5,6,7], ![9,8,11,10,1,0,3,2,5,4,7,6], ![10,11,8,9,2,3,0,1,6,7,4,5], ![11,10,9,8,3,2,1,0,7,6,5,4]]

def eC3V4 : Fin 12 → Multiplicative (ZMod 3) × V4 := ![(Multiplicative.ofAdd (0 : ZMod 3), Multiplicative.ofAdd (0 : ZMod 2), Multiplicative.ofAdd (0 : ZMod 2)), (Multiplicative.ofAdd (0 : ZMod 3), Multiplicative.ofAdd (0 : ZMod 2), Multiplicative.ofAdd (1 : ZMod 2)), (Multiplicative.ofAdd (0 : ZMod 3), Multiplicative.ofAdd (1 : ZMod 2), Multiplicative.ofAdd (0 : ZMod 2)), (Multiplicative.ofAdd (0 : ZMod 3), Multiplicative.ofAdd (1 : ZMod 2), Multiplicative.ofAdd (1 : ZMod 2)), (Multiplicative.ofAdd (1 : ZMod 3), Multiplicative.ofAdd (0 : ZMod 2), Multiplicative.ofAdd (0 : ZMod 2)), (Multiplicative.ofAdd (1 : ZMod 3), Multiplicative.ofAdd (0 : ZMod 2), Multiplicative.ofAdd (1 : ZMod 2)), (Multiplicative.ofAdd (1 : ZMod 3), Multiplicative.ofAdd (1 : ZMod 2), Multiplicative.ofAdd (0 : ZMod 2)), (Multiplicative.ofAdd (1 : ZMod 3), Multiplicative.ofAdd (1 : ZMod 2), Multiplicative.ofAdd (1 : ZMod 2)), (Multiplicative.ofAdd (2 : ZMod 3), Multiplicative.ofAdd (0 : ZMod 2), Multiplicative.ofAdd (0 : ZMod 2)), (Multiplicative.ofAdd (2 : ZMod 3), Multiplicative.ofAdd (0 : ZMod 2), Multiplicative.ofAdd (1 : ZMod 2)), (Multiplicative.ofAdd (2 : ZMod 3), Multiplicative.ofAdd (1 : ZMod 2), Multiplicative.ofAdd (0 : ZMod 2)), (Multiplicative.ofAdd (2 : ZMod 3), Multiplicative.ofAdd (1 : ZMod 2), Multiplicative.ofAdd (1 : ZMod 2))]

set_option maxRecDepth 100000 in
theorem countC3V4 : {M : Subgroup (Multiplicative (ZMod 3) × V4) | IsCoatom M}.ncard = 4 := by
  rw [ncard_coatoms_table eC3V4 (by rw [Fintype.bijective_iff_injective_and_card]; decide) tC3V4 (by decide) 0 (by decide)]
  decide +kernel

def tE8 : Fin 8 → Fin 8 → Fin 8 := ![![0,1,2,3,4,5,6,7], ![1,0,3,2,5,4,7,6], ![2,3,0,1,6,7,4,5], ![3,2,1,0,7,6,5,4], ![4,5,6,7,0,1,2,3], ![5,4,7,6,1,0,3,2], ![6,7,4,5,2,3,0,1], ![7,6,5,4,3,2,1,0]]

def eE8 : Fin 8 → Multiplicative (ZMod 2) × V4 := ![(Multiplicative.ofAdd (0 : ZMod 2), Multiplicative.ofAdd (0 : ZMod 2), Multiplicative.ofAdd (0 : ZMod 2)), (Multiplicative.ofAdd (0 : ZMod 2), Multiplicative.ofAdd (0 : ZMod 2), Multiplicative.ofAdd (1 : ZMod 2)), (Multiplicative.ofAdd (0 : ZMod 2), Multiplicative.ofAdd (1 : ZMod 2), Multiplicative.ofAdd (0 : ZMod 2)), (Multiplicative.ofAdd (0 : ZMod 2), Multiplicative.ofAdd (1 : ZMod 2), Multiplicative.ofAdd (1 : ZMod 2)), (Multiplicative.ofAdd (1 : ZMod 2), Multiplicative.ofAdd (0 : ZMod 2), Multiplicative.ofAdd (0 : ZMod 2)), (Multiplicative.ofAdd (1 : ZMod 2), Multiplicative.ofAdd (0 : ZMod 2), Multiplicative.ofAdd (1 : ZMod 2)), (Multiplicative.ofAdd (1 : ZMod 2), Multiplicative.ofAdd (1 : ZMod 2), Multiplicative.ofAdd (0 : ZMod 2)), (Multiplicative.ofAdd (1 : ZMod 2), Multiplicative.ofAdd (1 : ZMod 2), Multiplicative.ofAdd (1 : ZMod 2))]

set_option maxRecDepth 100000 in
theorem countE8 : {M : Subgroup (Multiplicative (ZMod 2) × V4) | IsCoatom M}.ncard = 7 := by
  rw [ncard_coatoms_table eE8 (by rw [Fintype.bijective_iff_injective_and_card]; decide) tE8 (by decide) 0 (by decide)]
  decide +kernel

def tA4 : Fin 12 → Fin 12 → Fin 12 := ![![0,1,2,3,4,5,6,7,8,9,10,11], ![1,2,0,6,8,7,9,11,10,3,4,5], ![2,0,1,9,10,11,3,5,4,6,8,7], ![3,5,4,0,2,1,10,9,11,7,6,8], ![4,3,5,7,6,8,0,1,2,10,11,9], ![5,4,3,10,11,9,7,8,6,0,2,1], ![6,7,8,1,0,2,4,3,5,11,9,10], ![7,8,6,4,5,3,11,10,9,1,0,2], ![8,6,7,11,9,10,1,2,0,4,5,3], ![9,11,10,2,1,0,8,6,7,5,3,4], ![10,9,11,5,3,4,2,0,1,8,7,6], ![11,10,9,8,7,6,5,4,3,2,1,0]]

def eA4 : Fin 12 → alternatingGroup (Fin 4) := ![⟨1, Equiv.Perm.mem_alternatingGroup.mpr (by decide)⟩, ⟨Equiv.swap 1 2 * Equiv.swap 2 3, Equiv.Perm.mem_alternatingGroup.mpr (by decide)⟩, ⟨Equiv.swap 1 3 * Equiv.swap 3 2, Equiv.Perm.mem_alternatingGroup.mpr (by decide)⟩, ⟨Equiv.swap 0 1 * Equiv.swap 2 3, Equiv.Perm.mem_alternatingGroup.mpr (by decide)⟩, ⟨Equiv.swap 0 1 * Equiv.swap 1 2, Equiv.Perm.mem_alternatingGroup.mpr (by decide)⟩, ⟨Equiv.swap 0 1 * Equiv.swap 1 3, Equiv.Perm.mem_alternatingGroup.mpr (by decide)⟩, ⟨Equiv.swap 0 2 * Equiv.swap 2 1, Equiv.Perm.mem_alternatingGroup.mpr (by decide)⟩, ⟨Equiv.swap 0 2 * Equiv.swap 2 3, Equiv.Perm.mem_alternatingGroup.mpr (by decide)⟩, ⟨Equiv.swap 0 2 * Equiv.swap 1 3, Equiv.Perm.mem_alternatingGroup.mpr (by decide)⟩, ⟨Equiv.swap 0 3 * Equiv.swap 3 1, Equiv.Perm.mem_alternatingGroup.mpr (by decide)⟩, ⟨Equiv.swap 0 3 * Equiv.swap 3 2, Equiv.Perm.mem_alternatingGroup.mpr (by decide)⟩, ⟨Equiv.swap 0 3 * Equiv.swap 1 2, Equiv.Perm.mem_alternatingGroup.mpr (by decide)⟩]

set_option maxRecDepth 100000 in
theorem countA4 : {M : Subgroup (alternatingGroup (Fin 4)) | IsCoatom M}.ncard = 5 := by
  rw [ncard_coatoms_table eA4 (by rw [Fintype.bijective_iff_injective_and_card]; decide) tA4 (by decide) 0 (by decide)]
  decide +kernel

/-- A proper covering by three subgroups forces index two. -/
theorem index_two_of_cover {G : Type*} [Group G] (M1 M2 M3 : Subgroup G)
    (cover : ∀ g, g ∈ M1 ∨ g ∈ M2 ∨ g ∈ M3)
    (y : G) (y2 : y ∈ M2) (y1 : y ∉ M1) (z : G) (z3 : z ∈ M3) (z1 : z ∉ M1) (z2 : z ∉ M2)
    (p23 : ∀ a, a ∈ M2 → a ∈ M3 → a ∈ M1) : M1.index = 2 := by
  have mixed : ∀ g h : G, g ∈ M2 → g ∉ M1 → h ∈ M3 → h ∉ M1 → g * h ∈ M1 := by
    intro g h g2 g1 h3 h1
    have g3 : g ∉ M3 := fun g3 => g1 (p23 g g2 g3)
    have h2 : h ∉ M2 := fun h2 => h1 (p23 h h2 h3)
    rcases cover (g * h) with c | c | c
    · exact c
    · exact absurd ((M2.mul_mem_cancel_left g2).mp c) h2
    · exact absurd ((M3.mul_mem_cancel_right h3).mp c) g3
  have mixed' : ∀ g h : G, g ∈ M3 → g ∉ M1 → h ∈ M2 → h ∉ M1 → g * h ∈ M1 := by
    intro g h g3 g1 h2 h1
    have g2 : g ∉ M2 := fun g2 => g1 (p23 g g2 g3)
    have h3 : h ∉ M3 := fun h3 => h1 (p23 h h2 h3)
    rcases cover (g * h) with c | c | c
    · exact c
    · exact absurd ((M2.mul_mem_cancel_right h2).mp c) g2
    · exact absurd ((M3.mul_mem_cancel_left g3).mp c) h3
  have both : ∀ g h : G, g ∈ M2 → g ∉ M1 → h ∈ M2 → h ∉ M1 → g * h ∈ M1 := by
    intro g h g2 g1 h2 h1
    have hz : z⁻¹ * h ∈ M1 := by
      rcases cover (z⁻¹ * h) with c | c | c
      · exact c
      · exact absurd (inv_mem_iff.mp ((M2.mul_mem_cancel_right h2).mp c)) z2
      · have : h ∈ M3 := (M3.mul_mem_cancel_left (inv_mem z3)).mp c
        exact absurd (p23 h h2 this) h1
    have := mul_mem (mixed g z g2 g1 z3 z1) hz
    simpa [mul_assoc] using this
  have both' : ∀ g h : G, g ∈ M3 → g ∉ M1 → h ∈ M3 → h ∉ M1 → g * h ∈ M1 := by
    intro g h g3 g1 h3 h1
    have y3 : y ∉ M3 := fun y3 => y1 (p23 y y2 y3)
    have hy : y⁻¹ * h ∈ M1 := by
      rcases cover (y⁻¹ * h) with c | c | c
      · exact c
      · have : h ∈ M2 := (M2.mul_mem_cancel_left (inv_mem y2)).mp c
        exact absurd (p23 h this h3) h1
      · exact absurd (inv_mem_iff.mp ((M3.mul_mem_cancel_right h3).mp c)) y3
    have := mul_mem (mixed' g y g3 g1 y2 y1) hy
    simpa [mul_assoc] using this
  have out : ∀ g h : G, g ∉ M1 → h ∉ M1 → g * h ∈ M1 := by
    intro g h g1 h1
    rcases (cover g).resolve_left g1 with g2 | g3 <;> rcases (cover h).resolve_left h1 with h2 | h3
    · exact both g h g2 g1 h2 h1
    · exact mixed g h g2 g1 h3 h1
    · exact mixed' g h g3 g1 h2 h1
    · exact both' g h g3 g1 h3 h1
  rw [index_eq_two_iff]
  refine ⟨y, fun b => ?_⟩
  by_cases hb : b ∈ M1
  · exact Or.inr ⟨hb, fun h => y1 ((M1.mul_mem_cancel_left hb).mp h)⟩
  · exact Or.inl ⟨out b y hb y1, hb⟩

/-- The character of a subgroup of index two. -/
theorem char_of_index_two {G : Type*} [Group G] (H : Subgroup G) (h : H.index = 2) :
    ∃ χ : G →* Multiplicative (ZMod 2), ∀ x, χ x = 1 ↔ x ∈ H := by
  classical
  have h01 : (Multiplicative.ofAdd (1 : ZMod 2)) ≠ 1 := by decide
  have hsq : Multiplicative.ofAdd (1 : ZMod 2) * Multiplicative.ofAdd 1 = 1 := by decide
  refine ⟨MonoidHom.mk' (fun x => if x ∈ H then 1 else Multiplicative.ofAdd (1 : ZMod 2)) ?_, ?_⟩
  · intro a b
    have := mul_mem_iff_of_index_two h (a := a) (b := b)
    by_cases ha : a ∈ H <;> by_cases hb : b ∈ H <;> simp [ha, hb, this, hsq]
  · intro x
    by_cases hx : x ∈ H <;> simp [hx, h01]

theorem zmod2_cases (x : Multiplicative (ZMod 2)) : x = 1 ∨ x = Multiplicative.ofAdd 1 := by
  revert x; decide

theorem V4_count : {M : Subgroup V4 | IsCoatom M}.ncard = 3 := by
  let e : Fin 4 → V4 := ![(1, 1), (1, Multiplicative.ofAdd 1), (Multiplicative.ofAdd 1, 1),
    (Multiplicative.ofAdd 1, Multiplicative.ofAdd 1)]
  rw [ncard_coatoms_table e (by rw [Fintype.bijective_iff_injective_and_card]; decide)
    ![![0,1,2,3], ![1,0,3,2], ![2,3,0,1], ![3,2,1,0]] (by decide) 0 (by decide)]
  decide +kernel

theorem ncard_coatoms_of_quotient {G H : Type*} [Group G] [Group H] (φ : G →* H)
    (hs : Function.Surjective φ) (hk : ∀ M : Subgroup G, IsCoatom M → φ.ker ≤ M) :
    {M : Subgroup G | IsCoatom M}.ncard = {K : Subgroup H | IsCoatom K}.ncard := by
  have hinj : Function.Injective (Subgroup.comap φ) := Subgroup.comap_injective hs
  have hiff : ∀ K : Subgroup H, IsCoatom (K.comap φ) ↔ IsCoatom K := by
    intro K
    constructor
    · intro h
      refine ⟨fun e => h.1 (by rw [e, comap_top]), fun L hL => ?_⟩
      apply hinj
      rw [comap_top]
      exact h.2 _ (lt_of_le_of_ne (comap_mono hL.le) fun e => hL.ne (hinj e))
    · intro h
      refine ⟨fun e => h.1 (hinj (by rw [e, comap_top])), fun L hL => ?_⟩
      have hkL : φ.ker ≤ L := le_trans (fun x hx => by
        rw [mem_comap, MonoidHom.mem_ker.mp hx]; exact one_mem _) hL.le
      have e : (L.map φ).comap φ = L := comap_map_eq_self hkL
      have : K < L.map φ := by
        refine lt_of_le_of_ne ?_ ?_
        · intro y hy
          obtain ⟨x, rfl⟩ := hs y
          exact ⟨x, hL.le hy, rfl⟩
        · intro e'
          exact hL.ne (by rw [e', e])
      rw [← e, h.2 _ this, comap_top]
  have himg : {M : Subgroup G | IsCoatom M} = Subgroup.comap φ '' {K | IsCoatom K} := by
    ext M
    constructor
    · intro hM
      have e : (M.map φ).comap φ = M := comap_map_eq_self (hk M hM)
      refine ⟨M.map φ, (hiff _).mp ?_, e⟩
      rw [e]; exact hM
    · rintro ⟨K, hK, rfl⟩
      exact (hiff K).mpr hK
  rw [himg, Set.ncard_image_of_injective _ hinj]

/-- Atom `x.grp.order.mixed-sheet.11.solution`, the general description. -/
theorem three_maximal (G : Type*) [Group G] [Finite G] :
    (IsCyclic G → ({M : Subgroup G | IsCoatom M}.ncard = 3 ↔ (Nat.card G).primeFactors.card = 3)) ∧
    (¬ IsCyclic G → ({M : Subgroup G | IsCoatom M}.ncard = 3 ↔
      ∃ (N : Subgroup G) (_ : N.Normal), (∀ M : Subgroup G, IsCoatom M → N ≤ M) ∧
        Nonempty (G ⧸ N ≃* V4))) ∧
    (¬ IsCyclic G → {M : Subgroup G | IsCoatom M}.ncard = 3 →
      IsPGroup 2 G ∧ (∀ M : Subgroup G, IsCoatom M → M.index = 2) ∧
      ∃ M1 M2 M3 : Subgroup G, {M : Subgroup G | IsCoatom M} = {M1, M2, M3} ∧
        (M1 ⊓ M2 ⊓ M3).Normal ∧ (M1 ⊓ M2 ⊓ M3).index = 4) := by
  have onlyif : ¬ IsCyclic G → {M : Subgroup G | IsCoatom M}.ncard = 3 →
      (IsPGroup 2 G ∧ (∀ M : Subgroup G, IsCoatom M → M.index = 2) ∧
      ∃ M1 M2 M3 : Subgroup G, {M : Subgroup G | IsCoatom M} = {M1, M2, M3} ∧
        (M1 ⊓ M2 ⊓ M3).Normal ∧ (M1 ⊓ M2 ⊓ M3).index = 4) ∧
      (∃ (N : Subgroup G) (_ : N.Normal), (∀ M : Subgroup G, IsCoatom M → N ≤ M) ∧
        Nonempty (G ⧸ N ≃* V4)) := by
    intro hnc h3
    obtain ⟨M1, M2, M3, h12, h13, h23, hS⟩ := Set.ncard_eq_three.mp h3
    have co : ∀ M, IsCoatom M ↔ M = M1 ∨ M = M2 ∨ M = M3 := by
      intro M
      change M ∈ {M : Subgroup G | IsCoatom M} ↔ _
      rw [hS]; simp
    have c1 : IsCoatom M1 := (co _).mpr (Or.inl rfl)
    have c2 : IsCoatom M2 := (co _).mpr (Or.inr (Or.inl rfl))
    have c3 : IsCoatom M3 := (co _).mpr (Or.inr (Or.inr rfl))
    have cover : ∀ g : G, g ∈ M1 ∨ g ∈ M2 ∨ g ∈ M3 := by
      intro g
      rcases eq_top_or_exists_le_coatom (zpowers g) with h | ⟨M, hM, hle⟩
      · exact absurd ⟨⟨g, fun y => by change y ∈ zpowers g; rw [h]; exact mem_top y⟩⟩ hnc
      · rcases (co M).mp hM with rfl | rfl | rfl
        · exact Or.inl (hle (mem_zpowers g))
        · exact Or.inr (Or.inl (hle (mem_zpowers g)))
        · exact Or.inr (Or.inr (hle (mem_zpowers g)))
    have two : ∀ A B : Subgroup G, IsCoatom A → IsCoatom B → A ≠ B → ∃ x : G, x ∉ A ∧ x ∉ B := by
      intro A B hA hB hne
      by_contra hc
      push Not at hc
      have a1 : ¬ A ≤ B := fun hle => by
        rcases hA.le_iff.mp hle with h | h
        · exact hB.1 h
        · exact hne h.symm
      have a2 : ¬ B ≤ A := fun hle => by
        rcases hB.le_iff.mp hle with h | h
        · exact hA.1 h
        · exact hne h
      obtain ⟨a, ha1, ha2⟩ := not_le_iff_exists_mem_notMem.mp a1
      obtain ⟨b, hb2, hb1⟩ := not_le_iff_exists_mem_notMem.mp a2
      by_cases hab : a * b ∈ A
      · exact hb1 ((A.mul_mem_cancel_left ha1).mp hab)
      · exact ha2 ((B.mul_mem_cancel_right hb2).mp (hc _ hab))
    obtain ⟨x, x2, x3⟩ := two M2 M3 c2 c3 h23
    obtain ⟨y, y1, y3⟩ := two M1 M3 c1 c3 h13
    obtain ⟨z, z1, z2⟩ := two M1 M2 c1 c2 h12
    have x1 : x ∈ M1 := by
      rcases cover x with h | h | h
      exacts [h, absurd h x2, absurd h x3]
    have y2 : y ∈ M2 := by
      rcases cover y with h | h | h
      exacts [absurd h y1, h, absurd h y3]
    have z3 : z ∈ M3 := by
      rcases cover z with h | h | h
      exacts [absurd h z1, absurd h z2, h]
    have pair : ∀ (A B C : Subgroup G), (∀ g, g ∈ A ∨ g ∈ B ∨ g ∈ C) → ∀ c, c ∈ C → c ∉ A → c ∉ B →
        ∀ a, a ∈ A → a ∈ B → a ∈ C := by
      intro A B C cov c cC cA cB a aA aB
      rcases cov (a * c) with h | h | h
      · exact absurd ((A.mul_mem_cancel_left aA).mp h) cA
      · exact absurd ((B.mul_mem_cancel_left aB).mp h) cB
      · exact (C.mul_mem_cancel_right cC).mp h
    have p12 : ∀ a, a ∈ M1 → a ∈ M2 → a ∈ M3 := pair M1 M2 M3 cover z z3 z1 z2
    have cov132 : ∀ g, g ∈ M1 ∨ g ∈ M3 ∨ g ∈ M2 := fun g => by
      rcases cover g with h | h | h
      exacts [Or.inl h, Or.inr (Or.inr h), Or.inr (Or.inl h)]
    have cov231 : ∀ g, g ∈ M2 ∨ g ∈ M3 ∨ g ∈ M1 := fun g => by
      rcases cover g with h | h | h
      exacts [Or.inr (Or.inr h), Or.inl h, Or.inr (Or.inl h)]
    have p13 : ∀ a, a ∈ M1 → a ∈ M3 → a ∈ M2 := pair M1 M3 M2 cov132 y y2 y1 y3
    have p23 : ∀ a, a ∈ M2 → a ∈ M3 → a ∈ M1 := pair M2 M3 M1 cov231 x x1 x2 x3
    have i1 : M1.index = 2 := index_two_of_cover M1 M2 M3 cover y y2 y1 z z3 z1 z2 p23
    have i2 : M2.index = 2 := index_two_of_cover M2 M1 M3 (fun g => by
      rcases cover g with h | h | h
      exacts [Or.inr (Or.inl h), Or.inl h, Or.inr (Or.inr h)]) x x1 x2 z z3 z2 z1 p13
    have i3 : M3.index = 2 := index_two_of_cover M3 M1 M2 (fun g => by
      rcases cover g with h | h | h
      exacts [Or.inr (Or.inl h), Or.inr (Or.inr h), Or.inl h]) x x1 x3 y y2 y3 y1 p12
    have idx : ∀ M : Subgroup G, IsCoatom M → M.index = 2 := by
      intro M hM
      rcases (co M).mp hM with rfl | rfl | rfl
      exacts [i1, i2, i3]
    obtain ⟨χ1, k1⟩ := char_of_index_two M1 i1
    obtain ⟨χ2, k2⟩ := char_of_index_two M2 i2
    let φ : G →* V4 := χ1.prod χ2
    have hker : φ.ker = M1 ⊓ M2 ⊓ M3 := by
      ext g
      have : g ∈ φ.ker ↔ g ∈ M1 ∧ g ∈ M2 := by
        rw [MonoidHom.mem_ker, ← k1, ← k2]; exact Prod.ext_iff
      rw [this, mem_inf, mem_inf]
      exact ⟨fun h => ⟨h, p12 g h.1 h.2⟩, fun h => h.1⟩
    have hs : Function.Surjective φ := by
      have hx : φ x = (1, Multiplicative.ofAdd 1) :=
        Prod.ext ((k1 x).mpr x1) ((zmod2_cases (χ2 x)).resolve_left fun h => x2 ((k2 x).mp h))
      have hy : φ y = (Multiplicative.ofAdd 1, 1) :=
        Prod.ext ((zmod2_cases (χ1 y)).resolve_left fun h => y1 ((k1 y).mp h)) ((k2 y).mpr y2)
      rintro ⟨u, v⟩
      rcases zmod2_cases u with rfl | rfl <;> rcases zmod2_cases v with rfl | rfl
      · exact ⟨1, map_one φ⟩
      · exact ⟨x, hx⟩
      · exact ⟨y, hy⟩
      · exact ⟨y * x, by rw [map_mul, hx, hy]; rfl⟩
    have hN : (M1 ⊓ M2 ⊓ M3).Normal := hker ▸ φ.normal_ker
    have e4 : G ⧸ φ.ker ≃* V4 := QuotientGroup.quotientKerEquivOfSurjective φ hs
    have i4 : (M1 ⊓ M2 ⊓ M3).index = 4 := by
      rw [← hker, Subgroup.index_eq_card, Nat.card_congr e4.toEquiv, Nat.card_eq_fintype_card]
      rfl
    have h2g : IsPGroup 2 G := by
      have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
      obtain ⟨S⟩ := (inferInstance : Nonempty (Sylow 2 G))
      have hStop : (S : Subgroup G) = ⊤ := by
        rcases eq_top_or_exists_le_coatom (S : Subgroup G) with h | ⟨M, hM, hle⟩
        · exact h
        · have := index_dvd_of_le hle
          rw [idx M hM] at this
          exact absurd this S.not_dvd_index
      intro g
      obtain ⟨k, hk⟩ := S.isPGroup ⟨g, hStop ▸ mem_top g⟩
      exact ⟨k, by simpa using congrArg Subtype.val hk⟩
    refine ⟨⟨h2g, idx, M1, M2, M3, hS, hN, i4⟩, M1 ⊓ M2 ⊓ M3, hN, ?_, ?_⟩
    · intro M hM
      rcases (co M).mp hM with rfl | rfl | rfl
      exacts [inf_le_left.trans inf_le_left, inf_le_left.trans inf_le_right, inf_le_right]
    · exact ⟨(QuotientGroup.quotientMulEquivOfEq hker.symm).trans e4⟩
  refine ⟨fun _ => by rw [cyclic_ncard_coatoms], fun hnc => ⟨fun h => (onlyif hnc h).2, ?_⟩,
    fun hnc h => (onlyif hnc h).1⟩
  rintro ⟨N, _, hle, ⟨e⟩⟩
  let φ : G →* V4 := e.toMonoidHom.comp (QuotientGroup.mk' N)
  have hs : Function.Surjective φ := e.surjective.comp (QuotientGroup.mk'_surjective N)
  have hker : φ.ker = N := by
    ext g
    change e (QuotientGroup.mk g) = 1 ↔ g ∈ N
    rw [e.map_eq_one_iff, QuotientGroup.eq_one_iff]
  rw [ncard_coatoms_of_quotient φ hs (hker ▸ hle), V4_count]

theorem V4_sq : ∀ x : V4, x ^ 2 = 1 := by decide

/-- A finite 2-group with two generators mapping to the two basis vectors of `C₂ × C₂` has exactly
three maximal subgroups, all of index two. -/
theorem three_of_two_generators {G : Type*} [Group G] [Finite G] (hG : IsPGroup 2 G)
    (φ : G →* V4) (a b : G) (ha : φ a = (Multiplicative.ofAdd 1, 1))
    (hb : φ b = (1, Multiplicative.ofAdd 1)) (hgen : Subgroup.closure {a, b} = ⊤) :
    ¬ IsCyclic G ∧ {M : Subgroup G | IsCoatom M}.ncard = 3 ∧
      ∀ M : Subgroup G, IsCoatom M → M.index = 2 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hs : Function.Surjective φ := by
    rintro ⟨u, v⟩
    rcases zmod2_cases u with rfl | rfl <;> rcases zmod2_cases v with rfl | rfl
    · exact ⟨1, map_one φ⟩
    · exact ⟨b, hb⟩
    · exact ⟨a, ha⟩
    · exact ⟨a * b, by rw [map_mul, ha, hb]; rfl⟩
  have idx : ∀ M : Subgroup G, IsCoatom M → M.index = 2 := by
    intro M hM
    have := hG.isNilpotent
    have hn : M.Normal := NormalizerCondition.normal_of_coatom M Group.normalizerCondition_of_isNilpotent hM
    have hQ : IsPGroup 2 (G ⧸ M) := hG.to_quotient M
    have : Nontrivial (G ⧸ M) := by
      obtain ⟨g, -, hg⟩ := exists_mem_notMem_of_lt hM.lt_top
      exact ⟨⟨QuotientGroup.mk g, 1, fun h => hg ((QuotientGroup.eq_one_iff g).mp h)⟩⟩
    obtain ⟨k, hk, hcard⟩ := hQ.nontrivial_iff_card.mp this
    obtain ⟨q, hq⟩ := exists_prime_orderOf_dvd_card' (G := G ⧸ M) 2
      (hcard ▸ dvd_pow_self 2 hk.ne')
    have htop : zpowers q = ⊤ := by
      have hlt : M < (zpowers q).comap (QuotientGroup.mk' M) := by
        refine lt_of_le_of_ne ?_ ?_
        · intro x hx
          rw [mem_comap, QuotientGroup.mk'_apply, (QuotientGroup.eq_one_iff x).mpr hx]
          exact one_mem _
        · intro e
          obtain ⟨x, hx⟩ := QuotientGroup.mk'_surjective M q
          have : x ∈ M := by
            rw [e, mem_comap, hx]; exact mem_zpowers q
          have : q = 1 := hx ▸ (QuotientGroup.eq_one_iff x).mpr this
          rw [this, orderOf_one] at hq
          exact absurd hq (by norm_num)
      have := hM.2 _ hlt
      apply Subgroup.comap_injective (QuotientGroup.mk'_surjective M)
      rw [this, comap_top]
    rw [Subgroup.index_eq_card, ← Subgroup.card_top, ← htop, Nat.card_zpowers, hq]
  have hk : ∀ M : Subgroup G, IsCoatom M → φ.ker ≤ M := by
    intro M hM x hx
    obtain ⟨χ, hχ⟩ := char_of_index_two M (idx M hM)
    have pick : ∀ c : Multiplicative (ZMod 2),
        ∃ f : Multiplicative (ZMod 2) →* Multiplicative (ZMod 2), f (Multiplicative.ofAdd 1) = c := by
      intro c
      rcases zmod2_cases c with rfl | rfl
      · exact ⟨1, rfl⟩
      · exact ⟨MonoidHom.id _, rfl⟩
    obtain ⟨f, hf⟩ := pick (χ a)
    obtain ⟨g, hg⟩ := pick (χ b)
    have : χ = (f.coprod g).comp φ := by
      refine MonoidHom.eq_of_eqOn_dense hgen ?_
      rintro y (rfl | rfl)
      · simp [ha, hf]
      · simp [hb, hg]
    exact (hχ x).mp (by rw [this, MonoidHom.comp_apply, MonoidHom.mem_ker.mp hx, map_one])
  refine ⟨fun hc => ?_, ?_, idx⟩
  · have : IsCyclic V4 := isCyclic_of_surjective φ hs
    obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := V4)
    have h1 := orderOf_eq_card_of_forall_mem_zpowers hg
    have h2 : orderOf g ∣ 2 := orderOf_dvd_of_pow_eq_one (V4_sq g)
    rw [h1, Nat.card_eq_fintype_card] at h2
    have h3 : Fintype.card V4 = 4 := rfl
    rw [h3] at h2
    omega
  · rw [ncard_coatoms_of_quotient φ hs hk, V4_count]

theorem ex_V4 : ¬ IsCyclic (Multiplicative (ZMod 2) × Multiplicative (ZMod 2)) ∧ {M : Subgroup (Multiplicative (ZMod 2) × Multiplicative (ZMod 2)) | IsCoatom M}.ncard = 3 ∧
    ∀ M : Subgroup (Multiplicative (ZMod 2) × Multiplicative (ZMod 2)), IsCoatom M → M.index = 2 := by
  have h2 : IsPGroup 2 (Multiplicative (ZMod 2) × Multiplicative (ZMod 2)) := IsPGroup.of_card (n := 2) (by rw [Nat.card_eq_fintype_card]; rfl)
  let φ : Multiplicative (ZMod 2) × Multiplicative (ZMod 2) →* V4 :=
    MonoidHom.prodMap (AddMonoidHom.toMultiplicative (ZMod.castHom (show 2 ∣ 2 by norm_num) (ZMod 2)).toAddMonoidHom)
      (AddMonoidHom.toMultiplicative (ZMod.castHom (show 2 ∣ 2 by norm_num) (ZMod 2)).toAddMonoidHom)
  refine three_of_two_generators h2 φ ((Multiplicative.ofAdd (1 : ZMod 2), 1)) ((1, Multiplicative.ofAdd (1 : ZMod 2))) (by decide) (by decide) ?_
  rw [eq_top_iff]
  intro g _
  have key : ∀ g : Multiplicative (ZMod 2) × Multiplicative (ZMod 2), ∃ m n : Fin 16, g = ((Multiplicative.ofAdd (1 : ZMod 2), 1) : Multiplicative (ZMod 2) × Multiplicative (ZMod 2)) ^ (m : ℕ) * ((1, Multiplicative.ofAdd (1 : ZMod 2)) : Multiplicative (ZMod 2) × Multiplicative (ZMod 2)) ^ (n : ℕ) := by decide +kernel
  obtain ⟨m, n, h⟩ := key g
  rw [h]
  exact mul_mem (pow_mem (subset_closure (Set.mem_insert _ _)) _)
    (pow_mem (subset_closure (Set.mem_insert_of_mem _ rfl)) _)

theorem ex_C4C2 : ¬ IsCyclic (Multiplicative (ZMod 4) × Multiplicative (ZMod 2)) ∧ {M : Subgroup (Multiplicative (ZMod 4) × Multiplicative (ZMod 2)) | IsCoatom M}.ncard = 3 ∧
    ∀ M : Subgroup (Multiplicative (ZMod 4) × Multiplicative (ZMod 2)), IsCoatom M → M.index = 2 := by
  have h2 : IsPGroup 2 (Multiplicative (ZMod 4) × Multiplicative (ZMod 2)) := IsPGroup.of_card (n := 3) (by rw [Nat.card_eq_fintype_card]; rfl)
  let φ : Multiplicative (ZMod 4) × Multiplicative (ZMod 2) →* V4 :=
    MonoidHom.prodMap (AddMonoidHom.toMultiplicative (ZMod.castHom (show 2 ∣ 4 by norm_num) (ZMod 2)).toAddMonoidHom)
      (AddMonoidHom.toMultiplicative (ZMod.castHom (show 2 ∣ 2 by norm_num) (ZMod 2)).toAddMonoidHom)
  refine three_of_two_generators h2 φ ((Multiplicative.ofAdd (1 : ZMod 4), 1)) ((1, Multiplicative.ofAdd (1 : ZMod 2))) (by decide) (by decide) ?_
  rw [eq_top_iff]
  intro g _
  have key : ∀ g : Multiplicative (ZMod 4) × Multiplicative (ZMod 2), ∃ m n : Fin 16, g = ((Multiplicative.ofAdd (1 : ZMod 4), 1) : Multiplicative (ZMod 4) × Multiplicative (ZMod 2)) ^ (m : ℕ) * ((1, Multiplicative.ofAdd (1 : ZMod 2)) : Multiplicative (ZMod 4) × Multiplicative (ZMod 2)) ^ (n : ℕ) := by decide +kernel
  obtain ⟨m, n, h⟩ := key g
  rw [h]
  exact mul_mem (pow_mem (subset_closure (Set.mem_insert _ _)) _)
    (pow_mem (subset_closure (Set.mem_insert_of_mem _ rfl)) _)

theorem ex_C4C4 : ¬ IsCyclic (Multiplicative (ZMod 4) × Multiplicative (ZMod 4)) ∧ {M : Subgroup (Multiplicative (ZMod 4) × Multiplicative (ZMod 4)) | IsCoatom M}.ncard = 3 ∧
    ∀ M : Subgroup (Multiplicative (ZMod 4) × Multiplicative (ZMod 4)), IsCoatom M → M.index = 2 := by
  have h2 : IsPGroup 2 (Multiplicative (ZMod 4) × Multiplicative (ZMod 4)) := IsPGroup.of_card (n := 4) (by rw [Nat.card_eq_fintype_card]; rfl)
  let φ : Multiplicative (ZMod 4) × Multiplicative (ZMod 4) →* V4 :=
    MonoidHom.prodMap (AddMonoidHom.toMultiplicative (ZMod.castHom (show 2 ∣ 4 by norm_num) (ZMod 2)).toAddMonoidHom)
      (AddMonoidHom.toMultiplicative (ZMod.castHom (show 2 ∣ 4 by norm_num) (ZMod 2)).toAddMonoidHom)
  refine three_of_two_generators h2 φ ((Multiplicative.ofAdd (1 : ZMod 4), 1)) ((1, Multiplicative.ofAdd (1 : ZMod 4))) (by decide) (by decide) ?_
  rw [eq_top_iff]
  intro g _
  have key : ∀ g : Multiplicative (ZMod 4) × Multiplicative (ZMod 4), ∃ m n : Fin 16, g = ((Multiplicative.ofAdd (1 : ZMod 4), 1) : Multiplicative (ZMod 4) × Multiplicative (ZMod 4)) ^ (m : ℕ) * ((1, Multiplicative.ofAdd (1 : ZMod 4)) : Multiplicative (ZMod 4) × Multiplicative (ZMod 4)) ^ (n : ℕ) := by decide +kernel
  obtain ⟨m, n, h⟩ := key g
  rw [h]
  exact mul_mem (pow_mem (subset_closure (Set.mem_insert _ _)) _)
    (pow_mem (subset_closure (Set.mem_insert_of_mem _ rfl)) _)

theorem ex_C8C2 : ¬ IsCyclic (Multiplicative (ZMod 8) × Multiplicative (ZMod 2)) ∧ {M : Subgroup (Multiplicative (ZMod 8) × Multiplicative (ZMod 2)) | IsCoatom M}.ncard = 3 ∧
    ∀ M : Subgroup (Multiplicative (ZMod 8) × Multiplicative (ZMod 2)), IsCoatom M → M.index = 2 := by
  have h2 : IsPGroup 2 (Multiplicative (ZMod 8) × Multiplicative (ZMod 2)) := IsPGroup.of_card (n := 4) (by rw [Nat.card_eq_fintype_card]; rfl)
  let φ : Multiplicative (ZMod 8) × Multiplicative (ZMod 2) →* V4 :=
    MonoidHom.prodMap (AddMonoidHom.toMultiplicative (ZMod.castHom (show 2 ∣ 8 by norm_num) (ZMod 2)).toAddMonoidHom)
      (AddMonoidHom.toMultiplicative (ZMod.castHom (show 2 ∣ 2 by norm_num) (ZMod 2)).toAddMonoidHom)
  refine three_of_two_generators h2 φ ((Multiplicative.ofAdd (1 : ZMod 8), 1)) ((1, Multiplicative.ofAdd (1 : ZMod 2))) (by decide) (by decide) ?_
  rw [eq_top_iff]
  intro g _
  have key : ∀ g : Multiplicative (ZMod 8) × Multiplicative (ZMod 2), ∃ m n : Fin 16, g = ((Multiplicative.ofAdd (1 : ZMod 8), 1) : Multiplicative (ZMod 8) × Multiplicative (ZMod 2)) ^ (m : ℕ) * ((1, Multiplicative.ofAdd (1 : ZMod 2)) : Multiplicative (ZMod 8) × Multiplicative (ZMod 2)) ^ (n : ℕ) := by decide +kernel
  obtain ⟨m, n, h⟩ := key g
  rw [h]
  exact mul_mem (pow_mem (subset_closure (Set.mem_insert _ _)) _)
    (pow_mem (subset_closure (Set.mem_insert_of_mem _ rfl)) _)

theorem ex_D4 : ¬ IsCyclic (DihedralGroup 4) ∧ {M : Subgroup (DihedralGroup 4) | IsCoatom M}.ncard = 3 ∧
    ∀ M : Subgroup (DihedralGroup 4), IsCoatom M → M.index = 2 := by
  have h2 : IsPGroup 2 (DihedralGroup 4) := IsPGroup.of_card (n := 3) (by rw [Nat.card_eq_fintype_card]; rfl)
  let f : DihedralGroup 4 → V4 := fun x => match x with
    | .r i => (Multiplicative.ofAdd (ZMod.castHom (show 2 ∣ 4 by norm_num) (ZMod 2) i), 1)
    | .sr i => (Multiplicative.ofAdd (ZMod.castHom (show 2 ∣ 4 by norm_num) (ZMod 2) i), Multiplicative.ofAdd 1)
  let φ : DihedralGroup 4 →* V4 := MonoidHom.mk' f (by decide +kernel)
  refine three_of_two_generators h2 φ (DihedralGroup.r 1) (DihedralGroup.sr 0) (by decide) (by decide) ?_
  rw [eq_top_iff]
  intro g _
  have key : ∀ g : DihedralGroup 4, ∃ m n : Fin 16, g = (DihedralGroup.r 1 : DihedralGroup 4) ^ (m : ℕ) * (DihedralGroup.sr 0 : DihedralGroup 4) ^ (n : ℕ) := by decide +kernel
  obtain ⟨m, n, h⟩ := key g
  rw [h]
  exact mul_mem (pow_mem (subset_closure (Set.mem_insert _ _)) _)
    (pow_mem (subset_closure (Set.mem_insert_of_mem _ rfl)) _)

theorem ex_D16 : ¬ IsCyclic (DihedralGroup 8) ∧ {M : Subgroup (DihedralGroup 8) | IsCoatom M}.ncard = 3 ∧
    ∀ M : Subgroup (DihedralGroup 8), IsCoatom M → M.index = 2 := by
  have h2 : IsPGroup 2 (DihedralGroup 8) := IsPGroup.of_card (n := 4) (by rw [Nat.card_eq_fintype_card]; rfl)
  let f : DihedralGroup 8 → V4 := fun x => match x with
    | .r i => (Multiplicative.ofAdd (ZMod.castHom (show 2 ∣ 8 by norm_num) (ZMod 2) i), 1)
    | .sr i => (Multiplicative.ofAdd (ZMod.castHom (show 2 ∣ 8 by norm_num) (ZMod 2) i), Multiplicative.ofAdd 1)
  let φ : DihedralGroup 8 →* V4 := MonoidHom.mk' f (by decide +kernel)
  refine three_of_two_generators h2 φ (DihedralGroup.r 1) (DihedralGroup.sr 0) (by decide) (by decide) ?_
  rw [eq_top_iff]
  intro g _
  have key : ∀ g : DihedralGroup 8, ∃ m n : Fin 16, g = (DihedralGroup.r 1 : DihedralGroup 8) ^ (m : ℕ) * (DihedralGroup.sr 0 : DihedralGroup 8) ^ (n : ℕ) := by decide +kernel
  obtain ⟨m, n, h⟩ := key g
  rw [h]
  exact mul_mem (pow_mem (subset_closure (Set.mem_insert _ _)) _)
    (pow_mem (subset_closure (Set.mem_insert_of_mem _ rfl)) _)

theorem ex_Q8 : ¬ IsCyclic (QuaternionGroup 2) ∧ {M : Subgroup (QuaternionGroup 2) | IsCoatom M}.ncard = 3 ∧
    ∀ M : Subgroup (QuaternionGroup 2), IsCoatom M → M.index = 2 := by
  have h2 : IsPGroup 2 (QuaternionGroup 2) := IsPGroup.of_card (n := 3) (by rw [Nat.card_eq_fintype_card]; rfl)
  let f : QuaternionGroup 2 → V4 := fun x => match x with
    | .a i => (Multiplicative.ofAdd (ZMod.castHom (show 2 ∣ 2 * 2 by norm_num) (ZMod 2) i), 1)
    | .xa i => (Multiplicative.ofAdd (ZMod.castHom (show 2 ∣ 2 * 2 by norm_num) (ZMod 2) i), Multiplicative.ofAdd 1)
  let φ : QuaternionGroup 2 →* V4 := MonoidHom.mk' f (by decide +kernel)
  refine three_of_two_generators h2 φ (QuaternionGroup.a 1) (QuaternionGroup.xa 0) (by decide) (by decide) ?_
  rw [eq_top_iff]
  intro g _
  have key : ∀ g : QuaternionGroup 2, ∃ m n : Fin 16, g = (QuaternionGroup.a 1 : QuaternionGroup 2) ^ (m : ℕ) * (QuaternionGroup.xa 0 : QuaternionGroup 2) ^ (n : ℕ) := by decide +kernel
  obtain ⟨m, n, h⟩ := key g
  rw [h]
  exact mul_mem (pow_mem (subset_closure (Set.mem_insert _ _)) _)
    (pow_mem (subset_closure (Set.mem_insert_of_mem _ rfl)) _)

/-- Atom `x.grp.order.mixed-sheet.11.solution`: the examples, the groups that miss, and the remark
that the condition on `N` cannot be dropped. -/
theorem three_maximal_examples :
    ((Nat.primeFactors 30).card = 3 ∧ (Nat.primeFactors 60).card = 3) ∧
    ({M : Subgroup (Equiv.Perm (Fin 3)) | IsCoatom M}.ncard = 4 ∧
      {M : Subgroup (Multiplicative (ZMod 3) × V4) | IsCoatom M}.ncard = 4 ∧
      {M : Subgroup (alternatingGroup (Fin 4)) | IsCoatom M}.ncard = 5 ∧
      {M : Subgroup (Multiplicative (ZMod 2) × V4) | IsCoatom M}.ncard = 7) ∧
    (∃ φ : Multiplicative (ZMod 2) × V4 →* V4, Function.Surjective φ) := by
  refine ⟨⟨?_, ?_⟩, ⟨countS3, countC3V4, countA4, countE8⟩,
    MonoidHom.snd _ _, fun v => ⟨(1, v), rfl⟩⟩
  · rw [show Nat.primeFactors 30 = {2, 3, 5} by
      rw [show (30 : ℕ) = 2 * 3 * 5 by norm_num, Nat.primeFactors_mul (by norm_num) (by norm_num),
        Nat.primeFactors_mul (by norm_num) (by norm_num), Nat.Prime.primeFactors (by norm_num),
        Nat.Prime.primeFactors (by norm_num), Nat.Prime.primeFactors (by norm_num)]
      rfl]
    rfl
  · rw [show Nat.primeFactors 60 = {2, 3, 5} by
      rw [show (60 : ℕ) = 2 ^ 2 * 3 * 5 by norm_num, Nat.primeFactors_mul (by norm_num) (by norm_num),
        Nat.primeFactors_mul (by norm_num) (by norm_num),
        Nat.primeFactors_prime_pow (by norm_num) (by norm_num), Nat.Prime.primeFactors (by norm_num),
        Nat.Prime.primeFactors (by norm_num)]
      rfl]
    rfl

/-- Atom `x.grp.order.mixed-sheet.11.solution`: the condition read through the Frattini subgroup. -/
theorem frattini_condition (G : Type*) [Group G] [Finite G] :
    (∃ (N : Subgroup G) (_ : N.Normal), (∀ M : Subgroup G, IsCoatom M → N ≤ M) ∧
        Nonempty (G ⧸ N ≃* V4)) ↔
      Nonempty (G ⧸ frattini G ≃* V4) := by
  have low : ∀ N : Subgroup G, (∀ M : Subgroup G, IsCoatom M → N ≤ M) → N ≤ frattini G := by
    intro N h
    exact le_iInf₂ fun M hM => h M hM
  have up : ∀ M : Subgroup G, IsCoatom M → frattini G ≤ M := fun M hM => frattini_le_coatom hM
  constructor
  · rintro ⟨N, _, hN, ⟨e⟩⟩
    have : frattini G ≤ N := by
      let φ : G →* V4 := e.toMonoidHom.comp (QuotientGroup.mk' N)
      intro g hg
      have key : ∀ K : Subgroup V4, IsCoatom K → φ g ∈ K := by
        intro K hK
        have hs : Function.Surjective φ := e.surjective.comp (QuotientGroup.mk'_surjective N)
        have : IsCoatom (K.comap φ) := by
          refine ⟨fun h => hK.1 (Subgroup.comap_injective hs (by rw [h, comap_top])), fun L hL => ?_⟩
          have hkL : φ.ker ≤ L := le_trans (fun x hx => by
            rw [mem_comap, MonoidHom.mem_ker.mp hx]; exact one_mem _) hL.le
          have e' : (L.map φ).comap φ = L := comap_map_eq_self hkL
          have : K < L.map φ := by
            refine lt_of_le_of_ne ?_ ?_
            · intro y hy
              obtain ⟨x, rfl⟩ := hs y
              exact ⟨x, hL.le hy, rfl⟩
            · intro h
              exact hL.ne (by rw [h, e'])
          rw [← e', hK.2 _ this, comap_top]
        exact up _ this hg
      have coat : ∀ c : V4 →* Multiplicative (ZMod 2), Function.Surjective c → IsCoatom c.ker := by
        intro c hc
        have hi : c.ker.index = 2 := by
          rw [index_ker, MonoidHom.range_eq_top.mpr hc, Subgroup.card_top, Nat.card_eq_fintype_card]
          rfl
        refine ⟨fun h => by rw [h, index_top] at hi; omega, fun L hL => ?_⟩
        have h1 := relIndex_mul_index hL.le
        rw [hi] at h1
        have h2 : c.ker.relIndex L ≠ 1 := fun h => hL.not_ge (relIndex_eq_one.mp h)
        have h3 : L.index = 1 := by
          rcases (Nat.dvd_prime Nat.prime_two).mp ⟨_, (h1.symm.trans (mul_comm _ _))⟩ with h | h
          · exact h
          · rw [h] at h1; omega
        exact index_eq_one.mp h3
      have a := key _ (coat (MonoidHom.fst _ _) fun v => ⟨(v, 1), rfl⟩)
      have b := key _ (coat (MonoidHom.snd _ _) fun v => ⟨(1, v), rfl⟩)
      have : φ g = 1 := Prod.ext a b
      change e (QuotientGroup.mk g) = 1 at this
      rwa [e.map_eq_one_iff, QuotientGroup.eq_one_iff] at this
    have he : N = frattini G := le_antisymm (low N hN) this
    subst he
    exact ⟨e⟩
  · rintro ⟨e⟩
    exact ⟨frattini G, inferInstance, up, ⟨e⟩⟩

/-- Atom `x.grp.order.mixed-sheet.11.solution`: all parts together. -/
theorem sheet11 :
    (∀ (G : Type) [Group G] [Finite G],
    (IsCyclic G → ({M : Subgroup G | IsCoatom M}.ncard = 3 ↔ (Nat.card G).primeFactors.card = 3)) ∧
    (¬ IsCyclic G → ({M : Subgroup G | IsCoatom M}.ncard = 3 ↔
      ∃ (N : Subgroup G) (_ : N.Normal), (∀ M : Subgroup G, IsCoatom M → N ≤ M) ∧
        Nonempty (G ⧸ N ≃* V4))) ∧
    (¬ IsCyclic G → {M : Subgroup G | IsCoatom M}.ncard = 3 →
      IsPGroup 2 G ∧ (∀ M : Subgroup G, IsCoatom M → M.index = 2) ∧
      ∃ M1 M2 M3 : Subgroup G, {M : Subgroup G | IsCoatom M} = {M1, M2, M3} ∧
        (M1 ⊓ M2 ⊓ M3).Normal ∧ (M1 ⊓ M2 ⊓ M3).index = 4)) ∧
    (∀ (G : Type) [Group G] [Finite G],
    (∃ (N : Subgroup G) (_ : N.Normal), (∀ M : Subgroup G, IsCoatom M → N ≤ M) ∧
        Nonempty (G ⧸ N ≃* V4)) ↔
      Nonempty (G ⧸ frattini G ≃* V4)) ∧
    (    ((Nat.primeFactors 30).card = 3 ∧ (Nat.primeFactors 60).card = 3) ∧
    ({M : Subgroup (Equiv.Perm (Fin 3)) | IsCoatom M}.ncard = 4 ∧
      {M : Subgroup (Multiplicative (ZMod 3) × V4) | IsCoatom M}.ncard = 4 ∧
      {M : Subgroup (alternatingGroup (Fin 4)) | IsCoatom M}.ncard = 5 ∧
      {M : Subgroup (Multiplicative (ZMod 2) × V4) | IsCoatom M}.ncard = 7) ∧
    (∃ φ : Multiplicative (ZMod 2) × V4 →* V4, Function.Surjective φ)) ∧
    (¬ IsCyclic (Multiplicative (ZMod 2) × Multiplicative (ZMod 2)) ∧ {M : Subgroup (Multiplicative (ZMod 2) × Multiplicative (ZMod 2)) | IsCoatom M}.ncard = 3 ∧
      ∀ M : Subgroup (Multiplicative (ZMod 2) × Multiplicative (ZMod 2)), IsCoatom M → M.index = 2) ∧
    (¬ IsCyclic (Multiplicative (ZMod 4) × Multiplicative (ZMod 2)) ∧ {M : Subgroup (Multiplicative (ZMod 4) × Multiplicative (ZMod 2)) | IsCoatom M}.ncard = 3 ∧
      ∀ M : Subgroup (Multiplicative (ZMod 4) × Multiplicative (ZMod 2)), IsCoatom M → M.index = 2) ∧
    (¬ IsCyclic (Multiplicative (ZMod 4) × Multiplicative (ZMod 4)) ∧ {M : Subgroup (Multiplicative (ZMod 4) × Multiplicative (ZMod 4)) | IsCoatom M}.ncard = 3 ∧
      ∀ M : Subgroup (Multiplicative (ZMod 4) × Multiplicative (ZMod 4)), IsCoatom M → M.index = 2) ∧
    (¬ IsCyclic (Multiplicative (ZMod 8) × Multiplicative (ZMod 2)) ∧ {M : Subgroup (Multiplicative (ZMod 8) × Multiplicative (ZMod 2)) | IsCoatom M}.ncard = 3 ∧
      ∀ M : Subgroup (Multiplicative (ZMod 8) × Multiplicative (ZMod 2)), IsCoatom M → M.index = 2) ∧
    (¬ IsCyclic (DihedralGroup 4) ∧ {M : Subgroup (DihedralGroup 4) | IsCoatom M}.ncard = 3 ∧
      ∀ M : Subgroup (DihedralGroup 4), IsCoatom M → M.index = 2) ∧
    (¬ IsCyclic (DihedralGroup 8) ∧ {M : Subgroup (DihedralGroup 8) | IsCoatom M}.ncard = 3 ∧
      ∀ M : Subgroup (DihedralGroup 8), IsCoatom M → M.index = 2) ∧
    (¬ IsCyclic (QuaternionGroup 2) ∧ {M : Subgroup (QuaternionGroup 2) | IsCoatom M}.ncard = 3 ∧
      ∀ M : Subgroup (QuaternionGroup 2), IsCoatom M → M.index = 2) :=
  ⟨fun G _ _ => three_maximal G, fun G _ _ => frattini_condition G, three_maximal_examples,
    ex_V4, ex_C4C2, ex_C4C4, ex_C8C2, ex_D4, ex_D16, ex_Q8⟩

/-! ### The dihedral group of order eight -/

abbrev D4 := DihedralGroup 4

/-- The ten subgroups in the order of the table:
`e, Z, <s>, <r²s>, <rs>, <r³s>, <r>, K1, K2, D4`. -/
def S : Fin 10 → Finset D4 :=
  ![{1}, {1, .r 2}, {1, .sr 0}, {1, .sr 2}, {1, .sr 3}, {1, .sr 1},
    {1, .r 1, .r 2, .r 3}, {1, .r 2, .sr 0, .sr 2}, {1, .r 2, .sr 3, .sr 1}, Finset.univ]

theorem S_closed : ∀ i, 1 ∈ S i ∧ (∀ a ∈ S i, ∀ b ∈ S i, a * b ∈ S i) ∧ ∀ a ∈ S i, a⁻¹ ∈ S i := by
  decide +kernel

def K (i : Fin 10) : Subgroup D4 where
  carrier := S i
  one_mem' := (S_closed i).1
  mul_mem' ha hb := (S_closed i).2.1 _ ha _ hb
  inv_mem' ha := (S_closed i).2.2 _ ha

theorem mem_K (i : Fin 10) (x : D4) : x ∈ K i ↔ x ∈ S i := Iff.rfl

theorem all_finsets : ∀ s : Finset D4, 1 ∈ s → (∀ a ∈ s, ∀ b ∈ s, a * b ∈ s) → ∃ i, s = S i := by
  decide +kernel

theorem all_subgroups (H : Subgroup D4) : ∃ i, H = K i := by
  classical
  obtain ⟨i, hi⟩ := all_finsets (Finset.univ.filter (· ∈ H)) (by simp)
    (fun a ha b hb => by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha hb ⊢
      exact mul_mem ha hb)
  refine ⟨i, ?_⟩
  ext x
  rw [mem_K, ← hi]
  simp

theorem K_le (i j : Fin 10) : K i ≤ K j ↔ S i ⊆ S j := Iff.rfl

theorem K_inj : Function.Injective K := by
  intro i j h
  have : S i = S j := Finset.coe_injective (congrArg (fun H : Subgroup D4 => (H : Set D4)) h)
  exact (by decide +kernel : ∀ i j : Fin 10, S i = S j → i = j) i j this

theorem normal_K (i : Fin 10) : (K i).Normal ↔ ∀ x ∈ S i, ∀ g : D4, g * x * g⁻¹ ∈ S i :=
  ⟨fun h x hx g => h.conj_mem x hx g, fun h => ⟨fun x hx g => h x hx g⟩⟩

def isN (i : Fin 10) : Prop := ∀ x ∈ S i, ∀ g : D4, g * x * g⁻¹ ∈ S i
instance : DecidablePred isN := fun i => by unfold isN; infer_instance

def ncl : Fin 10 → Fin 10 := ![0, 1, 7, 7, 8, 8, 6, 7, 8, 9]
def cor : Fin 10 → Fin 10 := ![0, 1, 0, 0, 0, 0, 6, 7, 8, 9]
def nor : Fin 10 → Fin 10 := ![9, 9, 7, 7, 8, 8, 9, 9, 9, 9]
def dcz : Fin 10 → Fin 10 := ![1, 1, 7, 7, 8, 8, 6, 7, 8, 9]

theorem ncl_spec : ∀ i, isN (ncl i) ∧ S i ⊆ S (ncl i) ∧ ∀ j, isN j → S i ⊆ S j → S (ncl i) ⊆ S j := by
  decide +kernel

theorem cor_spec : ∀ i, isN (cor i) ∧ S (cor i) ⊆ S i ∧ ∀ j, isN j → S j ⊆ S i → S j ⊆ S (cor i) := by
  decide +kernel

theorem nor_spec : ∀ i, ∀ g : D4, g ∈ S (nor i) ↔ ∀ x : D4, x ∈ S i ↔ g * x * g⁻¹ ∈ S i := by
  decide +kernel

def cz (i : Fin 10) : Finset D4 := Finset.univ.filter fun g => ∀ h ∈ S i, h * g = g * h

def cidx : Fin 10 → Fin 10 := ![9, 9, 7, 7, 8, 8, 6, 7, 8, 1]

theorem cz_spec : ∀ i, cz i = S (cidx i) := by decide +kernel

theorem centralizer_K (i : Fin 10) : Subgroup.centralizer (K i : Set D4) = K (cidx i) := by
  ext g
  rw [mem_centralizer_iff, mem_K, ← cz_spec]
  simp [cz, mem_K]

theorem closure_value (i : Fin 10) : Subgroup.normalClosure (K i : Set D4) = K (ncl i) := by
  obtain ⟨h1, h2, h3⟩ := ncl_spec i
  have : (K (ncl i)).Normal := (normal_K _).mpr h1
  apply le_antisymm
  · exact Subgroup.normalClosure_le_normal (fun x hx => h2 hx)
  · obtain ⟨j, hj⟩ := all_subgroups (Subgroup.normalClosure (K i : Set D4))
    rw [hj, K_le]
    refine h3 j ((normal_K j).mp (hj ▸ Subgroup.normalClosure_normal)) ?_
    rw [← K_le, ← hj]
    exact Subgroup.le_normalClosure

theorem core_value (i : Fin 10) : (K i).normalCore = K (cor i) := by
  obtain ⟨h1, h2, h3⟩ := cor_spec i
  have : (K (cor i)).Normal := (normal_K _).mpr h1
  apply le_antisymm
  · obtain ⟨j, hj⟩ := all_subgroups (K i).normalCore
    rw [hj, K_le]
    refine h3 j ((normal_K j).mp (hj ▸ inferInstance)) ?_
    rw [← K_le, ← hj]
    exact Subgroup.normalCore_le _
  · exact Subgroup.normal_le_normalCore.mpr h2

theorem normalizer_value (i : Fin 10) : Subgroup.normalizer (K i : Set D4) = K (nor i) := by
  ext g
  rw [mem_K, nor_spec]
  exact Subgroup.mem_normalizer_iff

/-- Atom `x.grp.order.mixed-sheet.12.solution`. -/
theorem D4_table :
    (∀ H : Subgroup D4, ∃ i, H = K i) ∧ Function.Injective K ∧
    (∀ i, Subgroup.normalClosure (K i : Set D4) = K (![0, 1, 7, 7, 8, 8, 6, 7, 8, 9] i) ∧
      (K i).normalCore = K (![0, 1, 0, 0, 0, 0, 6, 7, 8, 9] i) ∧
      Subgroup.normalizer (K i : Set D4) = K (![9, 9, 7, 7, 8, 8, 9, 9, 9, 9] i) ∧
      Subgroup.centralizer (Subgroup.centralizer (K i : Set D4) : Set D4)
        = K (![1, 1, 7, 7, 8, 8, 6, 7, 8, 9] i)) ∧
    (∀ i, (K i).Normal ↔ i ∈ ({0, 1, 6, 7, 8, 9} : Finset (Fin 10))) ∧
    (let c : Subgroup D4 → Subgroup D4 := fun H => Subgroup.normalClosure (H : Set D4)
     let k : Subgroup D4 → Subgroup D4 := fun H => H.normalCore
     let n : Subgroup D4 → Subgroup D4 := fun H => Subgroup.normalizer (H : Set D4)
     let z : Subgroup D4 → Subgroup D4 := fun H =>
       Subgroup.centralizer (Subgroup.centralizer (H : Set D4) : Set D4)
     (Monotone c ∧ (∀ H, H ≤ c H) ∧ (∀ H, c (c H) = c H) ∧ ¬ ∀ H, c H ≤ H) ∧
     (Monotone z ∧ (∀ H, H ≤ z H) ∧ (∀ H, z (z H) = z H) ∧ ¬ ∀ H, z H ≤ H) ∧
     (Monotone k ∧ (∀ H, k H ≤ H) ∧ (∀ H, k (k H) = k H) ∧ ¬ ∀ H, H ≤ k H) ∧
     ((∀ H, H ≤ n H) ∧ ¬ Monotone n ∧ (¬ ∀ H, n (n H) = n H) ∧ ¬ ∀ H, n H ≤ H)) := by
  have dz : ∀ i, Subgroup.centralizer (Subgroup.centralizer (K i : Set D4) : Set D4) = K (dcz i) := by
    intro i
    rw [centralizer_K, centralizer_K]
    exact congrArg K (by revert i; decide)
  have normals : ∀ i, (K i).Normal ↔ i ∈ ({0, 1, 6, 7, 8, 9} : Finset (Fin 10)) := by
    intro i
    rw [normal_K]
    change isN i ↔ _
    revert i; decide +kernel
  refine ⟨all_subgroups, K_inj, fun i => ⟨closure_value i, core_value i, normalizer_value i, dz i⟩,
    normals, ?_⟩
  intro c k n z
  have hc : ∀ i, c (K i) = K (ncl i) := closure_value
  have hk : ∀ i, k (K i) = K (cor i) := core_value
  have hn : ∀ i, n (K i) = K (nor i) := normalizer_value
  have hz : ∀ i, z (K i) = K (dcz i) := dz
  have mono : ∀ (f : Subgroup D4 → Subgroup D4) (t : Fin 10 → Fin 10), (∀ i, f (K i) = K (t i)) →
      (∀ i j, S i ⊆ S j → S (t i) ⊆ S (t j)) → Monotone f := by
    intro f t hf h A B hAB
    obtain ⟨i, rfl⟩ := all_subgroups A
    obtain ⟨j, rfl⟩ := all_subgroups B
    rw [hf, hf]; exact h i j hAB
  have each : ∀ (P : Subgroup D4 → Prop), (∀ i, P (K i)) → ∀ H, P H := by
    intro P h H
    obtain ⟨i, rfl⟩ := all_subgroups H
    exact h i
  have le' : ∀ i j, S i ⊆ S j → K i ≤ K j := fun _ _ h => h
  refine ⟨⟨mono c ncl hc (by decide +kernel), each _ fun i => ?_, each _ fun i => ?_, fun h => ?_⟩,
    ⟨mono z dcz hz (by decide +kernel), each _ fun i => ?_, each _ fun i => ?_, fun h => ?_⟩,
    ⟨mono k cor hk (by decide +kernel), each _ fun i => ?_, each _ fun i => ?_, fun h => ?_⟩,
    each _ fun i => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩
  · rw [hc]; exact le' _ _ ((ncl_spec i).2.1)
  · rw [hc, hc]; exact congrArg K (by revert i; decide)
  · have := h (K 2)
    rw [hc, K_le] at this
    exact absurd this (by decide +kernel)
  · rw [hz]; exact le' _ _ (by revert i; decide +kernel)
  · rw [hz, hz]; exact congrArg K (by revert i; decide)
  · have := h (K 0)
    rw [hz, K_le] at this
    exact absurd this (by decide +kernel)
  · rw [hk]; exact le' _ _ ((cor_spec i).2.1)
  · rw [hk, hk]; exact congrArg K (by revert i; decide)
  · have := h (K 2)
    rw [hk, K_le] at this
    exact absurd this (by decide +kernel)
  · rw [hn]; exact le' _ _ (by revert i; decide +kernel)
  · have := h (le' 0 2 (by decide +kernel))
    rw [hn, hn, K_le] at this
    exact absurd this (by decide +kernel)
  · have := h (K 2)
    rw [hn, hn] at this
    exact absurd (K_inj this) (by decide)
  · have := h (K 0)
    rw [hn, K_le] at this
    exact absurd this (by decide +kernel)

/-! ### Intersections of subgroups of finite index -/

theorem finset_inf_finiteIndex {G : Type*} [Group G] (s : Finset (Subgroup G))
    (h : ∀ H ∈ s, H.FiniteIndex) : (s.inf id).FiniteIndex := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.inf_empty]
    exact inferInstance
  | insert a s _ ih =>
    rw [Finset.inf_insert]
    have : a.FiniteIndex := h a (Finset.mem_insert_self _ _)
    have : (s.inf id).FiniteIndex := ih fun H hH => h H (Finset.mem_insert_of_mem hH)
    change (a ⊓ s.inf id).FiniteIndex
    infer_instance

/-- Atom `x.grp.order.mixed-sheet.13.solution`. -/
theorem finite_index_flaw :
    (∀ (G : Type) [Group G], (⊤ : Subgroup G).FiniteIndex ∧
      (∀ H K : Subgroup G, H.FiniteIndex → K.FiniteIndex → (H ⊓ K).FiniteIndex) ∧
      (∀ s : Finset (Subgroup G), (∀ H ∈ s, H.FiniteIndex) → (s.inf id).FiniteIndex) ∧
      (∀ H K : Subgroup G, H.FiniteIndex → K.FiniteIndex →
        (H ⊓ K).index ≤ H.index * K.index)) ∧
    ((∀ n : ℕ, 1 ≤ n → ∃ H : Subgroup (Multiplicative ℤ), H.FiniteIndex ∧
        ∀ x, x ∈ H ↔ (n : ℤ) ∣ x.toAdd) ∧
      (∀ x : Multiplicative ℤ, (∀ n : ℕ, 1 ≤ n → (n : ℤ) ∣ x.toAdd) → x = 1) ∧
      sInf {H : Subgroup (Multiplicative ℤ) | H.FiniteIndex} = ⊥ ∧
      ¬ (⊥ : Subgroup (Multiplicative ℤ)).FiniteIndex) ∧
    ¬ ∀ (G : Type) [Group G], (sInf {H : Subgroup G | H.FiniteIndex}).FiniteIndex := by
  have nz : ∀ n : ℕ, 1 ≤ n → ∃ H : Subgroup (Multiplicative ℤ), H.FiniteIndex ∧
      ∀ x, x ∈ H ↔ (n : ℤ) ∣ x.toAdd := by
    intro n hn
    have : NeZero n := ⟨by omega⟩
    let f : Multiplicative ℤ →* Multiplicative (ZMod n) :=
      AddMonoidHom.toMultiplicative (Int.castRingHom (ZMod n)).toAddMonoidHom
    refine ⟨f.ker, inferInstance, fun x => ?_⟩
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd x.toAdd n)
  have meet : ∀ x : Multiplicative ℤ, (∀ n : ℕ, 1 ≤ n → (n : ℤ) ∣ x.toAdd) → x = 1 := by
    intro x hx
    have h2 : x.toAdd = 0 := by
      apply Int.eq_zero_of_dvd_of_natAbs_lt_natAbs (hx (x.toAdd.natAbs + 1) (by omega))
      rw [Int.natAbs_natCast]; omega
    exact toAdd_eq_zero.mp h2
  have hbot : sInf {H : Subgroup (Multiplicative ℤ) | H.FiniteIndex} = ⊥ := by
    rw [eq_bot_iff]
    intro x hx
    refine mem_bot.mpr (meet x fun n hn => ?_)
    obtain ⟨H, hH, hm⟩ := nz n hn
    exact (hm x).mp (mem_sInf.mp hx H hH)
  have hnf : ¬ (⊥ : Subgroup (Multiplicative ℤ)).FiniteIndex := by
    intro h
    exact h.index_ne_zero (by rw [index_bot, Nat.card_eq_zero_of_infinite])
  refine ⟨fun G _ => ⟨inferInstance, fun H K _ _ => inferInstance, finset_inf_finiteIndex,
      fun H K _ _ => Subgroup.index_inf_le⟩,
    ⟨nz, meet, hbot, hnf⟩, fun h => ?_⟩
  have := h (Multiplicative ℤ)
  rw [hbot] at this
  exact hnf this

/-! ### One maximal subgroup -/

theorem divisible_coatom (M : Subgroup (Multiplicative ℚ × Multiplicative (ZMod 2)))
    (hM : IsCoatom M) : M = (MonoidHom.snd _ _).ker := by
  have key : ∀ q : ℚ, (Multiplicative.ofAdd q, (1 : Multiplicative (ZMod 2))) ∈ M := by
    by_contra h
    push Not at h
    obtain ⟨q, hq⟩ := h
    set a : Multiplicative ℚ × Multiplicative (ZMod 2) := (Multiplicative.ofAdd q, 1) with ha
    let P : ℕ → Subgroup (Multiplicative ℚ × Multiplicative (ZMod 2)) := fun n =>
      M.comap (powMonoidHom n)
    have hP : ∀ n, M ≤ P n := fun n x hx => pow_mem hx n
    have root : ∀ n : ℕ, n ≠ 0 → ∃ b : Multiplicative ℚ × Multiplicative (ZMod 2), b ^ n = a := by
      intro n hn
      refine ⟨(Multiplicative.ofAdd (q / n), 1), Prod.ext ?_ (one_pow n)⟩
      change Multiplicative.ofAdd (q / n) ^ n = Multiplicative.ofAdd q
      rw [← ofAdd_nsmul, nsmul_eq_mul]
      congr 1
      field_simp
    have nottop : ∀ n : ℕ, n ≠ 0 → P n ≠ ⊤ := by
      intro n hn h
      obtain ⟨b, hb⟩ := root n hn
      have : b ∈ P n := h ▸ mem_top b
      exact hq (hb ▸ this)
    have eq : ∀ n : ℕ, n ≠ 0 → ∀ x, x ^ n ∈ M → x ∈ M := by
      intro n hn x hx
      rcases hM.le_iff.mp (hP n) with h | h
      · exact absurd h (nottop n hn)
      · rw [← h]; exact hx
    have h2 : ((1 : Multiplicative ℚ), Multiplicative.ofAdd (1 : ZMod 2)) ∈ M := by
      refine eq 2 two_ne_zero _ ?_
      have : ((1 : Multiplicative ℚ), Multiplicative.ofAdd (1 : ZMod 2)) ^ 2 = 1 := by
        refine Prod.ext (one_pow 2) ?_
        change Multiplicative.ofAdd (1 : ZMod 2) ^ 2 = 1
        decide
      rw [this]; exact one_mem _
    have htop : M ⊔ zpowers a = ⊤ := by
      apply hM.2
      exact lt_of_le_of_ne le_sup_left fun e => hq (by
        have : a ∈ M ⊔ zpowers a := Subgroup.mem_sup_right (mem_zpowers a)
        rwa [← e] at this)
    obtain ⟨b, hb⟩ := root 2 two_ne_zero
    have : b ∈ M ⊔ zpowers a := htop ▸ mem_top b
    obtain ⟨m, hm, y, hy, he⟩ := mem_sup.mp this
    obtain ⟨k, rfl⟩ := mem_zpowers_iff.mp hy
    have e2 : a = m ^ 2 * a ^ (2 * k) := by
      have : b ^ 2 = m ^ 2 * a ^ (2 * k) := by
        rw [← he, mul_pow, two_mul, zpow_add, sq (a ^ k)]
      exact hb.symm.trans this
    have e3 : a ^ (1 - 2 * k) ∈ M := by
      have : a ^ (1 - 2 * k) = m ^ 2 := by
        rw [zpow_sub, zpow_one, mul_inv_eq_iff_eq_mul]
        exact e2
      rw [this]; exact pow_mem hm 2
    have e4 : a ^ (1 - 2 * k).natAbs ∈ M := by
      rcases Int.natAbs_eq (1 - 2 * k) with h | h
      · rw [h, zpow_natCast] at e3; exact e3
      · rw [h, zpow_neg, zpow_natCast, inv_mem_iff] at e3; exact e3
    exact hq (eq _ (Int.natAbs_ne_zero.mpr (by omega)) a e4)
  have hi : ((MonoidHom.snd (Multiplicative ℚ) (Multiplicative (ZMod 2))).ker).index = 2 := by
    rw [index_ker, MonoidHom.range_eq_top.mpr fun v => ⟨(1, v), rfl⟩, Subgroup.card_top,
      Nat.card_eq_fintype_card]
    rfl
  have hle : (MonoidHom.snd (Multiplicative ℚ) (Multiplicative (ZMod 2))).ker ≤ M := by
    rintro ⟨x, y⟩ h
    have hy : y = 1 := h
    subst hy
    exact key x.toAdd
  rcases eq_or_lt_of_le hle with h | h
  · exact h.symm
  · refine absurd ?_ hM.1
    have h1 := relIndex_mul_index h.le
    rw [hi] at h1
    have h2 : (MonoidHom.snd (Multiplicative ℚ) (Multiplicative (ZMod 2))).ker.relIndex M ≠ 1 :=
      fun e => h.not_ge (relIndex_eq_one.mp e)
    rcases (Nat.dvd_prime Nat.prime_two).mp ⟨_, (h1.symm.trans (mul_comm _ _))⟩ with e | e
    · exact index_eq_one.mp e
    · rw [e] at h1; omega

/-- Atom `x.grp.order.mixed-sheet.14.solution`. -/
theorem one_maximal_flaw :
    (∀ (G : Type) [Group G], (Finite G ∨ Group.FG G) → ∀ H : Subgroup G, H ≠ ⊤ →
      ∃ M : Subgroup G, IsCoatom M ∧ H ≤ M) ∧
    (let G := Multiplicative ℚ × Multiplicative (ZMod 2)
     let M : Subgroup G := (MonoidHom.snd _ _).ker
     let x : G := (1, Multiplicative.ofAdd 1)
     (∀ N : Subgroup G, IsCoatom N ↔ N = M) ∧ (∀ g : G, g ∈ M ↔ g.2 = 1) ∧ ¬ IsCyclic G ∧
       x ∉ M ∧ zpowers x ≠ ⊤ ∧ ∀ N : Subgroup G, IsCoatom N → ¬ zpowers x ≤ N) ∧
    ¬ ∀ (G : Type) [Group G], (∃! M : Subgroup G, IsCoatom M) → IsCyclic G := by
  have fg : ∀ (G : Type) [Group G], (Finite G ∨ Group.FG G) → ∀ H : Subgroup G, H ≠ ⊤ →
      ∃ M : Subgroup G, IsCoatom M ∧ H ≤ M := by
    intro G _ h H hH
    have hfg : Group.FG G := by
      rcases h with h | h
      · infer_instance
      · exact h
    have : IsCoatomic (Subgroup G) := by
      refine CompleteLattice.coatomic_of_top_compact ?_
      obtain ⟨u, hu, hfin⟩ := (Subgroup.fg_iff (⊤ : Subgroup G)).mp (Group.fg_def.mp hfg)
      obtain ⟨s, rfl⟩ : ∃ s : Finset G, (s : Set G) = u := ⟨hfin.toFinset, hfin.coe_toFinset⟩
      rw [← hu]
      have e : Subgroup.closure (s : Set G) = s.sup fun g => zpowers g := by
        apply le_antisymm
        · rw [closure_le]
          intro g hg
          exact (Finset.le_sup (f := fun g => zpowers g) hg) (mem_zpowers g)
        · exact Finset.sup_le fun g hg => zpowers_le.mpr (subset_closure hg)
      rw [e]
      refine _root_.isCompactElement_finsetSup (α := Subgroup G) (f := fun g => zpowers g) s fun g _ => ?_
      rw [_root_.isCompactElement_iff_le_of_directed_sSup_le]
      intro d hne hd hle
      have := (mem_sSup_of_directedOn hne hd).mp (hle (mem_zpowers g))
      obtain ⟨K, hK, hg⟩ := this
      exact ⟨K, hK, zpowers_le.mpr hg⟩
    rcases eq_top_or_exists_le_coatom H with h | h
    · exact absurd h hH
    · exact h
  have hco : IsCoatom (MonoidHom.snd (Multiplicative ℚ) (Multiplicative (ZMod 2))).ker := by
    have hi : ((MonoidHom.snd (Multiplicative ℚ) (Multiplicative (ZMod 2))).ker).index = 2 := by
      rw [index_ker, MonoidHom.range_eq_top.mpr fun v => ⟨(1, v), rfl⟩, Subgroup.card_top,
        Nat.card_eq_fintype_card]
      rfl
    refine ⟨fun h => by rw [h, index_top] at hi; omega, fun L hL => ?_⟩
    have h1 := relIndex_mul_index hL.le
    rw [hi] at h1
    have h2 : (MonoidHom.snd (Multiplicative ℚ) (Multiplicative (ZMod 2))).ker.relIndex L ≠ 1 :=
      fun e => hL.not_ge (relIndex_eq_one.mp e)
    rcases (Nat.dvd_prime Nat.prime_two).mp ⟨_, (h1.symm.trans (mul_comm _ _))⟩ with e | e
    · exact index_eq_one.mp e
    · rw [e] at h1; omega
  have only : ∀ N : Subgroup (Multiplicative ℚ × Multiplicative (ZMod 2)),
      IsCoatom N ↔ N = (MonoidHom.snd _ _).ker :=
    fun N => ⟨divisible_coatom N, fun h => h ▸ hco⟩
  have hx : ((1 : Multiplicative ℚ), Multiplicative.ofAdd (1 : ZMod 2)) ∉
      (MonoidHom.snd (Multiplicative ℚ) (Multiplicative (ZMod 2))).ker := by
    intro h
    have : Multiplicative.ofAdd (1 : ZMod 2) = 1 := h
    exact absurd this (by decide)
  have htop : zpowers ((1 : Multiplicative ℚ), Multiplicative.ofAdd (1 : ZMod 2)) ≠ ⊤ := by
    intro h
    have : (Multiplicative.ofAdd (1 : ℚ), (1 : Multiplicative (ZMod 2))) ∈
        zpowers ((1 : Multiplicative ℚ), Multiplicative.ofAdd (1 : ZMod 2)) := h ▸ mem_top _
    obtain ⟨k, hk⟩ := mem_zpowers_iff.mp this
    have := congrArg Prod.fst hk
    rw [Prod.pow_fst, one_zpow] at this
    exact one_ne_zero (ofAdd_eq_one.mp this.symm)
  have nc : ¬ IsCyclic (Multiplicative ℚ × Multiplicative (ZMod 2)) := by
    intro h
    obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := Multiplicative ℚ × Multiplicative (ZMod 2))
    have htg : zpowers g = ⊤ := (eq_top_iff' _).mpr hg
    by_cases hgm : g ∈ (MonoidHom.snd (Multiplicative ℚ) (Multiplicative (ZMod 2))).ker
    · exact hco.1 (top_le_iff.mp (htg ▸ zpowers_le.mpr hgm))
    · have : Group.FG (Multiplicative ℚ × Multiplicative (ZMod 2)) := by
        refine Group.fg_def.mpr ((Subgroup.fg_iff _).mpr ⟨{g}, ?_, Set.finite_singleton _⟩)
        rw [← zpowers_eq_closure, htg]
      obtain ⟨N, hN, hle⟩ := fg _ (Or.inr this) _ htop
      rw [(only N).mp hN] at hle
      exact hx (hle (mem_zpowers _))
  refine ⟨fg, ⟨only, fun g => Iff.rfl, nc, hx, htop, fun N hN hle => ?_⟩, fun h => ?_⟩
  · rw [(only N).mp hN] at hle
    exact hx (hle (mem_zpowers _))
  · exact nc (h _ ⟨_, hco, fun N hN => (only N).mp hN⟩)

/-! ### Simple quotients -/

/-- The content of lines A, C, E, D, B. -/
theorem simple_quotient_of_fg (G : Type*) [Group G] [Group.FG G] (N : Subgroup G) [N.Normal]
    (hN : N ≠ ⊤) :
    ∃ (M : Subgroup G) (_ : M.Normal), N ≤ M ∧ M ≠ ⊤ ∧ IsSimpleGroup (G ⧸ M) ∧
      Function.Surjective (QuotientGroup.mk' M) ∧ (QuotientGroup.mk' M).ker = M := by
  set 𝒩 : Set (Subgroup G) := {H | H.Normal ∧ N ≤ H ∧ H ≠ ⊤} with h𝒩
  have mem : N ∈ 𝒩 := ⟨inferInstance, le_rfl, hN⟩
  have chain : ∀ c ⊆ 𝒩, IsChain (· ≤ ·) c → ∀ y ∈ c, ∃ ub ∈ 𝒩, ∀ z ∈ c, z ≤ ub := by
    intro c hc hch y hy
    have hne : c.Nonempty := ⟨y, hy⟩
    have hd : DirectedOn (· ≤ ·) c := hch.directedOn
    refine ⟨sSup c, ⟨⟨fun x hx g => ?_⟩, ?_, ?_⟩, fun z hz => le_sSup hz⟩
    · obtain ⟨H, hH, hxH⟩ := (mem_sSup_of_directedOn hne hd).mp hx
      exact (mem_sSup_of_directedOn hne hd).mpr ⟨H, hH, (hc hH).1.conj_mem x hxH g⟩
    · exact (hc hy).2.1.trans (le_sSup hy)
    · intro htop
      obtain ⟨u, hs, hfin⟩ := (Subgroup.fg_iff (⊤ : Subgroup G)).mp (Group.fg_def.mp inferInstance)
      obtain ⟨s, rfl⟩ : ∃ s : Finset G, (s : Set G) = u := ⟨hfin.toFinset, hfin.coe_toFinset⟩
      have : ∃ H ∈ c, (s : Set G) ⊆ H := by
        have key : ∀ t : Finset G, ∃ H ∈ c, (t : Set G) ⊆ H := by
          classical
          intro t
          induction t using Finset.induction_on with
          | empty => exact ⟨y, hy, by simp⟩
          | insert a t _ ih =>
            obtain ⟨H, hH, ht⟩ := ih
            have ha : a ∈ sSup c := htop ▸ mem_top a
            obtain ⟨H', hH', ha'⟩ := (mem_sSup_of_directedOn hne hd).mp ha
            obtain ⟨H'', hH'', h1, h2⟩ := hd H hH H' hH'
            refine ⟨H'', hH'', ?_⟩
            rw [Finset.coe_insert]
            exact Set.insert_subset (h2 ha') (ht.trans h1)
        exact key s
      obtain ⟨H, hH, hsub⟩ := this
      exact (hc hH).2.2 (top_le_iff.mp (hs ▸ (closure_le H).mpr hsub))
  obtain ⟨M, hNM, hM⟩ := zorn_le_nonempty₀ 𝒩 chain N mem
  obtain ⟨hMn, hNM', hMt⟩ := hM.prop
  have : Nontrivial (G ⧸ M) := by
    obtain ⟨g, hg⟩ : ∃ g, g ∉ M := by
      by_contra h
      push Not at h
      exact hMt ((eq_top_iff' _).mpr h)
    exact ⟨⟨QuotientGroup.mk g, 1, fun h => hg ((QuotientGroup.eq_one_iff g).mp h)⟩⟩
  refine ⟨M, hMn, hNM, hMt, ⟨fun L hL => ?_⟩, QuotientGroup.mk'_surjective M, QuotientGroup.ker_mk' M⟩
  by_cases h : L.comap (QuotientGroup.mk' M) = ⊤
  · right
    apply Subgroup.comap_injective (QuotientGroup.mk'_surjective M)
    rw [h, comap_top]
  · left
    have hle : M ≤ L.comap (QuotientGroup.mk' M) := by
      intro x hx
      rw [mem_comap, QuotientGroup.mk'_apply, (QuotientGroup.eq_one_iff x).mpr hx]
      exact one_mem _
    have : L.comap (QuotientGroup.mk' M) = M :=
      le_antisymm (hM.le_of_ge ⟨hL.comap _, hNM'.trans hle, h⟩ hle) hle
    apply Subgroup.comap_injective (QuotientGroup.mk'_surjective M)
    rw [this, MonoidHom.comap_bot, QuotientGroup.ker_mk']

/-- A subgroup of a finitely generated group need not be finitely generated: in the group of
permutations of `ℚ` generated by `x ↦ x + 1` and `x ↦ 2x`. -/
theorem fg_with_non_fg_subgroup :
    ∃ (G : Subgroup (Equiv.Perm ℚ)), Subgroup.FG G ∧ ∃ H : Subgroup (Equiv.Perm ℚ), H ≤ G ∧ ¬ Subgroup.FG H := by
  classical
  let a : Equiv.Perm ℚ := Equiv.addRight 1
  let b : Equiv.Perm ℚ := Equiv.mulLeft₀ 2 two_ne_zero
  let G : Subgroup (Equiv.Perm ℚ) := closure {a, b}
  let t : ℕ → Equiv.Perm ℚ := fun n => (b ^ n)⁻¹ * a * b ^ n
  have hb : ∀ (n : ℕ) (x : ℚ), (b ^ n) x = 2 ^ n * x := by
    intro n
    induction n with
    | zero => intro x; simp
    | succ n ih =>
      intro x
      rw [pow_succ, Equiv.Perm.mul_apply, ih]
      change 2 ^ n * (2 * x) = _
      ring
  have ht : ∀ (n : ℕ) (x : ℚ), t n x = x + (1 / 2) ^ n := by
    intro n x
    change (b ^ n)⁻¹ (a ((b ^ n) x)) = _
    rw [Equiv.Perm.inv_def, Equiv.symm_apply_eq, hb, hb]
    change 2 ^ n * x + 1 = 2 ^ n * (x + (1 / 2) ^ n)
    rw [mul_add, ← mul_pow]
    norm_num
  have htG : ∀ n, t n ∈ G := by
    intro n
    have ha : a ∈ G := subset_closure (Set.mem_insert _ _)
    have hbG : b ∈ G := subset_closure (Set.mem_insert_of_mem _ rfl)
    exact mul_mem (mul_mem (inv_mem (pow_mem hbG n)) ha) (pow_mem hbG n)
  let H : Subgroup (Equiv.Perm ℚ) := closure (Set.range t)
  refine ⟨G, (Subgroup.fg_iff G).mpr ⟨{a, b}, rfl, Set.toFinite _⟩, H, (closure_le G).mpr (by rintro _ ⟨n, rfl⟩; exact htG n), ?_⟩
  intro hfg
  obtain ⟨u, hs, hfin⟩ := (Subgroup.fg_iff H).mp hfg
  obtain ⟨s, rfl⟩ : ∃ s : Finset (Equiv.Perm ℚ), (s : Set (Equiv.Perm ℚ)) = u :=
    ⟨hfin.toFinset, hfin.coe_toFinset⟩
  -- translations by multiples of `(1/2)^N`
  let T : ℕ → Subgroup (Equiv.Perm ℚ) := fun N =>
    { carrier := {f | ∃ k : ℤ, ∀ x, f x = x + k * (1 / 2) ^ N}
      one_mem' := ⟨0, fun x => by simp⟩
      mul_mem' := by
        rintro f g ⟨k, hk⟩ ⟨l, hl⟩
        refine ⟨k + l, fun x => ?_⟩
        rw [Equiv.Perm.mul_apply, hk, hl]
        push_cast; ring
      inv_mem' := by
        rintro f ⟨k, hk⟩
        refine ⟨-k, fun x => ?_⟩
        rw [Equiv.Perm.inv_def, Equiv.symm_apply_eq, hk]
        push_cast; ring }
  have mono : Monotone T := by
    refine monotone_nat_of_le_succ fun N f => ?_
    rintro ⟨k, hk⟩
    refine ⟨2 * k, fun x => ?_⟩
    rw [hk, pow_succ]
    push_cast; ring
  have htT : ∀ n, t n ∈ T n := fun n => ⟨1, fun x => by rw [ht]; simp⟩
  have hHT : H ≤ ⨆ N, T N := by
    rw [closure_le]
    rintro _ ⟨n, rfl⟩
    exact le_iSup T n (htT n)
  have : ∃ N, (s : Set (Equiv.Perm ℚ)) ⊆ T N := by
    have key : ∀ u : Finset (Equiv.Perm ℚ), (∀ f ∈ u, f ∈ H) → ∃ N, ∀ f ∈ u, f ∈ T N := by
      intro u
      induction u using Finset.induction_on with
      | empty => exact fun _ => ⟨0, by simp⟩
      | insert f u _ ih =>
        intro h
        obtain ⟨N, hN⟩ := ih fun g hg => h g (Finset.mem_insert_of_mem hg)
        obtain ⟨m, hm⟩ := (mem_iSup_of_directed mono.directed_le).mp
          (hHT (h f (Finset.mem_insert_self _ _)))
        refine ⟨max N m, fun g hg => ?_⟩
        rcases Finset.mem_insert.mp hg with rfl | hg
        · exact mono (le_max_right _ _) hm
        · exact mono (le_max_left _ _) (hN g hg)
    obtain ⟨N, hN⟩ := key s fun f hf => hs ▸ subset_closure hf
    exact ⟨N, hN⟩
  obtain ⟨N, hN⟩ := this
  have : t (N + 1) ∈ T N := by
    have h1 : t (N + 1) ∈ H := subset_closure ⟨_, rfl⟩
    rw [← hs] at h1
    exact (closure_le (T N)).mpr hN h1
  obtain ⟨k, hk⟩ := this
  have h := hk 0
  rw [ht, zero_add, zero_add, pow_succ] at h
  have h2 : (1 : ℚ) / 2 = k := by
    have hp : ((1 : ℚ) / 2) ^ N ≠ 0 := pow_ne_zero _ (by norm_num)
    apply mul_left_cancel₀ hp
    rw [h, mul_comm]
  have h3 : (2 : ℤ) * k = 1 := by
    have : (2 : ℚ) * k = 1 := by rw [← h2]; norm_num
    exact_mod_cast this
  omega

/-- Atom `x.grp.order.mixed-sheet.15.solution`. -/
theorem order_lines :
    (∀ (G : Type) [Group G] [Group.FG G] (N : Subgroup G) [N.Normal], N ≠ ⊤ →
      ∃ (S : Type) (_ : Group S) (f : G →* S), IsSimpleGroup S ∧ Function.Surjective f ∧ N ≤ f.ker) ∧
    (let A := alternatingGroup (Fin 5)
     IsSimpleGroup A ∧ (⊥ : Subgroup A) ≠ ⊤ ∧
      (∀ L : Subgroup A, L.Normal → ⊥ < L → L = ⊤) ∧ ¬ IsCoatom (⊥ : Subgroup A) ∧
      ∃ c : A, c.val = Equiv.swap 0 1 * Equiv.swap 1 2 ∧ ⊥ < zpowers c ∧ zpowers c < ⊤) ∧
    (∃ (G : Subgroup (Equiv.Perm ℚ)), Subgroup.FG G ∧ ∃ H : Subgroup (Equiv.Perm ℚ), H ≤ G ∧ ¬ Subgroup.FG H) := by
  refine ⟨?_, ?_, fg_with_non_fg_subgroup⟩
  · intro G _ _ N _ hN
    obtain ⟨M, _, hNM, _, hs, hsurj, hker⟩ := simple_quotient_of_fg G N hN
    exact ⟨G ⧸ M, inferInstance, QuotientGroup.mk' M, hs, hsurj, hker.symm ▸ hNM⟩
  · intro A
    have hs : IsSimpleGroup A := alternatingGroup.isSimpleGroup (by simp)
    have hcard : Nat.card A = 60 := by
      rw [Nat.card_eq_fintype_card]; decide
    let c : A := ⟨Equiv.swap 0 1 * Equiv.swap 1 2, Equiv.Perm.mem_alternatingGroup.mpr (by decide)⟩
    have hc1 : c ≠ 1 := by
      intro h
      exact absurd (congrArg Subtype.val h) (by decide)
    have hc3 : c ^ 3 = 1 := by
      apply Subtype.ext
      change (Equiv.swap (0 : Fin 5) 1 * Equiv.swap 1 2) ^ 3 = 1
      decide
    have h1 : ⊥ < zpowers c := by
      rw [bot_lt_iff_ne_bot]
      exact fun h => hc1 (zpowers_eq_bot.mp h)
    have h2 : zpowers c < ⊤ := by
      rw [lt_top_iff_ne_top]
      intro h
      have hle : orderOf c ≤ 3 := orderOf_le_of_pow_eq_one (by norm_num) hc3
      have : Nat.card (zpowers c) = 60 := by rw [h, Subgroup.card_top, hcard]
      rw [Nat.card_zpowers] at this
      omega
    refine ⟨hs, (h1.trans h2).ne, fun L hL h => ?_, fun h => ?_, c, rfl, h1, h2⟩
    · exact (have := hL; (hs.eq_bot_or_eq_top_of_normal L).resolve_left h.ne')
    · exact h2.ne (h.2 _ h1)

/-! ### The table for cyclic groups -/

theorem unitary_count (n : ℕ) (hn : n ≠ 0) :
    (n.divisors.filter fun d => Nat.Coprime d (n / d)).card = 2 ^ n.primeFactors.card := by
  rw [← Finset.card_powerset]
  have full : ∀ d ∈ n.divisors.filter (fun d => Nat.Coprime d (n / d)),
      ∀ p ∈ d.primeFactors, d.factorization p = n.factorization p := by
    intro d hd p hp
    obtain ⟨hd1, hc⟩ := Finset.mem_filter.mp hd
    have hdn := (Nat.mem_divisors.mp hd1).1
    obtain ⟨hpp, hpd, -⟩ := Nat.mem_primeFactors.mp hp
    have hq : (n / d).factorization p = 0 :=
      Nat.factorization_eq_zero_of_not_dvd fun h =>
        hpp.ne_one (Nat.eq_one_of_dvd_coprimes hc hpd h)
    have h2 := congrArg (fun f => f p) (Nat.factorization_div hdn)
    simp only [Finsupp.coe_tsub, Pi.sub_apply] at h2
    have h3 := (Nat.factorization_le_iff_dvd (ne_zero_of_dvd_ne_zero hn hdn) hn).mpr hdn p
    omega
  refine Finset.card_bij (fun d _ => d.primeFactors) ?_ ?_ ?_
  · intro d hd
    have hdn := (Nat.mem_divisors.mp (Finset.mem_filter.mp hd).1).1
    exact Finset.mem_powerset.mpr (Nat.primeFactors_mono hdn hn)
  · intro d hd e he h
    have d0 : d ≠ 0 := ne_zero_of_dvd_ne_zero hn (Nat.mem_divisors.mp (Finset.mem_filter.mp hd).1).1
    have e0 : e ≠ 0 := ne_zero_of_dvd_ne_zero hn (Nat.mem_divisors.mp (Finset.mem_filter.mp he).1).1
    have expand : ∀ m : ℕ, m ≠ 0 → (∀ p ∈ m.primeFactors, m.factorization p = n.factorization p) →
        m = ∏ p ∈ m.primeFactors, p ^ n.factorization p := by
      intro m m0 hm
      conv_lhs => rw [← Nat.prod_factorization_pow_eq_self m0]
      rw [Finsupp.prod, Nat.support_factorization]
      exact Finset.prod_congr rfl fun p hp => by rw [hm p hp]
    rw [expand d d0 (full d hd), expand e e0 (full e he), h]
  · intro s hs
    rw [Finset.mem_powerset] at hs
    set d := ∏ p ∈ s, p ^ n.factorization p with hd
    set e := ∏ p ∈ n.primeFactors \ s, p ^ n.factorization p with he
    have hde : e * d = n := by
      rw [he, hd, Finset.prod_sdiff hs]
      conv_rhs => rw [← Nat.prod_factorization_pow_eq_self hn]
      rw [Finsupp.prod, Nat.support_factorization]
    have pos : ∀ p ∈ n.primeFactors, p.Prime ∧ n.factorization p ≠ 0 := fun p hp =>
      ⟨Nat.prime_of_mem_primeFactors hp, ((Nat.prime_of_mem_primeFactors hp).factorization_pos_of_dvd hn
        (Nat.dvd_of_mem_primeFactors hp)).ne'⟩
    have hco : Nat.Coprime d e := by
      refine Nat.Coprime.prod_left fun p hp => Nat.Coprime.prod_right fun q hq => ?_
      obtain ⟨hq1, hq2⟩ := Finset.mem_sdiff.mp hq
      exact Nat.coprime_pow_primes _ _ (pos p (hs hp)).1 (pos q hq1).1 fun h => hq2 (h ▸ hp)
    have d0 : d ≠ 0 := Finset.prod_ne_zero_iff.mpr fun p hp =>
      pow_ne_zero _ (pos p (hs hp)).1.ne_zero
    refine ⟨d, Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨⟨e, by rw [← hde, mul_comm]⟩, hn⟩, ?_⟩, ?_⟩
    · have : n / d = e := by
        rw [← hde, Nat.mul_div_cancel _ (Nat.pos_of_ne_zero d0)]
      rw [this]; exact hco
    · ext q
      rw [Nat.mem_primeFactors]
      constructor
      · rintro ⟨hq, hqd, -⟩
        obtain ⟨p, hp, h⟩ := (Prime.dvd_finsetProd_iff hq.prime _).mp hqd
        have := (Nat.prime_dvd_prime_iff_eq hq (pos p (hs hp)).1).mp (hq.dvd_of_dvd_pow h)
        exact this ▸ hp
      · intro hq
        refine ⟨(pos q (hs hq)).1, ?_, d0⟩
        exact (dvd_pow_self q (pos q (hs hq)).2).trans (Finset.dvd_prod_of_mem _ hq)

theorem complements_cyclic (G : Type*) [Group G] [Finite G] [IsCyclic G] :
    (∀ H K : Subgroup G, IsCompl H K ↔
      Nat.card H * Nat.card K = Nat.card G ∧ Nat.Coprime (Nat.card H) (Nat.card K)) ∧
    (∀ H : Subgroup G, (∃ K, IsCompl H K) ↔ Nat.Coprime (Nat.card H) (Nat.card G / Nat.card H)) ∧
    (∀ H K L : Subgroup G, IsCompl H K → IsCompl H L → K = L) ∧
    {H : Subgroup G | ∃ K, IsCompl H K}.ncard = 2 ^ (Nat.card G).primeFactors.card ∧
    (∀ H K : Subgroup G, Nat.card (H ⊓ K : Subgroup G) = Nat.gcd (Nat.card H) (Nat.card K) ∧
      Nat.card (H ⊔ K : Subgroup G) = Nat.lcm (Nat.card H) (Nat.card K)) ∧
    Nat.card (Subgroup G) = (Nat.card G).divisors.card := by
  obtain ⟨θ, hθ⟩ := subgroups_iso_divisors G
  have hn : Nat.card G ≠ 0 := Nat.card_pos.ne'
  have inj : ∀ H K : Subgroup G, Nat.card H = Nat.card K → H = K := by
    intro H K h
    apply θ.injective
    apply DivisorsOf.ext
    rw [hθ, hθ, h]
  have le : ∀ H K : Subgroup G, H ≤ K ↔ Nat.card H ∣ Nat.card K := by
    intro H K
    rw [← θ.le_iff_le, le_iff, hθ, hθ]
  have dv : ∀ H : Subgroup G, Nat.card H ∣ Nat.card G := fun H => H.card_subgroup_dvd_card
  have ex : ∀ d, d ∣ Nat.card G → ∃ H : Subgroup G, Nat.card H = d := by
    intro d hd
    exact ⟨θ.symm ⟨d, hd⟩, by rw [← hθ, θ.apply_symm_apply]⟩
  have gl : ∀ H K : Subgroup G, Nat.card (H ⊓ K : Subgroup G) = Nat.gcd (Nat.card H) (Nat.card K) ∧
      Nat.card (H ⊔ K : Subgroup G) = Nat.lcm (Nat.card H) (Nat.card K) := by
    intro H K
    constructor
    · apply Nat.dvd_antisymm
      · exact Nat.dvd_gcd ((le _ _).mp inf_le_left) ((le _ _).mp inf_le_right)
      · obtain ⟨L, hL⟩ := ex _ ((Nat.gcd_dvd_left _ _).trans (dv H))
        rw [← hL, ← le]
        exact le_inf ((le _ _).mpr (hL ▸ Nat.gcd_dvd_left _ _))
          ((le _ _).mpr (hL ▸ Nat.gcd_dvd_right _ _))
    · apply Nat.dvd_antisymm
      · obtain ⟨L, hL⟩ := ex _ (Nat.lcm_dvd (dv H) (dv K))
        rw [← hL, ← le]
        exact sup_le ((le _ _).mpr (hL ▸ Nat.dvd_lcm_left _ _))
          ((le _ _).mpr (hL ▸ Nat.dvd_lcm_right _ _))
      · exact Nat.lcm_dvd ((le _ _).mp le_sup_left) ((le _ _).mp le_sup_right)
  have compl : ∀ H K : Subgroup G, IsCompl H K ↔
      Nat.card H * Nat.card K = Nat.card G ∧ Nat.Coprime (Nat.card H) (Nat.card K) := by
    intro H K
    have e1 : H ⊓ K = ⊥ ↔ Nat.Coprime (Nat.card H) (Nat.card K) := by
      rw [← Subgroup.card_eq_one, (gl H K).1]
    have e2 : H ⊔ K = ⊤ ↔ Nat.lcm (Nat.card H) (Nat.card K) = Nat.card G := by
      rw [← (gl H K).2]
      constructor
      · intro h; rw [h, Subgroup.card_top]
      · intro h; exact Subgroup.eq_top_of_card_eq _ h
    rw [isCompl_iff, disjoint_iff, codisjoint_iff, e1, e2]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨by rw [← h2, h1.lcm_eq_mul], h1⟩
    · rintro ⟨h1, h2⟩
      exact ⟨h2, by rw [h2.lcm_eq_mul, h1]⟩
  have crit : ∀ H : Subgroup G, (∃ K, IsCompl H K) ↔
      Nat.Coprime (Nat.card H) (Nat.card G / Nat.card H) := by
    intro H
    constructor
    · rintro ⟨K, h⟩
      obtain ⟨h1, h2⟩ := (compl H K).mp h
      rw [← h1, Nat.mul_div_cancel_left _ Nat.card_pos]
      exact h2
    · intro h
      obtain ⟨K, hK⟩ := ex _ (Nat.div_dvd_of_dvd (dv H))
      refine ⟨K, (compl H K).mpr ?_⟩
      rw [hK]
      exact ⟨Nat.mul_div_cancel' (dv H), h⟩
  refine ⟨compl, crit, ?_, ?_, gl, ?_⟩
  · intro H K L h1 h2
    apply inj
    have a := ((compl H K).mp h1).1
    have b := ((compl H L).mp h2).1
    exact Nat.eq_of_mul_eq_mul_left (Nat.card_pos (α := H)) (a.trans b.symm)
  · rw [← unitary_count _ hn, ← Set.ncard_coe_finset]
    refine Set.ncard_congr (fun H _ => Nat.card H) ?_ (fun H K _ _ h => inj H K h) ?_
    · intro H hH
      rw [Finset.coe_filter]
      exact ⟨Nat.mem_divisors.mpr ⟨dv H, hn⟩, (crit H).mp hH⟩
    · intro d hd
      rw [Finset.coe_filter] at hd
      obtain ⟨H, hH⟩ := ex d (Nat.mem_divisors.mp hd.1).1
      exact ⟨H, (crit H).mpr (by rw [hH]; exact hd.2), hH⟩
  · have e : DivisorsOf (Nat.card G) ≃ (Nat.card G).divisors :=
      { toFun := fun d => ⟨d.val, Nat.mem_divisors.mpr ⟨d.dvd, hn⟩⟩
        invFun := fun d => ⟨d.1, Nat.dvd_of_mem_divisors d.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    rw [Nat.card_congr (θ.toEquiv.trans e), Nat.card_eq_fintype_card, Fintype.card_coe]

theorem chain_iff (G : Type*) [Group G] [Finite G] [IsCyclic G] (h1 : 1 < Nat.card G) :
    (∀ H K : Subgroup G, H ≤ K ∨ K ≤ H) ↔ (Nat.card G).primeFactors.card = 1 := by
  obtain ⟨θ, hθ⟩ := subgroups_iso_divisors G
  have hn : Nat.card G ≠ 0 := Nat.card_pos.ne'
  have le : ∀ H K : Subgroup G, H ≤ K ↔ Nat.card H ∣ Nat.card K := by
    intro H K
    rw [← θ.le_iff_le, le_iff, hθ, hθ]
  have ex : ∀ d, d ∣ Nat.card G → ∃ H : Subgroup G, Nat.card H = d := by
    intro d hd
    exact ⟨θ.symm ⟨d, hd⟩, by rw [← hθ, θ.apply_symm_apply]⟩
  constructor
  · intro h
    have le1 : (Nat.card G).primeFactors.card ≤ 1 := by
      refine Finset.card_le_one.mpr fun p hp q hq => ?_
      obtain ⟨hpp, hpd, -⟩ := Nat.mem_primeFactors.mp hp
      obtain ⟨hqp, hqd, -⟩ := Nat.mem_primeFactors.mp hq
      obtain ⟨H, hH⟩ := ex p hpd
      obtain ⟨K, hK⟩ := ex q hqd
      rcases h H K with c | c
      · rw [le, hH, hK] at c
        exact (Nat.prime_dvd_prime_iff_eq hpp hqp).mp c
      · rw [le, hH, hK] at c
        exact ((Nat.prime_dvd_prime_iff_eq hqp hpp).mp c).symm
    have : (Nat.card G).primeFactors.Nonempty := Nat.nonempty_primeFactors.mpr h1
    have := this.card_pos
    omega
  · intro h H K
    obtain ⟨p, hp⟩ := Finset.card_eq_one.mp h
    have hpp : p.Prime := Nat.prime_of_mem_primeFactors (hp ▸ Finset.mem_singleton_self p)
    have hpow : Nat.card G = p ^ (Nat.card G).factorization p := by
      conv_lhs => rw [← Nat.prod_factorization_pow_eq_self hn]
      rw [Finsupp.prod, Nat.support_factorization, hp, Finset.prod_singleton]
    have dH : Nat.card H ∣ p ^ (Nat.card G).factorization p := hpow ▸ H.card_subgroup_dvd_card
    have dK : Nat.card K ∣ p ^ (Nat.card G).factorization p := hpow ▸ K.card_subgroup_dvd_card
    obtain ⟨i, -, hi⟩ := (Nat.dvd_prime_pow hpp).mp dH
    obtain ⟨j, -, hj⟩ := (Nat.dvd_prime_pow hpp).mp dK
    rw [le, le, hi, hj]
    exact (le_total i j).imp (pow_dvd_pow p) (pow_dvd_pow p)

theorem pf_values : (8 : ℕ).primeFactors = {2} ∧ (12 : ℕ).primeFactors = {2, 3} ∧
    (30 : ℕ).primeFactors = {2, 3, 5} ∧ (36 : ℕ).primeFactors = {2, 3} ∧
    (60 : ℕ).primeFactors = {2, 3, 5} := by
  have key : ∀ n : ℕ, n ≠ 0 → ∀ s : Finset ℕ, (∀ p ∈ s, p.Prime ∧ p ∣ n) →
      (∀ p ∈ Finset.range (n + 1), p.Prime → p ∣ n → p ∈ s) → n.primeFactors = s := by
    intro n hn s h1 h2
    ext p
    rw [Nat.mem_primeFactors]
    constructor
    · rintro ⟨hp, hd, -⟩
      exact h2 p (Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.le_of_dvd (Nat.pos_of_ne_zero hn) hd))) hp hd
    · intro h
      exact ⟨(h1 p h).1, (h1 p h).2, hn⟩
  exact ⟨key 8 (by norm_num) _ (by decide) (by decide), key 12 (by norm_num) _ (by decide) (by decide),
    key 30 (by norm_num) _ (by decide) (by decide), key 36 (by norm_num) _ (by decide) (by decide),
    key 60 (by norm_num) _ (by decide) (by decide)⟩

/-- Atom `x.grp.order.mixed-sheet.16.solution`. -/
theorem cyclic_table :
    (∀ (G : Type) [Group G] [Finite G] [IsCyclic G], 1 < Nat.card G →
      Nat.card (Subgroup G) = (Nat.card G).divisors.card ∧
      {M : Subgroup G | IsCoatom M}.ncard = (Nat.card G).primeFactors.card ∧
      ((∀ H K : Subgroup G, H ≤ K ∨ K ≤ H) ↔ (Nat.card G).primeFactors.card = 1) ∧
      ((∃ X : Type, Nonempty (Set X ≃o Subgroup G)) ↔ Squarefree (Nat.card G)) ∧
      {H : Subgroup G | ∃ K, IsCompl H K}.ncard = 2 ^ (Nat.card G).primeFactors.card ∧
      (∀ H : Subgroup G, (∃ K, IsCompl H K) ↔ Nat.Coprime (Nat.card H) (Nat.card G / Nat.card H)) ∧
      (∀ H K L : Subgroup G, IsCompl H K → IsCompl H L → K = L) ∧
      (∀ H K : Subgroup G, Nat.card (H ⊓ K : Subgroup G) = Nat.gcd (Nat.card H) (Nat.card K) ∧
        Nat.card (H ⊔ K : Subgroup G) = Nat.lcm (Nat.card H) (Nat.card K))) ∧
    ((List.map (fun n : ℕ => n.divisors.card) [8, 12, 30, 36, 60] = [4, 6, 8, 9, 12]) ∧
     (List.map (fun n : ℕ => n.primeFactors.card) [8, 12, 30, 36, 60] = [1, 2, 3, 2, 3]) ∧
     (List.map (fun n : ℕ => 2 ^ n.primeFactors.card) [8, 12, 30, 36, 60] = [2, 4, 8, 4, 8]) ∧
     (¬ Squarefree 8 ∧ ¬ Squarefree 12 ∧ Squarefree 30 ∧ ¬ Squarefree 36 ∧ ¬ Squarefree 60)) := by
  constructor
  · intro G _ _ _ h1
    have c := complements_cyclic G
    have b := (boolean_lattice_by_counting.{0, 0} G).1
    refine ⟨c.2.2.2.2.2, cyclic_ncard_coatoms G, chain_iff G h1, ?_, c.2.2.2.1, c.2.1, c.2.2.1,
      c.2.2.2.2.1⟩
    rw [b]
    exact ⟨fun h => h.2, fun h => ⟨inferInstance, h⟩⟩
  · obtain ⟨a, b, c, d, e⟩ := pf_values
    refine ⟨by decide, ?_, ?_, ?_⟩
    · simp [a, b, c, d, e]
    · simp [a, b, c, d, e]
    · have nsq : ∀ n : ℕ, 2 * 2 ∣ n → ¬ Squarefree n := fun n h hs =>
        absurd (Nat.isUnit_iff.mp (hs 2 h)) (by norm_num)
      refine ⟨nsq 8 (by norm_num), nsq 12 (by norm_num), ?_, nsq 36 (by norm_num),
        nsq 60 (by norm_num)⟩
      rw [show (30 : ℕ) = 2 * 3 * 5 by norm_num, Nat.squarefree_mul (by norm_num),
        Nat.squarefree_mul (by norm_num)]
      exact ⟨⟨Nat.prime_two.squarefree, Nat.prime_three.squarefree⟩, Nat.prime_five.squarefree⟩

/-! ### The missing step -/

theorem coset_step {G : Type*} [Group G] (H K : Subgroup G) (g g' : G) :
    (QuotientGroup.mk g : G ⧸ (H ⊓ K)) = QuotientGroup.mk g' ↔
      (QuotientGroup.mk g : G ⧸ H) = QuotientGroup.mk g' ∧
      (QuotientGroup.mk g : G ⧸ K) = QuotientGroup.mk g' := by
  simp only [QuotientGroup.eq, mem_inf]

theorem a4_example : ∃ H C : Subgroup (alternatingGroup (Fin 4)), H.Normal ∧ Nat.card H = 4 ∧
    (∀ x ∈ H, x * x = 1) ∧
    (∃ c : alternatingGroup (Fin 4), c.val = Equiv.swap 0 1 * Equiv.swap 1 2 ∧ C = zpowers c) ∧
    H ⊓ C = ⊥ ∧ H.index = 3 ∧ C.index = 4 ∧ (H ⊓ C).index = 12 := by
  classical
  have closed : ∀ a b : alternatingGroup (Fin 4), a * a = 1 → b * b = 1 → (a * b) * (a * b) = 1 := by
    decide +kernel
  have conj : ∀ a g : alternatingGroup (Fin 4), a * a = 1 → (g * a * g⁻¹) * (g * a * g⁻¹) = 1 := by
    decide +kernel
  have inv : ∀ a : alternatingGroup (Fin 4), a * a = 1 → a⁻¹ * a⁻¹ = 1 := by decide +kernel
  let H : Subgroup (alternatingGroup (Fin 4)) :=
    { carrier := {x | x * x = 1}
      one_mem' := one_mul 1
      mul_mem' := fun ha hb => closed _ _ ha hb
      inv_mem' := fun ha => inv _ ha }
  let c : alternatingGroup (Fin 4) :=
    ⟨Equiv.swap 0 1 * Equiv.swap 1 2, Equiv.Perm.mem_alternatingGroup.mpr (by decide)⟩
  have hA : Nat.card (alternatingGroup (Fin 4)) = 12 := by
    rw [Nat.card_eq_fintype_card]; decide
  have hH : Nat.card H = 4 := by
    change Nat.card {x : alternatingGroup (Fin 4) // x * x = 1} = 4
    rw [Nat.card_eq_fintype_card]; decide +kernel
  have hc3 : orderOf c = 3 := by
    have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
    refine orderOf_eq_prime ?_ ?_
    · apply Subtype.ext
      change (Equiv.swap (0 : Fin 4) 1 * Equiv.swap 1 2) ^ 3 = 1
      decide
    · intro h
      exact absurd (congrArg Subtype.val h) (by decide)
  have hC : Nat.card (zpowers c) = 3 := by rw [Nat.card_zpowers, hc3]
  have hbot : H ⊓ zpowers c = ⊥ := by
    rw [← Subgroup.card_eq_one]
    have a := card_dvd_of_le (inf_le_left : H ⊓ zpowers c ≤ H)
    have b := card_dvd_of_le (inf_le_right : H ⊓ zpowers c ≤ zpowers c)
    rw [hH] at a
    rw [hC] at b
    exact Nat.eq_one_of_dvd_coprimes (by decide : Nat.Coprime 4 3) a b
  refine ⟨H, zpowers c, ⟨fun a ha g => conj a g ha⟩, hH, fun x hx => hx, ⟨c, rfl, rfl⟩, hbot,
    ?_, ?_, ?_⟩
  · have := H.card_mul_index
    rw [hH, hA] at this
    omega
  · have := (zpowers c).card_mul_index
    rw [hC, hA] at this
    omega
  · rw [hbot, index_bot, hA]

theorem s3_example :
    let H : Subgroup (Equiv.Perm (Fin 3)) := zpowers (Equiv.swap 0 1)
    let K : Subgroup (Equiv.Perm (Fin 3)) := zpowers (Equiv.swap 0 2)
    H ⊓ K = ⊥ ∧ H.index = 3 ∧ K.index = 3 ∧ (H ⊓ K).index = 6 := by
  intro H K
  have hA : Nat.card (Equiv.Perm (Fin 3)) = 6 := by
    rw [Nat.card_eq_fintype_card]; rfl
  have mem : ∀ s : Equiv.Perm (Fin 3), s * s = 1 → ∀ x ∈ zpowers s, x = 1 ∨ x = s := by
    intro s hs x hx
    obtain ⟨k, rfl⟩ := mem_zpowers_iff.mp hx
    have h2 : s ^ (2 : ℤ) = 1 := by rw [zpow_two]; exact hs
    rcases Int.even_or_odd' k with ⟨m, rfl | rfl⟩
    · left; rw [zpow_mul, h2, one_zpow]
    · right; rw [zpow_add, zpow_mul, h2, one_zpow, one_mul, zpow_one]
  have card : ∀ i j : Fin 3, i ≠ j → Nat.card (zpowers (Equiv.swap i j)) = 2 := by
    intro i j h
    have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    rw [Nat.card_zpowers]
    refine orderOf_eq_prime ?_ ?_
    · rw [sq, Equiv.swap_mul_self]
    · intro e
      exact h (Equiv.swap_eq_one_iff.mp e)
  have hbot : H ⊓ K = ⊥ := by
    rw [eq_bot_iff]
    rintro x ⟨h1, h2⟩
    rcases mem _ (Equiv.swap_mul_self _ _) x h1 with h | h
    · exact mem_bot.mpr h
    rcases mem _ (Equiv.swap_mul_self _ _) x h2 with h' | h'
    · exact mem_bot.mpr h'
    exact absurd (h.symm.trans h') (by decide)
  refine ⟨hbot, ?_, ?_, by rw [hbot, index_bot, hA]⟩
  · have := H.card_mul_index
    rw [card 0 1 (by decide), hA] at this
    omega
  · have := K.card_mul_index
    rw [card 0 2 (by decide), hA] at this
    omega

/-- Atom `x.grp.order.mixed-sheet.18.solution`. -/
theorem missing_step :
    (∀ (G : Type) [Group G] (H K : Subgroup G),
      (∀ g g' : G, (QuotientGroup.mk g : G ⧸ (H ⊓ K)) = QuotientGroup.mk g' ↔
        (QuotientGroup.mk g : G ⧸ H) = QuotientGroup.mk g' ∧
        (QuotientGroup.mk g : G ⧸ K) = QuotientGroup.mk g') ∧
      (∃ θ : G ⧸ (H ⊓ K) → (G ⧸ H) × (G ⧸ K), Function.Injective θ ∧
        ∀ g : G, θ (QuotientGroup.mk g) = (QuotientGroup.mk g, QuotientGroup.mk g)) ∧
      (H.index ≠ 0 → K.index ≠ 0 → (H ⊓ K).index ≤ H.index * K.index) ∧
      (H.index ≠ 0 → K.index ≠ 0 → Nat.Coprime H.index K.index →
        (H ⊓ K).index = H.index * K.index)) ∧
    (let H : Subgroup (Equiv.Perm (Fin 3)) := zpowers (Equiv.swap 0 1)
     let K : Subgroup (Equiv.Perm (Fin 3)) := zpowers (Equiv.swap 0 2)
     H ⊓ K = ⊥ ∧ H.index = 3 ∧ K.index = 3 ∧ (H ⊓ K).index = 6) ∧
    (∃ H C : Subgroup (alternatingGroup (Fin 4)), H.Normal ∧ Nat.card H = 4 ∧
      (∀ x ∈ H, x * x = 1) ∧
      (∃ c : alternatingGroup (Fin 4), c.val = Equiv.swap 0 1 * Equiv.swap 1 2 ∧ C = zpowers c) ∧
      H ⊓ C = ⊥ ∧ H.index = 3 ∧ C.index = 4 ∧ (H ⊓ C).index = 12) := by
  refine ⟨fun G _ H K => ?_, s3_example, a4_example⟩
  have le : H.index ≠ 0 → K.index ≠ 0 → (H ⊓ K).index ≤ H.index * K.index :=
    fun _ _ => index_inf_le
  refine ⟨coset_step H K, ?_, le, fun h1 h2 hc => ?_⟩
  · let θ : G ⧸ (H ⊓ K) → (G ⧸ H) × (G ⧸ K) := Quotient.lift
      (fun g => ((QuotientGroup.mk g : G ⧸ H), (QuotientGroup.mk g : G ⧸ K)))
      (fun a b h => by
        have := (coset_step H K a b).mp (Quotient.sound h)
        exact Prod.ext this.1 this.2)
    refine ⟨θ, ?_, fun g => rfl⟩
    intro x y h
    induction x using QuotientGroup.induction_on with | _ a =>
    induction y using QuotientGroup.induction_on with | _ b =>
    exact (coset_step H K a b).mpr ⟨congrArg Prod.fst h, congrArg Prod.snd h⟩
  · have hne : (H ⊓ K).index ≠ 0 := index_inf_ne_zero h1 h2
    have d : H.index * K.index ∣ (H ⊓ K).index :=
      hc.mul_dvd_of_dvd_of_dvd (index_dvd_of_le inf_le_left) (index_dvd_of_le inf_le_right)
    exact le_antisymm (le h1 h2) (Nat.le_of_dvd (Nat.pos_of_ne_zero hne) d)

end Arche.Lessons.Sol.L2.B21
