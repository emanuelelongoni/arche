import Mathlib
import Arche.Lessons.Astra.ZooRationalsAndPrueferGroups1.Classification

/-!
Certificates for worked solutions of exercises on the subgroups of `ℚ` and the Prüfer groups.
-/

namespace Arche.Lessons.Sol.L8.B28

open AddSubgroup
open Arche.Lessons.Astra.ZooRationalsAndPrueferGroups1.Invariants
open Arche.Lessons.Astra.ZooRationalsAndPrueferGroups1.Classification
open scoped Classical

/-! ### 07: an ascending chain of cyclic subgroups -/

lemma mem_inv (n : ℕ) (x : ℚ) : x ∈ zmultiples (1 / (n : ℚ)) ↔ ∃ j : ℤ, x = j / n := by
  rw [mem_zmultiples_iff]
  refine exists_congr fun j => ?_
  rw [zsmul_eq_mul, mul_one_div, eq_comm]

lemma chain (d : ℕ → ℕ) (hp : ∀ k, 0 < d k) (hd : ∀ k, d k ∣ d (k + 1))
    (hne : ∀ k, d k ≠ d (k + 1)) (hall : ∀ n, 0 < n → ∃ k, n ∣ d k) :
    (∀ k, IsAddCyclic (zmultiples (1 / (d k : ℚ)))) ∧
    StrictMono (fun k => zmultiples (1 / (d k : ℚ))) ∧
    (⋃ k, (zmultiples (1 / (d k : ℚ)) : Set ℚ)) = Set.univ := by
  have key : ∀ (m n : ℕ) (a : ℤ), 0 < m → 0 < n → m ∣ n →
      (a : ℚ) / m ∈ zmultiples (1 / (n : ℚ)) := by
    intro m n a hm hn h
    obtain ⟨c, rfl⟩ := h
    have hc : 0 < c := Nat.pos_of_mul_pos_left hn
    refine (mem_inv _ _).mpr ⟨a * c, ?_⟩
    push_cast
    field_simp
  refine ⟨fun k => inferInstance, strictMono_nat_of_lt_succ fun k => ?_, ?_⟩
  · refine lt_of_le_of_ne ?_ ?_
    · rw [zmultiples_le]
      simpa using key (d k) (d (k + 1)) 1 (hp k) (hp _) (hd k)
    · intro he
      have h1 : 1 / (d (k + 1) : ℚ) ∈ zmultiples (1 / (d k : ℚ)) := by
        change zmultiples (1 / (d k : ℚ)) = zmultiples (1 / (d (k + 1) : ℚ)) at he
        rw [he]
        exact mem_zmultiples _
      obtain ⟨j, hj⟩ := (mem_inv _ _).mp h1
      have a : (d k : ℚ) ≠ 0 := by exact_mod_cast (hp k).ne'
      have b : (d (k + 1) : ℚ) ≠ 0 := by exact_mod_cast (hp (k + 1)).ne'
      rw [div_eq_div_iff b a, one_mul] at hj
      have h2 : (d k : ℤ) = j * d (k + 1) := by exact_mod_cast hj
      have h3 : d (k + 1) ∣ d k :=
        Int.natCast_dvd_natCast.mp (h2 ▸ dvd_mul_left _ _)
      exact hne k (Nat.dvd_antisymm (hd k) h3)
  · refine Set.eq_univ_of_forall fun x => Set.mem_iUnion.mpr ?_
    obtain ⟨k, hk⟩ := hall x.den x.den_pos
    refine ⟨k, ?_⟩
    have := key x.den (d k) x.num x.den_pos (hp k) hk
    rwa [x.num_div_den] at this

noncomputable def primorialPow (k : ℕ) : ℕ :=
  (∏ i ∈ Finset.range (k + 1), Nat.nth Nat.Prime i) ^ (k + 1)

lemma primorialPow_props :
    (∀ k, 0 < primorialPow k) ∧ (∀ k, primorialPow k ∣ primorialPow (k + 1)) ∧
    (∀ k, primorialPow k < primorialPow (k + 1)) ∧
    (∀ n, 0 < n → ∃ k, n ∣ primorialPow k) := by
  have pr : ∀ i, (Nat.nth Nat.Prime i).Prime := Nat.prime_nth_prime
  set P : ℕ → ℕ := fun k => ∏ i ∈ Finset.range (k + 1), Nat.nth Nat.Prime i with hP
  have pos : ∀ k, 0 < P k := fun k => Finset.prod_pos fun i _ => (pr i).pos
  have succ : ∀ k, P (k + 1) = P k * Nat.nth Nat.Prime (k + 1) := fun k =>
    Finset.prod_range_succ _ _
  have e : ∀ k, primorialPow k = P k ^ (k + 1) := fun k => rfl
  refine ⟨fun k => e k ▸ pow_pos (pos k) _, fun k => ?_, fun k => ?_, fun n hn => ⟨n, ?_⟩⟩
  · rw [e, e, succ, mul_pow]
    exact (pow_dvd_pow _ (by omega)).mul_right _
  · rw [e, e]
    have h1 : P k < P (k + 1) := by
      rw [succ]
      exact lt_mul_of_one_lt_right (pos k) (pr _).one_lt
    have h2 : 1 < P (k + 1) := lt_of_le_of_lt (pos k) h1
    exact lt_of_le_of_lt (Nat.pow_le_pow_left h1.le _) (Nat.pow_lt_pow_right h2 (by omega))
  · rw [e]
    refine (Nat.factorization_le_iff_dvd hn.ne' (pow_pos (pos n) _).ne').mp fun p => ?_
    by_cases hp : p.Prime ∧ p ∣ n
    · obtain ⟨hp, hpn⟩ := hp
      have hdvd : p ∣ P n := by
        have hc : Nat.count Nat.Prime p < n + 1 :=
          lt_of_le_of_lt (Nat.count_le Nat.Prime) (Nat.lt_succ_of_le (Nat.le_of_dvd hn hpn))
        have := Finset.dvd_prod_of_mem (Nat.nth Nat.Prime) (Finset.mem_range.mpr hc)
        rwa [Nat.nth_count hp] at this
      have h1 := (hp.dvd_iff_one_le_factorization (pos n).ne').mp hdvd
      have h2 := Nat.factorization_lt p hn.ne'
      rw [Nat.factorization_pow, smul_apply, smul_eq_mul]
      exact le_trans h2.le (le_trans (Nat.le_succ n) (Nat.le_mul_of_pos_right _ h1))
    · have : n.factorization p = 0 := by
        rcases not_and_or.mp hp with h | h
        · exact Nat.factorization_eq_zero_of_not_prime _ h
        · exact Nat.factorization_eq_zero_of_not_dvd h
      omega

def lcmUpTo (k : ℕ) : ℕ := (Finset.Icc 1 (k + 1)).lcm id

lemma lcm_props :
    (∀ k, 0 < lcmUpTo k) ∧ (∀ k, lcmUpTo k ∣ lcmUpTo (k + 1)) ∧
    (∀ n, 0 < n → ∃ k, n ∣ lcmUpTo k) ∧ lcmUpTo 4 = 60 ∧ lcmUpTo 5 = 60 := by
  have all : ∀ n, 0 < n → ∀ k, n ≤ k + 1 → n ∣ lcmUpTo k := fun n hn k h =>
    Finset.dvd_lcm (f := id) (Finset.mem_Icc.mpr ⟨hn, h⟩)
  refine ⟨fun k => Nat.pos_of_ne_zero fun h => ?_, fun k => ?_,
    fun n hn => ⟨n, all n hn n (by omega)⟩, by decide, by decide⟩
  · obtain ⟨x, hx, h0⟩ := Finset.lcm_eq_zero_iff.mp h
    have := (Finset.mem_Icc.mp hx).1
    simp only [id] at h0
    omega
  · exact Finset.lcm_mono (Finset.Icc_subset_Icc_right (by omega))

lemma lcm_delete : ∃ e : ℕ → ℕ, Set.range e = Set.range lcmUpTo ∧
    (∀ k, 0 < e k) ∧ (∀ k, e k ∣ e (k + 1)) ∧ (∀ k, e k < e (k + 1)) ∧
    (∀ n, 0 < n → ∃ k, n ∣ e k) := by
  obtain ⟨pos, step, all, -, -⟩ := lcm_props
  have mono : ∀ i j, i ≤ j → lcmUpTo i ∣ lcmUpTo j := by
    intro i j h
    induction j, h using Nat.le_induction with
    | base => exact dvd_rfl
    | succ j _ ih => exact ih.trans (step j)
  have inf : (Set.ofPred fun n => n ∈ Set.range lcmUpTo).Infinite := by
    apply Set.infinite_of_not_bddAbove
    rintro ⟨B, hB⟩
    obtain ⟨k, hk⟩ := all (B + 1) (by omega)
    have h1 := Nat.le_of_dvd (pos k) hk
    have h2 : lcmUpTo k ≤ B := hB ⟨k, rfl⟩
    omega
  set e := Nat.nth (fun n => n ∈ Set.range lcmUpTo) with he
  have range : Set.range e = Set.range lcmUpTo := Nat.range_nth_of_infinite inf
  have sm : StrictMono e := Nat.nth_strictMono inf
  have mem : ∀ k, ∃ i, lcmUpTo i = e k := fun k => by
    have : e k ∈ Set.range lcmUpTo := range ▸ Set.mem_range_self k
    exact this
  refine ⟨e, range, fun k => ?_, fun k => ?_, fun k => sm (by omega), fun n hn => ?_⟩
  · obtain ⟨i, hi⟩ := mem k
    exact hi ▸ pos i
  · obtain ⟨i, hi⟩ := mem k
    obtain ⟨j, hj⟩ := mem (k + 1)
    have lt : e k < e (k + 1) := sm (by omega)
    have hij : i ≤ j := by
      by_contra h
      have := Nat.le_of_dvd (pos i) (mono j i (by omega))
      omega
    rw [← hi, ← hj]
    exact mono i j hij
  · obtain ⟨i, hi⟩ := all n hn
    have : lcmUpTo i ∈ Set.range e := range ▸ Set.mem_range_self i
    obtain ⟨k, hk⟩ := this
    exact ⟨k, hk ▸ hi⟩

/-- `x.grp.zoo.rationals-and-pruefer-groups.07.solution` -/
theorem ascending_chain :
    (∀ d : ℕ → ℕ, (∀ k, 0 < d k) → (∀ k, d k ∣ d (k + 1)) → (∀ k, d k ≠ d (k + 1)) →
      (∀ n, 0 < n → ∃ k, n ∣ d k) →
      (∀ k, IsAddCyclic (zmultiples (1 / (d k : ℚ)))) ∧
      StrictMono (fun k => zmultiples (1 / (d k : ℚ))) ∧
      (⋃ k, (zmultiples (1 / (d k : ℚ)) : Set ℚ)) = Set.univ) ∧
    ((∀ k, 0 < primorialPow k) ∧ (∀ k, primorialPow k ∣ primorialPow (k + 1)) ∧
      (∀ k, primorialPow k ≠ primorialPow (k + 1)) ∧
      (∀ n, 0 < n → ∃ k, n ∣ primorialPow k) ∧
      primorialPow ≠ fun k => (k + 1).factorial) ∧
    ((∀ k, 0 < lcmUpTo k) ∧ (∀ k, lcmUpTo k ∣ lcmUpTo (k + 1)) ∧
      (∀ n, 0 < n → ∃ k, n ∣ lcmUpTo k) ∧ lcmUpTo 4 = 60 ∧ lcmUpTo 5 = 60 ∧
      ¬ (∀ k, lcmUpTo k ≠ lcmUpTo (k + 1))) ∧
    (∃ e : ℕ → ℕ, Set.range e = Set.range lcmUpTo ∧
      (∀ k, 0 < e k) ∧ (∀ k, e k ∣ e (k + 1)) ∧ (∀ k, e k ≠ e (k + 1)) ∧
      (∀ n, 0 < n → ∃ k, n ∣ e k)) := by
  obtain ⟨a, b, c, d⟩ := primorialPow_props
  obtain ⟨a', b', c', d', e'⟩ := lcm_props
  obtain ⟨e, h1, h2, h3, h4, h5⟩ := lcm_delete
  refine ⟨chain, ⟨a, b, fun k => (c k).ne, d, fun h => ?_⟩,
    ⟨a', b', c', d', e', fun h => h 4 (d'.trans e'.symm)⟩,
    ⟨e, h1, h2, h3, fun k => (h4 k).ne, h5⟩⟩
  have h0 := congrFun h 0
  simp [primorialPow, Nat.nth_prime_zero_eq_two] at h0

/-! ### 08: the flawed proof that `2S ≠ S` -/

def twice : ℚ →+ ℚ := AddMonoidHom.mulLeft 2

lemma twice_apply (x : ℚ) : twice x = 2 * x := rfl

def inv (n : ℕ) (hn : 0 < n) : AddSubgroup ℚ where
  carrier := {x | ∃ (a : ℤ) (k : ℕ), x = a / (n : ℚ) ^ k}
  zero_mem' := ⟨0, 0, by simp⟩
  neg_mem' := by
    rintro _ ⟨a, k, rfl⟩
    exact ⟨-a, k, by simp [neg_div]⟩
  add_mem' := by
    rintro _ _ ⟨a, k, rfl⟩ ⟨b, l, rfl⟩
    have h : (n : ℚ) ≠ 0 := by exact_mod_cast hn.ne'
    refine ⟨a * n ^ l + b * n ^ k, k + l, ?_⟩
    rw [div_add_div _ _ (pow_ne_zero _ h) (pow_ne_zero _ h), pow_add]
    push_cast
    ring

lemma two_map (S : AddSubgroup ℚ) : S.map twice ≤ S := by
  rintro _ ⟨x, hx, rfl⟩
  rw [twice_apply, two_mul]
  exact S.add_mem hx hx

lemma two_eq_iff (S : AddSubgroup ℚ) : S.map twice = S ↔ ∀ x ∈ S, x / 2 ∈ S := by
  constructor
  · intro h x hx
    rw [← h] at hx
    obtain ⟨y, hy, rfl⟩ := hx
    rwa [twice_apply, mul_div_cancel_left₀ _ two_ne_zero]
  · intro h
    refine le_antisymm (two_map S) fun x hx => ⟨x / 2, h x hx, ?_⟩
    rw [twice_apply]
    ring

lemma two_invariant (S : Groups) : S.val.map twice = S.val ↔ ∀ k, 2 ^ k ∈ D S := by
  rw [two_eq_iff]
  constructor
  · intro h k
    have hz : ¬ 2 ∣ z S := by
      rintro ⟨m, hm⟩
      have h2 := h _ (member S)
      have e : (z S : ℚ) / 2 = m := by rw [hm]; push_cast; ring
      rw [e] at h2
      have zp := positive S
      have := least S (n := m) (by omega) h2
      omega
    have hk : ∀ k : ℕ, (z S : ℚ) / (2 ^ k : ℕ) ∈ S.val := by
      intro k
      induction k with
      | zero => simpa using member S
      | succ k ih =>
        have e : (z S : ℚ) / (2 ^ (k + 1) : ℕ) = (z S : ℚ) / (2 ^ k : ℕ) / 2 := by
          push_cast
          rw [pow_succ]
          ring
        rw [e]
        exact h _ ih
    refine by_z S (by positivity) (Nat.Coprime.pow_right k ?_) (hk k)
    exact (Nat.coprime_comm.mp ((Nat.prime_two.coprime_iff_not_dvd).mpr hz))
  · intro h x hx
    obtain ⟨d, hd, q, he⟩ := ((sets S x).2).mp hx
    have dp := den_pos S hd
    have h2d : 2 * d ∈ D S := by
      have l := lcm S hd (h (d.factorization 2 + 1))
      have e : d.lcm (2 ^ (d.factorization 2 + 1)) = 2 * d := by
        apply Nat.dvd_antisymm
        · refine Nat.lcm_dvd (dvd_mul_left _ _) ?_
          rw [pow_succ']
          exact mul_dvd_mul_left 2 (Nat.ordProj_dvd d 2)
        · have h1 : 2 ^ (d.factorization 2 + 1) * (d / 2 ^ d.factorization 2) = 2 * d := by
            rw [pow_succ', mul_assoc, Nat.ordProj_mul_ordCompl_eq_self]
          rw [← h1]
          refine Nat.Coprime.mul_dvd_of_dvd_of_dvd ?_ (Nat.dvd_lcm_right _ _)
            ((Nat.ordCompl_dvd d 2).trans (Nat.dvd_lcm_left _ _))
          exact Nat.Coprime.pow_left _ (Nat.coprime_ordCompl Nat.prime_two dp.ne')
      rwa [e] at l
    have e : x / 2 = (q : ℚ) * z S / (2 * d : ℕ) := by
      rw [he]
      push_cast
      ring
    rw [e]
    exact all_num S h2d q

/-- `x.grp.zoo.rationals-and-pruefer-groups.08.solution` -/
theorem doubling_argument :
    (∃ S : AddSubgroup ℚ, (∀ x : ℚ, x ∈ S ↔ ∃ (a : ℤ) (k : ℕ), x = a / (2 : ℚ) ^ k) ∧
      S ≠ ⊥ ∧ IsLeast {n : ℕ | 0 < n ∧ (n : ℚ) ∈ S} 1 ∧ (1 / 2 : ℚ) ∈ S ∧
      (1 : ℚ) ∈ S.map twice ∧ (¬ ∃ n : ℕ, (n : ℚ) = 1 / 2) ∧ S.map twice = S) ∧
    (¬ ∀ S : AddSubgroup ℚ, S ≠ ⊥ → S.map twice ≠ S) ∧
    (∀ S : AddSubgroup ℚ, S.map twice ≤ S) ∧
    (∀ S : AddSubgroup ℚ, S ≠ ⊥ → ∃ z : ℕ, IsLeast {n : ℕ | 0 < n ∧ (n : ℚ) ∈ S} z) ∧
    (∀ (S : AddSubgroup ℚ) (z : ℚ), z ∈ S.map twice → z / 2 ∈ S) ∧
    (∀ (S : AddSubgroup ℚ) (z : ℕ), IsLeast {n : ℕ | 0 < n ∧ (n : ℚ) ∈ S} z → Even z →
      (z : ℚ) ∉ S.map twice ∧ S.map twice ≠ S) ∧
    (∀ S : Groups, S.val.map twice = S.val ↔ ∀ k, 2 ^ k ∈ D S) := by
  have half : ∀ (S : AddSubgroup ℚ) (z : ℚ), z ∈ S.map twice → z / 2 ∈ S := by
    rintro S _ ⟨y, hy, rfl⟩
    rwa [twice_apply, mul_div_cancel_left₀ _ two_ne_zero]
  let S := inv 2 (by decide)
  have mem : ∀ x : ℚ, x ∈ S ↔ ∃ (a : ℤ) (k : ℕ), x = a / (2 : ℚ) ^ k := fun x => Iff.rfl
  have h1 : (1 : ℚ) ∈ S := (mem _).mpr ⟨1, 0, by simp⟩
  have hh : (1 / 2 : ℚ) ∈ S := (mem _).mpr ⟨1, 1, by simp⟩
  have ne : S ≠ ⊥ := fun h => by
    rw [h, mem_bot] at h1
    exact one_ne_zero h1
  have eq : S.map twice = S := by
    rw [two_eq_iff]
    rintro _ ⟨a, k, rfl⟩
    refine ⟨a, k + 1, ?_⟩
    rw [pow_succ, div_div]
    norm_num
  refine ⟨⟨S, mem, ne, ⟨⟨one_pos, by simpa using h1⟩, fun n hn => hn.1⟩, hh, ?_, ?_, eq⟩,
    fun h => h S ne eq, two_map, fun T hT => ?_, half, ?_, two_invariant⟩
  · rw [eq]; exact h1
  · rintro ⟨n, hn⟩
    have h : ((2 * n : ℕ) : ℚ) = ((1 : ℕ) : ℚ) := by push_cast; rw [hn]; ring
    have := Nat.cast_injective h
    omega
  · let T' : Groups := ⟨T, hT⟩
    exact ⟨z T', ⟨positive T', member T'⟩, fun n hn => least T' hn.1 hn.2⟩
  · rintro T z hz ⟨m, hm⟩
    have no : (z : ℚ) ∉ T.map twice := by
      intro h
      have h2 := half T _ h
      have e : (z : ℚ) / 2 = m := by rw [hm]; push_cast; ring
      rw [e] at h2
      have zp := hz.1.1
      have := hz.2 ⟨(by omega : 0 < m), h2⟩
      omega
    exact ⟨no, fun h => no (h.symm ▸ hz.1.2)⟩

/-! ### 09: a non-cyclic subgroup with no infinitely divisible prime -/

def NoInfiniteDivision (S : AddSubgroup ℚ) : Prop :=
  ∀ x ∈ S, x ≠ 0 → ∀ p : ℕ, p.Prime → ∃ k : ℕ, 1 ≤ k ∧ x / (p : ℚ) ^ k ∉ S

lemma den_large (x : ℚ) (hx : x ≠ 0) (p : ℕ) (hp : p.Prime) (k n : ℕ)
    (hn : x.num.natAbs + k ≤ n) : p ^ k ∣ (x / (p : ℚ) ^ n).den := by
  set y := x / (p : ℚ) ^ n with hy
  have pp : (p : ℚ) ^ n ≠ 0 := pow_ne_zero _ (by exact_mod_cast hp.pos.ne')
  have e : x = y * (p : ℚ) ^ n := by rw [hy, div_mul_cancel₀ _ pp]
  have e2 : x.num * y.den = y.num * (p : ℤ) ^ n * x.den := by
    have h : (x.num : ℚ) * y.den = y.num * (p : ℚ) ^ n * x.den := by
      rw [← Rat.mul_den_eq_num x, ← Rat.mul_den_eq_num y]
      nth_rewrite 1 [e]
      ring
    exact_mod_cast h
  have dv : p ^ n ∣ x.num.natAbs * y.den := by
    have h : (p : ℤ) ^ n ∣ x.num * y.den := e2 ▸ (dvd_mul_left _ _).mul_right _
    have := Int.natAbs_dvd_natAbs.mpr h
    simpa [Int.natAbs_mul, Int.natAbs_pow] using this
  have a0 : x.num.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr (Rat.num_ne_zero.mpr hx)
  have b0 : y.den ≠ 0 := y.den_nz
  have h1 := (hp.pow_dvd_iff_le_factorization (mul_ne_zero a0 b0)).mp dv
  rw [Nat.factorization_mul a0 b0, add_apply] at h1
  have h2 := Nat.factorization_lt p a0
  exact (hp.pow_dvd_iff_le_factorization b0).mpr (by omega)

lemma den_mem (S : Groups) {x : ℚ} (hx : x ∈ S.val) : x.den ∈ D S :=
  ⟨x.num, x.den_pos, x.reduced, by rwa [x.num_div_den]⟩

lemma property_iff (S : Groups) :
    NoInfiniteDivision S.val ↔ ∀ p : Nat.Primes, heights S p ≠ ⊤ := by
  constructor
  · intro h p top
    have z0 : (z S : ℚ) ≠ 0 := by exact_mod_cast (positive S).ne'
    obtain ⟨k, -, hk⟩ := h _ (member S) z0 p.val p.property
    apply hk
    have hd : p.val ^ k ∈ D S := (height S p k).mp (top ▸ le_top)
    simpa using small S hd
  · intro h x hx x0 p hp
    have : ∃ k, p ^ k ∉ D S := by
      by_contra! all
      apply h ⟨p, hp⟩
      apply top_unique
      rw [← ENat.iSup_natCast]
      exact iSup_le fun k => (height S ⟨p, hp⟩ k).mpr (all k)
    obtain ⟨k, hk⟩ := this
    refine ⟨x.num.natAbs + k + 1, by omega, fun mem => hk ?_⟩
    exact divisor S (den_mem S mem) (den_large x x0 p hp k _ (by omega))

lemma cyclic_primes (g : ℚ) : {p : Nat.Primes | 1 / (p.val : ℚ) ∈ zmultiples g}.Finite := by
  have : {p : Nat.Primes | p.val ∣ g.den}.Finite := by
    refine Set.Finite.of_finite_image ((Finset.range (g.den + 1)).finite_toSet.subset ?_)
      (Subtype.val_injective.injOn)
    rintro _ ⟨p, hp, rfl⟩
    exact Finset.mem_coe.mpr (Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.le_of_dvd g.den_pos hp)))
  refine this.subset fun p hp => ?_
  obtain ⟨k, hk⟩ := mem_zmultiples_iff.mp hp
  have pp := p.property
  have h : (1 / (p.val : ℚ)).den = p.val := by
    rw [one_div, Rat.inv_natCast_den_of_pos pp.pos]
  have h2 : (k • g).den ∣ g.den := by
    have := Rat.mul_den_dvd (k : ℚ) g
    simpa [zsmul_eq_mul] using this
  change p.val ∣ g.den
  rwa [hk, h] at h2

lemma nonzero_property_cyclic (g : ℚ) : NoInfiniteDivision (zmultiples g) := by
  by_cases g0 : g = 0
  · subst g0
    intro x hx x0
    rw [zmultiples_zero_eq_bot, mem_bot] at hx
    exact absurd hx x0
  intro x hx x0 p hp
  refine ⟨x.num.natAbs + g.den + 1, by omega, fun mem => ?_⟩
  have h1 := den_large x x0 p hp g.den (x.num.natAbs + g.den + 1) (by omega)
  obtain ⟨k, hk⟩ := mem_zmultiples_iff.mp mem
  have h2 : (k • g).den ∣ g.den := by
    have := Rat.mul_den_dvd (k : ℚ) g
    simpa [zsmul_eq_mul] using this
  rw [hk] at h2
  have h3 := Nat.le_of_dvd g.den_pos (h1.trans h2)
  have h4 := Nat.lt_pow_self (n := g.den) hp.one_lt
  omega

lemma general_example (r : ℕ) (hr : 0 < r) (M : Seq) (hm : admissible r M)
    (fin : ∀ p, M p ≠ ⊤) (inf : {p | 1 ≤ M p}.Infinite) :
    ¬ IsAddCyclic (model r M) ∧ NoInfiniteDivision (model r M) := by
  obtain ⟨-, hD, hh⟩ := recover hr hm
  refine ⟨fun cyc => ?_, ?_⟩
  · obtain ⟨g, hg⟩ := (AddSubgroup.isAddCyclic_iff_exists_zmultiples_eq _).mp cyc
    have r0 : (r : ℚ) ≠ 0 := by exact_mod_cast hr.ne'
    have cop : {p : Nat.Primes | p.val ∣ r}.Finite := by
      refine Set.Finite.of_finite_image ((Finset.range (r + 1)).finite_toSet.subset ?_)
        (Subtype.val_injective.injOn)
      rintro _ ⟨p, hp, rfl⟩
      exact Finset.mem_coe.mpr (Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.le_of_dvd hr hp)))
    refine inf (((cyclic_primes (g / r)).union cop).subset fun p hp => Or.inl ?_)
    have hd : p.val ∈ allowed M := by
      have := (okPow M p 1).mpr (by simpa using hp)
      rwa [pow_one] at this
    have mem : (r : ℚ) / p.val ∈ model r M := ⟨p.val, hd, 1, by simp⟩
    rw [← hg] at mem
    obtain ⟨k, hk⟩ := mem_zmultiples_iff.mp mem
    refine mem_zmultiples_iff.mpr ⟨k, ?_⟩
    have p0 : (p.val : ℚ) ≠ 0 := by exact_mod_cast p.property.pos.ne'
    rw [zsmul_eq_mul] at hk ⊢
    rw [mul_div_assoc', hk]
    field_simp
  · have := (property_iff (group r hr M)).mpr (by rw [hh]; exact fin)
    exact this

/-- `x.grp.zoo.rationals-and-pruefer-groups.09.solution` -/
theorem squarefree_example :
    (∃ S : AddSubgroup ℚ, (∀ x : ℚ, x ∈ S ↔ Squarefree x.den) ∧ ¬ IsAddCyclic S ∧
      (∀ p : ℕ, p.Prime → 1 / (p : ℚ) ∈ S) ∧ NoInfiniteDivision S) ∧
    (∀ (r : ℕ), 0 < r → ∀ M : Seq, admissible r M → (∀ p, M p ≠ ⊤) → {p | 1 ≤ M p}.Infinite →
      ¬ IsAddCyclic (model r M) ∧ NoInfiniteDivision (model r M)) ∧
    (∀ g : ℚ, NoInfiniteDivision (zmultiples g)) ∧
    (∀ S : Groups, ¬ NoInfiniteDivision S.val ↔ ∃ p : Nat.Primes, heights S p = ⊤) := by
  refine ⟨?_, general_example, nonzero_property_cyclic, fun S => by
    rw [property_iff]; push Not; rfl⟩
  let M : Seq := fun _ => 1
  have hm : admissible 1 M := fun p hp => absurd hp p.property.not_dvd_one
  have inf : {p : Nat.Primes | 1 ≤ M p}.Infinite := by
    have : Infinite Nat.Primes := Nat.Primes.infinite
    have e : {p : Nat.Primes | 1 ≤ M p} = Set.univ := by ext; simp [M]
    rw [e]
    exact Set.infinite_univ
  have sq : ∀ d : ℕ, d ∈ allowed M ↔ Squarefree d := by
    intro d
    constructor
    · rintro ⟨hd, h⟩
      refine (Nat.squarefree_iff_factorization_le_one hd.ne').mpr fun p => ?_
      by_cases hp : p.Prime
      · have := h ⟨p, hp⟩
        change (d.factorization p : ℕ∞) ≤ 1 at this
        exact_mod_cast this
      · rw [Nat.factorization_eq_zero_of_not_prime _ hp]; omega
    · intro h
      have hd : d ≠ 0 := h.ne_zero
      refine ⟨Nat.pos_of_ne_zero hd, fun p => ?_⟩
      change (d.factorization p.val : ℕ∞) ≤ 1
      exact_mod_cast (Nat.squarefree_iff_factorization_le_one hd).mp h p.val
  have mem : ∀ x : ℚ, x ∈ model 1 M ↔ Squarefree x.den := by
    intro x
    constructor
    · intro h
      obtain ⟨-, h1, -⟩ := cancel hm h
      exact (sq _).mp h1
    · intro h
      exact ⟨x.den, (sq _).mpr h, x.num, by simp [x.num_div_den]⟩
  obtain ⟨nc, prop⟩ := general_example 1 one_pos M hm (fun _ => by simp [M]) inf
  refine ⟨model 1 M, mem, nc, fun p hp => (mem _).mpr ?_, prop⟩
  rw [one_div, Rat.inv_natCast_den_of_pos hp.pos]
  exact hp.prime.squarefree

/-! ### 10: `ℚ` and `ℚ × ℚ` -/

lemma relation (x y : ℚ) :
    ((x.den : ℤ) * y.num) • x = (x.num * (y.den : ℤ)) • y := by
  rw [zsmul_eq_mul, zsmul_eq_mul]
  push_cast
  rw [← Rat.mul_den_eq_num x, ← Rat.mul_den_eq_num y]
  ring

lemma no_relation (k l : ℤ) (h : k • ((1, 0) : ℚ × ℚ) = l • ((0, 1) : ℚ × ℚ)) :
    k = 0 ∧ l = 0 := by
  simp [Prod.ext_iff] at h
  exact ⟨h.1, by exact_mod_cast h.2.symm⟩

/-- `x.grp.zoo.rationals-and-pruefer-groups.10.solution` -/
theorem rat_not_prod :
    (¬ Nonempty (ℚ ≃+ ℚ × ℚ)) ∧
    (¬ IsAddCyclic (AddSubgroup.closure ({(1, 0), (0, 1)} : Set (ℚ × ℚ)))) ∧
    (∀ x y : ℚ, ((x.den : ℤ) * y.num) • x = (x.num * (y.den : ℤ)) • y ∧
      ((x.den : ℤ) * y.num = 0 → x.num * (y.den : ℤ) = 0 → x = 0 ∧ y = 0)) ∧
    (∀ k l : ℤ, k • ((1, 0) : ℚ × ℚ) = l • ((0, 1) : ℚ × ℚ) → k = 0 ∧ l = 0) := by
  refine ⟨?_, ?_, fun x y => ⟨relation x y, fun h1 h2 => ?_⟩, no_relation⟩
  · rintro ⟨f⟩
    set x := f.symm (1, 0) with hx
    set y := f.symm (0, 1) with hy
    have h := congrArg f (relation x y)
    rw [map_zsmul, map_zsmul, hx, hy, f.apply_symm_apply, f.apply_symm_apply] at h
    have h1 := (no_relation _ _ h).1
    have y0 : y ≠ 0 := by
      intro e
      have := congrArg f e
      rw [hy, f.apply_symm_apply, map_zero] at this
      simp [Prod.ext_iff] at this
    rw [← hx] at h1
    rcases mul_eq_zero.mp h1 with h2 | h2
    · exact x.den_nz (by exact_mod_cast h2)
    · exact y0 (Rat.num_eq_zero.mp h2)
  · intro cyc
    obtain ⟨g, hg⟩ := (AddSubgroup.isAddCyclic_iff_exists_zmultiples_eq _).mp cyc
    have a : ((1, 0) : ℚ × ℚ) ∈ zmultiples g := by
      rw [hg]; exact AddSubgroup.subset_closure (by simp)
    have b : ((0, 1) : ℚ × ℚ) ∈ zmultiples g := by
      rw [hg]; exact AddSubgroup.subset_closure (by simp)
    obtain ⟨k, hk⟩ := mem_zmultiples_iff.mp a
    obtain ⟨l, hl⟩ := mem_zmultiples_iff.mp b
    have h : l • ((1, 0) : ℚ × ℚ) = k • ((0, 1) : ℚ × ℚ) := by
      rw [← hk, ← hl, smul_smul, smul_smul, mul_comm]
    obtain ⟨-, k0⟩ := no_relation _ _ h
    rw [k0, zero_smul] at hk
    simp [Prod.ext_iff] at hk
  · constructor
    · have : y.num = 0 := (mul_eq_zero.mp h1).resolve_left (by exact_mod_cast x.den_nz)
      exact Rat.num_eq_zero.mp ((mul_eq_zero.mp h2).resolve_right (by exact_mod_cast y.den_nz))
    · exact Rat.num_eq_zero.mp
        ((mul_eq_zero.mp h1).resolve_left (by exact_mod_cast x.den_nz))

/-! ### 11: homomorphisms between subgroups of `ℚ` -/

lemma linear (S T : AddSubgroup ℚ) (f : S →+ T) : ∃ c : ℚ, ∀ x : S, (f x : ℚ) = c * x := by
  by_cases h : ∀ s : S, (s : ℚ) = 0
  · refine ⟨0, fun x => ?_⟩
    have : x = 0 := Subtype.ext (h x)
    simp [this]
  push Not at h
  obtain ⟨s, s0⟩ := h
  refine ⟨(f s : ℚ) / s, fun x => ?_⟩
  set n : ℤ := (x : ℚ).den * (s : ℚ).num with hn
  set n' : ℤ := (x : ℚ).num * (s : ℚ).den with hn'
  have e : n • x = n' • s := by
    apply Subtype.ext
    change n • (x : ℚ) = n' • (s : ℚ)
    exact relation (x : ℚ) (s : ℚ)
  have n0 : n ≠ 0 :=
    mul_ne_zero (by exact_mod_cast (x : ℚ).den_nz) (Rat.num_ne_zero.mpr s0)
  have h1 := congrArg (fun t => ((f t : T) : ℚ)) e
  have h2 := congrArg (fun t : S => (t : ℚ)) e
  simp only [map_zsmul, AddSubgroupClass.coe_zsmul, zsmul_eq_mul] at h1 h2
  have nq : (n : ℚ) ≠ 0 := by exact_mod_cast n0
  apply mul_left_cancel₀ nq
  rw [h1]
  field_simp
  linear_combination -(f s : ℚ) * h2

/-- `x.grp.zoo.rationals-and-pruefer-groups.11.solution` -/
theorem homs_are_scalings :
    (∀ (S T : AddSubgroup ℚ) (f : S →+ T), ∃ c : ℚ, ∀ x : S, (f x : ℚ) = c * x) ∧
    (∀ f : ℚ →+ ℤ, f = 0) ∧
    (∃ A B : AddSubgroup ℚ,
      (∀ x : ℚ, x ∈ A ↔ ∃ (a : ℤ) (k : ℕ), x = a / (2 : ℚ) ^ k) ∧
      (∀ x : ℚ, x ∈ B ↔ ∃ (a : ℤ) (k : ℕ), x = a / (3 : ℚ) ^ k) ∧
      ¬ Nonempty (A ≃+ B)) := by
  refine ⟨linear, fun f => ?_, inv 2 (by decide), inv 3 (by decide), fun x => Iff.rfl,
    fun x => Iff.rfl, ?_⟩
  · let g : (⊤ : AddSubgroup ℚ) →+ (Int.castAddHom ℚ).range :=
      ((Int.castAddHom ℚ).rangeRestrict.comp f).comp (⊤ : AddSubgroup ℚ).subtype
    obtain ⟨c, hc⟩ := linear _ _ g
    have h : ∀ x : ℚ, (f x : ℚ) = c * x := fun x => hc ⟨x, trivial⟩
    have c0 : c = 0 := by
      by_contra ne
      have e := h (1 / (2 * c))
      have e2 : c * (1 / (2 * c)) = 1 / 2 := by field_simp
      rw [e2] at e
      have : ((2 * f (1 / (2 * c)) : ℤ) : ℚ) = ((1 : ℤ) : ℚ) := by
        push_cast
        rw [e]
        ring
      have := Int.cast_injective this
      omega
    ext x
    have := h x
    rw [c0, zero_mul] at this
    simpa using this
  · rintro ⟨f⟩
    obtain ⟨c, hc⟩ := linear _ _ f.toAddMonoidHom
    have mem : ∀ k : ℕ, (1 / (2 : ℚ) ^ k) ∈ inv 2 (by decide) := fun k => ⟨1, k, by simp⟩
    let x : ℕ → inv 2 (by decide) := fun k => ⟨_, mem k⟩
    have h : ∀ k, (f (x k) : ℚ) = c * (1 / (2 : ℚ) ^ k) := fun k => hc (x k)
    obtain ⟨a, j, ha⟩ := (f (x 0)).2
    have ca : c = a / (3 : ℚ) ^ j := by
      have := h 0
      simp at this
      rw [← this]
      simpa using ha
    have a0 : a ≠ 0 := by
      intro e
      have c0 : c = 0 := by rw [ca, e]; simp
      have : f (x 0) = 0 := by
        apply Subtype.ext
        rw [h, c0]; simp
      have := f.injective (this.trans (map_zero f).symm)
      have := congrArg (fun t : inv 2 (by decide) => (t : ℚ)) this
      simp [x] at this
    have dv : (2 : ℤ) ^ a.natAbs ∣ a := by
      set k := a.natAbs
      obtain ⟨b, i, hb⟩ := (f (x k)).2
      rw [h, ca] at hb
      have e : a * 3 ^ i = b * (3 ^ j * 2 ^ k) := by
        have : (a : ℚ) * 3 ^ i = b * (3 ^ j * 2 ^ k) := by
          push_cast at hb
          field_simp at hb
          linear_combination hb
        exact_mod_cast this
      have d : (2 : ℤ) ^ k ∣ a * 3 ^ i := e ▸ (dvd_mul_left _ _).mul_left _
      have cop : IsCoprime ((2 : ℤ) ^ k) (3 ^ i) :=
        IsCoprime.pow (by rw [Int.isCoprime_iff_gcd_eq_one]; rfl)
      exact cop.dvd_of_dvd_mul_right d
    have h1 := Int.natAbs_dvd_natAbs.mpr dv
    rw [Int.natAbs_pow] at h1
    have h2 := Nat.le_of_dvd (Int.natAbs_pos.mpr a0) h1
    have h3 := Nat.lt_two_pow_self (n := a.natAbs)
    change 2 ^ a.natAbs ≤ a.natAbs at h2
    omega

/-! ### 12: ordering the lines of a proof -/

/-- `x.grp.zoo.rationals-and-pruefer-groups.12.solution` -/
theorem ordered_lines :
    (∀ S : Groups, ∀ b ∈ D S,
      (∃ a : ℤ, a.natAbs.Coprime b ∧ (a : ℚ) / b ∈ S.val) ∧
      (∀ a : ℤ, a.natAbs.Coprime b → (a : ℚ) / b ∈ S.val →
        ∃ u v : ℤ, u * a + v * b = 1 ∧
          (z S : ℚ) / b = (u * z S : ℤ) * ((a : ℚ) / b) + (v * z S : ℤ) ∧
          ((u * z S : ℤ) : ℚ) * ((a : ℚ) / b) ∈ S.val ∧ ((v * z S : ℤ) : ℚ) ∈ S.val ∧
          (z S : ℚ) / b ∈ S.val)) ∧
    (∀ S : Groups, ∀ n : ℤ, (n : ℚ) ∈ S.val ↔ (z S : ℤ) ∣ n) ∧
    (∃ S : Groups, (∀ x : ℚ, x ∈ S.val ↔ x ∈ zmultiples (2 / 3 : ℚ)) ∧ z S = 2 ∧ 3 ∈ D S ∧
      (4 / 3 : ℚ) ∈ S.val ∧ (1 : ℤ) * 4 + (-1) * 3 = 1 ∧ ((-1 : ℤ) : ℚ) ∉ S.val ∧
      (1 / 3 : ℚ) ∉ S.val ∧
      (2 / 3 : ℚ) = 2 * (4 / 3) - 2 ∧ 2 * (4 / 3 : ℚ) ∈ S.val ∧ (2 : ℚ) ∈ S.val ∧
      (3 : ℚ) ∉ S.val ∧ (1 / 2 : ℚ) ∉ S.val) := by
  refine ⟨fun S b hb => ?_, fun S => integers S, ?_⟩
  · have bp := den_pos S hb
    refine ⟨?_, fun a ha mem => ?_⟩
    · obtain ⟨a, -, hc, hm⟩ := hb
      exact ⟨a, hc, hm⟩
    have bez := Int.gcd_eq_gcd_ab a (b : ℤ)
    rw [Int.gcd_eq_natAbs, Int.natAbs_natCast, ha.gcd_eq_one] at bez
    set u := a.gcdA b
    set v := a.gcdB b
    have e1 : u * a + v * b = 1 := by
      rw [mul_comm u, mul_comm v]; exact_mod_cast bez.symm
    have e2 : (z S : ℚ) / b = (u * z S : ℤ) * ((a : ℚ) / b) + (v * z S : ℤ) := by
      have b0 : (b : ℚ) ≠ 0 := by exact_mod_cast bp.ne'
      have q : (u : ℚ) * a + v * b = 1 := by exact_mod_cast e1
      push_cast
      field_simp
      linear_combination -(z S : ℚ) * q
    have m1 : ((u * z S : ℤ) : ℚ) * ((a : ℚ) / b) ∈ S.val := by
      rw [← zsmul_eq_mul]
      exact S.val.zsmul_mem mem _
    have m2 : ((v * z S : ℤ) : ℚ) ∈ S.val := (integers S _).mpr (dvd_mul_left _ _)
    exact ⟨u, v, e1, e2, m1, m2, e2 ▸ S.val.add_mem m1 m2⟩
  · have ne : zmultiples (2 / 3 : ℚ) ≠ ⊥ := by
      intro h
      have e : (2 / 3 : ℚ) ∈ zmultiples (2 / 3) := mem_zmultiples _
      rw [h, mem_bot] at e
      norm_num at e
    let S : Groups := ⟨_, ne⟩
    have mem : ∀ x : ℚ, x ∈ S.val ↔ ∃ k : ℤ, k • (2 / 3 : ℚ) = x := fun x => mem_zmultiples_iff
    have m2 : (2 : ℚ) ∈ S.val := (mem _).mpr ⟨3, by norm_num⟩
    have m43 : (4 / 3 : ℚ) ∈ S.val := (mem _).mpr ⟨2, by norm_num⟩
    have m83 : 2 * (4 / 3 : ℚ) ∈ S.val := (mem _).mpr ⟨4, by norm_num⟩
    have m23 : (2 / 3 : ℚ) ∈ S.val := mem_zmultiples _
    have no : ∀ x : ℚ, (∀ k : ℤ, (k : ℚ) * (2 / 3) = x → False) → x ∉ S.val := by
      intro x h hx
      obtain ⟨k, hk⟩ := (mem x).mp hx
      rw [zsmul_eq_mul] at hk
      exact h k hk
    have m1 : (1 : ℚ) ∉ S.val := no _ fun k hk => by
      have : ((k * 2 : ℤ) : ℚ) = ((3 : ℤ) : ℚ) := by push_cast; linarith
      have := Int.cast_injective this
      omega
    have hz : z S = 2 := by
      have le := least S (n := 2) (by decide) (by simpa using m2)
      have pos := positive S
      have : z S ≠ 1 := by
        intro h
        have := member S
        rw [h, Nat.cast_one] at this
        exact m1 this
      omega
    have h3 : 3 ∈ D S := ⟨2, by decide, by decide, by simpa using m23⟩
    refine ⟨S, fun x => Iff.rfl, hz, h3, m43, by norm_num, ?_, ?_, by norm_num, m83, m2, ?_, ?_⟩
    · intro h
      apply m1
      simpa using S.val.neg_mem h
    · refine no _ fun k hk => ?_
      have : ((k * 2 : ℤ) : ℚ) = ((1 : ℤ) : ℚ) := by push_cast; linarith
      have := Int.cast_injective this
      omega
    · intro h
      have := (integers S 3).mp (by simpa using h)
      rw [hz] at this
      omega
    · refine no _ fun k hk => ?_
      have : ((k * 4 : ℤ) : ℚ) = ((3 : ℤ) : ℚ) := by push_cast; linarith
      have := Int.cast_injective this
      omega

/-! ### 13: rationals with bounded denominators -/

lemma reduced_den (n : ℤ) (l : ℕ) (hl : 0 < l) :
    ((n : ℚ) / l).num = n / (Int.gcd n l : ℤ) ∧ ((n : ℚ) / l).den = l / Int.gcd n l ∧
      ((n : ℚ) / l).den ∣ l := by
  have g0 : 0 < Int.gcd n l := Int.gcd_pos_of_ne_zero_right _ (by exact_mod_cast hl.ne')
  have h1 : (Int.gcd n l : ℤ) ∣ n := Int.gcd_dvd_left _ _
  have h2 : Int.gcd n l ∣ l := by
    have := Int.gcd_dvd_right n (l : ℤ)
    exact_mod_cast this
  have cop : (n / (Int.gcd n l : ℤ)).natAbs.Coprime (l / Int.gcd n l) := by
    have := Int.gcd_ediv_gcd_ediv_gcd (i := n) (j := (l : ℤ)) g0
    rw [Int.gcd_eq_natAbs, ← Int.natCast_div, Int.natAbs_natCast] at this
    exact this
  have pos : 0 < l / Int.gcd n l := Nat.div_pos (Nat.le_of_dvd hl h2) g0
  have e : (n : ℚ) / l = ((n / (Int.gcd n l : ℤ) : ℤ) : ℚ) / ((l / Int.gcd n l : ℕ) : ℚ) := by
    have gq : ((Int.gcd n l : ℕ) : ℚ) ≠ 0 := by exact_mod_cast g0.ne'
    rw [Int.cast_div h1 (by exact_mod_cast g0.ne'), Nat.cast_div h2 gq, Int.cast_natCast,
      div_div_div_cancel_right₀ gq]
  have d := denom (a := n / (Int.gcd n l : ℤ)) pos cop
  have m := Rat.num_div_eq_of_coprime (a := n / (Int.gcd n l : ℤ))
    (b := ((l / Int.gcd n l : ℕ) : ℤ)) (by exact_mod_cast pos) (by rw [Int.natAbs_natCast]; exact cop)
  rw [Int.cast_natCast] at m
  rw [← e] at d m
  exact ⟨m, d, d ▸ Nat.div_dvd_of_dvd h2⟩

/-- `x.grp.zoo.rationals-and-pruefer-groups.13.solution` -/
theorem bounded_denominators :
    (∀ (n : ℤ) (l : ℕ), 0 < l →
      ((n : ℚ) / l).num = n / (Int.gcd n l : ℤ) ∧ ((n : ℚ) / l).den = l / Int.gcd n l ∧
        ((n : ℚ) / l).den ∣ l) ∧
    (∀ M : ℕ → ℕ, ∃ R : AddSubgroup ℚ,
      ∀ x : ℚ, x ∈ R ↔ ∀ p : ℕ, p.Prime → x.den.factorization p ≤ M p) ∧
    ((1 / 6 : ℚ) + 1 / 10 = 8 / 30 ∧ (8 / 30 : ℚ) = 4 / 15 ∧ (4 / 15 : ℚ).den = 15) := by
  refine ⟨reduced_den, fun M => ?_, by norm_num, by norm_num, by norm_num⟩
  refine ⟨{ carrier := {x | ∀ p : ℕ, p.Prime → x.den.factorization p ≤ M p},
            zero_mem' := fun p _ => by simp,
            neg_mem' := fun {x} h p hp => by simpa using h p hp,
            add_mem' := fun {x y} hx hy p hp => ?_ }, fun x => Iff.rfl⟩
  set l := x.den.lcm y.den with hl
  have lp : 0 < l := Nat.lcm_pos x.den_pos y.den_pos
  set n : ℤ := x.num * (l / x.den : ℕ) + y.num * (l / y.den : ℕ) with hn
  have part : ∀ w : ℚ, w.den ∣ l → w = ((w.num * (l / w.den : ℕ) : ℤ) : ℚ) / l := by
    intro w h
    have l0 : (l : ℚ) ≠ 0 := by exact_mod_cast lp.ne'
    have d0 : (w.den : ℚ) ≠ 0 := by exact_mod_cast w.den_nz
    rw [eq_div_iff l0, Int.cast_mul, Int.cast_natCast, Nat.cast_div h d0,
      ← Rat.mul_den_eq_num w]
    field_simp
  have sum : x + y = (n : ℚ) / l := by
    conv_lhs => rw [part x (Nat.dvd_lcm_left _ _), part y (Nat.dvd_lcm_right _ _)]
    rw [hn, ← add_div]
    push_cast
    rfl
  have dv : (x + y).den ∣ l := sum ▸ (reduced_den n l lp).2.2
  have h := (Nat.factorization_le_iff_dvd (x + y).den_nz lp.ne').mpr dv p
  refine h.trans ?_
  rw [hl, Nat.factorization_lcm x.den_nz y.den_nz, Finsupp.sup_apply]
  exact sup_le (hx p hp) (hy p hp)

/-! ### 14: the primary parts of `7/60` in `ℚ/ℤ` -/

abbrev C := AddCircle (1 : ℚ)

def Pruefer (p : ℕ) : Set C := {x | ∃ n : ℕ, p ^ n • x = 0}

lemma circle_eq (a b : ℚ) (n : ℤ) (h : a - b = n) : (a : C) = (b : C) := by
  rw [QuotientAddGroup.eq_iff_sub_mem, mem_zmultiples_iff]
  exact ⟨n, by simp [h]⟩

lemma vanish (z : C) (a b : ℕ) (h : a.Coprime b) (ha : a • z = 0) (hb : b • z = 0) : z = 0 := by
  have h1 := addOrderOf_dvd_of_nsmul_eq_zero ha
  have h2 := addOrderOf_dvd_of_nsmul_eq_zero hb
  have := Nat.dvd_gcd h1 h2
  rw [h.gcd_eq_one, Nat.dvd_one] at this
  exact AddMonoid.addOrderOf_eq_one_iff.mp this

lemma separate (u v w : C) (p q r : ℕ) (hu : u ∈ Pruefer p) (hv : v ∈ Pruefer q)
    (hw : w ∈ Pruefer r) (hq : p.Coprime q) (hr : p.Coprime r) (h : u + v + w = 0) : u = 0 := by
  obtain ⟨i, hi⟩ := hu
  obtain ⟨j, hj⟩ := hv
  obtain ⟨k, hk⟩ := hw
  refine vanish u (p ^ i) (q ^ j * r ^ k)
    (Nat.Coprime.mul_right (hq.pow i j) (hr.pow i k)) hi ?_
  have e : u = -(v + w) := eq_neg_of_add_eq_zero_left (by rw [← add_assoc]; exact h)
  rw [e, smul_neg, smul_add, mul_smul, mul_smul (q ^ j), smul_comm (q ^ j) (r ^ k) v,
    hj, hk]
  simp

/-- `x.grp.zoo.rationals-and-pruefer-groups.14.solution` -/
theorem seven_sixtieths :
    ((1 / 4 : ℚ) : C) ∈ Pruefer 2 ∧ ((2 / 3 : ℚ) : C) ∈ Pruefer 3 ∧
    ((1 / 5 : ℚ) : C) ∈ Pruefer 5 ∧
    ((7 / 60 : ℚ) : C) = ((1 / 4 : ℚ) : C) + ((2 / 3 : ℚ) : C) + ((1 / 5 : ℚ) : C) ∧
    (∀ x2 x3 x5 : C, x2 ∈ Pruefer 2 → x3 ∈ Pruefer 3 → x5 ∈ Pruefer 5 →
      ((7 / 60 : ℚ) : C) = x2 + x3 + x5 →
      x2 = ((1 / 4 : ℚ) : C) ∧ x3 = ((2 / 3 : ℚ) : C) ∧ x5 = ((1 / 5 : ℚ) : C)) ∧
    (∃! t : C × C × C, t.1 ∈ Pruefer 2 ∧ t.2.1 ∈ Pruefer 3 ∧ t.2.2 ∈ Pruefer 5 ∧
      ((7 / 60 : ℚ) : C) = t.1 + t.2.1 + t.2.2) ∧
    (addOrderOf ((7 / 60 : ℚ) : C) = 60 ∧
      (16 : ℕ) • ((7 / 60 : ℚ) : C) = ((13 / 15 : ℚ) : C) ∧
      -((15 : ℕ) • ((7 / 60 : ℚ) : C)) = ((1 / 4 : ℚ) : C) ∧
      (6 : ℕ) • ((13 / 15 : ℚ) : C) = ((1 / 5 : ℚ) : C) ∧
      -((5 : ℕ) • ((13 / 15 : ℚ) : C)) = ((2 / 3 : ℚ) : C)) := by
  have comp : addOrderOf ((7 / 60 : ℚ) : C) = 60 ∧
      (16 : ℕ) • ((7 / 60 : ℚ) : C) = ((13 / 15 : ℚ) : C) ∧
      -((15 : ℕ) • ((7 / 60 : ℚ) : C)) = ((1 / 4 : ℚ) : C) ∧
      (6 : ℕ) • ((13 / 15 : ℚ) : C) = ((1 / 5 : ℚ) : C) ∧
      -((5 : ℕ) • ((13 / 15 : ℚ) : C)) = ((2 / 3 : ℚ) : C) := by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · have := AddCircle.addOrderOf_div_of_gcd_eq_one (p := (1 : ℚ)) (m := 7) (n := 60)
        (by decide) (by decide)
      simpa using this
    · rw [← AddCircle.coe_nsmul]
      exact circle_eq _ _ 1 (by rw [nsmul_eq_mul]; norm_num)
    · rw [← AddCircle.coe_nsmul, ← AddCircle.coe_neg]
      exact circle_eq _ _ (-2) (by rw [nsmul_eq_mul]; norm_num)
    · rw [← AddCircle.coe_nsmul]
      exact circle_eq _ _ 5 (by rw [nsmul_eq_mul]; norm_num)
    · rw [← AddCircle.coe_nsmul, ← AddCircle.coe_neg]
      exact circle_eq _ _ (-5) (by rw [nsmul_eq_mul]; norm_num)
  have kill : ∀ (q : ℚ) (m : ℕ) (k : ℤ), (m : ℚ) * q = k → m • (q : C) = 0 := by
    intro q m k h
    rw [← AddCircle.coe_nsmul, ← AddCircle.coe_zero (p := (1 : ℚ))]
    exact circle_eq _ _ k (by rw [sub_zero, nsmul_eq_mul, h])
  have m2 : ((1 / 4 : ℚ) : C) ∈ Pruefer 2 := ⟨2, kill _ _ 1 (by norm_num)⟩
  have m3 : ((2 / 3 : ℚ) : C) ∈ Pruefer 3 := ⟨1, kill _ _ 2 (by norm_num)⟩
  have m5 : ((1 / 5 : ℚ) : C) ∈ Pruefer 5 := ⟨1, kill _ _ 1 (by norm_num)⟩
  have sum : ((7 / 60 : ℚ) : C)
      = ((1 / 4 : ℚ) : C) + ((2 / 3 : ℚ) : C) + ((1 / 5 : ℚ) : C) := by
    rw [← AddCircle.coe_add, ← AddCircle.coe_add]
    exact circle_eq _ _ (-1) (by norm_num)
  have sub : ∀ (p : ℕ) (a b : C), a ∈ Pruefer p → b ∈ Pruefer p → a - b ∈ Pruefer p := by
    rintro p a b ⟨i, hi⟩ ⟨j, hj⟩
    refine ⟨i + j, ?_⟩
    rw [smul_sub, pow_add]
    conv_lhs => arg 1; rw [mul_comm, mul_smul, hi, smul_zero]
    rw [mul_smul, hj, smul_zero, sub_zero]
  have uniq : ∀ x2 x3 x5 : C, x2 ∈ Pruefer 2 → x3 ∈ Pruefer 3 → x5 ∈ Pruefer 5 →
      ((7 / 60 : ℚ) : C) = x2 + x3 + x5 →
      x2 = ((1 / 4 : ℚ) : C) ∧ x3 = ((2 / 3 : ℚ) : C) ∧ x5 = ((1 / 5 : ℚ) : C) := by
    intro x2 x3 x5 h2 h3 h5 h
    have e : (x2 - ((1 / 4 : ℚ) : C)) + (x3 - ((2 / 3 : ℚ) : C)) + (x5 - ((1 / 5 : ℚ) : C))
        = 0 := by
      rw [sum] at h
      have : (x2 - ((1 / 4 : ℚ) : C)) + (x3 - ((2 / 3 : ℚ) : C)) + (x5 - ((1 / 5 : ℚ) : C))
          = (x2 + x3 + x5) -
            (((1 / 4 : ℚ) : C) + ((2 / 3 : ℚ) : C) + ((1 / 5 : ℚ) : C)) := by abel
      rw [this, ← h, sub_self]
    have d2 := sub 2 _ _ h2 m2
    have d3 := sub 3 _ _ h3 m3
    have d5 := sub 5 _ _ h5 m5
    refine ⟨sub_eq_zero.mp ?_, sub_eq_zero.mp ?_, sub_eq_zero.mp ?_⟩
    · exact separate _ _ _ 2 3 5 d2 d3 d5 (by norm_num) (by norm_num) e
    · exact separate _ _ _ 3 2 5 d3 d2 d5 (by norm_num) (by norm_num)
        (by rw [← e]; abel)
    · exact separate _ _ _ 5 2 3 d5 d2 d3 (by norm_num) (by norm_num)
        (by rw [← e]; abel)
  refine ⟨m2, m3, m5, sum, uniq,
    ⟨(((1 / 4 : ℚ) : C), ((2 / 3 : ℚ) : C), ((1 / 5 : ℚ) : C)), ⟨m2, m3, m5, sum⟩, ?_⟩, comp⟩
  rintro ⟨a, b, c⟩ ⟨ha, hb, hc, h⟩
  obtain ⟨r1, r2, r3⟩ := uniq a b c ha hb hc h
  rw [r1, r2, r3]

end Arche.Lessons.Sol.L8.B28
