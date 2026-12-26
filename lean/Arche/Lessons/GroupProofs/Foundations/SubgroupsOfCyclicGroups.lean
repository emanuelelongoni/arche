import Arche.Lessons.GroupProofs.Foundations.IntegerLattice
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.Tactic

/-!
# Roots of the identity among powers, and the subgroups of a cyclic group

Two proofs count the solutions of `x ^ m = 1` among the powers of one element. Three proofs then
describe the subgroups of a cyclic group: by the least positive exponent, by pulling back to the
integers, and by trapping a subgroup of order `d` in the solutions of `x ^ d = 1`.
-/

namespace Arche.Lessons.GroupProofs.Foundations.SubgroupsOfCyclicGroups

open Subgroup Arche.Lessons.GroupProofs.Foundations.IntegerLattice

variable {G : Type*} [Group G]

/-! ### Solutions of `x ^ m = 1` among the powers of `g` -/

/-- The powers `x` of `g` with `x ^ m = 1`. -/
def solutions (g : G) (m : ℤ) : Set G := {x | x ∈ zpowers g ∧ x ^ m = 1}

/-- The whole statement on the solutions of `x ^ m = 1` among the `n` powers of `g`, where
`d = gcd(m, n)`. -/
def RootsAmongPowers (g : G) (n : ℕ) (m : ℤ) (d : ℕ) : Prop :=
  Nat.card (zpowers g) = n ∧
  (solutions g m).ncard = d ∧
  solutions g m = {x | ∃ i < d, x = g ^ (i * (n / d))} ∧
  solutions g m = zpowers (g ^ (n / d)) ∧
  orderOf (g ^ (n / d)) = d ∧
  solutions g m = solutions g d ∧
  (d = 1 → solutions g m = {1}) ∧
  (0 < m → m ∣ n → ((solutions g m).ncard : ℤ) = m) ∧
  (m = 0 → d = n ∧ solutions g m = zpowers g)

/-- Every power of an element of finite order `n` is `g ^ j` for some `0 ≤ j < n`. -/
theorem exists_lt_pow {g : G} {n : ℕ} (hn : 0 < n) (ho : orderOf g = n) {x : G}
    (hx : x ∈ zpowers g) : ∃ j < n, x = g ^ j := by
  obtain ⟨k, rfl⟩ := mem_zpowers_iff.mp hx
  have h0 : 0 ≤ k % n := Int.emod_nonneg _ (by omega)
  have h1 : k % n < n := Int.emod_lt_of_pos _ (by omega)
  refine ⟨(k % n).toNat, by omega, ?_⟩
  rw [← zpow_natCast, Int.toNat_of_nonneg h0, ← ho, zpow_mod_orderOf]

/-- For a divisor `d` of `n`, the element `g ^ (n / d)` has order `d`. -/
theorem order_div {g : G} {n d : ℕ} (hn : 0 < n) (ho : orderOf g = n) (hd : d ∣ n) :
    orderOf (g ^ (n / d)) = d := by
  have hd0 : 0 < d := Nat.pos_of_dvd_of_pos hd hn
  have hq : n / d ≠ 0 := (Nat.div_pos (Nat.le_of_dvd hn hd) hd0).ne'
  rw [orderOf_pow_of_dvd hq (by rw [ho]; exact Nat.div_dvd_of_dvd hd), ho, Nat.div_div_self hd hn.ne']

/-- The powers of an element `h` of order `d` are `h ^ i` with `0 ≤ i < d`. -/
theorem list_of_powers {g : G} {n d : ℕ} (hn : 0 < n) (ho : orderOf g = n) (hd : d ∣ n) :
    (zpowers (g ^ (n / d)) : Set G) = {x | ∃ i < d, x = g ^ (i * (n / d))} := by
  ext x
  constructor
  · intro hx
    obtain ⟨i, hi, rfl⟩ := exists_lt_pow (Nat.pos_of_dvd_of_pos hd hn) (order_div hn ho hd) hx
    exact ⟨i, hi, by rw [← pow_mul, mul_comm]⟩
  · rintro ⟨i, -, rfl⟩
    rw [mul_comm, pow_mul]
    exact pow_mem (mem_zpowers _) i

/-- What remains once the solutions of both equations are known to be the powers of
`g ^ (n / d)`: the counts and the special cases. -/
theorem rootsAmongPowers_of_eq {g : G} {n d : ℕ} {m : ℤ} (hn : 0 < n) (ho : orderOf g = n)
    (hd : Int.gcd m n = d) (h : solutions g m = zpowers (g ^ (n / d)))
    (h' : solutions g m = solutions g d) : RootsAmongPowers g n m d := by
  have hdn : d ∣ n := by
    rw [← hd]; exact_mod_cast Int.gcd_dvd_right m n
  have hord := order_div hn ho hdn
  have hcard : (solutions g m).ncard = d := by
    rw [h, ← Nat.card_coe_set_eq]
    exact (Nat.card_zpowers _).trans hord
  refine ⟨(Nat.card_zpowers g).trans ho, hcard, h.trans (list_of_powers hn ho hdn), h, hord, h',
    ?_, ?_, ?_⟩
  · intro h1
    rw [h1, Nat.div_one, ← ho, pow_orderOf_eq_one] at h
    rw [h]; simp
  · intro hm hmn
    rw [hcard, ← hd, Int.gcd_eq_left_iff_dvd hm.le |>.mpr hmn]
  · rintro rfl
    refine ⟨by rw [← hd]; simp, ?_⟩
    ext x
    simp [solutions]

/-- Atom `grp.foundations.roots-of-identity-among-powers.proof-count-multiples`.
Write a power as `g ^ j` with `0 ≤ j < n`. With `n = d n'` and `m = d m'` the equation says
`n' ∣ j m'`, that is `n' ∣ j`; the multiples of `n'` below `n` are then listed. -/
theorem roots_by_counting_multiples (g : G) (n : ℕ) (m : ℤ) (d : ℕ) (hn : 0 < n)
    (ho : orderOf g = n) (hd : Int.gcd m n = d) : RootsAmongPowers g n m d := by
  have main : ∀ (m : ℤ), Int.gcd m n = d → solutions g m = zpowers (g ^ (n / d)) := by
    intro m hd
    have hdn : d ∣ n := by rw [← hd]; exact_mod_cast Int.gcd_dvd_right m n
    have hdm : (d : ℤ) ∣ m := by rw [← hd]; exact Int.gcd_dvd_left m n
    have hd0 : 0 < d := Nat.pos_of_dvd_of_pos hdn hn
    obtain ⟨n', hn'⟩ := hdn
    obtain ⟨m', hm'⟩ := hdm
    have hquot : n / d = n' := by rw [hn', Nat.mul_div_cancel_left _ hd0]
    have hn'0 : 0 < n' := Nat.pos_of_ne_zero (by rintro rfl; omega)
    have hcop : IsCoprime (n' : ℤ) m' := by
      rw [Int.isCoprime_iff_gcd_eq_one, Int.gcd_comm]
      have h := hd
      rw [hm', hn', Nat.cast_mul, Int.gcd_mul_left, Int.natAbs_natCast] at h
      exact Nat.eq_of_mul_eq_mul_left hd0 (h.trans (mul_one d).symm)
    have key : ∀ j : ℕ, (g ^ j) ^ m = 1 ↔ n' ∣ j := by
      intro j
      rw [← zpow_natCast, ← zpow_mul, ← orderOf_dvd_iff_zpow_eq_one, ho, hn', hm', Nat.cast_mul,
        mul_left_comm, mul_dvd_mul_iff_left (by exact_mod_cast hd0.ne')]
      exact ⟨fun h => Int.natCast_dvd_natCast.mp (hcop.dvd_of_dvd_mul_right h),
        fun h => (Int.natCast_dvd_natCast.mpr h).mul_right m'⟩
    rw [list_of_powers hn ho ⟨n', hn'⟩, hquot]
    ext x
    constructor
    · rintro ⟨hx, hxm⟩
      obtain ⟨j, hj, rfl⟩ := exists_lt_pow hn ho hx
      obtain ⟨i, rfl⟩ := (key j).mp hxm
      refine ⟨i, ?_, by rw [mul_comm]⟩
      rw [hn', mul_comm d] at hj
      exact Nat.lt_of_mul_lt_mul_left hj
    · rintro ⟨i, -, rfl⟩
      exact ⟨pow_mem (mem_zpowers g) _, (key _).mpr (dvd_mul_left n' i)⟩
  have hdn : d ∣ n := by rw [← hd]; exact_mod_cast Int.gcd_dvd_right m n
  have hdd : Int.gcd (d : ℤ) n = d := by
    rw [Int.gcd_natCast_natCast]; exact Nat.gcd_eq_left hdn
  exact rootsAmongPowers_of_eq hn ho hd (main m hd) ((main m hd).trans (main d hdd).symm)

/-- Atom `grp.foundations.roots-of-identity-among-powers.proof-reduce-to-a-divisor`.
Bézout's identity replaces the exponent `m` by `d`; for the divisor `d` of `n` the equation is
solved by dividing. -/
theorem roots_by_reduction_to_a_divisor (g : G) (n : ℕ) (m : ℤ) (d : ℕ) (hn : 0 < n)
    (ho : orderOf g = n) (hd : Int.gcd m n = d) : RootsAmongPowers g n m d := by
  have hdn : d ∣ n := by rw [← hd]; exact_mod_cast Int.gcd_dvd_right m n
  have hdm : (d : ℤ) ∣ m := by rw [← hd]; exact Int.gcd_dvd_left m n
  have hd0 : 0 < d := Nat.pos_of_dvd_of_pos hdn hn
  have hgn : g ^ n = 1 := ho ▸ pow_orderOf_eq_one g
  -- Step 1: the exponent can be replaced by `d`.
  have step1 : solutions g m = solutions g d := by
    ext x
    refine and_congr_right fun hx => ⟨fun hxm => ?_, fun hxd => ?_⟩
    · obtain ⟨j, rfl⟩ := mem_zpowers_iff.mp hx
      have hxn : (g ^ j) ^ (n : ℤ) = 1 := by
        rw [← zpow_mul, mul_comm, zpow_mul, zpow_natCast, hgn, one_zpow]
      have bez : (d : ℤ) = m * Int.gcdA m n + n * Int.gcdB m n := by
        rw [← hd]; exact Int.gcd_eq_gcd_ab m n
      rw [bez, zpow_add, zpow_mul _ m, zpow_mul _ (n : ℤ), hxm, hxn, one_zpow, one_zpow, one_mul]
    · obtain ⟨t, rfl⟩ := hdm
      rw [zpow_mul, hxd, one_zpow]
  -- Step 2: a divisor of `n`.
  have hmul : n / d * d = n := Nat.div_mul_cancel hdn
  have step2 : solutions g d = zpowers (g ^ (n / d)) := by
    ext x
    constructor
    · rintro ⟨hx, hxd⟩
      obtain ⟨j, rfl⟩ := mem_zpowers_iff.mp hx
      rw [← zpow_mul, ← orderOf_dvd_iff_zpow_eq_one, ho] at hxd
      obtain ⟨q, hq⟩ := hxd
      have hj : j = (n / d : ℕ) * q := by
        apply mul_right_cancel₀ (b := (d : ℤ)) (by exact_mod_cast hd0.ne')
        rw [hq, mul_right_comm]
        congr 1
        exact_mod_cast hmul.symm
      exact mem_zpowers_iff.mpr ⟨q, by rw [hj, zpow_mul, zpow_natCast]⟩
    · intro hx
      obtain ⟨q, rfl⟩ := mem_zpowers_iff.mp hx
      refine ⟨zpow_mem (pow_mem (mem_zpowers g) _) q, ?_⟩
      rw [← zpow_mul, mul_comm, zpow_mul, zpow_natCast, ← pow_mul, hmul, hgn, one_zpow]
  exact rootsAmongPowers_of_eq hn ho hd (step1.trans step2) step1

/-! ### The subgroups of a cyclic group -/

/-- Part 1: a subgroup is cyclic, and a nontrivial one is generated by the power of `g` with the
least positive exponent. -/
def GeneratedByLeastExponent (g : G) : Prop :=
  ∀ H : Subgroup G, IsCyclic H ∧
    (H ≠ ⊥ → ∃ m, IsLeast {j : ℕ | 0 < j ∧ g ^ j ∈ H} m ∧ H = zpowers (g ^ m)) ∧
    (H = ⊥ → H = zpowers (1 : G) ∧ H = zpowers (g ^ 0))

/-- The finite classification: orders divide `n`, and for `d ∣ n` there is exactly one subgroup of
order `d`, the powers of `g ^ (n / d)`, which are the solutions of `x ^ d = 1`. -/
def OnePerDivisor (g : G) (n : ℕ) : Prop :=
  (∀ H : Subgroup G, Nat.card H ∣ n) ∧
    ∀ d : ℕ, d ∣ n → Nat.card (zpowers (g ^ (n / d))) = d ∧
      (zpowers (g ^ (n / d)) : Set G) = {x : G | x ^ d = 1} ∧
      ∀ H : Subgroup G, Nat.card H = d → H = zpowers (g ^ (n / d))

/-- A nontrivial subgroup contains `g ^ j` for some positive `j`. -/
theorem exists_pos_exponent {g : G} (hg : ∀ x, x ∈ zpowers g) {H : Subgroup G} (hH : H ≠ ⊥) :
    ∃ j : ℕ, 0 < j ∧ g ^ j ∈ H := by
  obtain ⟨⟨h, hh⟩, h1'⟩ := Subgroup.ne_bot_iff_exists_ne_one.mp hH
  have h1 : h ≠ 1 := fun e => h1' (Subtype.ext e)
  obtain ⟨k, rfl⟩ := mem_zpowers_iff.mp (hg h)
  have hk : k ≠ 0 := by rintro rfl; exact h1 (zpow_zero g)
  rcases lt_or_gt_of_ne hk with hneg | hpos
  · refine ⟨(-k).toNat, by omega, ?_⟩
    rw [← zpow_natCast, Int.toNat_of_nonneg (by omega), zpow_neg]
    exact H.inv_mem hh
  · refine ⟨k.toNat, by omega, ?_⟩
    rwa [← zpow_natCast, Int.toNat_of_nonneg (by omega)]

/-- Division with remainder: the least positive exponent `m` divides every exponent. -/
theorem least_dvd {g : G} {H : Subgroup G} {m : ℕ}
    (hm : IsLeast {j : ℕ | 0 < j ∧ g ^ j ∈ H} m) {k : ℤ} (hk : g ^ k ∈ H) : (m : ℤ) ∣ k := by
  obtain ⟨⟨hm0, hmH⟩, hmin⟩ := hm
  have h0 : 0 ≤ k % m := Int.emod_nonneg _ (by omega)
  have h1 : k % m < m := Int.emod_lt_of_pos _ (by omega)
  have hr : g ^ (k % m) ∈ H := by
    have e : g ^ (k % m) = g ^ k * (g ^ m) ^ (-(k / m)) := by
      rw [← zpow_natCast, ← zpow_mul, ← zpow_add, Int.emod_def]; congr 1; ring
    rw [e]
    exact H.mul_mem hk (H.zpow_mem hmH _)
  by_contra hcon
  have hpos : k % m ≠ 0 := fun h => hcon (Int.dvd_of_emod_eq_zero h)
  have hle := hmin (show (k % m).toNat ∈ {j : ℕ | 0 < j ∧ g ^ j ∈ H} from
    ⟨by omega, by rwa [← zpow_natCast, Int.toNat_of_nonneg h0]⟩)
  omega

/-- The power with the least positive exponent generates. -/
theorem eq_zpowers_least {g : G} (hg : ∀ x, x ∈ zpowers g) {H : Subgroup G} {m : ℕ}
    (hm : IsLeast {j : ℕ | 0 < j ∧ g ^ j ∈ H} m) : H = zpowers (g ^ m) := by
  apply le_antisymm
  · intro x hx
    obtain ⟨k, rfl⟩ := mem_zpowers_iff.mp (hg x)
    obtain ⟨q, rfl⟩ := least_dvd hm hx
    exact mem_zpowers_iff.mpr ⟨q, by rw [zpow_mul, zpow_natCast]⟩
  · exact zpowers_le_of_mem hm.1.2

theorem isLeast_sInf {g : G} {H : Subgroup G} (h : ∃ j : ℕ, 0 < j ∧ g ^ j ∈ H) :
    IsLeast {j : ℕ | 0 < j ∧ g ^ j ∈ H} (sInf {j : ℕ | 0 < j ∧ g ^ j ∈ H}) :=
  ⟨Nat.sInf_mem h, fun _ hj => Nat.sInf_le hj⟩

theorem isCyclic_of_eq_zpowers {H : Subgroup G} {x : G} (h : H = zpowers x) : IsCyclic H := by
  rw [h]; infer_instance

/-- Atom `grp.foundations.subgroups-of-cyclic.proof-least-positive-exponent`.
Division with remainder by the least positive exponent gives part 1 and `m ∣ n`; the order `n / m`
then determines `m`. -/
theorem subgroups_by_least_exponent (g : G) (hg : ∀ x, x ∈ zpowers g) :
    GeneratedByLeastExponent g ∧
    ∀ n : ℕ, 0 < n → orderOf g = n →
      Nat.card G = n ∧ OnePerDivisor g n ∧
      Set.BijOn (fun H : Subgroup G => Nat.card H) Set.univ {d | d ∣ n} ∧
      Nat.card (Subgroup G) = n.divisors.card := by
  constructor
  · intro H
    have htriv : H = ⊥ → H = zpowers (1 : G) := fun h => by rw [h, zpowers_one_eq_bot]
    refine ⟨?_, fun hH => ?_, fun h => ⟨htriv h, by rw [pow_zero]; exact htriv h⟩⟩
    · by_cases hH : H = ⊥
      · exact isCyclic_of_eq_zpowers (htriv hH)
      · exact isCyclic_of_eq_zpowers
          (eq_zpowers_least hg (isLeast_sInf (exists_pos_exponent hg hH)))
    · have hm := isLeast_sInf (exists_pos_exponent hg hH)
      exact ⟨_, hm, eq_zpowers_least hg hm⟩
  · intro n hn ho
    have hgn : g ^ n = 1 := ho ▸ pow_orderOf_eq_one g
    -- every subgroup is generated by `g ^ m` for a divisor `m` of `n`, and has order `n / m`
    have order : ∀ H : Subgroup G, ∃ m, m ∣ n ∧ H = zpowers (g ^ m) ∧ Nat.card H = n / m := by
      intro H
      have hm := isLeast_sInf (H := H) ⟨n, hn, hgn ▸ H.one_mem⟩
      have hgen := eq_zpowers_least hg hm
      set m := sInf {j : ℕ | 0 < j ∧ g ^ j ∈ H}
      have hmn : m ∣ n := by
        have : g ^ (n : ℤ) ∈ H := by rw [zpow_natCast, hgn]; exact H.one_mem
        exact_mod_cast least_dvd hm this
      refine ⟨m, hmn, hgen, ?_⟩
      calc Nat.card H = Nat.card (zpowers (g ^ m)) := by rw [← hgen]
        _ = n / m := by
          rw [Nat.card_zpowers, orderOf_pow_of_dvd hm.1.1.ne' (ho ▸ hmn), ho]
    have hdiv : ∀ H : Subgroup G, Nat.card H ∣ n := by
      intro H
      obtain ⟨m, hmn, -, hc⟩ := order H
      exact hc ▸ Nat.div_dvd_of_dvd hmn
    have hexist : ∀ d, d ∣ n → Nat.card (zpowers (g ^ (n / d))) = d := fun d hd =>
      (Nat.card_zpowers _).trans (order_div hn ho hd)
    have huniq : ∀ d, ∀ H : Subgroup G, Nat.card H = d → H = zpowers (g ^ (n / d)) := by
      intro d H hH
      obtain ⟨m, hmn, hgen, hc⟩ := order H
      rw [← hH, hc, Nat.div_div_self hmn hn.ne']
      exact hgen
    have hbij : Set.BijOn (fun H : Subgroup G => Nat.card H) Set.univ {d | d ∣ n} :=
      ⟨fun H _ => hdiv H, fun H _ K _ h => (huniq _ H rfl).trans ((huniq _ K h.symm).symm),
        fun d hd => ⟨_, trivial, hexist d hd⟩⟩
    refine ⟨?_, ⟨hdiv, fun d hd => ⟨hexist d hd, ?_, huniq d⟩⟩, hbij, ?_⟩
    · rw [← ho, ← Nat.card_zpowers, (eq_top_iff' (zpowers g)).mpr hg, card_top]
    · have hdd : Int.gcd (d : ℤ) n = d := by
        rw [Int.gcd_natCast_natCast]; exact Nat.gcd_eq_left hd
      rw [← (roots_by_counting_multiples g n d d hn ho hdd).2.2.2.1]
      ext x
      simp [solutions, hg x]
    · have h1 : Nat.card (Set.univ : Set (Subgroup G)) = Nat.card {d | d ∣ n} :=
        Nat.card_congr (hbij.equiv _)
      have h2 : {d | d ∣ n} = (n.divisors : Set ℕ) := by
        ext d; simp [hn.ne']
      rw [Nat.card_coe_set_eq, Set.ncard_univ, h2, Nat.card_coe_set_eq, Set.ncard_coe_finset] at h1
      exact h1

/-- The exponents `k` with `g ^ k ∈ H`, a subgroup of the integers by the one-step test. -/
def exponents (g : G) (H : Subgroup G) : AddSubgroup ℤ :=
  AddSubgroup.ofSub {k | g ^ k ∈ H} ⟨0, by simp [H.one_mem]⟩ (by
    intro k hk l hl
    change g ^ (k + -l) ∈ H
    rw [← sub_eq_add_neg, zpow_sub]
    exact H.mul_mem hk (H.inv_mem hl))

theorem mem_exponents {g : G} {H : Subgroup G} {k : ℤ} : k ∈ exponents g H ↔ g ^ k ∈ H := Iff.rfl

/-- Pushing `mℤ` forward along `k ↦ g ^ k`: if the exponents of `H` are `mℤ`, then `H` consists of
the powers of `g ^ m`. -/
theorem eq_zpowers_of_exponents {g : G} (hg : ∀ x, x ∈ zpowers g) {H : Subgroup G} {m : ℕ}
    (hm : exponents g H = multiples m) : H = zpowers (g ^ m) := by
  ext x
  constructor
  · intro hx
    obtain ⟨k, rfl⟩ := mem_zpowers_iff.mp (hg x)
    have hk : k ∈ multiples m := hm ▸ mem_exponents.mpr hx
    obtain ⟨t, rfl⟩ := mem_multiples.mp hk
    exact mem_zpowers_iff.mpr ⟨t, by rw [zpow_mul, zpow_natCast]⟩
  · intro hx
    obtain ⟨t, rfl⟩ := mem_zpowers_iff.mp hx
    have hk : (m : ℤ) * t ∈ exponents g H := hm ▸ mem_multiples.mpr (dvd_mul_right _ _)
    rw [← zpow_natCast, ← zpow_mul]
    exact mem_exponents.mp hk

/-- Atom `grp.foundations.subgroups-of-cyclic.proof-pull-back-to-the-integers`.
The exponents of `H` form a subgroup `mℤ` of the integers, and pushing it forward gives
`H = ⟨g ^ m⟩`. -/
theorem subgroups_by_pulling_back (g : G) (hg : ∀ x, x ∈ zpowers g) :
    GeneratedByLeastExponent g := by
  intro H
  obtain ⟨m, hm, -⟩ := existsUnique_multiples (exponents g H)
  have hgen := eq_zpowers_of_exponents hg hm
  refine ⟨isCyclic_of_eq_zpowers hgen, fun hH => ⟨m, ⟨⟨?_, ?_⟩, ?_⟩, hgen⟩, fun h => ?_⟩
  · apply Nat.pos_of_ne_zero
    rintro rfl
    exact hH (by rw [hgen, pow_zero, zpowers_one_eq_bot])
  · rw [hgen]; exact mem_zpowers _
  · rintro j ⟨hj, hjH⟩
    have : (j : ℤ) ∈ multiples m := by
      rw [← hm, mem_exponents, zpow_natCast]; exact hjH
    exact Nat.le_of_dvd hj (Int.natCast_dvd_natCast.mp (mem_multiples.mp this))
  · rw [pow_zero, zpowers_one_eq_bot]; exact ⟨h, h⟩

/-- Atom `grp.foundations.subgroups-of-cyclic.proof-uniqueness-by-solutions`.
A subgroup of order `d` lies in the set of solutions of `x ^ d = 1`, which has
`gcd(d, n) ≤ d` elements; so it fills that set, and `d ∣ n`. -/
theorem subgroups_by_solutions (g : G) (hg : ∀ x, x ∈ zpowers g) (n : ℕ) (hn : 0 < n)
    (ho : orderOf g = n) : OnePerDivisor g n := by
  have hG : Nat.card G = n := by
    rw [← ho, ← Nat.card_zpowers, (eq_top_iff' (zpowers g)).mpr hg, card_top]
  have : Finite G := Nat.finite_of_card_ne_zero (by omega)
  have hS : ∀ d : ℕ, solutions g d = {x : G | x ^ d = 1} := by
    intro d; ext x; simp [solutions, hg x]
  -- the count of the solutions
  have count : ∀ d : ℕ, {x : G | x ^ d = 1}.ncard = Nat.gcd d n := by
    intro d
    rw [← hS]
    exact (roots_by_reduction_to_a_divisor g n d _ hn ho rfl).2.1
  -- every subgroup is trapped
  have trapped : ∀ H : Subgroup G, (H : Set G) ⊆ {x : G | x ^ Nat.card H = 1} := by
    intro H x hx
    obtain ⟨h, hh⟩ := (subgroups_by_pulling_back g hg H).1.exists_generator
    have hord : orderOf h = Nat.card H := by
      rw [← Nat.card_zpowers, (eq_top_iff' (zpowers h)).mpr hh, card_top]
    obtain ⟨i, hi⟩ := mem_zpowers_iff.mp (hh ⟨x, hx⟩)
    have h1 : (⟨x, hx⟩ : H) ^ Nat.card H = 1 := by
      rw [← hi, ← hord, ← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast,
        pow_orderOf_eq_one, one_zpow]
    exact congrArg Subtype.val h1
  have fills : ∀ H : Subgroup G,
      Nat.card H ∣ n ∧ (H : Set G) = {x : G | x ^ Nat.card H = 1} := by
    intro H
    have hpos : 0 < Nat.card H := Nat.card_pos
    have hcard : (H : Set G).ncard = Nat.card H := (Nat.card_coe_set_eq _).symm
    have h1 : Nat.card H ≤ Nat.gcd (Nat.card H) n := by
      rw [← count, ← hcard]
      exact Set.ncard_le_ncard (hcard ▸ trapped H) (Set.toFinite _)
    have h2 : Nat.gcd (Nat.card H) n = Nat.card H :=
      le_antisymm (Nat.gcd_le_left n hpos) h1
    refine ⟨Nat.gcd_eq_left_iff_dvd.mp h2, ?_⟩
    exact Set.eq_of_subset_of_ncard_le (trapped H) (by rw [count, hcard, h2]) (Set.toFinite _)
  refine ⟨fun H => (fills H).1, fun d hd => ?_⟩
  have hdd : Int.gcd (d : ℤ) n = d := by
    rw [Int.gcd_natCast_natCast]; exact Nat.gcd_eq_left hd
  have hset : (zpowers (g ^ (n / d)) : Set G) = {x : G | x ^ d = 1} := by
    rw [← hS]; exact (roots_by_reduction_to_a_divisor g n d d hn ho hdd).2.2.2.1.symm
  refine ⟨?_, hset, fun H hH => SetLike.coe_injective ?_⟩
  · calc Nat.card (zpowers (g ^ (n / d))) = (zpowers (g ^ (n / d)) : Set G).ncard :=
          Nat.card_coe_set_eq _
      _ = d := by rw [hset, count, Nat.gcd_eq_left hd]
  · rw [hset, (fills H).2, hH]

end Arche.Lessons.GroupProofs.Foundations.SubgroupsOfCyclicGroups
