import Arche.Lessons.PGroups.CyclicIndexNormalForm
import Mathlib.GroupTheory.SpecificGroups.Dihedral
import Mathlib.GroupTheory.SpecificGroups.Quaternion
import Mathlib.NumberTheory.Multiplicity
import Mathlib.Tactic

/-!
# The modular, dihedral, quaternion and semidihedral groups by their data

The units of order `p` modulo `p^(n-1)`, the four families of groups with a cyclic subgroup of index
`p`, and a count of the involutions of a 2-group from its data.
-/

namespace Arche.Lessons.PGroups.CyclicIndexModels

open Subgroup CyclicIndexNormalForm

/-! ### Congruences modulo `p^(n-1)` -/

theorem step_eq (p : ℤ) {n : ℕ} (hn : 2 ≤ n) : p ^ (n - 2) * p = p ^ (n - 1) := by
  rw [← pow_succ]; congr 1; omega

theorem step_sq (p : ℤ) {n : ℕ} (hn : 3 ≤ n) : p ^ (n - 1) ∣ p ^ (n - 2) * p ^ (n - 2) := by
  rw [← pow_add]; exact pow_dvd_pow p (by omega)

/-- The binomial theorem modulo `M`, if `t² ≡ 0`. -/
theorem one_add_pow {M t : ℤ} (h : M ∣ t * t) (j : ℕ) : (1 + t) ^ j ≡ 1 + j * t [ZMOD M] := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [pow_succ]
    refine (ih.mul_right (1 + t)).trans (Int.modEq_iff_dvd.2 ?_)
    have e : 1 + ((j + 1 : ℕ) : ℤ) * t - (1 + j * t) * (1 + t) = t * t * (-j) := by push_cast; ring
    rw [e]; exact h.mul_right _

theorem sum_modEq {M : ℤ} {f g : ℕ → ℤ} (h : ∀ i, f i ≡ g i [ZMOD M]) (j : ℕ) :
    ∑ i ∈ Finset.range j, f i ≡ ∑ i ∈ Finset.range j, g i [ZMOD M] := by
  induction j with
  | zero => rfl
  | succ j ih => rw [Finset.sum_range_succ, Finset.sum_range_succ]; exact ih.add (h j)

/-- For odd `p` the sum of the powers of `1 + p^(n-2)` is `p`. -/
theorem geom_odd {p n : ℕ} (hp : Odd p) (hn : 3 ≤ n) :
    ∑ i ∈ Finset.range p, (1 + (p : ℤ) ^ (n - 2)) ^ i ≡ p [ZMOD (p : ℤ) ^ (n - 1)] := by
  have e : ∑ i ∈ Finset.range p, (1 + (p : ℤ) ^ (n - 2)) ^ i ≡
      ∑ i ∈ Finset.range p, (1 + (i : ℤ) * (p : ℤ) ^ (n - 2)) [ZMOD (p : ℤ) ^ (n - 1)] :=
    sum_modEq (fun i => one_add_pow (step_sq p hn) i) p
  refine e.trans ?_
  obtain ⟨m, rfl⟩ := hp
  have gauss : ∑ i ∈ Finset.range (2 * m + 1), (i : ℤ) = (2 * m + 1) * m := by
    have := Finset.sum_range_id_mul_two (2 * m + 1)
    have : (∑ i ∈ Finset.range (2 * m + 1), i) = (2 * m + 1) * m := by
      rw [Nat.add_sub_cancel] at this; linarith
    rw [← Nat.cast_sum, this]; push_cast; rfl
  rw [Finset.sum_add_distrib, ← Finset.sum_mul, gauss]
  refine Int.modEq_iff_dvd.2 ⟨-m, ?_⟩
  rw [← step_eq _ (by omega : 2 ≤ n)]
  simp; ring

/-- For odd `p` the solutions of `r^p ≡ 1` are the residues `1 + k p^(n-2)`. -/
theorem odd_unit {p n : ℕ} [hp : Fact p.Prime] (odd : p ≠ 2) (hn : 3 ≤ n) {r : ℤ}
    (h : r ^ p ≡ 1 [ZMOD (p : ℤ) ^ (n - 1)]) : ∃ k : ℤ, r = 1 + k * (p : ℤ) ^ (n - 2) := by
  have hr : (p : ℤ) ∣ r - 1 := by
    have h1 := h.of_dvd (dvd_pow_self (p : ℤ) (by omega : n - 1 ≠ 0))
    have h2 := (ZMod.intCast_eq_intCast_iff (r ^ p) 1 p).2 h1
    push_cast at h2
    rw [ZMod.pow_card] at h2
    exact (Int.modEq_iff_dvd.1 ((ZMod.intCast_eq_intCast_iff 1 r p).1 (by push_cast; exact h2.symm)))
  have hr' : ¬ (p : ℤ) ∣ r := fun d => by
    have := dvd_sub d hr
    rw [sub_sub_cancel] at this
    exact hp.out.one_lt.ne' (by exact_mod_cast Int.eq_one_of_dvd_one (by positivity) this)
  have lte := Int.emultiplicity_pow_sub_pow hp.out (hp.out.odd_of_ne_two odd) hr hr' p
  rw [one_pow] at lte
  have d : (p : ℤ) ^ (n - 1) ∣ r ^ p - 1 := Int.modEq_iff_dvd.1 h.symm
  rw [pow_dvd_iff_le_emultiplicity, lte] at d
  have one : emultiplicity p p = 1 := by
    have := (Nat.finiteMultiplicity_iff.2 ⟨hp.out.ne_one, hp.out.pos⟩).emultiplicity_self
    simpa using this
  rw [one] at d
  have : (p : ℤ) ^ (n - 2) ∣ r - 1 := by
    rw [pow_dvd_iff_le_emultiplicity]
    rw [show n - 1 = (n - 2) + 1 by omega] at d
    push_cast at d
    exact (ENat.add_le_add_iff_right ENat.one_ne_top).1 d
  obtain ⟨k, hk⟩ := this
  exact ⟨k, by linear_combination hk⟩

/-- For `p = 2` and `n ≥ 4` there are three solutions of `r² ≡ 1` besides `1`. -/
theorem two_unit {n : ℕ} (hn : 4 ≤ n) {r : ℤ} (h : r ^ 2 ≡ 1 [ZMOD (2 : ℤ) ^ (n - 1)]) :
    r ≡ 1 [ZMOD (2 : ℤ) ^ (n - 1)] ∨ r ≡ -1 [ZMOD (2 : ℤ) ^ (n - 1)] ∨
      r ≡ 1 + 2 ^ (n - 2) [ZMOD (2 : ℤ) ^ (n - 1)] ∨
      r ≡ -1 + 2 ^ (n - 2) [ZMOD (2 : ℤ) ^ (n - 1)] := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 4 := ⟨n - 4, by omega⟩
  simp only [show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega] at h ⊢
  have odd : Odd r := by
    have h1 := h.of_dvd (dvd_pow_self (2 : ℤ) (by omega : m + 3 ≠ 0))
    by_contra ne
    obtain ⟨t, rfl⟩ := Int.not_odd_iff_even.1 ne
    have : ((t + t) ^ 2) % 2 = 1 % 2 := h1
    rw [show (t + t) ^ 2 = 2 * (2 * t ^ 2) by ring] at this
    omega
  obtain ⟨t, rfl⟩ := odd
  have d : (2 : ℤ) ^ (m + 1) ∣ t * (t + 1) := by
    obtain ⟨c, hc⟩ := Int.modEq_iff_dvd.1 h.symm
    refine ⟨c, mul_left_cancel₀ (by norm_num : (4 : ℤ) ≠ 0) ?_⟩
    have : (2 : ℤ) ^ (m + 3) = 4 * 2 ^ (m + 1) := by ring
    rw [this] at hc
    linear_combination hc
  -- one of `t`, `t + 1` is odd
  have cop (z : ℤ) (hz : Odd z) : IsCoprime ((2 : ℤ) ^ (m + 1)) z := by
    refine IsCoprime.pow_left ?_
    obtain ⟨w, rfl⟩ := hz
    exact ⟨-w, 1, by ring⟩
  have half (u : ℤ) (e : ℤ) : 2 * (2 ^ (m + 1) * u) + e ≡ e [ZMOD (2 : ℤ) ^ (m + 3)] ∨
      2 * (2 ^ (m + 1) * u) + e ≡ e + 2 ^ (m + 2) [ZMOD (2 : ℤ) ^ (m + 3)] := by
    rcases Int.even_or_odd' u with ⟨v, rfl | rfl⟩
    · exact .inl (Int.modEq_iff_dvd.2 ⟨-v, by ring⟩)
    · exact .inr (Int.modEq_iff_dvd.2 ⟨-v, by ring⟩)
  rcases Int.even_or_odd t with even | odd
  · obtain ⟨u, rfl⟩ := (cop _ even.add_one).dvd_of_dvd_mul_right d
    rcases half u 1 with e | e
    · exact .inl e
    · exact .inr (.inr (.inl e))
  · obtain ⟨u, hu⟩ := (cop _ odd).dvd_of_dvd_mul_left d
    have e0 : 2 * t + 1 = 2 * (2 ^ (m + 1) * u) + -1 := by rw [← hu]; ring
    rw [e0]
    rcases half u (-1) with e | e
    · exact .inr (.inl e)
    · exact .inr (.inr (.inr e))

/-! ### The groups on the list -/

theorem modular_admissible {p n : ℕ} (hn : 3 ≤ n) : Admissible p n (1 + (p : ℤ) ^ (n - 2)) 0 := by
  refine ⟨(one_add_pow (step_sq p hn) p).trans (Int.modEq_iff_dvd.2 ⟨-1, ?_⟩), by simp⟩
  rw [← step_eq _ (by omega : 2 ≤ n)]; ring

theorem semidihedral_admissible {n : ℕ} (hn : 3 ≤ n) :
    Admissible 2 n (-1 + (2 : ℤ) ^ (n - 2)) 0 := by
  refine ⟨?_, by simp⟩
  obtain ⟨c, hc⟩ := step_sq 2 hn
  refine Int.modEq_iff_dvd.2 ⟨1 - c, ?_⟩
  push_cast
  linear_combination step_eq 2 (by omega : 2 ≤ n) - hc

/-- The modular group of order `p^n`: the group with data `(1 + p^(n-2), 0)`. -/
abbrev Modular (p n : ℕ) [Fact p.Prime] (hn : 3 ≤ n) : Type := Model (modular_admissible (p := p) hn)

/-- The semidihedral group of order `2^n`: the group with data `(-1 + 2^(n-2), 0)`. -/
abbrev Semidihedral (n : ℕ) (hn : 3 ≤ n) : Type := Model (semidihedral_admissible hn)

/-- Mathlib's dihedral group with `2^n` elements has data `(-1, 0)`. -/
theorem isPair_dihedral (n : ℕ) :
    IsPair 2 n (DihedralGroup.r 1 : DihedralGroup (2 ^ (n - 1))) (.sr 0) (-1) 0 where
  order := DihedralGroup.orderOf_r_one
  out h := by
    obtain ⟨k, hk⟩ := mem_zpowers_iff.1 h
    rw [DihedralGroup.r_one_zpow] at hk
    cases hk
  act := by simp
  pow := by rw [zpow_zero, pow_two, DihedralGroup.sr_mul_self]

theorem card_dihedral {n : ℕ} (hn : 1 ≤ n) : Nat.card (DihedralGroup (2 ^ (n - 1))) = 2 ^ n := by
  rw [DihedralGroup.nat_card, ← pow_succ']; congr 1; omega

/-- Mathlib's generalised quaternion group with `2^n` elements has data `(-1, 2^(n-2))`. -/
theorem isPair_quaternion {n : ℕ} (hn : 2 ≤ n) :
    IsPair 2 n (QuaternionGroup.a 1 : QuaternionGroup (2 ^ (n - 2))) (.xa 0) (-1) (2 ^ (n - 2)) where
  order := by rw [QuaternionGroup.orderOf_a_one, ← pow_succ']; congr 1; omega
  out h := by
    obtain ⟨k, hk⟩ := mem_powers_iff_mem_zpowers.2 h
    have hk : QuaternionGroup.a 1 ^ k = (.xa 0 : QuaternionGroup (2 ^ (n - 2))) := hk
    rw [QuaternionGroup.a_one_pow] at hk
    cases hk
  act := by
    rw [zpow_neg_one, mul_inv_eq_iff_eq_mul]
    change _ = QuaternionGroup.a (-1) * _
    simp
  pow := by
    have : ((2 : ℤ) ^ (n - 2)) = ((2 ^ (n - 2) : ℕ) : ℤ) := by push_cast; rfl
    rw [this, zpow_natCast, QuaternionGroup.a_one_pow]
    simp [pow_two]

theorem card_quaternion {n : ℕ} (hn : 2 ≤ n) :
    Nat.card (QuaternionGroup (2 ^ (n - 2))) = 2 ^ n := by
  rw [Nat.card_eq_fintype_card, QuaternionGroup.card, show 4 = 2 ^ 2 by rfl, ← pow_add]
  congr 1; omega

/-- The names of the four families of 2-groups. -/
inductive Family
  | dihedral | quaternion | semidihedral | modular

/-- The member of order `2^n` of each family, for `n ≥ 4`. -/
def Family.carrier (n : ℕ) (hn : 4 ≤ n) : Family → Type
  | .dihedral => DihedralGroup (2 ^ (n - 1))
  | .quaternion => QuaternionGroup (2 ^ (n - 2))
  | .semidihedral => Semidihedral n (by omega)
  | .modular => Modular 2 n (by omega)

instance (n : ℕ) (hn : 4 ≤ n) (F : Family) : Group (F.carrier n hn) := by
  cases F <;> unfold Family.carrier <;> infer_instance

/-! ### Involutions -/

/-- In a group of order `2^n` with data `(r, s)` the involutions are `x^(2^(n-2))` and the `x^c y`
with `c (1 + r) + s ≡ 0`. -/
theorem card_involutions {G : Type*} [Group G] {n : ℕ} (hn : 2 ≤ n) (card : Nat.card G = 2 ^ n)
    {x y : G} {r s : ℤ} (h : IsPair 2 n x y r s) :
    Nat.card {g : G // orderOf g = 2} = 1 + ((Finset.range (2 ^ (n - 1))).filter
      fun c : ℕ => ((2 : ℤ) ^ (n - 1)) ∣ c * (1 + r) + s).card := by
  classical
  have hn1 : 1 ≤ n := by omega
  have N : 2 ^ (n - 1) = 2 * 2 ^ (n - 2) := by rw [← pow_succ']; congr 1; omega
  have pos : 0 < 2 ^ (n - 2) := by positivity
  set A := (Finset.range (2 ^ (n - 1))).filter fun c : ℕ => ((2 : ℤ) ^ (n - 1)) ∣ c * (1 + r) + s
  have out (c : ℕ) : x ^ c * y ∉ zpowers x := by simpa using (shift h c).out
  have inj {a c : ℕ} (ha : a < 2 ^ (n - 1)) (hc : c < 2 ^ (n - 1)) (e : x ^ a = x ^ c) : a = c :=
    pow_injOn_Iio_orderOf (by simpa [h.order] using ha) (by simpa [h.order] using hc) e
  have set_eq : {g : G | orderOf g = 2} =
      ↑(insert (x ^ 2 ^ (n - 2)) (A.image fun c => x ^ c * y)) := by
    ext g
    simp only [Set.mem_ofPred_eq, Finset.coe_insert, Finset.coe_image, Set.mem_insert_iff,
      Set.mem_image, Finset.mem_coe]
    constructor
    · intro hg
      obtain ⟨⟨a, b⟩, ⟨ha, hb, e⟩, -⟩ := existsUnique_form hn1 card h g
      dsimp only at ha hb e
      have sq : g ^ 2 = 1 := by rw [← hg]; exact pow_orderOf_eq_one g
      obtain rfl | rfl : b = 0 ∨ b = 1 := by omega
      · left
        rw [pow_zero, mul_one] at e
        rw [e, ← pow_mul, ← orderOf_dvd_iff_pow_eq_one, h.order, N, mul_comm a] at sq
        obtain ⟨c, hc⟩ := Nat.dvd_of_mul_dvd_mul_left two_pos sq
        rw [e, hc]
        have : c < 2 := by
          by_contra! le
          have := Nat.mul_le_mul_left (2 ^ (n - 2)) le
          omega
        interval_cases c
        · rw [mul_zero] at hc
          rw [e, hc, pow_zero, orderOf_one] at hg
          omega
        · rw [mul_one]
      · right
        rw [pow_one] at e
        refine ⟨a, Finset.mem_filter.2 ⟨Finset.mem_range.2 ha, ?_⟩, e.symm⟩
        have p := (shift h a).pow
        rw [zpow_natCast, ← e, sq, ← zpow_zero x, zpow_eq_iff h.order] at p
        have := Int.modEq_zero_iff_dvd.1 p.symm
        simpa [Finset.sum_range_succ] using this
    · rintro (rfl | ⟨c, hc, rfl⟩)
      · refine orderOf_eq_prime ?_ ?_
        · rw [← pow_mul, mul_comm, ← N, ← h.order, pow_orderOf_eq_one]
        · intro e
          have := inj (by omega) (by omega) (e.trans (pow_zero x).symm)
          omega
      · refine orderOf_eq_prime ?_ fun e => out c (e ▸ one_mem _)
        have p := (shift h c).pow
        rw [zpow_natCast] at p
        rw [p, ← zpow_zero x, zpow_eq_iff h.order, Int.modEq_zero_iff_dvd]
        simpa [Finset.sum_range_succ] using (Finset.mem_filter.1 hc).2
  have count : Nat.card {g : G // orderOf g = 2} = Nat.card ({g : G | orderOf g = 2} : Set G) := rfl
  rw [count, set_eq, Nat.card_coe_set_eq, Set.ncard_coe_finset, Finset.card_insert_of_notMem,
    Finset.card_image_of_injOn, add_comm]
  · intro a ha c hc e
    exact inj (Finset.mem_range.1 (Finset.mem_filter.1 ha).1)
      (Finset.mem_range.1 (Finset.mem_filter.1 hc).1) (mul_right_cancel e)
  · intro hm
    obtain ⟨c, -, hc⟩ := Finset.mem_image.1 hm
    exact out c (hc ▸ pow_mem (mem_zpowers x) _)

theorem involutions_dihedral {n : ℕ} (hn : 2 ≤ n) :
    Nat.card {g : DihedralGroup (2 ^ (n - 1)) // orderOf g = 2} = 2 ^ (n - 1) + 1 := by
  rw [card_involutions hn (card_dihedral (by omega)) (isPair_dihedral n)]
  simp [add_comm]

theorem involutions_quaternion {n : ℕ} (hn : 2 ≤ n) :
    Nat.card {g : QuaternionGroup (2 ^ (n - 2)) // orderOf g = 2} = 1 := by
  rw [card_involutions hn (card_quaternion hn) (isPair_quaternion hn), Finset.card_eq_zero.2]
  refine Finset.filter_eq_empty_iff.2 fun c _ d => ?_
  rw [add_neg_cancel, mul_zero, zero_add, ← step_eq 2 hn] at d
  have := Int.le_of_dvd (by positivity) d
  have : (0 : ℤ) < 2 ^ (n - 2) := by positivity
  omega

theorem involutions_semidihedral {n : ℕ} (hn : 3 ≤ n) :
    Nat.card {g : Semidihedral n hn // orderOf g = 2} = 2 ^ (n - 2) + 1 := by
  refine (card_involutions (by omega) (card_model (by omega) (semidihedral_admissible hn))
    (isPair_model _)).trans ?_
  rw [add_comm]
  congr 1
  have pos : (2 : ℤ) ^ (n - 2) ≠ 0 := by positivity
  have N : 2 ^ (n - 1) = 2 * 2 ^ (n - 2) := by rw [← pow_succ']; congr 1; omega
  have e : ((Finset.range (2 ^ (n - 1))).filter fun c : ℕ =>
      ((2 : ℤ) ^ (n - 1)) ∣ c * (1 + (-1 + 2 ^ (n - 2))) + 0) =
      (Finset.range (2 ^ (n - 2))).image (2 * ·) := by
    ext c
    have : ((2 : ℤ) ^ (n - 1)) ∣ c * (1 + (-1 + 2 ^ (n - 2))) + 0 ↔ (2 : ℤ) ∣ c := by
      rw [← step_eq 2 (by omega : 2 ≤ n), show (c : ℤ) * (1 + (-1 + 2 ^ (n - 2))) + 0 =
        2 ^ (n - 2) * c by ring]
      exact mul_dvd_mul_iff_left pos
    rw [Finset.mem_filter, this]
    simp only [Finset.mem_range, Finset.mem_image]
    constructor
    · rintro ⟨lt, d⟩
      exact ⟨c / 2, by omega, by omega⟩
    · rintro ⟨a, ha, rfl⟩
      exact ⟨by omega, by push_cast; exact dvd_mul_right _ _⟩
  rw [e, Finset.card_image_of_injective _ (mul_right_injective₀ two_ne_zero), Finset.card_range]

theorem involutions_modular {n : ℕ} (hn : 4 ≤ n) :
    Nat.card {g : Modular 2 n (by omega) // orderOf g = 2} = 3 := by
  refine (card_involutions (by omega) (card_model (by omega)
    (modular_admissible (p := 2) (by omega : 3 ≤ n))) (isPair_model _)).trans ?_
  have pos : 0 < 2 ^ (n - 2) := by positivity
  have N : 2 ^ (n - 1) = 2 * 2 ^ (n - 2) := by rw [← pow_succ']; congr 1; omega
  have e : ((Finset.range (2 ^ (n - 1))).filter fun c : ℕ =>
      ((2 : ℤ) ^ (n - 1)) ∣ c * (1 + (1 + ((2 : ℕ) : ℤ) ^ (n - 2))) + 0) = {0, 2 ^ (n - 2)} := by
    ext c
    -- `1 + 2^(n-3)` is odd
    have : ((2 : ℤ) ^ (n - 1)) ∣ c * (1 + (1 + ((2 : ℕ) : ℤ) ^ (n - 2))) + 0 ↔ 2 ^ (n - 2) ∣ c := by
      have q : (2 : ℤ) ^ (n - 2) = 2 * (2 * 2 ^ (n - 4)) := by
        rw [← pow_succ', ← pow_succ']; congr 1; omega
      have cop : IsCoprime ((2 : ℤ) ^ (n - 2)) (1 + 2 * 2 ^ (n - 4)) :=
        IsCoprime.pow_left ⟨-2 ^ (n - 4), 1, by ring⟩
      rw [← step_eq 2 (by omega : 2 ≤ n), show (c : ℤ) * (1 + (1 + ((2 : ℕ) : ℤ) ^ (n - 2))) + 0 =
        c * (1 + 2 * 2 ^ (n - 4)) * 2 by push_cast; linear_combination (c : ℤ) * q,
        mul_dvd_mul_iff_right two_ne_zero]
      refine Iff.trans ⟨cop.dvd_of_dvd_mul_right, fun d => d.mul_right _⟩ ?_
      exact_mod_cast Iff.rfl
    rw [Finset.mem_filter, this]
    simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨lt, d, rfl⟩
      have : d < 2 := by
        by_contra! le
        have := Nat.mul_le_mul_left (2 ^ (n - 2)) le
        omega
      interval_cases d <;> simp
    · rintro (rfl | rfl)
      · exact ⟨by omega, dvd_zero _⟩
      · exact ⟨by omega, dvd_rfl⟩
  rw [e, Finset.card_pair pos.ne]

theorem involutions_congr {G H : Type*} [Group G] [Group H] (e : G ≃* H) :
    Nat.card {g : G // orderOf g = 2} = Nat.card {g : H // orderOf g = 2} :=
  Nat.card_congr (e.toEquiv.subtypeEquiv fun g => by
    change _ ↔ orderOf (e g) = 2
    rw [MulEquiv.orderOf_eq])

/-- grp.pgroups.cyclic-maximal-subgroup.proof-distinct-by-involutions-and-centre. `D_4` and `Q_8` are
not isomorphic, and for `n ≥ 4` no two of the four families give isomorphic groups of order `2^n`:
the numbers of involutions are `5` and `1`, and `2^(n-1) + 1 > 2^(n-2) + 1 > 3 > 1`. -/
theorem distinct_by_involutions :
    ¬ Nonempty (DihedralGroup 4 ≃* QuaternionGroup 2) ∧
    ∀ (n : ℕ) (hn : 4 ≤ n) (F F' : Family),
      Nonempty (F.carrier n hn ≃* F'.carrier n hn) → F = F' := by
  constructor
  · rintro ⟨e⟩
    have h := involutions_congr e
    have h1 := involutions_dihedral (n := 3) (by omega)
    have h2 := involutions_quaternion (n := 3) (by omega)
    have : 2 ^ (3 - 1) + 1 = 1 := h1.symm.trans (h.trans h2)
    omega
  · rintro n hn F F' ⟨e⟩
    have h := involutions_congr e
    have h1 := involutions_dihedral (n := n) (by omega)
    have h2 := involutions_quaternion (n := n) (by omega)
    have h3 := involutions_semidihedral (n := n) (by omega)
    have h4 := involutions_modular hn
    have N : 2 ^ (n - 1) = 2 * 2 ^ (n - 2) := by rw [← pow_succ']; congr 1; omega
    have big : 2 ^ 2 ≤ 2 ^ (n - 2) := Nat.pow_le_pow_right two_pos (by omega)
    cases F <;> cases F' <;> first
      | rfl
      | (exfalso
         first
           | (have := h1.symm.trans (h.trans h2); omega)
           | (have := h1.symm.trans (h.trans h3); omega)
           | (have := h1.symm.trans (h.trans h4); omega)
           | (have := h2.symm.trans (h.trans h1); omega)
           | (have := h2.symm.trans (h.trans h3); omega)
           | (have := h2.symm.trans (h.trans h4); omega)
           | (have := h3.symm.trans (h.trans h1); omega)
           | (have := h3.symm.trans (h.trans h2); omega)
           | (have := h3.symm.trans (h.trans h4); omega)
           | (have := h4.symm.trans (h.trans h1); omega)
           | (have := h4.symm.trans (h.trans h2); omega)
           | (have := h4.symm.trans (h.trans h3); omega))

end Arche.Lessons.PGroups.CyclicIndexModels
