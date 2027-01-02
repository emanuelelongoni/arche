import Arche.Lessons.Next.N11Portraits.Shared
import Arche.Lessons.PGroups.UniqueInvolution

/-!
# One question after the reversal

Certificate for `grp.portrait.reversed-half.proof`.  Half of the group consists of the powers of
`a`, and `b` outside turns `a` round.  Mathlib's `DihedralGroup m` is `D_m`, its `QuaternionGroup n`
is `Dic_n`, and `D_∞` is the group `Dinf` of the maps `x ↦ ±x + b` of the whole numbers.  An
element of infinite order has `orderOf a = 0`.
-/

set_option autoImplicit false

namespace Arche.Lessons.Next.N11Portraits.ReversedHalf

open Subgroup Shared

/-- `G` is dicyclic of order `4n` (`grp.zoo.dicn`). -/
def IsDicyclic (n : ℕ) (G : Type*) [Group G] : Prop :=
  Nat.card G = 4 * n ∧ ∃ a b : G, closure {a, b} = ⊤ ∧ orderOf a = 2 * n ∧ orderOf b = 4 ∧
    b * a * b⁻¹ = a⁻¹

section

variable {G : Type*} [Group G] {a b : G}

/-- An element outside `⟨a⟩` is `aⁱb`. -/
theorem outside (hi : (zpowers a).index = 2) (hb : b ∉ zpowers a) {g : G} (hg : g ∉ zpowers a) :
    ∃ i : ℤ, g = a ^ i * b := by
  have : g * b⁻¹ ∈ zpowers a :=
    (mul_mem_iff_of_index_two hi).2 (by simp [hg, hb])
  obtain ⟨i, h⟩ := this
  exact ⟨i, by simp only at h; rw [h, inv_mul_cancel_right]⟩

theorem not_mem (hb : b ∉ zpowers a) (i : ℤ) : a ^ i * b ∉ zpowers a := fun h =>
  hb ((mul_mem_cancel_left (zpow_mem_zpowers a i)).1 h)

theorem generate (hi : (zpowers a).index = 2) (hb : b ∉ zpowers a) : closure {a, b} = ⊤ := by
  rw [eq_top_iff']
  intro g
  have ma : a ∈ closure {a, b} := subset_closure (by simp)
  have mb : b ∈ closure {a, b} := subset_closure (by simp)
  by_cases hg : g ∈ zpowers a
  · exact zpowers_le.2 ma hg
  · obtain ⟨i, rfl⟩ := outside hi hb hg
    exact mul_mem (zpow_mem ma i) mb

theorem conj_power (h : b * a * b⁻¹ = a⁻¹) (i : ℤ) : b * a ^ i * b⁻¹ = a ^ (-i) := by
  rw [← conj_zpow, h, inv_zpow, zpow_neg]

/-- Step 1: `b²` is a power of `a`. -/
theorem square_mem (hi : (zpowers a).index = 2) : ∃ k : ℤ, b ^ 2 = a ^ k := by
  have : b ^ 2 ∈ zpowers a := by
    by_cases hb : b ∈ zpowers a
    · exact pow_mem hb 2
    by_contra hs
    -- if `b²` were in `b⟨a⟩`, then `b` would be in `⟨a⟩`
    have : (zpowers a).Normal := normal_of_index_eq_two hi
    obtain ⟨i, hk⟩ := outside hi hb hs
    exact hb ⟨i, (mul_right_cancel (b := b) (by rw [← sq, hk])).symm⟩
  obtain ⟨k, hk⟩ := this
  exact ⟨k, hk.symm⟩

/-- Step 1: `a^k = b²` is equal to its inverse. -/
theorem square_inverse (h : b * a * b⁻¹ = a⁻¹) {k : ℤ} (hk : b ^ 2 = a ^ k) :
    a ^ k = a ^ (-k) ∧ a ^ (2 * k) = 1 ∧ b ^ 4 = 1 := by
  have e : a ^ k = a ^ (-k) := by
    rw [← conj_power h k, ← hk]; group
  have e2 : a ^ (2 * k) = 1 := by
    rw [two_mul, zpow_add]; nth_rw 1 [e]; rw [zpow_neg, inv_mul_cancel]
  exact ⟨e, e2, by rw [show 4 = 2 * 2 from rfl, pow_mul, hk, ← zpow_natCast, ← zpow_mul, mul_comm]
                   exact e2⟩

/-- Part (a). -/
theorem part_a (hi : (zpowers a).index = 2) (h : b * a * b⁻¹ = a⁻¹) :
    b ^ 4 = 1 ∧ (orderOf a = 0 → b ^ 2 = 1) ∧ (Odd (orderOf a) → b ^ 2 = 1) ∧
      ∀ n, 0 < n → orderOf a = 2 * n → b ^ 2 = 1 ∨ b ^ 2 = a ^ n := by
  obtain ⟨k, hk⟩ := square_mem (b := b) hi
  obtain ⟨-, e2, e4⟩ := square_inverse h hk
  have dvd := orderOf_dvd_iff_zpow_eq_one.2 e2
  refine ⟨e4, fun h0 => ?_, fun odd => ?_, fun n hn ho => ?_⟩
  · rw [h0, Nat.cast_zero, zero_dvd_iff] at dvd
    rw [hk, show k = 0 by omega, zpow_zero]
  · have : (orderOf a : ℤ) ∣ k := by
      refine IsCoprime.dvd_of_dvd_mul_left ?_ dvd
      exact_mod_cast Nat.isCoprime_iff_coprime.2 odd.coprime_two_right
    rw [hk, orderOf_dvd_iff_zpow_eq_one.1 this]
  · rw [ho] at dvd
    push_cast at dvd
    obtain ⟨l, rfl⟩ := Int.dvd_of_mul_dvd_mul_left two_ne_zero dvd
    have full : a ^ (2 * n : ℤ) = 1 := by
      rw [show (2 * n : ℤ) = ((2 * n : ℕ) : ℤ) by push_cast; ring, zpow_natCast, ← ho,
        pow_orderOf_eq_one]
    rw [hk]
    rcases Int.even_or_odd' l with ⟨j, rfl | rfl⟩
    · left
      rw [show (n : ℤ) * (2 * j) = 2 * n * j by ring, zpow_mul, full, one_zpow]
    · right
      rw [show (n : ℤ) * (2 * j + 1) = 2 * n * j + n by ring, zpow_add, zpow_mul, full, one_zpow,
        one_mul, zpow_natCast]

/-- Step 2: `(aⁱb)² = b²`. -/
theorem square_outside (h : b * a * b⁻¹ = a⁻¹) (i : ℤ) : (a ^ i * b) ^ 2 = b ^ 2 :=
  calc (a ^ i * b) ^ 2 = a ^ i * (b * a ^ i * b⁻¹) * b ^ 2 := by simp [sq, mul_assoc]
    _ = b ^ 2 := by rw [conj_power h, ← zpow_add]; simp

/-- Part (d), first sentence. -/
theorem same_square (hi : (zpowers a).index = 2) (hb : b ∉ zpowers a) (h : b * a * b⁻¹ = a⁻¹)
    {g : G} (hg : g ∉ zpowers a) : g ^ 2 = b ^ 2 := by
  obtain ⟨i, rfl⟩ := outside hi hb hg
  exact square_outside h i

theorem order_two (h2 : b ^ 2 = 1) (hb : b ∉ zpowers a) : orderOf b = 2 :=
  orderOf_eq_prime h2 fun e => hb (e ▸ one_mem _)

/-- Step 3, for every order: `ab` and `b` are two involutions with the product `a`. -/
theorem dihedral (hi : (zpowers a).index = 2) (hb : b ∉ zpowers a) (h : b * a * b⁻¹ = a⁻¹)
    (h2 : b ^ 2 = 1) : Nonempty (G ≃* DihedralGroup (orderOf a)) := by
  have hab : a * b ∉ zpowers a := by simpa using not_mem hb 1
  have o1 : orderOf (a * b) = 2 := order_two ((same_square hi hb h hab).trans h2) hab
  have product : a * b * b = a := by rw [mul_assoc, ← sq, h2, mul_one]
  have gen : closure {a * b, b} = ⊤ := by
    rw [eq_top_iff, ← generate hi hb, closure_le]
    have m1 : a * b ∈ closure {a * b, b} := subset_closure (by simp)
    have m2 : b ∈ closure {a * b, b} := subset_closure (by simp)
    rintro _ (rfl | rfl)
    · have := mul_mem m1 m2
      rwa [product] at this
    · exact m2
  obtain ⟨e, -⟩ := two_involutions product o1 (order_two h2 hb) gen
  exact ⟨e.symm⟩

/-- Step 3, infinite order: `aⁱ ↦ (x ↦ x + i)` and `aⁱb ↦ (x ↦ -x + i)` is an isomorphism onto
`D_∞`. -/
theorem infinite (hi : (zpowers a).index = 2) (hb : b ∉ zpowers a) (h : b * a * b⁻¹ = a⁻¹)
    (h2 : b ^ 2 = 1) (h0 : orderOf a = 0) :
    ∃ e : G ≃* Dinf, ∀ i : ℤ, e (a ^ i) = affine 1 i ∧ e (a ^ i * b) = affine (-1) i := by
  have bb : b * b = 1 := by rw [← sq, h2]
  have slide (i : ℤ) : b * a ^ i = a ^ (-i) * b := by rw [← conj_power h]; group
  have inj {i j : ℤ} (e : a ^ i = a ^ j) : i = j :=
    injective_zpow_iff_not_isOfFinOrder.2 (orderOf_eq_zero_iff.1 h0) e
  -- the normal form: `g = aⁱ` or `g = aⁱb`, for exactly one `i`
  let f (p : ℤˣ × ℤ) : G := a ^ p.2 * if p.1 = 1 then 1 else b
  have f1 (i) : f (1, i) = a ^ i := by simp [f]
  have f2 (i) : f (-1, i) = a ^ i * b := by simp [f]
  let F : Dinf → G := fun g => f (if (g : Equiv.Perm ℤ) 1 - (g : Equiv.Perm ℤ) 0 = 1 then 1 else -1,
    (g : Equiv.Perm ℤ) 0)
  have Fa (ε i) : F (affine ε i) = f (ε, i) := by
    rcases Int.units_eq_one_or ε with rfl | rfl <;> simp [F]
  have mul (g k : Dinf) : F (g * k) = F g * F k := by
    obtain ⟨ε, i, rfl⟩ := eq_affine g
    obtain ⟨δ, j, rfl⟩ := eq_affine k
    rw [affine_mul, Fa, Fa, Fa]
    rcases Int.units_eq_one_or ε with rfl | rfl <;> rcases Int.units_eq_one_or δ with rfl | rfl
    · simp only [mul_one, f1, Units.val_one, one_mul, zpow_add]
    · simp only [one_mul, f1, f2, Units.val_one, zpow_add, mul_assoc]
    · simp only [mul_one, f1, f2, Units.val_neg, Units.val_one, neg_one_mul]
      rw [mul_assoc, slide, ← mul_assoc, zpow_add]
    · simp only [neg_mul_neg, mul_one, f1, f2, Units.val_neg, Units.val_one, neg_one_mul]
      rw [mul_assoc, ← mul_assoc b, slide, mul_assoc, bb, mul_one, zpow_add]
  have injective : Function.Injective F := by
    intro g k e
    obtain ⟨ε, i, rfl⟩ := eq_affine g
    obtain ⟨δ, j, rfl⟩ := eq_affine k
    rw [Fa, Fa] at e
    rcases Int.units_eq_one_or ε with rfl | rfl <;> rcases Int.units_eq_one_or δ with rfl | rfl <;>
      simp only [f1, f2] at e
    · rw [inj e]
    · exact (not_mem hb j (e ▸ zpow_mem_zpowers a i)).elim
    · exact (not_mem hb i (e ▸ zpow_mem_zpowers a j)).elim
    · rw [inj (mul_right_cancel e)]
  have surjective : Function.Surjective F := by
    intro g
    by_cases hg : g ∈ zpowers a
    · obtain ⟨i, rfl⟩ := hg
      exact ⟨affine 1 i, by rw [Fa, f1]⟩
    · obtain ⟨i, rfl⟩ := outside hi hb hg
      exact ⟨affine (-1) i, by rw [Fa, f2]⟩
  let E := MulEquiv.ofBijective (MonoidHom.mk' F mul) ⟨injective, surjective⟩
  refine ⟨E.symm, fun i => ⟨?_, ?_⟩⟩
  · rw [MulEquiv.symm_apply_eq]; exact ((Fa 1 i).trans (f1 i)).symm
  · rw [MulEquiv.symm_apply_eq]; exact ((Fa (-1) i).trans (f2 i)).symm

theorem card_group (hi : (zpowers a).index = 2) : Nat.card G = 2 * orderOf a := by
  rw [← (zpowers a).index_mul_card, hi, Nat.card_zpowers]

/-- Step 4: if `b² ≠ e`, then `|a| = 2n`, `b² = aⁿ`, and `a`, `b` are a standard pair. -/
theorem dicyclic (hi : (zpowers a).index = 2) (hb : b ∉ zpowers a) (h : b * a * b⁻¹ = a⁻¹)
    (h2 : b ^ 2 ≠ 1) :
    ∃ n, 0 < n ∧ orderOf a = 2 * n ∧ b ^ 2 = a ^ n ∧ IsDicyclic n G ∧
      Nonempty (G ≃* QuaternionGroup n) := by
  obtain ⟨b4, a0, a1, a2⟩ := part_a hi h
  have pos : orderOf a ≠ 0 := fun e => h2 (a0 e)
  obtain ⟨n, hn⟩ : Even (orderOf a) := Nat.not_odd_iff_even.1 fun e => h2 (a1 e)
  rw [← two_mul] at hn
  have npos : 0 < n := by omega
  have square := (a2 n npos hn).resolve_left h2
  have card : Nat.card G = 4 * n := by rw [card_group hi, hn]; ring
  have ob : orderOf b = 4 := orderOf_eq_prime_pow (p := 2) (n := 1) (by simpa using h2) b4
  have : Finite G := Nat.finite_of_card_ne_zero (by omega)
  have : NeZero n := ⟨npos.ne'⟩
  exact ⟨n, npos, hn, square, ⟨card, a, b, generate hi hb, hn, ob, h⟩,
    PGroups.UniqueInvolution.model a b hn square h hb card⟩

/-- `aⁿ` is the only element of order `2` in `⟨a⟩`, if `a` has order `2n`. -/
theorem in_half {n : ℕ} (hn : 0 < n) (ho : orderOf a = 2 * n) (g : G) :
    g ∈ zpowers a ∧ orderOf g = 2 ↔ g = a ^ n := by
  have order : orderOf (a ^ n) = 2 := by
    rw [orderOf_pow_of_dvd hn.ne' (ho ▸ Dvd.intro_left 2 rfl), ho, Nat.mul_div_cancel _ hn]
  constructor
  · rintro ⟨⟨i, rfl⟩, h2⟩
    simp only at h2 ⊢
    have e : a ^ (2 * i) = 1 := by
      rw [mul_comm, zpow_mul, zpow_ofNat, ← h2, pow_orderOf_eq_one]
    have dvd := orderOf_dvd_iff_zpow_eq_one.2 e
    rw [ho] at dvd
    push_cast at dvd
    obtain ⟨l, rfl⟩ := Int.dvd_of_mul_dvd_mul_left two_ne_zero dvd
    have hs : (a ^ n) ^ 2 = 1 := by rw [← order, pow_orderOf_eq_one]
    rw [zpow_mul, zpow_natCast] at h2 ⊢
    rcases Int.even_or_odd' l with ⟨j, rfl | rfl⟩
    · rw [zpow_mul, zpow_ofNat, hs, one_zpow, orderOf_one] at h2
      omega
    · rw [zpow_add, zpow_mul, zpow_ofNat, hs, one_zpow, one_mul, zpow_one]
  · rintro rfl
    exact ⟨npow_mem_zpowers a n, order⟩

/-- Step 5: if `b² = e`, there are `2n + 1` elements of order `2`. -/
theorem count_dihedral (hi : (zpowers a).index = 2) (hb : b ∉ zpowers a) (h : b * a * b⁻¹ = a⁻¹)
    (h2 : b ^ 2 = 1) {n : ℕ} (hn : 0 < n) (ho : orderOf a = 2 * n) :
    {g : G | orderOf g = 2}.ncard = 2 * n + 1 := by
  have card : Nat.card G = 2 * (2 * n) := by rw [card_group hi, ho]
  have : Finite G := Nat.finite_of_card_ne_zero (by omega)
  have e : {g : G | orderOf g = 2} = insert (a ^ n) ((zpowers a : Set G)ᶜ) := by
    ext g
    simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_compl_iff, SetLike.mem_coe]
    rw [← in_half hn ho g]
    constructor
    · intro hg; tauto
    · rintro (hg | hg)
      · exact hg.2
      · exact order_two ((same_square hi hb h hg).trans h2) hg
  have size : (zpowers a : Set G).ncard = 2 * n := by
    rw [← ho, ← Nat.card_zpowers a]; rfl
  have compl := Set.ncard_add_ncard_compl (zpowers a : Set G)
  rw [e, Set.ncard_insert_of_notMem (by simp)]
  omega

/-- Step 5: if `b² ≠ e`, there is one element of order `2`. -/
theorem count_dicyclic (hi : (zpowers a).index = 2) (hb : b ∉ zpowers a) (h : b * a * b⁻¹ = a⁻¹)
    (h2 : b ^ 2 ≠ 1) {n : ℕ} (hn : 0 < n) (ho : orderOf a = 2 * n) :
    {g : G | orderOf g = 2}.ncard = 1 := by
  rw [Set.ncard_eq_one]
  refine ⟨a ^ n, Set.ext fun g => ?_⟩
  rw [Set.mem_ofPred_eq, Set.mem_singleton_iff, ← in_half hn ho g]
  refine ⟨fun hg => ⟨?_, hg⟩, fun hg => hg.2⟩
  by_contra out
  exact h2 (by rw [← same_square hi hb h out, ← hg, pow_orderOf_eq_one])

end

/-- `D_{2n}` has elements `a`, `b` as assumed. -/
theorem dihedral_pair (n : ℕ) (hn : 0 < n) :
    let a : DihedralGroup (2 * n) := .r 1
    let b : DihedralGroup (2 * n) := .sr 0
    (zpowers a).index = 2 ∧ b ∉ zpowers a ∧ b * a * b⁻¹ = a⁻¹ ∧ b ^ 2 = 1 ∧ orderOf a = 2 * n := by
  intro a b
  have ho : orderOf a = 2 * n := DihedralGroup.orderOf_r_one
  refine ⟨?_, ?_, by simp [a, b], by simp [b, sq], ho⟩
  · have := (zpowers a).index_mul_card
    rw [Nat.card_zpowers, ho, DihedralGroup.nat_card] at this
    exact Nat.eq_of_mul_eq_mul_right (by omega) this
  · rintro ⟨i, h⟩
    simp only [a, b, DihedralGroup.r_one_zpow] at h
    cases h

/-- `Dic_n` has elements `a`, `b` as assumed. -/
theorem dicyclic_pair (n : ℕ) (hn : 0 < n) :
    let a : QuaternionGroup n := .a 1
    let b : QuaternionGroup n := .xa 0
    (zpowers a).index = 2 ∧ b ∉ zpowers a ∧ b * a * b⁻¹ = a⁻¹ ∧ b ^ 2 ≠ 1 ∧ orderOf a = 2 * n := by
  intro a b
  have : NeZero n := ⟨hn.ne'⟩
  have ho : orderOf a = 2 * n := QuaternionGroup.orderOf_a_one
  refine ⟨?_, ?_, ?_, ?_, ho⟩
  · have := (zpowers a).index_mul_card
    rw [Nat.card_zpowers, ho, Nat.card_eq_fintype_card, QuaternionGroup.card] at this
    exact Nat.eq_of_mul_eq_mul_right (by omega : 0 < 2 * n) (by linarith)
  · rintro ⟨i, h⟩
    have key : ∀ i : ℤ, ∃ j, a ^ i = QuaternionGroup.a j := by
      intro i
      induction i with
      | zero => exact ⟨0, by simp⟩
      | succ i ih => obtain ⟨j, hj⟩ := ih; exact ⟨j + 1, by rw [zpow_add_one, hj]; simp [a]⟩
      | pred i ih =>
        obtain ⟨j, hj⟩ := ih
        exact ⟨j - 1, by rw [zpow_sub_one, hj, mul_inv_eq_iff_eq_mul]; simp [a]⟩
    obtain ⟨j, hj⟩ := key i
    simp only at h
    rw [hj] at h
    exact nomatch (h : QuaternionGroup.a j = QuaternionGroup.xa 0)
  · rw [mul_inv_eq_iff_eq_mul, eq_inv_mul_iff_mul_eq]
    simp [a, b]
  · intro e
    have h4 : orderOf b = 4 := QuaternionGroup.orderOf_xa 0
    have := orderOf_dvd_of_pow_eq_one e
    rw [h4] at this
    omega

/-- `grp.portrait.reversed-half.proof`: parts (a), (b), (c) and (d). -/
theorem reversed_half :
    (∀ (G : Type*) [Group G] (a b : G), (zpowers a).index = 2 → b ∉ zpowers a →
      b * a * b⁻¹ = a⁻¹ →
      -- (a)
      (b ^ 4 = 1 ∧ (orderOf a = 0 → b ^ 2 = 1) ∧ (Odd (orderOf a) → b ^ 2 = 1) ∧
        ∀ n, 0 < n → orderOf a = 2 * n → b ^ 2 = 1 ∨ b ^ 2 = a ^ n) ∧
      -- (b)
      (b ^ 2 = 1 → (∀ m, 0 < m → orderOf a = m → Nonempty (G ≃* DihedralGroup m)) ∧
        (orderOf a = 0 → Nonempty (G ≃* Dinf))) ∧
      -- (c)
      (b ^ 2 ≠ 1 → ∃ n, 0 < n ∧ orderOf a = 2 * n ∧ IsDicyclic n G ∧
        Nonempty (G ≃* QuaternionGroup n)) ∧
      -- (d), the squares
      ∀ g, g ∉ zpowers a → g ^ 2 = b ^ 2) ∧
    -- the smallest cases in the conventions
    (Nat.card (DihedralGroup 1) = 2 ∧ IsKleinFour (DihedralGroup 2) ∧
      IsCyclic (QuaternionGroup 1) ∧ Nat.card (QuaternionGroup 1) = 4) ∧
    -- (d), the elements of order two
    ∀ n, 0 < n → {g : DihedralGroup (2 * n) | orderOf g = 2}.ncard = 2 * n + 1 ∧
      {g : QuaternionGroup n | orderOf g = 2}.ncard = 1 ∧
      IsEmpty (DihedralGroup (2 * n) ≃* QuaternionGroup n) := by
  refine ⟨fun G _ a b hi hb h => ⟨part_a hi h, fun h2 => ⟨?_, fun h0 => ?_⟩, fun h2 => ?_,
    fun g hg => same_square hi hb h hg⟩, ⟨DihedralGroup.nat_card, inferInstance,
    QuaternionGroup.quaternionGroup_one_isCyclic, ?_⟩, fun n hn => ?_⟩
  · rintro m - rfl
    exact dihedral hi hb h h2
  · obtain ⟨e, -⟩ := infinite hi hb h h2 h0
    exact ⟨e⟩
  · obtain ⟨n, h1, h3, -, h4, h5⟩ := dicyclic hi hb h h2
    exact ⟨n, h1, h3, h4, h5⟩
  · rw [Nat.card_eq_fintype_card, QuaternionGroup.card]
  · obtain ⟨i1, o1, c1, s1, a1⟩ := dihedral_pair n hn
    obtain ⟨i2, o2, c2, s2, a2⟩ := dicyclic_pair n hn
    have n1 := count_dihedral i1 o1 c1 s1 hn a1
    have n2 := count_dicyclic i2 o2 c2 s2 hn a2
    refine ⟨n1, n2, ⟨fun e => ?_⟩⟩
    have same : e '' {g | orderOf g = 2} = {g | orderOf g = 2} := by
      ext g
      constructor
      · rintro ⟨k, hk, rfl⟩
        exact (MulEquiv.orderOf_eq e k).trans hk
      · intro hg
        exact ⟨e.symm g, (MulEquiv.orderOf_eq e.symm g).trans hg, e.apply_symm_apply g⟩
    have := Set.ncard_image_of_injective {g | orderOf g = 2} e.injective
    rw [same, n1, n2] at this
    omega

end Arche.Lessons.Next.N11Portraits.ReversedHalf
