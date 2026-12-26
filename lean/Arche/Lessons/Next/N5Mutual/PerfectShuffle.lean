import Arche.Lessons.Next.N5Mutual.Shuffle

/-! `nt.mutual.perfect-shuffle`: the perfect shuffle of `2m` cards is the multiplication by `2`
modulo `2m - 1`, and its inversions are counted. -/

namespace Arche.Lessons.Next.N5Mutual.PerfectShuffle

open Equiv Equiv.Perm Finset Shuffle

/-- The sign is `-1` to the number of inversions, for a permutation `R⁻¹C` of a set whose members
are numbered by `R`. -/
lemma sign_by_inversions {X : Type*} [Fintype X] [DecidableEq X] {N : ℕ} (R C : X ≃ Fin N) :
    sign (C.trans R.symm : Perm X) =
      (-1) ^ #{x : X × X | R x.1 < R x.2 ∧ C x.2 < C x.1} := by
  let σ : Perm (Fin N) := R.symm.trans C
  have rename : sign (C.trans R.symm : Perm X) = sign σ :=
    sign_eq_sign_of_equiv _ _ R (by intro x; simp [σ])
  have count : #{x : X × X | R x.1 < R x.2 ∧ C x.2 < C x.1} =
      #{x : Fin N × Fin N | x.1 < x.2 ∧ σ x.2 < σ x.1} := by
    refine card_equiv (R.prodCongr R) fun x => ?_
    rw [mem_filter, mem_filter]
    simp [σ]
  rw [rename, count, sign_eq_prod_prod_Iio]
  have each (j : Fin N) : (∏ i ∈ Iio j, if σ i < σ j then (1 : ℤˣ) else -1) =
      ∏ i, if i < j ∧ σ j < σ i then (-1 : ℤˣ) else 1 := by
    have e : Iio j = univ.filter (fun i => i < j) := by ext; simp
    rw [e, prod_filter]
    refine prod_congr rfl fun i _ => ?_
    by_cases h : i < j
    · have ne : σ i ≠ σ j := σ.injective.ne h.ne
      rcases lt_or_gt_of_ne ne with g | g
      · simp [h, g, g.not_gt]
      · simp [h, g, g.not_gt]
    · simp [h]
  simp_rw [each]
  rw [prod_comm, ← Fintype.prod_prod_type (fun x : Fin N × Fin N =>
    if x.1 < x.2 ∧ σ x.2 < σ x.1 then (-1 : ℤˣ) else 1), prod_ite, prod_const, prod_const_one,
    mul_one]

/-- The number of pairs `i < k` below `m`. -/
lemma pairs (m : ℕ) : #{x : Fin m × Fin m | x.1 < x.2} = m * (m - 1) / 2 := by
  rw [Fintype.card_product_filter_lt, Fintype.card_fin, Nat.choose_two_right]

/-- The rule of the shuffle: `x ↦ 2x` in the first half, `m + x ↦ 2x + 1` in the second. -/
def rule (m : ℕ) (x : Fin (2 * m)) : Fin (2 * m) :=
  if h : x.val < m then ⟨2 * x.val, by omega⟩ else ⟨2 * (x.val - m) + 1, by have := x.isLt; omega⟩

lemma rule_val (m : ℕ) (x : Fin (2 * m)) :
    (rule m x).val = if x.val < m then 2 * x.val else 2 * (x.val - m) + 1 := by
  unfold rule
  split <;> rfl

lemma rule_injective (m : ℕ) : Function.Injective (rule m) := by
  intro x y e
  have := congrArg Fin.val e
  rw [rule_val, rule_val] at this
  apply Fin.ext
  split at this <;> split at this <;> omega

/-- The perfect shuffle as a permutation of the places. -/
noncomputable def deal (m : ℕ) : Perm (Fin (2 * m)) :=
  Equiv.ofBijective (rule m) (Finite.injective_iff_bijective.mp (rule_injective m))

lemma deal_val (m : ℕ) (x : Fin (2 * m)) :
    (deal m x).val = if x.val < m then 2 * x.val else 2 * (x.val - m) + 1 := rule_val m x

/-- Step 1. The last card stays, and before the last place the shuffle doubles modulo `2m - 1`. -/
lemma doubling (m : ℕ) (x : Fin (2 * m)) :
    (x.val = 2 * m - 1 → (deal m x).val = 2 * m - 1) ∧
    (x.val < 2 * m - 1 → (deal m x).val < 2 * m - 1 ∧ (deal m x).val ≡ 2 * x.val [MOD 2 * m - 1]) := by
  have b := x.isLt
  rw [deal_val]
  constructor
  · intro e
    rw [ite_eq_right (by omega)]
    omega
  · intro l
    split
    · exact ⟨by omega, rfl⟩
    · refine ⟨by omega, ?_⟩
      have e : 2 * x.val = 2 * (x.val - m) + 1 + (2 * m - 1) := by omega
      rw [e]
      exact (Nat.add_modEq_right).symm

/-- Step 2. The crossing pairs are `x` in the first half and `m + y` in the second with `x > y`. -/
lemma crossings (m : ℕ) :
    #{x : Fin (2 * m) × Fin (2 * m) | x.1 < x.2 ∧ deal m x.2 < deal m x.1} = m * (m - 1) / 2 := by
  rw [← pairs m]
  symm
  refine card_bij (fun x _ => (⟨x.2.val, by omega⟩, ⟨m + x.1.val, by omega⟩)) ?_ ?_ ?_
  · rintro ⟨y, x⟩ h
    simp only [mem_filter, mem_univ, true_and, Fin.lt_def, deal_val] at h ⊢
    have := x.isLt
    rw [ite_eq_right (by omega), ite_eq_left (by omega)]
    omega
  · rintro ⟨y, x⟩ _ ⟨y', x'⟩ _ e
    simp only [Prod.mk.injEq, Fin.mk.injEq] at e
    ext <;> simp <;> omega
  · rintro ⟨a, b⟩ h
    simp only [mem_filter, mem_univ, true_and, Fin.lt_def, deal_val] at h
    have ha := a.isLt
    have hb := b.isLt
    obtain ⟨h₁, h₂⟩ := h
    -- two cards of the same half keep their order
    have first : a.val < m := by
      by_contra g
      rw [ite_eq_right (by omega), ite_eq_right g] at h₂
      omega
    have second : ¬ b.val < m := by
      intro g
      rw [ite_eq_left g, ite_eq_left first] at h₂
      omega
    rw [ite_eq_right second, ite_eq_left first] at h₂
    refine ⟨(⟨b.val - m, by omega⟩, ⟨a.val, first⟩), ?_, ?_⟩
    · simp only [mem_filter, mem_univ, true_and, Fin.lt_def]
      omega
    · ext <;> simp
      omega

lemma same_number (m : ℕ) (h : 1 ≤ m) : m * (m - 1) / 2 = ((2 * m - 1) ^ 2 - 1) / 8 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' h
  have e : (2 * (k + 1) - 1) ^ 2 - 1 = 4 * ((k + 1) * (k + 1 - 1)) := by
    rw [show 2 * (k + 1) - 1 = 2 * k + 1 by omega, Nat.add_sub_cancel,
      show (2 * k + 1) ^ 2 = 4 * ((k + 1) * k) + 1 by ring, Nat.add_sub_cancel]
  rw [e]
  omega

/-- The places before the last one are the classes modulo `n = 2m - 1`. -/
def early (m n : ℕ) [NeZero n] (e : 2 * m = n + 1) : {x : Fin (2 * m) // x.val < n} ≃ ZMod n where
  toFun x := (x.val.val : ZMod n)
  invFun z := ⟨⟨z.val, by have := z.val_lt; omega⟩, z.val_lt⟩
  left_inv x := by
    apply Subtype.ext
    apply Fin.ext
    exact ZMod.val_cast_of_lt x.2
  right_inv z := ZMod.natCast_zmod_val z

/-- Step 3. The sign of the shuffle is the sign of the multiplication by `2` modulo `n`. -/
lemma sign_deal (m n : ℕ) [NeZero n] (e : 2 * m = n + 1) (h : IsUnit ((2 : ℤ) : ZMod n)) :
    sign (deal m) = sign (mulBy n 2 h) := by
  have n' : 2 * m - 1 = n := by omega
  have stay (x : Fin (2 * m)) : (deal m x).val < n ↔ x.val < n := by
    have d := doubling m x
    have := x.isLt
    rw [n'] at d
    constructor
    · intro l
      by_contra g
      have := d.1 (by omega)
      omega
    · exact fun l => (d.2 l).1
  have last (x : Fin (2 * m)) (moved : deal m x ≠ x) : x.val < n := by
    by_contra g
    have b := x.isLt
    have := (doubling m x).1 (by omega)
    exact moved (Fin.ext (by omega))
  rw [← sign_subtypePerm (deal m) (p := fun x => x.val < n) stay last]
  refine sign_eq_sign_of_equiv _ _ (early m n e) fun x => ?_
  have d := ((doubling m x.val).2 (by have := x.2; omega)).2
  rw [n', ← ZMod.natCast_eq_natCast_iff] at d
  change (((deal m x.val).val : ℕ) : ZMod n) = ((2 : ℤ) : ZMod n) * (x.val.val : ZMod n)
  rw [d]
  push_cast
  rfl

/-- Part (c), from the two ways to find the sign of the shuffle. -/
lemma symbol_two (n : ℕ) (o : Odd n) : jacobiSym 2 n = (-1) ^ ((n ^ 2 - 1) / 8) := by
  have : NeZero n := ⟨by rintro rfl; exact absurd o (by decide)⟩
  obtain ⟨k, hk⟩ := o
  have e : 2 * (k + 1) = n + 1 := by omega
  have co : IsCoprime (2 : ℤ) (n : ℤ) := ⟨-k, 1, by rw [hk]; push_cast; ring⟩
  have u := unit_of_coprime co
  have inv := sign_by_inversions (Equiv.refl _) (deal (k + 1))
  have cross : #{x : Fin (2 * (k + 1)) × Fin (2 * (k + 1)) |
      Equiv.refl _ x.1 < Equiv.refl _ x.2 ∧ deal (k + 1) x.2 < deal (k + 1) x.1} =
      (n ^ 2 - 1) / 8 := by
    refine (crossings (k + 1)).trans ?_
    rw [same_number _ (by omega), show 2 * (k + 1) - 1 = n by omega]
  rw [cross] at inv
  have s : sign (deal (k + 1)) = (-1) ^ ((n ^ 2 - 1) / 8) := inv
  rw [← sign_mulBy n ⟨k, hk⟩ 2 u, ← sign_deal (k + 1) n e u, s]
  push_cast
  rfl

/-- nt.mutual.perfect-shuffle.proof. The perfect shuffle of `2m` cards (`deal m`), with `n = 2m - 1`:
its two rules, the doubling modulo `n`, the number of crossing pairs, and the value of `(2/n)`. -/
theorem perfectShuffle :
    (∀ m : ℕ, 1 ≤ m →
      -- the rule of the shuffle
      (∀ (x : ℕ) (h : x < m), (deal m ⟨x, by omega⟩).val = 2 * x ∧
        (deal m ⟨m + x, by omega⟩).val = 2 * x + 1) ∧
      -- (a)
      (∀ x : Fin (2 * m), (x.val = 2 * m - 1 → deal m x = x) ∧
        (x.val < 2 * m - 1 → (deal m x).val < 2 * m - 1 ∧
          (deal m x).val ≡ 2 * x.val [MOD 2 * m - 1])) ∧
      -- (b)
      #{x : Fin (2 * m) × Fin (2 * m) | x.1 < x.2 ∧ deal m x.2 < deal m x.1} = m * (m - 1) / 2 ∧
      m * (m - 1) / 2 = ((2 * m - 1) ^ 2 - 1) / 8) ∧
    -- (c)
    ∀ n : ℕ, Odd n → jacobiSym 2 n = (-1) ^ ((n ^ 2 - 1) / 8) := by
  refine ⟨fun m h => ⟨fun x l => ?_, fun x => ?_, crossings m, same_number m h⟩, symbol_two⟩
  · rw [deal_val, deal_val]
    dsimp only
    rw [ite_eq_left l, ite_eq_right (by omega)]
    omega
  · have d := doubling m x
    exact ⟨fun e => Fin.ext ((d.1 e).trans e.symm), d.2⟩

/-- nt.mutual.perfect-shuffle.proof, the example of `54` cards. -/
theorem fiftyFour :
    #{x : Fin (2 * 27) × Fin (2 * 27) | x.1 < x.2 ∧ deal 27 x.2 < deal 27 x.1} = 351 ∧
    27 * 26 / 2 = 351 ∧ Odd 351 ∧ Nat.Prime 53 ∧ ¬ IsSquare (2 : ZMod 53) := by
  refine ⟨crossings 27, by norm_num, by decide, by norm_num, ?_⟩
  have s := symbol_two 53 (by decide)
  rw [show (53 ^ 2 - 1) / 8 = 351 by norm_num, Odd.neg_one_pow (by decide)] at s
  simpa using ZMod.nonsquare_of_jacobiSym_eq_neg_one s

/-- nt.mutual.perfect-shuffle.proof: the theorem `perfectShuffle` for every `m ≥ 1` and every odd `n`,
and the example `fiftyFour`. -/
theorem perfectShuffleAndExample : type_of% perfectShuffle ∧ type_of% fiftyFour :=
  ⟨perfectShuffle, fiftyFour⟩

end Arche.Lessons.Next.N5Mutual.PerfectShuffle
