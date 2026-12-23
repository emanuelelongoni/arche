import Arche.Lessons.Nonstandard.Shared
import Mathlib.Data.Set.Card
import Mathlib.Algebra.Order.Floor.Semiring

/-!
The number of elements of an internal subset of `{1, …, H}`: it does not depend on the sequence of
sets that represents the internal set, it is additive, and for an interval it is known up to `1`.
-/

open Filter
open Arche.Lessons.Nonstandard.Shared
namespace Arche.Lessons.Nonstandard.LoebCount
noncomputable section

variable {U : Ultrafilter ℕ}

/-! ### Representatives -/

/-- If `[Aₙ]` is empty, almost all `Aₙ` are empty: otherwise choose a point in almost every `Aₙ`. -/
lemma empty_rep {A : ℕ → Set ℝ} (h : Represents A (∅ : Set (Hyper U))) :
    ∀ᶠ n in (U : Filter ℕ), A n = ∅ := by
  classical
  by_contra hc
  have h1 : ∀ᶠ n in (U : Filter ℕ), (A n).Nonempty :=
    (Ultrafilter.eventually_not.mpr hc).mono fun n hn => Set.ne_empty_iff_nonempty.mp hn
  let a : ℕ → ℝ := fun n => if h : (A n).Nonempty then h.choose else 0
  refine (h a).mpr (h1.mono fun n hn => ?_)
  simp only [a, dite_eq_left hn]; exact hn.choose_spec

lemma subset_rep {A B : ℕ → Set ℝ} {S T : Set (Hyper U)} (hA : Represents A S)
    (hB : Represents B T) (h : S ⊆ T) : ∀ᶠ n in (U : Filter ℕ), A n ⊆ B n := by
  have h1 := hA.inter hB.compl
  rw [← Set.sdiff_eq, Set.sdiff_eq_empty.mpr h] at h1
  exact (empty_rep h1).mono fun n hn => Set.sdiff_eq_empty.mp hn

lemma disjoint_rep {A B : ℕ → Set ℝ} {S T : Set (Hyper U)} (hA : Represents A S)
    (hB : Represents B T) (h : Disjoint S T) : ∀ᶠ n in (U : Filter ℕ), Disjoint (A n) (B n) := by
  have h1 := hA.inter hB
  rw [h.inter_eq] at h1
  exact (empty_rep h1).mono fun n hn => Set.disjoint_iff_inter_eq_empty.mpr hn

/-- Two sequences that represent the same internal set are equal for almost all `n`. -/
lemma eq_rep {A B : ℕ → Set ℝ} {S : Set (Hyper U)} (hA : Represents A S) (hB : Represents B S) :
    ∀ᶠ n in (U : Filter ℕ), A n = B n :=
  ((subset_rep hA hB le_rfl).and (subset_rep hB hA le_rfl)).mono fun _ hn => hn.1.antisymm hn.2

/-! ### The number of elements -/

/-- `|A| = [|Aₙ|]`, with any representatives `Aₙ` (`card_eq`), and `0` if `A` is not internal. -/
def card (S : Set (Hyper U)) : Hyper U :=
  open Classical in if h : Shared.Internal S then mk fun n => ((h.choose n).ncard : ℝ) else 0

/-- `|A|` does not depend on the representatives. -/
theorem card_eq {A : ℕ → Set ℝ} {S : Set (Hyper U)} (hA : Represents A S) :
    card S = mk fun n => ((A n).ncard : ℝ) := by
  have h : Shared.Internal S := ⟨A, hA⟩
  rw [card, dite_eq_left h]
  exact mk_eq.mpr ((eq_rep h.choose_spec hA).mono fun n hn => by rw [hn])

/-- `|A| ∈ *ℕ`. -/
lemma card_mem {S : Set (Hyper U)} (hS : Shared.Internal S) : card S ∈ starNat := by
  obtain ⟨A, hA⟩ := hS
  rw [card_eq hA]; exact mk_nat _

/-- `{1, …, m}` as a set of real numbers. -/
def upto (m : ℕ) : Set ℝ := (fun k : ℕ => (k : ℝ)) '' Set.Icc 1 m

lemma finite_upto (m : ℕ) : (upto m).Finite := (Set.finite_Icc 1 m).image _
lemma ncard_upto (m : ℕ) : (upto m).ncard = m := by
  rw [upto, Set.ncard_image_of_injective _ Nat.cast_injective, ← Finset.coe_Icc,
    Set.ncard_coe_finset, Nat.card_Icc, Nat.add_sub_cancel]

/-- `Ω = {1, 2, …, H} ⊆ *ℕ`. -/
def Omega (H : Hyper U) : Set (Hyper U) := {k | k ∈ starNat ∧ 1 ≤ k ∧ k ≤ H}

lemma omega_rep (h : ℕ → ℕ) :
    Represents (fun n => upto (h n)) (Omega (mk fun n => (h n : ℝ)) : Set (Hyper U)) := fun a => by
  refine (and_congr mem_star (and_congr (mk_le (a := fun _ => 1)) mk_le)).trans ?_
  rw [← eventually_and, ← eventually_and]
  refine eventually_congr (Eventually.of_forall fun n => ⟨?_, ?_⟩)
  · rintro ⟨⟨k, hk⟩, h1, h2⟩
    rw [← hk] at h1 h2
    exact ⟨k, ⟨Nat.one_le_cast.mp h1, Nat.cast_le.mp h2⟩, hk⟩
  · rintro ⟨k, ⟨h1, h2⟩, hk⟩
    exact ⟨⟨k, hk⟩, by rw [← hk]; exact Nat.one_le_cast.mpr h1,
      by rw [← hk]; exact Nat.cast_le.mpr h2⟩

lemma internal_omega {H : Hyper U} (hH : H ∈ starNat) : Shared.Internal (Omega H) := by
  obtain ⟨h, rfl⟩ := exists_nat_rep hH
  exact ⟨_, omega_rep h⟩

lemma card_omega {H : Hyper U} (hH : H ∈ starNat) : card (Omega H) = H := by
  obtain ⟨h, rfl⟩ := exists_nat_rep hH
  simp only [card_eq (omega_rep h), ncard_upto]

lemma card_empty : card (∅ : Set (Hyper U)) = 0 := by
  rw [card_eq (A := fun _ => ∅) fun a =>
    iff_of_false (Set.notMem_empty _) fun h => h.exists.choose_spec]
  simp only [Set.ncard_empty, Nat.cast_zero]; rfl

lemma card_nonneg {S : Set (Hyper U)} (hS : Shared.Internal S) : 0 ≤ card S := by
  obtain ⟨A, hA⟩ := hS
  rw [card_eq hA]
  exact mk_le.mpr (Eventually.of_forall fun n => Nat.cast_nonneg _)

/-- Almost all `Aₙ` are finite. -/
lemma finite_rep {H : Hyper U} (hH : H ∈ starNat) {A : ℕ → Set ℝ} {S : Set (Hyper U)}
    (hA : Represents A S) (h : S ⊆ Omega H) : ∀ᶠ n in (U : Filter ℕ), (A n).Finite := by
  obtain ⟨k, rfl⟩ := exists_nat_rep hH
  exact (subset_rep hA (omega_rep k) h).mono fun n hn => (finite_upto _).subset hn

/-- Step 1: the numbers of elements can be added in each coordinate. -/
theorem card_union {H : Hyper U} (hH : H ∈ starNat) {S T : Set (Hyper U)} (hS : Shared.Internal S)
    (hT : Shared.Internal T) (h1 : S ⊆ Omega H) (h2 : T ⊆ Omega H) (h : Disjoint S T) :
    card (S ∪ T) = card S + card T := by
  obtain ⟨A, hA⟩ := hS
  obtain ⟨B, hB⟩ := hT
  rw [card_eq (hA.union hB), card_eq hA, card_eq hB]
  refine mk_eq.mpr ?_
  filter_upwards [finite_rep hH hA h1, finite_rep hH hB h2, disjoint_rep hA hB h] with n f1 f2 d
  rw [Set.ncard_union_eq d f1 f2]; exact Nat.cast_add _ _

/-! ### The share of an internal set -/

/-- `P(A) = st(|A| / H)`. -/
def share (H : Hyper U) (S : Set (Hyper U)) : ℝ := st (card S / H)

variable {H : Hyper U} (hH : H ∈ starNat) (hi : ¬ IsFin H)
include hH hi

lemma fraction {S : Set (Hyper U)} (hS : Shared.Internal S) (h : S ⊆ Omega H) :
    0 ≤ card S / H ∧ card S / H ≤ 1 := by
  have pos : 0 < H := lt_of_infinite hH hi 0
  refine ⟨div_nonneg (card_nonneg hS) pos.le, (div_le_one pos).mpr ?_⟩
  -- `|A| + |Ω \ A| = H`
  have hd := (internal_omega hH).diff hS
  have e := card_union hH hS hd h Set.sdiff_subset Set.disjoint_sdiff_right
  rw [Set.union_sdiff_cancel h, card_omega hH] at e
  rw [e]; exact le_add_of_nonneg_right (card_nonneg hd)

lemma isFin_fraction {S : Set (Hyper U)} (hS : Shared.Internal S) (h : S ⊆ Omega H) :
    IsFin (card S / H) := by
  obtain ⟨h0, h1⟩ := fraction hH hi hS h
  exact ⟨1, by rwa [abs_of_nonneg h0]⟩

lemma share_nonneg {S : Set (Hyper U)} (hS : Shared.Internal S) (h : S ⊆ Omega H) :
    0 ≤ share H S := by
  rw [← st_real (U := U) 0]
  exact st_mono (isFin_real 0) (isFin_fraction hH hi hS h) (fraction hH hi hS h).1

/-- Step 1: `P` is finitely additive, as `st` is additive. -/
theorem share_union {S T : Set (Hyper U)} (hS : Shared.Internal S) (hT : Shared.Internal T)
    (h1 : S ⊆ Omega H) (h2 : T ⊆ Omega H) (h : Disjoint S T) :
    share H (S ∪ T) = share H S + share H T := by
  rw [share, card_union hH hS hT h1 h2 h, add_div,
    st_add (isFin_fraction hH hi hS h1) (isFin_fraction hH hi hT h2)]; rfl

/-- Step 1: `P(Ω) = 1`. -/
theorem share_omega : share H (Omega H) = 1 := by
  rw [share, card_omega hH, div_self (lt_of_infinite hH hi 0).ne']
  exact st_real 1

omit hH hi in
lemma share_empty : share H ∅ = 0 := by
  rw [share, card_empty, zero_div]; exact st_real 0

/-! ### Intervals -/

omit hH hi in
/-- The number of the integers `k` with `αm ≤ k ≤ βm` differs from `(β - α)m` by at most `1`. -/
lemma count_interval {m : ℕ} (hm : 0 < m) {α β : ℝ} (h0 : 0 ≤ α) (hab : α ≤ β) (h1 : β ≤ 1) :
    |(({x ∈ upto m | α ≤ x / m ∧ x / m ≤ β}.ncard : ℕ) : ℝ) - (β - α) * m| ≤ 1 := by
  have pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have b0 : 0 ≤ β * m := mul_nonneg (h0.trans hab) pos.le
  have ab : α * m ≤ β * m := mul_le_mul_of_nonneg_right hab pos.le
  have e : {x ∈ upto m | α ≤ x / m ∧ x / m ≤ β} =
      (fun k : ℕ => (k : ℝ)) '' Set.Icc (max 1 ⌈α * m⌉₊) ⌊β * m⌋₊ := by
    ext x
    constructor
    · rintro ⟨⟨k, hk, rfl⟩, h2, h3⟩
      exact ⟨k, ⟨max_le hk.1 (Nat.ceil_le.mpr ((le_div_iff₀ pos).mp h2)),
        Nat.le_floor ((div_le_iff₀ pos).mp h3)⟩, rfl⟩
    · rintro ⟨k, ⟨h2, h3⟩, rfl⟩
      have h4 : (k : ℝ) ≤ β * m := (Nat.le_floor_iff b0).mp h3
      refine ⟨⟨k, ⟨(le_max_left _ _).trans h2, Nat.cast_le.mp (h4.trans ?_)⟩, rfl⟩,
        (le_div_iff₀ pos).mpr (Nat.ceil_le.mp ((le_max_right _ _).trans h2)),
        (div_le_iff₀ pos).mpr h4⟩
      exact mul_le_of_le_one_left pos.le h1
  rw [e, Set.ncard_image_of_injective _ Nat.cast_injective, ← Finset.coe_Icc,
    Set.ncard_coe_finset, Nat.card_Icc]
  have f1 := Nat.floor_le b0
  have f2 := Nat.lt_floor_add_one (β * m)
  have c1 := Nat.le_ceil (α * m)
  have c2 := Nat.ceil_lt_add_one (mul_nonneg h0 pos.le)
  have le : max 1 ⌈α * m⌉₊ ≤ ⌊β * m⌋₊ + 1 := by
    refine max_le (Nat.le_add_left 1 _) (Nat.lt_succ_iff.mp ?_)
    have : ((⌈α * m⌉₊ : ℕ) : ℝ) < ((⌊β * m⌋₊ + 1).succ : ℕ) := by push_cast; linarith
    exact Nat.cast_lt.mp this
  rw [Nat.cast_sub le, Nat.cast_add, Nat.cast_one, sub_mul, abs_le]
  rcases h0.eq_or_lt with h | h
  · rw [← h, zero_mul, Nat.ceil_zero, max_eq_left zero_le_one, Nat.cast_one]
    constructor <;> linarith
  · rw [max_eq_right (Nat.one_le_ceil_iff.mpr (mul_pos h pos))]
    constructor <;> linarith

omit hH hi in
/-- The `k ∈ Ω` with `α ≤ k/H ≤ β`. -/
def between (H : Hyper U) (α β : ℝ) : Set (Hyper U) :=
  {k ∈ Omega H | (α : Hyper U) ≤ k / H ∧ k / H ≤ β}

omit hH hi in
lemma between_rep (h : ℕ → ℕ) (α β : ℝ) :
    Represents (fun n => {x ∈ upto (h n) | α ≤ x / h n ∧ x / h n ≤ β})
      (between (mk fun n => (h n : ℝ)) α β : Set (Hyper U)) := fun a => by
  have h1 : (α : Hyper U) ≤ mk a / mk (fun n => (h n : ℝ)) ↔
      ∀ᶠ n in (U : Filter ℕ), α ≤ a n / h n := mk_le (a := fun _ => α) (b := fun n => a n / h n)
  have h2 : (mk a / mk (fun n => (h n : ℝ)) : Hyper U) ≤ β ↔
      ∀ᶠ n in (U : Filter ℕ), a n / h n ≤ β := mk_le (a := fun n => a n / h n) (b := fun _ => β)
  refine (and_congr (omega_rep h a) (and_congr h1 h2)).trans ?_
  rw [← eventually_and, ← eventually_and]; rfl

omit hi in
lemma internal_between (α β : ℝ) : Shared.Internal (between H α β) := by
  obtain ⟨h, rfl⟩ := exists_nat_rep hH
  exact ⟨_, between_rep h α β⟩

/-- Step 3: `P` of an interval is its length. -/
theorem share_between {α β : ℝ} (h0 : 0 ≤ α) (hab : α ≤ β) (h1 : β ≤ 1) :
    share H (between H α β) = β - α := by
  have large := lt_of_infinite hH hi
  obtain ⟨h, rfl⟩ := exists_nat_rep hH
  rw [share, card_eq (between_rep h α β)]
  refine st_eq (near_mk (b := fun _ => β - α) |>.mpr fun r hr => ?_)
  filter_upwards [mk_lt.mp (large 0), mk_lt.mp (large (1 / r))] with n hn hr'
  have h2 := count_interval (Nat.cast_pos.mp hn) h0 hab h1
  rw [div_sub' hn.ne', abs_div, abs_of_pos hn, div_le_iff₀ hn, mul_comm (h n : ℝ)]
  rw [div_lt_iff₀ hr] at hr'
  linarith

end
end Arche.Lessons.Nonstandard.LoebCount
