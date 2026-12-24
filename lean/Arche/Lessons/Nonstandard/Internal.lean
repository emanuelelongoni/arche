import Arche.Lessons.Nonstandard.Shared
import Mathlib.Order.Lattice.Nat

open Filter
open Arche.Lessons.Nonstandard.Shared
namespace Arche.Lessons.Nonstandard.Internal
noncomputable section

variable {U : Ultrafilter ℕ}

/-- If `S = [Aₙ]` is not empty, almost all `Aₙ` are not empty. -/
lemma eventually_nonempty {A : ℕ → Set ℝ} {S : Set (Hyper U)} (hA : Represents A S)
    (hS : S.Nonempty) : ∀ᶠ n in (U : Filter ℕ), (A n).Nonempty := by
  obtain ⟨x, hx⟩ := hS
  obtain ⟨a, rfl⟩ := exists_rep x
  exact ((hA a).mp hx).mono fun n hn => ⟨a n, hn⟩

/-- Step 1, smallest elements: take the smallest element of `Aₙ ∩ ℕ` for almost all `n`. -/
theorem least {S : Set (Hyper U)} (hS : Shared.Internal S) (hN : S ⊆ starNat)
    (ne : S.Nonempty) : ∃ x, IsLeast S x := by
  classical
  obtain ⟨A, hA⟩ := hS
  -- `Aₙ ∩ ℕ ≠ ∅` for almost all `n`
  have h : ∀ᶠ n in (U : Filter ℕ), ∃ k : ℕ, (k : ℝ) ∈ A n := by
    obtain ⟨x, hx⟩ := ne
    obtain ⟨k, rfl⟩ := exists_nat_rep (hN hx)
    exact ((hA _).mp hx).mono fun n hn => ⟨k n, hn⟩
  let a : ℕ → ℕ := fun n => if h : ∃ k : ℕ, (k : ℝ) ∈ A n then Nat.find h else 0
  refine ⟨mk fun n => (a n : ℝ), (hA _).mpr (h.mono fun n hn => ?_), fun y hy => ?_⟩
  · simp only [a, dite_eq_left hn]; exact Nat.find_spec hn
  · obtain ⟨k, rfl⟩ := exists_nat_rep (hN hy)
    refine mk_le.mpr ((h.and ((hA _).mp hy)).mono fun n hn => ?_)
    simp only [a, dite_eq_left hn.1]
    exact Nat.cast_le.mpr (Nat.find_min' hn.1 hn.2)

/-- Step 1: if `[bₙ]` is an upper bound of `[Aₙ]`, then `bₙ` is an upper bound of `Aₙ` for almost
all `n`. Otherwise choose `aₙ ∈ Aₙ` with `aₙ > bₙ` for almost all `n`. -/
lemma upperBounds_rep {A : ℕ → Set ℝ} {S : Set (Hyper U)} (hA : Represents A S) {b : ℕ → ℝ}
    (hb : mk b ∈ upperBounds S) : ∀ᶠ n in (U : Filter ℕ), b n ∈ upperBounds (A n) := by
  classical
  by_contra hc
  have h : ∀ᶠ n in (U : Filter ℕ), ∃ a ∈ A n, b n < a :=
    (Ultrafilter.eventually_not.mpr hc).mono fun n hn => by
      simpa [upperBounds] using hn
  let a : ℕ → ℝ := fun n => if h : ∃ a ∈ A n, b n < a then h.choose else 0
  have ha : ∀ᶠ n in (U : Filter ℕ), a n ∈ A n ∧ b n < a n := h.mono fun n hn => by
    simp only [a, dite_eq_left hn]; exact hn.choose_spec
  have h1 : (mk a : Hyper U) ∈ S := (hA a).mpr (ha.mono fun _ hn => hn.1)
  exact (hb h1).not_gt (mk_lt.mpr (ha.mono fun _ hn => hn.2))

/-- Step 1, least upper bounds: take the least upper bound of `Aₙ` for almost all `n`. -/
theorem lub {S : Set (Hyper U)} (hS : Shared.Internal S) (ne : S.Nonempty) (bd : BddAbove S) :
    ∃ x, IsLUB S x := by
  obtain ⟨A, hA⟩ := hS
  have hne := eventually_nonempty hA ne
  have key : ∀ b : ℕ → ℝ, mk b ∈ upperBounds S →
      ∀ᶠ n in (U : Filter ℕ), IsLUB (A n) (sSup (A n)) ∧ sSup (A n) ≤ b n := fun b hb =>
    (hne.and (upperBounds_rep hA hb)).mono fun n hn =>
      ⟨isLUB_csSup hn.1 ⟨b n, hn.2⟩, csSup_le hn.1 hn.2⟩
  obtain ⟨y, hy⟩ := bd
  obtain ⟨c, rfl⟩ := exists_rep y
  refine ⟨mk fun n => sSup (A n), fun x hx => ?_, fun z hz => ?_⟩
  · obtain ⟨a, rfl⟩ := exists_rep x
    exact mk_le.mpr (((key c hy).and ((hA a).mp hx)).mono fun n hn => hn.1.1.1 hn.2)
  · obtain ⟨b, rfl⟩ := exists_rep z
    exact mk_le.mpr ((key b hz).mono fun n hn => hn.2)

/-- `N - 1` is in `*ℕ` for `N ≠ 0`. -/
lemma pred_mem {N : Hyper U} (hN : N ∈ starNat) (h : 0 < N) : N - 1 ∈ starNat := by
  obtain ⟨k, rfl⟩ := exists_nat_rep hN
  have : (mk (fun n => (k n : ℝ)) : Hyper U) - 1 = mk fun n => ((k n - 1 : ℕ) : ℝ) := by
    refine mk_eq.mpr ((mk_lt.mp h).mono fun n hn => ?_)
    have hk : 0 < k n := Nat.cast_pos.mp hn
    simp [Nat.cast_sub hk]
  rw [this]; exact mk_nat _

/-- Step 2, overspill. Otherwise the elements `≥ m` of `*ℕ ∖ S` are the infinite numbers, so there
is a smallest infinite number `N`; but `N - 1` is infinite too. The inclusion `S ⊆ *ℕ` is not needed. -/
theorem overspill (hU : Free U) {S : Set (Hyper U)} (hS : Shared.Internal S)
    (m : ℕ) (hm : ∀ n : ℕ, m ≤ n → ((n : ℝ) : Hyper U) ∈ S) : ∃ N ∈ S, ¬ IsFin N := by
  by_contra! hc
  let T : Set (Hyper U) := starNat \ S ∩ star (Set.Ici (m : ℝ))
  have hT : Shared.Internal T := ((internal_star _).diff hS).inter (internal_star _)
  have ge : ∀ x : Hyper U, x ∈ star (Set.Ici (m : ℝ)) ↔ ((m : ℝ) : Hyper U) ≤ x := fun x => by
    obtain ⟨a, rfl⟩ := exists_rep x
    exact mem_star.trans mk_le.symm
  have mem : ∀ x : Hyper U, x ∈ T ↔ x ∈ starNat ∧ ¬ IsFin x := fun x => by
    refine ⟨fun h => ⟨h.1.1, fun hf => ?_⟩, fun h => ⟨⟨h.1, fun hs => h.2 (hc x hs)⟩, ?_⟩⟩
    · obtain ⟨n, rfl⟩ := finite_nat h.1.1 hf
      exact h.1.2 (hm n (Nat.cast_le.mp (real_le.mp ((ge _).mp h.2))))
    · exact (ge x).mpr (lt_of_infinite h.1 h.2 m).le
  obtain ⟨M, hM, hMf⟩ := exists_infinite hU
  obtain ⟨N, hN1, hN2⟩ := least hT (fun x hx => ((mem x).mp hx).1) ⟨M, (mem M).mpr ⟨hM, hMf⟩⟩
  obtain ⟨h1, h2⟩ := (mem N).mp hN1
  have h3 : N - 1 ∈ T := (mem _).mpr ⟨pred_mem h1 (lt_of_infinite h1 h2 0), fun hf => h2 (by
    have := hf.add (isFin_real (U := U) 1)
    rwa [show ((1 : ℝ) : Hyper U) = 1 from rfl, sub_add_cancel] at this)⟩
  exact (sub_one_lt N).not_ge (hN2 h3)

/-- Step 2: `ℕ` is not internal. -/
theorem nat_not_internal (hU : Free U) : ¬ Shared.Internal (stdNat : Set (Hyper U)) := fun h => by
  obtain ⟨N, ⟨n, rfl⟩, hN⟩ := overspill hU h 0 fun n _ => ⟨n, rfl⟩
  exact hN (isFin_real _)

/-- Step 3, saturation. -/
theorem saturation (hU : Free U) (S : ℕ → Set (Hyper U)) (hS : ∀ k, Shared.Internal (S k))
    (anti : Antitone S) (ne : ∀ k, (S k).Nonempty) : (⋂ k, S k).Nonempty := by
  classical
  choose A hA using hS
  -- replace `Aᵏₙ` by `A¹ₙ ∩ ⋯ ∩ Aᵏₙ`
  let B : ℕ → ℕ → Set ℝ := fun k n => {x | ∀ j ≤ k, x ∈ A j n}
  have hB : ∀ k, Represents (B k) (S k) := fun k a => by
    have h1 : mk a ∈ S k ↔ ∀ j ∈ Set.Iic k, mk a ∈ S j :=
      ⟨fun h j hj => anti hj h, fun h => h k (le_refl k)⟩
    rw [h1]
    simp only [hA _ a]
    exact (eventually_all_finite (Set.finite_Iic k)).symm
  have decr : ∀ n, Antitone fun k => B k n := fun n i j hij x hx l hl => hx l (hl.trans hij)
  -- `k(n)` is the largest `k ≤ n` with `Bᵏₙ ≠ ∅`
  let K : ℕ → ℕ := fun n => Nat.findGreatest (fun k => (B k n).Nonempty) n
  let a : ℕ → ℝ := fun n => if h : (B (K n) n).Nonempty then h.choose else 0
  refine ⟨mk a, Set.mem_iInter.mpr fun k => (hB k a).mpr ?_⟩
  filter_upwards [hU.eventually_ge k, eventually_nonempty (hB k) (ne k)] with n hn hk
  have h1 : k ≤ K n := Nat.le_findGreatest hn hk
  have h2 : (B (K n) n).Nonempty :=
    Nat.findGreatest_spec (P := fun k => (B k n).Nonempty) hn hk
  have h3 : a n ∈ B (K n) n := by
    simp only [a, dite_eq_left h2]; exact h2.choose_spec
  exact decr n h1 h3

/-- `logic.nonstandard.internal.proof`. Bounds, overspill and saturation for internal sets. -/
theorem internal_sets (hU : Free U) :
    -- (a)
    ((∀ S : Set (Hyper U), Shared.Internal S → S ⊆ starNat → S.Nonempty → ∃ x, IsLeast S x) ∧
      ∀ S : Set (Hyper U), Shared.Internal S → S.Nonempty → BddAbove S → ∃ x, IsLUB S x) ∧
    -- (b)
    ((∀ S : Set (Hyper U), Shared.Internal S → S ⊆ starNat →
        ∀ m : ℕ, (∀ n : ℕ, m ≤ n → ((n : ℝ) : Hyper U) ∈ S) → ∃ N ∈ S, ¬ IsFin N) ∧
      ¬ Shared.Internal (stdNat : Set (Hyper U))) ∧
    -- (c)
    ∀ S : ℕ → Set (Hyper U), (∀ k, Shared.Internal (S k)) → Antitone S → (∀ k, (S k).Nonempty) →
      (⋂ k, S k).Nonempty :=
  ⟨⟨fun _ => least, fun _ => lub⟩, ⟨fun _ h _ => overspill hU h, nat_not_internal hU⟩, saturation hU⟩

end
end Arche.Lessons.Nonstandard.Internal
