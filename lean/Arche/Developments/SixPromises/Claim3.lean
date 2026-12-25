import Arche.Developments.SixPromises.Basic
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Order.Filter.Cofinite

set_option autoImplicit false

namespace Arche.Developments.SixPromises.Claim3

/-!
Certificate for the claim `m3` of `dev.ana.line.equivalent-forms.six-promises`, stated in the section
"Once round": from Nest to Select, by halving.
-/

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

omit [IsStrictOrderedRing K] in
/-- If infinitely many terms lie between `a` and `b`, then infinitely many lie in one of the halves
(perhaps in both). -/
theorem half_infinite (x : ℕ → K) (a b : K) (h : {n | x n ∈ Set.Icc a b}.Infinite) :
    {n | x n ∈ Set.Icc a ((a + b) / 2)}.Infinite ∨
      {n | x n ∈ Set.Icc ((a + b) / 2) b}.Infinite := by
  rw [← Set.infinite_union]
  refine h.mono fun n hn => ?_
  rcases le_total (x n) ((a + b) / 2) with l | l
  · exact Or.inl ⟨hn.1, l⟩
  · exact Or.inr ⟨l, hn.2⟩

/-- Halving with *Nest* alone: a subsequence whose `k`th term (counted from 1) is at most
`(b - a) / 2 ^ k` away from a point `s`. -/
theorem select (h : Nest K) (x : ℕ → K) {a b : K} (hab : a ≤ b)
    (inf : {n | x n ∈ Set.Icc a b}.Infinite) :
    ∃ i : ℕ → ℕ, StrictMono i ∧ ∃ s ∈ Set.Icc a b, ∀ k, |x (i k) - s| ≤ (b - a) / 2 ^ (k + 1) := by
  obtain ⟨u, v, u0, v0, inv, mono⟩ :=
    halving (fun a b => {n | x n ∈ Set.Icc a b}.Infinite) (fun a b _ => half_infinite x a b) hab inf
  obtain ⟨s, hs⟩ := h u v (fun k => (inv k).1) fun k => Set.Icc_subset_Icc (mono k).1 (mono k).2
  obtain ⟨i, hi, mem⟩ := Filter.extraction_forall_of_frequently
    (P := fun k n => x n ∈ Set.Icc (u (k + 1)) (v (k + 1)))
    fun k => Nat.frequently_atTop_iff_infinite.2 (inv (k + 1)).2.1
  refine ⟨i, hi, s, by simpa [u0, v0] using hs 0, fun k => ?_⟩
  rw [← (inv (k + 1)).2.2, abs_le]
  constructor <;> linarith [(mem k).1, (mem k).2, (hs (k + 1)).1, (hs (k + 1)).2]

/-- With the companion, what comes as close as `d / 2 ^ (k + 1)` converges. -/
theorem lim_of_halves (h : Companion K) {x : ℕ → K} {s d : K} (hd : 0 ≤ d)
    (hx : ∀ k, |x k - s| ≤ d / 2 ^ (k + 1)) : Lim x s := by
  intro e he
  obtain ⟨N, hN⟩ := halves_small h d he
  refine ⟨N, fun n hn => (hx n).trans_lt (lt_of_le_of_lt ?_ hN)⟩
  exact div_le_div_of_nonneg_left hd (by positivity)
    (pow_le_pow_right₀ one_le_two (by omega))

/-- The claim `m3`. -/
theorem certificate (K : Type*) [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (arch : Companion K) (h : Nest K) :
    -- a sequence between two bounds has a convergent subsequence
    Select K ∧
    -- more exactly, it is enough that infinitely many terms lie between `a` and `b`; the limit lies
    -- there too, and the `k`th selected term is at most `(b - a) / 2 ^ k` away from it (`k` is
    -- counted from 1 there and from 0 here)
    ∀ (a b : K) (x : ℕ → K), a ≤ b → {n | x n ∈ Set.Icc a b}.Infinite →
      ∃ i : ℕ → ℕ, StrictMono i ∧ ∃ s ∈ Set.Icc a b,
        Lim (fun k => x (i k)) s ∧ ∀ k, |x (i k) - s| ≤ (b - a) / 2 ^ (k + 1) := by
  have main : ∀ (a b : K) (x : ℕ → K), a ≤ b → {n | x n ∈ Set.Icc a b}.Infinite →
      ∃ i : ℕ → ℕ, StrictMono i ∧ ∃ s ∈ Set.Icc a b,
        Lim (fun k => x (i k)) s ∧ ∀ k, |x (i k) - s| ≤ (b - a) / 2 ^ (k + 1) := by
    intro a b x hab inf
    obtain ⟨i, hi, s, hs, near⟩ := select h x hab inf
    exact ⟨i, hi, s, hs, lim_of_halves arch (sub_nonneg.2 hab) near, near⟩
  refine ⟨fun a b x hx => ?_, main⟩
  have all : {n | x n ∈ Set.Icc a b} = Set.univ := Set.eq_univ_of_forall hx
  obtain ⟨i, hi, s, -, l, -⟩ :=
    main a b x ((hx 0).1.trans (hx 0).2) (all ▸ Set.infinite_univ)
  exact ⟨i, hi, s, l⟩

end Arche.Developments.SixPromises.Claim3
