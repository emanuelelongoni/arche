import Mathlib.RingTheory.HahnSeries.Lex
import Mathlib.RingTheory.LaurentSeries
import Arche.Lessons.RealLine.Forms

namespace Arche.Lessons.Astra.AnaLineOSmallGapsAnalysis1.Laurent

open HahnSeries
open Arche.Lessons.RealLine.Forms (CauchySeqK Lim)

noncomputable section

abbrev K := Lex (LaurentSeries ℝ)

def monomial (n : ℤ) : K := toLex (HahnSeries.single n 1)

private theorem monomial_order (n : ℤ) : (ofLex (monomial n)).orderTop = n := by
  exact orderTop_single one_ne_zero

private theorem monomial_pos (n : ℤ) : 0 < monomial n := by
  apply leadingCoeff_pos_iff.mp
  change 0 < (HahnSeries.single n (1 : ℝ)).leadingCoeff
  simp

private theorem exists_monomial_lt {ε : K} (hε : 0 < ε) :
    ∃ n : ℤ, monomial n < ε := by
  have hne : ofLex ε ≠ 0 := hε.ne'
  refine ⟨(ofLex ε).order + 1, ?_⟩
  have h : (ofLex ε).orderTop < (ofLex (monomial ((ofLex ε).order + 1))).orderTop := by
    rw [monomial_order, ← order_eq_orderTop_of_ne_zero hne, WithTop.coe_lt_coe]
    omega
  simpa only [abs_of_pos hε, abs_of_pos (monomial_pos _)] using
    abs_lt_abs_of_orderTop_ofLex h

private theorem order_le_of_abs_lt {x : K} {n : ℤ} (h : |x| < monomial n) :
    (n : WithTop ℤ) ≤ (ofLex x).orderTop := by
  by_contra! horder
  rw [← monomial_order n] at horder
  have h' := abs_lt_abs_of_orderTop_ofLex horder
  rw [abs_of_pos (monomial_pos n)] at h'
  exact h'.not_gt h

theorem cauchy_converges (f : ℕ → K) (hf : CauchySeqK f) : ∃ g : K, Lim f g := by
  classical
  choose N hN using fun n : ℤ => hf (monomial n) (monomial_pos n)
  have stable (n d : ℤ) (hd : d < n) (i j : ℕ) (hi : N n ≤ i) (hj : N n ≤ j) :
      (ofLex (f i)).coeff d = (ofLex (f j)).coeff d := by
    have hz := le_orderTop_iff_forall.mp (order_le_of_abs_lt (hN n i hi j hj))
      d (WithTop.coe_lt_coe.mpr hd)
    rwa [ofLex_sub, coeff_sub, sub_eq_zero] at hz
  let c (d : ℤ) : ℝ := (ofLex (f (N (d + 1)))).coeff d
  have agrees (n d : ℤ) (hd : d < n) (i : ℕ) (hi : N n ≤ i) :
      (ofLex (f i)).coeff d = c d := by
    let j := max (N n) (N (d + 1))
    exact (stable n d hd i j hi (le_max_left _ _)).trans
      (stable (d + 1) d (by omega) j (N (d + 1)) (le_max_right _ _) le_rfl)
  let x := ofLex (f (N 0))
  have lower : BddBelow (Function.support c) := by
    refine ⟨min 0 x.order, ?_⟩
    intro d hd
    by_contra! h
    change c d ≠ 0 at hd
    have hx : x.coeff d = 0 := by
      by_cases hzero : x = 0
      · simp [hzero]
      · apply coeff_eq_zero_of_lt_orderTop
        rw [← order_eq_orderTop_of_ne_zero hzero, WithTop.coe_lt_coe]
        exact h.trans_le (min_le_right _ _)
    exact hd ((agrees 0 d (h.trans_le (min_le_left _ _)) (N 0) le_rfl).symm.trans hx)
  let g : LaurentSeries ℝ := ⟨c, Set.IsWF.isPWO lower.wellFoundedOn_lt⟩
  refine ⟨toLex g, ?_⟩
  intro ε hε
  obtain ⟨n, hn⟩ := exists_monomial_lt hε
  refine ⟨N (n + 1), fun i hi => lt_trans ?_ hn⟩
  have horder : ((n + 1 : ℤ) : WithTop ℤ) ≤ (ofLex (f i - toLex g)).orderTop := by
    apply le_orderTop_iff_forall.mpr
    intro d hd
    rw [ofLex_sub, coeff_sub, sub_eq_zero]
    exact agrees (n + 1) d (WithTop.coe_lt_coe.mp hd) i hi
  have hstrict : (ofLex (monomial n)).orderTop < (ofLex (f i - toLex g)).orderTop := by
    rw [monomial_order]
    exact lt_of_lt_of_le (WithTop.coe_lt_coe.mpr (by omega)) horder
  simpa only [abs_of_pos (monomial_pos n)] using abs_lt_abs_of_orderTop_ofLex hstrict

private def naturals : Set K := Set.range (fun n : ℕ => (n : K))

private theorem nat_le_pole (n : ℕ) : (n : K) ≤ monomial (-1) := by
  have hnat : (0 : WithTop ℤ) ≤ (ofLex (n : K)).orderTop := by
    rw [ofLex_natCast, ← HahnSeries.single_zero_natCast]
    exact orderTop_single_le
  have horder : (ofLex (monomial (-1))).orderTop < (ofLex (n : K)).orderTop := by
    rw [monomial_order]
    exact lt_of_lt_of_le (WithTop.coe_lt_coe.mpr (by decide : (-1 : ℤ) < 0)) hnat
  have h := abs_lt_abs_of_orderTop_ofLex horder
  simpa only [abs_of_pos (monomial_pos _), abs_of_nonneg (Nat.cast_nonneg (α := K) n)] using h.le

theorem witness :
    (∀ f : ℕ → K, CauchySeqK f → ∃ g : K, Lim f g) ∧
    (Set.range (fun n : ℕ => (n : K))).Nonempty ∧
    (∀ n : ℕ, (n : K) ≤ monomial (-1)) ∧
    ¬ ∃ s : K, IsLUB (Set.range (fun n : ℕ => (n : K))) s := by
  refine ⟨cauchy_converges, Set.range_nonempty _, nat_le_pole, ?_⟩
  change ¬ ∃ s : K, IsLUB naturals s
  rintro ⟨s, hs⟩
  have hs' : s - 1 ∈ upperBounds naturals := by
    rintro _ ⟨n, rfl⟩
    apply le_sub_iff_add_le.mpr
    have hnext : ((n + 1 : ℕ) : K) ≤ s := hs.1 ⟨n + 1, rfl⟩
    simpa only [Nat.cast_add, Nat.cast_one] using hnext
  exact (not_le_of_gt (sub_lt_self s zero_lt_one)) (hs.2 hs')

theorem archimedeanCase (F : Type*) [Field F] [LinearOrder F] [IsStrictOrderedRing F]
    (arch : ∀ a : F, ∃ n : ℕ, a < n)
    (complete : ∀ f : ℕ → F, CauchySeqK f → ∃ g : F, Lim f g) :
    ∀ A : Set F, A.Nonempty → BddAbove A → ∃ a : F, IsLUB A a :=
  (Arche.Lessons.RealLine.Forms.forms F).2.2.2 ⟨arch, complete⟩

end
end Arche.Lessons.Astra.AnaLineOSmallGapsAnalysis1.Laurent
