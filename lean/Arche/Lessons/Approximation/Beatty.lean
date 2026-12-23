import Mathlib
namespace Arche.Lessons.Approximation.Beatty
noncomputable section

open Finset
private def terms (a : ℝ) (m : ℤ) := Icc (1 : ℤ) ⌊(m : ℝ) / a⌋

private lemma below {a : ℝ} (ha : 1 < a) (ia : Irrational a)
    {m : ℤ} (hm : 1 ≤ m) :
    (⌊(m : ℝ) / a⌋ : ℝ) < m / a ∧
    ∀ n : ℤ, n ∈ terms a m ↔ 1 ≤ n ∧ ⌊(n : ℝ) * a⌋ < m := by
  have ap : 0 < a := by linarith
  have mp : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  have strict : (⌊(m : ℝ) / a⌋ : ℝ) < m / a := by
    refine lt_of_le_of_ne (Int.floor_le _) fun e => ?_
    have pos : (0 : ℝ) < ⌊(m : ℝ) / a⌋ := e.symm ▸ div_pos mp ap
    apply ia.ne_rational m ⌊(m : ℝ) / a⌋
    rw [eq_div_iff pos.ne', mul_comm, (eq_div_iff ap.ne').mp e]
  refine ⟨strict, fun n => ?_⟩
  rw [terms, mem_Icc, Int.floor_lt, ← lt_div_iff₀ ap]
  exact and_congr_right fun _ => ⟨fun h => lt_of_le_of_lt (by exact_mod_cast h) strict,
    fun h => Int.le_floor.mpr h.le⟩

private def both (a b : ℝ) (m : ℤ) := (terms a m).disjSum (terms b m)

def value (a b : ℝ) : ℤ ⊕ ℤ → ℤ :=
  Sum.elim (fun n => ⌊(n : ℝ) * a⌋) (fun n => ⌊(n : ℝ) * b⌋)

def index : ℤ ⊕ ℤ → ℤ := Sum.elim id id

/-- nt.approx.beatty.proof. The tag records which sequence supplies the term. -/
theorem beatty (a : ℝ) (ha : 1 < a) (ia : Irrational a) (m : ℤ) (hm : 1 ≤ m) :
    ∃! i, 1 ≤ index i ∧ value a (a / (a - 1)) i = m := by
  let b := a / (a - 1)
  have ap : 0 < a := by linarith
  have dp : 0 < a - 1 := by linarith
  have hb : 1 < b := (lt_div_iff₀ dp).mpr (by linarith)
  have bp : 0 < b := by linarith
  have ib : Irrational b := by
    have e : a = b / (b - 1) := by
      rw [eq_div_iff (by linarith : b - 1 ≠ 0)]
      dsimp [b]
      field_simp
      ring
    intro h
    obtain ⟨r, hr⟩ := h
    apply ia.ne_rat (r / (r - 1))
    push_cast
    rw [hr]
    exact e
  have spec (k : ℤ) (hk : 1 ≤ k) (i : ℤ ⊕ ℤ) :
      i ∈ both a b k ↔ 1 ≤ index i ∧ value a b i < k := by
    cases i with
    | inl n => simpa [both, index, value] using (below ha ia hk).2 n
    | inr n => simpa [both, index, value] using (below hb ib hk).2 n
  have count (k : ℤ) (hk : 1 ≤ k) : (both a b k).card = (k - 1).toNat := by
    have sum : k / a + k / b = (k : ℝ) := by
      dsimp [b]
      field_simp
      ring
    have l := (below ha ia hk).1
    have r := (below hb ib hk).1
    have upper : ⌊(k : ℝ) / a⌋ + ⌊(k : ℝ) / b⌋ < k := by
      exact_mod_cast (show (⌊(k : ℝ) / a⌋ : ℝ) + ⌊(k : ℝ) / b⌋ < k by linarith)
    have lower : k - 2 < ⌊(k : ℝ) / a⌋ + ⌊(k : ℝ) / b⌋ := by
      exact_mod_cast (show (k : ℝ) - 2 < (⌊(k : ℝ) / a⌋ : ℝ) + ⌊(k : ℝ) / b⌋ by
        linarith [Int.lt_floor_add_one ((k : ℝ) / a), Int.lt_floor_add_one ((k : ℝ) / b)])
    have ka := Int.floor_nonneg.mpr (show 0 ≤ (k : ℝ) / a by positivity)
    have kb := Int.floor_nonneg.mpr (show 0 ≤ (k : ℝ) / b by positivity)
    rw [both, card_disjSum, terms, terms, Int.card_Icc, Int.card_Icc]
    omega
  have hs : both a b m ⊆ both a b (m+1) := by
    intro i hi
    obtain ⟨p,q⟩ := (spec m hm i).mp hi
    exact (spec _ (by omega : 1 ≤ m+1) i).mpr ⟨p, by omega⟩
  have one : (both a b (m+1) \ both a b m).card = 1 := by
    rw [card_sdiff_of_subset hs, count _ (by omega), count m hm]
    omega
  obtain ⟨i, hi⟩ := card_eq_one.mp one
  have eq (j) : (1 ≤ index j ∧ value a b j = m) ↔ j = i := by
    rw [← Finset.mem_singleton (a := i) (b := j), ← hi, mem_sdiff, spec _ (by omega), spec m hm]
    omega
  exact ⟨i, (eq i).mpr rfl, fun j => (eq j).mp⟩

end
end Arche.Lessons.Approximation.Beatty
