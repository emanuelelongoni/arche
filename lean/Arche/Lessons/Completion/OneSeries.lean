import Mathlib.RingTheory.PowerSeries.Basic
import Arche.Lessons.Completion.Limits
import Arche.Lessons.Completion.Hensel

/-!
# Hensel's lemma for power series in one variable

The ring `k⟦X⟧` is complete with respect to `(X)`. The theorem of `ring.completion.hensel` is
stated here with the constant coefficient `k⟦X⟧ → k` in the place of the reduction modulo `(X)`.
-/

namespace Arche.Lessons.Completion.OneSeries

open PowerSeries

variable {k : Type*} [CommRing k]

theorem mem_span_X_pow_iff (n : ℕ) (F : k⟦X⟧) :
    F ∈ Ideal.span {(X : k⟦X⟧)} ^ n ↔ ∀ i < n, coeff i F = 0 := by
  rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton, X_pow_dvd_iff]

/-- The ring `k⟦X⟧` is complete with respect to `(X)`. -/
theorem isAdicComplete_X : IsAdicComplete (Ideal.span {(X : k⟦X⟧)}) k⟦X⟧ := by
  refine Limits.isAdicComplete (fun F hF => ?_) fun y hy => ?_
  · ext i
    exact (mem_span_X_pow_iff (i + 1) F).mp (hF _) i i.lt_succ_self
  · have key : ∀ i j, coeff i (y (i + 1 + j)) = coeff i (y (i + 1)) := by
      intro i j
      induction j with
      | zero => rfl
      | succ j ih =>
        rw [← ih, ← sub_eq_zero, ← map_sub]
        exact (mem_span_X_pow_iff _ _).mp (hy (i + 1 + j)) i (by omega)
    refine ⟨PowerSeries.mk fun i => coeff i (y (i + 1)), fun n =>
      (mem_span_X_pow_iff n _).mpr fun i hi => ?_⟩
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_lt hi
    rw [map_sub, coeff_mk, sub_eq_zero, ← key i j]
    congr 2; ring

/-- The class modulo `(X)` is given by the constant coefficient. -/
theorem mk_eq (F : k⟦X⟧) : Ideal.Quotient.mk (Ideal.span {(X : k⟦X⟧)}) F =
    Ideal.Quotient.mk _ (C (constantCoeff F)) := by
  rw [Ideal.Quotient.eq, ← pow_one (Ideal.span _), mem_span_X_pow_iff]
  intro i hi
  obtain rfl : i = 0 := by omega
  simp

/-- The field of constants, mapped to `k⟦X⟧/(X)`. -/
noncomputable def const (k : Type*) [CommRing k] : k →+* k⟦X⟧ ⧸ Ideal.span {(X : k⟦X⟧)} :=
  (Ideal.Quotient.mk _).comp C

theorem map_mk (P : Polynomial k⟦X⟧) :
    P.map (Ideal.Quotient.mk (Ideal.span {(X : k⟦X⟧)})) =
      (P.map (constantCoeff (R := k))).map (const k) := by
  rw [Polynomial.map_map]
  congr 1
  exact RingHom.ext mk_eq

/-- `ring.completion.hensel` (a) for `k⟦X⟧`, with the degrees of the factors. -/
theorem lift_factorisation [Nontrivial k] {P : Polynomial k⟦X⟧} (hP : P.Monic)
    {g h : Polynomial k} (hg : g.Monic) (hh : h.Monic) (hc : IsCoprime g h)
    (he : P.map (constantCoeff (R := k)) = g * h) :
    ∃ G H : Polynomial k⟦X⟧, G.Monic ∧ H.Monic ∧ P = G * H ∧
      G.natDegree = g.natDegree ∧ H.natDegree = h.natDegree := by
  have := isAdicComplete_X (k := k)
  have : Nontrivial (k⟦X⟧ ⧸ Ideal.span {(X : k⟦X⟧)}) := by
    rw [Ideal.Quotient.nontrivial_iff, Ideal.ne_top_iff_one, ← pow_one (Ideal.span _),
      mem_span_X_pow_iff]
    exact fun h => one_ne_zero (α := k) (by simpa using h 0 one_pos)
  have hc' : IsCoprime (g.map (const k)) (h.map (const k)) := by
    obtain ⟨u, v, huv⟩ := hc
    exact ⟨u.map (const k), v.map (const k), by
      rw [← Polynomial.map_mul, ← Polynomial.map_mul, ← Polynomial.map_add, huv,
        Polynomial.map_one]⟩
  have he' : P.map (Ideal.Quotient.mk (Ideal.span {(X : k⟦X⟧)})) =
      g.map (const k) * h.map (const k) := by rw [map_mk, he, Polynomial.map_mul]
  obtain ⟨⟨G, H⟩, ⟨hG, hH, hGH, hGg, hHh⟩, -⟩ := Hensel.factorisation (Ideal.span {(X : k⟦X⟧)}) hP
    (hg.map (const k)) (hh.map (const k)) hc' he'
  refine ⟨G, H, hG, hH, hGH, ?_, ?_⟩
  · rw [← hg.natDegree_map (const k), ← hGg, hG.natDegree_map]
  · rw [← hh.natDegree_map (const k), ← hHh, hH.natDegree_map]

/-- `ring.completion.hensel` (b) for `k⟦X⟧`, existence. -/
theorem lift_root {P : Polynomial k⟦X⟧} (hP : P.Monic) {α : k}
    (h0 : (P.map (constantCoeff (R := k))).eval α = 0)
    (h1 : IsUnit ((P.map (constantCoeff (R := k))).derivative.eval α)) :
    ∃ s : k⟦X⟧, P.eval s = 0 ∧ constantCoeff s = α := by
  have := isAdicComplete_X (k := k)
  obtain ⟨s, ⟨hs, hα⟩, -⟩ := Hensel.simpleRoot (Ideal.span {(X : k⟦X⟧)}) hP (α := const k α)
    (by rw [map_mk, Polynomial.eval_map_apply, h0, map_zero])
    (by rw [map_mk, Polynomial.derivative_map, Polynomial.eval_map_apply]; exact h1.map _)
  refine ⟨s, hs, ?_⟩
  have h : s - C α ∈ Ideal.span {(X : k⟦X⟧)} ^ 1 := by
    rw [pow_one]; exact Ideal.Quotient.eq.mp hα
  have := (mem_span_X_pow_iff 1 _).mp h 0 one_pos
  simpa [sub_eq_zero] using this

end Arche.Lessons.Completion.OneSeries
