import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.Convex.Intrinsic
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.Eval.SMul
import Mathlib.Algebra.Order.Antidiag.Pi
import Mathlib.Algebra.Order.Antidiag.FinsuppEquiv
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Data.Set.Card
import Mathlib.Tactic

/-!
Definitions for the family on lattice polytopes: lattice points of `ℝⁿ`, lattice polytopes, their
dimension, the two counting functions, the binomial coefficient of a rational number, and the
Ehrhart polynomial.
-/

open Module Set Polynomial
open scoped Pointwise Nat

noncomputable section
namespace Arche.Lessons.LatticePolytopes.Shared

variable {n : ℕ}

/-- The lattice points of `ℝⁿ`: all coordinates are integers. -/
def lat (n : ℕ) : Submodule ℤ (Fin n → ℝ) where
  carrier := {x | ∀ i, ∃ m : ℤ, (m : ℝ) = x i}
  add_mem' {x y} hx hy i := by
    obtain ⟨a, ha⟩ := hx i
    obtain ⟨b, hb⟩ := hy i
    exact ⟨a + b, by simp [ha, hb]⟩
  zero_mem' _ := ⟨0, by simp⟩
  smul_mem' c x hx i := by
    obtain ⟨a, ha⟩ := hx i
    exact ⟨c * a, by simp [ha]⟩

lemma mem_lat {x : Fin n → ℝ} : x ∈ lat n ↔ ∀ i, ∃ m : ℤ, (m : ℝ) = x i := Iff.rfl

/-- A lattice polytope: the convex hull of finitely many, but at least one, lattice points. -/
def IsLatticePolytope (P : Set (Fin n → ℝ)) : Prop :=
  ∃ S : Finset (Fin n → ℝ), S.Nonempty ∧ (∀ v ∈ S, v ∈ lat n) ∧ P = convexHull ℝ (S : Set (Fin n → ℝ))

/-- The dimension of the smallest affine subspace that contains `P`. -/
def pdim (P : Set (Fin n → ℝ)) : ℕ := finrank ℝ (affineSpan ℝ P).direction

/-- The number of lattice points in a set. -/
def pts (X : Set (Fin n → ℝ)) : ℕ := (X ∩ lat n).ncard

/-- The counting function `L_P(t) = |tP ∩ ℤⁿ|`. -/
def L (P : Set (Fin n → ℝ)) (t : ℕ) : ℕ := pts ((t : ℝ) • P)

/-- The number of lattice points in the relative interior of `tP`. -/
def Linner (P : Set (Fin n → ℝ)) (t : ℕ) : ℕ := pts (intrinsicInterior ℝ ((t : ℝ) • P))

/-- The binomial coefficient `s(s-1)⋯(s-d+1)/d!` for every rational number `s`. -/
def bin (s : ℚ) (d : ℕ) : ℚ := (∏ i ∈ Finset.range d, (s - i)) / d !

/-- The polynomial `t ↦ bin (t + c) d`. -/
def binPoly (d : ℕ) (c : ℚ) : ℚ[X] := C ((d ! : ℚ)⁻¹) * ∏ i ∈ Finset.range d, (X + C (c - i))

open Classical in
/-- The Ehrhart polynomial: the polynomial with the values `L_P(t)` at all `t ≥ 0`. That it exists
is Ehrhart's theorem, and it is unique by `eq_of_nat_values`. -/
def ehr (P : Set (Fin n → ℝ)) : ℚ[X] :=
  if h : ∃ q : ℚ[X], ∀ t : ℕ, (L P t : ℚ) = q.eval (t : ℚ) then h.choose else 0

lemma eq_of_nat_values {p q : ℚ[X]} (h : ∀ t : ℕ, p.eval (t : ℚ) = q.eval (t : ℚ)) : p = q :=
  Polynomial.eq_of_infinite_eval_eq p q
    ((Set.infinite_range_of_injective Nat.cast_injective).mono (by rintro _ ⟨t, rfl⟩; exact h t))

lemma ehr_eq {P : Set (Fin n → ℝ)} {q : ℚ[X]} (h : ∀ t : ℕ, (L P t : ℚ) = q.eval (t : ℚ)) :
    ehr P = q := by
  have hex : ∃ q : ℚ[X], ∀ t : ℕ, (L P t : ℚ) = q.eval (t : ℚ) := ⟨q, h⟩
  rw [ehr, dite_eq_left hex]
  exact eq_of_nat_values fun t => (hex.choose_spec t).symm.trans (h t)

lemma eval_binPoly (d : ℕ) (c x : ℚ) : (binPoly d c).eval x = bin (x + c) d := by
  simp only [binPoly, bin, eval_mul, eval_C, eval_prod, eval_add, eval_X, add_sub_assoc]
  rw [div_eq_inv_mul]

lemma natDegree_binPoly_le (d : ℕ) (c : ℚ) : (binPoly d c).natDegree ≤ d := by
  refine (natDegree_C_mul_le _ _).trans ((natDegree_prod_le _ _).trans ?_)
  simp only [natDegree_X_add_C]
  simp

lemma coeff_binPoly (d : ℕ) (c : ℚ) : (binPoly d c).coeff d = (d ! : ℚ)⁻¹ := by
  have m : (∏ i ∈ Finset.range d, (X + C (c - i)) : ℚ[X]).Monic :=
    monic_prod_of_monic _ _ fun i _ => monic_X_add_C _
  have dg : (∏ i ∈ Finset.range d, (X + C (c - i)) : ℚ[X]).natDegree = d := by
    rw [natDegree_prod_of_monic _ _ fun i _ => monic_X_add_C _]
    simp only [natDegree_X_add_C]
    simp
  have := m.coeff_natDegree
  rw [dg] at this
  rw [binPoly, coeff_C_mul, this, mul_one]

/-- For whole numbers this is the usual binomial coefficient. -/
lemma bin_nat (s d : ℕ) : bin s d = s.choose d := by
  rw [bin, Nat.choose_eq_descFactorial_div_factorial,
    Nat.cast_div (Nat.factorial_dvd_descFactorial s d) (by positivity),
    Nat.descFactorial_eq_prod_range]
  congr 1
  by_cases h : d ≤ s
  · rw [Nat.cast_prod]
    exact Finset.prod_congr rfl fun i hi => by
      rw [Nat.cast_sub (by have := Finset.mem_range.mp hi; omega)]
  · rw [Finset.prod_eq_zero (Finset.mem_range.mpr (not_le.mp h)) (sub_self _),
      Finset.prod_eq_zero (Finset.mem_range.mpr (not_le.mp h)) (Nat.sub_self _), Nat.cast_zero]

/-- `bin (-s) d = (-1)^d bin (s+d-1) d`. -/
lemma bin_neg (s : ℚ) (d : ℕ) : bin (-s) d = (-1) ^ d * bin (s + d - 1) d := by
  rw [bin, bin, ← mul_div_assoc]
  congr 1
  rw [← Finset.prod_range_reflect (fun i : ℕ => s + d - 1 - (i:ℚ)), ← Finset.card_range d,
    ← Finset.prod_const, Finset.card_range, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i hi => ?_
  have := Finset.mem_range.mp hi
  rw [Nat.sub_sub, Nat.cast_sub (by omega)]
  push_cast; ring

/-- A bounded set contains only finitely many lattice points. -/
lemma finite_lat {S : Set (Fin n → ℝ)} (hS : Bornology.IsBounded S) : (S ∩ lat n).Finite := by
  obtain ⟨R, hR⟩ := hS.exists_norm_le
  let T : Set (Fin n → ℤ) := Set.univ.pi fun _ => Set.Icc (-⌈R⌉) ⌈R⌉
  have hT : T.Finite := Set.Finite.pi fun _ => Set.finite_Icc _ _
  refine (hT.image fun z i => (z i : ℝ)).subset ?_
  rintro x ⟨hx, hl⟩
  choose m hm using hl
  refine ⟨m, fun i _ => ?_, funext hm⟩
  have h1 := (norm_le_pi_norm x i).trans (hR x hx)
  rw [Real.norm_eq_abs, ← hm i] at h1
  have h2 := abs_le.mp (h1.trans (Int.le_ceil R))
  exact ⟨by exact_mod_cast h2.1, by exact_mod_cast h2.2⟩

lemma IsLatticePolytope.compact {P : Set (Fin n → ℝ)} (h : IsLatticePolytope P) : IsCompact P := by
  obtain ⟨S, -, -, rfl⟩ := h
  exact S.finite_toSet.isCompact_convexHull ℝ

lemma IsLatticePolytope.convex {P : Set (Fin n → ℝ)} (h : IsLatticePolytope P) : Convex ℝ P := by
  obtain ⟨S, -, -, rfl⟩ := h
  exact convex_convexHull ℝ _

lemma IsLatticePolytope.nonempty {P : Set (Fin n → ℝ)} (h : IsLatticePolytope P) :
    P.Nonempty := by
  obtain ⟨S, hS, -, rfl⟩ := h
  exact (Finset.coe_nonempty.mpr hS).convexHull

lemma vectorSpan_smul {E : Type*} [AddCommGroup E] [Module ℝ E] {t : ℝ} (ht : t ≠ 0)
    (S : Set E) : vectorSpan ℝ (t • S) = vectorSpan ℝ S := by
  rw [vectorSpan_def, vectorSpan_def]
  change Submodule.span ℝ (t • S - t • S) = Submodule.span ℝ (S - S)
  have e : t • S - t • S = t • (S - S) := by
    ext x
    simp only [mem_sub, mem_smul_set]
    constructor
    · rintro ⟨_, ⟨a, ha, rfl⟩, _, ⟨b, hb, rfl⟩, rfl⟩
      exact ⟨a - b, ⟨a, ha, b, hb, rfl⟩, smul_sub t a b⟩
    · rintro ⟨_, ⟨a, ha, b, hb, rfl⟩, rfl⟩
      exact ⟨t • a, ⟨a, ha, rfl⟩, t • b, ⟨b, hb, rfl⟩, (smul_sub t a b).symm⟩
  rw [e, Submodule.span_smul_eq_of_isUnit _ _ ht.isUnit]

/-- A numbering of the points that span a lattice polytope. -/
lemma IsLatticePolytope.exists_fin {P : Set (Fin n → ℝ)} (h : IsLatticePolytope P) :
    ∃ (N : ℕ) (v : Fin N → Fin n → ℝ), 0 < N ∧ (∀ i, v i ∈ lat n) ∧
      P = convexHull ℝ (range v) := by
  obtain ⟨S, hS, hl, rfl⟩ := h
  refine ⟨S.card, fun i => S.equivFin.symm i, Finset.card_pos.mpr hS,
    fun i => hl _ (S.equivFin.symm i).2, ?_⟩
  congr 1
  ext x
  constructor
  · intro hx
    exact ⟨S.equivFin ⟨x, hx⟩, by simp⟩
  · rintro ⟨i, rfl⟩
    exact (S.equivFin.symm i).2

/-- The convex hull of a finite family, written with one coefficient for each index. -/
lemma mem_hull_range {E : Type*} [AddCommGroup E] [Module ℝ E] {N : ℕ} (v : Fin N → E) (x : E) :
    x ∈ convexHull ℝ (range v) ↔
      ∃ a : Fin N → ℝ, (∀ i, 0 ≤ a i) ∧ ∑ i, a i = 1 ∧ ∑ i, a i • v i = x := by
  constructor
  · intro hx
    have hc : Convex ℝ {x | ∃ a : Fin N → ℝ, (∀ i, 0 ≤ a i) ∧ ∑ i, a i = 1 ∧
        ∑ i, a i • v i = x} := by
      rintro _ ⟨a, ha, ha1, rfl⟩ _ ⟨b, hb, hb1, rfl⟩ r s hr hs hrs
      refine ⟨r • a + s • b, fun i => ?_, ?_, ?_⟩
      · exact add_nonneg (mul_nonneg hr (ha i)) (mul_nonneg hs (hb i))
      · simp [Finset.sum_add_distrib, ← Finset.mul_sum, ha1, hb1, hrs]
      · simp [add_smul, mul_smul, Finset.sum_add_distrib, Finset.smul_sum]
    refine convexHull_min ?_ hc hx
    rintro _ ⟨i, rfl⟩
    refine ⟨Pi.single i 1, fun j => ?_, by simp, ?_⟩
    · by_cases h : j = i
      · subst h; simp
      · simp [h]
    · rw [Finset.sum_eq_single i] <;> simp +contextual
  · rintro ⟨a, ha, h1, rfl⟩
    exact (convex_convexHull ℝ _).sum_mem (fun i _ => ha i) h1
      fun i _ => subset_convexHull ℝ _ (mem_range_self i)

/-- Stars and bars: the number of tuples of whole numbers on `I` with the sum `s`. -/
lemma card_tuples {N d : ℕ} (I : Finset (Fin N)) (hI : I.card = d + 1) (s : ℕ) :
    (I.piAntidiag s).card = (s + d).choose d := by
  have e : (I.piAntidiag s).card = (I.finsuppAntidiag s).card := by
    refine Finset.card_nbij' (fun f => Finsupp.equivFunOnFinite.symm f) (fun f => ⇑f) ?_ ?_ ?_ ?_
    · intro f hf
      rw [Finset.mem_coe, Finset.mem_piAntidiag] at hf
      rw [Finset.mem_coe, Finset.mem_finsuppAntidiag]
      exact ⟨hf.1, fun i hi => hf.2 i (by simpa using hi)⟩
    · intro f hf
      rw [Finset.mem_coe, Finset.mem_finsuppAntidiag] at hf
      rw [Finset.mem_coe, Finset.mem_piAntidiag]
      exact ⟨hf.1, fun i hi => hf.2 (by simpa using hi)⟩
    · intro f _; rfl
    · intro f _; ext; rfl
  rw [e, Finset.card_finsuppAntidiag_nat_eq_choose, hI,
    show d + 1 + s - 1 = s + d by omega, Nat.choose_symm_add]

end Arche.Lessons.LatticePolytopes.Shared
