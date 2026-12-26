import Arche.Lessons.Next.N9Grid.Bases
import Mathlib.LinearAlgebra.Basis.Basic
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
import Mathlib.RingTheory.Ideal.Span
import Mathlib.NumberTheory.Zsqrtd.Basic
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.Polynomial.Degree.Units
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic

/-!
# A basis of the solutions, and ideals without one (x.mod.grid.bases)
-/

open Module Submodule

namespace Arche.Lessons.Next.N9Grid.IdealsWithoutBasis

/-! ### Part (a) -/

/-- The integer solutions of `6x + 10y + 15z = 0`. -/
def solutions : Submodule ℤ (Fin 3 → ℤ) where
  carrier := {v | 6 * v 0 + 10 * v 1 + 15 * v 2 = 0}
  zero_mem' := by simp
  add_mem' := by
    intro u v hu hv
    simp only [Set.mem_ofPred_eq, Pi.add_apply] at *
    linear_combination hu + hv
  smul_mem' := by
    intro c v hv
    simp only [Set.mem_ofPred_eq, Pi.smul_apply, smul_eq_mul] at *
    linear_combination c * hv

lemma mem_solutions (v : Fin 3 → ℤ) :
    v ∈ solutions ↔ 6 * v 0 + 10 * v 1 + 15 * v 2 = 0 := Iff.rfl

/-- Step 1. The last coordinate is even; take away a multiple of `(0, 3, -2)`. -/
theorem part_a : ∃ b : Basis (Fin 2) ℤ solutions,
    (b 0 : Fin 3 → ℤ) = ![5, -3, 0] ∧ (b 1 : Fin 3 → ℤ) = ![0, 3, -2] := by
  let u : solutions := ⟨![5, -3, 0], by simp [mem_solutions]⟩
  let v : solutions := ⟨![0, 3, -2], by simp [mem_solutions]⟩
  have li : LinearIndependent ℤ ![u, v] := by
    rw [LinearIndependent.pair_iff]
    intro s t e
    have e := congrArg Subtype.val e
    have e0 := congrFun e 0
    have e2 := congrFun e 2
    simp [u, v] at e0 e2
    exact ⟨e0, e2⟩
  have sp : ⊤ ≤ span ℤ (Set.range ![u, v]) := by
    rintro ⟨w, hw⟩ _
    rw [mem_solutions] at hw
    -- the last coordinate is even
    obtain ⟨t, ht⟩ : ∃ t, w 2 = -2 * t := ⟨-(w 2 / 2), by omega⟩
    -- the rest has the last coordinate `0`, so `3 x = -5 y`
    have rest : 3 * w 0 = -5 * (w 1 - 3 * t) := by rw [ht] at hw; linarith
    obtain ⟨k, hk⟩ : ∃ k, w 0 = 5 * k := ⟨w 0 / 5, by omega⟩
    have hy : w 1 - 3 * t = -3 * k := by rw [hk] at rest; linarith
    rw [Matrix.range_cons, Matrix.range_cons, Matrix.range_empty, Set.union_empty,
      Set.singleton_union, mem_span_pair]
    refine ⟨k, t, Subtype.ext (funext fun i => ?_)⟩
    fin_cases i <;> simp [u, v] <;> linarith
  exact ⟨Basis.mk li sp, by simp [u], by simp [v]⟩

/-! ### Part (b) -/

/-- The ideal has no basis over the ring, finite or not. -/
def NoBasis {R : Type*} [CommRing R] (I : Ideal R) : Prop :=
  ∀ ι : Type*, IsEmpty (Basis ι R I)

/-- By step 2 of the proof of mod.grid.bases a basis of an ideal has at most one member. So an ideal with a basis has one generator. -/
lemma one_generator {R : Type*} [CommRing R] [Nontrivial R] {I : Ideal R} {ι : Type*}
    (b : Basis ι R I) : ∃ c, I = Ideal.span {c} := by
  obtain ⟨c, hc⟩ := Bases.step2_principal (Bases.HasBasis.of_basis b)
  exact ⟨c, hc⟩

/-- In `ℤ/6` the ideal is `{0, 3}`, and neither member is in a basis. -/
theorem zmod_six : ((Ideal.span {(3 : ZMod 6)} : Ideal (ZMod 6)) : Set (ZMod 6)) = {0, 3} ∧
    NoBasis (Ideal.span {(3 : ZMod 6)}) := by
  have h : ((Ideal.span {(3 : ZMod 6)} : Ideal (ZMod 6)) : Set (ZMod 6)) = {0, 3} := by
    ext x
    rw [SetLike.mem_coe, Ideal.mem_span_singleton']
    revert x
    decide
  refine ⟨h, fun ι => ⟨fun b => ?_⟩⟩
  -- `2` kills every member of the ideal
  have kill (x : Ideal.span {(3 : ZMod 6)}) : (2 : ZMod 6) • x = 0 := by
    have hx : (x : ZMod 6) ∈ ({0, 3} : Set (ZMod 6)) := h ▸ x.2
    apply Subtype.ext
    change (2 : ZMod 6) * x = 0
    rcases hx with e | e <;> rw [e] <;> decide
  rcases isEmpty_or_nonempty ι with e | ⟨⟨i⟩⟩
  · have : Subsingleton (Ideal.span {(3 : ZMod 6)}) := b.repr.toEquiv.subsingleton
    have := congrArg Subtype.val
      (Subsingleton.elim (⟨3, Ideal.mem_span_singleton_self _⟩ : Ideal.span {(3 : ZMod 6)}) 0)
    exact absurd this (by decide)
  · have := congrArg (fun y => b.repr y i) (kill (b i))
    simp at this
    exact absurd this (by decide)

/-- `ℤ[√-5]`. -/
abbrev S := Zsqrtd (-5)

lemma mem_two_ideal (z : S) :
    z ∈ (Ideal.span {2, ⟨1, 1⟩} : Ideal S) ↔ 2 ∣ z.re - z.im := by
  rw [Ideal.mem_span_pair]
  constructor
  · rintro ⟨x, y, rfl⟩
    simp only [Zsqrtd.re_add, Zsqrtd.im_add, Zsqrtd.re_mul, Zsqrtd.im_mul, Zsqrtd.re_ofNat,
      Zsqrtd.im_ofNat]
    exact ⟨x.re - x.im - 3 * y.im, by push_cast; ring⟩
  · rintro ⟨k, hk⟩
    refine ⟨⟨k, 0⟩, ⟨z.im, 0⟩, ?_⟩
    ext <;> simp; linarith

theorem sqrt_five : NoBasis (Ideal.span {2, ⟨1, 1⟩} : Ideal S) := by
  refine fun ι => ⟨fun b => ?_⟩
  obtain ⟨c, hc⟩ := one_generator b
  have d1 : c ∣ 2 := Ideal.mem_span_singleton.mp (hc ▸ Ideal.subset_span (by simp))
  have d2 : c ∣ (⟨1, 1⟩ : S) := Ideal.mem_span_singleton.mp (hc ▸ Ideal.subset_span (by simp))
  have n1 : c.norm ∣ 4 := by
    obtain ⟨x, hx⟩ := d1
    exact ⟨x.norm, by rw [← Zsqrtd.norm_mul, ← hx]; rfl⟩
  have n2 : c.norm ∣ 6 := by
    obtain ⟨x, hx⟩ := d2
    exact ⟨x.norm, by rw [← Zsqrtd.norm_mul, ← hx]; rfl⟩
  have n : c.norm ∣ 2 := by simpa using dvd_sub n2 n1
  have hn : c.norm = c.re ^ 2 + 5 * c.im ^ 2 := by rw [Zsqrtd.norm_def]; ring
  have le := Int.le_of_dvd two_pos n
  have im : c.im = 0 := by
    by_contra h
    have : 1 ≤ c.im ^ 2 := by have := sq_pos_of_ne_zero h; omega
    nlinarith [sq_nonneg c.re]
  have re : c.re ^ 2 = 1 := by
    rw [hn, im] at n le
    have h2 : c.re ≤ 1 := by nlinarith
    have h3 : -1 ≤ c.re := by nlinarith
    interval_cases c.re <;> simp_all
  -- so `c` is a unit, but the ideal is not the whole ring
  have cm : c ∈ (Ideal.span {2, ⟨1, 1⟩} : Ideal S) := hc ▸ Ideal.mem_span_singleton_self c
  rw [mem_two_ideal, im, sub_zero] at cm
  obtain ⟨k, hk⟩ := cm
  rw [hk] at re
  have : (2 : ℤ) ∣ 1 := ⟨2 * k ^ 2, by linarith⟩
  norm_num at this

open Polynomial in
theorem int_poly : NoBasis (Ideal.span {2, X} : Ideal ℤ[X]) := by
  refine fun ι => ⟨fun b => ?_⟩
  obtain ⟨c, hc⟩ := one_generator b
  have d1 : c ∣ C 2 := Ideal.mem_span_singleton.mp (hc ▸ Ideal.subset_span (by simp))
  have d2 : c ∣ X := Ideal.mem_span_singleton.mp (hc ▸ Ideal.subset_span (by simp))
  -- a divisor of `2` is an integer
  have deg : c.natDegree = 0 := by
    have := natDegree_le_of_dvd d1 (by simp)
    simpa using this
  obtain ⟨m, rfl⟩ := natDegree_eq_zero.mp deg
  have dm : m ∣ 1 := by simpa using (C_dvd_iff_dvd_coeff m X).mp d2 1
  have one : (1 : ℤ[X]) ∈ (Ideal.span {2, X} : Ideal ℤ[X]) := by
    rw [hc, Ideal.mem_span_singleton]
    simpa using (map_dvd (C : ℤ →+* ℤ[X]) dm)
  -- but `1` is not in the ideal: the constant coefficients there are even
  obtain ⟨x, y, e⟩ := Ideal.mem_span_pair.mp one
  have := congrArg (eval 0) e
  simp at this
  omega

/-! ### Part (c) -/

/-- Step 3. In `ℚ` over `ℤ` nothing but `0` is killed; `{1}` is a maximal independent subset and
each fraction has a multiple in `ℤ`; finitely many fractions have a common one; all fractions
together have none, and this is what the proof of mod.pid.torsion-free needs. -/
theorem part_c :
    (∀ (a : ℤ) (x : ℚ), a • x = 0 → a = 0 ∨ x = 0) ∧
    (LinearIndepOn ℤ id ({1} : Set ℚ) ∧
      ∀ s : Set ℚ, {1} ⊆ s → LinearIndepOn ℤ id s → s = {1}) ∧
    (∀ x : ℚ, ∃ a : ℤ, a ≠ 0 ∧ a • x ∈ span ℤ {(1 : ℚ)}) ∧
    (∀ s : Finset ℚ, ∃ a : ℤ, a ≠ 0 ∧ ∀ x ∈ s, a • x ∈ span ℤ {(1 : ℚ)}) ∧
    (¬ ∃ a : ℤ, a ≠ 0 ∧ ∀ x : ℚ, a • x ∈ span ℤ {(1 : ℚ)}) ∧
    ∀ ι : Type*, IsEmpty (Basis ι ℤ ℚ) := by
  have mul (x : ℚ) : (x.den : ℤ) • x = x.num • (1 : ℚ) := by
    simp [Rat.den_mul_eq_num]
  have frac (x : ℚ) : (x.den : ℤ) • x ∈ span ℤ {(1 : ℚ)} := by
    rw [mul]; exact smul_mem _ _ (mem_span_singleton_self _)
  -- two different fractions are never independent
  have dep {x y : ℚ} (h : LinearIndependent ℤ ![x, y]) : False := by
    rw [LinearIndependent.pair_iff] at h
    have hx : x ≠ 0 := by
      rintro rfl
      exact one_ne_zero (h 1 0 (by simp)).1
    have := (h (y.num * x.den) (-(x.num * y.den)) (by
      have h1 := mul x
      have h2 := mul y
      simp only [zsmul_eq_mul, mul_one, Int.cast_natCast] at h1 h2
      simp only [zsmul_eq_mul]
      push_cast
      linear_combination (y.num : ℚ) * h1 - (x.num : ℚ) * h2)).2
    simp [hx] at this
  refine ⟨fun a x h => by simpa using h, ⟨?_, ?_⟩, fun x => ⟨x.den, by simp, frac x⟩,
    fun s => ?_, ?_, ?_⟩
  · exact LinearIndepOn.singleton (by simp)
  · intro s hs li
    refine Set.Subset.antisymm (fun x hx => ?_) hs
    by_contra ne
    have := li.linearIndependent.comp ![⟨x, hx⟩, ⟨1, hs rfl⟩] (by
      intro i j
      fin_cases i <;> fin_cases j <;> simp [Ne.symm ne]; exact fun h => ne h)
    exact dep (x := x) (y := 1) (by convert this using 1; ext i; fin_cases i <;> rfl)
  · -- multiply the denominators
    refine ⟨∏ x ∈ s, (x.den : ℤ), Finset.prod_ne_zero_iff.mpr (by simp), fun x hx => ?_⟩
    rw [← Finset.prod_erase_mul _ _ hx, mul_smul]
    exact smul_mem _ _ (frac x)
  · rintro ⟨a, ha, h⟩
    obtain ⟨k, hk⟩ := mem_span_singleton.mp (h (1 / (2 * a)))
    have ha' : (a : ℚ) ≠ 0 := by exact_mod_cast ha
    simp only [zsmul_eq_mul, mul_one] at hk
    field_simp at hk
    have : k * 2 = 1 := by exact_mod_cast hk
    omega
  · refine fun ι => ⟨fun b => ?_⟩
    have sub : Subsingleton ι := by
      refine ⟨fun i j => ?_⟩
      by_contra ij
      have := b.linearIndependent.comp ![i, j] (by
        intro k l
        fin_cases k <;> fin_cases l <;> simp [ij, Ne.symm ij])
      exact dep (x := b i) (y := b j) (by convert this using 1; ext i; fin_cases i <;> rfl)
    rcases isEmpty_or_nonempty ι with e | ⟨⟨i⟩⟩
    · have : Subsingleton ℚ := b.repr.toEquiv.subsingleton
      exact one_ne_zero (Subsingleton.elim (1 : ℚ) 0)
    · -- half of the only basis element is no multiple of it
      have : Fintype ι := Fintype.ofSubsingleton i
      have h := b.sum_repr (b i / 2)
      rw [Fintype.sum_subsingleton _ i, zsmul_eq_mul] at h
      have hb := b.ne_zero i
      field_simp at h
      have : 2 * b.repr (b i / 2) i = 1 := by exact_mod_cast h
      omega

/-- x.mod.grid.bases.solution. (a) A basis of the solutions. (b) An ideal without a basis in each of
the three rings. (c) The common multiple is the step that fails for the fractions. -/
theorem solution :
    (∃ b : Basis (Fin 2) ℤ solutions,
      (b 0 : Fin 3 → ℤ) = ![5, -3, 0] ∧ (b 1 : Fin 3 → ℤ) = ![0, 3, -2]) ∧
    ((((Ideal.span {(3 : ZMod 6)} : Ideal (ZMod 6)) : Set (ZMod 6)) = {0, 3} ∧
        NoBasis (Ideal.span {(3 : ZMod 6)})) ∧
      NoBasis (Ideal.span {2, ⟨1, 1⟩} : Ideal S) ∧
      NoBasis (Ideal.span {2, Polynomial.X} : Ideal (Polynomial ℤ))) ∧
    (∀ (a : ℤ) (x : ℚ), a • x = 0 → a = 0 ∨ x = 0) ∧
    (LinearIndepOn ℤ id ({1} : Set ℚ) ∧
      ∀ s : Set ℚ, {1} ⊆ s → LinearIndepOn ℤ id s → s = {1}) ∧
    (∀ x : ℚ, ∃ a : ℤ, a ≠ 0 ∧ a • x ∈ span ℤ {(1 : ℚ)}) ∧
    (∀ s : Finset ℚ, ∃ a : ℤ, a ≠ 0 ∧ ∀ x ∈ s, a • x ∈ span ℤ {(1 : ℚ)}) ∧
    (¬ ∃ a : ℤ, a ≠ 0 ∧ ∀ x : ℚ, a • x ∈ span ℤ {(1 : ℚ)}) ∧
    ∀ ι : Type*, IsEmpty (Basis ι ℤ ℚ) :=
  ⟨part_a, ⟨zmod_six, sqrt_five, int_poly⟩, part_c⟩

end Arche.Lessons.Next.N9Grid.IdealsWithoutBasis
