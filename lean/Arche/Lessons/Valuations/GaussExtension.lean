import Arche.Lessons.Valuations.Shared
import Mathlib.FieldTheory.RatFunc.Basic

/-! Valuations of polynomials: the least value of the coefficients. -/

namespace Arche.Lessons.Valuations.GaussExtension
open Polynomial Shared

variable {Γ : Type*} [AddCommGroup Γ] [LinearOrder Γ] [IsOrderedAddMonoid Γ]
  {K : Type*} [Field K] (v : AddValuation K (WithTop Γ))

/-- `w f = min v(a_i)`, over the nonzero coefficients (`∞` for `f = 0`). -/
noncomputable def least (f : K[X]) : WithTop Γ := f.support.inf fun i => v (f.coeff i)

lemma least_le (f : K[X]) (i : ℕ) : least v f ≤ v (f.coeff i) := by
  by_cases h : f.coeff i = 0
  · rw [h, v.map_zero]; exact le_top
  · exact Finset.inf_le (mem_support_iff.mpr h)

lemma le_least {f : K[X]} {g : WithTop Γ} (h : ∀ i, g ≤ v (f.coeff i)) : g ≤ least v f :=
  Finset.le_inf fun i _ => h i

/-- The minimum is attained, and there is a least index at which it is. -/
lemma first {f : K[X]} (hf : f ≠ 0) :
    ∃ p, v (f.coeff p) = least v f ∧ ∀ i < p, least v f < v (f.coeff i) := by
  classical
  have ex : ∃ p, v (f.coeff p) = least v f := by
    obtain ⟨p, _, hp⟩ := Finset.exists_mem_eq_inf f.support
      (Polynomial.support_nonempty.mpr hf) (fun i => v (f.coeff i))
    exact ⟨p, hp.symm⟩
  exact ⟨Nat.find ex, Nat.find_spec ex, fun i hi =>
    lt_of_le_of_ne (least_le v f i) (Ne.symm (Nat.find_min ex hi))⟩

lemma least_ne_top {f : K[X]} (h : least v f = ⊤) : f = 0 := by
  by_contra hf
  obtain ⟨p, hp, -⟩ := first v hf
  have z : f.coeff p = 0 := v.top_iff.mp (hp.trans h)
  obtain ⟨q, hq⟩ := Polynomial.support_nonempty.mpr hf
  exact mem_support_iff.mp hq (v.top_iff.mp (top_le_iff.mp (h ▸ least_le v f q)))

/-- Step 1. The coefficient at the sum of the two first indices of least value has the value
`w f + w g`, and no coefficient has a smaller one. -/
lemma least_mul (f g : K[X]) : least v (f * g) = least v f + least v g := by
  classical
  by_cases hf : f = 0
  · simp [hf, least]
  by_cases hg : g = 0
  · simp [hg, least]
  apply le_antisymm
  · obtain ⟨p, hp, lp⟩ := first v hf
    obtain ⟨q, hq, lq⟩ := first v hg
    have ft : least v f ≠ ⊤ := fun h => hf (least_ne_top v h)
    have gt : least v g ≠ ⊤ := fun h => hg (least_ne_top v h)
    have key : v ((f * g).coeff (p + q)) = least v f + least v g := by
      have mem : (p, q) ∈ Finset.antidiagonal (p + q) := Finset.mem_antidiagonal.mpr rfl
      rw [coeff_mul, ← Finset.add_sum_erase _ _ mem]
      have main : v (f.coeff p * g.coeff q) = least v f + least v g := by rw [v.map_mul, hp, hq]
      rw [← main]
      apply v.map_add_eq_of_lt_left
      rw [main]
      apply v.map_lt_sum (WithTop.add_ne_top.mpr ⟨ft, gt⟩)
      rintro ⟨i, j⟩ hij
      obtain ⟨ne, hij⟩ := Finset.mem_erase.mp hij
      have hs := Finset.mem_antidiagonal.mp hij
      rw [v.map_mul]
      have cases : i < p ∨ j < q := by
        by_contra! h
        exact ne (Prod.ext (by dsimp at hs ⊢; omega) (by dsimp at hs ⊢; omega))
      rcases cases with h | h
      · exact WithTop.add_lt_add_of_lt_of_le gt (lp i h) (least_le v g j)
      · exact WithTop.add_lt_add_of_le_of_lt ft (least_le v f i) (lq j h)
    rw [← key]; exact least_le v _ _
  · refine le_least v fun n => ?_
    rw [coeff_mul]
    refine v.map_le_sum fun x _ => ?_
    rw [v.map_mul]
    exact add_le_add (least_le v f _) (least_le v g _)

/-- `w` on polynomials; the inequality for sums holds for each coefficient. -/
noncomputable def onPolynomials : AddValuation K[X] (WithTop Γ) :=
  AddValuation.of (least v) (by simp [least])
    (by
      have h : (1 : K[X]).support = {0} := by simpa using support_C (R := K) one_ne_zero
      simp [least, h])
    (fun f g => le_least v fun i => by
      rw [coeff_add]
      exact (min_le_min (least_le v f i) (least_le v g i)).trans (v.map_add _ _))
    (least_mul v)

lemma onPolynomials_apply (f : K[X]) : onPolynomials v f = least v f := rfl

/-- Step 3. A factor with highest coefficient `1` has a value `≤ 0`. -/
lemma least_monic {g : K[X]} (hg : g.Monic) : least v g ≤ 0 := by
  have h := least_le v g g.natDegree
  rwa [hg.coeff_natDegree, v.map_one] at h

/-- `ring.valuations.gauss-extension.proof`. There is exactly one valuation `w` of `K(X)` with
`w f = min v(a_i)` for polynomials `f = ∑ a_i X^i ≠ 0` and `w (f / g) = w f - w g`; it is
additive on products of polynomials and has the value group of `v`; and the factors with highest
coefficient `1` of such a polynomial over the ring of `v` have their coefficients in this ring. -/
theorem gaussExtension :
    (∃ w : AddValuation (RatFunc K) (WithTop Γ),
      (∀ f : K[X], ∀ hf : f ≠ 0, w (algebraMap K[X] (RatFunc K) f) =
        f.support.inf' (Polynomial.support_nonempty.mpr hf) fun i => v (f.coeff i)) ∧
      (∀ f g : K[X], g ≠ 0 →
        w (algebraMap K[X] (RatFunc K) f / algebraMap K[X] (RatFunc K) g) =
          w (algebraMap K[X] (RatFunc K) f) - w (algebraMap K[X] (RatFunc K) g)) ∧
      (∀ f g : K[X], w (algebraMap K[X] (RatFunc K) (f * g)) =
        w (algebraMap K[X] (RatFunc K) f) + w (algebraMap K[X] (RatFunc K) g)) ∧
      {γ | ∃ z : RatFunc K, z ≠ 0 ∧ w z = γ} = {γ | ∃ a : K, a ≠ 0 ∧ v a = γ} ∧
      ∀ w' : AddValuation (RatFunc K) (WithTop Γ),
        (∀ f : K[X], ∀ hf : f ≠ 0, w' (algebraMap K[X] (RatFunc K) f) =
          f.support.inf' (Polynomial.support_nonempty.mpr hf) fun i => v (f.coeff i)) → w' = w) ∧
    (∀ f g h : K[X], g.Monic → h.Monic → f = g * h → f.Monic → (∀ i, 0 ≤ v (f.coeff i)) →
      (∀ i, 0 ≤ v (g.coeff i)) ∧ ∀ i, 0 ≤ v (h.coeff i)) := by
  have hw : ∀ f, onPolynomials v f = ⊤ → f = 0 := fun f h => least_ne_top v h
  constructor
  · refine ⟨extend (K := RatFunc K) (onPolynomials v) hw, ?_, ?_, ?_, ?_, ?_⟩
    · intro f hf
      rw [extend_algebraMap, onPolynomials_apply, least, Finset.inf'_eq_inf]
    · intro f g hg
      rw [extend_div _ hw _ hg, extend_algebraMap, extend_algebraMap]
    · intro f g
      rw [extend_algebraMap, extend_algebraMap, extend_algebraMap]; exact least_mul v f g
    · ext γ
      constructor
      · rintro ⟨z, hz, rfl⟩
        obtain ⟨f, g, hg, rfl⟩ := IsFractionRing.div_surjective (A := K[X]) z
        have hg0 := nonZeroDivisors.ne_zero hg
        have hf0 : f ≠ 0 := by rintro rfl; simp at hz
        obtain ⟨p, hp, -⟩ := first v hf0
        obtain ⟨q, hq, -⟩ := first v hg0
        have pz : f.coeff p ≠ 0 := fun h => hf0 (least_ne_top v (by rw [← hp, h, v.map_zero]))
        have qz : g.coeff q ≠ 0 := fun h => hg0 (least_ne_top v (by rw [← hq, h, v.map_zero]))
        exact ⟨f.coeff p / g.coeff q, div_ne_zero pz qz, by
          rw [extend_div _ hw _ hg0, v.map_div, hp, hq]; rfl⟩
      · rintro ⟨a, ha, rfl⟩
        refine ⟨algebraMap K[X] (RatFunc K) (C a), by simpa using ha, ?_⟩
        rw [extend_algebraMap, onPolynomials_apply, least, support_C ha]
        simp
    · intro w' h'
      have same (f : K[X]) : w' (algebraMap K[X] (RatFunc K) f) = least v f := by
        by_cases hf : f = 0
        · simp [hf, least]
        · rw [h' f hf, least, Finset.inf'_eq_inf]
      ext z
      obtain ⟨f, g, hg, rfl⟩ := IsFractionRing.div_surjective (A := K[X]) z
      rw [extend_div _ hw _ (nonZeroDivisors.ne_zero hg), w'.map_div, same, same]; rfl
  · intro f g h hg hh e hf hR
    have wf : least v f = 0 := le_antisymm (least_monic v hf) (le_least v hR)
    have sum : least v g + least v h = 0 := by rw [← least_mul, ← e, wf]
    have g0 := least_monic v hg
    have h0 := least_monic v hh
    have eg : 0 ≤ least v g := by
      calc 0 = least v g + least v h := sum.symm
        _ ≤ least v g + 0 := by gcongr
        _ = least v g := add_zero _
    have eh : 0 ≤ least v h := by
      calc 0 = least v g + least v h := sum.symm
        _ ≤ 0 + least v h := by gcongr
        _ = least v h := zero_add _
    exact ⟨fun i => eg.trans (least_le v g i), fun i => eh.trans (least_le v h i)⟩

end Arche.Lessons.Valuations.GaussExtension
