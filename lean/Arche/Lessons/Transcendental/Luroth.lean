import Arche.Lessons.Transcendental.FunctionDegree
import Mathlib.FieldTheory.IntermediateField.Algebraic
import Mathlib.RingTheory.Localization.Integral

/-! Lüroth's theorem, by the degrees of one polynomial in both of its variables.
In `K[X][X]` the inner variable is `x` and the outer variable is `T`. -/

namespace Arche.Lessons.Transcendental.Luroth
open Polynomial IntermediateField Module FunctionDegree

variable {K : Type*} [Field K]

local notation "ι" => algebraMap K[X] (RatFunc K)

/-- Exchanging the variables exchanges the two indices of a coefficient. -/
lemma coeff_swap (f : K[X][X]) (i j : ℕ) :
    ((Bivariate.swap f).coeff j).coeff i = (f.coeff i).coeff j := by
  induction f using Polynomial.induction_on' with
  | add f g hf hg => simp only [map_add, coeff_add, hf, hg]
  | monomial n g =>
    rw [Bivariate.swap_monomial, coeff_mul_C, coeff_map, coeff_C_mul, coeff_X_pow, coeff_monomial]
    by_cases h : i = n
    · subst h; simp
    · simp [h]

/-- Every coefficient has at most the degree in `x` of the whole polynomial. -/
lemma natDegree_coeff_le (f : K[X][X]) (i : ℕ) :
    (f.coeff i).natDegree ≤ (Bivariate.swap f).natDegree := by
  rw [natDegree_le_iff_coeff_eq_zero]
  intro j hj
  rw [← coeff_swap, coeff_eq_zero_of_natDegree_lt hj, coeff_zero]

/-- Step 1: clear the denominators of a monic polynomial `f` over `K(x)`. The result `F = c f` is
primitive, and `c` is its leading coefficient. -/
lemma clear_denominators (f : (RatFunc K)[X]) (hf : f.Monic) :
    ∃ (c : K[X]) (P : K[X][X]), c ≠ 0 ∧ P.IsPrimitive ∧ P.map ι = C (ι c) * f := by
  classical
  let _ : NormalizedGCDMonoid K[X] := UniqueFactorizationMonoid.toNormalizedGCDMonoid _
  obtain ⟨b, hb, hN⟩ := IsLocalization.integerNormalization_spec (nonZeroDivisors K[X]) f
  set N := IsLocalization.integerNormalization (nonZeroDivisors K[X]) f
  have hb0 : ι b ≠ 0 := RatFunc.algebraMap_ne_zero (nonZeroDivisors.ne_zero hb)
  have hN' : N.map ι = C (ι b) * f := by
    rw [hN, Algebra.smul_def, Polynomial.algebraMap_apply]
  have hc0 : ι N.content ≠ 0 := by
    refine RatFunc.algebraMap_ne_zero fun h => ?_
    rw [content_eq_zero_iff] at h
    rw [h, Polynomial.map_zero, eq_comm, mul_eq_zero] at hN'
    exact hN'.elim (fun h => hb0 (C_eq_zero.mp h)) hf.ne_zero
  have hP : N.primPart.map ι = C (ι b / ι N.content) * f := by
    refine mul_left_cancel₀ (C_ne_zero.mpr hc0) ?_
    rw [← map_C, ← Polynomial.map_mul, ← eq_C_content_mul_primPart, hN', map_C, ← mul_assoc,
      ← C_mul, mul_div_cancel₀ _ hc0]
  have hlead : ι (N.primPart.coeff f.natDegree) = ι b / ι N.content := by
    rw [← coeff_map, hP, coeff_C_mul, hf.coeff_natDegree, mul_one]
  refine ⟨N.primPart.coeff f.natDegree, N.primPart, fun h => ?_, isPrimitive_primPart N, ?_⟩
  · rw [h, map_zero, eq_comm] at hlead
    exact div_ne_zero hb0 hc0 hlead
  · rw [hlead, hP]

/-- The polynomial `G(x,T) = q(x) p(T) - p(x) q(T)`. -/
noncomputable def G (p q : K[X]) : K[X][X] := C q * p.map C - C p * q.map C

/-- `G` changes only its sign if `x` and `T` are exchanged. -/
lemma swap_G (p q : K[X]) : Bivariate.swap (G p q) = -G p q := by
  rw [G, map_sub, map_mul, map_mul, Bivariate.swap_C, Bivariate.swap_C, Bivariate.swap_map_C,
    Bivariate.swap_map_C]
  ring

lemma natDegree_G_le (p q : K[X]) : (G p q).natDegree ≤ max p.natDegree q.natDegree := by
  refine (natDegree_sub_le _ _).trans (max_le_max ?_ ?_) <;>
    exact (natDegree_C_mul_le _ _).trans natDegree_map_le

/-- Step 3: if `h(T)` divides `G`, then it is constant. Modulo `h` the relation
`q(x) p̄ = p(x) q̄` holds, and `p(x)`, `q(x)` are linearly independent over `K`. -/
lemma isUnit_of_dvd_G {p q h : K[X]} (hq : q ≠ 0) (hpq : IsCoprime p q)
    (hK : frac p q ∉ (algebraMap K (RatFunc K)).range) (hd : h.map C ∣ G p q) : IsUnit h := by
  -- the coefficient of `x^i` in `G` is `q_i p(T) - p_i q(T)`
  have hdi (i : ℕ) : h ∣ C (q.coeff i) * p - C (p.coeff i) * q := by
    have h1 : C h ∣ Bivariate.swap (G p q) := by
      have := map_dvd (Bivariate.swap (R := K)) hd
      rwa [Bivariate.swap_map_C] at this
    have h2 := (C_dvd_iff_dvd_coeff _ _).mp h1 i
    rw [G, map_sub, map_mul, map_mul, Bivariate.swap_C, Bivariate.swap_C, Bivariate.swap_map_C,
      Bivariate.swap_map_C, coeff_sub, coeff_mul_C, coeff_mul_C, coeff_map, coeff_map] at h2
    exact h2
  -- `p` and `q` are linearly independent, so some 2 by 2 determinant is not zero
  obtain ⟨i, j, hij⟩ : ∃ i j, p.coeff i * q.coeff j - p.coeff j * q.coeff i ≠ 0 := by
    by_contra! hall
    obtain ⟨j, hj⟩ : ∃ j, q.coeff j ≠ 0 := ⟨q.natDegree, leadingCoeff_ne_zero.mpr hq⟩
    have : C (p.coeff j / q.coeff j) * q = p := by
      ext i
      rw [coeff_C_mul, div_mul_eq_mul_div, div_eq_iff hj, ← sub_eq_zero, ← neg_sub, hall i j,
        neg_zero]
    refine hK ⟨p.coeff j / q.coeff j, ?_⟩
    rw [frac, eq_div_iff (RatFunc.algebraMap_ne_zero hq),
      IsScalarTower.algebraMap_apply K K[X] (RatFunc K), ← map_mul, algebraMap_eq, this]
  have hu : IsUnit (C (p.coeff i * q.coeff j - p.coeff j * q.coeff i)) :=
    isUnit_C.mpr (IsUnit.mk0 _ hij)
  refine hpq.isUnit_of_dvd' (hu.dvd_mul_left.mp ?_) (hu.dvd_mul_left.mp ?_)
  · have := dvd_sub ((hdi j).mul_left (C (p.coeff i))) ((hdi i).mul_left (C (p.coeff j)))
    convert this using 1
    simp only [C_sub, C_mul]; ring
  · have := dvd_sub ((hdi j).mul_left (C (q.coeff i))) ((hdi i).mul_left (C (q.coeff j)))
    convert this using 1
    simp only [C_sub, C_mul]; ring

/-- Steps 2 and 3, for the degrees: if `f` over `K(x)` is monic with a coefficient
`r = p(x)/q(x)` that is not constant, and `f` divides `p(T) - r q(T)`, then the degree of `f` is
`max (deg p) (deg q)`. -/
lemma natDegree_eq {p q : K[X]} (hq : q ≠ 0) (hpq : IsCoprime p q)
    (hK : frac p q ∉ (algebraMap K (RatFunc K)).range) (f : (RatFunc K)[X]) (hf : f.Monic)
    {i : ℕ} (hi : f.coeff i = frac p q)
    (hdvd : f ∣ p.map (algebraMap K _) - C (frac p q) * q.map (algebraMap K _)) :
    f.natDegree = max p.natDegree q.natDegree := by
  classical
  obtain ⟨c, P, hc, hP, hPf⟩ := clear_denominators f hf
  have hι : (ι).comp C = algebraMap K (RatFunc K) :=
    (IsScalarTower.algebraMap_eq K K[X] (RatFunc K)).symm
  have hGmap : (G p q).map ι =
      C (ι q) * (p.map (algebraMap K _) - C (frac p q) * q.map (algebraMap K _)) := by
    rw [G, Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_mul, map_C, map_C,
      Polynomial.map_map, Polynomial.map_map, hι, mul_sub, ← mul_assoc, ← C_mul, mul_comm (ι q),
      r_mul hq rfl]
  -- `F` divides `G` in `K[x][T]`
  have hdiv : P ∣ G p q := by
    let _ : NormalizedGCDMonoid K[X] := UniqueFactorizationMonoid.toNormalizedGCDMonoid _
    refine hP.dvd_of_fraction_map_dvd_fraction_map (K := RatFunc K) ?_
    rw [hPf, hGmap]
    exact (((isUnit_C.mpr (IsUnit.mk0 _ (RatFunc.algebraMap_ne_zero hc))).mul_left_dvd).mpr
      hdvd).mul_left _
  obtain ⟨H, hH⟩ := hdiv
  have G0 : G p q ≠ 0 := by
    intro h0
    refine not_isUnit_zero (isUnit_of_dvd_G (h := 0) hq hpq hK ?_)
    rw [h0]; exact dvd_zero _
  -- the coefficients `c` and `c r` of `F` give the lower bound for the degree in `x`
  have low : max p.natDegree q.natDegree ≤ (Bivariate.swap P).natDegree := by
    have h1 : ι (P.coeff f.natDegree) = ι c := by
      rw [← coeff_map, hPf, coeff_C_mul, hf.coeff_natDegree, mul_one]
    have h2 : ι (P.coeff i) = ι c * frac p q := by rw [← coeff_map, hPf, coeff_C_mul, hi]
    have h1' : P.coeff f.natDegree = c := RatFunc.algebraMap_injective K h1
    have h2' : P.coeff i * q = c * p := by
      refine RatFunc.algebraMap_injective K ?_
      rw [map_mul, h2, mul_assoc, r_mul hq rfl, map_mul]
    obtain ⟨e, he⟩ : q ∣ c := hpq.symm.dvd_of_dvd_mul_right (Dvd.intro_left _ h2')
    have e0 : e ≠ 0 := by rintro rfl; exact hc (by rw [he, mul_zero])
    have h3 : P.coeff i = p * e := by
      refine mul_right_cancel₀ hq ?_
      rw [h2', he]; ring
    refine max_le ?_ ?_
    · by_cases p0 : p = 0
      · simp [p0]
      · refine le_trans ?_ (natDegree_coeff_le P i)
        rw [h3, natDegree_mul p0 e0]; exact Nat.le_add_right _ _
    · refine le_trans ?_ (natDegree_coeff_le P f.natDegree)
      rw [h1', he, natDegree_mul hq e0]; exact Nat.le_add_right _ _
  -- so the quotient `h` does not contain `x`
  have hsw : Bivariate.swap (G p q) = Bivariate.swap P * Bivariate.swap H := by rw [hH, map_mul]
  have hs0 : Bivariate.swap P * Bivariate.swap H ≠ 0 := by
    rw [← hsw, swap_G]; exact neg_ne_zero.mpr G0
  have hdeg := natDegree_mul (left_ne_zero_of_mul hs0) (right_ne_zero_of_mul hs0)
  rw [← hsw, swap_G, natDegree_neg] at hdeg
  have up := natDegree_G_le p q
  have hH0 : (Bivariate.swap H).natDegree = 0 := by omega
  have hHh : H = ((Bivariate.swap H).coeff 0).map C := by
    rw [← Bivariate.swap_C, ← eq_C_of_natDegree_eq_zero hH0, Bivariate.swap_swap_apply]
  have unit := isUnit_of_dvd_G hq hpq hK (h := (Bivariate.swap H).coeff 0)
    (by rw [← hHh]; exact Dvd.intro_left _ hH.symm)
  have degT : (G p q).natDegree = P.natDegree := by
    have h0 : P * H ≠ 0 := hH ▸ G0
    have hu : H.natDegree = 0 := by
      rw [hHh]; exact Nat.le_zero.mp (natDegree_map_le.trans (natDegree_eq_zero_of_isUnit unit).le)
    rw [hH, natDegree_mul (left_ne_zero_of_mul h0) (right_ne_zero_of_mul h0), hu, add_zero]
  have degP : P.natDegree = f.natDegree := by
    rw [← natDegree_map_eq_of_injective (RatFunc.algebraMap_injective K) P, hPf, natDegree_C_mul
      (RatFunc.algebraMap_ne_zero hc)]
  omega

/-- `fld.transcendental.lueroth.proof`, Lüroth's theorem: every field `L` with `K ⊊ L ⊆ K(x)` is
`K(r)` for some `r` in `K(x)` that is not in `K`, and such an `r` is transcendental over `K`. -/
theorem luroth (L : IntermediateField K (RatFunc K)) (hL : L ≠ ⊥) :
    ∃ r : RatFunc K, r ∉ (algebraMap K (RatFunc K)).range ∧ Transcendental K r ∧ L = K⟮r⟯ := by
  -- Step 1
  obtain ⟨u, huL, huK⟩ : ∃ u ∈ L, u ∉ (algebraMap K (RatFunc K)).range := by
    by_contra! h
    exact hL (le_bot_iff.mp fun u hu => mem_bot.mpr (h u hu))
  obtain ⟨p₀, q₀, hq₀, -, hu⟩ := exists_lowest u
  have alg : IsAlgebraic L (RatFunc.X : RatFunc K) := isAlgebraic_X hq₀ hu huK L huL
  set f := minpoly L (RatFunc.X : RatFunc K) with hf
  have fmonic : f.Monic := minpoly.monic alg.isIntegral
  obtain ⟨i, hi⟩ : ∃ i, ((f.coeff i : L) : RatFunc K) ∉ (algebraMap K (RatFunc K)).range := by
    by_contra! h
    have hl : f ∈ lifts (algebraMap K L) := by
      rw [lifts_iff_coeff_lifts]
      intro n
      obtain ⟨a, ha⟩ := h n
      exact ⟨a, Subtype.ext ha⟩
    obtain ⟨g, hg⟩ := (mem_lifts f).mp hl
    refine transcendental_X ⟨g, fun g0 => fmonic.ne_zero (by rw [← hg, g0, Polynomial.map_zero]), ?_⟩
    rw [← aeval_map_algebraMap L, hg, hf, minpoly.aeval]
  set r : RatFunc K := ((f.coeff i : L) : RatFunc K) with hr
  obtain ⟨p, q, hq, hpq, hrpq⟩ := exists_lowest r
  have hrL : r ∈ L := (f.coeff i).2
  have hK : frac p q ∉ (algebraMap K (RatFunc K)).range := hrpq ▸ hi
  -- Steps 2 and 3: `[K(x) : L] = max (deg p) (deg q)`
  have degL : f.natDegree = max p.natDegree q.natDegree := by
    rw [← natDegree_map_eq_of_injective (algebraMap L (RatFunc K)).injective f]
    refine natDegree_eq hq hpq hK _ (fmonic.map _) (i := i) ?_ ?_
    · rw [coeff_map, ← hrpq]; rfl
    · have h1 := Polynomial.map_dvd (algebraMap L (RatFunc K))
        (minpoly.dvd L _ (aeval_F hq hrpq L ⟨r, hrL⟩ rfl))
      rw [F, Polynomial.map_sub, Polynomial.map_mul, map_C, Polynomial.map_map, Polynomial.map_map,
        ← IsScalarTower.algebraMap_eq] at h1
      rw [← hrpq]; exact h1
  -- Step 4
  have h4 := (function_degree p q hq (fun d hp hq' =>
      natDegree_eq_zero_of_isUnit (hpq.isUnit_of_dvd' hp hq')) hK)
  rw [← hrpq] at h4
  have := h4.2.1
  refine ⟨r, hi, h4.1, (eq_of_le_of_finrank_eq' (adjoin_simple_le_iff.mpr hrL) ?_).symm⟩
  rw [h4.2.2, finrank_eq L alg, ← hf, degL]

end Arche.Lessons.Transcendental.Luroth
