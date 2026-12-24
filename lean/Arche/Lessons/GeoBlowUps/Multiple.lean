import Arche.Lessons.GeoBlowUps.Shared
import Mathlib.RingTheory.DiscreteValuationRing.Basic
import Mathlib.Topology.Germ
import TauCeti.Analysis.Analytic.Germ
import TauCeti.RingTheory.Polynomial.Resultant.Discriminant

/-! A polynomial over the germs of holomorphic functions that has a multiple zero for all small `x ≠ 0`
is divisible by a square: the algebra in Step 4 of the resolution. -/

open Filter Topology Polynomial TauCeti
namespace Arche.Lessons.GeoBlowUps.Multiple
open Shared
noncomputable section

/-- The ring of germs of holomorphic functions at `0 ∈ ℂ`. -/
abbrev O := analyticGerms ℂ (0 : ℂ)

/-- The coordinate `x`. -/
def coordinate : O := analyticGerms.ofAnalyticAt (fun x => x) analyticAt_id

/-- The value at `0`. -/
def value : O →+* ℂ := (Filter.Germ.valueRingHom (E := ℂ) (x := (0 : ℂ))).comp (analyticGerms ℂ (0 : ℂ)).subtype

lemma value_of (f : ℂ → ℂ) (h : AnalyticAt ℂ f 0) : value (analyticGerms.ofAnalyticAt f h) = f 0 := by
  change Filter.Germ.value ((analyticGerms.ofAnalyticAt f h : O) : Filter.Germ (𝓝 (0 : ℂ)) ℂ) = f 0
  rw [analyticGerms.coe_ofAnalyticAt]; rfl

lemma unit_of {f : ℂ → ℂ} (h : AnalyticAt ℂ f 0) (f0 : f 0 ≠ 0) :
    IsUnit (analyticGerms.ofAnalyticAt f h) := by
  refine IsUnit.of_mul_eq_one (analyticGerms.ofAnalyticAt _ (h.fun_inv f0)) ?_
  rw [← analyticGerms.ofAnalyticAt_mul, ← analyticGerms.ofAnalyticAt_one,
    analyticGerms.ofAnalyticAt_eq_ofAnalyticAt_iff]
  filter_upwards [h.continuousAt.eventually_ne f0] with x hx
  simp [hx]

/-- Every element is `0` or a unit times a power of `x`. -/
lemma factor (f : O) (h : f ≠ 0) : ∃ n : ℕ, Associated (coordinate ^ n) f := by
  obtain ⟨g, a, rfl⟩ := analyticGerms.exists_ofAnalyticAt f
  have t : analyticOrderAt g 0 ≠ ⊤ := fun t => h (by
    rw [analyticGerms.ofAnalyticAt_eq_zero_iff]; exact analyticOrderAt_eq_top.mp t)
  obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.mp t
  obtain ⟨u, au, u0, e⟩ := a.analyticOrderAt_eq_natCast.mp hn.symm
  obtain ⟨v, hv⟩ := unit_of au u0
  refine ⟨n, v, ?_⟩
  rw [hv]
  have : coordinate ^ n = analyticGerms.ofAnalyticAt (fun x => x ^ n) (analyticAt_id.fun_pow n) := by
    induction n with
    | zero => simp only [pow_zero]; rfl
    | succ n ih => clear * -; exact Subtype.ext (by simp only [coordinate]; rfl)
  rw [this, ← analyticGerms.ofAnalyticAt_mul, analyticGerms.ofAnalyticAt_eq_ofAnalyticAt_iff]
  filter_upwards [e] with x hx
  simp [hx]

lemma irreducible : Irreducible coordinate := by
  have n : ¬ IsUnit coordinate := fun u => by
    have := u.map value
    rw [coordinate, value_of] at this; simp at this
  have n0 : coordinate ≠ 0 := by
    rw [coordinate, Ne, analyticGerms.ofAnalyticAt_eq_zero_iff]
    intro h
    obtain ⟨x, hx, x0⟩ := ((h.filter_mono nhdsWithin_le_nhds).and
      (self_mem_nhdsWithin : {(0 : ℂ)}ᶜ ∈ 𝓝[≠] 0)).exists
    exact x0 hx
  refine ⟨n, fun a b h => ?_⟩
  have a0 : a ≠ 0 := by rintro rfl; exact n0 (by rw [h, zero_mul])
  have b0 : b ≠ 0 := by rintro rfl; exact n0 (by rw [h, mul_zero])
  obtain ⟨i, u, hi⟩ := factor a a0
  obtain ⟨j, v, hj⟩ := factor b b0
  rcases Nat.eq_zero_or_pos i with rfl | i0
  · left; rw [← hi]; simp
  rcases Nat.eq_zero_or_pos j with rfl | j0
  · right; rw [← hj]; simp
  exfalso
  obtain ⟨i, rfl⟩ := Nat.exists_eq_succ_of_ne_zero i0.ne'
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero j0.ne'
  apply n
  refine IsUnit.of_mul_eq_one (coordinate ^ i * u * (coordinate ^ j * v)) (mul_left_cancel₀ n0 ?_)
  rw [mul_one]
  calc coordinate * (coordinate * (coordinate ^ i * ↑u * (coordinate ^ j * ↑v)))
      = coordinate ^ (i + 1) * u * (coordinate ^ (j + 1) * v) := by ring
    _ = coordinate := by rw [hi, hj, ← h]

/-- The germs form a principal ideal domain, in fact a discrete valuation ring. -/
instance : IsDiscreteValuationRing O :=
  IsDiscreteValuationRing.ofHasUnitMulPowIrreducibleFactorization
    ⟨coordinate, irreducible, fun {f} h => factor f h⟩

instance : CharZero O := ⟨fun a b h => by
    have := congrArg value h
    simpa using this⟩

/-- The functions that are holomorphic near `0`. -/
def A : Subring (ℂ → ℂ) where
  carrier := {f | AnalyticAt ℂ f 0}
  zero_mem' := analyticAt_const
  one_mem' := analyticAt_const
  add_mem' := AnalyticAt.add
  mul_mem' := AnalyticAt.mul
  neg_mem' := AnalyticAt.neg

/-- The germ of a function. -/
def germ : A →+* O where
  toFun f := analyticGerms.ofAnalyticAt f.1 f.2
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl

lemma germ_surjective : Function.Surjective germ := fun f => by
  obtain ⟨g, a, e⟩ := analyticGerms.exists_ofAnalyticAt f
  exact ⟨⟨g, a⟩, e⟩

/-- The value at `x`. -/
def ev (x : ℂ) : A →+* ℂ := (Pi.evalRingHom (fun _ => ℂ) x).comp A.subtype

/-- Polynomials with the same germs agree for small `x`. -/
lemma agree {p q : A[X]} (h : p.map germ = q.map germ) : ∀ᶠ x in 𝓝 0, p.map (ev x) = q.map (ev x) := by
  have c (n : ℕ) : ∀ᶠ x in 𝓝 0, ev x (p.coeff n) = ev x (q.coeff n) := by
    have := congrArg (fun r => r.coeff n) h
    simp only [coeff_map] at this
    exact (analyticGerms.ofAnalyticAt_eq_ofAnalyticAt_iff (hf := (p.coeff n).2) (hg := (q.coeff n).2)).mp this
  have f := (Filter.eventually_all_finset (Finset.range (max p.natDegree q.natDegree + 1))).mpr fun n _ => c n
  filter_upwards [f] with x hx
  ext n
  rw [coeff_map, coeff_map]
  by_cases hn : n ≤ max p.natDegree q.natDegree
  · exact hx n (Finset.mem_range.mpr (by omega))
  · rw [coeff_eq_zero_of_natDegree_lt (by omega), coeff_eq_zero_of_natDegree_lt (by omega)]

/-- The polynomial `∑ a j (x) y ^ j` in `y` for a fixed `x`. -/
def at' (a : ℕ → ℂ → ℂ) (m : ℕ) (x : ℂ) : ℂ[X] := ∑ j ∈ Finset.range (m + 1), C (a j x) * X ^ j

/-- The function `∑ a j (x) y ^ j` of `x` and `y`. -/
def poly (a : ℕ → ℂ → ℂ) (m : ℕ) (z : ℂ × ℂ) : ℂ := ∑ j ∈ Finset.range (m + 1), a j z.1 * z.2 ^ j

lemma at_eval (a : ℕ → ℂ → ℂ) (m : ℕ) (x y : ℂ) : (at' a m x).eval y = poly a m (x, y) := by
  simp [at', poly, eval_finsetSum]

lemma poly_analytic {a : ℕ → ℂ → ℂ} {m : ℕ} (an : ∀ j ≤ m, AnalyticAt ℂ (a j) 0) (y : ℂ) :
    AnalyticAt ℂ (poly a m) (0, y) :=
  Finset.analyticAt_fun_sum _ fun j hj => ((an j (by simpa [Nat.lt_succ_iff] using hj)).comp_of_eq
    analyticAt_fst rfl).fun_mul (analyticAt_snd.fun_pow j)

/-- If the monic polynomial `∑ a j (x) y ^ j` is `y ^ m` for `x = 0` and has a multiple zero for every
small `x ≠ 0`, it is divisible by a square. -/
theorem multiple {a : ℕ → ℂ → ℂ} {m : ℕ} (an : ∀ j ≤ m, AnalyticAt ℂ (a j) 0)
    (am : a m = fun _ => 1) (a0 : ∀ j < m, a j 0 = 0)
    (d : ∀ᶠ x in 𝓝[≠] (0 : ℂ), ∃ y, (at' a m x).eval y = 0 ∧ (derivative (at' a m x)).eval y = 0) :
    ¬ Reduced (poly a m) := by
  classical
  let co (j : ℕ) : A := if h : j ≤ m then ⟨a j, an j h⟩ else 0
  let P : A[X] := ∑ j ∈ Finset.range (m + 1), C (co j) * X ^ j
  have coP (j : ℕ) : P.coeff j = if j ≤ m then co j else 0 := by
    simp [P, coeff_X_pow]
  have Pev (x : ℂ) : P.map (ev x) = at' a m x := by
    simp only [P, at', Polynomial.map_sum, Polynomial.map_mul, map_C, Polynomial.map_pow, map_X]
    refine Finset.sum_congr rfl fun j hj => ?_
    have : j ≤ m := by simpa [Nat.lt_succ_iff] using hj
    simp only [co, this, dite_true]; rfl
  have com : co m = 1 := by simp only [co, le_refl, dite_true]; exact Subtype.ext am
  have dP : P.natDegree ≤ m := natDegree_le_iff_coeff_eq_zero.mpr fun j hj => by
    rw [coP]; simp [not_le.mpr hj]
  have mP : P.Monic := monic_of_natDegree_le_of_coeff_eq_one m dP (by rw [coP]; simp [com])
  have deg {R : Type} [CommRing R] [IsDomain R] [CharZero R] (φ : A →+* R) :
      (P.map φ).Monic ∧ (P.map φ).natDegree = m ∧ (derivative (P.map φ)).natDegree = m - 1 := by
    have h1 := mP.map φ
    have h2 : (P.map φ).natDegree = m := by
      refine le_antisymm (natDegree_map_le.trans dP) (le_natDegree_of_ne_zero ?_)
      rw [coeff_map, coP]; simp [com]
    exact ⟨h1, h2, by rw [natDegree_derivative, h2]⟩
  -- the discriminant, up to a sign
  let D : A := resultant P (derivative P) m (m - 1)
  have ev0 (x : ℂ) (h : ∃ y, (at' a m x).eval y = 0 ∧ (derivative (at' a m x)).eval y = 0) : ev x D = 0 := by
    obtain ⟨y, h1, h2⟩ := h
    obtain ⟨g1, g2, g3⟩ := deg (ev x)
    have : resultant (P.map (ev x)) (derivative (P.map (ev x))) = 0 := by
      rw [resultant_eq_zero_iff]
      refine ⟨Or.inl g1.ne_zero, fun ⟨u, v, e⟩ => ?_⟩
      have := congrArg (eval y) e
      rw [Pev] at this
      simp [h1, h2] at this
    rw [g2, g3, derivative_map, resultant_map_map] at this
    exact this
  have D0 : germ D = 0 := by
    refine (analyticGerms.ofAnalyticAt_eq_zero_iff (hf := D.2)).mpr ?_
    have f : ∃ᶠ x in 𝓝[≠] (0 : ℂ), D.1 x = 0 := (d.mono ev0).frequently
    exact D.2.frequently_zero_iff_eventually_zero.mp f
  -- Gauss's lemma
  have ns : ¬ Squarefree (P.map germ) := fun s => by
    obtain ⟨-, g2, g3⟩ := deg germ
    have := s.resultant_derivative_ne_zero
    rw [g2, g3, derivative_map, resultant_map_map] at this
    exact this D0
  simp only [Squarefree, not_forall] at ns
  obtain ⟨q, ⟨s, hs⟩, nq⟩ := ns
  obtain ⟨Q, rfl⟩ := Polynomial.map_surjective germ germ_surjective q
  obtain ⟨S, rfl⟩ := Polynomial.map_surjective germ germ_surjective s
  have near : ∀ᶠ x in 𝓝 0, P.map (ev x) = (Q * Q * S).map (ev x) := agree (by simpa using hs)
  let fn (R : A[X]) (z : ℂ × ℂ) : ℂ := (R.map (ev z.1)).eval z.2
  have afn (R : A[X]) : AnalyticAt ℂ (fn R) 0 := by
    have : fn R = fun z => ∑ i ∈ Finset.range (R.natDegree + 1), (R.coeff i).1 z.1 * z.2 ^ i := by
      funext z; simp only [fn, eval_map, eval₂_eq_sum_range]; rfl
    rw [this]
    exact Finset.analyticAt_fun_sum _ fun i _ => ((R.coeff i).2.comp_of_eq
      analyticAt_fst rfl).fun_mul (analyticAt_snd.fun_pow i)
  -- the factor vanishes at `0`
  have Q0 : fn Q 0 = 0 := by
    have e0 : P.map (ev 0) = X ^ m := by
      rw [Pev, at', Finset.sum_range_succ, Finset.sum_eq_zero fun j hj => by
        rw [a0 j (Finset.mem_range.mp hj)]; simp, am]; simp
    have dv : Q.map (ev 0) ∣ X ^ m := by
      rw [← e0, near.self_of_nhds]; exact ⟨(Q * S).map (ev 0), by simp; ring⟩
    obtain ⟨k, -, ⟨u, hu⟩⟩ := (dvd_prime_pow prime_X m).mp dv
    have ek : fn Q 0 * (u : ℂ[X]).eval 0 = 0 ^ k := by
      have := congrArg (eval 0) hu
      simpa [fn] using this
    rcases Nat.eq_zero_or_pos k with rfl | k0
    · -- then `Q` would be a unit
      exfalso
      apply nq
      have lead : IsUnit (Q.map germ).leadingCoeff := by
        have := congrArg leadingCoeff hs
        rw [(deg germ).1.leadingCoeff, leadingCoeff_mul, leadingCoeff_mul, mul_assoc] at this
        exact IsUnit.of_mul_eq_one _ this.symm
      have v : (Q.map germ).map value = Q.map (ev 0) := by 
        rw [Polynomial.map_map]
        congr 1
      have dg : (Q.map germ).natDegree = 0 := by
        have h1 : ((Q.map germ).map value).natDegree = (Q.map germ).natDegree :=
          natDegree_map_of_leadingCoeff_ne_zero _ (lead.map value).ne_zero
        rw [← h1, v]
        exact natDegree_eq_zero_of_isUnit (IsUnit.of_mul_eq_one _ (hu.trans (pow_zero _)))
      rw [eq_C_of_natDegree_eq_zero dg]
      rw [leadingCoeff, dg] at lead
      exact isUnit_C.mpr lead
    · rw [zero_pow k0.ne'] at ek
      refine (mul_eq_zero.mp ek).resolve_right ?_
      exact ((u.isUnit.map (evalRingHom (0 : ℂ))).ne_zero)
  refine not_not.mpr ⟨fn Q, fn S, afn Q, afn S, Q0, ?_⟩
  have t1 : Tendsto (fun p : ℂ × ℂ => p.1) (𝓝 0) (𝓝 0) := continuous_fst.tendsto 0
  filter_upwards [t1.eventually near] with z hz
  have := congrArg (eval z.2) hz
  rw [Pev, at_eval] at this
  rw [show z = (z.1, z.2) from rfl, this]
  simp [fn, pow_two]
end
end Arche.Lessons.GeoBlowUps.Multiple
