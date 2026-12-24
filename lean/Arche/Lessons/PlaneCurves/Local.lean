import Arche.Lessons.PlaneCurves.Decompose
import Mathlib.RingTheory.Nakayama
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.RingTheory.LocalRing.ResidueField.Basic

/-!
geo.plane-curves.local.proof: the rules for intersection numbers in the affine plane.
Steps 1 and 2 (e) are in `Decompose`.
-/

namespace Arche.Lessons.PlaneCurves.Local
open MvPolynomial Basic Decompose
noncomputable section
variable {k : Type*} [Field k]

/-! ### Part (a), first half, and part (b) -/

theorem interNum_eq_zero {f g : Aff k} {a : Fin 2 → k} :
    interNum f g a = 0 ↔ eval a f ≠ 0 ∨ eval a g ≠ 0 := by
  rw [interNum_eq_length, Module.length_eq_zero_iff, Ideal.Quotient.subsingleton_iff]
  constructor
  · intro h
    by_contra hn
    push Not at hn
    have hle : locIdeal f g a ≤ IsLocalRing.maximalIdeal (Loc a) := by
      refine Ideal.span_le.mpr ?_
      rintro _ (rfl | rfl)
      · exact fun hu => isUnit_toLoc.mp hu hn.1
      · exact fun hu => isUnit_toLoc.mp hu hn.2
    exact (IsLocalRing.maximalIdeal.isMaximal (Loc a)).ne_top (top_le_iff.mp (h ▸ hle))
  · rintro (h | h)
    · exact Ideal.eq_top_of_isUnit_mem _ (Ideal.subset_span (by simp)) (isUnit_toLoc.mpr h)
    · exact Ideal.eq_top_of_isUnit_mem _ (Ideal.subset_span (by simp)) (isUnit_toLoc.mpr h)

lemma interNum_anti {f g f' g' : Aff k} {a : Fin 2 → k}
    (h : locIdeal f' g' a ≤ locIdeal f g a) : interNum f g a ≤ interNum f' g' a := by
  rw [interNum_eq_length, interNum_eq_length]
  exact Module.length_le_of_surjective ((Ideal.Quotient.factorₐ k h).toLinearMap)
    (Ideal.Quotient.factor_surjective h)

lemma interNum_congr {f g f' g' : Aff k} {a : Fin 2 → k}
    (h : locIdeal f' g' a = locIdeal f g a) : interNum f g a = interNum f' g' a :=
  le_antisymm (interNum_anti h.le) (interNum_anti h.ge)

theorem interNum_comm (f g : Aff k) (a : Fin 2 → k) : interNum f g a = interNum g f a :=
  interNum_congr (by rw [locIdeal, locIdeal, Set.pair_comm])

theorem interNum_add (f g b : Aff k) (a : Fin 2 → k) :
    interNum f (g + b * f) a = interNum f g a := by
  refine interNum_congr (le_antisymm ?_ ?_) <;> refine Ideal.span_le.mpr ?_ <;>
    rintro _ (rfl | rfl)
  · exact Ideal.subset_span (by simp)
  · exact Ideal.mem_span_pair.mpr ⟨-toLoc a b, 1, by simp only [map_add, map_mul]; ring⟩
  · exact Ideal.subset_span (by simp)
  · exact Ideal.mem_span_pair.mpr ⟨toLoc a b, 1, by simp only [map_add, map_mul]; ring⟩

/-- A larger second curve has a larger number. -/
lemma interNum_dvd {f g h : Aff k} (d : g ∣ h) (a : Fin 2 → k) : interNum f g a ≤ interNum f h a := by
  obtain ⟨c, rfl⟩ := d
  refine interNum_anti (Ideal.span_le.mpr ?_)
  rintro _ (rfl | rfl)
  · exact Ideal.subset_span (by simp)
  · exact Ideal.mem_span_pair.mpr ⟨0, toLoc a c, by simp only [map_mul]; ring⟩

/-! ### Part (a), second half -/

/-- Factors that are not zero at the point may be omitted. -/
lemma interNum_reduced {f g c f' g' : Aff k} {a : Fin 2 → k} (hc : eval a c ≠ 0)
    (hf : c * f' = f) (hg : c * g' = g) : interNum f g a = interNum f' g' a := by
  refine interNum_congr ?_
  subst hf hg
  simp only [locIdeal, map_mul]
  exact (span_pair_units (isUnit_toLoc.mpr hc) (isUnit_toLoc.mpr hc)).symm

lemma interNum_ne_top_of_coprime [IsAlgClosed k] {f g : Aff k} (nf : f ≠ 0) (cop : IsRelPrime f g)
    (a : Fin 2 → k) : interNum f g a ≠ ⊤ := by
  by_cases ha : a ∈ Zeros f g
  · have := (zeros_finite nf cop).fintype
    have h := sum_interNum nf cop
    intro ht
    have := Finset.single_le_sum (f := fun a : Zeros f g => interNum f g a.1)
      (fun _ _ => zero_le) (Finset.mem_univ ⟨a, ha⟩)
    rw [h] at this
    simp only [ht, top_le_iff] at this
    exact ENat.natCast_ne_top _ this
  · rw [interNum_eq_zero.mpr]
    · simp
    · by_contra h; push Not at h; exact ha h

/-- The number is finite if no common factor is zero at the point. -/
theorem interNum_ne_top [IsAlgClosed k] {f g : Aff k} (nf : f ≠ 0) {a : Fin 2 → k}
    (h : ∀ q, q ∣ f → q ∣ g → eval a q ≠ 0) : interNum f g a ≠ ⊤ := by
  obtain ⟨f', g', c, cop, hf, hg⟩ := UniqueFactorizationMonoid.exists_reduced_factors f nf g
  have hc := h c ⟨_, hf.symm⟩ ⟨_, hg.symm⟩
  rw [interNum_reduced hc hf hg]
  exact interNum_ne_top_of_coprime (by rintro rfl; simp at hf; exact nf hf.symm) cop a

/-! ### Part (c) -/

lemma exists_irreducible_factor {a : Fin 2 → k} {q : Aff k} (nq : q ≠ 0) (hq : eval a q = 0) :
    ∃ p, Irreducible p ∧ p ∣ q ∧ eval a p = 0 := by
  induction q using WfDvdMonoid.induction_on_irreducible with
  | zero => exact absurd rfl nq
  | unit u hu => exact absurd hq (hu.map (eval a)).ne_zero
  | mul b i nb hi ih =>
    rw [map_mul, mul_eq_zero] at hq
    rcases hq with h | h
    · exact ⟨i, hi, dvd_mul_right _ _, h⟩
    · obtain ⟨p, h1, h2, h3⟩ := ih nb h
      exact ⟨p, h1, h2.mul_left _, h3⟩

lemma degreeOf_aeval_X {i j : Fin 2} (h : i ≠ j) (r : Polynomial k) :
    degreeOf i (Polynomial.aeval (X j : Aff k) r) = 0 := by
  rw [Polynomial.aeval_eq_sum_range]
  refine Nat.le_zero.mp ((degreeOf_sum_le _ _ _).trans (Finset.sup_le fun n _ => ?_))
  rw [Algebra.smul_def, algebraMap_eq]
  refine (degreeOf_C_mul_le _ _ _).trans ((degreeOf_pow_le _ _ _).trans ?_)
  rw [degreeOf_X]; simp [h]

lemma finite_of_interNum {f g : Aff k} {a : Fin 2 → k} (h : interNum f g a ≠ ⊤) :
    Module.Finite k (Loc a ⧸ locIdeal f g a) :=
  Module.rank_lt_aleph0_iff.mp (Cardinal.toENat_ne_top.mp h)

/-- For an irreducible `q` with `q(a) = 0` the ring `Loc a / (q)` has infinite dimension: otherwise
`q` would divide a polynomial in `x` alone and one in `y` alone. -/
lemma infinite_of_irreducible {q : Aff k} (hq : Irreducible q) {a : Fin 2 → k}
    (h0 : eval a q = 0) : interNum q 0 a = ⊤ := by
  by_contra h
  have := finite_of_interNum h
  have key (i : Fin 2) : ∃ r : Polynomial k, r ≠ 0 ∧ q ∣ Polynomial.aeval (X i : Aff k) r := by
    let φ : Aff k →ₐ[k] Loc a ⧸ locIdeal q 0 a :=
      (Ideal.Quotient.mkₐ k (locIdeal q 0 a)).comp (IsScalarTower.toAlgHom k (Aff k) (Loc a))
    obtain ⟨r, nr, hr⟩ := (Algebra.IsIntegral.isIntegral (R := k) (φ (X i))).isAlgebraic
    rw [Polynomial.aeval_algHom_apply] at hr
    obtain ⟨s, u, v, hs, e⟩ := mem_locIdeal.mp (Ideal.Quotient.eq_zero_iff_mem.mp hr)
    refine ⟨r, nr, (hq.prime.dvd_or_dvd (a := s) ⟨u, by rw [e]; ring⟩).resolve_left ?_⟩
    rintro ⟨w, rfl⟩
    exact hs (by simp [h0])
  have deg (i : Fin 2) : degreeOf i q = 0 := by
    obtain ⟨j, hj⟩ : ∃ j : Fin 2, i ≠ j := ⟨i + 1, by fin_cases i <;> simp⟩
    obtain ⟨r, nr, w, hw⟩ := key j
    have nz : Polynomial.aeval (X j : Aff k) r ≠ 0 := fun h =>
      nr ((transcendental_iff_injective.mp (transcendental_X k j)) (by rw [h, map_zero]))
    rw [hw] at nz
    have := degreeOf_aeval_X hj r
    rw [hw, degreeOf_mul_eq (left_ne_zero_of_mul nz) (right_ne_zero_of_mul nz)] at this
    omega
  have hc : q = C (q.coeff 0) := by
    rw [← totalDegree_eq_zero_iff_eq_C]
    refine Nat.le_zero.mp ((totalDegree_le_degrees_card q).trans ?_)
    have : q.degrees = 0 := Multiset.eq_zero_of_forall_notMem fun i hi => by
      have := Multiset.count_pos.mpr hi
      rw [← degreeOf_def, deg] at this
      omega
    simp [this]
  rw [hc, eval_C] at h0
  rw [h0, map_zero] at hc
  exact hq.ne_zero hc

/-- With a common factor that is zero at the point the number is infinite. -/
theorem interNum_eq_top {f g q : Aff k} (nq : q ≠ 0) {a : Fin 2 → k} (h0 : eval a q = 0)
    (hf : q ∣ f) (hg : q ∣ g) : interNum f g a = ⊤ := by
  obtain ⟨p, hp, hpq, hp0⟩ := exists_irreducible_factor nq h0
  obtain ⟨b, rfl⟩ := hpq.trans hf
  obtain ⟨c, rfl⟩ := hpq.trans hg
  rw [← top_le_iff, ← infinite_of_irreducible hp hp0]
  refine interNum_anti (Ideal.span_le.mpr ?_)
  rintro _ (rfl | rfl)
  · exact Ideal.mem_span_pair.mpr ⟨toLoc a b, 0, by simp only [map_mul]; ring⟩
  · exact Ideal.mem_span_pair.mpr ⟨toLoc a c, 0, by simp only [map_mul]; ring⟩

/-- The exact sequence `0 → B/(f,h) → B/(f,gh) → B/(f,g) → 0`. -/
lemma length_mul {B : Type*} [CommRing B] [Algebra k B] {f g h : B}
    (inj : ∀ u, g * u ∈ Ideal.span {f, g * h} → u ∈ Ideal.span {f, h}) :
    Module.length k (B ⧸ Ideal.span {f, g * h}) =
      Module.length k (B ⧸ Ideal.span {f, h}) + Module.length k (B ⧸ Ideal.span {f, g}) := by
  have h1 : Ideal.span {f, h} ≤ Submodule.comap (LinearMap.mulLeft B g) (Ideal.span {f, g * h}) := by
    intro u hu
    obtain ⟨x, y, rfl⟩ := Ideal.mem_span_pair.mp hu
    exact Ideal.mem_span_pair.mpr ⟨g * x, y, by simp only [LinearMap.mulLeft_apply]; ring⟩
  have h2 : Ideal.span {f, g * h} ≤ Ideal.span {f, g} := by
    refine Ideal.span_le.mpr ?_
    rintro _ (rfl | rfl)
    · exact Ideal.subset_span (by simp)
    · exact Ideal.mem_span_pair.mpr ⟨0, h, by ring⟩
  let φ := (Submodule.mapQ (Ideal.span {f, h}) (Ideal.span {f, g * h}) (LinearMap.mulLeft B g)
    h1).restrictScalars k
  let ψ := (Ideal.Quotient.factorₐ k h2).toLinearMap
  refine Module.length_eq_add_of_exact φ ψ ?_ (Ideal.Quotient.factor_surjective h2) ?_
  · rw [injective_iff_map_eq_zero]
    intro x hx
    obtain ⟨u, rfl⟩ := Ideal.Quotient.mk_surjective x
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (inj u (Ideal.Quotient.eq_zero_iff_mem.mp hx))
  · intro x
    obtain ⟨u, rfl⟩ := Ideal.Quotient.mk_surjective x
    constructor
    · intro hx
      obtain ⟨x, y, e⟩ := Ideal.mem_span_pair.mp (Ideal.Quotient.eq_zero_iff_mem.mp hx)
      refine ⟨Ideal.Quotient.mk _ y, ?_⟩
      change Ideal.Quotient.mk _ (g * y) = Ideal.Quotient.mk _ u
      rw [Ideal.Quotient.eq]
      exact Ideal.mem_span_pair.mpr ⟨-x, 0, by rw [← e]; ring⟩
    · rintro ⟨y, hy⟩
      obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective y
      rw [← hy]
      exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_pair.mpr ⟨0, y, by simp; ring⟩)

/-- Without a common factor of `f` and `g` that is zero at `a`: if `g u = x f` in the local ring,
then `f` divides `u` there. -/
lemma dvd_local {f g : Aff k} (nf : f ≠ 0) {a : Fin 2 → k}
    (h : ∀ q, q ∣ f → q ∣ g → eval a q ≠ 0) {u x : Loc a} (e : toLoc a g * u = x * toLoc a f) :
    toLoc a f ∣ u := by
  obtain ⟨f', g', c, cop, hf, hg⟩ := UniqueFactorizationMonoid.exists_reduced_factors f nf g
  have hc := h c ⟨_, hf.symm⟩ ⟨_, hg.symm⟩
  have nc : c ≠ 0 := by rintro rfl; simp at hc
  obtain ⟨p, s, rfl⟩ := IsLocalization.exists_mk'_eq (ptIdeal a).primeCompl u
  obtain ⟨y, t, rfl⟩ := IsLocalization.exists_mk'_eq (ptIdeal a).primeCompl x
  have hp : IsLocalization.mk' (Loc a) p s * toLoc a s = toLoc a p := IsLocalization.mk'_spec _ _ _
  have hy : IsLocalization.mk' (Loc a) y t * toLoc a t = toLoc a y := IsLocalization.mk'_spec _ _ _
  have e2 : toLoc a (g * p * t) = toLoc a (y * f * s) := by
    simp only [map_mul, ← hp, ← hy]
    linear_combination toLoc a s * toLoc a t * e
  have e3 : g * p * t = y * f * s :=
    IsLocalization.injective (Loc a) (ptIdeal a).primeCompl_le_nonZeroDivisors e2
  have e4 : g' * (p * t) = f' * (y * s) := by
    apply mul_left_cancel₀ nc
    rw [← hf, ← hg] at e3
    linear_combination e3
  obtain ⟨w, hw⟩ := cop.dvd_of_dvd_mul_left ⟨_, e4⟩
  have us := isUnit_toLoc.mpr (show eval a (s : Aff k) ≠ 0 from s.2)
  have ut := isUnit_toLoc.mpr (show eval a (t : Aff k) ≠ 0 from t.2)
  have uc := isUnit_toLoc.mpr hc
  rw [← us.dvd_mul_right, hp, ← ut.dvd_mul_right, ← map_mul, hw, ← hf, map_mul, map_mul]
  obtain ⟨d, hd⟩ := uc.exists_left_inv
  exact ⟨d * toLoc a w, by linear_combination (-toLoc a f' * toLoc a w) * hd⟩

/-- Part (c). -/
theorem interNum_mul {f g h : Aff k} (nf : f ≠ 0) (a : Fin 2 → k) :
    interNum f (g * h) a = interNum f g a + interNum f h a := by
  by_cases hq : ∃ q, q ∣ f ∧ q ∣ g * h ∧ eval a q = 0
  · obtain ⟨q, h1, h2, h3⟩ := hq
    obtain ⟨p, hp, hpq, hp0⟩ := exists_irreducible_factor (ne_zero_of_dvd_ne_zero nf h1) h3
    rw [interNum_eq_top hp.ne_zero hp0 (hpq.trans h1) (hpq.trans h2)]
    rcases hp.prime.dvd_or_dvd (hpq.trans h2) with d | d
    · rw [interNum_eq_top hp.ne_zero hp0 (hpq.trans h1) d, top_add]
    · rw [interNum_eq_top hp.ne_zero hp0 (hpq.trans h1) d, add_top]
  · push Not at hq
    have key := length_mul (k := k) (f := toLoc a f) (g := toLoc a g) (h := toLoc a h) ?_
    · have e : locIdeal f (g * h) a = Ideal.span {toLoc a f, toLoc a g * toLoc a h} := by
        rw [locIdeal, map_mul]
      rw [← e] at key
      rw [interNum_eq_length, interNum_eq_length, interNum_eq_length, add_comm]
      exact key
    intro u hu
    obtain ⟨x, y, e⟩ := Ideal.mem_span_pair.mp hu
    obtain ⟨w, hw⟩ := dvd_local nf (a := a) (fun q h1 h2 => hq q h1 (h2.mul_right h))
      (u := u - y * toLoc a h) (x := x) (by linear_combination -e)
    exact Ideal.mem_span_pair.mpr ⟨w, y, by linear_combination -hw⟩

/-! ### Part (d) -/

/-- The gradient at `a`. -/
def grad (f : Aff k) (a : Fin 2 → k) : Fin 2 → k := fun i => eval a (pderiv i f)

/-- The linear part of a polynomial at `a`. -/
lemma taylor (f : Aff k) (a : Fin 2 → k) :
    f - C (eval a f) - ∑ i, C (grad f a i) * (X i - C (a i)) ∈ ptIdeal a ^ 2 := by
  have ht (i : Fin 2) : (X i - C (a i) : Aff k) ∈ ptIdeal a := by simp
  induction f using MvPolynomial.induction_on with
  | C c => simp [grad]
  | add p q hp hq =>
    have := Ideal.add_mem _ hp hq
    convert this using 1
    simp only [grad, map_add, add_mul, Finset.sum_add_distrib]; ring
  | mul_X p i hp =>
    have h1 := Ideal.mul_mem_right (X i) _ hp
    have h2 : (∑ j, C (grad p a j) * (X j - C (a j))) * (X i - C (a i)) ∈ ptIdeal a ^ 2 := by
      rw [pow_two]
      exact Ideal.mul_mem_mul (Ideal.sum_mem _ fun j _ => Ideal.mul_mem_left _ _ (ht j)) (ht i)
    have := Ideal.add_mem _ h1 h2
    convert this using 1
    fin_cases i <;> simp [grad, Fin.sum_univ_two, pderiv_X, Pi.single_apply] <;> ring

lemma maximal_eq (a : Fin 2 → k) :
    IsLocalRing.maximalIdeal (Loc a) = (ptIdeal a).map (toLoc a) :=
  (Localization.AtPrime.map_eq_maximalIdeal (I := ptIdeal a)).symm

lemma ptIdeal_le_span (a : Fin 2 → k) {J : Ideal (Aff k)}
    (h : ∀ i, (X i - C (a i) : Aff k) ∈ J ⊔ ptIdeal a ^ 2) : ptIdeal a ≤ J ⊔ ptIdeal a ^ 2 := by
  intro f hf
  have := taylor f a
  rw [mem_ptIdeal.mp hf, map_zero, sub_zero] at this
  have h2 : ∑ i, C (grad f a i) * (X i - C (a i)) ∈ J ⊔ ptIdeal a ^ 2 :=
    Ideal.sum_mem _ fun i _ => Ideal.mul_mem_left _ _ (h i)
  simpa using Ideal.add_mem _ (Ideal.mem_sup_right this) h2

lemma one_expand (a : Fin 2 → k) : ∀ i : Fin 2, (X i - C (a i) : Aff k) =
    C ((1 : Matrix (Fin 2) (Fin 2) k) i 0) * (X 0 - C (a 0)) +
      C ((1 : Matrix (Fin 2) (Fin 2) k) i 1) * (X 1 - C (a 1))
  | 0 => by simp
  | 1 => by simp

/-- By Nakayama's lemma two functions with independent gradients generate the maximal ideal. -/
lemma locIdeal_eq_maximal {f g : Aff k} {a : Fin 2 → k} (hf : eval a f = 0) (hg : eval a g = 0)
    (li : LinearIndependent k ![grad f a, grad g a]) :
    locIdeal f g a = IsLocalRing.maximalIdeal (Loc a) := by
  apply le_antisymm
  · refine Ideal.span_le.mpr ?_
    rintro _ (rfl | rfl)
    · exact fun hu => isUnit_toLoc.mp hu hf
    · exact fun hu => isUnit_toLoc.mp hu hg
  · let G : Matrix (Fin 2) (Fin 2) k := Matrix.of ![grad f a, grad g a]
    have hG : IsUnit G.det := (Matrix.isUnit_iff_isUnit_det G).mp
      (Matrix.linearIndependent_row_iff_isUnit.mp li)
    have inv := Matrix.nonsing_inv_mul _ hG
    let F : Fin 2 → Aff k := ![f, g]
    have hF (r : Fin 2) : F r - ∑ i, C (G r i) * (X i - C (a i)) ∈ ptIdeal a ^ 2 := by
      fin_cases r
      · simpa [hf, F, G] using taylor f a
      · simpa [hg, F, G] using taylor g a
    have step : ptIdeal a ≤ Ideal.span {f, g} ⊔ ptIdeal a ^ 2 := by
      apply ptIdeal_le_span
      intro i
      have h1 : ∑ r, C (G⁻¹ i r) * F r ∈ Ideal.span {f, g} :=
        Ideal.mem_span_pair.mpr ⟨C (G⁻¹ i 0), C (G⁻¹ i 1), by simp [Fin.sum_univ_two, F]⟩
      have h2 := Ideal.sum_mem (ptIdeal a ^ 2) (t := Finset.univ)
        (f := fun r => C (G⁻¹ i r) * (F r - ∑ i, C (G r i) * (X i - C (a i))))
        fun r _ => Ideal.mul_mem_left _ _ (hF r)
      have e : (X i - C (a i) : Aff k) = ∑ r, C (G⁻¹ i r) * F r -
          ∑ r, C (G⁻¹ i r) * (F r - ∑ i, C (G r i) * (X i - C (a i))) := by
        have e1 (j : Fin 2) : ∑ r, C (G⁻¹ i r) * C (G r j) = (C ((1 : Matrix (Fin 2) (Fin 2) k) i j) : Aff k) := by
          rw [← inv, Matrix.mul_apply]; simp
        have h0 := e1 0
        have h1 := e1 1
        simp only [Fin.sum_univ_two] at h0 h1 ⊢
        have : (X i - C (a i) : Aff k) = C ((1 : Matrix (Fin 2) (Fin 2) k) i 0) * (X 0 - C (a 0)) +
            C ((1 : Matrix (Fin 2) (Fin 2) k) i 1) * (X 1 - C (a 1)) := one_expand a i
        rw [this, ← h0, ← h1]; ring
      rw [e]
      exact Submodule.sub_mem _ (Ideal.mem_sup_left h1) (Ideal.mem_sup_right h2)
    refine Submodule.le_of_le_smul_of_le_jacobson
      (I := IsLocalRing.maximalIdeal (Loc a)) (IsNoetherian.noetherian _)
      (Ideal.jacobson_bot (R := Loc a) ▸ IsLocalRing.maximalIdeal_le_jacobson _) ?_
    have := Ideal.map_mono (f := toLoc a) step
    rw [Ideal.map_sup, Ideal.map_pow, ← locIdeal_eq_map, ← maximal_eq, pow_two] at this
    exact this

lemma interNum_eq_one_of {f g : Aff k} {a : Fin 2 → k}
    (h : locIdeal f g a = IsLocalRing.maximalIdeal (Loc a)) : interNum f g a = 1 := by
  have hk (x : Loc a) : x ∈ locIdeal f g a ↔ ev a x = 0 := by
    rw [h, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, isUnit_iff_ev, not_not]
  rw [interNum_eq_length]
  have e1 := Module.length_eq_add_of_exact (R := k) (M := Loc a ⧸ locIdeal f g a) (N := PUnit.{1})
    (P := k) 0 ((Ideal.Quotient.liftₐ _ (ev a) (fun x hx => (hk x).mp hx)).toLinearMap) (fun _ _ _ => rfl)
    (fun c => ⟨Ideal.Quotient.mk _ (toLoc a (C c)), (ev_toLoc a (C c)).trans (eval_C c)⟩) (by
      intro x
      obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
      constructor
      · intro hx
        refine ⟨PUnit.unit, ?_⟩
        rw [LinearMap.zero_apply]
        symm
        rw [Ideal.Quotient.eq_zero_iff_mem, hk]
        exact hx
      · rintro ⟨_, hx⟩
        rw [← hx]; simp)
  rw [e1]; simp

/-- Part (d), first claim. -/
theorem interNum_eq_one {f g : Aff k} {a : Fin 2 → k} :
    interNum f g a = 1 ↔
      (eval a f = 0 ∧ eval a g = 0) ∧ LinearIndependent k ![grad f a, grad g a] := by
  constructor
  · intro h
    have h0 : eval a f = 0 ∧ eval a g = 0 := by
      by_contra hn
      rw [not_and_or] at hn
      rw [interNum_eq_zero.mpr hn] at h
      exact zero_ne_one h
    refine ⟨h0, ?_⟩
    have fin := finite_of_interNum (h ▸ ENat.one_ne_top : interNum f g a ≠ ⊤)
    have fr : Module.finrank k (Loc a ⧸ locIdeal f g a) = 1 := by
      rw [interNum_eq_length, Module.length_eq_finrank] at h
      exact_mod_cast h
    have : Nontrivial (Loc a ⧸ locIdeal f g a) := Module.nontrivial_of_finrank_pos (R := k) (by omega)
    have hle : ∀ x ∈ locIdeal f g a, ev a x = 0 := by
      intro x hx
      obtain ⟨u, v, rfl⟩ := Ideal.mem_span_pair.mp hx
      simp only [map_add, map_mul, ev_toLoc, h0.1, h0.2]; ring
    have hmem (i : Fin 2) : toLoc a (X i - C (a i)) ∈ locIdeal f g a := by
      obtain ⟨c, hc⟩ := exists_smul_eq_of_finrank_eq_one fr one_ne_zero
        (Ideal.Quotient.mk (locIdeal f g a) (toLoc a (X i - C (a i))))
      have e : toLoc a (X i - C (a i)) - toLoc a (C c) ∈ locIdeal f g a := by
        rw [← Ideal.Quotient.eq, ← hc]
        exact (Algebra.algebraMap_eq_smul_one (A := Loc a ⧸ locIdeal f g a) c).symm.trans rfl
      have := hle _ e
      rw [map_sub, ev_toLoc, ev_toLoc] at this
      have c0 : c = 0 := by simpa using this
      simpa [c0] using e
    choose s u v hs e using fun i => mem_locIdeal.mp (hmem i)
    have grd (i j : Fin 2) : eval a (s i) * (1 : Matrix (Fin 2) (Fin 2) k) i j =
        eval a (u i) * grad f a j + eval a (v i) * grad g a j := by
      have := congrArg (fun p => eval a (pderiv j p)) (e i)
      simp only [Derivation.leibniz, map_add, map_sub, smul_eq_mul, map_mul, h0.1, h0.2, pderiv_C,
        pderiv_X, eval_X, eval_C, sub_self] at this
      simp only [grad, Matrix.one_apply]
      rw [Pi.single_apply] at this
      rcases eq_or_ne i j with rfl | hij
      · simp at this ⊢; linear_combination this
      · simp [hij] at this ⊢; linear_combination this
    change LinearIndependent k (Matrix.of ![grad f a, grad g a]).row
    rw [Matrix.linearIndependent_row_iff_isUnit]
    refine (Matrix.isUnit_iff_isUnit_det _).mpr (Matrix.isUnit_det_of_left_inverse
      (B := Matrix.of fun i => ![eval a (u i) / eval a (s i), eval a (v i) / eval a (s i)]) ?_)
    ext i j
    rw [Matrix.mul_apply, Fin.sum_univ_two]
    have := hs i
    simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    field_simp
    linear_combination -grd i j
  · rintro ⟨⟨hf, hg⟩, li⟩
    exact interNum_eq_one_of (locIdeal_eq_maximal hf hg li)

/-- Part (d), second claim. -/
theorem two_le_interNum {f g : Aff k} {a : Fin 2 → k} (hf : eval a f = 0)
    (hd : ∀ i, eval a (pderiv i f) = 0) (hg : eval a g = 0) : 2 ≤ interNum f g a := by
  have h0 : interNum f g a ≠ 0 := fun h => by
    rcases interNum_eq_zero.mp h with h | h
    · exact h hf
    · exact h hg
  have h1 : interNum f g a ≠ 1 := fun h => by
    have := (interNum_eq_one.mp h).2.ne_zero 0
    exact this (funext hd)
  generalize interNum f g a = n at h0 h1
  induction n using ENat.recTopCoe with
  | top => exact le_top
  | coe n =>
    norm_cast at h0 h1 ⊢
    omega

/-- geo.plane-curves.local.proof. -/
theorem rules [IsAlgClosed k] {f g : Aff k} (nf : f ≠ 0) (_ng : g ≠ 0) (a : Fin 2 → k) :
    -- (a)
    ((interNum f g a = 0 ↔ eval a f ≠ 0 ∨ eval a g ≠ 0) ∧
      ((∀ q, 0 < q.totalDegree → q ∣ f → q ∣ g → eval a q ≠ 0) → interNum f g a ≠ ⊤)) ∧
    -- (b)
    (interNum f g a = interNum g f a ∧ ∀ b, interNum f (g + b * f) a = interNum f g a) ∧
    -- (c)
    (∀ h : Aff k, h ≠ 0 → interNum f (g * h) a = interNum f g a + interNum f h a) ∧
    -- (d)
    ((interNum f g a = 1 ↔ (eval a f = 0 ∧ eval a g = 0) ∧
        LinearIndependent k ![grad f a, grad g a]) ∧
      (eval a f = 0 → (∀ i, eval a (pderiv i f) = 0) → eval a g = 0 → 2 ≤ interNum f g a)) ∧
    -- (e)
    ((∀ q, 0 < q.totalDegree → q ∣ f → ¬ q ∣ g) →
      Module.Finite k (Glob f g) ∧ (Zeros f g).Finite ∧ Function.Bijective (toLocals f g)) := by
  refine ⟨⟨interNum_eq_zero, fun h => interNum_ne_top nf fun q h1 h2 h0 => ?_⟩,
    ⟨interNum_comm f g a, fun b => interNum_add f g b a⟩, fun h _ => interNum_mul nf a,
    ⟨interNum_eq_one, two_le_interNum⟩, fun h => ?_⟩
  · refine h q (Nat.pos_of_ne_zero fun hd => ?_) h1 h2 h0
    rw [totalDegree_eq_zero_iff_eq_C.mp hd, eval_C] at h0
    have := totalDegree_eq_zero_iff_eq_C.mp hd
    rw [h0, map_zero] at this
    exact ne_zero_of_dvd_ne_zero nf h1 this
  · have cop : IsRelPrime f g := fun q h1 h2 => by
      by_contra hu
      refine h q (Nat.pos_of_ne_zero fun hd => hu ?_) h1 h2
      have := totalDegree_eq_zero_iff_eq_C.mp hd
      rw [this]
      refine (isUnit_iff_ne_zero.mpr fun h0 => ne_zero_of_dvd_ne_zero nf h1 ?_).map C
      rw [this, h0, map_zero]
    exact ⟨finite_glob nf cop, zeros_finite nf cop, toLocals_bijective nf cop⟩

end
end Arche.Lessons.PlaneCurves.Local
