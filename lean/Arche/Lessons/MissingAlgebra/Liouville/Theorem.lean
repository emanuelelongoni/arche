import Arche.Lessons.MissingAlgebra.Liouville.Algebraic
import Arche.Lessons.MissingAlgebra.Liouville.Poles

/-! Liouville's theorem: the formula `α = v' + ∑ c_i u_i'/u_i` descends an elementary tower. -/

open Polynomial Differential IntermediateField

namespace Arche.Lessons.MissingAlgebra.Liouville.Theorem
open Shared Poles Algebraic

section Transcendental
variable {F Ω : Type*} [Field F] [Field Ω] [Algebra F Ω] [CharZero F] [Differential F]
  [Differential Ω] [DifferentialAlgebra F Ω] {t : Ω}

omit [CharZero F] in
/-- An element of `P = F[t]` with a formula: the last sums of steps 3 and 4. -/
theorem collect {α w : F} {m : ℕ} (q d : Fin m → F) (hq : ∀ j, q j ≠ 0) (hd : ∀ j, (d j)′ = 0)
    (h : α = w′ + ∑ j, d j * ((q j)′ / q j)) {c a : F} (hc : c′ = 0) (ha : a ≠ 0) :
    Form F (c * (a′ / a) + α) :=
  ⟨w, m + 1, Fin.cons a q, Fin.cons c d, Fin.cases ha hq, Fin.cases hc hd, by
    rw [Fin.sum_univ_succ, h]; simp only [Fin.cons_zero, Fin.cons_succ]; ring⟩

/-- Step 3: the claim for a logarithm. -/
theorem logStep (ht : Transcendental F t) (hF : Constants F t) {a : F} (ha : a ≠ 0)
    (h : t′ = algebraMap F Ω (a′ / a)) {α : F}
    (hα : Formula F (Algebra.adjoin F {t}) (algebraMap F Ω α)) : Form F α := by
  obtain ⟨w, hw, m, q, d, hq0, hd, e⟩ := hα
  rw [Algebra.adjoin_singleton_eq_range_aeval] at hw
  obtain ⟨W, rfl⟩ := hw
  have hq : t′ = aeval t (C (a′ / a)) := by simpa using h
  let S : F := ∑ j, d j * ((q j)′ / q j)
  -- `w'` lies in `F`
  have hw' : implicitDeriv (C (a′ / a)) W = C (α - S) := by
    apply ev_inj ht
    rw [← deriv_aeval_eq_implicitDeriv t _ hq, aeval_C, map_sub, eq_sub_iff_add_eq]
    change (aeval t W)′ + _ = _
    rw [e]
    simp only [S, map_sum, map_mul, map_div₀, deriv_algebraMap]
    rfl
  have hco : ∀ i, (W.coeff i)′ + a′ / a * (W.coeff (i + 1) * (i + 1)) = (C (α - S)).coeff i := by
    intro i
    rw [← hw']
    simp only [implicitDeriv, add_apply, coeff_add, coeff_mapCoeffs, smul_apply,
      Derivation.restrictScalars_apply, derivative'_apply, smul_eq_mul, coeff_C_mul,
      coeff_derivative]
  -- the degree of `w` is at most one
  have hdeg : W.natDegree ≤ 1 := by
    by_contra hk
    obtain ⟨k, hk⟩ : ∃ k, W.natDegree = k + 2 := ⟨W.natDegree - 2, by omega⟩
    have h1 : (W.coeff (k + 2))′ = 0 := by
      have := hco (k + 2)
      rw [coeff_eq_zero_of_natDegree_lt (show W.natDegree < k + 2 + 1 by omega), coeff_C,
        ite_eq_right (by omega)] at this
      simpa using this
    have h2 : (W.coeff (k + 1))′ + a′ / a * (W.coeff (k + 2) * (k + 2)) = 0 := by
      have := hco (k + 1)
      rw [coeff_C, ite_eq_right (by omega)] at this
      push_cast at this
      rw [← this]; ring
    -- `k b_k t + b_{k-1}` is a constant
    have h3 : (aeval t (C (W.coeff (k + 2) * (k + 2)) * X + C (W.coeff (k + 1)) : F[X]))′ = 0 := by
      have h4 : (W.coeff (k + 2) * ((k : F) + 2))′ = 0 := by
        have : ((k : F) + 2)′ = 0 := by
          have := Derivation.map_natCast (Differential.deriv (R := F)) (k + 2)
          simpa using this
        rw [Derivation.leibniz, h1, this]; simp
      simp only [map_add, aeval_mul, aeval_C, aeval_X, Derivation.leibniz, deriv_algebraMap, h4, h]
      have h2' := congrArg (algebraMap F Ω) h2
      simp only [map_add, map_mul, map_zero] at h2'
      simp only [map_add, map_mul, smul_eq_mul, map_zero, mul_zero]
      linear_combination h2'
    obtain ⟨x, hx⟩ := hF _ (mem_iff.2 ⟨C (W.coeff (k + 2) * (k + 2)) * X + C (W.coeff (k + 1)), 1,
      by simp⟩) h3
    have h5 := congrArg (fun p : F[X] => p.coeff 1) (ev_inj ht (by rw [← hx, aeval_C]) :
      C (W.coeff (k + 2) * ((k : F) + 2)) * X + C (W.coeff (k + 1)) = C x)
    simp only [coeff_add, coeff_C_mul, coeff_X_one, mul_one, coeff_C, one_ne_zero, ↓reduceIte,
      add_zero] at h5
    rcases mul_eq_zero.1 h5 with h5 | h5
    · rw [← hk, coeff_natDegree, leadingCoeff_eq_zero] at h5
      rw [h5] at hk; simp at hk
    · exact (by exact_mod_cast (Nat.succ_ne_zero (k + 1)) : ((k : F) + 2) ≠ 0) h5
  -- `w = c t + b₀` with a constant `c`
  have h1 : (W.coeff 1)′ = 0 := by
    have := hco 1
    rw [coeff_eq_zero_of_natDegree_lt (show W.natDegree < 1 + 1 by omega), coeff_C,
      ite_eq_right (by omega)] at this
    simpa using this
  have h0 := hco 0
  rw [coeff_C_zero] at h0
  have := collect (w := W.coeff 0) q d hq0 hd rfl h1 ha
  convert this using 1
  have : α = (W.coeff 0)′ + a′ / a * (W.coeff (0 + 1) * (((0 : ℕ) : F) + 1)) + S := by
    rw [h0]; ring
  rw [this]; simp only [S, Nat.cast_zero]; ring

omit [CharZero F] [Differential F] [Differential Ω] [DifferentialAlgebra F Ω] in
/-- The elements of `F[t, t⁻¹]` are the `W(t)/t^k`. -/
theorem laurent (ht0 : t ≠ 0) {w : Ω} (hw : w ∈ Algebra.adjoin F {t, t⁻¹}) :
    ∃ (W : F[X]) (k : ℕ), w = aeval t W / t ^ k := by
  induction hw using Algebra.adjoin_induction with
  | mem x hx =>
    rcases hx with rfl | rfl
    · exact ⟨X, 0, by simp⟩
    · exact ⟨1, 1, by simp⟩
  | algebraMap r => exact ⟨C r, 0, by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨W, k, rfl⟩ := hx
    obtain ⟨W', k', rfl⟩ := hy
    exact ⟨W * X ^ k' + X ^ k * W', k + k', by
      simp only [map_add, map_mul, map_pow, aeval_X]; field_simp; ring⟩
  | mul x y _ _ hx hy =>
    obtain ⟨W, k, rfl⟩ := hx
    obtain ⟨W', k', rfl⟩ := hy
    exact ⟨W * W', k + k', by simp only [map_mul]; field_simp; ring⟩

omit [CharZero F] in
/-- The coefficients of `w'` for `w = ∑ b_i t^i` in `F[t, t⁻¹]` are `b_i' + i b_i b'`. Here
`w = W(t)/t^k`, so that `b_i` is the coefficient of `W` at `i + k`, and `w' = H(t)/t^k`. -/
theorem laurentDeriv (ht : Transcendental F t) {b : F} (h : t′ = algebraMap F Ω b′ * t) {W H : F[X]}
    {k : ℕ} (e : (aeval t W / t ^ k)′ = aeval t H / t ^ k) (i : ℕ) :
    H.coeff i = (W.coeff i)′ + ((i : F) - k) * W.coeff i * b′ := by
  have ht0 : t ≠ 0 := by rintro rfl; exact ht (isAlgebraic_zero)
  have hq : t′ = aeval t (C b′ * X) := by simpa using h
  have hw' : implicitDeriv (C b′ * X) W - C (k * b′) * W = H := by
    apply ev_inj ht
    have hpow : (t ^ k)′ = k * algebraMap F Ω b′ * t ^ k := by
      rw [Derivation.leibniz_pow, h]
      cases k with
      | zero => simp
      | succ k => simp [pow_succ]; ring
    rw [Derivation.leibniz_div, hpow, deriv_aeval_eq_implicitDeriv t _ hq] at e
    simp only [map_sub, map_mul, aeval_C, map_natCast] at e ⊢
    simp only [smul_eq_mul] at e
    field_simp at e
    linear_combination e
  rw [← hw', coeff_sub, coeff_exp, coeff_C_mul]; ring

omit [CharZero F] in
/-- Step 4: the claim for an exponential, by comparing the coefficients at `t⁰`. -/
theorem expStep (ht : Transcendental F t) {b : F} (h : t′ = algebraMap F Ω b′ * t) {α : F}
    (hα : Formula F (Algebra.adjoin F {t, t⁻¹}) (algebraMap F Ω α)) : Form F α := by
  obtain ⟨w, hw, m, q, d, hq0, hd, e⟩ := hα
  have ht0 : t ≠ 0 := by rintro rfl; exact ht (isAlgebraic_zero)
  obtain ⟨W, k, rfl⟩ := laurent ht0 hw
  let S : F := ∑ j, d j * ((q j)′ / q j)
  have hS : algebraMap F Ω S =
      ∑ j, algebraMap F Ω (d j) * ((algebraMap F Ω (q j))′ / algebraMap F Ω (q j)) := by
    simp only [S, map_sum, map_mul, map_div₀, deriv_algebraMap]
  have hq' : (aeval t W / t ^ k)′ = aeval t (C (α - S) * X ^ k) / t ^ k := by
    rw [map_mul, map_pow, aeval_X, mul_div_cancel_right₀ _ (pow_ne_zero k ht0), aeval_C, map_sub, e,
      hS]
    ring
  have h0 := laurentDeriv ht h hq' k
  rw [coeff_C_mul, coeff_X_pow_self, sub_self, zero_mul, zero_mul, add_zero, mul_one] at h0
  exact ⟨W.coeff k, m, q, d, hq0, hd, by rw [← h0]; ring⟩

end Transcendental

section Tower
variable {Ω : Type*} [Field Ω] [Differential Ω]

/-- The three kinds of steps: `t` is algebraic over `K`, a logarithm, or an exponential. -/
def Kind (K : Subfield Ω) (t : Ω) : Prop :=
  IsAlgebraic K t ∨ (∃ a ∈ K, a ≠ 0 ∧ t′ = a′ / a) ∨ (t ≠ 0 ∧ ∃ a ∈ K, t′ / t = a′)

/-- `K(t)` as a subfield. -/
def simple (K : Subfield Ω) (t : Ω) : Subfield Ω := K⟮t⟯.toSubfield

/-- `E = F(t₁, …, t_N)` where each `t_i` is of one of the three kinds over `F(t₁, …, t_{i-1})`. -/
inductive Elementary (F : Subfield Ω) : Subfield Ω → Prop
  | base : Elementary F F
  | step {K : Subfield Ω} (t : Ω) : Elementary F K → Kind K t → Elementary F (simple K t)

/-- The derivative maps `K` to itself. -/
def Stable (K : Subfield Ω) : Prop := ∀ x ∈ K, x′ ∈ K

/-- The derivative of a stable subfield. -/
@[reducible] def restrict (K : Subfield Ω) (h : Stable K) : Differential K where
  deriv := Derivation.mk'
    (((Differential.deriv (R := Ω)).toLinearMap.toAddMonoidHom.comp
      K.subtype.toAddMonoidHom).codRestrict K.toAddSubgroup (fun x => h x x.2)).toIntLinearMap
    (fun x y => Subtype.ext (by
      change ((x : Ω) * y)′ = x * (y : Ω)′ + y * (x : Ω)′
      rw [Derivation.leibniz]; rfl))

theorem restrict_algebra (K : Subfield Ω) (h : Stable K) :
    letI := restrict K h; DifferentialAlgebra K Ω :=
  letI := restrict K h; ⟨fun _ => rfl⟩

omit [Differential Ω] in
theorem le_simple (K : Subfield Ω) (t : Ω) : K ≤ simple K t := fun x hx =>
  IntermediateField.algebraMap_mem K⟮t⟯ (⟨x, hx⟩ : K)

omit [Differential Ω] in
theorem mem_simple (K : Subfield Ω) (t : Ω) : t ∈ simple K t :=
  IntermediateField.mem_adjoin_simple_self K t

omit [Differential Ω] in
theorem simple_le {K L : Subfield Ω} {t : Ω} (h : K ≤ L) (ht : t ∈ L) : simple K t ≤ L := by
  intro x hx
  obtain ⟨A, B, rfl⟩ := mem_iff.1 (show x ∈ K⟮t⟯ from hx)
  have : ∀ A : K[X], aeval t A ∈ L := fun A => by
    rw [aeval_eq_sum_range]
    exact sum_mem fun i _ => by
      rw [Algebra.smul_def]; exact mul_mem (h (A.coeff i).2) (pow_mem ht i)
  exact div_mem (this A) (this B)

variable [CharZero Ω]

/-- Each field of the tower is mapped to itself. -/
theorem stable_simple {K : Subfield Ω} (h : Stable K) {t : Ω} (hk : Kind K t) :
    Stable (simple K t) := by
  let _ := restrict K h
  have := restrict_algebra K h
  have ht : t′ ∈ simple K t := by
    rcases hk with ha | ⟨a, ha, -, e⟩ | ⟨h0, a, ha, e⟩
    · have hs := (minpoly.irreducible ha.isIntegral).separable
      have hne : aeval t (derivative (minpoly K t)) ≠ 0 :=
        hs.aeval_derivative_ne_zero (minpoly.aeval K t)
      have h1 := deriv_aeval_eq t (minpoly K t)
      rw [minpoly.aeval, map_zero] at h1
      have h2 : t′ = aeval t (-mapCoeffs (minpoly K t)) / aeval t (derivative (minpoly K t)) := by
        rw [eq_div_iff hne, map_neg]; linear_combination -h1
      exact mem_iff.2 ⟨_, _, h2⟩
    · rw [e]; exact le_simple K t (div_mem (h a ha) ha)
    · rw [(div_eq_iff h0).1 e]; exact mul_mem (le_simple K t (h a ha)) (mem_simple K t)
  intro x hx
  obtain ⟨A, B, rfl⟩ := mem_iff.1 (show x ∈ K⟮t⟯ from hx)
  have hm : ∀ A : K[X], aeval t A ∈ simple K t := fun A => mem_iff.2 ⟨A, 1, by simp⟩
  have hd : ∀ A : K[X], (aeval t A)′ ∈ simple K t := fun A => by
    rw [deriv_aeval_eq]; exact add_mem (hm _) (mul_mem (hm _) ht)
  rw [Derivation.leibniz_div]
  exact mul_mem (pow_mem (inv_mem (hm _)) 2)
    (sub_mem (mul_mem (hm _) (hd _)) (mul_mem (hm _) (hd _)))

/-- The formula with elements of a subfield `K`. -/
def FormIn (K : Subfield Ω) (α : Ω) : Prop :=
  ∃ v ∈ K, ∃ (n : ℕ) (u c : Fin n → Ω), (∀ i, u i ∈ K ∧ u i ≠ 0) ∧ (∀ i, c i ∈ K ∧ (c i)′ = 0) ∧
    α = v′ + ∑ i, c i * ((u i)′ / u i)

/-- The claim of step 1 for one step `K(t) ⊇ K` of the three kinds. -/
theorem oneStep {K : Subfield Ω} (h : Stable K) {t : Ω} (hk : Kind K t)
    (hc : ∀ x ∈ simple K t, x′ = 0 → x ∈ K) {α : Ω} (hα : α ∈ K) (hf : FormIn (simple K t) α) :
    FormIn K α := by
  let _ := restrict K h
  have := restrict_algebra K h
  obtain ⟨v, hv, n, u, c, hu, hcc, e⟩ := hf
  let c' : Fin n → K := fun i => ⟨c i, hc _ (hcc i).1 (hcc i).2⟩
  suffices Form K (⟨α, hα⟩ : K) by
    obtain ⟨v, n, u, c, hu, hc, e⟩ := this
    refine ⟨v, v.2, n, fun i => u i, fun i => c i, fun i => ⟨(u i).2, fun h0 => hu i (Subtype.ext h0)⟩,
      fun i => ⟨(c i).2, congrArg Subtype.val (hc i)⟩, ?_⟩
    have := congrArg (algebraMap K Ω) e
    simp only [map_add, map_sum, map_mul, map_div₀, ← deriv_algebraMap] at this
    exact this
  by_cases ha : IsAlgebraic K t
  · -- an algebraic function
    let _ : Differential K⟮t⟯ := restrict (simple K t) (stable_simple h hk)
    have : DifferentialAlgebra K K⟮t⟯ := ⟨fun _ => rfl⟩
    have : FiniteDimensional K K⟮t⟯ := adjoin.finiteDimensional ha.isIntegral
    refine finiteStep (L := K⟮t⟯) (v := ⟨v, hv⟩) (fun i => ⟨u i, (hu i).1⟩) c'
      (fun i h0 => (hu i).2 (congrArg Subtype.val h0))
      (fun i => Subtype.ext (hcc i).2) ?_
    apply (algebraMap K⟮t⟯ Ω).injective
    simp only [map_add, map_sum, map_mul, map_div₀]
    exact e
  have hF : Constants K t := fun x hx h0 => ⟨⟨x, hc x hx h0⟩, rfl⟩
  obtain ⟨hl, he⟩ := poles (F := K) ha hF (h := α) hv u c (fun i => (hu i).1) (fun i => (hu i).2)
    (fun i => (hcc i).1) (fun i => (hcc i).2) e
  rcases hk with ha' | ⟨a, haK, ha0, e'⟩ | ⟨h0, b, hb, e'⟩
  · exact (ha ha').elim
  · have e2 : t′ = algebraMap K Ω ((⟨a, haK⟩ : K)′ / ⟨a, haK⟩) := by rw [map_div₀]; exact e'
    exact logStep ha hF (a := ⟨a, haK⟩) (fun h => ha0 (congrArg Subtype.val h)) e2
      (hl ⟨_, e2⟩ (Subalgebra.algebraMap_mem _ (⟨α, hα⟩ : K)))
  · have e2 : t′ = algebraMap K Ω (⟨b, hb⟩ : K)′ * t := (div_eq_iff h0).1 e'
    exact expStep ha e2 (he _ e2 (Subalgebra.algebraMap_mem _ (⟨α, hα⟩ : K)))

/-- Step 1: down the tower, one step at a time. -/
theorem descend {F E : Subfield Ω} (hF : Stable F) (hE : Elementary F E) :
    F ≤ E ∧ Stable E ∧ ((∀ x ∈ E, x′ = 0 → x ∈ F) → ∀ α ∈ F, FormIn E α → FormIn F α) := by
  induction hE with
  | base => exact ⟨le_rfl, hF, fun _ _ _ h => h⟩
  | step t _ hk ih =>
    obtain ⟨h1, h2, h3⟩ := ih
    refine ⟨h1.trans (le_simple _ t), stable_simple h2 hk, fun hc α hα hf => ?_⟩
    exact h3 (fun x hx => hc x (le_simple _ t hx)) α hα
      (oneStep h2 hk (fun x hx h0 => h1 (hc x hx h0)) (h1 hα) hf)

/-- Liouville's theorem for subfields of a differential field of characteristic `0`. -/
theorem liouvilleIn {F E : Subfield Ω} (hF : Stable F) (hE : Elementary F E)
    (hc : ∀ x ∈ E, x′ = 0 → x ∈ F) {α : Ω} (hα : α ∈ F) {y : Ω} (hy : y ∈ E) (h : α = y′) :
    FormIn F α :=
  (descend hF hE).2.2 hc α hα ⟨y, hy, 0, Fin.elim0, Fin.elim0, fun i => i.elim0, fun i => i.elim0,
    by simpa using h⟩

end Tower

/-- fld.liouville.theorem.proof. Let `E` be an elementary extension of the differential field `F`
of characteristic `0` such that every constant of `E` lies in `F`. If `α ∈ F` is the derivative of
some `y ∈ E`, then `α = v' + ∑ c_i u_i'/u_i` with `v, u_i ∈ F`, `u_i ≠ 0`, and constants `c_i ∈ F`. -/
theorem liouville {F E : Type*} [Field F] [CharZero F] [Differential F] [Field E] [Differential E]
    [Algebra F E] [DifferentialAlgebra F E] (hE : Elementary (algebraMap F E).fieldRange ⊤)
    (hc : ∀ x : E, x′ = 0 → x ∈ Set.range (algebraMap F E)) (α : F) (y : E)
    (h : algebraMap F E α = y′) :
    ∃ (v : F) (n : ℕ) (u c : Fin n → F), (∀ i, u i ≠ 0) ∧ (∀ i, (c i)′ = 0) ∧
      α = v′ + ∑ i, c i * ((u i)′ / u i) := by
  have : CharZero E := charZero_of_injective_algebraMap (algebraMap F E).injective
  have hs : Stable (algebraMap F E).fieldRange := by
    rintro _ ⟨x, rfl⟩
    exact ⟨x′, (deriv_algebraMap x).symm⟩
  obtain ⟨_, ⟨v, rfl⟩, n, u, c, hu, hcc, e⟩ := liouvilleIn hs hE (fun x _ h0 => hc x h0)
    (α := algebraMap F E α) ⟨α, rfl⟩ (Subfield.mem_top y) h
  choose u' hu' using fun i => (hu i).1
  choose c' hc' using fun i => (hcc i).1
  refine ⟨v, n, u', c', fun i h0 => (hu i).2 (by rw [← hu', h0, map_zero]), fun i => ?_, ?_⟩
  · have := (hcc i).2
    rwa [← hc', deriv_algebraMap, map_eq_zero] at this
  · apply (algebraMap F E).injective
    simp only [← hu', ← hc', deriv_algebraMap] at e
    simpa using e

end Arche.Lessons.MissingAlgebra.Liouville.Theorem
