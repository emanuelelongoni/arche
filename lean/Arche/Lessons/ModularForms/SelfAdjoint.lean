import Mathlib
import Arche.Lessons.ModularForms.Petersson
import Arche.Lessons.ModularForms.Shared

open UpperHalfPlane ModularGroup MeasureTheory Set ModularForm CongruenceSubgroup
open Matrix.SpecialLinearGroup (mapGL)
open scoped MatrixGroups Modular ComplexConjugate
noncomputable section
namespace Arche.Lessons.ModularForms.SelfAdjoint
open Petersson Shared

variable {k p : ℕ}

/-! Step 1: the operators commute. -/

/-- The coefficient of `q^n` in `T_p(T_ℓ f)` does not change if the primes are exchanged. -/
lemma commute {ℓ : ℕ} (hp : p.Prime) (hℓ : ℓ.Prime) (hk : 1 ≤ k) (f : ModularForm 𝒮ℒ k) :
    TM hp (TM hℓ f) = TM hℓ (TM hp f) := by
  by_cases e : p = ℓ
  · subst e; rfl
  have co : p.Coprime ℓ := (Nat.coprime_primes hp hℓ).mpr e
  let a := fun n => (qExpansion 1 f).coeff n
  -- the four members of the formula
  have four {p ℓ : ℕ} (hp : p.Prime) (hℓ : ℓ.Prime) (co : p.Coprime ℓ) (n : ℕ) :
      (qExpansion 1 (TM hp (TM hℓ f))).coeff n = a (ℓ*p*n) +
        (ℓ : ℂ)^(k-1) * (if ℓ ∣ n then a (p*n/ℓ) else 0) +
        (p : ℂ)^(k-1) * (if p ∣ n then a (ℓ*n/p) else 0) +
        ((p*ℓ : ℕ) : ℂ)^(k-1) * (if p*ℓ ∣ n then a (n/(p*ℓ)) else 0) := by
    rw [TM_coeff hp hk, TM_coeff hℓ hk, TM_coeff hℓ hk]
    have d1 : ℓ ∣ p*n ↔ ℓ ∣ n := (co.symm).dvd_mul_left
    simp only [d1, Nat.cast_mul, mul_pow]
    by_cases h : p ∣ n
    · obtain ⟨m, rfl⟩ := h
      have d2 : p*ℓ ∣ p*m ↔ ℓ ∣ m := Nat.mul_dvd_mul_iff_left hp.pos
      have q1 : ℓ*(p*m)/p = ℓ*m := by
        rw [show ℓ*(p*m) = p*(ℓ*m) by ring, Nat.mul_div_cancel_left _ hp.pos]
      have q2 : p*m/(p*ℓ) = m/ℓ := Nat.mul_div_mul_left _ _ hp.pos
      simp only [dvd_mul_right, ite_true, Nat.mul_div_cancel_left _ hp.pos, d2, q1, q2, a]
      rw [← mul_assoc ℓ p]
      ring
    · have : ¬ p*ℓ ∣ n := fun h' => h ((dvd_mul_right _ _).trans h')
      simp only [h, this, ite_false, a, ← mul_assoc]
      ring
  refine (ModularForm.qExpansion_inj one_pos one_mem_strictPeriods_SL).mp (PowerSeries.ext fun n => ?_)
  rw [four hp hℓ co, four hℓ hp co.symm, mul_comm ℓ p]
  ring

/-! Step 2: a sum over cosets. -/

/-- The function `h(z) = f(pz) \overline{g(z)} y^k`. -/
def h (hp : p.Prime) (f g : CuspForm 𝒮ℒ k) (z : ℍ) : ℂ :=
  f (Sublattices.stretch p hp z) * conj (g z) * (z.im : ℂ) ^ k

/-- The value at `γz`: the lattice `ℤpu + ℤv` enters through `f(pγz) v^{-k}`. -/
lemma h_smul (hp : p.Prime) (f g : CuspForm 𝒮ℒ k) (γ : SL(2, ℤ)) (z : ℍ) :
    h hp f g (γ • z) = f (Sublattices.stretch p hp (γ • z)) * denom γ z ^ (-(k : ℤ)) *
      (conj (g z) * (z.im : ℂ) ^ k) := by
  have hd : denom γ z ≠ 0 := denom_ne_zero _ _
  have hd' : conj (denom γ z) ≠ 0 := (map_ne_zero _).mpr hd
  unfold h
  rw [autom, ModularGroup.im_smul_eq_div_normSq, Complex.ofReal_div, ← Complex.mul_conj, map_mul,
    zpow_neg, zpow_natCast, map_pow, div_pow, mul_pow]
  field_simp

/-- Matrices of `Γ₀(p)` keep the lattice, so `h` is invariant. -/
lemma h_invariant (hp : p.Prime) (hk : 1 ≤ k) (f g : CuspForm 𝒮ℒ k) (γ : SL(2, ℤ))
    (hγ : γ ∈ Gamma0 p) (z : ℍ) : h hp f g (γ • z) = h hp f g z := by
  have p0 : (p : ℂ) ^ (k-1) ≠ 0 := pow_ne_zero _ (by exact_mod_cast hp.ne_zero)
  have inv := congrFun ((B hp (up f)).slash_action_eq' (mapGL ℝ γ) ⟨γ, hγ, rfl⟩) z
  have inv' : (⇑(B hp (up f)) ∣[(k : ℤ)] γ) z = B hp (up f) z := inv
  rw [SL_slash_apply, B_apply hp hk, B_apply hp hk, mul_assoc] at inv'
  have := mul_left_cancel₀ p0 inv'
  rw [h_smul, show f (Sublattices.stretch p hp (γ • z)) * _ = f (Sublattices.stretch p hp z) from this, h,
    mul_assoc]

/-- The product `(T_p f) \overline{g} y^k` as a sum over the cosets of `Γ₀(p)`. -/
lemma sum_cosets (hp : p.Prime) (hk : 1 ≤ k) (f g : CuspForm 𝒮ℒ k) (z : ℍ) :
    integrand (TS hp hk f) g z = (p : ℂ) ^ (k-1) * ∑ i, h hp f g (rep p i • z) := by
  simp only [h_smul]
  rw [← Finset.sum_mul, ← mul_assoc]
  unfold integrand
  rw [zpow_natCast, mul_assoc]
  exact congrArg (· * _) (TM_sum hp hk (up f) z)

/-! Step 3: one integral over a larger domain. -/

lemma stretch_im (hp : p.Prime) (z : ℍ) : (Sublattices.stretch p hp z).im = p * z.im := by
  rw [← UpperHalfPlane.coe_im]; simp [Sublattices.stretch]

lemma stretch_cont (hp : p.Prime) : Continuous (Sublattices.stretch p hp) := by
  have : Sublattices.stretch p hp = fun z => diag hp • z := funext fun z => (diag_smul hp z).symm
  rw [this]; exact continuous_const_smul _

lemma h_measurable (hp : p.Prime) (f g : CuspForm 𝒮ℒ k) : Measurable (h hp f g) := by
  have hf := (cont f).comp (stretch_cont hp)
  have hg := cont g
  have hi : Continuous fun z : ℍ => (z.im : ℂ) := Complex.continuous_ofReal.comp continuous_im
  exact ((hf.mul (Complex.continuous_conj.comp hg)).mul (hi.pow k)).measurable

/-- `|h| = p^{-k/2} φ_f(pz) φ_g(z)` is bounded. -/
lemma h_bound (hp : p.Prime) (f g : CuspForm 𝒮ℒ k) : ∃ C, ∀ z, ‖h hp f g z‖ ≤ C := by
  obtain ⟨A, hA⟩ := φ_bound f
  obtain ⟨C, hC⟩ := φ_bound g
  have p0 : (0 : ℝ) < p := by exact_mod_cast hp.pos
  refine ⟨((p : ℝ) ^ ((k : ℝ)/2))⁻¹ * (A * C), fun z => ?_⟩
  have e : ‖h hp f g z‖ = ((p : ℝ) ^ ((k : ℝ)/2))⁻¹ * (φ f (Sublattices.stretch p hp z) * φ g z) := by
    have r : z.im ^ ((k : ℝ)/2) * z.im ^ ((k : ℝ)/2) = z.im ^ k := by
      rw [← Real.rpow_add z.im_pos, add_halves, Real.rpow_natCast]
    have q := (Real.rpow_pos_of_pos p0 ((k : ℝ)/2)).ne'
    unfold h φ
    rw [norm_mul, norm_mul, RCLike.norm_conj, norm_pow, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos z.im_pos, ← r, stretch_im, Int.cast_natCast, Real.mul_rpow p0.le z.im_pos.le]
    field_simp
  rw [e]
  exact mul_le_mul_of_nonneg_left (mul_le_mul (hA _) (hC _) (φ_nonneg g z)
    ((φ_nonneg f z).trans (hA z))) (by positivity)

/-- The points that are fixed by some `γ ≠ ±I`. -/
def Fix : Set ℍ := {z | ∃ γ : SL(2, ℤ), γ ≠ 1 ∧ γ ≠ -1 ∧ γ • z = z}

/-- The equation of a fixed point. -/
lemma fix_eqn {γ : SL(2, ℤ)} {z : ℍ} (hz : γ • z = z) :
    (γ 1 0 : ℂ) * z * z + (γ 1 1 : ℂ) * z = (γ 0 0 : ℂ) * z + γ 0 1 := by
  have h := congrArg UpperHalfPlane.coe hz
  have d : (γ 1 0 : ℂ) * z + γ 1 1 ≠ 0 := by
    have := denom_ne_zero γ z
    rwa [ModularGroup.denom_apply] at this
  rw [coe_specialLinearGroup_apply] at h
  simp only [algebraMap_int_eq, eq_intCast, Complex.ofReal_intCast] at h
  rw [div_eq_iff d] at h
  linear_combination -h

lemma fix_lower {γ : SL(2, ℤ)} (h1 : γ ≠ 1) (h2 : γ ≠ -1) {z : ℍ} (hz : γ • z = z) :
    γ 1 0 ≠ 0 := by
  intro hc
  have e := fix_eqn hz
  rw [hc] at e
  have im := congrArg Complex.im e
  have re := congrArg Complex.re e
  simp at im re
  have ad : γ 1 1 = γ 0 0 := by
    rcases im with h | h
    · exact h
    · exact absurd h z.im_ne_zero
  rw [ad] at re
  have b : γ 0 1 = 0 := by simpa using re
  have d := γ.det_coe
  rw [Matrix.det_fin_two, hc, b, ad] at d
  have t : γ 0 0 * γ 0 0 = 1 := by linarith
  rcases Int.eq_one_or_neg_one_of_mul_eq_one t with t | t
  · apply h1; ext i j; fin_cases i <;> fin_cases j <;> simp [hc, b, ad, t]
  · apply h2; ext i j; fin_cases i <;> fin_cases j <;> simp [hc, b, ad, t]

/-- A matrix `γ ≠ ±I` fixes at most one point. -/
lemma fix_one {γ : SL(2, ℤ)} (h1 : γ ≠ 1) (h2 : γ ≠ -1) :
    {z : ℍ | γ • z = z}.Subsingleton := by
  intro z hz w hw
  by_contra ne
  have hc : (γ 1 0 : ℂ) ≠ 0 := by exact_mod_cast fix_lower h1 h2 hz
  have zw : (z : ℂ) - w ≠ 0 := sub_ne_zero.mpr fun e => ne (UpperHalfPlane.ext e)
  -- the two roots of a real quadratic equation have a real sum
  have s : (γ 1 0 : ℂ) * (z + w) = γ 0 0 - γ 1 1 := by
    apply mul_right_cancel₀ zw
    linear_combination fix_eqn hz - fix_eqn hw
  have im := congrArg Complex.im s
  simp at im
  rcases im with h | h
  · exact fix_lower h1 h2 hz h
  · linarith [z.im_pos, w.im_pos]

/-- So there are countably many such points. -/
lemma fix_countable : Fix.Countable := by
  have : Fix ⊆ ⋃ γ : {γ : SL(2, ℤ) // γ ≠ 1 ∧ γ ≠ -1}, {z : ℍ | γ.1 • z = z} :=
    fun z ⟨γ, h1, h2, h⟩ => mem_iUnion.mpr ⟨⟨γ, h1, h2⟩, h⟩
  exact (countable_iUnion fun γ => (fix_one γ.2.1 γ.2.2).countable).mono this

lemma fix_null : volume Fix = 0 := fix_countable.measure_zero volume

lemma fix_smul {z : ℍ} (γ : SL(2, ℤ)) (h : γ • z ∈ Fix) : z ∈ Fix := by
  obtain ⟨δ, h1, h2, e⟩ := h
  refine ⟨γ⁻¹ * δ * γ, fun q => h1 ?_, fun q => h2 ?_, ?_⟩
  · have : δ = γ * (γ⁻¹ * δ * γ) * γ⁻¹ := by group
    rw [this, q]; group
  · have : δ = γ * (γ⁻¹ * δ * γ) * γ⁻¹ := by group
    rw [this, q]; simp
  · rw [mul_smul, mul_smul, e, inv_smul_smul]

lemma neg_mem {g : SL(2, ℤ)} (h : g ∈ Gamma0 p) : -g ∈ Gamma0 p := by
  rw [Gamma0_mem] at h ⊢
  simp [h]

/-- Outside `Fix` the sets `γ_i D` are disjoint and contain exactly one point of each orbit of
`Γ₀(p)`. So up to area `0` their union is a domain, and Step 3 follows. -/
lemma larger (hp : p.Prime) (hk : 1 ≤ k) (f g : CuspForm 𝒮ℒ k) {D D' : Set ℍ}
    (hD : Domain ⊤ D) (hD' : Domain (Gamma0 p) D') :
    pair D (TS hp hk f) g = (p : ℂ) ^ (k-1) * ∫ z in D', h hp f g z := by
  have := NeZero.mk hp.ne_zero
  obtain ⟨C, hC⟩ := h_bound hp f g
  -- two points `γ_i v`, `γ_j v'` in one orbit of `Γ₀(p)` coincide
  have key {v v' : ℍ} (hv : v ∈ D) (hv' : v' ∈ D) (hn : v ∉ Fix) {i j} {δ : SL(2, ℤ)}
      (hδ : δ ∈ Gamma0 p) (e : δ • rep p i • v = rep p j • v') : i = j ∧ v = v' := by
    have e' : ((rep p j)⁻¹ * (δ * rep p i)) • v = v' := by
      rw [mul_smul, mul_smul, e, inv_smul_smul]
    have q : v = v' := by rw [← e']; exact (hD.eq hv trivial (e'.symm ▸ hv')).symm
    refine ⟨?_, q⟩
    have pm : (rep p j)⁻¹ * (δ * rep p i) = 1 ∨ (rep p j)⁻¹ * (δ * rep p i) = -1 := by
      by_contra c
      push Not at c
      exact hn ⟨_, c.1, c.2, e'.trans q.symm⟩
    refine (exists_unique_rep hp (rep p i)).unique (y₁ := i) (y₂ := j) ?_ ?_
    · simp only [mul_inv_cancel]; exact one_mem _
    · rcases pm with c | c
      · have : rep p i * (rep p j)⁻¹ = δ⁻¹ := by
          have c := inv_mul_eq_one.mp c
          rw [c]; group
        simp only [this]; exact inv_mem hδ
      · have : rep p i * (rep p j)⁻¹ = -δ⁻¹ := by
          have c : δ * rep p i = -rep p j := by
            rw [inv_mul_eq_iff_eq_mul] at c; simpa using c
          have c' : rep p i = -(δ⁻¹ * rep p j) := by
            rw [← mul_neg, ← c]; group
          rw [c', neg_mul, mul_assoc, mul_inv_cancel, mul_one]
        simp only [this]; exact neg_mem (inv_mem hδ)
  let P := fun i => (fun z : ℍ => rep p i • z) '' (D \ Fix)
  have fixM : MeasurableSet Fix := fix_countable.measurableSet
  have mP i : MeasurableSet (P i) := (motion_emb _).measurableSet_image' (hD.1.diff fixM)
  have dP : Pairwise (Function.onFun Disjoint P) := by
    intro i j ne
    refine disjoint_left.mpr ?_
    rintro _ ⟨v, hv, rfl⟩ ⟨v', hv', e⟩
    exact ne (key hv.1 hv'.1 hv.2 (one_mem _) (by rw [one_smul]; exact e.symm)).1
  -- the domain that agrees with the union outside `Fix`
  have dom : Domain (Gamma0 p) ((⋃ i, P i) ∪ (D' ∩ Fix)) := by
    refine ⟨(MeasurableSet.iUnion mP).union (hD'.1.inter fixM), fun z => ?_⟩
    have out {i} {v : ℍ} (hv : v ∉ Fix) {δ : SL(2, ℤ)} (e : δ • z = rep p i • v) : z ∉ Fix :=
      fun hz => hv (fix_smul (rep p i) (e ▸ fix_smul δ⁻¹ (by rwa [inv_smul_smul])))
    by_cases hz : z ∈ Fix
    · obtain ⟨w, ⟨hw, δ, hδ, rfl⟩, u⟩ := hD'.2 z
      refine ⟨δ • z, ⟨Or.inr ⟨hw, fix_smul δ⁻¹ (by rwa [inv_smul_smul])⟩, δ, hδ, rfl⟩, ?_⟩
      rintro w ⟨hw | hw, o⟩
      · obtain ⟨i, v, hv, e⟩ := mem_iUnion.mp hw
        obtain ⟨γ, -, rfl⟩ := o
        exact absurd hz (out hv.2 e.symm)
      · exact u w ⟨hw.1, o⟩
    · obtain ⟨v, ⟨hv, γ, -, rfl⟩, -⟩ := hD.2 z
      have hn : γ • z ∉ Fix := fun c => hz (fix_smul γ c)
      obtain ⟨i, hi, -⟩ := exists_unique_rep hp γ⁻¹
      have e : (γ⁻¹ * (rep p i)⁻¹)⁻¹ • z = rep p i • γ • z := by
        rw [mul_inv_rev, inv_inv, inv_inv, mul_smul]
      refine ⟨rep p i • γ • z, ⟨Or.inl (mem_iUnion.mpr ⟨i, _, ⟨hv, hn⟩, rfl⟩), _,
        inv_mem hi, e⟩, ?_⟩
      rintro w ⟨hw | hw, δ, hδ, rfl⟩
      · obtain ⟨j, v, hv', e'⟩ := mem_iUnion.mp hw
        have q := key hv hv'.1 hn (i := i) (j := j) (mul_mem hδ hi)
          (by rw [mul_smul, ← e, smul_inv_smul]; exact e'.symm)
        rw [← e', ← q.1, ← q.2]
      · exact absurd (fix_smul δ hw.2) hz
  have hu : ((⋃ i, P i) ∪ (D' ∩ Fix) : Set ℍ) =ᵐ[volume] ⋃ i, P i :=
    union_ae_eq_left_of_ae_eq_empty
      (ae_eq_empty.mpr (measure_mono_null inter_subset_right fix_null))
  have hd : (D \ Fix : Set ℍ) =ᵐ[volume] D := sdiff_null_ae_eq_self fix_null
  have int {E : Set ℍ} (hE : volume E < ⊤) : IntegrableOn (h hp f g) E :=
    bounded_integrable hE (h_measurable hp f g) hC
  have fin : volume (⋃ i, P i) < ⊤ := (measure_mono subset_union_left).trans_lt (finite_area dom)
  rw [independent hD' dom (h_measurable hp f g) hC (fun γ hγ z => h_invariant hp hk f g γ hγ z),
    setIntegral_congr_set hu, integral_iUnion mP dP (int fin), tsum_fintype]
  unfold pair
  simp_rw [sum_cosets hp hk]
  rw [integral_const_mul, integral_finsetSum]
  · congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [(motion (rep p i)).setIntegral_image_emb (motion_emb _), setIntegral_congr_set hd]
  · intro i _
    exact bounded_integrable (finite_area hD)
      ((h_measurable hp f g).comp (motion (rep p i)).measurable) fun z => hC _

/-! Step 4: turn the pairs around. -/

/-- The map `w(z) = -1/(pz)`. -/
def w (hp : p.Prime) (z : ℍ) : ℍ := S • Sublattices.stretch p hp z

lemma w_coe (hp : p.Prime) (z : ℍ) : (w hp z : ℂ) = -1 / (p * z) := by
  unfold w
  rw [modular_S_smul]
  change (-((p : ℂ) * z))⁻¹ = _
  rw [inv_neg, neg_div, one_div]

/-- The map belongs to the matrix `(0, -1; p, 0)`. -/
lemma w_matrix (hp : p.Prime) : w hp = fun z => (mapGL ℝ S * diag hp) • z := by
  funext z
  rw [mul_smul, diag_smul]; rfl

lemma w_motion (hp : p.Prime) : MeasurePreserving (w hp) volume volume := by
  rw [w_matrix]; exact measurePreserving_smul _ _

lemma w_emb (hp : p.Prime) : MeasurableEmbedding (w hp) := by
  rw [w_matrix]; exact measurableEmbedding_const_smul _

lemma w_w (hp : p.Prime) (z : ℍ) : w hp (w hp z) = z := by
  apply UpperHalfPlane.ext
  have p0 : (p : ℂ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have z0 := z.ne_zero
  rw [w_coe, w_coe]; field_simp

/-- `(0, -1; p, 0) (a, b; pc, d) = (d, -c; -pb, a) (0, -1; p, 0)`. -/
lemma w_conj (hp : p.Prime) {γ : SL(2, ℤ)} (hγ : γ ∈ Gamma0 p) :
    ∃ γ' ∈ Gamma0 p, ∀ z, w hp (γ • z) = γ' • w hp z := by
  obtain ⟨g, e, b⟩ := conj_diag hp hγ
  refine ⟨S * g * S⁻¹, ?_, fun z => ?_⟩
  · have : (S * g * S⁻¹) 1 0 = -g 0 1 := by
      simp [Matrix.SpecialLinearGroup.SL2_inv_expl, S, Matrix.mul_apply, Fin.sum_univ_two,
        Matrix.vecMul, dotProduct]
    rw [Gamma0_mem, this, b]; simp
  · have h : Sublattices.stretch p hp (γ • z) = g • Sublattices.stretch p hp z := by
      have := congrArg (fun m : GL (Fin 2) ℝ => m • z) e
      simp only [mul_smul, diag_smul] at this
      exact this
    unfold w
    rw [h, smul_smul, smul_smul, inv_mul_cancel_right]

lemma w_domain (hp : p.Prime) {D : Set ℍ} (hD : Domain (Gamma0 p) D) :
    Domain (Gamma0 p) (w hp '' D) := by
  refine ⟨(w_emb hp).measurableSet_image' hD.1, fun z => ?_⟩
  obtain ⟨v, ⟨hv, γ, hγ, e⟩, u⟩ := hD.2 (w hp z)
  obtain ⟨γ', h', e'⟩ := w_conj hp hγ
  refine ⟨w hp v, ⟨⟨v, hv, rfl⟩, γ', h', by rw [← e, e', w_w]⟩, ?_⟩
  rintro _ ⟨⟨v', hv', rfl⟩, δ, hδ, e₂⟩
  obtain ⟨δ', h₂, e₃⟩ := w_conj hp hδ
  rw [u v' ⟨hv', δ', h₂, by rw [← e₃, e₂, w_w]⟩]

/-- The value `f(-1/z) = z^k f(z)`. -/
lemma turn (f : CuspForm 𝒮ℒ k) (z : ℍ) : f (S • z) = (z : ℂ) ^ k * f z := by
  rw [autom, denom_S, zpow_natCast]

/-- `h(w(z)) = f(z) \overline{g(pz)} y^k`. -/
lemma h_w (hp : p.Prime) (f g : CuspForm 𝒮ℒ k) (z : ℍ) :
    h hp f g (w hp z) = f z * conj (g (Sublattices.stretch p hp z)) * (z.im : ℂ) ^ k := by
  have p0 : (p : ℂ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have z0 : (z : ℂ) ≠ 0 := z.ne_zero
  have z0' : conj (z : ℂ) ≠ 0 := (map_ne_zero _).mpr z0
  have s : Sublattices.stretch p hp (w hp z) = S • z := by
    apply UpperHalfPlane.ext
    change (p : ℂ) * (w hp z : ℂ) = _
    rw [w_coe, modular_S_smul]
    change _ = (-(z : ℂ))⁻¹
    field_simp
  have i : ((w hp z).im : ℂ) = z.im / (p * (z * conj (z : ℂ))) := by
    unfold w
    rw [ModularGroup.im_smul_eq_div_normSq, denom_S, stretch_im, Complex.ofReal_div,
      ← Complex.mul_conj]
    change _ / ((p : ℂ) * z * conj ((p : ℂ) * z)) = _
    rw [map_mul, Complex.conj_natCast]
    push_cast; field_simp
  have c : ((Sublattices.stretch p hp z : ℍ) : ℂ) = p * z := rfl
  unfold h
  rw [s, turn, i]
  unfold w
  rw [turn, c, map_mul, map_pow, map_mul, Complex.conj_natCast, div_pow, mul_pow, mul_pow, mul_pow]
  field_simp

/-! Step 5: the symmetry. -/

lemma symmetric (hp : p.Prime) (hk : 1 ≤ k) (f g : CuspForm 𝒮ℒ k) {D : Set ℍ}
    (hD : Domain ⊤ D) : pair D (TS hp hk f) g = pair D f (TS hp hk g) := by
  have := NeZero.mk hp.ne_zero
  obtain ⟨D', hD', -⟩ := exists_domain (Gamma0 p)
  rw [larger hp hk f g hD (w_domain hp hD'), (w_motion hp).setIntegral_image_emb (w_emb hp),
    ← pair_conj D (TS hp hk g) f, larger hp hk g f hD hD', map_mul, map_pow,
    Complex.conj_natCast, ← integral_conj]
  congr 1
  refine integral_congr_ae (ae_of_all _ fun z => ?_)
  refine (h_w hp f g z).trans ?_
  simp only [h, map_mul, map_pow, Complex.conj_conj, Complex.conj_ofReal]
  ring

/-- nt.modforms.self-adjoint.proof. `TM` is the operator on modular forms with the coefficients of
the statement and `TS` its restriction to cusp forms. Part (a): the operators commute. Part (b):
they are self-adjoint for the inner product of nt.modforms.petersson over any domain `D`. -/
theorem selfAdjoint (k : ℕ) (hk : 1 ≤ k) :
    (∀ (p : ℕ) (hp : p.Prime), (∀ (f : ModularForm 𝒮ℒ k) (n : ℕ),
        (qExpansion 1 (TM hp f)).coeff n = (qExpansion 1 f).coeff (p*n) +
          (p : ℂ) ^ (k-1) * (if p ∣ n then (qExpansion 1 f).coeff (n/p) else 0)) ∧
      ∀ f : CuspForm 𝒮ℒ k, ⇑(TS hp hk f) = ⇑(TM hp (up f))) ∧
    (∀ (p ℓ : ℕ) (hp : p.Prime) (hℓ : ℓ.Prime) (f : ModularForm 𝒮ℒ k),
      TM hp (TM hℓ f) = TM hℓ (TM hp f)) ∧
    ∀ (p : ℕ) (hp : p.Prime) (D : Set ℍ), Domain ⊤ D → ∀ f g : CuspForm 𝒮ℒ k,
      pair D (TS hp hk f) g = pair D f (TS hp hk g) :=
  ⟨fun _ hp => ⟨TM_coeff hp hk, TS_coe hp hk⟩, fun _ _ hp hℓ f => commute hp hℓ hk f,
    fun _ hp _ hD f g => symmetric hp hk f g hD⟩

end Arche.Lessons.ModularForms.SelfAdjoint
