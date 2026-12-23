import Arche.Lessons.PadicAnalysis.ExtensionPrime
import Mathlib.RingTheory.DedekindDomain.AdicValuation.Valuation

/-! Steps 2 and 3 of nt.padic-analysis.extension.proof: the exponent of the only prime ideal gives an
absolute value that extends the one of `ℚ_p`, and there is no other. -/

open Finset IsDedekindDomain WithZero Polynomial
open scoped NNReal
namespace Arche.Lessons.PadicAnalysis.ExtensionValue

section general
variable {p : ℕ} [hp : Fact p.Prime] {L : Type*} [Field L] [Algebra ℚ_[p] L]

/-- The absolute value `g` of `L` extends the one of `ℚ_p`. -/
def Extends (p : ℕ) [Fact p.Prime] {L : Type*} [Field L] [Algebra ℚ_[p] L]
    (g : AbsoluteValue L ℝ) : Prop :=
  ∀ a : ℚ_[p], g (algebraMap ℚ_[p] L a) = ‖a‖

/-- It suffices to know the size of `p`, and that the elements of `ℤ_p` have size at most `1`. -/
lemma extends_of {g : AbsoluteValue L ℝ} (int : ∀ a : ℚ_[p], ‖a‖ ≤ 1 → g (algebraMap ℚ_[p] L a) ≤ 1)
    (size : g (p : L) = (p:ℝ)⁻¹) : Extends p g := by
  intro a
  by_cases a0 : a = 0
  · simp [a0]
  have p0 : (p:ℚ_[p]) ≠ 0 := by exact_mod_cast hp.out.ne_zero
  have pr : (p:ℝ) ≠ 0 := by exact_mod_cast hp.out.ne_zero
  let u := a * (p:ℚ_[p])^(-a.valuation)
  have u0 : u ≠ 0 := mul_ne_zero a0 (zpow_ne_zero _ p0)
  have nu : ‖u‖ = 1 := by
    rw [norm_mul, norm_zpow, Padic.norm_p, Padic.norm_eq_zpow_neg_valuation a0, inv_zpow', neg_neg,
      ← zpow_add₀ pr, neg_add_cancel, zpow_zero]
  have gu : g (algebraMap ℚ_[p] L u) = 1 := by
    refine (int u nu.le).antisymm ?_
    have := int u⁻¹ (by rw [norm_inv, nu, inv_one])
    rw [map_inv₀, map_inv₀] at this
    exact (inv_le_one₀ (g.pos (by simpa using u0))).mp this
  have e : a = u * (p:ℚ_[p])^a.valuation := by
    rw [mul_assoc, ← zpow_add₀ p0, neg_add_cancel, zpow_zero, mul_one]
  conv_lhs => rw [e]
  rw [map_mul, map_mul, gu, one_mul, map_zpow₀, map_zpow₀, map_natCast, size, inv_zpow',
    Padic.norm_eq_zpow_neg_valuation a0]

section extension
variable {g : AbsoluteValue L ℝ} (hg : Extends p g)
include hg

lemma size_p : g (p : L) = (p:ℝ)⁻¹ := by
  have := hg p
  rwa [map_natCast, Padic.norm_p] at this

/-- Step 3. An extension is nonarchimedean, since the integers have size at most `1`. -/
lemma nonarchimedean (x y : L) : g (x+y) ≤ max (g x) (g y) := by
  let : NormedField L := g.toNormedField
  have : IsUltrametricDist L := IsUltrametricDist.isUltrametricDist_of_forall_norm_natCast_le_one
    fun n => by
      have := hg n
      rw [map_natCast] at this
      refine this.trans_le ?_
      simpa using Padic.norm_int_le_one (p := p) n
  exact IsUltrametricDist.norm_add_le_max x y

lemma sum_le {ι : Type*} (s : Finset ι) (f : ι → L) {C : ℝ} (hC : 0 ≤ C) (h : ∀ i ∈ s, g (f i) ≤ C) :
    g (∑ i ∈ s, f i) ≤ C := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hC
  | insert i s hi ih =>
    rw [sum_insert hi]
    exact (nonarchimedean hg _ _).trans (max_le (h i (mem_insert_self _ _))
      (ih fun j hj => h j (mem_insert_of_mem hj)))

/-- Step 3. An element that is integral over `ℤ_p` has size at most `1`: from
`x^m = -(a_{m-1} x^(m-1) + ⋯ + a_0)` and `|x| > 1` one would get `|x|^m ≤ |x|^(m-1)`. -/
lemma integral_le [Algebra ℤ_[p] L] [IsScalarTower ℤ_[p] ℚ_[p] L] {x : L} (hx : IsIntegral ℤ_[p] x) :
    g x ≤ 1 := by
  by_contra! big
  obtain ⟨f, monic, root⟩ := hx
  rw [← aeval_def, aeval_eq_sum_range, sum_range_succ, monic.coeff_natDegree, one_smul,
    add_eq_zero_iff_neg_eq] at root
  have coeff (a : ℤ_[p]) : g (algebraMap ℤ_[p] L a) ≤ 1 := by
    rw [IsScalarTower.algebraMap_apply ℤ_[p] ℚ_[p] L, hg]
    exact a.2
  have size := congrArg g root
  rw [g.map_neg, map_pow] at size
  rcases hm : f.natDegree with _ | m
  · simp [hm] at size
  · rw [hm] at size
    have : g x^(m+1) ≤ g x^m := by
      rw [← size]
      refine sum_le hg _ _ (by positivity) fun i hi => ?_
      rw [Algebra.smul_def, map_mul, map_pow]
      exact (mul_le_of_le_one_left (by positivity) (coeff _)).trans
        (pow_le_pow_right₀ big.le (Nat.lt_succ_iff.mp (mem_range.mp hi)))
    exact this.not_gt (pow_lt_pow_right₀ big (Nat.lt_succ_self m))

end extension
end general

lemma faithful (p : ℕ) [Fact p.Prime] (S L : Type*) [Field L] [Algebra ℚ_[p] L] [Algebra ℤ_[p] L]
    [IsScalarTower ℤ_[p] ℚ_[p] L] [CommRing S] [Algebra ℤ_[p] S] [Algebra S L]
    [IsScalarTower ℤ_[p] S L] : FaithfulSMul ℤ_[p] S := by
  rw [faithfulSMul_iff_algebraMap_injective]
  have h : Function.Injective (algebraMap ℤ_[p] L) := by
    rw [IsScalarTower.algebraMap_eq ℤ_[p] ℚ_[p] L]
    exact (algebraMap ℚ_[p] L).injective.comp Subtype.val_injective
  rw [IsScalarTower.algebraMap_eq ℤ_[p] S L, RingHom.coe_comp] at h
  exact h.of_comp

variable (p : ℕ) [hp : Fact p.Prime] (S L : Type*) [Field L] [Algebra ℚ_[p] L] [Algebra ℤ_[p] L]
  [IsScalarTower ℤ_[p] ℚ_[p] L] [CommRing S] [Algebra ℤ_[p] S] [Algebra S L] [IsScalarTower ℤ_[p] S L]
  [IsDedekindDomain S] [IsFractionRing S L] [Module.Finite ℤ_[p] S]

/-- Steps 2 and 3. There is exactly one absolute value on `L` that extends the one of `ℚ_p`, and `S`
is its ring. -/
theorem exists_unique : ∃ f : AbsoluteValue L ℝ, Extends p f ∧ (∀ g, Extends p g → g = f) ∧
    ∀ x, f x ≤ 1 ↔ x ∈ (algebraMap S L).range := by
  have := faithful p S L
  obtain ⟨Q, hQ, prime, mem, only⟩ := ExtensionPrime.one_prime p S
  let v : HeightOneSpectrum S := ⟨Q, prime, hQ⟩
  have same (u : HeightOneSpectrum S) : u = v := HeightOneSpectrum.ext (only _ u.ne_bot u.isPrime)
  have ring (x : L) (h : v.valuation L x ≤ 1) : x ∈ (algebraMap S L).range :=
    HeightOneSpectrum.mem_integers_of_valuation_le_one L x fun u => by rwa [same u]
  have pL : (p:L) ≠ 0 := by
    rw [← map_natCast (algebraMap ℚ_[p] L), Ne, map_eq_zero]
    exact_mod_cast hp.out.ne_zero
  have ne {x : L} (hx : x ≠ 0) : v.valuation L x ≠ 0 := (Valuation.ne_zero_iff _).mpr hx
  -- `w x` is the exponent of `Q` in the factorisation of `xS`, and `c = w p`
  let w (x : L) : ℤ := -log (v.valuation L x)
  have exp_w {x : L} (hx : x ≠ 0) : v.valuation L x = exp (-w x) := by
    simp only [w, neg_neg, exp_log (ne hx)]
  obtain ⟨c, hc, wp⟩ : ∃ c : ℕ, c ≠ 0 ∧ w p = c := by
    have lt : v.valuation L (algebraMap S L p) < 1 := (v.valuation_lt_one_iff_mem p).mpr mem
    rw [map_natCast, exp_w pL, ← exp_zero, exp_lt_exp] at lt
    exact ⟨(w p).toNat, by omega, by omega⟩
  have pc : (0:ℝ) < c := by exact_mod_cast Nat.pos_of_ne_zero hc
  have p1 : (1:ℝ≥0) < p := by exact_mod_cast hp.out.one_lt
  -- Step 2: `|x| = p^(-w(x)/c)`
  let b : ℝ≥0 := (p:ℝ≥0)^((1:ℝ)/c)
  have b1 : 1 < b := NNReal.one_lt_rpow p1 (by positivity)
  let f : AbsoluteValue L ℝ := v.adicAbv b1
  have value {x : L} (hx : x ≠ 0) : f x = (b:ℝ)^(-w x) := by
    change ((WithZeroMulInt.toNNReal (ne_zero_of_lt b1) _ : ℝ≥0) : ℝ) = _
    rw [WithZeroMulInt.toNNReal_neg_apply _ (ne hx), NNReal.coe_zpow, neg_neg]
  have bc : (b:ℝ)^c = p := by
    have : b^c = p := by
      rw [← NNReal.rpow_natCast, ← NNReal.rpow_mul, one_div, inv_mul_cancel₀ pc.ne', NNReal.rpow_one]
    exact_mod_cast this
  have f_ring (x : L) : f x ≤ 1 ↔ x ∈ (algebraMap S L).range := by
    constructor
    · intro h
      refine ring x ((WithZeroMulInt.toNNReal_le_one_iff b1).mp ?_)
      exact_mod_cast h
    · rintro ⟨s, rfl⟩
      exact v.adicAbv_coe_le_one b1 s
  have hf : Extends p f := by
    refine extends_of (fun a ha => (f_ring _).mpr ?_) ?_
    · obtain ⟨z, rfl⟩ : ∃ z : ℤ_[p], algebraMap ℤ_[p] ℚ_[p] z = a := ⟨⟨a, ha⟩, rfl⟩
      refine ⟨algebraMap ℤ_[p] S z, ?_⟩
      rw [← IsScalarTower.algebraMap_apply, ← IsScalarTower.algebraMap_apply]
    · rw [value pL, wp, zpow_neg, zpow_natCast, bc]
  -- Step 3: an element `q` of `Q` that is not in `Q²`
  obtain ⟨q, hq⟩ := v.valuation_exists_uniformizer L
  have q0 : q ≠ 0 := by
    rintro rfl
    rw [map_zero] at hq
    exact exp_ne_zero hq.symm
  have unit {g : AbsoluteValue L ℝ} (hg : Extends p g) {s : S} (hs : s ∉ Q) :
      g (algebraMap S L s) = 1 := by
    have le (s : S) : g (algebraMap S L s) ≤ 1 := by
      refine integral_le hg ?_
      exact (Algebra.IsIntegral.isIntegral (R := ℤ_[p]) s).map (IsScalarTower.toAlgHom ℤ_[p] S L)
    -- the elements of `S` of size less than `1` form a prime ideal
    let T : Ideal S :=
      { carrier := {s | g (algebraMap S L s) < 1}
        zero_mem' := by simp
        add_mem' := fun {a b} ha hb => by
          simp only [Set.mem_ofPred_eq, map_add] at *
          exact (nonarchimedean hg _ _).trans_lt (max_lt ha hb)
        smul_mem' := fun a b hb => by
          simp only [Set.mem_ofPred_eq, smul_eq_mul, map_mul] at *
          exact (mul_le_of_le_one_left (g.nonneg _) (le a)).trans_lt hb }
    have memT (s : S) : s ∈ T ↔ g (algebraMap S L s) < 1 := Iff.rfl
    have T0 : T ≠ ⊥ := fun h => by
      have : (p:S) ∈ T := by
        rw [memT, map_natCast, size_p hg]
        exact inv_lt_one_of_one_lt₀ (by exact_mod_cast hp.out.one_lt)
      rw [h, Ideal.mem_bot] at this
      exact ExtensionPrime.p_ne (p := p) this
    have Tp : T.IsPrime := by
      refine ⟨fun h => ?_, fun {a b} hab => ?_⟩
      · have := (Ideal.eq_top_iff_one T).mp h
        rw [memT, map_one, map_one] at this
        exact lt_irrefl _ this
      · by_contra! no
        rw [memT, memT, not_lt, not_lt] at no
        rw [memT, map_mul, map_mul, (le a).antisymm no.1, (le b).antisymm no.2, one_mul] at hab
        exact lt_irrefl _ hab
    rw [← only T T0 Tp, memT, not_lt] at hs
    exact (le s).antisymm hs
  -- `x` is `q^(w x)` times an element of `S` that is not in `Q`
  have power {g : AbsoluteValue L ℝ} (hg : Extends p g) {x : L} (hx : x ≠ 0) :
      g x = g q^(w x) := by
    let y := x * q^(-w x)
    have hy : v.valuation L y = 1 := by
      rw [map_mul, map_zpow₀, hq, exp_w hx, ← exp_zsmul, ← exp_add, ← exp_zero]
      congr 1
      simp
    obtain ⟨s, hs⟩ := ring y hy.le
    have sQ : s ∉ Q := by
      rw [← hs] at hy
      exact (v.valuation_eq_one_iff_notMem (K := L)).mp hy
    have := unit hg sQ
    rw [hs, map_mul, map_zpow₀, zpow_neg] at this
    exact eq_of_mul_inv_eq_one this
  -- `x = p` gives `|q| = p^(-1/c)`
  have root {g : AbsoluteValue L ℝ} (hg : Extends p g) : g q^c = (p:ℝ)⁻¹ := by
    have := power hg pL
    rw [wp, zpow_natCast, size_p hg] at this
    exact this.symm
  refine ⟨f, hf, fun g hg => ?_, f_ring⟩
  have eq : g q = f q := (pow_left_inj₀ (g.nonneg _) (f.nonneg _) hc).mp
    ((root hg).trans (root hf).symm)
  ext x
  by_cases hx : x = 0
  · simp [hx]
  · rw [power hg hx, power hf hx, eq]

end Arche.Lessons.PadicAnalysis.ExtensionValue
