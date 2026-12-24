import Arche.Lessons.LocalFields.Extension
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic

/-!
# Totally ramified extensions and Eisenstein polynomials

Certificate for `nt.local-fields.totally.proof`. In both directions the values of the terms
`a i ρ^i` are compared: they are different, so a sum has the smallest of them. Mathlib's theory of
Eisenstein polynomials is not used.
-/

namespace Arche.Lessons.LocalFields.Totally

open Arche.Lessons.LocalFields.Basic Arche.Lessons.LocalFields.Extension Module Polynomial
open scoped IntermediateField

variable {K : Type*} [Field K] {v : AddValuation K (WithTop ℤ)}

/-- Eisenstein polynomials over the local field `(K, v)`. -/
structure IsEisenstein (v : AddValuation K (WithTop ℤ)) (g : K[X]) : Prop where
  monic : g.Monic
  one_le_natDegree : 1 ≤ g.natDegree
  coeff_mem : ∀ i < g.natDegree, ((1 : ℤ) : WithTop ℤ) ≤ v (g.coeff i)
  coeff_zero : v (g.coeff 0) = ((1 : ℤ) : WithTop ℤ)

/-- If one term of a sum has a smaller value than all others, the sum has this value. -/
theorem val_sum_eq {F ι : Type*} [Field F] (w : AddValuation F (WithTop ℤ)) (s : Finset ι)
    (t : ι → F) {i : ι} (hi : i ∈ s) (h0 : t i ≠ 0) (h : ∀ j ∈ s, j ≠ i → w (t i) < w (t j)) :
    w (∑ j ∈ s, t j) = w (t i) := by
  classical
  rw [← Finset.add_sum_erase s t hi]
  refine map_add_of_lt w (AddValuation.map_lt_sum _ ((w.ne_top_iff).2 h0) fun j hj => ?_)
  exact h j (Finset.mem_of_mem_erase hj) (Finset.ne_of_mem_erase hj)

variable {L : Type*} [Field L] [Algebra K L] [FiniteDimensional K L]

theorem ramIdx_eq (hv : IsLocalField v) (hf : IsTotallyRamified L hv) :
    ramIdx L hv = finrank K L := by
  rw [finrank_eq L hv, show resDeg L hv = 1 from hf, mul_one]

/-- The value of `c ρ^i` is `n v(c) + i`. -/
theorem ord_term (hv : IsLocalField v) (hf : IsTotallyRamified L hv) {ρ : L}
    (hρ : IsUnif (extVal L hv) ρ) {c : K} (hc : c ≠ 0) (i : ℕ) :
    ord (extVal L hv) (c • ρ ^ i) = finrank K L * ord v c + i := by
  rw [Algebra.smul_def, ord_mul _ (by simpa using hc) (pow_ne_zero i hρ.ne_zero),
    ord_algebraMap hv hc, ord_pow _ hρ.ne_zero, hρ.ord_eq_one, ramIdx_eq hv hf, mul_one]

/-! ### Step 1: a basis of powers -/

/-- `v_L(∑ c i ρ^i)` is the smallest of the numbers `n v(c i) + i` with `c i ≠ 0`. -/
theorem val_sum_powers (hv : IsLocalField v) (hf : IsTotallyRamified L hv) {ρ : L}
    (hρ : IsUnif (extVal L hv) ρ) (c : Fin (finrank K L) → K) (hc : ∃ i, c i ≠ 0) :
    ∃ i, c i ≠ 0 ∧
      extVal L hv (∑ j, c j • ρ ^ (j : ℕ)) = ((finrank K L * ord v (c i) + i : ℤ) : WithTop ℤ) ∧
      ∀ j, c j ≠ 0 → finrank K L * ord v (c i) + i ≤ finrank K L * ord v (c j) + j := by
  classical
  obtain ⟨i₀, hi₀⟩ := hc
  obtain ⟨i, hi, hmin⟩ := Finset.exists_min_image (Finset.univ.filter fun i => c i ≠ 0)
    (fun i => (finrank K L * ord v (c i) + i : ℤ)) ⟨i₀, by simpa using hi₀⟩
  have hi0 : c i ≠ 0 := (Finset.mem_filter.1 hi).2
  have hmin' : ∀ j, c j ≠ 0 →
      (finrank K L * ord v (c i) + i : ℤ) ≤ finrank K L * ord v (c j) + j :=
    fun j hj => hmin j (by simpa using hj)
  have ht : ∀ j, c j ≠ 0 → c j • ρ ^ (j : ℕ) ≠ 0 := fun j hj =>
    smul_ne_zero hj (pow_ne_zero _ hρ.ne_zero)
  refine ⟨i, hi0, ?_, hmin'⟩
  rw [val_sum_eq (extVal L hv) Finset.univ _ (Finset.mem_univ i) (ht i hi0), ← coe_ord _ (ht i hi0),
    ord_term hv hf hρ hi0]
  intro j _ hji
  rw [← coe_ord _ (ht i hi0), ord_term hv hf hρ hi0]
  by_cases hj : c j = 0
  · rw [hj, zero_smul, AddValuation.map_zero]; exact WithTop.coe_lt_top _
  · rw [← coe_ord _ (ht j hj), ord_term hv hf hρ hj]
    refine WithTop.coe_lt_coe.2 (lt_of_le_of_ne (hmin' j hj) fun h => hji (Fin.ext ?_))
    -- the values are different modulo `n`
    have h1 := congrArg (· % (finrank K L : ℤ)) h
    simp only [Int.mul_add_emod_self_left] at h1
    rw [Int.emod_eq_of_lt (by omega) (by exact_mod_cast i.2),
      Int.emod_eq_of_lt (by omega) (by exact_mod_cast j.2)] at h1
    exact_mod_cast h1.symm

theorem linearIndependent_powers (hv : IsLocalField v) (hf : IsTotallyRamified L hv) {ρ : L}
    (hρ : IsUnif (extVal L hv) ρ) :
    LinearIndependent K fun i : Fin (finrank K L) => ρ ^ (i : ℕ) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc
  by_contra h
  push Not at h
  obtain ⟨i, -, h1, -⟩ := val_sum_powers hv hf hρ c h
  rw [hc, AddValuation.map_zero] at h1
  exact WithTop.top_ne_coe h1

/-- The powers `1, ρ, …, ρ^(n-1)` as a basis of `L` over `K`. -/
noncomputable def powerBasisField (hv : IsLocalField v) (hf : IsTotallyRamified L hv) {ρ : L}
    (hρ : IsUnif (extVal L hv) ρ) : Basis (Fin (finrank K L)) K L :=
  have : Nonempty (Fin (finrank K L)) := ⟨⟨0, finrank_pos⟩⟩
  basisOfLinearIndependentOfCardEqFinrank (linearIndependent_powers hv hf hρ) (by simp)

theorem powerBasisField_apply (hv : IsLocalField v) (hf : IsTotallyRamified L hv) {ρ : L}
    (hρ : IsUnif (extVal L hv) ρ) (i : Fin (finrank K L)) :
    powerBasisField hv hf hρ i = ρ ^ (i : ℕ) := by simp [powerBasisField]

/-- A sum `∑ c i ρ^i` is in `𝒪_L` only if all `c i` are in `𝒪_K`. -/
theorem coeff_mem_of_sum_mem (hv : IsLocalField v) (hf : IsTotallyRamified L hv) {ρ : L}
    (hρ : IsUnif (extVal L hv) ρ) (c : Fin (finrank K L) → K)
    (h : ∑ j, c j • ρ ^ (j : ℕ) ∈ 𝒪 (extVal L hv)) (j : Fin (finrank K L)) : c j ∈ 𝒪 v := by
  by_cases hj : c j = 0
  · rw [hj]; exact (𝒪 v).zero_mem
  · obtain ⟨i, -, h1, h2⟩ := val_sum_powers hv hf hρ c ⟨j, hj⟩
    rw [mem_𝒪, h1] at h
    have h3 : (0 : ℤ) ≤ finrank K L * ord v (c i) + i := WithTop.coe_le_coe.1 h
    have h4 := h2 j hj
    have h5 : (j : ℤ) < finrank K L := by exact_mod_cast j.2
    refine (le_iff_ord v (m := 0) hj).2 ?_
    by_contra h6
    push Not at h6
    nlinarith

/-- **The powers of a uniformiser are a basis of `𝒪_L` over `𝒪_K`.** -/
theorem exists_powerBasis (hv : IsLocalField v) (hf : IsTotallyRamified L hv) {ρ : L}
    (hρ : IsUnif (extVal L hv) ρ) :
    ∃ B : Basis (Fin (finrank K L)) (𝒪 v) (𝒪 (extVal L hv)), ∀ i, (B i : L) = ρ ^ (i : ℕ) := by
  let r : Fin (finrank K L) → 𝒪 (extVal L hv) := fun i => ⟨ρ, hρ.mem_𝒪⟩ ^ (i : ℕ)
  have hcoe : ∀ c : Fin (finrank K L) → 𝒪 v,
      ((∑ i, c i • r i : 𝒪 (extVal L hv)) : L) = ∑ i, (c i : K) • ρ ^ (i : ℕ) := fun c => by
    rw [AddSubmonoidClass.coe_finsetSum]
    exact Finset.sum_congr rfl fun i _ => coe_smul_int hv _ _
  have hli : LinearIndependent (𝒪 v) r := by
    rw [Fintype.linearIndependent_iff]
    intro c hc i
    have h1 := hcoe c
    rw [hc] at h1
    exact Subtype.ext (Fintype.linearIndependent_iff.1 (linearIndependent_powers hv hf hρ)
      (fun i => (c i : K)) h1.symm i)
  have hsp : ⊤ ≤ Submodule.span (𝒪 v) (Set.range r) := by
    intro x _
    let c := (powerBasisField hv hf hρ).repr (x : L)
    have hx : ∑ j, c j • ρ ^ (j : ℕ) = x := by
      simpa only [powerBasisField_apply] using (powerBasisField hv hf hρ).sum_repr (x : L)
    have hc := coeff_mem_of_sum_mem hv hf hρ c (by rw [hx]; exact x.2)
    have : x = ∑ i, (⟨c i, hc i⟩ : 𝒪 v) • r i := Subtype.ext (by rw [hcoe, hx])
    rw [this]
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  exact ⟨Basis.mk hli hsp, fun i => by simp [r]⟩

theorem adjoin_eq_top (hv : IsLocalField v) (hf : IsTotallyRamified L hv) {ρ : L}
    (hρ : IsUnif (extVal L hv) ρ) : K⟮ρ⟯ = ⊤ := by
  refine eq_top_iff.2 fun x _ => ?_
  rw [← (powerBasisField hv hf hρ).sum_repr x]
  refine sum_mem fun i _ => ?_
  rw [powerBasisField_apply]
  exact K⟮ρ⟯.smul_mem (pow_mem (IntermediateField.mem_adjoin_simple_self K ρ) _)

theorem adjoin_int_eq_top (hv : IsLocalField v) (hf : IsTotallyRamified L hv) {ρ : L}
    (hρ : IsUnif (extVal L hv) ρ) :
    Algebra.adjoin (𝒪 v) {(⟨ρ, hρ.mem_𝒪⟩ : 𝒪 (extVal L hv))} = ⊤ := by
  obtain ⟨B, hB⟩ := exists_powerBasis hv hf hρ
  refine eq_top_iff.2 fun x _ => ?_
  rw [← B.sum_repr x]
  refine sum_mem fun i _ => Subalgebra.smul_mem _ ?_ _
  have : B i = (⟨ρ, hρ.mem_𝒪⟩ : 𝒪 (extVal L hv)) ^ (i : ℕ) := Subtype.ext (hB i)
  rw [this]
  exact pow_mem (Algebra.subset_adjoin rfl) _

/-! ### Step 2: the minimal polynomial -/

theorem natDegree_minpoly (hv : IsLocalField v) (hf : IsTotallyRamified L hv) {ρ : L}
    (hρ : IsUnif (extVal L hv) ρ) : (minpoly K ρ).natDegree = finrank K L := by
  rw [← IntermediateField.adjoin.finrank (Algebra.IsIntegral.isIntegral ρ), adjoin_eq_top hv hf hρ,
    IntermediateField.finrank_top']

/-- A root of a monic polynomial `X^n + ∑ a i X^i` satisfies `∑ a i ρ^i = -ρ^n`. -/
theorem sum_eq_neg_pow {E : Type*} [Field E] [Algebra K E] {g : K[X]} (hg : g.Monic) {α : E}
    (h : aeval α g = 0) :
    ∑ i ∈ Finset.range g.natDegree, g.coeff i • α ^ i = -α ^ g.natDegree := by
  rw [aeval_eq_sum_range, Finset.sum_range_succ, hg.coeff_natDegree, one_smul] at h
  exact eq_neg_of_add_eq_zero_left h

/-- **The minimal polynomial of a uniformiser is an Eisenstein polynomial.** -/
theorem isEisenstein_minpoly (hv : IsLocalField v) (hf : IsTotallyRamified L hv) {ρ : L}
    (hρ : IsUnif (extVal L hv) ρ) : IsEisenstein v (minpoly K ρ) := by
  have hint : IsIntegral K ρ := Algebra.IsIntegral.isIntegral ρ
  have hdeg := natDegree_minpoly hv hf hρ
  have hn : 0 < finrank K L := finrank_pos
  set a : ℕ → K := fun i => (minpoly K ρ).coeff i
  have hsum : ∑ i : Fin (finrank K L), a i • ρ ^ (i : ℕ) = -ρ ^ finrank K L := by
    have h := sum_eq_neg_pow (minpoly.monic hint) (minpoly.aeval K ρ)
    rw [hdeg, Finset.sum_range] at h
    exact h
  have hval : extVal L hv (∑ i : Fin (finrank K L), a i • ρ ^ (i : ℕ)) =
      ((finrank K L : ℤ) : WithTop ℤ) := by rw [hsum, AddValuation.map_neg, hρ.val_pow]
  have hne : ∃ i : Fin (finrank K L), a i ≠ 0 := by
    by_contra h
    push Not at h
    rw [Finset.sum_eq_zero fun i _ => by rw [h i, zero_smul], AddValuation.map_zero] at hval
    exact WithTop.top_ne_coe hval
  obtain ⟨i, hi, h1, h2⟩ := val_sum_powers hv hf hρ (fun i => a i) hne
  have h3 : (finrank K L * ord v (a i) + i : ℤ) = finrank K L :=
    WithTop.coe_injective (h1.symm.trans hval)
  rw [h3] at h2
  have hpos : ∀ j : Fin (finrank K L), a j ≠ 0 → 1 ≤ ord v (a j) := fun j hj => by
    have h4 := h2 j hj
    have h5 : (j : ℤ) < finrank K L := by exact_mod_cast j.2
    by_contra h6
    have h7 : ord v (a j) ≤ 0 := by omega
    nlinarith
  -- the minimum is attained for `i = 0`
  have hi1 := hpos i hi
  have hn' : (0 : ℤ) < finrank K L := by exact_mod_cast hn
  have hi0 : (i : ℕ) = 0 := by
    have : (i : ℤ) ≤ 0 := by nlinarith
    omega
  have ho : ord v (a 0) = 1 := by
    rw [hi0] at h3
    refine mul_left_cancel₀ hn'.ne' ?_
    rw [mul_one]; simpa using h3
  refine ⟨minpoly.monic hint, by omega, fun j hj => ?_, ?_⟩
  · by_cases h0 : a j = 0
    · change _ ≤ v (a j); rw [h0, v.map_zero]; exact le_top
    · exact (le_iff_ord v h0).2 (hpos ⟨j, hdeg ▸ hj⟩ h0)
  · have : a 0 ≠ 0 := by rw [← hi0]; exact hi
    change v (a 0) = _
    rw [← coe_ord v this, ho]

/-! ### Step 3: the converse -/

/-- If `α ∈ L` is a root of an Eisenstein polynomial of degree `n ≥ [L : K]`, then `[L : K] = n`,
`L / K` is totally ramified, and `v_L(α) = 1`. -/
theorem of_root (hv : IsLocalField v) {g : K[X]} (hg : IsEisenstein v g) {α : L}
    (hα : aeval α g = 0) (hle : finrank K L ≤ g.natDegree) :
    finrank K L = g.natDegree ∧ IsTotallyRamified L hv ∧ IsUnif (extVal L hv) α := by
  have hn := hg.one_le_natDegree
  have hsum := sum_eq_neg_pow hg.monic hα
  set n := g.natDegree with hnn
  have he : 0 < ramIdx L hv := ramIdx_pos hv
  have ha0 : g.coeff 0 ≠ 0 := ne_zero_of_eq v hg.coeff_zero
  have hα0 : α ≠ 0 := by
    rintro rfl
    rw [← coeff_zero_eq_aeval_zero'] at hα
    exact ha0 (by simpa using hα)
  -- the values of the coefficients in `L`
  have hcoef : ∀ i < n, ((ramIdx L hv : ℤ) : WithTop ℤ) ≤ extVal L hv (algebraMap K L (g.coeff i)) :=
    fun i hi => by
      rw [val_algebraMap hv]
      refine le_trans (le_of_eq ?_) (nsmul_le_nsmul_right (hg.coeff_mem i hi) _)
      rw [← WithTop.coe_nsmul, nsmul_eq_mul, mul_one]
  have hterm : ∀ i < n, ((ramIdx L hv + i * ord (extVal L hv) α : ℤ) : WithTop ℤ) ≤
      extVal L hv (g.coeff i • α ^ i) := fun i hi => by
    rw [Algebra.smul_def]
    exact coe_add_le _ (hcoef i hi) (coe_mul_le_pow _ (coe_ord _ hα0).le i)
  have hpow : extVal L hv (-α ^ n) = ((n * ord (extVal L hv) α : ℤ) : WithTop ℤ) := by
    rw [AddValuation.map_neg, ← coe_ord _ (pow_ne_zero n hα0), ord_pow _ hα0]
  have h1 : 1 ≤ ord (extVal L hv) α := by
    by_contra h
    have h' : ord (extVal L hv) α ≤ 0 := by omega
    have h2 : extVal L hv (-α ^ n) < extVal L hv (∑ i ∈ Finset.range n, g.coeff i • α ^ i) := by
      rw [hpow]
      refine AddValuation.map_lt_sum _ WithTop.coe_ne_top fun i hi => ?_
      refine lt_of_lt_of_le (WithTop.coe_lt_coe.2 ?_) (hterm i (Finset.mem_range.1 hi))
      have : (i : ℤ) < n := by exact_mod_cast Finset.mem_range.1 hi
      have he' : (0 : ℤ) < ramIdx L hv := by exact_mod_cast he
      nlinarith
    rw [hsum] at h2
    exact lt_irrefl _ h2
  have h0val : extVal L hv (g.coeff 0 • α ^ 0) = ((ramIdx L hv : ℤ) : WithTop ℤ) := by
    rw [pow_zero, Algebra.smul_def, mul_one]; exact val_unif hv hg.coeff_zero
  have h2 : (n * ord (extVal L hv) α : ℤ) = ramIdx L hv := by
    have h3 := val_sum_eq (extVal L hv) (Finset.range n) (fun i => g.coeff i • α ^ i)
      (i := 0) (Finset.mem_range.2 hn) (smul_ne_zero ha0 (by simp)) fun j hj hj0 => by
        rw [h0val]
        refine lt_of_lt_of_le (WithTop.coe_lt_coe.2 ?_) (hterm j (Finset.mem_range.1 hj))
        have : (0 : ℤ) < j := by exact_mod_cast Nat.pos_of_ne_zero hj0
        nlinarith
    rw [h0val, hsum, hpow] at h3
    exact WithTop.coe_injective h3
  have hf : 0 < resDeg L hv := resDeg_pos hv
  have h4 := finrank_eq L hv
  have h5 : n ≤ ramIdx L hv := by zify; rw [← h2]; nlinarith
  have h6 : ramIdx L hv ≤ finrank K L := by rw [h4]; exact Nat.le_mul_of_pos_right _ hf
  have h7 : ramIdx L hv = finrank K L := by omega
  refine ⟨by omega, ?_, ?_⟩
  · rw [← h7] at h4
    exact Nat.eq_of_mul_eq_mul_left he (by rw [← h4, mul_one])
  · have h8 : ord (extVal L hv) α = 1 := by
      have hn0 : (n : ℤ) ≠ 0 := by omega
      refine mul_left_cancel₀ hn0 ?_
      rw [h2, mul_one]; exact_mod_cast (by omega : ramIdx L hv = n)
    rw [IsUnif, ← coe_ord _ hα0, h8]

/-- Step 3 for a root `α` in any extension `E` of `K`. -/
theorem of_eisenstein (hv : IsLocalField v) {g : K[X]} (hg : IsEisenstein v g) {E : Type*} [Field E]
    [Algebra K E] {α : E} (hα : aeval α g = 0) :
    Irreducible g ∧ minpoly K α = g ∧ ∃ _ : FiniteDimensional K K⟮α⟯,
      finrank K K⟮α⟯ = g.natDegree ∧ IsTotallyRamified K⟮α⟯ hv ∧
      IsUnif (extVal K⟮α⟯ hv) (IntermediateField.AdjoinSimple.gen K α) := by
  have hint : IsIntegral K α := ⟨g, hg.monic, by rwa [← aeval_def]⟩
  have hfin : FiniteDimensional K K⟮α⟯ := IntermediateField.adjoin.finiteDimensional hint
  have hdvd : minpoly K α ∣ g := minpoly.dvd K α hα
  have hroot : aeval (IntermediateField.AdjoinSimple.gen K α) g = 0 := by
    apply (algebraMap K⟮α⟯ E).injective
    rw [← aeval_algebraMap_apply, IntermediateField.AdjoinSimple.algebraMap_gen, hα, map_zero]
  have h := of_root hv hg hroot (by
    rw [IntermediateField.adjoin.finrank hint]
    exact natDegree_le_of_dvd hdvd hg.monic.ne_zero)
  have hmin : minpoly K α = g := by
    refine (eq_of_monic_of_dvd_of_natDegree_le (minpoly.monic hint) hg.monic hdvd ?_).symm
    rw [← h.1, IntermediateField.adjoin.finrank hint]
  exact ⟨hmin ▸ minpoly.irreducible hint, hmin, hfin, h⟩

/-! ### The statement -/

/-- **Totally ramified extensions and Eisenstein polynomials** (`nt.local-fields.totally.proof`),
parts (a) and (b). -/
theorem totally (hv : IsLocalField v) :
    -- (a)
    (∀ (L : Type*) [Field L] [Algebra K L] [FiniteDimensional K L], IsTotallyRamified L hv →
      ∀ (ρ : L) (hρ : IsUnif (extVal L hv) ρ),
        (∃ B : Basis (Fin (finrank K L)) (𝒪 v) (𝒪 (extVal L hv)), ∀ i, (B i : L) = ρ ^ (i : ℕ)) ∧
        K⟮ρ⟯ = ⊤ ∧ Algebra.adjoin (𝒪 v) {(⟨ρ, hρ.mem_𝒪⟩ : 𝒪 (extVal L hv))} = ⊤ ∧
        IsEisenstein v (minpoly K ρ) ∧ (minpoly K ρ).natDegree = finrank K L) ∧
    -- (b)
    ∀ (g : K[X]), IsEisenstein v g → ∀ (E : Type*) [Field E] [Algebra K E] (α : E),
      aeval α g = 0 → Irreducible g ∧ ∃ _ : FiniteDimensional K K⟮α⟯,
        finrank K K⟮α⟯ = g.natDegree ∧ IsTotallyRamified K⟮α⟯ hv ∧
        IsUnif (extVal K⟮α⟯ hv) (IntermediateField.AdjoinSimple.gen K α) := by
  refine ⟨fun L => ?_, fun g hg E => ?_⟩
  · intro _ _ _ hf ρ hρ
    exact ⟨exists_powerBasis hv hf hρ, adjoin_eq_top hv hf hρ, adjoin_int_eq_top hv hf hρ,
      isEisenstein_minpoly hv hf hρ, natDegree_minpoly hv hf hρ⟩
  · intro _ _ α hα
    have h := of_eisenstein hv hg hα
    exact ⟨h.1, h.2.2⟩

end Arche.Lessons.LocalFields.Totally
