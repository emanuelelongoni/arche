import Mathlib
import Arche.Lessons.ModularForms.Hecke

/-! The Hecke operator of level one as a map of modular forms and of cusp forms. The operator is
the trace from `Γ₀(p)` of `p^{k-1} f(pz)`: this is the sum over the sublattices of index `p` in the
proof of nt.modforms.hecke, which the later atoms cite. -/

open UpperHalfPlane ModularGroup ModularForm CongruenceSubgroup Finset
open Matrix.SpecialLinearGroup (mapGL)
open scoped MatrixGroups Pointwise
noncomputable section
namespace Arche.Lessons.ModularForms.Shared

variable {k p : ℕ}

/-- The matrix `diag(p, 1)`. -/
def diag (hp : p.Prime) : GL (Fin 2) ℝ :=
  Matrix.GeneralLinearGroup.mkOfDetNeZero !![(p : ℝ), 0; 0, 1]
    (by simpa using hp.ne_zero)

lemma diag_det (hp : p.Prime) : (diag hp).det.val = p := by
  simp [diag, Matrix.GeneralLinearGroup.mkOfDetNeZero]

lemma diag_smul (hp : p.Prime) (z : ℍ) : diag hp • z = Sublattices.stretch p hp z := by
  apply UpperHalfPlane.ext
  rw [coe_smul_of_det_pos (by rw [diag_det]; exact_mod_cast hp.pos)]
  simp [diag, num, denom, Sublattices.stretch, Matrix.GeneralLinearGroup.mkOfDetNeZero]

/-- The representatives `1` and `S T^j` of the cosets of `Γ₀(p)`: their lower rows `(0,1)` and
`(1,j)` represent the lines modulo `p`. -/
def rep (p : ℕ) : Option (Fin p) → SL(2, ℤ)
  | none => 1
  | some j => S * T ^ (j : ℕ)

lemma rep_row (j : Fin p) : rep p (some j) 1 0 = 1 ∧ rep p (some j) 1 1 = (j : ℕ) := by
  have h (n : ℤ) : (S * T ^ n) 1 0 = 1 ∧ (S * T ^ n) 1 1 = n := by
    rw [Matrix.SpecialLinearGroup.coe_mul, coe_S, coe_T_zpow]
    constructor <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  have := h (j : ℕ)
  rwa [zpow_natCast] at this

/-- Two matrices lie in one coset exactly if `c d' - c' d ≡ 0`, that is, if their lower rows span
one line. -/
lemma same_coset (g h : SL(2, ℤ)) :
    g * h⁻¹ ∈ Gamma0 p ↔ ((g 1 0 * h 1 1 - g 1 1 * h 1 0 : ℤ) : ZMod p) = 0 := by
  rw [Gamma0_mem]
  have : (g * h⁻¹) 1 0 = g 1 0 * h 1 1 - g 1 1 * h 1 0 := by
    simp [Matrix.SpecialLinearGroup.SL2_inv_expl, Matrix.mul_apply, Fin.sum_univ_two]; ring
  rw [this]

/-- Every matrix lies in the coset of exactly one representative. -/
lemma exists_unique_rep (hp : p.Prime) (g : SL(2, ℤ)) : ∃! i, g * (rep p i)⁻¹ ∈ Gamma0 p := by
  have := Fact.mk hp
  have none' : g * (rep p none)⁻¹ ∈ Gamma0 p ↔ ((g 1 0 : ℤ) : ZMod p) = 0 := by
    rw [same_coset]; simp [rep]
  have some' (j : Fin p) : g * (rep p (some j))⁻¹ ∈ Gamma0 p ↔
      ((g 1 0 : ℤ) : ZMod p) * (j : ℕ) = ((g 1 1 : ℤ) : ZMod p) := by
    rw [same_coset, (rep_row j).1, (rep_row j).2]; push_cast; rw [mul_one, sub_eq_zero]
  by_cases hc : ((g 1 0 : ℤ) : ZMod p) = 0
  · refine ⟨none, none'.mpr hc, ?_⟩
    rintro (_ | j) hj
    · rfl
    · exfalso
      have hj := (some' j).mp hj
      rw [hc, zero_mul] at hj
      have d : ((g.val.det : ℤ) : ZMod p) = 1 := by rw [g.det_coe]; simp
      rw [Matrix.det_fin_two] at d
      push_cast at d
      rw [hc, ← hj] at d
      simp at d
  · refine ⟨some ⟨((g 1 1 : ZMod p) / (g 1 0 : ZMod p)).val, ZMod.val_lt _⟩, ?_, ?_⟩
    · exact (some' _).mpr (by rw [ZMod.natCast_zmod_val, mul_div_cancel₀ _ hc])
    · rintro (_ | j) hj
      · exact absurd (none'.mp hj) hc
      · congr 1
        apply Fin.ext
        have e : ((j : ℕ) : ZMod p) = (g 1 1 : ZMod p) / (g 1 0 : ZMod p) :=
          (eq_div_iff hc).mpr (by rw [mul_comm]; exact (some' j).mp hj)
        exact (ZMod.val_natCast_of_lt j.2).symm.trans (congrArg ZMod.val e)

lemma mapGL_entries (g : SL(2, ℤ)) :
    ((mapGL ℝ g : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) = g.val.map (fun n : ℤ => (n : ℝ)) := rfl

/-- The conjugate matrix: `diag(p,1) (a, b; c, d) = (a, pb; c/p, d) diag(p,1)`. -/
lemma conj_diag (hp : p.Prime) {g : SL(2, ℤ)} (hg : g ∈ Gamma0 p) :
    ∃ g' : SL(2, ℤ), diag hp * mapGL ℝ g = mapGL ℝ g' * diag hp ∧ g' 0 1 = p * g 0 1 := by
  rw [Gamma0_mem, ZMod.intCast_zmod_eq_zero_iff_dvd] at hg
  obtain ⟨c, hc⟩ := hg
  have d := g.det_coe
  rw [Matrix.det_fin_two] at d
  obtain ⟨g', e⟩ : ∃ g' : SL(2, ℤ), g'.val = !![g 0 0, p * g 0 1; c, g 1 1] := by
    refine ⟨⟨_, ?_⟩, rfl⟩
    rw [Matrix.det_fin_two_of]
    rw [hc] at d; linear_combination d
  refine ⟨g', Units.ext ?_, by rw [e]; rfl⟩
  rw [Units.val_mul, Units.val_mul, mapGL_entries, mapGL_entries, e]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [diag, Matrix.GeneralLinearGroup.mkOfDetNeZero, Matrix.mul_apply, Fin.sum_univ_two, hc,
      mul_comm]

lemma level (hp : p.Prime) : ((Gamma0 p : Subgroup SL(2, ℤ)) : Subgroup (GL (Fin 2) ℝ)) ≤
    ConjAct.toConjAct (diag hp)⁻¹ • 𝒮ℒ := by
  rintro _ ⟨g, hg, rfl⟩
  obtain ⟨g', e, -⟩ := conj_diag hp hg
  rw [map_inv, Subgroup.mem_inv_pointwise_smul_iff, ConjAct.toConjAct_smul]
  exact ⟨g', by rw [e, mul_inv_cancel_right]⟩

/-- The form `p^{k-1} f(pz)` of level `Γ₀(p)`. -/
def B (hp : p.Prime) (f : ModularForm 𝒮ℒ k) :
    ModularForm ((Gamma0 p : Subgroup SL(2, ℤ)) : Subgroup (GL (Fin 2) ℝ)) k :=
  (ModularForm.translate f (diag hp)).restrict (level hp)

lemma B_apply (hp : p.Prime) (hk : 1 ≤ k) (f : ModularForm 𝒮ℒ k) (z : ℍ) :
    B hp f z = (p : ℂ) ^ (k-1) * f (Sublattices.stretch p hp z) := by
  change (⇑f ∣[(k : ℤ)] diag hp) z = _
  have h1 : denom (diag hp) z = 1 := by
    simp [diag, denom, Matrix.GeneralLinearGroup.mkOfDetNeZero]
  have h2 : σ (diag hp) = .refl ℝ ℂ := by
    rw [σ, ite_eq_left (by rw [diag_det]; exact_mod_cast hp.pos)]
  rw [slash_apply, diag_smul, h1, one_zpow, h2, diag_det, mul_one, mul_comm]
  have : ((k : ℤ) - 1) = ((k - 1 : ℕ) : ℤ) := by omega
  rw [this, zpow_natCast]
  simp

/-- The Hecke operator on modular forms. -/
def TM (hp : p.Prime) (f : ModularForm 𝒮ℒ k) : ModularForm 𝒮ℒ k :=
  have := NeZero.mk hp.ne_zero
  ModularForm.trace 𝒮ℒ (B hp f)

/-- The sum over the cosets of `Γ₀(p)`. -/
lemma TM_cosets (hp : p.Prime) (f : ModularForm 𝒮ℒ k) (z : ℍ) :
    TM hp f z = ∑ i, (⇑(B hp f) ∣[(k : ℤ)] rep p i) z := by
  have := NeZero.mk hp.ne_zero
  let 𝒢 := ((Gamma0 p : Subgroup SL(2, ℤ)) : Subgroup (GL (Fin 2) ℝ))
  let : Fintype (𝒮ℒ ⧸ 𝒢.subgroupOf 𝒮ℒ) := Fintype.ofFinite _
  let r : SL(2, ℤ) → 𝒮ℒ := fun g => ⟨mapGL ℝ g, g, rfl⟩
  let e : Option (Fin p) → 𝒮ℒ ⧸ 𝒢.subgroupOf 𝒮ℒ := fun i => QuotientGroup.mk (r (rep p i))⁻¹
  have eq (g : SL(2, ℤ)) (i) : (QuotientGroup.mk (r g)⁻¹ : 𝒮ℒ ⧸ 𝒢.subgroupOf 𝒮ℒ) = e i ↔
      g * (rep p i)⁻¹ ∈ Gamma0 p := by
    rw [QuotientGroup.eq, inv_inv, Subgroup.mem_subgroupOf]
    change mapGL ℝ g * (mapGL ℝ (rep p i))⁻¹ ∈ 𝒢 ↔ _
    rw [← map_inv, ← map_mul]
    exact Subgroup.mem_map_iff_mem Matrix.SpecialLinearGroup.mapGL_injective
  have bij : Function.Bijective e := by
    constructor
    · intro i j h
      exact (exists_unique_rep hp (rep p i)).unique ((eq _ i).mp rfl) ((eq _ j).mp h)
    · intro q
      obtain ⟨⟨_, g, rfl⟩, rfl⟩ := QuotientGroup.mk_surjective q
      obtain ⟨i, hi, -⟩ := exists_unique_rep hp g⁻¹
      refine ⟨i, ((eq _ i).mpr hi).symm.trans ?_⟩
      congr 1
      exact Subtype.ext (by simp [r])
  have h := congrFun (ModularForm.coe_trace 𝒮ℒ (B hp f)) z
  refine h.trans ?_
  rw [Finset.sum_apply, ← bij.sum_comp]
  refine Finset.sum_congr rfl fun i _ => ?_
  change (⇑(B hp f) ∣[(k : ℤ)] ((r (rep p i))⁻¹ : 𝒮ℒ).val⁻¹) z = _
  simp [r]; rfl

/-- The operator as a sum over the sublattices of index `p`, in the two forms used later. -/
lemma TM_sum (hp : p.Prime) (hk : 1 ≤ k) (f : ModularForm 𝒮ℒ k) (z : ℍ) :
    TM hp f z = (p : ℂ) ^ (k-1) *
      ∑ i, f (Sublattices.stretch p hp (rep p i • z)) * denom (rep p i) z ^ (-(k : ℤ)) := by
  rw [TM_cosets, mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [SL_slash_apply, B_apply hp hk, mul_assoc]

lemma TM_shift (hp : p.Prime) (hk : 1 ≤ k) (f : ModularForm 𝒮ℒ k) (z : ℍ) :
    TM hp f z = (p : ℂ) ^ (k-1) * f (Sublattices.stretch p hp z) +
      (∑ b ∈ range p, f (Sublattices.shift p hp z b)) / p := by
  have p0 : (p : ℂ) ≠ 0 := by exact_mod_cast hp.ne_zero
  rw [TM_sum hp hk, Fintype.sum_option, mul_add, sum_div, mul_sum, ← Fin.sum_univ_eq_sum_range
    (fun b => f (Sublattices.shift p hp z b) / p) p]
  congr 1
  · simp [rep, denom]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hd : denom (rep p (some j)) z = z + (j : ℕ) := by
    rw [ModularGroup.denom_apply, (rep_row j).1, (rep_row j).2]; simp
  have hz : (z : ℂ) + (j : ℕ) ≠ 0 := by
    rw [← hd]; exact denom_ne_zero _ _
  have hs : Sublattices.stretch p hp (rep p (some j) • z) = S • Sublattices.shift p hp z j := by
    apply UpperHalfPlane.ext
    have e : ((rep p (some j) • z : ℍ) : ℂ) = -1 / (z + (j : ℕ)) := by
      have t : (T ^ (j : ℕ) • z : ℍ) = T ^ ((j : ℕ) : ℤ) • z := by rw [zpow_natCast]
      rw [rep, mul_smul, t, modular_S_smul, UpperHalfPlane.coe_mk, coe_T_zpow_smul_eq,
        inv_neg, neg_div, one_div]
      simp
    rw [modular_S_smul]
    change (p : ℂ) * ((rep p (some j) • z : ℍ) : ℂ) = (-(((z : ℂ) + (j : ℕ)) / p))⁻¹
    rw [e]; field_simp
  have hS := SlashInvariantForm.slash_action_eqn'' f
    (MonoidHom.mem_range.mpr ⟨S, rfl⟩ : mapGL ℝ S ∈ 𝒮ℒ) (Sublattices.shift p hp z j)
  have hf : f (S • Sublattices.shift p hp z j) =
      (((z : ℂ) + (j : ℕ)) / p) ^ (k : ℤ) * f (Sublattices.shift p hp z j) := by
    refine hS.trans ?_
    congr 2
    exact (denom_S _)
  rw [hs, hf, hd, zpow_neg, zpow_natCast, zpow_natCast, div_pow]
  clear hS hf hs
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  rw [Nat.add_sub_cancel]
  field_simp
  ring

/-- The coefficients of the operator. -/
lemma TM_coeff (hp : p.Prime) (hk : 1 ≤ k) (f : ModularForm 𝒮ℒ k) (n : ℕ) :
    (qExpansion 1 (TM hp f)).coeff n = (qExpansion 1 f).coeff (p*n) +
      (p : ℂ) ^ (k-1) * (if p ∣ n then (qExpansion 1 f).coeff (n/p) else 0) := by
  refine (ModularFormClass.qExpansion_coeff_unique one_pos one_mem_strictPeriods_SL
    (c := Hecke.coeff p k fun i => (qExpansion 1 f).coeff i) (fun z => ?_) n).symm
  rw [TM_shift hp hk]
  simpa [Hecke.q, Function.Periodic.qParam] using Hecke.expansion p k hp f z

/-- A cusp form as a modular form. -/
abbrev up (f : CuspForm 𝒮ℒ k) : ModularForm 𝒮ℒ k := CuspForm.toModularFormₗ f

lemma cusp_zero (f : CuspForm 𝒮ℒ k) : (qExpansion 1 f).coeff 0 = 0 :=
  CuspFormClass.qExpansion_coeff_zero f one_pos one_mem_strictPeriods_SL

/-- The Hecke operator on cusp forms. -/
def TS (hp : p.Prime) (hk : 1 ≤ k) (f : CuspForm 𝒮ℒ k) : CuspForm 𝒮ℒ k :=
  toCuspForm (TM hp (up f)) (by
    rw [TM_coeff hp hk]
    have : (qExpansion 1 (up f)).coeff 0 = 0 := cusp_zero f
    simp only [mul_zero, dvd_zero, ite_true, Nat.zero_div, this, add_zero])

lemma TS_coe (hp : p.Prime) (hk : 1 ≤ k) (f : CuspForm 𝒮ℒ k) : ⇑(TS hp hk f) = ⇑(TM hp (up f)) := rfl

lemma TS_coeff (hp : p.Prime) (hk : 1 ≤ k) (f : CuspForm 𝒮ℒ k) (n : ℕ) :
    (qExpansion 1 (TS hp hk f)).coeff n = (qExpansion 1 f).coeff (p*n) +
      (p : ℂ) ^ (k-1) * (if p ∣ n then (qExpansion 1 f).coeff (n/p) else 0) :=
  TM_coeff hp hk (up f) n

/-- A cusp form is determined by its coefficients. -/
lemma cusp_ext {f g : CuspForm 𝒮ℒ k}
    (h : ∀ n, (qExpansion 1 f).coeff n = (qExpansion 1 g).coeff n) : f = g :=
  CuspForm.toModularFormₗ_injective
    ((ModularForm.qExpansion_inj one_pos one_mem_strictPeriods_SL).mp (PowerSeries.ext h))

end Arche.Lessons.ModularForms.Shared
