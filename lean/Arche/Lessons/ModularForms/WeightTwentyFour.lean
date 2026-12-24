import Mathlib
import Arche.Lessons.ModularForms.Eigenforms
import Arche.Lessons.ModularForms.Delta

open UpperHalfPlane ModularForm EisensteinSeries Filter
open scoped MatrixGroups Topology ArithmeticFunction.sigma
noncomputable section
namespace Arche.Lessons.ModularForms.WeightTwentyFour
open Petersson Shared Eigenforms

local notation "S₂₄" => CuspForm 𝒮ℒ ((24 : ℕ) : ℤ)
local notation "DD" => CuspForm.discriminant

/-! The basis. -/

/-- `g = Δ E₄³`. -/
def g : S₂₄ := CuspForm.ofMulDiscriminant (ModularForm.mcast (by norm_num) (E₄.pow 3))

/-- `h = Δ²`. -/
def h : S₂₄ := CuspForm.ofMulDiscriminant
  (ModularForm.mcast (by norm_num) (CuspForm.toModularFormₗ DD))

lemma g_apply (z : ℍ) : g z = discriminant z * E₄ z ^ 3 := rfl

lemma h_apply (z : ℍ) : h z = discriminant z * discriminant z := rfl

lemma g_series : qExpansion 1 g = qExpansion 1 discriminant * qExpansion 1 E₄ ^ 3 := by
  have h1 := ModularForm.qExpansion_mul one_pos one_mem_strictPeriods_SL
    (CuspForm.toModularFormₗ DD) (E₄.pow 3)
  rw [ModularForm.qExpansion_pow one_pos one_mem_strictPeriods_SL] at h1
  exact h1

lemma h_series : qExpansion 1 h = qExpansion 1 discriminant * qExpansion 1 discriminant :=
  ModularForm.qExpansion_mul one_pos one_mem_strictPeriods_SL
    (CuspForm.toModularFormₗ DD) (CuspForm.toModularFormₗ DD)

lemma four (n : ℕ) (hn : n ≠ 0) : (qExpansion 1 E₄).coeff n = 240 * (σ 3 n : ℂ) := by
  have := E_qExpansion_coeff (k := 4) (by norm_num) ⟨2, rfl⟩ n
  rw [ite_eq_right hn] at this
  refine this.trans ?_
  norm_num [show bernoulli 4 = -1 / 30 by decide +kernel]

lemma six (n : ℕ) (hn : n ≠ 0) : (qExpansion 1 E₆).coeff n = -504 * (σ 5 n : ℂ) := by
  have := E_qExpansion_coeff (k := 6) (by norm_num) ⟨3, rfl⟩ n
  rw [ite_eq_right hn] at this
  refine this.trans ?_
  norm_num [show bernoulli 6 = 1 / 42 by decide +kernel]

lemma four_zero : (qExpansion 1 E₄).coeff 0 = 1 := E_qExpansion_coeff_zero _ ⟨2, rfl⟩
lemma six_zero : (qExpansion 1 E₆).coeff 0 = 1 := E_qExpansion_coeff_zero _ ⟨3, rfl⟩

/-- `1728 Δ = E₄³ - E₆²` for the series. -/
lemma delta_series : (1728 : ℂ) • qExpansion 1 discriminant =
    qExpansion 1 E₄ ^ 3 - qExpansion 1 E₆ ^ 2 := by
  let d : ModularForm 𝒮ℒ 12 :=
    ModularForm.mcast (by decide) (E₄.pow 3) - ModularForm.mcast (by decide) (E₆.pow 2)
  have h1 := ModularForm.qExpansion_sub one_pos one_mem_strictPeriods_SL
    (ModularForm.mcast (by decide) (E₄.pow 3) : ModularForm 𝒮ℒ 12)
    (ModularForm.mcast (by decide) (E₆.pow 2) : ModularForm 𝒮ℒ 12)
  have h2 := ModularForm.qExpansion_smul one_pos one_mem_strictPeriods_SL (1728 : ℂ) DD
  have e : (1728 : ℂ) • ⇑DD = ⇑d := by
    funext z
    change 1728 * discriminant z = E₄ z ^ 3 - E₆ z ^ 2
    rw [Structure.identity]; ring
  rw [e] at h2
  rw [ModularForm.qExpansion_mcast, ModularForm.qExpansion_mcast,
    ModularForm.qExpansion_pow one_pos one_mem_strictPeriods_SL,
    ModularForm.qExpansion_pow one_pos one_mem_strictPeriods_SL] at h1
  exact h2.symm.trans h1

lemma sig3 : σ 3 1 = 1 ∧ σ 3 2 = 9 ∧ σ 3 3 = 28 ∧ σ 3 4 = 73 := by decide +kernel
lemma sig5 : σ 5 1 = 1 ∧ σ 5 2 = 33 ∧ σ 5 3 = 244 ∧ σ 5 4 = 1057 := by decide +kernel

/-- `Δ = q - 24q² + 252q³ - 1472q⁴ + ⋯`. -/
lemma delta_coeffs : (qExpansion 1 discriminant).coeff 0 = 0 ∧
    (qExpansion 1 discriminant).coeff 1 = 1 ∧ (qExpansion 1 discriminant).coeff 2 = -24 ∧
    (qExpansion 1 discriminant).coeff 3 = 252 ∧ (qExpansion 1 discriminant).coeff 4 = -1472 := by
  have key (n : ℕ) := congrArg (PowerSeries.coeff n) delta_series
  obtain ⟨s1, s2, s3, s4⟩ := sig3
  obtain ⟨t1, t2, t3, t4⟩ := sig5
  have f1 := four 1 (by norm_num); have f2 := four 2 (by norm_num)
  have f3 := four 3 (by norm_num); have f4 := four 4 (by norm_num)
  have g1 := six 1 (by norm_num); have g2 := six 2 (by norm_num)
  have g3 := six 3 (by norm_num); have g4 := six 4 (by norm_num)
  rw [s1] at f1; rw [s2] at f2; rw [s3] at f3; rw [s4] at f4
  rw [t1] at g1; rw [t2] at g2; rw [t3] at g3; rw [t4] at g4
  have k0 := key 0; have k1 := key 1; have k2 := key 2; have k3 := key 3; have k4 := key 4
  simp only [PowerSeries.coeff_smul, smul_eq_mul, map_sub, pow_succ, pow_zero, one_mul,
    PowerSeries.coeff_mul, Finset.Nat.antidiagonal_succ, Finset.Nat.antidiagonal_zero,
    Finset.sum_cons, Finset.map_singleton, Finset.sum_singleton, Finset.map_cons,
    Function.Embedding.prodMap, Function.Embedding.coeFn_mk, Prod.map, Nat.succ_eq_add_one,
    Function.Embedding.refl_apply, zero_add, Nat.reduceAdd, four_zero, six_zero, f1, f2, f3, f4,
    g1, g2, g3, g4] at k0 k1 k2 k3 k4
  norm_num at k0 k1 k2 k3 k4
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simpa using k0
  · exact k1
  · linear_combination k2 / 1728
  · linear_combination k3 / 1728
  · linear_combination k4 / 1728

/-- `g = q + 696q² + 162252q³ + 12831808q⁴ + ⋯`. -/
lemma g_coeffs : a g 1 = 1 ∧ a g 2 = 696 ∧ a g 3 = 162252 ∧ a g 4 = 12831808 := by
  obtain ⟨d0, d1, d2, d3, d4⟩ := delta_coeffs
  obtain ⟨s1, s2, s3, s4⟩ := sig3
  have f1 := four 1 (by norm_num); have f2 := four 2 (by norm_num)
  have f3 := four 3 (by norm_num)
  rw [s1] at f1; rw [s2] at f2; rw [s3] at f3
  unfold a
  rw [g_series]
  simp only [pow_succ, pow_zero, one_mul,
    PowerSeries.coeff_mul, Finset.Nat.antidiagonal_succ, Finset.Nat.antidiagonal_zero,
    Finset.sum_cons, Finset.map_singleton, Finset.sum_singleton, Finset.map_cons,
    Function.Embedding.prodMap, Function.Embedding.coeFn_mk, Prod.map, Nat.succ_eq_add_one,
    Function.Embedding.refl_apply, zero_add, Nat.reduceAdd, four_zero, f1, f2, f3,
    d0, d1, d2, d3, d4]
  norm_num

/-- `h = q² - 48q³ + 1080q⁴ + ⋯`. -/
lemma h_coeffs : a h 1 = 0 ∧ a h 2 = 1 ∧ a h 3 = -48 ∧ a h 4 = 1080 := by
  obtain ⟨d0, d1, d2, d3, d4⟩ := delta_coeffs
  unfold a
  rw [h_series]
  simp only [PowerSeries.coeff_mul, Finset.Nat.antidiagonal_succ, Finset.Nat.antidiagonal_zero,
    Finset.sum_cons, Finset.map_singleton, Finset.sum_singleton, Finset.map_cons,
    Function.Embedding.prodMap, Function.Embedding.coeFn_mk, Prod.map, Nat.succ_eq_add_one,
    Function.Embedding.refl_apply, zero_add, Nat.reduceAdd, d0, d1, d2, d3, d4]
  norm_num

lemma a_add {k : ℕ} (u v : CuspForm 𝒮ℒ k) (n : ℕ) : a (u + v) n = a u n + a v n := by
  have := congrArg (PowerSeries.coeff n)
    (ModularForm.qExpansion_add one_pos one_mem_strictPeriods_SL (up u) (up v))
  rw [map_add] at this
  exact this

/-- `S₂₄ = Δ·M₁₂`, and a form of weight 12 is a combination of `E₄³` and `Δ`. -/
lemma spans (f : S₂₄) : ∃ x y : ℂ, f = x • g + y • h := by
  let q : ModularForm 𝒮ℒ 12 := ModularForm.mcast (by norm_num) (Structure.quotient f)
  let e : ModularForm 𝒮ℒ 12 := ModularForm.mcast (by decide) (E₄.pow 3)
  let x := (qExpansion 1 q).coeff 0
  have he : (qExpansion 1 e).coeff 0 = 1 := by
    change (qExpansion 1 (E₄.pow 3)).coeff 0 = 1
    rw [ModularForm.qExpansion_pow one_pos one_mem_strictPeriods_SL,
      PowerSeries.coeff_zero_eq_constantCoeff, map_pow,
      ← PowerSeries.coeff_zero_eq_constantCoeff_apply, four_zero, one_pow]
  have hr : (qExpansion 1 (q - x • e)).coeff 0 = 0 := by
    have h1 := ModularForm.qExpansion_sub one_pos one_mem_strictPeriods_SL q (x • e)
    have h2 := ModularForm.qExpansion_smul one_pos one_mem_strictPeriods_SL x e
    have h3 := congrArg (PowerSeries.coeff 0) h1
    refine h3.trans ?_
    rw [map_sub]
    have h4 := congrArg (PowerSeries.coeff 0) h2
    rw [PowerSeries.coeff_smul, he, smul_eq_mul, mul_one] at h4
    exact sub_eq_zero.mpr h4.symm
  let r := toCuspForm (q - x • e) hr
  let y := (qExpansion 1 (Structure.quotient r)).coeff 0
  refine ⟨x, y, ?_⟩
  ext z
  have h1 : f z = discriminant z * q z := congrFun (Structure.divide f) z
  have h2 : q z - x * e z = discriminant z * Structure.quotient r z :=
    congrFun (Structure.divide r) z
  have h3 : Structure.quotient r z = y := Structure.weightZero (Structure.quotient r) z
  have h4 : e z = E₄ z ^ 3 := rfl
  change f z = x * g z + y * h z
  rw [h3, h4] at h2
  rw [h1, g_apply, h_apply]
  linear_combination discriminant z * h2

/-- A form is determined by its first two coefficients. -/
lemma two_coeffs (f : S₂₄) : f = a f 1 • g + (a f 2 - 696 * a f 1) • h := by
  obtain ⟨x, y, e⟩ := spans f
  obtain ⟨g1, g2, -, -⟩ := g_coeffs
  obtain ⟨h1, h2, -, -⟩ := h_coeffs
  have c1 : a f 1 = x := by rw [e, a_add, a_smul, a_smul, g1, h1]; ring
  have c2 : a f 2 = 696 * x + y := by rw [e, a_add, a_smul, a_smul, g2, h2]; ring
  rw [c1, c2, add_sub_cancel_left]; exact e

/-- The basis `g, h`. -/
lemma dimension : LinearIndependent ℂ ![g, h] ∧ Submodule.span ℂ (Set.range ![g, h]) = ⊤ := by
  obtain ⟨g1, g2, -, -⟩ := g_coeffs
  obtain ⟨h1, h2, -, -⟩ := h_coeffs
  constructor
  · rw [LinearIndependent.pair_iff]
    intro x y e
    have z (n : ℕ) : a (0 : S₂₄) n = 0 := by
      have := a_smul 0 (0 : S₂₄) n
      rwa [zero_smul, zero_mul] at this
    have c1 := z 1; have c2 := z 2
    rw [← e, a_add, a_smul, a_smul, g1, h1] at c1
    rw [← e, a_add, a_smul, a_smul, g2, h2] at c2
    have x0 : x = 0 := by linear_combination c1
    exact ⟨x0, by linear_combination c2 - 696 * x0⟩
  · refine top_unique fun f _ => ?_
    obtain ⟨x, y, rfl⟩ := spans f
    exact add_mem (Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩))
      (Submodule.smul_mem _ _ (Submodule.subset_span ⟨1, rfl⟩))

/-! The matrix of `T₂`. -/

lemma k24 : 1 ≤ 24 := by norm_num

/-- The operator `T₂` on `S₂₄`. -/
def T₂ (f : S₂₄) : S₂₄ := TS Nat.prime_two k24 f

lemma T₂_first (f : S₂₄) : a (T₂ f) 1 = a f 2 ∧ a (T₂ f) 2 = a f 4 + 2^23 * a f 1 := by
  unfold T₂
  constructor <;> rw [a_TS] <;> norm_num

lemma T₂_g : T₂ g = (696 : ℂ) • g + (20736000 : ℂ) • h := by
  obtain ⟨g1, g2, -, g4⟩ := g_coeffs
  rw [two_coeffs (T₂ g), (T₂_first g).1, (T₂_first g).2, g1, g2, g4]
  norm_num

lemma T₂_h : T₂ h = g + (384 : ℂ) • h := by
  obtain ⟨h1, h2, -, h4⟩ := h_coeffs
  rw [two_coeffs (T₂ h), (T₂_first h).1, (T₂_first h).2, h1, h2, h4]
  norm_num

/-- The eigenvector `g + (x - 696)h`. -/
def u (x : ℂ) : S₂₄ := g + (x - 696) • h

lemma u_coeffs (x : ℂ) : a (u x) 1 = 1 ∧ a (u x) 2 = x ∧ a (u x) 3 = 162252 - 48 * (x - 696) := by
  obtain ⟨g1, g2, g3, -⟩ := g_coeffs
  obtain ⟨h1, h2, h3, -⟩ := h_coeffs
  unfold u
  refine ⟨?_, ?_, ?_⟩ <;> rw [a_add, a_smul]
  · rw [g1, h1]; ring
  · rw [g2, h2]; ring
  · rw [g3, h3]; ring

/-- An eigenspace of `T₂` is spanned by `g + (x - 696)h`, and `x` is a zero of the polynomial. -/
lemma eigenspace {f : S₂₄} {x : ℂ} (e : T₂ f = x • f) :
    f = a f 1 • u x ∧ (f ≠ 0 → x^2 - 1080*x - 20468736 = 0) := by
  have c2 : a f 2 = x * a f 1 := by rw [← (T₂_first f).1, e, a_smul]
  have h1 : f = a f 1 • u x := by
    conv_lhs => rw [two_coeffs f, c2]
    unfold u
    rw [smul_add, smul_smul]
    congr 2; ring
  refine ⟨h1, fun hf => ?_⟩
  have a1 : a f 1 ≠ 0 := fun z => hf (by rw [h1, z, zero_smul])
  obtain ⟨-, -, -, g4⟩ := g_coeffs
  obtain ⟨-, -, -, h4⟩ := h_coeffs
  have c4 : a f 4 = a f 1 * (12831808 + (x - 696) * 1080) := by
    conv_lhs => rw [h1]
    rw [a_smul, u, a_add, a_smul, g4, h4]
  have c := (T₂_first f).2
  rw [e, a_smul, c2, c4] at c
  apply mul_left_cancel₀ a1
  linear_combination c

/-- The root of `144169` and the two eigenvalues. -/
def r : ℝ := √144169
def l : ℂ := 540 + 12 * (r : ℂ)
def l' : ℂ := 540 - 12 * (r : ℂ)

lemma r_sq : (r : ℂ)^2 = 144169 := by
  have : r^2 = 144169 := Real.sq_sqrt (by norm_num)
  exact_mod_cast this

lemma roots (x : ℂ) : x^2 - 1080*x - 20468736 = 0 ↔ x = l ∨ x = l' := by
  have : x^2 - 1080*x - 20468736 = (x - l) * (x - l') := by
    unfold l l'; linear_combination 144 * r_sq
  rw [this, mul_eq_zero, sub_eq_zero, sub_eq_zero]

lemma l_ne : l ≠ l' := by
  intro e
  have r0 : (r : ℂ) = 0 := by unfold l l' at e; linear_combination e / 24
  have := r_sq
  rw [r0] at this; norm_num at this

lemma T₂_u {x : ℂ} (hx : x^2 - 1080*x - 20468736 = 0) : T₂ (u x) = x • u x := by
  have e : T₂ (u x) = T₂ g + (x - 696) • T₂ h := by
    have h1 := (T k24 ⟨2, Nat.prime_two⟩).map_add g ((x - 696) • h)
    rw [(T k24 ⟨2, Nat.prime_two⟩).map_smul] at h1
    exact h1
  rw [e, T₂_g, T₂_h, two_coeffs (_ + _), two_coeffs (x • u x)]
  obtain ⟨g1, g2, -, -⟩ := g_coeffs
  obtain ⟨h1, h2, -, -⟩ := h_coeffs
  have c1 : a ((696 : ℂ) • g + (20736000 : ℂ) • h + (x - 696) • (g + (384 : ℂ) • h)) 1 =
      a (x • u x) 1 := by
    simp only [a_add, a_smul, (u_coeffs x).1, g1, h1]; ring
  have c2 : a ((696 : ℂ) • g + (20736000 : ℂ) • h + (x - 696) • (g + (384 : ℂ) • h)) 2 =
      a (x • u x) 2 := by
    simp only [a_add, a_smul, (u_coeffs x).2.1, g2, h2]; linear_combination -hx
  rw [c1, c2]

/-! The eigenforms. -/

/-- There are two normalised eigenforms, as `S₂₄` has dimension two; each is determined by its
eigenvalue for `T₂`. -/
lemma normal_iff (f : S₂₄) : Normal k24 f ↔ f = u l ∨ f = u l' := by
  have one (f : S₂₄) (hf : Normal k24 f) : f = u l ∨ f = u l' := by
    have e : T₂ f = a f 2 • f := normal_value k24 hf Nat.prime_two
    obtain ⟨h1, h2⟩ := eigenspace e
    rw [hf.2, one_smul] at h1
    rcases (roots _).mp (h2 hf.1.1) with c | c
    · left; rwa [c] at h1
    · right; rwa [c] at h1
  obtain ⟨b, -⟩ := (eigenforms 24 k24).2.2.1
  have fin2 : Module.finrank ℂ S₂₄ = 2 := by
    have := Module.finrank_eq_card_basis (Module.Basis.mk dimension.1 dimension.2.ge)
    simpa using this
  have card : Nat.card {f : S₂₄ // Normal k24 f} = 2 := by
    rw [← Module.finrank_eq_nat_card_basis b, fin2]
  refine ⟨one f, fun hf => ?_⟩
  by_contra n
  have sub : Subsingleton {f : S₂₄ // Normal k24 f} := by
    constructor
    rintro ⟨v, hv⟩ ⟨w, hw⟩
    apply Subtype.ext
    have nv : v ≠ f := fun e => n (e ▸ hv)
    have nw : w ≠ f := fun e => n (e ▸ hw)
    change v = w
    rcases hf with rfl | rfl
    · rw [(one v hv).resolve_left nv, (one w hw).resolve_left nw]
    · rw [(one v hv).resolve_right nv, (one w hw).resolve_right nw]
  have := Finite.card_le_one_iff_subsingleton.mpr sub
  omega

/-! What it shows. -/

/-- The coefficients of `g` and `h` are integers. -/
lemma integers : ∃ x y : ℕ → ℤ, (∀ n, a g n = x n) ∧ ∀ n, a h n = y n := by
  let D : PowerSeries ℤ := .mk fun n => (Delta.part (Finset.range n)).coeff n
  let e : PowerSeries ℤ := .mk fun n => if n = 0 then 1 else 240 * (σ 3 n : ℤ)
  have hD : qExpansion 1 discriminant = D.map (Int.castRingHom ℂ) := by
    ext n; rw [PowerSeries.coeff_map, PowerSeries.coeff_mk]; exact Delta.integral n
  have he : qExpansion 1 E₄ = e.map (Int.castRingHom ℂ) := by
    ext n; rw [PowerSeries.coeff_map, PowerSeries.coeff_mk]
    split_ifs with h0
    · rw [h0, four_zero]; simp
    · rw [four n h0]; simp
  refine ⟨fun n => (D * e^3).coeff n, fun n => (D * D).coeff n, fun n => ?_, fun n => ?_⟩
  · unfold a; rw [g_series, hD, he, ← map_pow, ← map_mul, PowerSeries.coeff_map]; rfl
  · unfold a; rw [h_series, hD, ← map_mul, PowerSeries.coeff_map]; rfl

lemma prime : Nat.Prime 144169 := by norm_num

lemma irrational (q : ℚ) : l ≠ q ∧ l' ≠ q := by
  have irr : Irrational r := by simpa [r] using prime.irrational_sqrt
  constructor <;> intro e
  · refine irr ⟨(q - 540)/12, ?_⟩
    have : ((((q - 540)/12 : ℚ) : ℝ) : ℂ) = (r : ℂ) := by
      push_cast; rw [← e]; unfold l; ring
    exact_mod_cast this
  · refine irr ⟨(540 - q)/12, ?_⟩
    have : ((((540 - q)/12 : ℚ) : ℝ) : ℂ) = (r : ℂ) := by
      push_cast; rw [← e]; unfold l'; ring
    exact_mod_cast this

lemma k12 : 1 ≤ 12 := by norm_num

/-- In weight 12 a cusp form is a multiple of `Δ`. -/
lemma twelve (f : CuspForm 𝒮ℒ ((12 : ℕ) : ℤ)) : ∃ c : ℂ, ∀ z, f z = c * discriminant z := by
  let q : ModularForm 𝒮ℒ 0 := ModularForm.mcast (by norm_num) (Structure.quotient f)
  refine ⟨(qExpansion 1 q).coeff 0, fun z => ?_⟩
  have h1 : f z = discriminant z * q z := congrFun (Structure.divide f) z
  rw [h1, Structure.weightZero q z, mul_comm]

/-- In weight 12 the only normalised eigenform is `Δ`. -/
lemma normal_twelve (f : CuspForm 𝒮ℒ ((12 : ℕ) : ℤ)) :
    Normal k12 f ↔ ∀ z, f z = discriminant z := by
  let d : CuspForm 𝒮ℒ ((12 : ℕ) : ℤ) := DD
  have d1 : a d 1 = 1 := delta_coeffs.2.1
  have mul (f : CuspForm 𝒮ℒ ((12 : ℕ) : ℤ)) : f = a f 1 • d := by
    obtain ⟨c, hc⟩ := twelve f
    have e : f = c • d := by ext z; exact hc z
    have : a f 1 = c := by rw [e, a_smul, d1, mul_one]
    rw [this]; exact e
  constructor
  · intro hf z
    have := mul f
    rw [hf.2, one_smul] at this
    rw [this]; rfl
  · intro hf
    have e : f = d := by ext z; exact hf z
    subst e
    refine ⟨⟨fun z => ?_, fun p hp => ⟨_, mul _⟩⟩, d1⟩
    have := a_smul 0 (0 : CuspForm 𝒮ℒ ((12 : ℕ) : ℤ)) 1
    rw [zero_smul, zero_mul, ← z, d1] at this
    exact one_ne_zero this

/-- nt.modforms.eg-weight-24. The basis with its coefficients, the matrix and the eigenvalues of
`T₂`, the two normalised eigenforms with their eigenvalues for `T₂` and `T₃`, and the remarks. -/
theorem weightTwentyFour :
    -- the basis
    ((∀ z, g z = discriminant z * E₄ z ^ 3) ∧ (∀ z, h z = discriminant z ^ 2) ∧
      LinearIndependent ℂ ![g, h] ∧ Submodule.span ℂ (Set.range ![g, h]) = ⊤ ∧
      (a g 0 = 0 ∧ a g 1 = 1 ∧ a g 2 = 696 ∧ a g 3 = 162252 ∧ a g 4 = 12831808) ∧
      (a h 0 = 0 ∧ a h 1 = 0 ∧ a h 2 = 1 ∧ a h 3 = -48 ∧ a h 4 = 1080)) ∧
    -- the matrix of `T₂`
    ((∀ f : S₂₄, f = a f 1 • g + (a f 2 - 696 * a f 1) • h) ∧
      (∀ f : S₂₄, a (T₂ f) 1 = a f 2 ∧ a (T₂ f) 2 = a f 4 + 2^23 * a f 1) ∧
      T₂ g = (696 : ℂ) • g + (20736000 : ℂ) • h ∧ T₂ h = g + (384 : ℂ) • h ∧
      (∀ x : ℂ, (∃ f, f ≠ 0 ∧ T₂ f = x • f) ↔ x^2 - 1080*x - 20468736 = 0) ∧
      ∀ x : ℂ, x^2 - 1080*x - 20468736 = 0 ↔ x = 540 + 12 * (√144169 : ℝ) ∨
        x = 540 - 12 * (√144169 : ℝ)) ∧
    -- the eigenforms
    (l = 540 + 12 * (√144169 : ℝ) ∧ l' = 540 - 12 * (√144169 : ℝ) ∧ u l ≠ u l' ∧
      (∀ x, u x = g + (x - 696) • h) ∧ (∀ x f, T₂ f = x • f → ∃ c : ℂ, f = c • u x) ∧
      (∀ f : S₂₄, Normal k24 f ↔ f = u l ∨ f = u l') ∧
      (T₂ (u l) = l • u l ∧ T₂ (u l') = l' • u l' ∧ a (u l) 2 = l ∧ a (u l') 2 = l') ∧
      a (u l) 3 = 169740 - 576 * (√144169 : ℝ) ∧
      TS Nat.prime_three k24 (u l) = (169740 - 576 * (√144169 : ℝ) : ℂ) • u l) ∧
    -- what it shows
    (Nat.Prime 144169 ∧ (∀ q : ℚ, a (u l) 2 ≠ q ∧ a (u l') 2 ≠ q) ∧
      (∃ x y : ℕ → ℤ, (∀ n, a g n = x n) ∧ ∀ n, a h n = y n) ∧
      (∃ x y : ℕ → ℤ, ∀ n, a (u l) n = x n + y n * (√144169 : ℝ) ∧
        a (u l') n = x n - y n * (√144169 : ℝ)) ∧
      (∀ f : CuspForm 𝒮ℒ ((12 : ℕ) : ℤ), Normal k12 f ↔ ∀ z, f z = discriminant z) ∧
      ∀ n, ∃ m : ℤ, (qExpansion 1 discriminant).coeff n = m) := by
  have nl := (normal_iff (u l)).mpr (Or.inl rfl)
  have three : a (u l) 3 = 169740 - 576 * (√144169 : ℝ) := by
    rw [(u_coeffs l).2.2]; unfold l r; ring
  have rl := (roots l).mpr (Or.inl rfl)
  have rl' := (roots l').mpr (Or.inr rfl)
  refine ⟨⟨g_apply, fun z => (h_apply z).trans (sq _).symm, dimension.1, dimension.2,
    ⟨a_zero g, g_coeffs⟩, a_zero h, h_coeffs⟩,
    ⟨two_coeffs, T₂_first, T₂_g, T₂_h, fun x => ⟨fun ⟨f, h0, e⟩ => (eigenspace e).2 h0, fun hx =>
      ⟨u x, fun z => ?_, T₂_u hx⟩⟩, roots⟩,
    ⟨rfl, rfl, fun e => l_ne ?_, fun _ => rfl, fun x f e => ⟨_, (eigenspace e).1⟩, normal_iff,
      ⟨T₂_u rl, T₂_u rl', (u_coeffs l).2.1, (u_coeffs l').2.1⟩, three, ?_⟩,
    prime, fun q => ?_, integers, ?_, normal_twelve, fun n => ⟨_, Delta.integral n⟩⟩
  · have := a_smul 0 (0 : S₂₄) 1
    rw [zero_smul, zero_mul, ← z, (u_coeffs x).1] at this
    exact one_ne_zero this
  · rw [← (u_coeffs l).2.1, e, (u_coeffs l').2.1]
  · rw [← three]; exact normal_value k24 nl Nat.prime_three
  · rw [(u_coeffs l).2.1, (u_coeffs l').2.1]; exact irrational q
  · obtain ⟨x, y, hx, hy⟩ := integers
    refine ⟨fun n => x n - 156 * y n, fun n => 12 * y n, fun n => ?_⟩
    unfold u
    rw [a_add, a_add, a_smul, a_smul, hx, hy]
    unfold l l' r
    push_cast
    constructor <;> ring

end Arche.Lessons.ModularForms.WeightTwentyFour
