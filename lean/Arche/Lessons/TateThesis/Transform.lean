import Arche.Lessons.TateThesis.Finite
import Arche.Lessons.TateThesis.Infinite

/-!
# The Fourier transform on the adeles

Steps 1 to 5 of the proof, on the finite places, stand in `Finite.lean`, and the classical theory
at the infinite places in `Infinite.lean`. This file has the definitions on the adele ring of
nt.tate.schwartz and Steps 6 and 7.
-/

open Set Filter Topology MeasureTheory IsDedekindDomain NumberField NumberField.mixedEmbedding
open SchwartzMap
open scoped Classical RestrictedProduct NumberField.AdeleRing nonZeroDivisors
open Arche.Lessons.Adeles.Shared Arche.Lessons.Adeles.Completions
open Arche.Lessons.Adeles.ClassNumber Arche.Lessons.TateThesis.Shared
open Arche.Lessons.TateThesis.Finite Arche.Lessons.TateThesis.Infinite
set_option linter.unusedSectionVars false
noncomputable section
namespace Arche.Lessons.TateThesis.Transform

variable {K : Type*} [Field K] [NumberField K]

/-! ### Definitions of nt.tate.schwartz on the adele ring -/

/-- The infinite adeles are the space `ℝ^{r₁} × ℂ^{r₂}`. -/
def inf : K∞ ≃+* mixedSpace K := InfiniteAdeleRing.ringEquiv_mixedSpace K

/-- The function `f_∞(x_∞) φ(x_f)`. -/
def tensor (g : 𝓢(mixedSpace K, ℂ)) (φ : 𝔸ᶠ[K] → ℂ) (x : 𝔸[K]) : ℂ := g (inf x.1) * φ x.2

/-- The space `𝒮(𝔸)`: the finite sums of functions `f_∞(x_∞) φ(x_f)`. -/
def S (K : Type*) [Field K] [NumberField K] : Submodule ℂ (𝔸[K] → ℂ) :=
  Submodule.span ℂ {f | ∃ g φ, IsLC φ ∧ f = tensor g φ}

/-- The character `ψ_K`. -/
def psiA (x : 𝔸[K]) : ℂ := chi (inf x.1) * psi x.2

/-- The adele with the given infinite and finite part. -/
def mk (u : mixedSpace K) (x : 𝔸ᶠ[K]) : 𝔸[K] := (inf.symm u, x)

/-- The integral over the adeles, for the product measure. -/
def adInt (f : 𝔸[K] → ℂ) : ℂ := finInt fun x => ∫ u, f (mk u x) ∂mu K

/-- The Fourier transform `f̂(y) = ∫ f(x) ψ_K(xy) dx`. -/
def hatA (f : 𝔸[K] → ℂ) (y : 𝔸[K]) : ℂ := adInt fun x => f x * psiA (x * y)

/-- The integral of `f` is defined: the integrals over `K∞` converge, and they form a locally
constant function with compact support of the finite adeles. -/
def Good (f : 𝔸[K] → ℂ) : Prop :=
  (∀ x, Integrable (fun u => f (mk u x)) (mu K)) ∧ IsLC fun x => ∫ u, f (mk u x) ∂mu K

/-! ### Locally constant functions with compact support -/

lemma common {φ ψ : 𝔸ᶠ[K] → ℂ} (h1 : IsLC φ) (h2 : IsLC ψ) : ∃ I J, LC φ I J ∧ LC ψ I J := by
  obtain ⟨I, J, h1⟩ := h1
  obtain ⟨I', J', h2⟩ := h2
  obtain ⟨L, l1, l2⟩ := exists_le_le I I'
  obtain ⟨M, m1, m2⟩ := exists_ge_ge J J'
  exact ⟨L, M, h1.mono l1 m1, h2.mono l2 m2⟩

lemma LC_add {φ ψ : 𝔸ᶠ[K] → ℂ} {I J : Frac K} (h1 : LC φ I J) (h2 : LC ψ I J) :
    LC (fun x => φ x + ψ x) I J :=
  ⟨h1.le, fun x hx => by rw [h1.zero x hx, h2.zero x hx, add_zero],
    fun x u hu => by rw [h1.const x u hu, h2.const x u hu]⟩

lemma IsLC_add {φ ψ : 𝔸ᶠ[K] → ℂ} (h1 : IsLC φ) (h2 : IsLC ψ) : IsLC fun x => φ x + ψ x := by
  obtain ⟨I, J, h1, h2⟩ := common h1 h2
  exact ⟨I, J, LC_add h1 h2⟩

lemma IsLC_smul {φ : 𝔸ᶠ[K] → ℂ} (h : IsLC φ) (c : ℂ) : IsLC fun x => c * φ x := by
  obtain ⟨I, J, h⟩ := h
  exact ⟨I, J, h.le, fun x hx => by rw [h.zero x hx, mul_zero],
    fun x u hu => by rw [h.const x u hu]⟩

lemma IsLC_zero : IsLC fun _ : 𝔸ᶠ[K] => (0 : ℂ) :=
  ⟨1, 1, le_rfl, fun _ _ => rfl, fun _ _ _ => rfl⟩

lemma finInt_add {φ ψ : 𝔸ᶠ[K] → ℂ} (h1 : IsLC φ) (h2 : IsLC ψ) :
    finInt (fun x => φ x + ψ x) = finInt φ + finInt ψ := by
  obtain ⟨I, J, h1, h2⟩ := common h1 h2
  rw [finInt_total h1, finInt_total h2, finInt_total (LC_add h1 h2), ← mul_add, total,
    finsum_add_distrib h1.finite_support h2.finite_support]
  rfl

lemma finInt_smul {φ : 𝔸ᶠ[K] → ℂ} (h : IsLC φ) (c : ℂ) :
    finInt (fun x => c * φ x) = c * finInt φ := by
  obtain ⟨I, J, h⟩ := h
  have h' : LC (fun x => c * φ x) I J := ⟨h.le, fun x hx => by rw [h.zero x hx, mul_zero],
    fun x u hu => by rw [h.const x u hu]⟩
  rw [finInt_total h, finInt_total h', total, total, ← mul_finsum, mul_left_comm]

lemma finInt_zero : finInt (fun _ : 𝔸ᶠ[K] => (0 : ℂ)) = 0 := by
  simpa using finInt_smul (IsLC_zero (K := K)) 0

/-- The function that is `1` on `c + Î` and `0` elsewhere. -/
def ind (c : 𝔸ᶠ[K]) (I : Frac K) (x : 𝔸ᶠ[K]) : ℂ := if x - c ∈ hat I then 1 else 0

lemma exists_larger (I : Frac K) (c : 𝔸ᶠ[K]) : ∃ J : Frac K,
    (I : FractionalIdeal (𝓞 K)⁰ K) ≤ J ∧ c ∈ hat J := by
  obtain ⟨A, hA⟩ := exists_mem_hat c
  obtain ⟨L, h1, h2⟩ := exists_ge_ge I A
  exact ⟨L, h1, hat_mono h2 hA⟩

lemma IsLC_ind (c : 𝔸ᶠ[K]) (I : Frac K) : IsLC (ind c I) := by
  obtain ⟨J, h1, h2⟩ := exists_larger I c
  refine ⟨I, J, h1, fun x hx => ite_eq_right fun h => hx ?_, fun x u hu => ?_⟩
  · simpa using add_mem (hat_mono h1 h) h2
  · have : x + u - c ∈ hat I ↔ x - c ∈ hat I := by
      rw [add_sub_right_comm]; exact (hat I).add_mem_cancel_right hu
    simp only [ind, this]

/-- Step 6. Every locally constant function with compact support is a combination of functions
that are `1` on one coset `c + Î` and `0` elsewhere. -/
lemma induction_LC {P : (𝔸ᶠ[K] → ℂ) → Prop} (h0 : P fun _ => 0)
    (h1 : ∀ c I, P (ind c I)) (h2 : ∀ φ ψ, IsLC φ → IsLC ψ → P φ → P ψ → P fun x => φ x + ψ x)
    (h3 : ∀ (a : ℂ) φ, IsLC φ → P φ → P fun x => a * φ x) {φ : 𝔸ᶠ[K] → ℂ} (hφ : IsLC φ) : P φ := by
  obtain ⟨I, J, h⟩ := hφ
  let s := (h.finite_support).toFinset
  have key (t : Finset (𝔸ᶠ[K] ⧸ hat I)) : IsLC (fun x => ∑ c ∈ t, φ c.out * ind c.out I x) ∧
      P fun x => ∑ c ∈ t, φ c.out * ind c.out I x := by
    induction t using Finset.induction_on with
    | empty => simpa using ⟨IsLC_zero, h0⟩
    | insert c t hc ih =>
      have e := IsLC_smul (IsLC_ind c.out I) (φ c.out)
      simp only [Finset.sum_insert hc]
      exact ⟨IsLC_add e ih.1, h2 _ _ e ih.1 (h3 _ _ (IsLC_ind _ _) (h1 _ _)) ih.2⟩
  convert (key s).2 with x
  have hx : ∀ c : 𝔸ᶠ[K] ⧸ hat I, x - c.out ∈ hat I ↔ c = (x : 𝔸ᶠ[K] ⧸ hat I) := fun c => by
    conv_rhs => rw [← QuotientAddGroup.out_eq' c]
    rw [QuotientAddGroup.eq, neg_add_eq_sub]
  simp only [ind, hx, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq']
  rw [h.out]
  split_ifs with h'
  · rfl
  · by_contra h''
    exact h' ((Set.Finite.mem_toFinset _).2 (by rw [Function.mem_support, h.out]; exact h''))

/-! ### Step 6. The transform at the finite places -/

/-- The transform `φ̂(y) = ∫ φ(x) ψ_f(xy) dx` at the finite places. -/
def hatF (φ : 𝔸ᶠ[K] → ℂ) (y : 𝔸ᶠ[K]) : ℂ := finInt fun x => φ x * psi (x * y)

/-- An ideal on which `x ↦ ψ_f(xy)` is trivial. -/
lemma exists_trivial (y : 𝔸ᶠ[K]) : ∃ L : Frac K, ∀ x ∈ hat L, psi (x * y) = 1 := by
  obtain ⟨M, hM⟩ := exists_mem_hat y
  refine ⟨M⁻¹, fun x hx => psi_one ?_⟩
  have := mul_mem_hat hx hM
  rwa [inv_mul_cancel] at this

/-- Step 6. For fixed `y` the function `x ↦ φ(x) ψ_f(xy)` is locally constant with compact
support. -/
lemma IsLC_mul_psi {φ : 𝔸ᶠ[K] → ℂ} (hφ : IsLC φ) (y : 𝔸ᶠ[K]) :
    IsLC fun x => φ x * psi (x * y) := by
  obtain ⟨I, J, h⟩ := hφ
  obtain ⟨M, hM⟩ := exists_trivial y
  obtain ⟨L, l1, l2⟩ := exists_le_le I M
  refine ⟨L, J, l1.trans h.le, fun x hx => by rw [h.zero x hx, zero_mul], fun x u hu => ?_⟩
  rw [h.const x u (hat_mono l1 hu), add_mul, psi_add, hM u (hat_mono l2 hu), mul_one]

lemma hatF_add {φ ψ : 𝔸ᶠ[K] → ℂ} (h1 : IsLC φ) (h2 : IsLC ψ) :
    hatF (fun x => φ x + ψ x) = fun y => hatF φ y + hatF ψ y := by
  funext y
  simp only [hatF, add_mul]
  exact finInt_add (IsLC_mul_psi h1 y) (IsLC_mul_psi h2 y)

lemma hatF_smul {φ : 𝔸ᶠ[K] → ℂ} (h : IsLC φ) (c : ℂ) :
    hatF (fun x => c * φ x) = fun y => c * hatF φ y := by
  funext y
  simp only [hatF, mul_assoc]
  exact finInt_smul (IsLC_mul_psi h y) c

/-- The integral of the function that is `1` on `Î`. -/
lemma finInt_one (I : Frac K) : finInt (ind 0 I) = ((√|(discr K : ℝ)| * N I)⁻¹ : ℝ) := by
  have h : LC (ind 0 I) I I := ⟨le_rfl, fun x hx => ite_eq_right (by rwa [sub_zero]),
    fun x u hu => by simp only [ind, sub_zero, (hat I).add_mem_cancel_right hu]⟩
  rw [finInt_total h, total, finsum_eq_single _ ((0 : 𝔸ᶠ[K]) : 𝔸ᶠ[K] ⧸ hat I), h.out]
  · simp [ind]
  · intro c hc
    refine ite_eq_right fun h' => hc ?_
    rw [sub_zero] at h'
    rw [← QuotientAddGroup.out_eq' c]
    exact QuotientAddGroup.eq.2 (by simpa using h')

/-- Step 6. If the homomorphism `x ↦ ψ_f(xy)` is not trivial on `Î`, the sum of its values over
a finite group of cosets is `0`. So the transform of the function that is `1` on `c + Î` is
`ψ_f(cy) / (√|d| N(I))` on the group of the dual ideal and `0` elsewhere. -/
theorem hatF_ind (c : 𝔸ᶠ[K]) (I : Frac K) (y : 𝔸ᶠ[K]) :
    hatF (ind c I) y = ((√|(discr K : ℝ)| * N I)⁻¹ : ℝ) * (psi (c * y) * ind 0 (dualFrac I) y) := by
  have h0 : IsLC fun x => ind 0 I x * psi (x * y) := IsLC_mul_psi (IsLC_ind 0 I) y
  have h1 : hatF (ind c I) y = psi (c * y) * finInt fun x => ind 0 I x * psi (x * y) := by
    rw [hatF, ← finInt_translate (IsLC_mul_psi (IsLC_ind c I) y) c, ← finInt_smul h0]
    congr 1
    funext x
    simp only [ind, add_sub_cancel_right, sub_zero]
    rw [add_mul, psi_add]; ring
  rw [h1]
  by_cases hy : y ∈ hat (dualFrac I)
  · have h2 : (fun x => ind 0 I x * psi (x * y)) = ind 0 I := by
      funext x
      by_cases hx : x ∈ hat I
      · rw [(annihilator I y).2 hy x hx, mul_one]
      · simp [ind, hx]
    rw [h2, finInt_one, show ind 0 (dualFrac I) y = 1 from ite_eq_left (by rwa [sub_zero])]
    ring
  · obtain ⟨a, ha, h2⟩ : ∃ a ∈ hat I, psi (a * y) ≠ 1 := by
      by_contra h; push Not at h; exact hy ((annihilator I y).1 h)
    have h3 := finInt_translate h0 a
    have h4 : (fun x => ind 0 I (x + a) * psi ((x + a) * y)) =
        fun x => psi (a * y) * (ind 0 I x * psi (x * y)) := by
      funext x
      simp only [ind, sub_zero, (hat I).add_mem_cancel_right ha]
      rw [add_mul, psi_add]; ring
    rw [h4, finInt_smul h0] at h3
    have h5 : finInt (fun x => ind 0 I x * psi (x * y)) = 0 := by
      have : (psi (a * y) - 1) * finInt (fun x => ind 0 I x * psi (x * y)) = 0 := by
        rw [sub_mul, h3, one_mul, sub_self]
      exact (mul_eq_zero.1 this).resolve_left (sub_ne_zero.2 h2)
    rw [h5, show ind 0 (dualFrac I) y = 0 from ite_eq_right (by rwa [sub_zero])]
    ring

lemma IsLC_psi_mul {φ : 𝔸ᶠ[K] → ℂ} (h : IsLC φ) (c : 𝔸ᶠ[K]) :
    IsLC fun y => psi (c * y) * φ y := by
  have := IsLC_mul_psi h c
  simpa only [mul_comm] using this

/-- The two factors cancel, since `N(I) N(I^∨) = 1 / |d|`. -/
lemma const_dual (I : Frac K) :
    (√|(discr K : ℝ)| * N I)⁻¹ * (√|(discr K : ℝ)| * N (dualFrac I))⁻¹ = 1 := by
  have h := N_dualFrac I
  have h1 := Real.mul_self_sqrt (abs_nonneg (discr K : ℝ))
  have h2 : |(discr K : ℝ)| ≠ 0 := abs_ne_zero.2 (Int.cast_ne_zero.2 (discr_ne_zero K))
  generalize √|(discr K : ℝ)| = r at *
  generalize N I = m at *
  generalize N (dualFrac I) = n at *
  rw [← mul_inv, mul_mul_mul_comm, h1, h, mul_inv_cancel₀ h2, inv_one]

/-- Step 6. The case of the function that is `1` on `c + Î`. -/
lemma hatF_hatF_ind (c : 𝔸ᶠ[K]) (I : Frac K) :
    IsLC (hatF (ind c I)) ∧ hatF (hatF (ind c I)) = fun x => ind c I (-x) := by
  have h : hatF (ind c I) = fun y => ((√|(discr K : ℝ)| * N I)⁻¹ : ℝ) *
      (psi (c * y) * ind 0 (dualFrac I) y) := funext (hatF_ind c I)
  have h' := IsLC_psi_mul (IsLC_ind 0 (dualFrac I)) c
  refine ⟨h ▸ IsLC_smul h' _, funext fun x => ?_⟩
  have h2 : hatF (fun y => psi (c * y) * ind 0 (dualFrac I) y) x =
      hatF (ind 0 (dualFrac I)) (c + x) := by
    refine congrArg finInt (funext fun y => ?_)
    have e : y * (c + x) = c * y + y * x := by rw [mul_add, mul_comm y c]
    rw [e, psi_add, ← mul_assoc]
    exact congrArg (· * psi (y * x)) (mul_comm _ _)
  have h4 : c + x - 0 ∈ hat I ↔ -x - c ∈ hat I := by
    rw [← neg_mem_iff, sub_zero, neg_add']; rw [neg_sub_comm]
  have h5 : hatF (ind 0 (dualFrac I)) (c + x) =
      ((√|(discr K : ℝ)| * N (dualFrac I))⁻¹ : ℝ) * ind c I (-x) := by
    rw [hatF_ind, dualFrac_dualFrac, zero_mul, psi_one (zero_mem _), one_mul]
    simp only [ind, h4]
  rw [h, hatF_smul h']
  beta_reduce
  rw [h2, h5, ← mul_assoc, ← Complex.ofReal_mul, const_dual, Complex.ofReal_one, one_mul]

/-- Step 6. The transform at the finite places, and the transform applied twice. -/
theorem hatF_hatF {φ : 𝔸ᶠ[K] → ℂ} (hφ : IsLC φ) :
    IsLC (hatF φ) ∧ hatF (hatF φ) = fun x => φ (-x) := by
  refine induction_LC (P := fun φ => IsLC (hatF φ) ∧ hatF (hatF φ) = fun x => φ (-x))
    ?_ ?_ ?_ ?_ hφ
  · have : hatF (fun _ : 𝔸ᶠ[K] => (0 : ℂ)) = fun _ => 0 := by
      funext y; simp only [hatF, zero_mul]; exact finInt_zero
    rw [this]; exact ⟨IsLC_zero, this⟩
  · exact hatF_hatF_ind
  · intro φ ψ h1 h2 ⟨a1, b1⟩ ⟨a2, b2⟩
    rw [hatF_add h1 h2, hatF_add a1 a2, b1, b2]
    exact ⟨IsLC_add a1 a2, rfl⟩
  · intro a φ h ⟨a1, b1⟩
    rw [hatF_smul h, hatF_smul a1, b1]
    exact ⟨IsLC_smul a1 a, rfl⟩

/-! ### Step 6. The transform on the adele ring -/

lemma mk_eta (x : 𝔸[K]) : mk (inf x.1) x.2 = x := Prod.ext (inf.symm_apply_apply _) rfl

lemma inf_mk (u : mixedSpace K) (x : 𝔸ᶠ[K]) (y : 𝔸[K]) :
    inf (mk u x * y).1 = u * inf y.1 := by
  change inf (inf.symm u * y.1) = _
  rw [map_mul, inf.apply_symm_apply]

lemma inf_mk' (u : mixedSpace K) (x : 𝔸ᶠ[K]) : inf (mk u x).1 = u := inf.apply_symm_apply u

lemma tensor_mk (g : 𝓢(mixedSpace K, ℂ)) (φ : 𝔸ᶠ[K] → ℂ) (u : mixedSpace K) (x : 𝔸ᶠ[K]) :
    tensor g φ (mk u x) = g u * φ x := by rw [tensor, inf_mk']; rfl

lemma tensor_psi (g : 𝓢(mixedSpace K, ℂ)) (φ : 𝔸ᶠ[K] → ℂ) (y : 𝔸[K]) (u : mixedSpace K)
    (x : 𝔸ᶠ[K]) : tensor g φ (mk u x) * psiA (mk u x * y) =
      (g u * chi (u * inf y.1)) * (φ x * psi (x * y.2)) := by
  rw [tensor_mk, psiA, inf_mk]
  change _ * (_ * psi (x * y.2)) = _
  ring

lemma integrable_chi (g : 𝓢(mixedSpace K, ℂ)) (w : mixedSpace K) :
    Integrable (fun u => g u * chi (u * w)) (mu K) := by
  refine (g.integrable (μ := mu K)).norm.mono' ?_ (Eventually.of_forall fun u => ?_)
  · exact (g.continuous.mul (continuous_chi.comp
      (continuous_id.mul continuous_const))).aestronglyMeasurable
  · rw [norm_mul, norm_chi, mul_one]

/-- Step 6. For `f = f_∞ φ` the integral of `f(x) ψ_K(xy)` is defined, and the transform is the
product of the two transforms. -/
theorem hatA_tensor (g : 𝓢(mixedSpace K, ℂ)) {φ : 𝔸ᶠ[K] → ℂ} (h : IsLC φ) (y : 𝔸[K]) :
    Good (fun x => tensor g φ x * psiA (x * y)) ∧
      hatA (tensor g φ) y = tensor (F g) (hatF φ) y := by
  have h1 (x : 𝔸ᶠ[K]) : ∫ u, tensor g φ (mk u x) * psiA (mk u x * y) ∂mu K =
      F g (inf y.1) * (φ x * psi (x * y.2)) := by
    simp only [tensor_psi]
    rw [integral_mul_const, ← F_apply]
  have h2 := IsLC_mul_psi h y.2
  refine ⟨⟨fun x => ?_, ?_⟩, ?_⟩
  · simp only [tensor_psi]
    exact (integrable_chi g _).mul_const _
  · simp only [h1]; exact IsLC_smul h2 _
  · rw [hatA, adInt]
    simp only [h1]
    exact finInt_smul h2 _

lemma Good.add {f g : 𝔸[K] → ℂ} (hf : Good f) (hg : Good g) :
    Good (fun x => f x + g x) ∧ adInt (fun x => f x + g x) = adInt f + adInt g := by
  have h (x) : ∫ u, (f (mk u x) + g (mk u x)) ∂mu K =
      ∫ u, f (mk u x) ∂mu K + ∫ u, g (mk u x) ∂mu K := integral_add (hf.1 x) (hg.1 x)
  refine ⟨⟨fun x => (hf.1 x).add (hg.1 x), ?_⟩, ?_⟩
  · simp only [h]; exact IsLC_add hf.2 hg.2
  · simp only [adInt, h]; exact finInt_add hf.2 hg.2

lemma Good.smul {f : 𝔸[K] → ℂ} (hf : Good f) (c : ℂ) :
    Good (fun x => c * f x) ∧ adInt (fun x => c * f x) = c * adInt f := by
  have h (x) : ∫ u, c * f (mk u x) ∂mu K = c * ∫ u, f (mk u x) ∂mu K := integral_const_mul _ _
  refine ⟨⟨fun x => (hf.1 x).const_mul c, ?_⟩, ?_⟩
  · simp only [h]; exact IsLC_smul hf.2 _
  · simp only [adInt, h]; exact finInt_smul hf.2 _

lemma tensor_mem {g : 𝓢(mixedSpace K, ℂ)} {φ : 𝔸ᶠ[K] → ℂ} (h : IsLC φ) : tensor g φ ∈ S K :=
  Submodule.subset_span ⟨g, φ, h, rfl⟩

lemma good_zero : Good fun _ : 𝔸[K] => (0 : ℂ) :=
  ⟨fun _ => integrable_zero _ _ _, by simpa using IsLC_zero⟩

/-- For a Schwartz function the integral that defines the transform exists. -/
theorem good_mul_psiA {f : 𝔸[K] → ℂ} (hf : f ∈ S K) (y : 𝔸[K]) :
    Good fun x => f x * psiA (x * y) := by
  induction hf using Submodule.span_induction with
  | mem f hf => obtain ⟨g, φ, h, rfl⟩ := hf; exact (hatA_tensor g h y).1
  | zero => simpa using good_zero
  | add f g _ _ h1 h2 => simpa only [Pi.add_apply, add_mul] using (h1.add h2).1
  | smul c f _ h1 => simpa only [Pi.smul_apply, smul_eq_mul, mul_assoc] using (h1.smul c).1

lemma hatA_add {f g : 𝔸[K] → ℂ} (hf : f ∈ S K) (hg : g ∈ S K) : hatA (f + g) = hatA f + hatA g := by
  funext y
  have := ((good_mul_psiA hf y).add (good_mul_psiA hg y)).2
  simpa only [hatA, Pi.add_apply, add_mul] using this

lemma hatA_smul {f : 𝔸[K] → ℂ} (hf : f ∈ S K) (c : ℂ) : hatA (c • f) = c • hatA f := by
  funext y
  have := ((good_mul_psiA hf y).smul c).2
  simpa only [hatA, Pi.smul_apply, smul_eq_mul, mul_assoc] using this

/-- Step 6. Part (c). -/
theorem hatA_mem {f : 𝔸[K] → ℂ} (hf : f ∈ S K) :
    hatA f ∈ S K ∧ hatA (hatA f) = fun x => f (-x) := by
  induction hf using Submodule.span_induction with
  | mem f hf =>
    obtain ⟨g, φ, h, rfl⟩ := hf
    obtain ⟨h1, h2⟩ := hatF_hatF h
    have e : hatA (tensor g φ) = tensor (F g) (hatF φ) := funext fun y => (hatA_tensor g h y).2
    refine ⟨e ▸ tensor_mem h1, funext fun x => ?_⟩
    rw [e, (hatA_tensor (F g) h1 x).2, h2, tensor, tensor, F_F, ← map_neg]
    rfl
  | zero =>
    have e : hatA (0 : 𝔸[K] → ℂ) = 0 := by
      simpa using hatA_smul (Submodule.zero_mem (S K)) 0
    rw [e, e]; exact ⟨zero_mem _, rfl⟩
  | add f g hf hg h1 h2 =>
    rw [hatA_add hf hg, hatA_add h1.1 h2.1, h1.2, h2.2]
    exact ⟨add_mem h1.1 h2.1, rfl⟩
  | smul c f hf h1 =>
    rw [hatA_smul hf, hatA_smul h1.1, h1.2]
    exact ⟨Submodule.smul_mem _ _ h1.1, rfl⟩

/-! ### Step 7. Stretching -/

/-- The infinite part of an idele. -/
def infU (a : 𝔸[K]ˣ) : (mixedSpace K)ˣ where
  val := inf a.1.1
  inv := inf a⁻¹.1.1
  val_inv := by rw [← map_mul, ← map_one inf]; exact congrArg (fun x : 𝔸[K] => inf x.1) a.mul_inv
  inv_val := by rw [← map_mul, ← map_one inf]; exact congrArg (fun x : 𝔸[K] => inf x.1) a.inv_mul

lemma normAtPlace_inf (v : InfinitePlace K) (x : K∞) : normAtPlace v (inf x) = ‖x v‖ := by
  by_cases h : v.IsReal
  · rw [normAtPlace_apply_of_isReal h]
    exact (InfinitePlace.Completion.isometry_extensionEmbeddingOfIsReal h).norm_map_of_map_zero
      (map_zero _) _
  · rw [normAtPlace_apply_of_isComplex (InfinitePlace.not_isReal_iff_isComplex.1 h)]
    exact (InfinitePlace.Completion.isometry_extensionEmbedding v).norm_map_of_map_zero
      (map_zero _) _

/-- The absolute value of an idele is the product of the parts at the infinite and at the finite
places. -/
lemma ideleAbs_eq (a : 𝔸[K]ˣ) : ideleAbs a = mixedEmbedding.norm (infU a).1 * absFin a := by
  rw [ideleAbs_apply, mixedEmbedding.norm_apply]
  congr 1
  exact Finset.prod_congr rfl fun v _ => by rw [absInf, infU, normAtPlace_inf]

/-- Step 7. `∫ f(ax) dx = |a|⁻¹ ∫ f(x) dx`. -/
theorem adInt_dilate {f : 𝔸[K] → ℂ} (hf : Good f) (a : 𝔸[K]ˣ) :
    adInt (fun x => f (a.1 * x)) = ((ideleAbs a)⁻¹ : ℝ) * adInt f := by
  have h1 (u) (x : 𝔸ᶠ[K]) : a.1 * mk u x = mk ((infU a).1 * u) (a.1.2 * x) := by
    refine Prod.ext ?_ rfl
    apply inf.injective
    rw [inf_mk']
    change inf (a.1.1 * inf.symm u) = inf a.1.1 * u
    rw [map_mul, inf.apply_symm_apply]
  have h2 (x : 𝔸ᶠ[K]) : ∫ u, f (a.1 * mk u x) ∂mu K =
      ((mixedEmbedding.norm (infU a).1)⁻¹ : ℝ) * ∫ u, f (mk u (a.1.2 * x)) ∂mu K := by
    simp only [h1]
    exact integral_mulE (infU a) fun u => f (mk u (a.1.2 * x))
  obtain ⟨h3, h4⟩ := finInt_dilate hf.2 a
  simp only [adInt, h2]
  rw [finInt_smul h3, h4, ← mul_assoc, ← Complex.ofReal_mul, ideleAbs_eq, mul_inv]

/-- Step 7. Part (d). -/
theorem dilate {f : 𝔸[K] → ℂ} (hf : f ∈ S K) (a : 𝔸[K]ˣ) :
    (fun x => f (a.1 * x)) ∈ S K ∧
      ∀ y, hatA (fun x => f (a.1 * x)) y = ((ideleAbs a)⁻¹ : ℝ) * hatA f (a⁻¹.1 * y) := by
  constructor
  · induction hf using Submodule.span_induction with
    | mem f hf =>
      obtain ⟨g, φ, h, rfl⟩ := hf
      have e : (fun x => tensor g φ (a.1 * x)) =
          tensor (compCLMOfContinuousLinearEquiv ℂ (mulE (infU a)) g) (fun x => φ (a.1.2 * x)) := by
        funext x
        change g (inf (a.1.1 * x.1)) * _ = g (inf a.1.1 * inf x.1) * _
        rw [map_mul]; rfl
      rw [e]; exact tensor_mem (finInt_dilate h a).1
    | zero => exact zero_mem _
    | add f g _ _ h1 h2 => exact add_mem h1 h2
    | smul c f _ h1 => exact Submodule.smul_mem _ c h1
  · intro y
    rw [hatA, hatA, ← adInt_dilate (good_mul_psiA hf _) a]
    refine congrArg adInt (funext fun x => ?_)
    have e : a.1 * x * (a⁻¹.1 * y) = x * y := by
      rw [mul_mul_mul_comm, a.mul_inv, one_mul]
    rw [e]

/-! ### Part (a) on the adele ring -/

lemma continuous_inf' : Continuous (inf (K := K)) := by
  refine (continuous_pi fun v => ?_).prodMk (continuous_pi fun v => ?_)
  · exact (InfinitePlace.Completion.isometry_extensionEmbeddingOfIsReal v.2).continuous.comp
      (continuous_apply v.1)
  · exact (InfinitePlace.Completion.isometry_extensionEmbedding v.1).continuous.comp
      (continuous_apply v.1)


/-- A function that is constant on the cosets of an open subgroup is continuous. -/
lemma continuous_of_cosets {G : Type*} [AddGroup G] [TopologicalSpace G] [IsTopologicalAddGroup G]
    (H : AddSubgroup G) (hH : IsOpen (H : Set G)) (f : G → ℂ)
    (h : ∀ x, ∀ u ∈ H, f (u + x) = f x) : Continuous f := by
  refine continuous_iff_continuousAt.2 fun x => ?_
  have h1 : IsOpen ((fun y => y - x) ⁻¹' (H : Set G)) := hH.preimage (continuous_sub_right x)
  refine (continuousAt_const (y := f x)).congr ?_
  filter_upwards [h1.mem_nhds (by simp)] with y hy
  have := h x _ hy
  rw [sub_add_cancel] at this
  exact this.symm

/-- Step 2. The character `ψ_f` is `1` on an open subgroup, so it is continuous. -/
lemma continuous_psi : Continuous (psi (K := K)) :=
  continuous_of_cosets (hat 1) (isOpen_hat 1) psi fun x u hu => by
    rw [psi_add, psi_one hu, one_mul]

lemma psiA_principal (x : K) : psiA (algebraMap K 𝔸[K] x) = 1 := by
  have h1 : inf (algebraMap K 𝔸[K] x).1 = mixedEmbedding K x :=
    (InfiniteAdeleRing.mixedEmbedding_eq_algebraMap_comp K).symm
  have h2 : (algebraMap K 𝔸[K] x).2 = fin x := rfl
  rw [psiA, h1, h2, psi_fin, chi, T_mixedEmbedding, e, ← Complex.exp_add, ← Complex.exp_zero]
  congr 1
  push_cast; ring

/-- nt.tate.transform.proof. (a) `ψ_f` does not depend on the choice of `y`, and `ψ_K` is a
continuous homomorphism to the circle that is trivial on `K`. (b) The dual of a fractional ideal
is a fractional ideal with the norm `1 / (|d| N(I))`, the dual of the dual is the ideal, and the
annihilator of `Î` is the group of the dual ideal. (c) The transform is defined, it maps `𝒮(𝔸)` to
itself, and applied twice it is `x ↦ f(-x)`. (d) The effect of an idele. -/
theorem transform (K : Type*) [Field K] [NumberField K] :
    ((∀ x : 𝔸ᶠ[K], (∃ y : K, x - fin y ∈ hat 1) ∧ ∀ y : K, x - fin y ∈ hat 1 →
        psi x = Complex.exp (2 * Real.pi * Complex.I * (Algebra.trace ℚ K y : ℚ))) ∧
      Continuous (psiA (K := K)) ∧ (∀ x y : 𝔸[K], psiA (x + y) = psiA x * psiA y) ∧
      (∀ x : 𝔸[K], ‖psiA x‖ = 1) ∧ ∀ x : K, psiA (algebraMap K 𝔸[K] x) = 1) ∧
    (∀ I : Frac K, ∃ J : Frac K, ((J : FractionalIdeal (𝓞 K)⁰ K) : Set K) = dual I ∧
      ((I : FractionalIdeal (𝓞 K)⁰ K) : Set K) = dual J ∧ N I * N J = |(discr K : ℝ)|⁻¹ ∧
      ∀ y : 𝔸ᶠ[K], (∀ x ∈ hat I, psi (x * y) = 1) ↔ y ∈ hat J) ∧
    (∀ f ∈ S K, (∀ y, Good fun x => f x * psiA (x * y)) ∧ hatA f ∈ S K ∧
      ∀ x, hatA (hatA f) x = f (-x)) ∧
    ∀ f ∈ S K, ∀ a : 𝔸[K]ˣ, (fun x => f (a.1 * x)) ∈ S K ∧
      ∀ y, hatA (fun x => f (a.1 * x)) y = ((ideleAbs a)⁻¹ : ℝ) * hatA f (a⁻¹.1 * y) := by
  refine ⟨⟨fun x => ⟨exists_fin_sub_mem x, fun y h => psi_eq h⟩, ?_, fun x y => ?_, fun x => ?_,
    psiA_principal⟩, fun I => ⟨dualFrac I, Set.ext (mem_dualFrac I), ?_, N_dualFrac I,
    annihilator I⟩, fun f hf => ⟨good_mul_psiA hf, (hatA_mem hf).1, congrFun (hatA_mem hf).2⟩,
    fun f hf a => dilate hf a⟩
  · exact (continuous_chi.comp (continuous_inf'.comp continuous_fst)).mul
      (continuous_psi.comp continuous_snd)
  · change chi (inf (x.1 + y.1)) * psi (x.2 + y.2) = _
    rw [map_add, chi_add, psi_add, psiA, psiA]; ring
  · rw [psiA, norm_mul, norm_chi, norm_psi, one_mul]
  · conv_lhs => rw [← dualFrac_dualFrac I]
    exact Set.ext (mem_dualFrac _)

end Arche.Lessons.TateThesis.Transform
