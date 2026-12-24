import Arche.Lessons.Adeles.Adeles
import Arche.Lessons.Adeles.ClassNumber
import Mathlib.NumberTheory.NumberField.Discriminant.Different

/-!
# The finite places: ideals, cosets and the integral

The finite adeles are Mathlib's `𝔸ᶠ[K]`. A fractional ideal `I ≠ 0` gives the open group `hat I`
of the finite adeles with `|x_P|_P ≤ N(P) ^ (-k_P)`. The integral of a locally constant function
with compact support is the finite sum over the cosets of such a group, as in nt.tate.schwartz.
-/

open Set Filter Topology IsDedekindDomain NumberField
open scoped RestrictedProduct NumberField.AdeleRing nonZeroDivisors
open Arche.Lessons.Adeles.Shared Arche.Lessons.Adeles.Completions
open Arche.Lessons.Adeles.ClassNumber
noncomputable section
namespace Arche.Lessons.TateThesis.Shared

variable {K : Type*} [Field K] [NumberField K]

/-- The norm of a fractional ideal. -/
def N (I : Frac K) : ℝ := ((FractionalIdeal.absNorm (I : FractionalIdeal (𝓞 K)⁰ K) : ℚ) : ℝ)

/-- The exponent of a prime ideal in a fractional ideal. -/
abbrev ord (v : FinPlace K) (I : Frac K) : ℤ :=
  FractionalIdeal.count K v (I : FractionalIdeal (𝓞 K)⁰ K)

lemma N_mul (I J : Frac K) : N (I * J) = N I * N J := by simp [N]

lemma N_one : N (1 : Frac K) = 1 := by simp [N]

lemma N_pos (I : Frac K) : 0 < N I := by
  refine lt_of_le_of_ne (Rat.cast_nonneg.2 (FractionalIdeal.absNorm_nonneg _)) fun h => ?_
  have : N I * N I⁻¹ = 1 := by rw [← N_mul, mul_inv_cancel, N_one]
  rw [← h, zero_mul] at this
  exact zero_ne_one this

lemma N_inv (I : Frac K) : N I⁻¹ = (N I)⁻¹ :=
  eq_inv_of_mul_eq_one_left (by rw [← N_mul, inv_mul_cancel, N_one])

lemma ord_mul (v : FinPlace K) (I J : Frac K) : ord v (I * J) = ord v I + ord v J := by
  rw [ord, Units.val_mul, FractionalIdeal.count_mul K v I.ne_zero J.ne_zero]

lemma ord_one (v : FinPlace K) : ord v (1 : Frac K) = 0 := by
  rw [ord, Units.val_one, FractionalIdeal.count_one]

lemma ord_inv (v : FinPlace K) (I : Frac K) : ord v I⁻¹ = -ord v I := by
  have := ord_mul v I⁻¹ I
  rw [inv_mul_cancel, ord_one] at this
  omega

lemma ord_ideal (v : FinPlace K) (a : 𝔸[K]ˣ) : ord v (ideal a) = expo a v := by
  have h : ((ideal a : Frac K) : FractionalIdeal (𝓞 K)⁰ K) =
      ∏ᶠ v : FinPlace K, (v.asIdeal : FractionalIdeal (𝓞 K)⁰ K) ^ expo a v := by
    rw [ideal_apply]
    refine ((Units.coeHom _).map_finprod (finite_expo a)).trans (finprod_congr fun w => ?_)
    simp [prime]
  rw [ord, h, FractionalIdeal.count_finprod]
  have : {v : FinPlace K | ¬ ‖a.1.2 v‖ = 1}.Finite := idele_norm_eq_one a
  exact this.subset fun v hv h => hv (expo_zero h)

/-- Inclusion of fractional ideals in terms of exponents. -/
lemma le_iff_ord {I J : Frac K} : (I : FractionalIdeal (𝓞 K)⁰ K) ≤ J ↔ ∀ v, ord v J ≤ ord v I := by
  refine ⟨fun h v => FractionalIdeal.count_mono K v I.ne_zero h, fun h => ?_⟩
  have key : ((I * J⁻¹ : Frac K) : FractionalIdeal (𝓞 K)⁰ K) ≤ 1 := by
    rw [← factor (I * J⁻¹)]
    refine finprod_induction (fun L : Frac K => (L : FractionalIdeal (𝓞 K)⁰ K) ≤ 1) le_rfl
      (fun a b ha hb => ?_) fun v => ?_
    · rw [Units.val_mul]
      calc (a : FractionalIdeal (𝓞 K)⁰ K) * b ≤ 1 * 1 := mul_le_mul' ha hb
        _ = 1 := one_mul 1
    · have h0 : 0 ≤ ord v (I * J⁻¹) := by rw [ord_mul, ord_inv]; linarith [h v]
      obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le h0
      change ((prime v ^ ord v (I * J⁻¹) : Frac K) : FractionalIdeal (𝓞 K)⁰ K) ≤ 1
      rw [hn, zpow_natCast, Units.val_pow_eq_pow_val]
      exact pow_le_one FractionalIdeal.coeIdeal_le_one n
  calc (I : FractionalIdeal (𝓞 K)⁰ K) = ((I * J⁻¹ : Frac K) : FractionalIdeal (𝓞 K)⁰ K) * J := by
        rw [← Units.val_mul, inv_mul_cancel_right]
    _ ≤ 1 * J := mul_le_mul' key le_rfl
    _ = J := one_mul _

/-- The group `Î` of the finite adeles with `|x_P|_P ≤ N(P) ^ (-k_P)` for all `P`. -/
def hat (I : Frac K) : AddSubgroup 𝔸ᶠ[K] where
  carrier := {x | ∀ v, ‖x v‖ ≤ q v ^ (-ord v I)}
  zero_mem' v := by
    change ‖(0 : v.adicCompletion K)‖ ≤ _
    rw [norm_zero]
    exact zpow_nonneg (zero_le_one.trans (one_lt_q v).le) _
  add_mem' {x y} hx hy v := (norm_add_le_max' v (x v) (y v)).trans (max_le (hx v) (hy v))
  neg_mem' {x} hx v := by
    change ‖-(x v)‖ ≤ _
    rw [norm_neg]; exact hx v

lemma mem_hat {I : Frac K} {x : 𝔸ᶠ[K]} : x ∈ hat I ↔ ∀ v, ‖x v‖ ≤ q v ^ (-ord v I) := Iff.rfl

lemma mem_hat_one {x : 𝔸ᶠ[K]} : x ∈ hat (1 : Frac K) ↔ ∀ v, ‖x v‖ ≤ 1 := by
  simp [mem_hat, ord_one]

lemma hat_mono {I J : Frac K} (h : (I : FractionalIdeal (𝓞 K)⁰ K) ≤ J) : hat I ≤ hat J :=
  fun _ hx v => (hx v).trans
    (zpow_le_zpow_right₀ (one_lt_q v).le (neg_le_neg (le_iff_ord.1 h v)))

lemma mul_mem_hat {I J : Frac K} {x y : 𝔸ᶠ[K]} (hx : x ∈ hat I) (hy : y ∈ hat J) :
    x * y ∈ hat (I * J) := fun v => by
  change ‖x v * y v‖ ≤ _
  rw [norm_mul, ord_mul, neg_add, zpow_add₀ (zero_lt_one.trans (one_lt_q v)).ne']
  exact mul_le_mul (hx v) (hy v) (norm_nonneg _) (zpow_nonneg (zero_lt_one.trans (one_lt_q v)).le _)

/-- An idele `b` generates the group of its ideal: `b Ô = Î`. -/
lemma mem_hat_ideal (b : 𝔸[K]ˣ) (x : 𝔸ᶠ[K]) : x ∈ hat (ideal b) ↔ ∀ v, ‖x v‖ ≤ ‖b.1.2 v‖ :=
  forall_congr' fun v => by rw [ord_ideal, norm_expo b v]

/-- A number of the field as a finite adele. -/
abbrev fin (x : K) : 𝔸ᶠ[K] := algebraMap K 𝔸ᶠ[K] x

lemma fin_apply (x : K) (v : FinPlace K) : fin x v = (x : v.adicCompletion K) := rfl

lemma span_unit (x : Kˣ) : ((ideal (principal x) : Frac K) : FractionalIdeal (𝓞 K)⁰ K) =
    FractionalIdeal.spanSingleton (𝓞 K)⁰ (x : K) := by
  rw [ideal_principal, coe_toPrincipalIdeal]

/-- `Î ∩ K = I`. -/
lemma fin_mem_hat {I : Frac K} {x : K} : fin x ∈ hat I ↔ x ∈ (I : FractionalIdeal (𝓞 K)⁰ K) := by
  by_cases h : x = 0
  · subst h
    exact ⟨fun _ => (I : FractionalIdeal (𝓞 K)⁰ K).zero_mem, fun _ => by rw [fin, map_zero]; exact zero_mem _⟩
  rw [← FractionalIdeal.spanSingleton_le_iff_mem, ← Units.val_mk0 h, ← span_unit, le_iff_ord,
    mem_hat]
  refine forall_congr' fun v => ?_
  have h1 : ‖fin (((Units.mk0 x h : Kˣ)) : K) v‖ = q v ^ (-ord v (ideal (principal (Units.mk0 x h)))) := by
    rw [ord_ideal]; exact norm_expo (principal (Units.mk0 x h)) v
  rw [h1, zpow_le_zpow_iff_right₀ (one_lt_q v), neg_le_neg_iff]

/-- The part of the finite places in the third step of nt.adeles.adeles.proof. -/
lemma exists_fin_sub_mem (x : 𝔸ᶠ[K]) : ∃ y : K, x - fin y ∈ hat (1 : Frac K) := by
  obtain ⟨y, hy⟩ := Arche.Lessons.Adeles.Adeles.denominators ((0, x) : 𝔸[K])
  exact ⟨y, mem_hat_one.2 hy⟩

/-- The fractional ideal `m 𝒪` of a number `m ≠ 0`. -/
def principalFrac (x : Kˣ) : Frac K := ideal (principal x)

lemma mem_hat_principal (x : Kˣ) (y : 𝔸ᶠ[K]) :
    fin (x : K) * y ∈ hat (principalFrac x) ↔ y ∈ hat (1 : Frac K) := by
  rw [principalFrac, mem_hat_ideal, mem_hat_one]
  refine forall_congr' fun v => ?_
  have h1 : ‖(fin (x : K) * y) v‖ = ‖(principal x : 𝔸[K]ˣ).1.2 v‖ * ‖y v‖ := norm_mul _ _
  have h2 : 0 < ‖(principal x : 𝔸[K]ˣ).1.2 v‖ := norm_pos_iff.2 (idele_ne_fin _ v)
  rw [h1, mul_le_iff_le_one_right h2]

omit [NumberField K] in
lemma int_mul_mem (I : Frac K) (a : 𝓞 K) {x : K} (hx : x ∈ (I : FractionalIdeal (𝓞 K)⁰ K)) :
    algebraMap (𝓞 K) K a * x ∈ (I : FractionalIdeal (𝓞 K)⁰ K) := by
  rw [← Algebra.smul_def]
  exact (I : FractionalIdeal (𝓞 K)⁰ K).1.smul_mem a hx

/-- A fractional ideal contains the multiples of a positive integer. -/
lemma exists_nat_le (I : Frac K) : ∃ m : ℕ, ∃ hm : (m : K) ≠ 0,
    ((principalFrac (Units.mk0 (m : K) hm) : Frac K) : FractionalIdeal (𝓞 K)⁰ K) ≤ I := by
  obtain ⟨x, hx, h0⟩ : ∃ x ∈ (I : FractionalIdeal (𝓞 K)⁰ K), x ≠ 0 := by
    by_contra h
    push Not at h
    exact I.ne_zero (FractionalIdeal.eq_zero_iff.2 h)
  obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective (𝓞 K) x
  have hb0 : algebraMap (𝓞 K) K b ≠ 0 := by
    simpa using nonZeroDivisors.ne_zero hb
  have ha0 : a ≠ 0 := by rintro rfl; simp at h0
  have ha : algebraMap (𝓞 K) K a ∈ (I : FractionalIdeal (𝓞 K)⁰ K) := by
    have := int_mul_mem I b hx
    rwa [mul_div_cancel₀ _ hb0] at this
  let m := Ideal.absNorm (Ideal.span {a})
  have hm : m ≠ 0 := by simpa [m, Ideal.absNorm_eq_zero_iff] using ha0
  obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.1 (Ideal.absNorm_mem (Ideal.span {a}))
  refine ⟨m, Nat.cast_ne_zero.2 hm, ?_⟩
  rw [principalFrac, span_unit, FractionalIdeal.spanSingleton_le_iff_mem, Units.val_mk0]
  have := int_mul_mem I c ha
  rwa [← map_mul, hc, map_natCast] at this

/-- A common smaller ideal, and a common larger one. -/
lemma exists_le_le (I J : Frac K) : ∃ L : Frac K, (L : FractionalIdeal (𝓞 K)⁰ K) ≤ I ∧
    (L : FractionalIdeal (𝓞 K)⁰ K) ≤ J := by
  have h : (I : FractionalIdeal (𝓞 K)⁰ K) ⊔ J ≠ 0 := fun h => I.ne_zero
    (le_antisymm (h ▸ le_sup_left) zero_le)
  refine ⟨I * J * (Units.mk0 _ h)⁻¹, le_iff_ord.2 fun v => ?_, le_iff_ord.2 fun v => ?_⟩
  · have := le_iff_ord.1 (show ((J : Frac K) : FractionalIdeal (𝓞 K)⁰ K) ≤ Units.mk0 _ h from
      le_sup_right) v
    rw [ord_mul, ord_mul, ord_inv]; linarith
  · have := le_iff_ord.1 (show ((I : Frac K) : FractionalIdeal (𝓞 K)⁰ K) ≤ Units.mk0 _ h from
      le_sup_left) v
    rw [ord_mul, ord_mul, ord_inv]; linarith

/-- The dual ideal `{y : tr (x y) ∈ ℤ for all x ∈ I}`. -/
def dual (I : Frac K) : Set K :=
  {y | ∀ x ∈ (I : FractionalIdeal (𝓞 K)⁰ K), ∃ k : ℤ, Algebra.trace ℚ K (x * y) = k}

/-- The character `e^{2πi tr y}` of the field. -/
def e (y : K) : ℂ := Complex.exp (2 * Real.pi * Complex.I * (Algebra.trace ℚ K y : ℚ))

/-- The character `ψ_f` of the finite adeles: `e^{2πi tr y}` for any `y ∈ K` with `x - y ∈ Ô`. -/
def psi (x : 𝔸ᶠ[K]) : ℂ := e (exists_fin_sub_mem x).choose

/-- The function `φ` is `0` outside of `Ĵ` and constant on the cosets of `Î`, and `I ⊆ J`. -/
structure LC (φ : 𝔸ᶠ[K] → ℂ) (I J : Frac K) : Prop where
  le : (I : FractionalIdeal (𝓞 K)⁰ K) ≤ J
  zero : ∀ x ∉ hat J, φ x = 0
  const : ∀ x, ∀ u ∈ hat I, φ (x + u) = φ x

/-- Locally constant with compact support. -/
def IsLC (φ : 𝔸ᶠ[K] → ℂ) : Prop := ∃ I J, LC φ I J

/-- The sum over the cosets of `Î` in `Ĵ`, with the factor `1 / (√|d| N(I))`. -/
def cosetSum (φ : 𝔸ᶠ[K] → ℂ) (I J : Frac K) : ℂ :=
  ((√|(discr K : ℝ)| * N I)⁻¹ : ℝ) *
    ∑ᶠ c : hat J ⧸ (hat I).addSubgroupOf (hat J), φ (c.out : hat J)

open Classical in
/-- The integral over the finite adeles. -/
def finInt (φ : 𝔸ᶠ[K] → ℂ) : ℂ :=
  if h : IsLC φ then cosetSum φ h.choose h.choose_spec.choose else 0

end Arche.Lessons.TateThesis.Shared
