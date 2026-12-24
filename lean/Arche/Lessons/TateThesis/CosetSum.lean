import Arche.Lessons.TateThesis.NormOne
import Arche.Lessons.DedekindZeta.Euler

/-!
# Integrals over the finite ideles as sums over ideals

The part of step 4 of nt.tate.measure.proof at the finite places. The cosets of `Ô^×` in `J_f`
correspond to the fractional ideals, each has the measure one, and those in `Ô` belong to the
ideals of `𝒪`. So the integral of `|a|^s` over `J_f ∩ Ô` is `ζ_K(s)`.
-/

open Set Filter Topology MeasureTheory IsDedekindDomain NumberField
open scoped Classical RestrictedProduct NumberField.AdeleRing nonZeroDivisors
open Arche.Lessons.Adeles.Shared Arche.Lessons.Adeles.Completions
open Arche.Lessons.Adeles.ClassNumber Arche.Lessons.TateThesis.Shared
open Arche.Lessons.TateThesis.Finite Arche.Lessons.TateThesis.FiniteIdeles
open Arche.Lessons.TateThesis.IdeleMeasure
open Arche.Lessons.DedekindZeta.Euler (term realTerm summable_real summable_norm zeta_eq)
set_option linter.unusedSectionVars false
noncomputable section
namespace Arche.Lessons.TateThesis.CosetSum

variable {K : Type*} [Field K] [NumberField K]

/-- A finite idele as an idele. -/
abbrev up (b : Jf K) : 𝔸[K]ˣ := MulEquiv.prodUnits.symm (1, b)

lemma N_idl (b : Jf K) : N (idl b) = (nF b)⁻¹ := by
  rw [nF_apply]; exact N_ideal (up b)

lemma mem_hat_idl (b : Jf K) (x : 𝔸ᶠ[K]) : x ∈ hat (idl b) ↔ ∀ v, ‖x v‖ ≤ ‖b.1 v‖ :=
  mem_hat_ideal (up b) x

lemma ord_idl (b : Jf K) (v : FinPlace K) : ‖b.1 v‖ = q v ^ (-ord v (idl b)) := by
  have h : ord v (idl b) = expo (up b) v := ord_ideal v (up b)
  rw [h]; exact norm_expo (up b) v

/-- `b ∈ Î` means that the ideal of `b` is contained in `I`. -/
lemma mem_hat_iff_le (b : Jf K) (I : Frac K) :
    b.1 ∈ hat I ↔ ((idl b : Frac K) : FractionalIdeal (𝓞 K)⁰ K) ≤ I := by
  rw [mem_hat, le_iff_ord]
  refine forall_congr' fun v => ?_
  rw [ord_idl, zpow_le_zpow_iff_right₀ (one_lt_q v), neg_le_neg_iff]

lemma idl_eq_one {b : Jf K} : idl b = 1 ↔ b ∈ U K := by
  rw [mem_U]
  constructor
  · intro h v
    rw [ord_idl, h, ord_one, neg_zero, zpow_zero]
  · intro h
    have h0 (v : FinPlace K) : ord v (idl b) = 0 := by
      have h1 : ord v (idl b) = expo (up b) v := ord_ideal v (up b)
      rw [h1]; exact expo_zero (h v)
    rw [← factor (idl b)]
    refine (finprod_congr fun v => ?_).trans finprod_one
    have := h0 v
    rw [ord] at this
    rw [this, zpow_zero]

lemma idl_onto (I : Frac K) : ∃ b : Jf K, idl b = I := by
  obtain ⟨a, -, ha⟩ := ideal_onto I
  exact ⟨finU a, ha⟩

/-- The set of the finite ideles with the ideal of `b` is the coset of `b`. -/
lemma fibre (b : Jf K) : idl ⁻¹' {idl b} = (fun x => b⁻¹ * x) ⁻¹' (U K : Set (Jf K)) := by
  ext x
  change idl x = idl b ↔ b⁻¹ * x ∈ U K
  rw [← idl_eq_one, map_mul, map_inv, inv_mul_eq_one, eq_comm]

instance : MeasurableSpace (Frac K) := ⊤
instance : MeasurableSingletonClass (Frac K) := ⟨fun _ => trivial⟩

instance : Countable (Frac K) := by
  have : Countable (Jf K ⧸ U K) := inferInstance
  let f : Jf K ⧸ U K → Frac K := fun c => idl c.out
  refine Function.Surjective.countable (f := f) fun I => ?_
  obtain ⟨b, rfl⟩ := idl_onto I
  refine ⟨(b : Jf K ⧸ U K), ?_⟩
  have h : b⁻¹ * ((b : Jf K ⧸ U K)).out ∈ U K :=
    QuotientGroup.eq.1 (QuotientGroup.out_eq' (b : Jf K ⧸ U K)).symm
  rw [← idl_eq_one, map_mul, map_inv, inv_mul_eq_one] at h
  exact h.symm

lemma measurable_fibre (I : Frac K) : MeasurableSet (idl ⁻¹' {I}) := by
  obtain ⟨b, rfl⟩ := idl_onto I
  rw [fibre]
  exact (isOpen_U.preimage (continuous_const_mul _)).measurableSet

lemma measurable_idl : Measurable (idl : Jf K → Frac K) :=
  measurable_to_countable' measurable_fibre

/-- Each coset has the measure one, so the image of the measure is the counting measure. -/
theorem map_idl : (muF K).map idl = Measure.count := by
  refine Measure.ext_of_singleton fun I => ?_
  rw [Measure.map_apply measurable_idl (measurableSet_singleton I), Measure.count_singleton]
  obtain ⟨b, rfl⟩ := idl_onto I
  rw [fibre, measure_preimage_mul, muF_U]

theorem lintegral_idl (F : Frac K → ENNReal) : ∫⁻ b, F (idl b) ∂muF K = ∑' I, F I := by
  rw [← lintegral_count, ← map_idl, lintegral_map (measurable_of_countable F) measurable_idl]

/-- The ideals `≠ 0` of `𝒪` as fractional ideals. -/
def frac (A : (Ideal (𝓞 K))⁰) : Frac K :=
  Units.mk0 (A.1 : FractionalIdeal (𝓞 K)⁰ K)
    (FractionalIdeal.coeIdeal_ne_zero.2 (nonZeroDivisors.ne_zero A.2))

lemma frac_injective : Function.Injective (frac (K := K)) := fun A B h => by
  have h1 := congrArg (fun I : Frac K => (I : FractionalIdeal (𝓞 K)⁰ K)) h
  exact Subtype.ext (FractionalIdeal.coeIdeal_injective h1)

lemma range_frac (I : Frac K) : I ∈ range (frac (K := K)) ↔
    (I : FractionalIdeal (𝓞 K)⁰ K) ≤ 1 := by
  constructor
  · rintro ⟨A, rfl⟩; exact FractionalIdeal.coeIdeal_le_one
  · intro h
    obtain ⟨A, hA⟩ := FractionalIdeal.le_one_iff_exists_coeIdeal.1 h
    have h0 : A ≠ 0 := by
      rintro rfl
      exact I.ne_zero (hA.symm.trans FractionalIdeal.coeIdeal_bot)
    exact ⟨⟨A, mem_nonZeroDivisors_of_ne_zero h0⟩, Units.ext hA⟩

lemma N_frac (A : (Ideal (𝓞 K))⁰) : N (frac A) = (Ideal.absNorm A.1 : ℝ) := by
  simp [N, frac, FractionalIdeal.coeIdeal_absNorm]

/-- The function `1` on `J_f ∩ Ô` times `|a|^s`. -/
def cut (s : ℂ) (b : Jf K) : ℂ := (if b.1 ∈ hat (1 : Frac K) then 1 else 0) * (nF b : ℂ) ^ s

/-- The same function of the ideal. -/
def cutI (s : ℂ) (I : Frac K) : ℂ :=
  (if (I : FractionalIdeal (𝓞 K)⁰ K) ≤ 1 then 1 else 0) * ((N I)⁻¹ : ℝ) ^ s

lemma cut_eq (s : ℂ) (b : Jf K) : cut s b = cutI s (idl b) := by
  rw [cut, cutI, N_idl, inv_inv]
  congr 1
  have := mem_hat_iff_le b 1
  rw [Units.val_one] at this
  simp only [this]

lemma cutI_frac (s : ℂ) (A : (Ideal (𝓞 K))⁰) : cutI s (frac A) = term K s A := by
  rw [cutI, ite_eq_left ((range_frac _).1 ⟨A, rfl⟩), one_mul, N_frac]
  change _ = (Ideal.absNorm A.1 : ℂ) ^ (-s)
  rw [Complex.cpow_neg, Complex.ofReal_inv, Complex.ofReal_natCast, ← Complex.ofReal_natCast,
    Complex.inv_cpow_eq_ite, ite_eq_right]
  rw [Complex.arg_ofReal_of_nonneg (Nat.cast_nonneg _)]
  exact Real.pi_pos.ne

lemma cutI_zero (s : ℂ) (I : Frac K) (h : I ∉ range (frac (K := K))) : cutI s I = 0 := by
  rw [range_frac] at h
  rw [cutI, ite_eq_right h, zero_mul]

lemma hasSum_cutI {s : ℂ} (hs : 1 < s.re) :
    Summable (fun I : Frac K => ‖cutI s I‖) ∧ HasSum (cutI (K := K) s) (dedekindZeta K s) := by
  constructor
  · refine (frac_injective.summable_iff fun I hI => by rw [cutI_zero s I hI, norm_zero]).1 ?_
    exact (summable_norm K hs).congr fun A => by rw [Function.comp, cutI_frac]
  · refine (frac_injective.hasSum_iff fun I hI => cutI_zero s I hI).1 ?_
    have : cutI s ∘ frac = term K s := funext fun A => cutI_frac s A
    rw [this]; exact (zeta_eq K hs).1

/-- Step 4. The integral of `|a|^s` over `J_f ∩ Ô` converges absolutely and is `ζ_K(s)`. -/
theorem integral_cut {s : ℂ} (hs : 1 < s.re) :
    Integrable (cut (K := K) s) (muF K) ∧ ∫ b, cut s b ∂muF K = dedekindZeta K s := by
  obtain ⟨h1, h2⟩ := hasSum_cutI (K := K) hs
  have e : cut (K := K) s = cutI s ∘ idl := funext (cut_eq s)
  have m : AEStronglyMeasurable (cutI (K := K) s) ((muF K).map idl) :=
    (measurable_of_countable _).aestronglyMeasurable
  have i : Integrable (cutI (K := K) s) Measure.count := integrable_count_iff.2 h1
  constructor
  · rw [e, ← integrable_map_measure m measurable_idl.aemeasurable, map_idl]; exact i
  · rw [e]
    have := integral_map measurable_idl.aemeasurable m
    refine (this.symm.trans ?_)
    rw [map_idl, integral_countable i]
    simp only [Measure.real, Measure.count_singleton, ENNReal.toReal_one, one_smul]
    exact h2.tsum_eq

end Arche.Lessons.TateThesis.CosetSum
