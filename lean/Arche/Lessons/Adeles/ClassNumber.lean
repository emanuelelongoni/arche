import Mathlib.RingTheory.ClassGroup.Basic
import Mathlib.Tactic
import TauCeti.RingTheory.DedekindDomain.Factorization
import Arche.Lessons.Adeles.ProductFormula

/-! The ideal of an idele, and step 1 of `nt.adeles.finiteness.proof`: if the ideles of absolute
value one are `Kˣ E` with a compact set `E`, the class group is finite. -/

open Set Filter Topology IsDedekindDomain NumberField
open scoped NumberField.AdeleRing nonZeroDivisors
open Arche.Lessons.Adeles.Shared
noncomputable section
namespace Arche.Lessons.Adeles.ClassNumber

variable {K : Type*} [Field K] [NumberField K]

omit [NumberField K] in
/-- At an infinite place there are elements of every positive absolute value. -/
lemma exists_absInf (v : InfinitePlace K) {r : ℝ} (hr : 0 < r) :
    ∃ x : v.Completion, x ≠ 0 ∧ absInf v x = r := by
  have m0 : v.mult ≠ 0 := InfinitePlace.mult_ne_zero
  let s : ℝ := r ^ ((v.mult : ℝ)⁻¹)
  have hs : 0 < s := Real.rpow_pos_of_pos hr _
  have hsr : s ^ v.mult = r := Real.rpow_inv_natCast_pow hr.le m0
  obtain ⟨x, hx⟩ : ∃ x : v.Completion, ‖x‖ = s := by
    rcases v.isReal_or_isComplex with h | h
    · obtain ⟨x, hx⟩ := InfinitePlace.Completion.surjective_extensionEmbeddingOfIsReal h s
      refine ⟨x, ?_⟩
      rw [← (InfinitePlace.Completion.isometry_extensionEmbeddingOfIsReal h).norm_map_of_map_zero
        (map_zero _), hx, Real.norm_of_nonneg hs.le]
    · obtain ⟨x, hx⟩ := InfinitePlace.Completion.surjective_extensionEmbedding_of_isComplex h s
      refine ⟨x, ?_⟩
      rw [← (InfinitePlace.Completion.isometry_extensionEmbedding v).norm_map_of_map_zero
        (map_zero _), hx, Complex.norm_real, Real.norm_of_nonneg hs.le]
  exact ⟨x, norm_pos_iff.1 (hx ▸ hs), by rw [absInf, hx, hsr]⟩

/-! ### The open subgroups -/

/-- The ideles with the absolute value `1` at all finite places outside of `T`. -/
def off (T : Finset (FinPlace K)) : Subgroup 𝔸[K]ˣ where
  carrier := {a | ∀ v ∉ T, ‖a.1.2 v‖ = 1}
  one_mem' := fun v _ => norm_one
  mul_mem' := fun {a b} ha hb v hv => by
    change ‖a.1.2 v * b.1.2 v‖ = 1
    rw [norm_mul, ha v hv, hb v hv, one_mul]
  inv_mem' := fun {a} ha v hv => by
    have h : a.1.2 v * (a⁻¹).1.2 v = 1 := congrArg (fun x : 𝔸[K] => x.2 v) a.mul_inv
    have := congrArg norm h
    rwa [norm_mul, ha v hv, one_mul, norm_one] at this

lemma mem_off {T : Finset (FinPlace K)} {a : 𝔸[K]ˣ} : a ∈ off T ↔ ∀ v ∉ T, ‖a.1.2 v‖ = 1 := Iff.rfl

/-- This subgroup is open. -/
lemma isOpen_off (T : Finset (FinPlace K)) : IsOpen (off T : Set 𝔸[K]ˣ) := by
  have e : (off T : Set 𝔸[K]ˣ) =
      (fun a : 𝔸[K]ˣ => (a : 𝔸[K])) ⁻¹' {x | ∀ v ∉ (T : Set (FinPlace K)), x.2 v ∈ v.adicCompletionIntegers K} ∩
      (fun a : 𝔸[K]ˣ => ((a⁻¹ : 𝔸[K]ˣ) : 𝔸[K])) ⁻¹'
        {x | ∀ v ∉ (T : Set (FinPlace K)), x.2 v ∈ v.adicCompletionIntegers K} := by
    ext a
    constructor
    · intro h
      exact ⟨fun v hv => (mem_integers_iff v _).2 (h v hv).le,
        fun v hv => (mem_integers_iff v _).2 ((off T).inv_mem h v hv).le⟩
    · rintro ⟨h1, h2⟩ v hv
      have l1 := (mem_integers_iff v _).1 (h1 v hv)
      have l2 := (mem_integers_iff v _).1 (h2 v hv)
      have h : a.1.2 v * (a⁻¹).1.2 v = 1 := congrArg (fun x : 𝔸[K] => x.2 v) a.mul_inv
      have e := congrArg norm h
      rw [norm_mul, norm_one] at e
      nlinarith [norm_nonneg (a.1.2 v), norm_nonneg ((a⁻¹).1.2 v)]
  rw [e]
  exact ((isOpen_integral_off _).preimage Units.continuous_val).inter
    ((isOpen_integral_off _).preimage Units.continuous_coe_inv)

/-- Finitely many cosets of an open subgroup cover a compact set. -/
lemma finite_cosets (T : Finset (FinPlace K)) {E : Set 𝔸[K]ˣ} (hE : IsCompact E) :
    ∃ t : Finset 𝔸[K]ˣ, ∀ e ∈ E, ∃ g ∈ t, g⁻¹ * e ∈ off T := by
  have top : IsTopologicalRing 𝔸[K] := inferInstance
  obtain ⟨t, ht⟩ := hE.elim_finite_subcover (fun g : 𝔸[K]ˣ => (fun a => g⁻¹ * a) ⁻¹' (off T : Set 𝔸[K]ˣ))
    (fun g => (isOpen_off T).preimage (continuous_const.mul continuous_id))
    fun e _ => mem_iUnion.2 ⟨e, by
      change e⁻¹ * e ∈ off T
      rw [inv_mul_cancel]; exact one_mem _⟩
  exact ⟨t, fun e he => by simpa using ht he⟩

/-! ### Step 1: the ideal of an idele -/

/-- The exponent `k_P` with `|a_P|_P = N(P)^{-k_P}`. -/
def expo (a : 𝔸[K]ˣ) (v : FinPlace K) : ℤ := -WithZero.log (Valued.v (a.1.2 v))

lemma val_ne (a : 𝔸[K]ˣ) (v : FinPlace K) : Valued.v (a.1.2 v) ≠ 0 :=
  (Valuation.ne_zero_iff _).2 (idele_ne_fin a v)

lemma norm_expo (a : 𝔸[K]ˣ) (v : FinPlace K) :
    ‖a.1.2 v‖ = (Ideal.absNorm v.asIdeal : ℝ) ^ (-expo a v) := by
  rw [FinitePlace.norm_def, WithZeroMulInt.toNNReal_neg_apply _ (val_ne a v), expo, neg_neg]
  simp

lemma expo_zero {a : 𝔸[K]ˣ} {v : FinPlace K} (h : ‖a.1.2 v‖ = 1) : expo a v = 0 := by
  rw [expo, Valued.toNormedField.norm_eq_one_iff.1 h]
  simp

lemma expo_mul (a b : 𝔸[K]ˣ) (v : FinPlace K) : expo (a * b) v = expo a v + expo b v := by
  have : Valued.v ((a * b).1.2 v) = Valued.v (a.1.2 v) * Valued.v (b.1.2 v) := map_mul _ _ _
  rw [expo, this, WithZero.log_mul (val_ne a v) (val_ne b v), expo, expo]
  ring

/-- The group of the fractional ideals. -/
abbrev Frac (K : Type*) [Field K] := (FractionalIdeal (𝓞 K)⁰ K)ˣ

/-- A prime ideal as an element of the group of fractional ideals. -/
def prime (v : FinPlace K) : Frac K :=
  Units.mk0 (v.asIdeal : FractionalIdeal (𝓞 K)⁰ K) (FractionalIdeal.coeIdeal_ne_zero.2 v.ne_bot)

lemma finite_expo (a : 𝔸[K]ˣ) : (fun v => prime v ^ expo a v).HasFiniteMulSupport := by
  have : {v : FinPlace K | ¬ ‖a.1.2 v‖ = 1}.Finite := idele_norm_eq_one a
  exact this.subset fun v hv h => hv (by dsimp only; rw [expo_zero h, zpow_zero])

/-- The homomorphism `a ↦ I(a) = ∏ P^{k_P}`. -/
def ideal : 𝔸[K]ˣ →* Frac K where
  toFun a := ∏ᶠ v, prime v ^ expo a v
  map_one' := by
    have h (v : FinPlace K) : expo (1 : 𝔸[K]ˣ) v = 0 := expo_zero norm_one
    simp [h]
  map_mul' a b := by
    simp_rw [expo_mul, zpow_add]
    exact finprod_mul_distrib (finite_expo a) (finite_expo b)

lemma ideal_apply (a : 𝔸[K]ˣ) : ideal a = ∏ᶠ v, prime v ^ expo a v := rfl

/-- A fractional ideal is the product of the powers of its prime ideals. -/
lemma factor (I : Frac K) : ∏ᶠ v, prime v ^ FractionalIdeal.count K v (I : FractionalIdeal (𝓞 K)⁰ K) = I := by
  have fin : (fun v : FinPlace K =>
      prime v ^ FractionalIdeal.count K v (I : FractionalIdeal (𝓞 K)⁰ K)).HasFiniteMulSupport := by
    have : ∀ᶠ v : FinPlace K in cofinite, FractionalIdeal.count K v (I : FractionalIdeal (𝓞 K)⁰ K) = 0 :=
      FractionalIdeal.finite_factors (I : FractionalIdeal (𝓞 K)⁰ K)
    exact (show {v : FinPlace K | ¬ FractionalIdeal.count K v (I : FractionalIdeal (𝓞 K)⁰ K) = 0}.Finite
      from this).subset
      fun v hv h => hv (by dsimp only; rw [h, zpow_zero])
  apply Units.ext
  have := (Units.coeHom (FractionalIdeal (𝓞 K)⁰ K)).map_finprod fin
  refine this.trans (Eq.trans (finprod_congr fun v => ?_)
    (FractionalIdeal.finprod_heightOneSpectrum_factorization' K I.ne_zero))
  simp [prime]

/-- `I(x) = x𝒪` for `x ∈ Kˣ`. -/
lemma ideal_principal (x : Kˣ) : ideal (principal x) = toPrincipalIdeal (𝓞 K) K x := by
  rw [ideal_apply, ← factor (toPrincipalIdeal (𝓞 K) K x)]
  refine finprod_congr fun v => ?_
  rw [coe_toPrincipalIdeal, FractionalIdeal.count_spanSingleton_eq_neg_log_valuation, expo]
  congr 3
  exact v.valuedAdicCompletion_eq_valuation' (x : K)

/-- `I` maps `J¹` onto the group of the fractional ideals. -/
lemma ideal_onto (I : Frac K) : ∃ a ∈ J1 K, ideal a = I := by
  classical
  let k (v : FinPlace K) : ℤ := FractionalIdeal.count K v (I : FractionalIdeal (𝓞 K)⁰ K)
  have hk : ∀ᶠ v in cofinite, k v = 0 := FractionalIdeal.finite_factors (I : FractionalIdeal (𝓞 K)⁰ K)
  choose π hπ using fun v : FinPlace K => v.valuation_exists_uniformizer K
  have vπ (v : FinPlace K) : Valued.v ((π v : v.adicCompletion K) ^ k v) = WithZero.exp (-k v) := by
    rw [map_zpow₀, v.valuedAdicCompletion_eq_valuation', hπ, ← WithZero.exp_zsmul]
    simp
  have nz (v : FinPlace K) : (π v : v.adicCompletion K) ^ k v ≠ 0 := by
    rw [← Valuation.ne_zero_iff Valued.v, vπ]; exact WithZero.exp_ne_zero
  have ae : ∀ᶠ v : FinPlace K in cofinite, ‖(π v : v.adicCompletion K) ^ k v‖ = 1 :=
    hk.mono fun v hv => by rw [hv, zpow_zero, norm_one]
  obtain ⟨w⟩ : Nonempty (InfinitePlace K) := inferInstance
  have pos : 0 < ∏ᶠ v : FinPlace K, ‖(π v : v.adicCompletion K) ^ k v‖ :=
    finprod_induction (0 < ·) one_pos (fun _ _ => mul_pos) fun v => norm_pos_iff.2 (nz v)
  obtain ⟨t, t0, ht⟩ := exists_absInf w (inv_pos.2 pos)
  obtain ⟨a, a1, a2⟩ := exists_idele (Function.update (fun _ => 1) w t)
    (fun v => (π v : v.adicCompletion K) ^ k v) (fun v => by
      by_cases h : v = w
      · subst h; rwa [Function.update_self]
      · rw [Function.update_of_ne h]; exact one_ne_zero) nz ae
  refine ⟨a, ?_, ?_⟩
  · rw [mem_J1, ideleAbs_apply]
    simp_rw [a1, a2]
    rw [Finset.prod_eq_single w, Function.update_self, ht, inv_mul_cancel₀ pos.ne']
    · intro v _ h
      rw [Function.update_of_ne h, absInf, norm_one, one_pow]
    · simp
  · rw [ideal_apply]
    conv_rhs => rw [← factor I]
    refine finprod_congr fun v => ?_
    rw [expo, a2, vπ, WithZero.log_exp, neg_neg]

/-- Step 1: the class group is finite. -/
theorem class_finite {E : Set 𝔸[K]ˣ} (hE : IsCompact E)
    (hJ : ∀ a ∈ J1 K, ∃ x : Kˣ, ∃ e ∈ E, a = principal x * e) :
    Finite (Frac K ⧸ (toPrincipalIdeal (𝓞 K) K).range) := by
  obtain ⟨t, ht⟩ := finite_cosets ∅ hE
  refine Finite.of_surjective (fun g : t => (QuotientGroup.mk (ideal g.1) :
    Frac K ⧸ (toPrincipalIdeal (𝓞 K) K).range)) fun c => ?_
  obtain ⟨I, rfl⟩ := QuotientGroup.mk_surjective c
  obtain ⟨a, ha, rfl⟩ := ideal_onto I
  obtain ⟨x, e, he, rfl⟩ := hJ a ha
  obtain ⟨g, hg, hge⟩ := ht e he
  have same : ideal g = ideal e := by
    have : ideal (g⁻¹ * e) = 1 := by
      rw [ideal_apply]
      refine finprod_eq_one_of_forall_eq_one fun v => ?_
      rw [expo_zero (hge v (Finset.notMem_empty v)), zpow_zero]
    rwa [map_mul, map_inv, inv_mul_eq_one] at this
  refine ⟨⟨g, hg⟩, QuotientGroup.eq.2 ⟨x, ?_⟩⟩
  change _ = (ideal g)⁻¹ * _
  rw [same, map_mul, ideal_principal, mul_comm _ (ideal e), inv_mul_cancel_left]

end Arche.Lessons.Adeles.ClassNumber
