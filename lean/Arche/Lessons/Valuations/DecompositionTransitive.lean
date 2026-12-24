import Arche.Lessons.Valuations.Extension
import Mathlib.RingTheory.IntegralClosure.IntegralRestrict

/-! The Galois group permutes the prime ideals above one prime ideal transitively. -/

namespace Arche.Lessons.Valuations.Decomposition
open Module Polynomial
open scoped nonZeroDivisors

/-- An isomorphism maps an ideal onto its image. -/
lemma mem_map_iff {R S : Type*} [CommRing R] [CommRing S] [Algebra R S] (g : S ≃ₐ[R] S)
    (Q : Ideal S) (s : S) : g s ∈ Q.map g ↔ s ∈ Q := by
  change s ∈ (Q.map (g : S →+* S)).comap (g : S →+* S) ↔ _
  rw [Ideal.comap_map_of_bijective (g : S →+* S) g.bijective]

variable (R K : Type*) {L : Type*} (S : Type*) [CommRing R] [Field K]
  [Algebra R K] [IsFractionRing R K] [Field L] [Algebra K L] [Algebra R L] [IsScalarTower R K L]
  [CommRing S] [Algebra R S] [Algebra S L]
  [IsScalarTower R S L] [IsIntegralClosure S R L] [FiniteDimensional K L]

/-- The action of `σ ∈ G` on `S`: the restriction of `σ`. -/
noncomputable def act (σ : L ≃ₐ[K] L) : S ≃ₐ[R] S := galRestrict R K L S σ

/-- `act σ` is the restriction of `σ` to `S ⊆ L`. -/
lemma act_spec (σ : L ≃ₐ[K] L) (s : S) :
    algebraMap S L (act R K S σ s) = σ (algebraMap S L s) :=
  algebraMap_galRestrict_apply R σ s

attribute [irreducible] act

lemma act_mul (σ τ : L ≃ₐ[K] L) (s : S) :
    act R K S (σ * τ) s = act R K S σ (act R K S τ s) :=
  IsIntegralClosure.algebraMap_injective S R L (by
    rw [act_spec, act_spec, act_spec, AlgEquiv.mul_apply])

lemma act_one (s : S) : act R K S (1 : L ≃ₐ[K] L) s = s :=
  IsIntegralClosure.algebraMap_injective S R L (by rw [act_spec, AlgEquiv.one_apply])

lemma act_inv (σ : L ≃ₐ[K] L) (s : S) : act R K S σ (act R K S σ⁻¹ s) = s := by
  rw [← act_mul, mul_inv_cancel, act_one]

/-- The ideal `σ(Q)`. -/
noncomputable abbrev image (σ : L ≃ₐ[K] L) (Q : Ideal S) : Ideal S := Q.map (act R K S σ)

lemma act_mem (σ : L ≃ₐ[K] L) (Q : Ideal S) (s : S) : act R K S σ s ∈ image R K S σ Q ↔ s ∈ Q :=
  mem_map_iff _ _ _

lemma image_mul (σ τ : L ≃ₐ[K] L) (Q : Ideal S) :
    image R K S (σ * τ) Q = image R K S σ (image R K S τ Q) := by
  ext s
  obtain ⟨t, rfl⟩ := (act R K S (σ * τ)).surjective s
  rw [act_mem, act_mul, act_mem, act_mem]

lemma image_one (Q : Ideal S) : image R K S (1 : L ≃ₐ[K] L) Q = Q := by
  ext s
  conv_lhs => rw [← act_one R K S (L := L) s]
  exact act_mem R K S 1 Q s

variable [IsDedekindDomain R]

omit [IsDedekindDomain R] in
lemma image_maximal (σ : L ≃ₐ[K] L) (Q : Ideal S) (hQ : Q.IsMaximal) :
    (image R K S σ Q).IsMaximal := by
  refine (Ideal.map_eq_top_or_isMaximal_of_surjective (act R K S σ : S →+* S)
    (act R K S σ).surjective hQ).resolve_left fun h => hQ.ne_top ?_
  rw [Ideal.eq_top_iff_one, ← act_mem R K S σ, map_one]
  exact h.ge Submodule.mem_top

/-- The idea. An element of `S` that is fixed by `G` lies in `K` and is integral over `R`, so it lies
in `R`. -/
lemma fixed_mem [IsGalois K L] (s : S) (h : ∀ σ : L ≃ₐ[K] L, act R K S σ s = s) :
    ∃ r : R, algebraMap R S r = s := by
  obtain ⟨y, hy⟩ := (IsGalois.mem_range_algebraMap_iff_fixed (F := K) (E := L) (algebraMap S L s)).mpr
    fun σ => by rw [← act_spec R, h]
  have int : IsIntegral R (algebraMap K L y) := by
    rw [hy]; exact (IsIntegralClosure.isIntegral_iff (A := S)).mpr ⟨s, rfl⟩
  obtain ⟨r, hr⟩ := IsIntegrallyClosed.isIntegral_iff.mp (isIntegral_algebraMap_iff.mp int)
  refine ⟨r, IsIntegralClosure.algebraMap_injective S R L ?_⟩
  rw [← IsScalarTower.algebraMap_apply, IsScalarTower.algebraMap_apply R K L, hr, hy]

/-- The idea. `∏ σ(x)` lies in `R`. -/
lemma norm_mem [IsGalois K L] (x : S) :
    ∃ r : R, algebraMap R S r = ∏ σ : L ≃ₐ[K] L, act R K S σ x := by
  refine fixed_mem R K (L := L) S _ fun τ => ?_
  rw [map_prod]
  exact Fintype.prod_equiv (Equiv.mulLeft τ) _ _ fun σ => (act_mul R K S τ σ x).symm

/-- Step 1. The prime ideals above `P` are permuted transitively. -/
lemma transitive [IsGalois K L] (P : Ideal R) (Q Q' : Ideal S) (hQ : Q.IsMaximal)
    (hQ' : Q'.IsMaximal) (h : Q.comap (algebraMap R S) = P) (h' : Q'.comap (algebraMap R S) = P) :
    ∃ σ : L ≃ₐ[K] L, image R K S σ Q = Q' := by
  classical
  by_contra! ne
  have max (σ : L ≃ₐ[K] L) := image_maximal R K S σ Q hQ
  -- The Chinese remainder theorem gives `x ∈ Q'` with `x - 1 ∈ σ(Q)` for all `σ`.
  have co : IsCoprime Q' (∏ σ : L ≃ₐ[K] L, image R K S σ Q) := IsCoprime.prod_right fun σ _ =>
    Ideal.isCoprime_iff_sup_eq.mpr (hQ'.coprime_of_ne (max σ) (ne σ).symm)
  obtain ⟨x, hx, y, hy, e⟩ := Ideal.isCoprime_iff_exists.mp co
  have hy (σ : L ≃ₐ[K] L) : y ∈ image R K S σ Q := by
    have le : ∏ σ : L ≃ₐ[K] L, image R K S σ Q ≤ image R K S σ Q := Ideal.le_of_dvd
      (Finset.dvd_prod_of_mem (fun σ : L ≃ₐ[K] L => image R K S σ Q) (Finset.mem_univ σ))
    exact le hy
  obtain ⟨r, hr⟩ := norm_mem R K (L := L) S x
  have rP : r ∈ P := by
    rw [← h', Ideal.mem_comap, hr, ← Finset.mul_prod_erase _ _ (Finset.mem_univ 1)]
    refine Ideal.mul_mem_right _ _ ?_
    rw [act_one]; exact hx
  have : ∏ σ : L ≃ₐ[K] L, act R K S σ x ∈ Q := by
    rw [← hr]; rw [← h] at rP; exact rP
  obtain ⟨σ, -, hσ⟩ := hQ.isPrime.prod_mem_iff.mp this
  -- So `x ∈ σ⁻¹(Q)`, a contradiction to `x - 1 ∈ σ⁻¹(Q)`.
  have hx' : x ∈ image R K S σ⁻¹ Q := by
    rw [← act_inv R K S σ⁻¹ x, inv_inv, act_mem]; exact hσ
  exact (max σ⁻¹).ne_top ((Ideal.eq_top_iff_one _).mpr (e ▸ add_mem hx' (hy _)))

omit [IsDedekindDomain R] in
/-- `σ(PS) = PS`. -/
lemma image_extended (σ : L ≃ₐ[K] L) (P : Ideal R) :
    image R K S σ (P.map (algebraMap R S)) = P.map (algebraMap R S) := by
  rw [image, Ideal.map_map]
  congr 1
  exact (act R K S σ).toAlgHom.comp_algebraMap

/-- The exponent `e_i` is the greatest `k` with `PS ⊆ Q_i ^ k`. -/
lemma exponent_iff {S : Type*} [CommRing S] [IsDedekindDomain S] {ι : Type*} [Fintype ι]
    (Q : ι → Ideal S) (e : ι → ℕ) (hQ : ∀ i, (Q i).IsPrime) (h0 : ∀ i, Q i ≠ ⊥)
    (inj : Function.Injective Q) (i : ι) (k : ℕ) : ∏ j, Q j ^ e j ≤ Q i ^ k ↔ k ≤ e i := by
  classical
  constructor
  · intro le
    by_contra! lt
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i)] at le
    have le' := le.trans (Ideal.pow_le_pow_right (Nat.succ_le_of_lt lt))
    rw [pow_succ] at le'
    have := (Dedekind.allInv_of_dedekind _ (pow_ne_zero (e i) (h0 i))).cancel_le le'
    obtain ⟨j, hj, hji⟩ := (hQ i).prod_le.mp this
    have := ((hQ j).isMaximal (h0 j)).eq_of_le (hQ i).ne_top ((hQ i).le_of_pow_le hji)
    exact (Finset.ne_of_mem_erase hj) (inj this)
  · intro le
    exact Ideal.le_of_dvd ((pow_dvd_pow _ le).trans
      (Finset.dvd_prod_of_mem (fun j => Q j ^ e j) (Finset.mem_univ i)))

omit [IsDedekindDomain R] in
/-- Step 1. Apply `σ` to the factorisation of `PS`: the exponents at `Q` and `σ(Q)` are equal. -/
lemma exponents [IsDedekindDomain S] (P : Ideal R) {ι : Type*} [Fintype ι]
    (Q : ι → Ideal S) (e : ι → ℕ) (hQ : ∀ i, (Q i).IsPrime) (h0 : ∀ i, Q i ≠ ⊥)
    (inj : Function.Injective Q) (prod : P.map (algebraMap R S) = ∏ i, Q i ^ e i)
    (σ : L ≃ₐ[K] L) (i j : ι) (h : image R K S σ (Q i) = Q j) : e i = e j := by
  refine eq_of_forall_le_iff fun k => ?_
  rw [← exponent_iff Q e hQ h0 inj, ← exponent_iff Q e hQ h0 inj, ← prod, ← h]
  rw [image, ← Ideal.map_pow]
  conv_rhs => rw [← image_extended R K S σ P]
  exact ⟨fun le => Ideal.map_mono le, fun le s hs =>
    (act_mem R K S σ _ s).mp (le ((act_mem R K S σ _ s).mpr hs))⟩

omit [IsDedekindDomain R] in
/-- Step 1. `σ` gives an isomorphism from `S / Q` to `S / σ(Q)`. -/
lemma degrees (P : Ideal R) (Q Q' : Ideal S) [Q.LiesOver P] [Q'.LiesOver P] (σ : L ≃ₐ[K] L)
    (h : image R K S σ Q = Q') : finrank (R ⧸ P) (S ⧸ Q) = finrank (R ⧸ P) (S ⧸ Q') :=
  (Ideal.Quotient.algEquivOfEqMap P (act R K S σ) h.symm).toLinearEquiv.finrank_eq

end Arche.Lessons.Valuations.Decomposition
