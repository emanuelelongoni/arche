import Arche.Lessons.RootsOfUnity

set_option autoImplicit false

namespace Arche.RadicalStep
open Polynomial IntermediateField
universe u v w

section
variable {K : Type u} {L : Type v} [Field K] [Field L] [Algebra K L] {n : ℕ}

/-- fld.radical.step-embeds-in-roots-of-unity.proof, step 1. Evaluate the monic product in any extension. -/
theorem root_in_base (hn : 1 ≤ n) (hroots : (X ^ n - 1 : K[X]).Splits)
    {M : Type w} [Field M] [Algebra K M] (b : M) (hb : b ^ n = 1) :
    ∃ ω : K, ω ^ n = 1 ∧ algebraMap K M ω = b := by
  have hm := monic_X_pow_sub_one (R := K) (Nat.ne_of_gt hn)
  have he : aeval b (X ^ n - 1 : K[X]) = 0 := by simp [hb]
  rw [hroots.eq_prod_roots_of_monic hm, map_multiset_prod, Multiset.prod_eq_zero_iff,
    Multiset.map_map, Multiset.mem_map] at he
  obtain ⟨ω, hω, hz⟩ := he
  refine ⟨ω, ?_, ?_⟩
  · simpa [IsRoot, sub_eq_zero] using (mem_roots hm.ne_zero).mp hω
  · exact (sub_eq_zero.mp (show b - algebraMap K M ω = 0 by
      simpa [Function.comp_def] using hz)).symm

/-- fld.radical.step-embeds-in-roots-of-unity.proof, step 2. Substitute a⁻¹X and distribute one a per factor. -/
theorem binomial_factors (hn : 1 ≤ n) (hroots : (X ^ n - 1 : K[X]).Splits)
    {a : L} (ha : a ≠ 0) {c : K} (hc : algebraMap K L c = a ^ n) :
    (X ^ n - C c).map (algebraMap K L) =
      ((X ^ n - 1 : K[X]).roots.map (fun ω => X - C (algebraMap K L ω * a))).prod := by
  let s := (X ^ n - 1 : K[X]).roots
  have hs : s.card = n := by
    unfold s
    rw [← hroots.natDegree_eq_card_roots]
    simpa using (natDegree_X_pow_sub_C (n := n) (1 : K))
  let φ : K[X] →ₐ[K] L[X] := aeval (C a⁻¹ * X)
  have he := congrArg φ (hroots.eq_prod_roots_of_monic (monic_X_pow_sub_one (Nat.ne_of_gt hn)))
  rw [map_multiset_prod, Multiset.map_map] at he
  have hf (ω : K) : X - C (algebraMap K L ω * a) = φ (X - C ω) * C a := by
    simp only [φ, map_sub, aeval_X, aeval_C, Polynomial.algebraMap_apply, sub_mul, map_mul]
    rw [mul_right_comm, ← map_mul C a⁻¹ a, inv_mul_cancel₀ ha, map_one, one_mul]
  simp_rw [hf]
  rw [Multiset.prod_map_mul]
  have hconst : (s.map (fun _ => C a)).prod = C a ^ n := by
    rw [show (fun _ : K => C a) = Function.const K (C a) from rfl,
      Multiset.map_const, Multiset.prod_replicate, hs]
  simp only [Function.comp_def] at he
  rw [hconst, ← he]
  simp only [φ, Polynomial.map_sub, Polynomial.map_pow, map_X, map_C, hc,
    map_sub, map_pow, map_one, aeval_X, sub_mul, one_mul]
  rw [mul_pow, mul_right_comm, ← mul_pow, ← map_mul C a⁻¹ a, inv_mul_cancel₀ ha, map_one, one_pow, one_mul]

/-- fld.radical.step-embeds-in-roots-of-unity.proof, step 2. One root already generates the whole field. -/
theorem splitting_field (hn : 1 ≤ n) (hroots : (X ^ n - 1 : K[X]).Splits)
    {a : L} (ha : a ≠ 0) (hgen : K⟮a⟯ = ⊤) {c : K} (hc : algebraMap K L c = a ^ n) :
    IsSplittingField K L (X ^ n - C c) := by
  constructor
  · rw [binomial_factors hn hroots ha hc]
    apply Splits.multisetProd
    intro f hf
    obtain ⟨ω, _, rfl⟩ := Multiset.mem_map.mp hf
    exact Splits.X_sub_C _
  · have hm := monic_X_pow_sub_C c (Nat.ne_of_gt hn)
    have he : aeval a (X ^ n - C c) = 0 := by simp [hc]
    have hi : IsIntegral K a := ⟨_, hm, he⟩
    apply top_unique
    rw [← (adjoin_simple_eq_top_iff_of_isAlgebraic hi.isAlgebraic).mp hgen]
    exact Algebra.adjoin_mono (Set.singleton_subset_iff.mpr (mem_rootSet.mpr ⟨hm.ne_zero, he⟩))

/-- fld.radical.step-embeds-in-roots-of-unity.proof, opening case. The linear polynomial suffices for a base generator. -/
theorem base_generator {a : L} (hgen : K⟮a⟯ = ⊤) (ha : a ∈ (algebraMap K L).range) :
    (⊥ : IntermediateField K L) = ⊤ ∧ (∀ σ : Gal(L/K), σ = 1) ∧ IsGalois K L := by
  obtain ⟨c, rfl⟩ := ha
  have hb : (⊥ : IntermediateField K L) = ⊤ := by
    apply top_unique
    rw [← hgen, adjoin_simple_le_iff]
    exact IntermediateField.algebraMap_mem _ _
  refine ⟨hb, ?_, ?_⟩
  · intro σ
    ext x
    have hx : x ∈ (⊥ : IntermediateField K L) := by rw [hb]; exact mem_top
    obtain ⟨y, rfl⟩ := mem_bot.mp hx
    exact σ.commutes y
  · have : IsSplittingField K L (X - C c) := by
      constructor
      · rw [Polynomial.map_sub, map_X, map_C]
        exact Splits.X_sub_C _
      · apply top_unique
        intro x _
        have hx : x ∈ (⊥ : IntermediateField K L) := by rw [hb]; exact mem_top
        obtain ⟨y, rfl⟩ := mem_bot.mp hx
        exact Subalgebra.algebraMap_mem _ _
    exact IsGalois.of_separable_splitting_field (p := X - C c) separable_X_sub_C

/-- fld.radical.step-embeds-in-roots-of-unity.proof, step 2. Handle zero before scaling. -/
theorem step_normal (hn : 1 ≤ n) (hroots : (X ^ n - 1 : K[X]).Splits)
    {a : L} (hgen : K⟮a⟯ = ⊤) (hpow : a ^ n ∈ (algebraMap K L).range) : Normal K L := by
  by_cases ha : a = 0
  · have := (base_generator hgen ⟨0, by simp [ha]⟩).2.2
    infer_instance
  obtain ⟨c, hc⟩ := hpow
  have := splitting_field hn hroots ha hgen hc
  exact Normal.of_isSplittingField (X ^ n - C c)

/-- fld.radical.step-embeds-in-roots-of-unity.proof, step 3. Pull the ratio back to a unit in the base. -/
theorem factor_is_root (hn : 1 ≤ n) (hroots : (X ^ n - 1 : K[X]).Splits)
    {a : L} (ha : a ≠ 0) (hpow : a ^ n ∈ (algebraMap K L).range) (σ : Gal(L/K)) :
    ∃ z : rootsOfUnity n K, algebraMap K L ((z : Kˣ) : K) = σ a / a := by
  obtain ⟨c, hc⟩ := hpow
  have hr : (σ a / a) ^ n = 1 := by
    rw [div_pow, ← map_pow, ← hc, σ.commutes, hc, div_self (pow_ne_zero n ha)]
  obtain ⟨ω, hw, he⟩ := root_in_base hn hroots _ hr
  let : NeZero n := ⟨Nat.ne_of_gt hn⟩
  exact ⟨rootsOfUnity.mkOfPowEq ω hw, he⟩

/-- fld.radical.step-embeds-in-roots-of-unity.proof, step 4. The outer automorphism fixes the inner factor. -/
theorem factor_mul {a : L} (ha : a ≠ 0) (f : Gal(L/K) → rootsOfUnity n K)
    (hf : ∀ σ, algebraMap K L ((f σ : Kˣ) : K) = σ a / a) (σ τ : Gal(L/K)) :
    f (σ * τ) = f σ * f τ := by
  apply Subtype.ext
  apply Units.ext
  apply (algebraMap K L).injective
  change algebraMap K L ((f (σ * τ) : Kˣ) : K) =
    algebraMap K L (((f σ : Kˣ) : K) * ((f τ : Kˣ) : K))
  rw [hf, map_mul, hf σ, div_eq_iff ha, AlgEquiv.mul_apply,
    (div_eq_iff ha).mp (hf τ).symm, map_mul, σ.commutes, mul_right_comm, div_mul_cancel₀ _ ha,
    mul_comm]

/-- fld.radical.step-embeds-in-roots-of-unity.proof, step 5. Close the fixed elements under the field operations. -/
theorem factor_injective {a : L} (ha : a ≠ 0) (hgen : K⟮a⟯ = ⊤)
    (χ : Gal(L/K) →* rootsOfUnity n K)
    (hf : ∀ σ, algebraMap K L ((χ σ : Kˣ) : K) = σ a / a) : Function.Injective χ := by
  apply (MonoidHom.ker_eq_bot_iff χ).mp
  apply bot_unique
  intro σ hσ
  have he := hf σ
  rw [MonoidHom.mem_ker.mp hσ] at he
  have hfix : σ a = a := (div_eq_one_iff_eq ha).mp (by simpa using he.symm)
  change σ = 1
  ext x
  have hx : x ∈ K⟮a⟯ := by rw [hgen]; exact mem_top
  exact adjoin_induction K (motive := fun y _ => σ y = y)
    (by rintro _ rfl; exact hfix) σ.commutes
    (by intros; rw [map_add]; congr 1)
    (by intros; rw [map_inv₀]; congr 1)
    (by intros; rw [map_mul]; congr 1) hx

/-- fld.radical.step-embeds-in-roots-of-unity.proof, step 6. Reflect commutation across the embedding. -/
theorem step_abelian (χ : Gal(L/K) →* rootsOfUnity n K) (hi : Function.Injective χ)
    (σ τ : Gal(L/K)) : σ * τ = τ * σ := by
  apply hi
  rw [map_mul, map_mul, mul_comm]

/-- fld.radical.step-embeds-in-roots-of-unity.proof, step 7. Scaling preserves distinctness of the listed roots. -/
theorem step_galois (hn : 1 ≤ n) (hroots : (X ^ n - 1 : K[X]).Splits)
    {a : L} (hgen : K⟮a⟯ = ⊤) (hpow : a ^ n ∈ (algebraMap K L).range)
    (hchar : (n : K) ≠ 0) : Algebra.IsSeparable K L ∧ IsGalois K L := by
  classical
  suffices IsGalois K L from ⟨by infer_instance, this⟩
  by_cases ha : a = 0
  · exact (base_generator hgen ⟨0, by simp [ha]⟩).2.2
  obtain ⟨c, hc⟩ := hpow
  have hd : (X ^ n - 1 : K[X]).roots.Nodup := by
    rw [Multiset.nodup_iff_count_le_one]
    intro ω
    rw [count_roots]
    apply Nat.le_of_not_gt
    intro h
    apply Arche.RootsOfUnity.no_double _ K ω (Arche.RootsOfUnity.coprime n hn hchar)
    simpa using (le_rootMultiplicity_iff (monic_X_pow_sub_one (R := K)
      (Nat.ne_of_gt hn)).ne_zero).mp (show 2 ≤ _ from h)
  have hi : Function.Injective (fun ω : K => algebraMap K L ω * a) :=
    fun _ _ h => (algebraMap K L).injective (mul_right_cancel₀ ha h)
  have := splitting_field hn hroots ha hgen hc
  apply IsGalois.of_separable_splitting_field (p := X ^ n - C c)
  rw [← separable_map (algebraMap K L), ← nodup_roots_iff_of_splits
    (map_ne_zero (monic_X_pow_sub_C c (Nat.ne_of_gt hn)).ne_zero) (IsSplittingField.splits L _),
    binomial_factors hn hroots ha hc]
  have hr := roots_multiset_prod_X_sub_C ((X ^ n - 1 : K[X]).roots.map
    (fun ω => algebraMap K L ω * a))
  simp only [Multiset.map_map, Function.comp_def] at hr
  rw [hr]
  exact hd.map hi

end

section
variable {F : Type u} {E : Type v} [Field F] [Field E] [Algebra F E]
    {K L : IntermediateField F E} (hKL : K ≤ L)

/-- fld.radical.step-quotient-abelian.proof, step 1. Transport the minimal polynomial root in both directions. -/
theorem stable (hN : Normal K (extendScalars hKL)) :
    ∀ σ ∈ K.fixingSubgroup, L.map (σ : E →ₐ[F] E) = L := by
  let T := extendScalars hKL
  have keep (σ : Gal(E/F)) (hs : σ ∈ K.fixingSubgroup) (x : E) (hx : x ∈ L) :
      σ x ∈ L := by
    let y : T := ⟨x, hx⟩
    let g : Gal(E/K) := K.fixingSubgroupEquiv ⟨σ, hs⟩
    have hr : g (T.val y) ∈ (minpoly K y).rootSet E := by
      rw [mem_rootSet, aeval_algHom_apply, aeval_algHom_apply, minpoly.aeval,
        map_zero, map_zero]
      exact ⟨minpoly.ne_zero (Algebra.IsIntegral.isIntegral y), rfl⟩
    rw [← (hN.splits y).image_rootSet T.val] at hr
    obtain ⟨z, _, hz⟩ := hr
    change (z : E) = σ x at hz
    rw [← hz]
    exact z.property
  intro σ hs
  ext x
  rw [mem_map]
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact keep σ hs y hy
  · intro hx
    exact ⟨σ⁻¹ x, keep σ⁻¹ (K.fixingSubgroup.inv_mem hs) x hx, σ.apply_symm_apply x⟩

/-- fld.radical.step-quotient-abelian.proof, step 2. Restrict both the forward and inverse maps. -/
theorem restrict (hs : ∀ σ ∈ K.fixingSubgroup, L.map (σ : E →ₐ[F] E) = L) :
    ∃ r : K.fixingSubgroup →* Gal(extendScalars hKL/K),
      ∀ σ (x : extendScalars hKL), (r σ x : E) = (σ : Gal(E/F)) x := by
  let T := extendScalars hKL
  have keep (σ : K.fixingSubgroup) (x : T) : (σ : Gal(E/F)) x ∈ T := by
    change (σ : Gal(E/F)) x ∈ L
    rw [← hs σ σ.property]
    exact mem_map _ |>.mpr ⟨x, x.property, rfl⟩
  let f (σ : K.fixingSubgroup) : Gal(T/K) :=
    { toFun := fun x => ⟨σ.val x, keep σ x⟩
      invFun := fun x => ⟨σ.val⁻¹ x, keep σ⁻¹ x⟩
      left_inv := fun x => Subtype.ext (σ.val.symm_apply_apply x)
      right_inv := fun x => Subtype.ext (σ.val.apply_symm_apply x)
      map_mul' := fun x y => Subtype.ext (map_mul σ.val (x : E) (y : E))
      map_add' := fun x y => Subtype.ext (map_add σ.val (x : E) (y : E))
      map_smul' := by
        intro k x
        apply Subtype.ext
        change σ.val ((k : E) * (x : E)) = (k : E) * σ.val x
        rw [map_mul, (K.mem_fixingSubgroup_iff _).mp σ.property k k.property] }
  exact ⟨⟨⟨f, by ext; rfl⟩, by intros; ext; rfl⟩, fun _ _ => rfl⟩

/-- fld.radical.step-quotient-abelian.proof, step 3. Identify the kernel by pointwise fixation. -/
theorem restrict_ker (r : K.fixingSubgroup →* Gal(extendScalars hKL/K))
    (hr : ∀ σ (x : extendScalars hKL), (r σ x : E) = (σ : Gal(E/F)) x) :
    r.ker = L.fixingSubgroup.subgroupOf K.fixingSubgroup := by
  ext σ
  change r σ = 1 ↔ σ.val ∈ L.fixingSubgroup
  rw [L.mem_fixingSubgroup_iff]
  constructor
  · intro he x hx
    exact (hr σ ⟨x, hx⟩).symm.trans (by rw [he]; rfl)
  · intro he
    apply AlgEquiv.ext
    intro x
    exact Subtype.ext ((hr σ x).trans (he x x.property))

/-- fld.radical.step-quotient-abelian.proof, step 3. Transport the kernel lift to the identified subgroup. -/
theorem descend {G H : Type*} [Group G] [Group H] (r : G →* H) (N : Subgroup G)
    (he : r.ker = N) : ∃ _hN : N.Normal, ∃ ρ : G ⧸ N →* H,
      (∀ σ, ρ (QuotientGroup.mk σ) = r σ) ∧ Function.Injective ρ := by
  subst N
  exact ⟨MonoidHom.normal_ker r, QuotientGroup.kerLift r, QuotientGroup.kerLift_mk r,
    QuotientGroup.kerLift_injective r⟩

/-- fld.radical.step-quotient-abelian.proof, step 4. Reflect commutativity of the step group. -/
theorem quotient_abelian {G H : Type*} [Group G] [Group H] (ρ : G →* H)
    (hi : Function.Injective ρ) (hc : ∀ x y : H, x * y = y * x) (s t : G) : s * t = t * s := by
  apply hi
  rw [map_mul, map_mul, hc]

/-- fld.radical.step-quotient-abelian.proof, step 5. The smaller minimal polynomial divides the transported one. -/
theorem normal_over_middle (K : IntermediateField F E) (h : Normal F E) : Normal K E := by
  have : Algebra.IsAlgebraic K E :=
    ⟨fun x => (show IsIntegral K x from (Algebra.IsIntegral.isIntegral (R := F) x).tower_top).isAlgebraic⟩
  constructor
  intro x
  apply (h.splits x).of_dvd (map_ne_zero (minpoly.ne_zero (Algebra.IsIntegral.isIntegral x)))
  have hd := Polynomial.map_dvd (algebraMap K E) (minpoly.dvd_map_of_isScalarTower F K x)
  rwa [Polynomial.map_map, ← IsScalarTower.algebraMap_eq F K E] at hd

/-- fld.radical.step-quotient-abelian.proof, step 5. Extend and compare values on the intermediate field. -/
theorem restrict_surjective (hN : Normal K (extendScalars hKL))
    (r : K.fixingSubgroup →* Gal(extendScalars hKL/K))
    (hr : ∀ σ (x : extendScalars hKL), (r σ x : E) = (σ : Gal(E/F)) x)
    (h : Normal F E) : Function.Surjective r := by
  have := normal_over_middle K h
  intro τ
  obtain ⟨σ, rfl⟩ := AlgEquiv.restrictNormalHom_surjective (F := K) (K₁ := extendScalars hKL) E τ
  refine ⟨K.fixingSubgroupEquiv.symm σ, ?_⟩
  apply AlgEquiv.ext
  intro x
  exact Subtype.ext ((hr _ x).trans (AlgEquiv.restrictNormal_apply _ σ x).symm)

/-- fld.radical.step-quotient-abelian.proof, trivial case. All representatives fix the same field. -/
theorem trivial_step (he : L = K) :
    L.fixingSubgroup = K.fixingSubgroup ∧
    ∀ s : K.fixingSubgroup ⧸ L.fixingSubgroup.subgroupOf K.fixingSubgroup, s = QuotientGroup.mk (1 : K.fixingSubgroup) := by
  subst L
  refine ⟨rfl, ?_⟩
  rw [Subgroup.subgroupOf_self]
  intro s
  induction s using QuotientGroup.induction_on with
  | _ σ => exact (QuotientGroup.eq_one_iff (N := ⊤) σ).mpr (Subgroup.mem_top σ)

end

/-- fld.radical.step-embeds-in-roots-of-unity, steps 1–7 and the trivial step. -/
theorem step {K : Type u} {L : Type v} [Field K] [Field L] [Algebra K L]
    (n : ℕ) (hn : 1 ≤ n) (hroots : (X ^ n - 1 : K[X]).Splits)
    (a : L) (hgen : K⟮a⟯ = ⊤) (hpow : a ^ n ∈ (algebraMap K L).range) :
    Normal K L ∧
    (a ≠ 0 → ∃ χ : Gal(L/K) →* rootsOfUnity n K, Function.Injective χ ∧
      ∀ σ, algebraMap K L (((χ σ : Kˣ)) : K) = σ a / a) ∧
    (∀ σ τ : Gal(L/K), σ * τ = τ * σ) ∧
    ((n : K) ≠ 0 → Algebra.IsSeparable K L ∧ IsGalois K L) ∧
    (a ∈ (algebraMap K L).range → (⊥ : IntermediateField K L) = ⊤ ∧ ∀ σ : Gal(L/K), σ = 1) := by
  have emb (ha : a ≠ 0) : ∃ χ : Gal(L/K) →* rootsOfUnity n K, Function.Injective χ ∧
      ∀ σ, algebraMap K L ((χ σ : Kˣ) : K) = σ a / a := by
    choose f hf using factor_is_root hn hroots ha hpow
    have hm := factor_mul ha f hf
    let χ : Gal(L/K) →* rootsOfUnity n K :=
      { toFun := f
        map_one' := mul_left_cancel (show f 1 * f 1 = f 1 * 1 by rw [← hm, one_mul, mul_one])
        map_mul' := hm }
    exact ⟨χ, factor_injective ha hgen χ hf, hf⟩
  refine ⟨step_normal hn hroots hgen hpow, emb, ?_, step_galois hn hroots hgen hpow, ?_⟩
  · by_cases ha : a = 0
    · have h := (base_generator hgen ⟨0, by simp [ha]⟩).2.1
      intro σ τ
      rw [h σ, h τ]
    obtain ⟨χ, hi, _⟩ := emb ha
    exact step_abelian χ hi
  · intro ha
    have h := base_generator hgen ha
    exact ⟨h.1, h.2.1⟩

/-- fld.radical.step-quotient-abelian, steps 1–5. Only surjectivity needs a normal top. -/
theorem step_quotient {F : Type u} {E : Type v} [Field F] [Field E] [Algebra F E]
    (K L : IntermediateField F E) (hKL : K ≤ L) (n : ℕ) (hn : 1 ≤ n)
    (hroots : (X ^ n - 1 : K[X]).Splits) (a : E) (hpow : a ^ n ∈ K)
    (hgen : L = (K⟮a⟯ : IntermediateField K E).restrictScalars F) :
    (∀ σ ∈ K.fixingSubgroup, L.map (σ : E →ₐ[F] E) = L) ∧
    (∃ _hN : (L.fixingSubgroup.subgroupOf K.fixingSubgroup).Normal,
    ∃ ρ : (K.fixingSubgroup ⧸ L.fixingSubgroup.subgroupOf K.fixingSubgroup) →*
        Gal(extendScalars hKL/K),
      (∀ (σ : K.fixingSubgroup) (x : extendScalars hKL),
        ((ρ (QuotientGroup.mk σ) x : extendScalars hKL) : E) = (σ : Gal(E/F)) x) ∧
      Function.Injective ρ ∧
      (∀ s t : K.fixingSubgroup ⧸ L.fixingSubgroup.subgroupOf K.fixingSubgroup,
        s * t = t * s) ∧
      (Normal F E → Function.Bijective ρ)) ∧
    (L = K → L.fixingSubgroup = K.fixingSubgroup ∧
      ∀ s : K.fixingSubgroup ⧸ L.fixingSubgroup.subgroupOf K.fixingSubgroup,
        s = QuotientGroup.mk (1 : K.fixingSubgroup)) := by
  let T := extendScalars hKL
  have ht : T = K⟮a⟯ := by
    ext x
    change x ∈ L ↔ x ∈ K⟮a⟯
    rw [hgen]
    rfl
  let b : T := ⟨a, by rw [ht]; exact mem_adjoin_simple_self _ _⟩
  have hb : K⟮b⟯ = ⊤ := by
    apply IntermediateField.map_injective T.val
    rw [adjoin_map, Set.image_singleton]
    change K⟮a⟯ = _
    rw [← ht]
    ext x
    rw [mem_map]
    exact ⟨fun hx => ⟨⟨x, hx⟩, mem_top, rfl⟩, by rintro ⟨y, _, rfl⟩; exact y.property⟩
  have hp : b ^ n ∈ (algebraMap K T).range := ⟨⟨a ^ n, hpow⟩, Subtype.ext rfl⟩
  have result := step n hn hroots b hb hp
  have hs := stable hKL result.1
  obtain ⟨r, hr⟩ := restrict hKL hs
  obtain ⟨hN, ρ, hρ, hi⟩ := descend r _ (restrict_ker hKL r hr)
  refine ⟨hs, ⟨hN, ρ, ?_, hi, ?_, ?_⟩, trivial_step⟩
  · intro σ x
    rw [hρ, hr]
  · exact quotient_abelian ρ hi result.2.2.1
  · intro h
    refine ⟨hi, fun τ => ?_⟩
    obtain ⟨σ, hσ⟩ := restrict_surjective hKL result.1 r hr h τ
    exact ⟨QuotientGroup.mk σ, (hρ σ).trans hσ⟩

end Arche.RadicalStep
