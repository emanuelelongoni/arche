import Arche.Lessons.Dimension.Height
import Arche.Lessons.Dimension.NagataRing

/-!
Nagata's ring is Noetherian and has infinite dimension.
-/

namespace Arche.Lessons.Dimension.FalseFinite
open MvPolynomial NagataRing

-- These instances of Mathlib find that a field is a Noetherian ring by way of its height theorem.
attribute [-instance] IsRegularLocalRing.instOfIsLocalRingOfIsDomainOfIsPrincipalIdealRing
attribute [-instance] instIsRegularRingOfIsDedekindDomain
attribute [-instance] Ideal.finiteHeight_of_isNoetherianRing
attribute [-instance] instFiniteRingKrullDimOfIsLocalRing

universe u
variable {K : Type u} [Field K]

/-! ### `R` is Noetherian -/

/-- If each element of `Q` is a value of `φ` up to a unit, ideals of `Q` come from ideals of `T`. -/
lemma noetherian_of_values {T Q : Type*} [CommRing T] [CommRing Q] [IsNoetherianRing T] (φ : T →+* Q)
    (h : ∀ q, ∃ c, IsUnit c ∧ ∃ t, φ t = q * c) : IsNoetherianRing Q := by
  refine isNoetherianRing_iff_ideal_fg _ |>.mpr fun J => ?_
  have : J = (J.comap φ).map φ := by
    refine le_antisymm (fun q hq => ?_) Ideal.map_comap_le
    obtain ⟨c, hc, t, ht⟩ := h q
    refine (Ideal.mul_unit_mem_iff_mem _ hc).mp ?_
    rw [← ht]
    exact Ideal.mem_map_of_mem φ (Ideal.mem_comap.mpr (ht ▸ J.mul_mem_right _ hq))
  rw [this]
  exact Ideal.FG.map (IsNoetherian.noetherian (J.comap φ)) φ

/-- The variables outside the group `i`. -/
abbrev Other (i : ℕ) := {v : Var // v.1 ≠ i}

/-- A nonzero polynomial in the other variables does not lie in `P i`. -/
lemma other_notMem {i : ℕ} {d : MvPolynomial (Other i) K} (hd : d ≠ 0) :
    rename Subtype.val d ∉ P K i := by
  classical
  intro h
  rw [P, span_X_image_eq_ker_aeval_ite_mem, RingHom.mem_ker] at h
  change aeval _ (rename Subtype.val d) = 0 at h
  rw [aeval_rename, show (fun v : Var => if v ∈ {v : Var | v.1 = i}ᶜ then
    (X v : MvPolynomial Var K) else 0) ∘ (Subtype.val : Other i → Var) = X ∘ Subtype.val by
      funext v; simp [v.2]] at h
  exact hd (rename_injective _ Subtype.val_injective (by
    rw [map_zero, ← h]
    exact DFunLike.congr_fun
      (by ext v; simp : rename Subtype.val = aeval (R := K) (X ∘ Subtype.val)) d))

/-- The localisation of `R` at `U⁻¹ P i` is Noetherian, since its elements are fractions of
polynomials in the `i + 1` variables of the group over the field of the rational functions in the
other variables. -/
theorem local_noetherian (i : ℕ) : IsNoetherianRing (Localization.AtPrime (m K i)) := by
  let D := MvPolynomial (Other i) K
  let F := FractionRing D
  let Q := Localization.AtPrime (m K i)
  let α : MvPolynomial Var K →+* Q := (algebraMap (R K) Q).comp (algebraMap _ (R K))
  have unit {f : MvPolynomial Var K} (hf : f ∉ P K i) : IsUnit (α f) :=
    IsLocalization.map_units Q (⟨_, fun h => hf (mem_m.mp h)⟩ : (m K i).primeCompl)
  let β : D →+* Q := α.comp (rename Subtype.val).toRingHom
  have hβ (d : nonZeroDivisors D) : IsUnit (β d) := unit (other_notMem (nonZeroDivisors.ne_zero d.2))
  let φ : MvPolynomial (Fin (i + 1)) F →+* Q :=
    eval₂Hom (IsLocalization.lift (S := F) hβ) fun j => α (X ⟨i, j⟩)
  have φC (d : D) : φ (C (algebraMap D F d)) = α (rename Subtype.val d) := by
    simp only [φ, coe_eval₂Hom, eval₂_C, IsLocalization.lift_eq]; rfl
  have values (f : MvPolynomial Var K) : ∃ t, φ t = α f := by
    induction f using MvPolynomial.induction_on with
    | C a => exact ⟨_, (φC (C a)).trans (by rw [rename_C])⟩
    | add f g hf hg =>
      obtain ⟨s, hs⟩ := hf
      obtain ⟨t, ht⟩ := hg
      exact ⟨s + t, by rw [map_add, map_add, hs, ht]⟩
    | mul_X f v hf =>
      obtain ⟨s, hs⟩ := hf
      obtain ⟨t, ht⟩ : ∃ t, φ t = α (X v) := by
        by_cases hv : v.1 = i
        · obtain ⟨j, k⟩ := v
          obtain rfl : j = i := hv
          exact ⟨X k, by simp [φ]⟩
        · exact ⟨_, (φC (X ⟨v, hv⟩)).trans (by rw [rename_X])⟩
      exact ⟨s * t, by rw [map_mul, map_mul, hs, ht]⟩
  refine noetherian_of_values (Q := Localization.AtPrime (m K i)) φ fun q => ?_
  obtain ⟨⟨r, s⟩, hs⟩ := IsLocalization.surj (m K i).primeCompl q
  obtain ⟨⟨a, w⟩, hw⟩ := IsLocalization.surj (U K) r
  obtain ⟨t, ht⟩ := values a
  refine ⟨algebraMap (R K) Q s * α w, (IsLocalization.map_units Q s).mul (unit (w.2 i)), t, ?_⟩
  rw [ht, ← mul_assoc, hs]
  exact (congrArg (algebraMap (R K) Q) hw.symm).trans (map_mul _ _ _)

/-- Only finitely many maximal ideals contain a nonzero element of `R`. -/
lemma finite_m {f : R K} (hf : f ≠ 0) : {i | f ∈ m K i}.Finite := by
  obtain ⟨⟨a, w⟩, hw⟩ := IsLocalization.surj (U K) f
  have ne : a ≠ 0 := by
    rintro rfl
    rw [map_zero] at hw
    exact hf ((IsLocalization.map_units (R K) w).mul_left_eq_zero.mp hw)
  refine (finite_P ne).subset fun i hi => ?_
  exact mem_m.mp (hw ▸ (m K i).mul_mem_right _ hi)

theorem noetherian : IsNoetherianRing (R K) := by
  classical
  refine isNoetherianRing_iff_ideal_fg _ |>.mpr fun I => ?_
  by_cases bot : I = ⊥
  · rw [bot]; exact Submodule.fg_bot
  obtain ⟨f, fI, ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot bot
  -- Finitely many elements of `I` generate `I` in the localisation at `m i`.
  have gens (i : ℕ) : ∃ t : Finset (R K), (t : Set (R K)) ⊆ I ∧
      I.map (algebraMap (R K) (Localization.AtPrime (m K i))) ≤
        (Ideal.span (t : Set (R K))).map (algebraMap (R K) (Localization.AtPrime (m K i))) := by
    have := local_noetherian (K := K) i
    obtain ⟨s, sub, eq⟩ := (Submodule.fg_span_iff_fg_span_finset_subset _).mp (IsNoetherian.noetherian
      (I.map (algebraMap (R K) (Localization.AtPrime (m K i)))))
    obtain ⟨t, ht, rfl⟩ := Finset.subset_set_image_iff.mp sub
    refine ⟨t, ht, ?_⟩
    rw [Ideal.map_span, ← Finset.coe_image]
    exact eq.le
  choose t tI ht using gens
  let G : Finset (R K) := insert f ((finite_m ne).toFinset.biUnion t)
  refine ⟨G, le_antisymm ?_ ?_⟩
  · refine Submodule.span_le.mpr fun g hg => ?_
    obtain rfl | hg := Finset.mem_insert.mp hg
    · exact fI
    · obtain ⟨i, -, hg⟩ := Finset.mem_biUnion.mp hg
      exact tI i hg
  · refine Ideal.le_of_localization_maximal fun M hM => ?_
    obtain ⟨i, rfl⟩ := (maximal_iff M).mp hM
    by_cases hi : f ∈ m K i
    · refine (ht i).trans (Ideal.map_mono (Ideal.span_mono fun g hg => ?_))
      exact Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr
        ⟨i, (finite_m ne).mem_toFinset.mpr hi, hg⟩)
    · have : Ideal.map (algebraMap (R K) (Localization.AtPrime (m K i))) (Ideal.span G) = ⊤ :=
        Ideal.eq_top_of_isUnit_mem _
          (Ideal.mem_map_of_mem _ (Ideal.subset_span (Finset.mem_insert_self _ _)))
          (IsLocalization.map_units _ (⟨f, hi⟩ : (m K i).primeCompl))
      exact le_top.trans this.ge

/-! ### The dimension is infinite -/

/-- The ideal generated by the first `j` variables of the group `i`. -/
noncomputable def chain (K : Type u) [Field K] (i j : ℕ) : Ideal (MvPolynomial Var K) :=
  Ideal.span (X '' {v : Var | v.1 = i ∧ v.2.val < j})

lemma chain_le (i j : ℕ) : chain K i j ≤ P K i :=
  Ideal.span_mono (Set.image_mono fun _ h => h.1)

lemma le_height (i j : ℕ) (hj : j ≤ i + 1) :
    (j : ℕ∞) ≤ ((chain K i j).map (algebraMap _ (R K))).height := by
  induction j with
  | zero => simp
  | succ j ih =>
    have e (j) := extend (K := K) (Q := chain K i j) (span_X_image_isPrime _) (chain_le i j)
    have := (e j).1
    have := (e (j + 1)).1
    have le : chain K i j ≤ chain K i (j + 1) :=
      Ideal.span_mono (Set.image_mono fun _ h => ⟨h.1, h.2.trans (Nat.lt_succ_self j)⟩)
    have lt : (chain K i j).map (algebraMap _ (R K)) <
        (chain K i (j + 1)).map (algebraMap _ (R K)) := by
      refine lt_of_le_of_ne (Ideal.map_mono le) fun eq => ?_
      have eq := congrArg (Ideal.comap (algebraMap (MvPolynomial Var K) (R K))) eq
      rw [(e j).2, (e (j + 1)).2] at eq
      have mem : (X ⟨i, ⟨j, by omega⟩⟩ : MvPolynomial Var K) ∈ chain K i (j + 1) :=
        X_mem.mpr ⟨rfl, Nat.lt_succ_self j⟩
      rw [← eq] at mem
      exact lt_irrefl _ (X_mem.mp mem).2
    rw [Nat.cast_succ]
    exact (add_le_add_left (ih (by omega)) 1).trans (Ideal.height_add_one_le_of_lt_of_isPrime lt)

/-- The maximal ideal that belongs to the group with `i + 1` variables has the height `i + 1`. -/
theorem height_m (i : ℕ) : (m K i).height = (i + 1 : ℕ) := by
  have := noetherian (K := K)
  apply le_antisymm
  · refine Height.height_le (i + 1) (fun j => algebraMap (MvPolynomial Var K) (R K) (X ⟨i, j⟩)) _ ?_
    have eq : m K i = Ideal.span (Set.range fun j : Fin (i + 1) =>
        algebraMap (MvPolynomial Var K) (R K) (X ⟨i, j⟩)) := by
      rw [m, P, Ideal.map_span]
      congr 1
      ext r
      constructor
      · rintro ⟨_, ⟨⟨j, k⟩, rfl : j = i, rfl⟩, rfl⟩
        exact ⟨k, rfl⟩
      · rintro ⟨k, rfl⟩
        exact ⟨_, ⟨⟨i, k⟩, rfl, rfl⟩, rfl⟩
    rw [← eq]
    exact ⟨⟨inferInstance, le_rfl⟩, fun _ h _ => h.2⟩
  · have : m K i = (chain K i (i + 1)).map (algebraMap _ (R K)) := by
      rw [m, P, chain]
      congr 4
      ext v
      refine ⟨fun h => ⟨h, ?_⟩, fun h => h.1⟩
      obtain ⟨j, k⟩ := v
      obtain rfl : j = i := h
      exact k.2
    rw [this]
    exact le_height i (i + 1) le_rfl

theorem dim_top : ringKrullDim (R K) = ⊤ :=
  Ideal.ringKrullDim_eq_top_iff.mpr fun n => ⟨m K n, (inferInstance : (m K n).IsPrime).ne_top, by
    rw [height_m]; exact_mod_cast Nat.le_succ n⟩

/-! ### What is true -/

/-- A Noetherian ring with only finitely many maximal ideals has finite dimension. -/
theorem finite_dimension {A : Type u} [CommRing A] [IsNoetherianRing A]
    (fin : {M : Ideal A | M.IsMaximal}.Finite) : ringKrullDim A < ⊤ := by
  have each (M : Ideal A) : ∃ n : ℕ, M.IsMaximal → M.height ≤ n := by
    by_cases hM : M.IsMaximal
    · obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.mp (Height.height_ne_top M hM.isPrime)
      exact ⟨n, fun _ => hn.ge⟩
    · exact ⟨0, fun h => (hM h).elim⟩
  choose n hn using each
  refine lt_of_le_of_lt ((ringKrullDim_le_iff_isMaximal_height_le
    ((∑ M ∈ fin.toFinset, n M : ℕ) : WithBot ℕ∞)).mpr fun M hM => ?_)
    (WithBot.coe_lt_coe.mpr (ENat.natCast_lt_top _))
  have := (hn M hM).trans (Nat.cast_le.mpr (Finset.single_le_sum (f := n) (fun _ _ => Nat.zero_le _)
    (fin.mem_toFinset.mpr hM)))
  exact_mod_cast this

/-- ring.dimension.false-finite.witness: the claim is false; for each field `K` the ring `R` is
Noetherian, its maximal ideals are the `U⁻¹ P i`, their heights are `1, 2, 3, ...`, and its dimension
is infinite; but a Noetherian ring with finitely many maximal ideals has finite dimension. -/
theorem false_finite :
    (¬ ∀ (A : Type u) [CommRing A] [IsNoetherianRing A], ringKrullDim A < ⊤) ∧
    (∀ (K : Type u) [Field K], IsNoetherianRing (R K) ∧
      (∀ J : Ideal (R K), J.IsMaximal ↔ ∃ i, J = (P K i).map (algebraMap _ (R K))) ∧
      (∀ i, ((P K i).map (algebraMap _ (R K))).height = (i + 1 : ℕ)) ∧ ringKrullDim (R K) = ⊤) ∧
    ∀ (A : Type u) [CommRing A] [IsNoetherianRing A], {M : Ideal A | M.IsMaximal}.Finite →
      ringKrullDim A < ⊤ := by
  refine ⟨fun h => ?_, fun K _ => ⟨noetherian, maximal_iff, height_m, dim_top⟩,
    fun A _ _ => finite_dimension⟩
  have := noetherian (K := ULift.{u} ℚ)
  exact (h (R (ULift.{u} ℚ))).ne dim_top

end Arche.Lessons.Dimension.FalseFinite
