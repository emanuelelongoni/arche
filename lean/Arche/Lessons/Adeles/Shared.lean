import Mathlib.NumberTheory.NumberField.AdeleRing
import Mathlib.NumberTheory.NumberField.ProductFormula
import Mathlib.Tactic

/-!
# Common definitions for the adeles

The adele ring is Mathlib's `𝔸[K]`, the product of the completions at the infinite places and of
the restricted product of the completions at the finite places. This file holds the description of
its open and compact boxes, the normalised absolute values, the absolute value of an idele, and
the group of the ideles of absolute value one.
-/

open Set Filter Topology IsDedekindDomain NumberField
open scoped RestrictedProduct NumberField.AdeleRing
noncomputable section
namespace Arche.Lessons.Adeles.Shared

section Boxes
variable {ι : Type*} {R : ι → Type*} [∀ i, TopologicalSpace (R i)] {A : ∀ i, Set (R i)}

/-- Every neighbourhood in a restricted product contains a box: arbitrary neighbourhoods at
finitely many indices, and the given open sets at the others. -/
theorem exists_box (hA : ∀ i, IsOpen (A i)) (a : Πʳ i, [R i, A i]) {U : Set (Πʳ i, [R i, A i])}
    (hU : U ∈ 𝓝 a) :
    ∃ T : Finset ι, ∃ V : ∀ i, Set (R i), (∀ i, V i ∈ 𝓝 (a i)) ∧ (∀ i ∉ T, a i ∈ A i) ∧
      ∀ b : Πʳ i, [R i, A i], (∀ i ∈ T, b i ∈ V i) → (∀ i ∉ T, b i ∈ A i) → b ∈ U := by
  classical
  let S : Set ι := {i | a i ∈ A i}
  have hS : cofinite ≤ 𝓟 S := le_principal_iff.2 a.2
  obtain ⟨a', ha'⟩ : a ∈ range (RestrictedProduct.inclusion R A hS) := by
    rw [RestrictedProduct.range_inclusion]
    exact mem_principal_self S
  rw [← ha', RestrictedProduct.nhds_eq_map_inclusion hA hS, mem_map,
    (RestrictedProduct.isEmbedding_coe_of_principal (R := R) (A := A)).nhds_eq_comap, mem_comap]
    at hU
  obtain ⟨W, hW, hWU⟩ := hU
  rw [nhds_pi, Filter.mem_pi'] at hW
  obtain ⟨I, V, hV, hVW⟩ := hW
  have haa (i) : a' i = a i := by rw [← ha']; rfl
  have fin : Sᶜ.Finite := a.2
  refine ⟨I ∪ fin.toFinset, fun i => if i ∈ S then V i ∩ A i else V i, fun i => ?_,
    fun i hi => ?_, fun b hb hb' => ?_⟩
  · have := hV i
    rw [haa i] at this
    change (if i ∈ S then V i ∩ A i else V i) ∈ _
    by_cases h : i ∈ S
    · simpa only [h, ite_true] using inter_mem this ((hA i).mem_nhds h)
    · simpa only [h, ite_false] using this
  · by_contra h
    exact hi (Finset.mem_union_right _ (fin.mem_toFinset.2 h))
  · have bS : ∀ i ∈ S, b i ∈ A i := fun i hi => by
      by_cases h : i ∈ I ∪ fin.toFinset
      · have : b i ∈ if i ∈ S then V i ∩ A i else V i := hb i h
        rw [ite_eq_left hi] at this
        exact this.2
      · exact hb' i h
    obtain ⟨b', hb''⟩ : b ∈ range (RestrictedProduct.inclusion R A hS) := by
      rw [RestrictedProduct.range_inclusion]
      exact mem_principal.2 bS
    rw [← hb'']
    refine hWU (hVW fun i hi => ?_)
    have h1 : b i ∈ if i ∈ S then V i ∩ A i else V i := hb i (Finset.mem_union_left _ hi)
    have h2 : b' i = b i := by rw [← hb'']; rfl
    change b' i ∈ V i
    rw [h2]
    by_cases h : i ∈ S
    · rw [ite_eq_left h] at h1; exact h1.1
    · rw [ite_eq_right h] at h1; exact h1

/-- In `exists_box` the finite set may be taken as large as one likes. -/
theorem exists_box_of_subset (hA : ∀ i, IsOpen (A i)) (a : Πʳ i, [R i, A i])
    {U : Set (Πʳ i, [R i, A i])} (hU : U ∈ 𝓝 a) (T₀ : Finset ι) :
    ∃ T : Finset ι, T₀ ⊆ T ∧ ∃ V : ∀ i, Set (R i), (∀ i, V i ∈ 𝓝 (a i)) ∧
      (∀ i ∉ T, a i ∈ A i) ∧
      ∀ b : Πʳ i, [R i, A i], (∀ i ∈ T, b i ∈ V i) → (∀ i ∉ T, b i ∈ A i) → b ∈ U := by
  classical
  obtain ⟨T, V, hV, ha, hb⟩ := exists_box hA a hU
  refine ⟨T ∪ T₀, Finset.subset_union_right, fun i => {x | i ∈ T → x ∈ V i} ∩ {x | i ∉ T → x ∈ A i},
    fun i => ?_, fun i hi => ha i fun h => hi (Finset.mem_union_left _ h), fun b h1 h2 => ?_⟩
  · by_cases h : i ∈ T
    · filter_upwards [hV i] with x hx using ⟨fun _ => hx, fun h' => absurd h h'⟩
    · filter_upwards [(hA i).mem_nhds (ha i h)] with x hx using ⟨fun h' => absurd h' h, fun _ => hx⟩
  · refine hb b (fun i hi => (h1 i (Finset.mem_union_left _ hi)).1 hi) fun i hi => ?_
    by_cases h : i ∈ T₀
    · exact (h1 i (Finset.mem_union_right _ h)).2 hi
    · exact h2 i fun h' => (Finset.mem_union.1 h').elim hi h

/-- A box with neighbourhoods at finitely many indices is a neighbourhood. -/
theorem box_mem_nhds (hA : ∀ i, IsOpen (A i)) (a : Πʳ i, [R i, A i]) (T : Finset ι)
    (V : ∀ i, Set (R i)) (hV : ∀ i ∈ T, V i ∈ 𝓝 (a i)) (ha : ∀ i ∉ T, a i ∈ A i) :
    {b : Πʳ i, [R i, A i] | (∀ i ∈ T, b i ∈ V i) ∧ ∀ i ∉ T, b i ∈ A i} ∈ 𝓝 a := by
  have h : ∀ᶠ b : Πʳ i, [R i, A i] in 𝓝 a, ∀ i ∈ T, b i ∈ V i :=
    (Filter.eventually_all_finset T).2 fun i hi =>
      (RestrictedProduct.continuous_eval i).continuousAt (hV i hi)
  exact h.and ((RestrictedProduct.isOpen_forall_imp_mem hA (p := (· ∉ T))).mem_nhds ha)

/-- A box with compact sides, almost all of them inside the given open sets, is compact. The
topology of the restricted product is the product topology on such a box. -/
theorem compact_box (C : ∀ i, Set (R i)) (hC : ∀ i, IsCompact (C i))
    (hCA : ∀ᶠ i in cofinite, C i ⊆ A i) : IsCompact {b : Πʳ i, [R i, A i] | ∀ i, b i ∈ C i} := by
  let S : Set ι := {i | C i ⊆ A i}
  have hS : cofinite ≤ 𝓟 S := le_principal_iff.2 hCA
  have emb := RestrictedProduct.isEmbedding_coe_of_principal (R := R) (A := A) (S := S)
  have h1 : IsCompact {b : Πʳ i, [R i, A i]_[𝓟 S] | ∀ i, b i ∈ C i} := by
    rw [emb.isCompact_iff]
    convert isCompact_univ_pi hC
    ext x
    simp only [mem_image, mem_ofPred_eq, mem_univ_pi]
    exact ⟨by rintro ⟨b, hb, rfl⟩; exact hb,
      fun hx => ⟨⟨x, mem_principal.2 fun i hi => hi (hx i)⟩, hx, rfl⟩⟩
  suffices {b : Πʳ i, [R i, A i] | ∀ i, b i ∈ C i} = RestrictedProduct.inclusion R A hS ''
      {b : Πʳ i, [R i, A i]_[𝓟 S] | ∀ i, b i ∈ C i} from
    this ▸ h1.image (RestrictedProduct.continuous_inclusion (R := R) (A := A) hS)
  refine Set.ext fun b => ?_
  simp only [mem_image, mem_ofPred_eq]
  refine ⟨fun hb => ?_, by rintro ⟨b, hb, rfl⟩; exact hb⟩
  exact ⟨⟨b, mem_principal.2 fun i hi => hi (hb i)⟩, hb, rfl⟩

end Boxes

variable {K : Type*} [Field K] [NumberField K]

/-- The finite places: the nonzero prime ideals of the ring of integers. -/
abbrev FinPlace (K : Type*) [Field K] := HeightOneSpectrum (𝓞 K)

/-- The ring `𝒪_v` is the closed unit ball for the normalised absolute value. -/
theorem mem_integers_iff (v : FinPlace K) (x : v.adicCompletion K) :
    x ∈ v.adicCompletionIntegers K ↔ ‖x‖ ≤ 1 := by
  rw [HeightOneSpectrum.mem_adicCompletionIntegers]
  exact Valued.toNormedField.norm_le_one_iff.symm

/-- The normalised absolute value at a finite place satisfies the strong triangle inequality. -/
theorem norm_add_le_max' (v : FinPlace K) (x y : v.adicCompletion K) : ‖x + y‖ ≤ max ‖x‖ ‖y‖ :=
  Valued.isNonarchimedean_norm _ _ x y

theorem coe_sub (v : FinPlace K) (x y : K) :
    ((x - y : K) : v.adicCompletion K) = (x : v.adicCompletion K) - (y : v.adicCompletion K) :=
  map_sub (FinitePlace.embedding v) x y

theorem isOpen_integers (v : FinPlace K) :
    IsOpen (v.adicCompletionIntegers K : Set (v.adicCompletion K)) :=
  Valued.isOpen_valuationSubring _

theorem continuous_inf (v : InfinitePlace K) : Continuous fun x : 𝔸[K] => x.1 v :=
  (continuous_apply v).comp continuous_fst

theorem continuous_fin (v : FinPlace K) : Continuous fun x : 𝔸[K] => x.2 v :=
  (RestrictedProduct.continuous_eval v).comp continuous_snd

/-- To be integral outside of a given set of finite places is an open condition on adeles. -/
theorem isOpen_integral_off (T : Set (FinPlace K)) :
    IsOpen {x : 𝔸[K] | ∀ v ∉ T, x.2 v ∈ v.adicCompletionIntegers K} := by
  have h := RestrictedProduct.isOpen_forall_imp_mem
    (R := fun v : FinPlace K => v.adicCompletion K)
    (A := fun v => (v.adicCompletionIntegers K : Set _)) (isOpen_integers (K := K))
    (p := (· ∉ T))
  exact h.preimage (continuous_snd (X := K∞) (Y := 𝔸ᶠ[K]))

/-- The normalised absolute value at an infinite place: the usual absolute value at a real
place, and its square at a complex one. -/
def absInf (v : InfinitePlace K) (x : v.Completion) : ℝ := ‖x‖ ^ v.mult

/-- The components of an idele are not zero. -/
theorem idele_ne_inf (a : 𝔸[K]ˣ) (v : InfinitePlace K) : a.1.1 v ≠ 0 :=
  (AdeleRing.isUnit_iff.1 a.isUnit).1 v

theorem idele_ne_fin (a : 𝔸[K]ˣ) (v : FinPlace K) : a.1.2 v ≠ 0 :=
  (AdeleRing.isUnit_iff.1 a.isUnit).2.1 v

/-- Almost all components of an idele have the absolute value one. -/
theorem idele_norm_eq_one (a : 𝔸[K]ˣ) : ∀ᶠ v : FinPlace K in cofinite, ‖a.1.2 v‖ = 1 := by
  filter_upwards [(AdeleRing.isUnit_iff.1 a.isUnit).2.2] with v hv
  exact Valued.toNormedField.norm_eq_one_iff.2 hv

/-- The absolute value `|a| = ∏ |a_v|_v` of an idele, over all places. The product over the
finite places has only finitely many factors different from one. -/
def ideleAbs : 𝔸[K]ˣ →* ℝ where
  toFun a := (∏ v, absInf v (a.1.1 v)) * ∏ᶠ v : FinPlace K, ‖a.1.2 v‖
  map_one' := by
    have h (v : FinPlace K) : ‖((1 : 𝔸[K]ˣ) : 𝔸[K]).2 v‖ = 1 := norm_one
    have h' (v : InfinitePlace K) : absInf v (((1 : 𝔸[K]ˣ) : 𝔸[K]).1 v) = 1 := by
      change ‖(1 : v.Completion)‖ ^ _ = 1
      rw [norm_one, one_pow]
    simp only [h, h', finprod_one, Finset.prod_const_one, mul_one]
  map_mul' a b := by
    have s (a : 𝔸[K]ˣ) : (fun v : FinPlace K => ‖a.1.2 v‖).HasFiniteMulSupport :=
      idele_norm_eq_one a
    have h (v : FinPlace K) : ‖(a * b).1.2 v‖ = ‖a.1.2 v‖ * ‖b.1.2 v‖ := norm_mul _ _
    have h' (v : InfinitePlace K) :
        absInf v ((a * b).1.1 v) = absInf v (a.1.1 v) * absInf v (b.1.1 v) := by
      change ‖a.1.1 v * b.1.1 v‖ ^ _ = _
      rw [norm_mul, mul_pow]; rfl
    simp only [h, h', finprod_mul_distrib (s a) (s b), Finset.prod_mul_distrib]
    ring

theorem ideleAbs_apply (a : 𝔸[K]ˣ) :
    ideleAbs a = (∏ v, absInf v (a.1.1 v)) * ∏ᶠ v : FinPlace K, ‖a.1.2 v‖ := rfl

omit [NumberField K] in
theorem norm_coe_inf (v : InfinitePlace K) (x : K) : ‖(x : v.Completion)‖ = v x :=
  AbsoluteValue.Completion.norm_coe _

omit [NumberField K] in
theorem absInf_coe (v : InfinitePlace K) (x : K) :
    absInf v (x : v.Completion) = v x ^ v.mult := by
  rw [absInf, norm_coe_inf]

/-- The components of a number, considered as an adele, are that number. -/
theorem coe_inf (v : InfinitePlace K) (x : K) : (algebraMap K 𝔸[K] x).1 v = (x : v.Completion) :=
  AdeleRing.algebraMap_fst_apply (𝓞 K) K x v

theorem coe_fin (v : FinPlace K) (x : K) :
    (algebraMap K 𝔸[K] x).2 v = (x : v.adicCompletion K) := rfl

/-- A family of nonzero components, almost all of absolute value one, is an idele. -/
theorem exists_idele (x : ∀ v : InfinitePlace K, v.Completion)
    (y : ∀ v : FinPlace K, v.adicCompletion K) (hx : ∀ v, x v ≠ 0) (hy : ∀ v, y v ≠ 0)
    (h1 : ∀ᶠ v in cofinite, ‖y v‖ = 1) :
    ∃ a : 𝔸[K]ˣ, (∀ v, a.1.1 v = x v) ∧ ∀ v, a.1.2 v = y v := by
  let z : 𝔸[K] := (x, ⟨y, h1.mono fun v hv => (mem_integers_iff v _).2 hv.le⟩)
  have hz : IsUnit z := AdeleRing.isUnit_iff.2
    ⟨hx, hy, h1.mono fun v hv => Valued.toNormedField.norm_eq_one_iff.1 hv⟩
  exact ⟨hz.unit, fun v => rfl, fun v => rfl⟩

omit [NumberField K] in
theorem norm_nat_inf (v : InfinitePlace K) (n : ℕ) : ‖((n : K) : v.Completion)‖ = n := by
  rw [norm_coe_inf, ← InfinitePlace.norm_embedding_eq, map_natCast, Complex.norm_natCast]

theorem ideleAbs_pos (a : 𝔸[K]ˣ) : 0 < ideleAbs a :=
  mul_pos (Finset.prod_pos fun v _ => pow_pos (norm_pos_iff.2 (idele_ne_inf a v)) _)
    (finprod_induction (0 < ·) one_pos (fun _ _ => mul_pos)
      fun v => norm_pos_iff.2 (idele_ne_fin a v))

/-- The group `J¹` of the ideles of absolute value one. -/
def J1 (K : Type*) [Field K] [NumberField K] : Subgroup 𝔸[K]ˣ := (ideleAbs (K := K)).ker

theorem mem_J1 {a : 𝔸[K]ˣ} : a ∈ J1 K ↔ ideleAbs a = 1 := Iff.rfl

/-- The principal idele of a number different from zero. -/
abbrev principal : Kˣ →* 𝔸[K]ˣ := IdeleGroup.unitEmbedding (𝓞 K) K

/-- The absolute value is continuous on the ideles. Near a given idele only finitely many
factors differ from one. -/
theorem continuous_ideleAbs : Continuous (ideleAbs : 𝔸[K]ˣ →* ℝ) := by
  refine continuous_iff_continuousAt.2 fun a => ?_
  have fin := (idele_norm_eq_one a)
  let T := (show {v : FinPlace K | ¬ ‖a.1.2 v‖ = 1}.Finite from fin).toFinset
  have hT (v) (hv : v ∉ T) : ‖a.1.2 v‖ = 1 := by
    by_contra h; exact hv ((Set.Finite.mem_toFinset _).2 h)
  have ha' (v) (hv : v ∉ T) : ‖(a⁻¹).1.2 v‖ = 1 := by
    have h : a.1.2 v * (a⁻¹).1.2 v = 1 := congrArg (fun x : 𝔸[K] => x.2 v) a.mul_inv
    have := congrArg norm h
    rwa [norm_mul, hT v hv, one_mul, norm_one] at this
  have n1 : ∀ᶠ b in 𝓝 a, ∀ v ∉ T, b.1.2 v ∈ v.adicCompletionIntegers K :=
    ((isOpen_integral_off (T : Set (FinPlace K))).preimage Units.continuous_val).mem_nhds
      fun v hv => (mem_integers_iff v _).2 (hT v hv).le
  have n2 : ∀ᶠ b in 𝓝 a, ∀ v ∉ T, (b⁻¹).1.2 v ∈ v.adicCompletionIntegers K :=
    ((isOpen_integral_off (T : Set (FinPlace K))).preimage
      Units.continuous_coe_inv).mem_nhds
      fun v hv => (mem_integers_iff v _).2 (ha' v hv).le
  have c1 (v : InfinitePlace K) : Continuous fun b : 𝔸[K]ˣ => absInf v (b.1.1 v) :=
    ((continuous_inf v).comp Units.continuous_val).norm.pow _
  have c2 (v : FinPlace K) : Continuous fun b : 𝔸[K]ˣ => ‖b.1.2 v‖ :=
    ((continuous_fin v).comp Units.continuous_val).norm
  have c : Continuous fun b : 𝔸[K]ˣ => (∏ v, absInf v (b.1.1 v)) * ∏ v ∈ T, ‖b.1.2 v‖ :=
    (continuous_finsetProd _ fun v _ => c1 v).mul (continuous_finsetProd _ fun v _ => c2 v)
  refine c.continuousAt.congr ?_
  filter_upwards [n1, n2] with b h1 h2
  rw [ideleAbs_apply, finprod_eq_prod_of_mulSupport_subset]
  intro v hv
  by_contra hvT
  have h : b.1.2 v * (b⁻¹).1.2 v = 1 := congrArg (fun x : 𝔸[K] => x.2 v) b.mul_inv
  have e := congrArg norm h
  rw [norm_mul, norm_one] at e
  have l1 := (mem_integers_iff v _).1 (h1 v hvT)
  have l2 := (mem_integers_iff v _).1 (h2 v hvT)
  refine hv (le_antisymm l1 ?_)
  nlinarith [norm_nonneg (b.1.2 v), norm_nonneg ((b⁻¹).1.2 v)]

end Arche.Lessons.Adeles.Shared
