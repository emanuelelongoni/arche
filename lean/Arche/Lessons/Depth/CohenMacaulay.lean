import Arche.Lessons.Depth.Depth
import Mathlib.RingTheory.Ideal.KrullsHeightTheorem
import Mathlib.RingTheory.Support
import Mathlib.RingTheory.KrullDimension.NonZeroDivisors
import Mathlib.RingTheory.Localization.AtPrime.Basic

namespace Arche.Lessons.Depth.CohenMacaulay

open Arche.Lessons.Depth.Shared Arche.Lessons.Depth.Depth
open RingTheory.Sequence IsLocalRing Submodule Pointwise

universe u

/-- A summand of a natural number is a natural number. -/
lemma summand {d : WithBot ℕ∞} {k n : ℕ} (h : d + k = n) : ∃ m : ℕ, d = m := by
  cases d with
  | bot => simp at h
  | coe d =>
    cases d with
    | top =>
      have : (⊤ : ℕ∞) + k = n := by exact_mod_cast h
      simp at this
    | coe d => exact ⟨d, rfl⟩

section Rings
variable {R : Type u} [CommRing R]

/-- If below each prime ideal over `J` there is a strictly smaller one over `I`, then every chain
over `J` can be prolonged by one member. -/
lemma prolong {I J : Ideal R} (h : ∀ Q : Ideal R, Q.IsPrime → J ≤ Q →
    ∃ P : Ideal R, P.IsPrime ∧ I ≤ P ∧ P < Q) {n : ℕ}
    (hn : (n : WithBot ℕ∞) ≤ ringKrullDim (R ⧸ J)) :
    ((n + 1 : ℕ) : WithBot ℕ∞) ≤ ringKrullDim (R ⧸ I) := by
  rw [ringKrullDim_quotient, Order.le_krullDim_iff] at hn ⊢
  obtain ⟨l, hl⟩ := hn
  have IJ : ∀ q ∈ PrimeSpectrum.zeroLocus (J : Set R), q ∈ PrimeSpectrum.zeroLocus (I : Set R) := by
    intro q hq
    obtain ⟨P, -, h1, h2⟩ := h q.asIdeal q.2 hq
    exact h1.trans h2.le
  obtain ⟨P, pr, hP, lt⟩ := h l.head.1.asIdeal l.head.1.2 l.head.2
  let l' : LTSeries (PrimeSpectrum.zeroLocus (I : Set R)) :=
    l.map (fun q => ⟨q.1, IJ _ q.2⟩) fun a b h => h
  exact ⟨l'.cons ⟨⟨P, pr⟩, hP⟩ lt, (RelSeries.cons_length _ _ _).trans (congrArg (· + 1) hl)⟩

lemma dim_anti {I J : Ideal R} (h : I ≤ J) : ringKrullDim (R ⧸ J) ≤ ringKrullDim (R ⧸ I) :=
  ringKrullDim_le_of_surjective (Ideal.Quotient.factor h) (Ideal.Quotient.factor_surjective h)

variable [IsLocalRing R] [IsNoetherianRing R]

/-- The dimension of a nonzero quotient of `R` is a natural number. -/
lemma finiteDim {I : Ideal R} (hI : I ≠ ⊤) : ∃ n : ℕ, ringKrullDim (R ⧸ I) = n := by
  have := Ideal.Quotient.nontrivial_iff.mpr hI
  have : IsLocalRing (R ⧸ I) :=
    IsLocalRing.of_surjective' (Ideal.Quotient.mk I) Ideal.Quotient.mk_surjective
  rw [← maximalIdeal_height_eq_ringKrullDim]
  refine ⟨(maximalIdeal (R ⧸ I)).height.toNat, ?_⟩
  exact congrArg _ (ENat.natCast_toNat (Ideal.height_ne_top Ideal.IsPrime.ne_top')).symm

omit [IsNoetherianRing R] in
/-- Minimality of the maximal ideal of `R/I` over an ideal, read in `R`. -/
lemma minimal_iff {I : Ideal R} [IsLocalRing (R ⧸ I)] (K : Ideal (R ⧸ I)) :
    maximalIdeal (R ⧸ I) ∈ K.minimalPrimes ↔
      maximalIdeal R ∈ (K.comap (Ideal.Quotient.mk I)).minimalPrimes := by
  have e : (maximalIdeal (R ⧸ I)).comap (Ideal.Quotient.mk I) = maximalIdeal R :=
    eq_maximalIdeal (Ideal.comap_isMaximal_of_surjective _ Ideal.Quotient.mk_surjective)
  rw [Ideal.comap_minimalPrimes_eq_of_surjective Ideal.Quotient.mk_surjective, ← e]
  exact ((Ideal.comap_injective_of_surjective _ Ideal.Quotient.mk_surjective).mem_set_image).symm

/-- The height theorem, first half: `dim R/I` elements suffice to make the maximal ideal minimal
over `I` and these elements. -/
lemma parameters {I : Ideal R} (hI : I ≠ ⊤) : ∃ s : Finset R,
    (s.card : WithBot ℕ∞) ≤ ringKrullDim (R ⧸ I) ∧
      maximalIdeal R ∈ (I ⊔ Ideal.span (s : Set R)).minimalPrimes := by
  classical
  have := Ideal.Quotient.nontrivial_iff.mpr hI
  have : IsLocalRing (R ⧸ I) :=
    IsLocalRing.of_surjective' (Ideal.Quotient.mk I) Ideal.Quotient.mk_surjective
  obtain ⟨t, ht, card⟩ := (maximalIdeal (R ⧸ I)).exists_finset_card_eq_height_of_isNoetherianRing
  obtain ⟨g, hg⟩ := (Ideal.Quotient.mk_surjective (I := I)).hasRightInverse
  refine ⟨t.image g, ?_, ?_⟩
  · rw [← maximalIdeal_height_eq_ringKrullDim, ← card]
    exact_mod_cast Finset.card_image_le
  · rw [minimal_iff] at ht
    convert ht using 2
    have : Ideal.span (t : Set (R ⧸ I)) =
        (Ideal.span ((t.image g : Finset R) : Set R)).map (Ideal.Quotient.mk I) := by
      rw [Ideal.map_span, Finset.coe_image, ← Set.image_comp]
      simp [hg _]
    rw [this, Ideal.comap_map_of_surjective _ Ideal.Quotient.mk_surjective, sup_comm]
    rw [← RingHom.ker_eq_comap_bot, Ideal.mk_ker]

/-- The height theorem, second half: fewer elements do not suffice. -/
lemma dim_le_card {I : Ideal R} (hI : I ≠ ⊤) (s : Finset R)
    (h : maximalIdeal R ∈ (I ⊔ Ideal.span (s : Set R)).minimalPrimes) :
    ringKrullDim (R ⧸ I) ≤ s.card := by
  classical
  have := Ideal.Quotient.nontrivial_iff.mpr hI
  have : IsLocalRing (R ⧸ I) :=
    IsLocalRing.of_surjective' (Ideal.Quotient.mk I) Ideal.Quotient.mk_surjective
  have h' : maximalIdeal (R ⧸ I) ∈
      (Ideal.span ((s.image (Ideal.Quotient.mk I) : Finset (R ⧸ I)) : Set (R ⧸ I))).minimalPrimes := by
    rw [minimal_iff, Finset.coe_image, ← Ideal.map_span,
      Ideal.comap_map_of_surjective _ Ideal.Quotient.mk_surjective, ← RingHom.ker_eq_comap_bot,
      Ideal.mk_ker, sup_comm]
    exact h
  rw [← maximalIdeal_height_eq_ringKrullDim]
  have := (Ideal.height_le_card_of_mem_minimalPrimes_span_finset h').trans
    (Nat.cast_le.mpr Finset.card_image_le)
  exact_mod_cast this

end Rings

variable {R : Type u} [CommRing R] [IsLocalRing R] [IsNoetherianRing R]
  {M : Type u} [AddCommGroup M] [Module R M] [Module.Finite R M]

omit [IsLocalRing R] [IsNoetherianRing R] [Module.Finite R M] in
lemma ann_ne_top [Nontrivial M] : Module.annihilator R M ≠ ⊤ := by
  rw [Ne, Module.annihilator_eq_top_iff, not_subsingleton_iff_nontrivial]
  infer_instance

omit [Module.Finite R M] in
lemma dim_nat [Nontrivial M] : ∃ n : ℕ, dim R M = n := finiteDim ann_ne_top

omit [IsLocalRing R] [IsNoetherianRing R] [Module.Finite R M] in
lemma ann_le {P : Ideal R} (hP : P ∈ Ass R M) : Module.annihilator R M ≤ P := by
  obtain ⟨-, z, rfl⟩ := hP
  exact fun a ha => mem_ann.mpr (Module.mem_annihilator.mp ha z)

/-- Step 1, the heart: an associated prime ideal `P` of `M` lies strictly inside an associated
prime ideal `Q` of `M/xM`. -/
lemma grow {x : R} (hx : x ∈ maximalIdeal R) (reg : IsSMulRegular M x) {P : Ideal R}
    (hP : P ∈ Ass R M) : ∃ Q ∈ Ass R (QuotSMulTop x M), P < Q := by
  obtain ⟨pr, y, rfl⟩ := hP
  have hy : y ≠ 0 := by
    rintro rfl
    exact pr.ne_top ((Ideal.eq_top_iff_one _).mpr (by simp))
  let N : Submodule R M := torsionBySet R M (ann R y)
  have memN (z : M) : z ∈ N ↔ ∀ a ∈ ann R y, a • z = 0 := by simp [N, mem_torsionBySet_iff]
  have hN : N ≠ ⊥ := fun h => hy ((Submodule.mem_bot R).mp
    (h ▸ (memN y).mpr fun a ha => mem_ann.mp ha))
  have out : ∃ z ∈ N, ∀ w, z ≠ x • w := by
    by_contra! all
    refine hN (nakayama hx N (IsNoetherian.noetherian N) fun z hz => ?_)
    obtain ⟨z', rfl⟩ := all z hz
    refine ⟨z', (memN _).mpr fun a ha => regular_iff.mp reg _ ?_, rfl⟩
    rw [smul_comm]
    exact (memN _).mp hz a ha
  obtain ⟨z, hz, hout⟩ := out
  let v : QuotSMulTop x M := Submodule.Quotient.mk z
  have hv : v ≠ 0 := fun h => (Shared.mk_eq_zero M).mp h |>.elim hout
  obtain ⟨Q, hQ, le⟩ := Associated.largest (R := R) hv
  have xQ : x ∈ Q := le (mem_ann.mpr ((Shared.mk_eq_zero M).mpr ⟨z, rfl⟩))
  refine ⟨Q, hQ, lt_of_le_of_ne (fun a ha => le (mem_ann.mpr ?_)) fun e => ?_⟩
  · rw [← Submodule.Quotient.mk_smul, (memN z).mp hz a ha, Submodule.Quotient.mk_zero]
  · exact hy (regular_iff.mp reg y (mem_ann.mp (e ▸ xQ)))

/-- Step 1. `depth M ≤ dim R/P` for each associated prime ideal, by induction on the depth. -/
lemma depth_le (n : ℕ) : ∀ (M : Type u) [AddCommGroup M] [Module R M] [Module.Finite R M],
    ∀ P ∈ Ass R M, depth R M = n → (n : WithBot ℕ∞) ≤ ringKrullDim (R ⧸ P) := by
  induction n with
  | zero =>
    intro M _ _ _ P hP _
    have := Ideal.Quotient.nontrivial_iff.mpr hP.1.ne_top
    exact ringKrullDim_nonneg_of_nontrivial
  | succ n ih =>
    intro M _ _ _ P hP h
    have : Nontrivial M := by
      by_contra triv
      rw [not_nontrivial_iff_subsingleton] at triv
      obtain ⟨pr, z, rfl⟩ := hP
      exact pr.ne_top ((Ideal.eq_top_iff_one _).mpr (mem_ann.mpr (Subsingleton.elim _ _)))
    obtain ⟨x, hx, reg⟩ := exists_regular (R := R) (M := M) (by omega)
    obtain ⟨Q, hQ, lt⟩ := grow hx reg hP
    have less : depth R (QuotSMulTop x M) = n := by
      have := depth_quot hx reg; omega
    exact prolong (fun Q' _ h => ⟨P, hP.1, le_rfl, lt.trans_le h⟩) (ih _ Q hQ less)

/-- Part (a). -/
lemma partA {P : Ideal R} (hP : P ∈ Ass R M) :
    (depth R M : WithBot ℕ∞) ≤ ringKrullDim (R ⧸ P) ∧ ringKrullDim (R ⧸ P) ≤ dim R M :=
  ⟨depth_le _ M P hP rfl, dim_anti (ann_le hP)⟩

/-- Step 2, part (b). -/
lemma partB [Nontrivial M] (cm : CohenMacaulay R M) :
    (∀ P ∈ Ass R M, ringKrullDim (R ⧸ P) = dim R M) ∧
      Ass R M = (Module.annihilator R M).minimalPrimes := by
  have eq : ∀ P ∈ Ass R M, ringKrullDim (R ⧸ P) = dim R M := fun P hP =>
    le_antisymm (partA hP).2 (cm.symm.le.trans (partA hP).1)
  refine ⟨eq, Set.Subset.antisymm (fun P hP => ?_) fun P => Associated.minimal⟩
  refine ⟨⟨hP.1, ann_le hP⟩, fun P' ⟨pr', le'⟩ PP => ?_⟩
  by_contra no
  have lt : P' < P := lt_of_le_not_ge PP no
  obtain ⟨n, hn⟩ := dim_nat (R := R) (M := M)
  have long := prolong (I := P') (J := P) (fun Q _ h => ⟨P', pr', le_rfl, lt.trans_le h⟩)
    (n := n) (by rw [eq P hP, hn])
  have := long.trans (dim_anti le')
  change _ ≤ dim R M at this
  rw [hn] at this
  have : n + 1 ≤ n := by exact_mod_cast this
  omega

omit [IsLocalRing R] [IsNoetherianRing R] in
/-- Step 3. The prime ideals over `ann (M/xM)` are those over `ann M + (x)`. -/
lemma overAnn {x : R} {P : Ideal R} (pr : P.IsPrime) :
    Module.annihilator R (QuotSMulTop x M) ≤ P ↔ Module.annihilator R M ⊔ Ideal.span {x} ≤ P := by
  constructor
  · refine le_trans (sup_le (fun a ha => ?_) ?_)
    · refine Module.mem_annihilator.mpr fun v => ?_
      obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ v
      rw [← Submodule.Quotient.mk_smul, Module.mem_annihilator.mp ha, Submodule.Quotient.mk_zero]
    · refine (Ideal.span_singleton_le_iff_mem _).mpr (Module.mem_annihilator.mpr fun v => ?_)
      obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ v
      exact (Shared.mk_eq_zero M).mpr ⟨z, rfl⟩
  · intro h
    have hx : x ∈ P := h (mem_sup_right (Ideal.mem_span_singleton_self x))
    by_contra no
    obtain ⟨s, hs, hsP⟩ := Set.not_subset.mp no
    -- `sM ⊆ xM`, hence `M_P = x M_P`.
    have sx (z : M) : ∃ w, s • z = x • w := by
      refine (Shared.mk_eq_zero M).mp ?_
      rw [Submodule.Quotient.mk_smul]
      exact Module.mem_annihilator.mp hs _
    let L := Localization.AtPrime P
    let f := LocalizedModule.mkLinearMap P.primeCompl M
    have zero : (⊤ : Submodule L (LocalizedModule P.primeCompl M)) = ⊥ := by
      refine nakayama (x := algebraMap R L x) ?_ ⊤ Module.Finite.fg_top fun v _ => ?_
      · exact (IsLocalization.AtPrime.to_map_mem_maximal_iff L P x).mpr hx
      · induction v using LocalizedModule.induction_on with
        | _ z t =>
          obtain ⟨w, hw⟩ := sx z
          refine ⟨LocalizedModule.mk w (⟨s, hsP⟩ * t), trivial, ?_⟩
          rw [algebraMap_smul, LocalizedModule.smul'_mk, ← hw]
          exact (LocalizedModule.mk_cancel_common_left ⟨s, hsP⟩ t z).symm
    have sub : Subsingleton (LocalizedModule P.primeCompl M) :=
      ⟨fun a b => ((Submodule.mem_bot L).mp (zero ▸ (trivial : a ∈ (⊤ : Submodule L _)))).trans
        ((Submodule.mem_bot L).mp (zero ▸ (trivial : b ∈ (⊤ : Submodule L _)))).symm⟩
    -- Finitely many generators are killed by one `s' ∉ P`.
    obtain ⟨t, ht⟩ := Module.Finite.fg_top (R := R) (M := M)
    obtain ⟨s', hs', k⟩ := Associated.common pr t id fun y _ => by
      obtain ⟨c, hc, e⟩ := LocalizedModule.subsingleton_iff.mp sub y
      exact ⟨c, hc, e⟩
    refine hs' (h (mem_sup_left (Module.mem_annihilator.mpr fun m => ?_)))
    have : span R (t : Set M) ≤ LinearMap.ker (LinearMap.lsmul R M s') :=
      span_le.mpr fun y hy => by simpa using k y hy
    simpa using this (ht ▸ mem_top : m ∈ _)

omit [IsLocalRing R] [IsNoetherianRing R] in
/-- Step 3. `dim M/xM = dim R/(ann M + (x))`. -/
lemma dim_quot (x : R) :
    dim R (QuotSMulTop x M) = ringKrullDim (R ⧸ (Module.annihilator R M ⊔ Ideal.span {x})) := by
  have e : PrimeSpectrum.zeroLocus (Module.annihilator R (QuotSMulTop x M) : Set R) =
      PrimeSpectrum.zeroLocus ((Module.annihilator R M ⊔ Ideal.span {x} : Ideal R) : Set R) :=
    Set.ext fun q => overAnn (M := M) (x := x) q.2
  rw [dim, ringKrullDim_quotient, ringKrullDim_quotient, e]

/-- Step 3. One element lowers the dimension by at most one. -/
lemma dim_drop [Nontrivial M] {x : R} (hx : x ∈ maximalIdeal R) :
    dim R M ≤ dim R (QuotSMulTop x M) + 1 := by
  classical
  have proper : Module.annihilator R M ⊔ Ideal.span {x} ≠ ⊤ :=
    ne_top_of_le_ne_top Ideal.IsPrime.ne_top' (sup_le (le_maximalIdeal ann_ne_top)
      ((Ideal.span_singleton_le_iff_mem _).mpr hx))
  obtain ⟨s, card, min⟩ := parameters proper
  rw [dim_quot]
  have := dim_le_card (I := Module.annihilator R M) ann_ne_top (insert x s) (by
    rwa [Finset.coe_insert, Ideal.span_insert, ← sup_assoc])
  refine this.trans ((Nat.cast_le.mpr (Finset.card_insert_le x s)).trans ?_)
  rw [Nat.cast_add, Nat.cast_one]
  gcongr

/-- Step 3. A regular element lowers it by exactly one. -/
lemma dim_regular [Nontrivial M] {x : R} (hx : x ∈ maximalIdeal R) (reg : IsSMulRegular M x) :
    dim R (QuotSMulTop x M) + 1 = dim R M := by
  refine le_antisymm ?_ (dim_drop hx)
  have := quotient_nontrivial (M := M) hx
  obtain ⟨n, hn⟩ := dim_nat (R := R) (M := QuotSMulTop x M)
  rw [hn]
  refine le_trans (by norm_cast) (prolong (I := Module.annihilator R M)
    (J := Module.annihilator R M ⊔ Ideal.span {x}) (fun Q prQ hQ => ?_) (n := n)
    (by rw [← dim_quot, hn]))
  obtain ⟨P, hP, le⟩ := Ideal.exists_minimalPrimes_le (le_sup_left.trans hQ)
  refine ⟨P, hP.1.1, hP.1.2, lt_of_le_of_ne le fun e => ?_⟩
  obtain ⟨pr, z, hz⟩ := Associated.minimal hP
  have xP : x ∈ P := e ▸ hQ (mem_sup_right (Ideal.mem_span_singleton_self x))
  rw [hz, mem_ann] at xP
  refine pr.ne_top ((Ideal.eq_top_iff_one _).mpr ?_)
  rw [hz, mem_ann, regular_iff.mp reg z xP, smul_zero]

/-- Step 3. A regular element does not change the Cohen-Macaulay property. -/
lemma cm_quot [Nontrivial M] {x : R} (hx : x ∈ maximalIdeal R) (reg : IsSMulRegular M x) :
    CohenMacaulay R M ↔ CohenMacaulay R (QuotSMulTop x M) := by
  have := quotient_nontrivial (M := M) hx
  obtain ⟨n, hn⟩ := dim_nat (R := R) (M := QuotSMulTop x M)
  rw [CohenMacaulay, CohenMacaulay, ← dim_regular hx reg, ← depth_quot hx reg, hn]
  norm_cast
  omega

/-- Step 4, one element. If the dimension drops, a Cohen-Macaulay module has `x` as a regular
element. -/
lemma regular_of_drop [Nontrivial M] (cm : CohenMacaulay R M) {x : R}
    (drop : dim R (QuotSMulTop x M) + 1 = dim R M) : IsSMulRegular M x := by
  by_contra no
  obtain ⟨P, hP, xP⟩ := Set.mem_iUnion₂.mp (Associated.zeroDivisors.le no)
  have up : dim R M ≤ dim R (QuotSMulTop x M) := by
    rw [← (partB cm).1 P hP, dim_quot]
    exact dim_anti (sup_le (ann_le hP) ((Ideal.span_singleton_le_iff_mem _).mpr xP))
  obtain ⟨n, hn⟩ := dim_nat (R := R) (M := M)
  rw [← drop] at up hn
  obtain ⟨d, hd⟩ := summand (k := 1) (by exact_mod_cast hn)
  rw [hd] at up
  have : d + 1 ≤ d := by exact_mod_cast up
  omega

/-- Step 4. `r` elements lower the dimension by at most `r`. -/
lemma dim_drop_list (xs : List R) : ∀ (M : Type u) [AddCommGroup M] [Module R M]
    [Module.Finite R M] [Nontrivial M], (∀ x ∈ xs, x ∈ maximalIdeal R) →
    dim R M ≤ dim R (M ⧸ (Ideal.ofList xs • ⊤ : Submodule R M)) + xs.length := by
  induction xs with
  | nil =>
    intro M _ _ _ _ _
    have e : (Ideal.ofList ([] : List R) • ⊤ : Submodule R M) = ⊥ := by simp
    rw [dim_congr (quotEquivOfEqBot _ e)]
    simp
  | cons x xs ih =>
    intro M _ _ _ _ h
    have hx := h x (by simp)
    have := quotient_nontrivial (M := M) hx
    rw [dim_congr (quotOfListConsSMulTopEquivQuotSMulTopInner M x xs)]
    calc dim R M ≤ dim R (QuotSMulTop x M) + 1 := dim_drop hx
      _ ≤ _ := by
        grw [ih (QuotSMulTop x M) fun y hy => h y (by simp [hy])]
        rw [List.length_cons, Nat.cast_add, Nat.cast_one, add_assoc]

/-- Step 4. If `r` elements lower the dimension by `r`, they form a regular sequence and the
quotient is Cohen-Macaulay. -/
lemma unmixed (xs : List R) : ∀ (M : Type u) [AddCommGroup M] [Module R M]
    [Module.Finite R M] [Nontrivial M], (∀ x ∈ xs, x ∈ maximalIdeal R) → CohenMacaulay R M →
    dim R (M ⧸ (Ideal.ofList xs • ⊤ : Submodule R M)) + xs.length = dim R M →
    IsWeaklyRegular M xs ∧ Nontrivial (M ⧸ (Ideal.ofList xs • ⊤ : Submodule R M)) ∧
      CohenMacaulay R (M ⧸ (Ideal.ofList xs • ⊤ : Submodule R M)) := by
  induction xs with
  | nil =>
    intro M _ _ _ _ _ cm _
    have e : (Ideal.ofList ([] : List R) • ⊤ : Submodule R M) = ⊥ := by simp
    exact ⟨.nil R M, (quotEquivOfEqBot _ e).toEquiv.nontrivial,
      (cohenMacaulay_congr (quotEquivOfEqBot _ e)).mpr cm⟩
  | cons x xs ih =>
    intro M _ _ _ _ h cm eq
    have hx := h x (by simp)
    have hxs : ∀ y ∈ xs, y ∈ maximalIdeal R := fun y hy => h y (by simp [hy])
    have nt := quotient_nontrivial (M := M) hx
    let e := quotOfListConsSMulTopEquivQuotSMulTopInner M x xs
    rw [dim_congr e] at eq
    have low := dim_drop_list xs (QuotSMulTop x M) hxs
    have one := dim_drop (M := M) hx
    obtain ⟨m, hm⟩ := dim_nat (R := R) (M := M)
    obtain ⟨n, hn⟩ := dim_nat (R := R) (M := QuotSMulTop x M)
    have drop : dim R (QuotSMulTop x M) + 1 = dim R M := by
      refine le_antisymm ?_ one
      rw [← eq, List.length_cons, Nat.cast_add, Nat.cast_one, ← add_assoc]
      gcongr
    have reg := regular_of_drop cm drop
    have eq' : dim R (QuotSMulTop x M ⧸ (Ideal.ofList xs • ⊤ : Submodule R (QuotSMulTop x M)))
        + xs.length = dim R (QuotSMulTop x M) := by
      rw [← drop, List.length_cons, Nat.cast_add, Nat.cast_one, ← add_assoc, hn] at eq
      rw [hn]
      obtain ⟨d, hd⟩ := summand (k := xs.length + 1) (n := n + 1) (by
        push_cast; rw [← add_assoc]; exact eq)
      rw [hd] at eq ⊢
      have : d + xs.length + 1 = n + 1 := by exact_mod_cast eq
      exact_mod_cast Nat.succ_injective this
    obtain ⟨r1, r2, r3⟩ := ih (QuotSMulTop x M) hxs ((cm_quot hx reg).mp cm) eq'
    exact ⟨(isWeaklyRegular_cons_iff M x xs).mpr ⟨reg, r1⟩, e.toEquiv.nontrivial,
      (cohenMacaulay_congr e).mpr r3⟩

/-- ring.depth.cohen-macaulay.proof, parts (a) to (d). The quotient `M/(x₁M + ⋯ + xᵣM)` is
written `M ⧸ (x₁, …, xᵣ) • ⊤`, and `a = b - r` as `a + r = b`. -/
theorem cohenMacaulay [Nontrivial M] :
    (∀ P ∈ Ass R M, (depth R M : WithBot ℕ∞) ≤ ringKrullDim (R ⧸ P) ∧
      ringKrullDim (R ⧸ P) ≤ dim R M) ∧
    (CohenMacaulay R M → (∀ P ∈ Ass R M, ringKrullDim (R ⧸ P) = dim R M) ∧
      Ass R M = (Module.annihilator R M).minimalPrimes) ∧
    (∀ x ∈ maximalIdeal R, dim R M ≤ dim R (QuotSMulTop x M) + 1 ∧
      (IsSMulRegular M x → dim R (QuotSMulTop x M) + 1 = dim R M ∧
        (CohenMacaulay R M ↔ CohenMacaulay R (QuotSMulTop x M)))) ∧
    (CohenMacaulay R M → ∀ xs : List R, (∀ x ∈ xs, x ∈ maximalIdeal R) →
      dim R (M ⧸ (Ideal.ofList xs • ⊤ : Submodule R M)) + xs.length = dim R M →
      IsWeaklyRegular M xs ∧ CohenMacaulay R (M ⧸ (Ideal.ofList xs • ⊤ : Submodule R M)) ∧
      ∀ P ∈ Ass R (M ⧸ (Ideal.ofList xs • ⊤ : Submodule R M)),
        ringKrullDim (R ⧸ P) + xs.length = dim R M) := by
  refine ⟨fun P => partA, partB, fun x hx => ⟨dim_drop hx, fun reg =>
    ⟨dim_regular hx reg, cm_quot hx reg⟩⟩, fun cm xs hxs eq => ?_⟩
  obtain ⟨h1, h2, h3⟩ := unmixed xs M hxs cm eq
  exact ⟨h1, h3, fun P hP => by rw [(partB h3).1 P hP, eq]⟩

end Arche.Lessons.Depth.CohenMacaulay
