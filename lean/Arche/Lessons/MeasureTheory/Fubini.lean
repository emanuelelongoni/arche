import Mathlib

open MeasureTheory Filter Set Topology
open scoped ENNReal Pointwise

namespace Arche.Lessons.MeasureTheory.Fubini

-- Local form of the cited generator lemma, so this file is standalone.
namespace Classes
variable {X : Type*} {E : Set (Set X)}

structure Good (E D : Set (Set X)) : Prop where
  base : E ⊆ D
  diff : ∀ {A B}, A ∈ D → B ∈ D → A ⊆ B → B \ A ∈ D
  inc : ∀ s : ℕ → Set X, Monotone s → (∀ n, s n ∈ D) → (⋃ n, s n) ∈ D

def least (E : Set (Set X)) := {A | ∀ D, Good E D → A ∈ D}

lemma minimal : Good E (least E) where
  base := fun _ h _D g => g.base h
  diff := fun h k sub D g => g.diff (h D g) (k D g) sub
  inc := fun s m h D g => g.inc s m fun n => h n D g

lemma slice {B : Set X} (base : ∀ A ∈ E, A ∩ B ∈ least E)
    {A} (h : A ∈ least E) : A ∩ B ∈ least E := by
  let D := {S | S ∈ least E ∧ S ∩ B ∈ least E}
  have good : Good E D := by
    constructor
    · exact fun S hs => ⟨minimal.base hs, base S hs⟩
    · intro S T hs ht sub
      refine ⟨minimal.diff hs.1 ht.1 sub, ?_⟩
      rw [show (T \ S) ∩ B = (T ∩ B) \ (S ∩ B) by grind]
      exact minimal.diff hs.2 ht.2 (inter_subset_inter sub Subset.rfl)
    · intro s m hs
      refine ⟨minimal.inc s m (fun n => (hs n).1), ?_⟩
      rw [iUnion_inter]
      exact minimal.inc _ (fun _ _ hij => inter_subset_inter (m hij) Subset.rfl)
        fun n => (hs n).2
  exact (h D good).2

theorem generator (u : univ ∈ E) (i : ∀ A ∈ E, ∀ B ∈ E, A ∩ B ∈ E)
    {D} (g : Good E D) {A} (h : MeasurableSet[MeasurableSpace.generateFrom E] A) : A ∈ D := by
  have inter {S T} (s : S ∈ least E) (t : T ∈ least E) : S ∩ T ∈ least E := by
    apply slice _ s
    intro B hb
    rw [inter_comm]
    exact slice (fun C hc => minimal.base (i C hc B hb)) t
  have comp {S} (s : S ∈ least E) : Sᶜ ∈ least E := by
    simpa [Set.sdiff_eq] using minimal.diff s (minimal.base u) (subset_univ S)
  have union {S T} (s : S ∈ least E) (t : T ∈ least E) : S ∪ T ∈ least E := by
    simpa using comp (inter (comp s) (comp t))
  suffices A ∈ least E from this D g
  refine MeasurableSpace.generateFrom_induction E (fun S _ => S ∈ least E)
    (fun _ hs _ => minimal.base hs) (by simpa using comp (minimal.base u))
    (fun _ _ => comp) ?_ A h
  intro s _ hs
  rw [← iUnion_accumulate]
  apply minimal.inc _ monotone_accumulate
  intro n
  induction n with
  | zero => simpa [accumulate] using hs 0
  | succ n ih => rw [accumulate_succ]; exact union ih (hs _)

end Classes

open MeasurableSpace MeasureTheory.Measure

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} {ν : Measure Y}

private lemma finiteSections [IsFiniteMeasure ν] {E : Set (X × Y)} (h : MeasurableSet E) :
    Measurable fun x => ν (Prod.mk x ⁻¹' E) := by
  classical
  let D := {S : Set (X × Y) | MeasurableSet S ∧ Measurable fun x => ν (Prod.mk x ⁻¹' S)}
  have g : Classes.Good (image2 (fun A B => A ×ˢ B)
      {A : Set X | MeasurableSet A} {B : Set Y | MeasurableSet B}) D := by
    constructor
    · rintro _ ⟨A,ha,B,hb,rfl⟩
      refine ⟨MeasurableSet.prod ha hb, ?_⟩
      simpa only [mk_preimage_prod_right_eq_if,measure_if] using
        (measurable_const (a := ν B)).indicator (show MeasurableSet A from ha)
    · intro A B a b sub
      refine ⟨b.1.diff a.1, ?_⟩
      have eq (x : X) : ν (Prod.mk x ⁻¹' (B \ A)) =
          ν (Prod.mk x ⁻¹' B) - ν (Prod.mk x ⁻¹' A) :=
        measure_sdiff (preimage_mono sub) (measurable_prodMk_left a.1).nullMeasurableSet
          (measure_ne_top _ _)
      simp_rw [eq]
      exact b.2.sub a.2
    · intro s mono hs
      refine ⟨.iUnion fun i => (hs i).1, ?_⟩
      have eq (x : X) : ν (Prod.mk x ⁻¹' ⋃ i, s i) = ⨆ i, ν (Prod.mk x ⁻¹' s i) := by
        rw [preimage_iUnion]
        exact Monotone.measure_iUnion (fun _ _ hij => preimage_mono (mono hij))
      simp_rw [eq]
      exact .iSup fun i => (hs i).2
  have gen : MeasurableSet[generateFrom (image2 (fun A B => A ×ˢ B)
      {A : Set X | MeasurableSet A} {B : Set Y | MeasurableSet B})] E := by
    rw [generateFrom_prod]; exact h
  refine (Classes.generator (E := image2 (fun A B => A ×ˢ B)
    {A : Set X | MeasurableSet A} {B : Set Y | MeasurableSet B}) ⟨univ,MeasurableSet.univ,univ,MeasurableSet.univ,by simp⟩ ?_ g gen).2
  rintro _ ⟨A,a,B,b,rfl⟩ _ ⟨C,c,D',d,rfl⟩
  exact ⟨_,MeasurableSet.inter a c,_,MeasurableSet.inter b d,by ext; simp; tauto⟩

private lemma sections [SigmaFinite ν] {E : Set (X × Y)} (h : MeasurableSet E) :
    Measurable fun x => ν (Prod.mk x ⁻¹' E) := by
  have eq (x : X) : ν (Prod.mk x ⁻¹' E) =
      ⨆ n, ν.restrict (spanningSets ν n) (Prod.mk x ⁻¹' E) := by
    simp_rw [Measure.restrict_apply (measurable_prodMk_left h)]
    rw [← Monotone.measure_iUnion (s := fun n => (Prod.mk x ⁻¹' E) ∩ spanningSets ν n)
      (fun _ _ ij => inter_subset_inter Subset.rfl (spanningSets_mono ij)),
      ← inter_iUnion,iUnion_spanningSets,inter_univ]
  simp_rw [eq]
  apply Measurable.iSup
  intro n
  have : IsFiniteMeasure (ν.restrict (spanningSets ν n)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact measure_spanningSets_lt_top ν n⟩
  exact finiteSections h

variable [SigmaFinite μ] [SigmaFinite ν]

-- The bind definition supplies countable additivity by integration of measures.
omit [SigmaFinite μ] in
private lemma onSet {E : Set (X × Y)} (h : MeasurableSet E) :
    μ.prod ν E = ∫⁻ x, ν (Prod.mk x ⁻¹' E) ∂μ := by
  have kernel : Measurable (fun x : X => ν.map (Prod.mk x)) := by
    apply Measure.measurable_of_measurable_coe
    intro S hs
    simp_rw [map_apply measurable_prodMk_left hs]
    exact sections hs
  rw [Measure.prod_eq_of_sfinite,bind_apply h kernel.aemeasurable]
  simp_rw [map_apply measurable_prodMk_left h]

omit [SigmaFinite μ] in
private lemma rect {A : Set X} {B : Set Y} (a : MeasurableSet A) (b : MeasurableSet B) :
    μ.prod ν (A ×ˢ B) = μ A * ν B := by
  classical
  rw [onSet (a.prod b),mul_comm,← lintegral_indicator_const a]
  simp only [mk_preimage_prod_right_eq_if,measure_if,indicator]

-- On a finite rectangle the two set integrals are finite measures.
-- The same argument works for any candidate with the specified rectangle values.
omit [SigmaFinite μ] in
private lemma agreeOn {ρ : Measure (X × Y)}
    (agree : ∀ A B, MeasurableSet A → MeasurableSet B → ρ (A ×ˢ B) = μ A * ν B)
    {P : Set X} {Q : Set Y} (p : MeasurableSet P) (q : MeasurableSet Q)
    (fp : μ P ≠ ∞) (fq : ν Q ≠ ∞) {E} (he : MeasurableSet E) :
    μ.prod ν (E ∩ (P ×ˢ Q)) = ρ (E ∩ (P ×ˢ Q)) := by
  let R := P ×ˢ Q
  have fin : μ.prod ν R ≠ ∞ := by rw [show R = P ×ˢ Q from rfl,rect p q]; exact ENNReal.mul_ne_top fp fq
  have fin' : ρ R ≠ ∞ := by unfold R; rw [agree _ _ p q]; exact ENNReal.mul_ne_top fp fq
  let D := {S : Set (X × Y) | MeasurableSet S ∧ μ.prod ν (S ∩ R) = ρ (S ∩ R)}
  let C := image2 (fun A B => A ×ˢ B) {A : Set X | MeasurableSet A} {B : Set Y | MeasurableSet B}
  have good : Classes.Good C D := by
    constructor
    · rintro _ ⟨A,a,B,b,rfl⟩
      refine ⟨MeasurableSet.prod a b,?_⟩
      have eq : (A ×ˢ B) ∩ R = (A ∩ P) ×ˢ (B ∩ Q) := by ext; simp [R]; tauto
      rw [eq,rect (MeasurableSet.inter a p) (MeasurableSet.inter b q),
        agree _ _ (MeasurableSet.inter a p) (MeasurableSet.inter b q)]
    · intro A B a b sub
      refine ⟨b.1.diff a.1,?_⟩
      have m := a.1.inter (p.prod q)
      have i : A ∩ R ⊆ B ∩ R := inter_subset_inter sub Subset.rfl
      rw [show (B \ A) ∩ R = (B ∩ R) \ (A ∩ R) by grind,
        measure_sdiff i m.nullMeasurableSet (measure_ne_top_of_subset inter_subset_right fin),
        measure_sdiff i m.nullMeasurableSet (measure_ne_top_of_subset inter_subset_right fin'),
        a.2,b.2]
    · intro s mono hs
      refine ⟨.iUnion fun i => (hs i).1,?_⟩
      have inc : Monotone fun n => s n ∩ R :=
        fun _ _ ij => inter_subset_inter (mono ij) Subset.rfl
      rw [iUnion_inter,inc.measure_iUnion,inc.measure_iUnion]
      exact iSup_congr fun n => (hs n).2
  have gen : MeasurableSet[generateFrom C] E := by unfold C; rw [generateFrom_prod]; exact he
  refine (Classes.generator (E := C) ⟨univ,MeasurableSet.univ,univ,MeasurableSet.univ,by simp⟩
    ?_ good gen).2
  rintro _ ⟨A,a,B,b,rfl⟩ _ ⟨S,c,T,d,rfl⟩
  exact ⟨_,MeasurableSet.inter a c,_,MeasurableSet.inter b d,by ext; simp; tauto⟩

private lemma exhaust {ρ : Measure (X × Y)}
    (agree : ∀ A B, MeasurableSet A → MeasurableSet B → ρ (A ×ˢ B) = μ A * ν B) :
    μ.prod ν = ρ := by
  ext E he
  let R (n) := spanningSets μ n ×ˢ spanningSets ν n
  have cov : (⋃ n, R n) = univ := by
    unfold R
    rw [iUnion_prod_of_monotone (fun _ _ h => spanningSets_mono h)
      (fun _ _ h => spanningSets_mono h),iUnion_spanningSets,iUnion_spanningSets,univ_prod_univ]
  have inc : Monotone (fun n => E ∩ R n) := fun _ _ ij =>
    inter_subset_inter Subset.rfl (Set.prod_mono (spanningSets_mono ij) (spanningSets_mono ij))
  have eq : (⋃ n, E ∩ R n) = E := by rw [← inter_iUnion,cov,inter_univ]
  rw [← eq,inc.measure_iUnion,inc.measure_iUnion]
  exact iSup_congr fun n => agreeOn agree (measurableSet_spanningSets μ n)
    (measurableSet_spanningSets ν n) (measure_spanningSets_lt_top μ n).ne
    (measure_spanningSets_lt_top ν n).ne he

private lemma exchange : MeasurePreserving Prod.swap (ν.prod μ) (μ.prod ν) := by
  refine ⟨measurable_swap,Eq.symm (exhaust (μ := μ) (ν := ν) ?_)⟩
  intro A B a b
  rw [map_apply measurable_swap (a.prod b),show Prod.swap ⁻¹' (A ×ˢ B) = B ×ˢ A by
    ext; simp [and_comm], rect b a,mul_comm]

/-- ana.measure.fubini.proof, steps 1 and 2. Equality on sets after finite rectangle exhaustion. -/
theorem setIntegrals {E : Set (X × Y)} (he : MeasurableSet E) :
    (Measurable fun x => ν (Prod.mk x ⁻¹' E)) ∧
    (Measurable fun y => μ ((fun x => (x,y)) ⁻¹' E)) ∧
    (∫⁻ x, ν (Prod.mk x ⁻¹' E) ∂μ) = ∫⁻ y, μ ((fun x => (x,y)) ⁻¹' E) ∂ν := by
  have hs := measurable_swap he
  refine ⟨sections he,sections hs,?_⟩
  have e := congrArg (fun ρ : Measure (X × Y) => ρ E)
    (exchange (μ := μ) (ν := ν)).map_eq
  change (ν.prod μ).map Prod.swap E = μ.prod ν E at e
  rw [map_apply measurable_swap he,onSet he,onSet hs] at e
  exact e.symm

/-- ana.measure.fubini.proof, step 2. Countable additivity of the common set integral. -/
theorem additiveSections (μ : Measure X) (ν : Measure Y) [SigmaFinite ν]
    (s : ℕ → Set (X × Y)) (m : ∀ i, MeasurableSet (s i))
    (d : Pairwise fun i j => Disjoint (s i) (s j)) :
    (∫⁻ x, ν (Prod.mk x ⁻¹' ⋃ i, s i) ∂μ) = ∑' i, ∫⁻ x, ν (Prod.mk x ⁻¹' s i) ∂μ := by
  have eq (x : X) : ν (Prod.mk x ⁻¹' ⋃ i, s i) = ∑' i, ν (Prod.mk x ⁻¹' s i) := by
    rw [preimage_iUnion, measure_iUnion]
    · exact fun _ _ h => (d h).preimage _
    · exact fun i => measurable_prodMk_left (m i)
  simp_rw [eq]
  exact lintegral_tsum fun i => (sections (m i)).aemeasurable

/-- ana.measure.fubini.proof (a). Finite spanning rectangles give uniqueness. -/
theorem product (μ : Measure X) (ν : Measure Y) [SigmaFinite μ] [SigmaFinite ν] :
    ∃! ρ : Measure (X × Y), ∀ A B, MeasurableSet A → MeasurableSet B →
      ρ (A ×ˢ B) = μ A * ν B := by
  refine ⟨μ.prod ν, fun _ _ a b => rect a b, ?_⟩
  intro ρ agree
  exact (exhaust agree).symm

omit [SigmaFinite μ] in
private lemma positive {f : X × Y → ℝ≥0∞} (hf : Measurable f) :
    (Measurable fun x => ∫⁻ y, f (x,y) ∂ν) ∧
    (∫⁻ z, f z ∂μ.prod ν) = ∫⁻ x, ∫⁻ y, f (x,y) ∂ν ∂μ := by
  refine Measurable.ennreal_induction (motive := fun f : X × Y → ℝ≥0∞ =>
    (Measurable fun x => ∫⁻ y, f (x,y) ∂ν) ∧
    (∫⁻ z, f z ∂μ.prod ν) = ∫⁻ x, ∫⁻ y, f (x,y) ∂ν ∂μ) ?_ ?_ ?_ hf
  · intro c s hs
    have inner (x : X) : (∫⁻ y, s.indicator (fun _ => c) (x,y) ∂ν) =
        c * ν (Prod.mk x ⁻¹' s) := lintegral_indicator_const (measurable_prodMk_left hs) c
    simp_rw [inner]
    exact ⟨(sections hs).const_mul _,by
      rw [lintegral_indicator_const hs,onSet hs,lintegral_const_mul c (sections hs)]⟩
  · intro f g _ hf _ a b
    simp only [Pi.add_apply]
    have inner (x : X) := lintegral_add_left (μ := ν) (hf.comp (measurable_prodMk_left (x := x)))
      (fun y => g (x,y))
    simp only [Function.comp_def] at inner
    simp_rw [inner]
    exact ⟨a.1.add b.1,by rw [lintegral_add_left hf, a.2,b.2,lintegral_add_left a.1]⟩
  · intro f hf mono ih
    have inner (x : X) : (∫⁻ y, ⨆ n, f n (x,y) ∂ν) = ⨆ n, ∫⁻ y, f n (x,y) ∂ν :=
      lintegral_iSup (fun n => (hf n).comp measurable_prodMk_left)
        (fun _ _ ij y => mono ij (x,y))
    simp_rw [inner]
    refine ⟨.iSup fun i => (ih i).1, ?_⟩
    rw [lintegral_iSup hf mono,lintegral_iSup (fun i => (ih i).1)
      (fun _ _ ij x => lintegral_mono fun y => mono ij (x,y))]
    exact iSup_congr fun n => (ih n).2

/-- ana.measure.fubini.proof (b). Indicators, simple sums and two monotone limits. -/
theorem tonelli (μ : Measure X) (ν : Measure Y) [SigmaFinite μ] [SigmaFinite ν]
    {f : X × Y → ℝ≥0∞} (hf : Measurable f) :
    (Measurable fun x => ∫⁻ y, f (x,y) ∂ν) ∧ (Measurable fun y => ∫⁻ x, f (x,y) ∂μ) ∧
    (∫⁻ z, f z ∂μ.prod ν) = (∫⁻ x, ∫⁻ y, f (x,y) ∂ν ∂μ) ∧
    (∫⁻ z, f z ∂μ.prod ν) = ∫⁻ y, ∫⁻ x, f (x,y) ∂μ ∂ν := by
  have a := positive (μ := μ) (ν := ν) hf
  have b := positive (μ := ν) (ν := μ) (hf.comp measurable_swap)
  refine ⟨a.1,b.1,a.2,?_⟩
  exact ((exchange (μ := μ) (ν := ν)).lintegral_comp hf).symm.trans b.2

omit [SigmaFinite μ] in
private lemma positiveAE {f : X × Y → ℝ≥0∞} (hf : AEMeasurable f (μ.prod ν)) :
    (AEMeasurable (fun x => ∫⁻ y, f (x,y) ∂ν) μ) ∧
    (∫⁻ z, f z ∂μ.prod ν) = ∫⁻ x, ∫⁻ y, f (x,y) ∂ν ∂μ := by
  have p := positive (μ := μ) (ν := ν) hf.measurable_mk
  have eq : (fun x => ∫⁻ y, f (x,y) ∂ν) =ᵐ[μ] fun x => ∫⁻ y, hf.mk f (x,y) ∂ν := by
    filter_upwards [Measure.ae_ae_of_ae_prod hf.ae_eq_mk] with x hx using lintegral_congr_ae hx
  exact ⟨p.1.aemeasurable.congr eq.symm,(lintegral_congr_ae hf.ae_eq_mk).trans
    (p.2.trans (lintegral_congr_ae eq.symm))⟩

omit [SigmaFinite μ] in
private lemma inner {E : Type*} [NormedAddCommGroup E] {f : X × Y → E}
    (h : Integrable f (μ.prod ν)) :
    ∀ᵐ x ∂μ, Integrable (fun y => f (x,y)) ν := by
  have p := positiveAE h.aestronglyMeasurable.eNorm
  have fin := (hasFiniteIntegral_iff_eNorm.mp h.2)
  rw [p.2] at fin
  filter_upwards [ae_lt_top' p.1 fin.ne, h.aestronglyMeasurable.prodMk_left] with x hx mx
  exact ⟨mx,hasFiniteIntegral_iff_eNorm.mpr hx⟩

omit [SigmaFinite μ] in
private lemma parts {g : X × Y → ℝ} (h : Integrable g (μ.prod ν)) :
    Integrable (fun x => (∫⁻ y, ENNReal.ofReal (g (x,y)) ∂ν).toReal) μ ∧
    (∫⁻ z, ENNReal.ofReal (g z) ∂μ.prod ν).toReal =
      ∫ x, (∫⁻ y, ENNReal.ofReal (g (x,y)) ∂ν).toReal ∂μ := by
  have p := positiveAE h.aemeasurable.ennreal_ofReal
  have fin := h.lintegral_lt_top
  rw [p.2] at fin ⊢
  exact ⟨integrable_toReal_of_lintegral_ne_top p.1 fin.ne,
    (integral_toReal p.1 (ae_lt_top' p.1 fin.ne)).symm⟩

omit [SigmaFinite μ] in
private lemma realCase {g : X × Y → ℝ} (h : Integrable g (μ.prod ν)) :
    (∫ z, g z ∂μ.prod ν) = ∫ x, ∫ y, g (x,y) ∂ν ∂μ := by
  have a := parts h
  have b := parts h.neg
  rw [integral_eq_lintegral_pos_part_sub_lintegral_neg_part h,a.2]
  change _ - (∫⁻ z, ENNReal.ofReal ((-g) z) ∂μ.prod ν).toReal = _
  rw [b.2,← integral_sub a.1 b.1]
  apply integral_congr_ae
  filter_upwards [inner h] with x hx using
    (integral_eq_lintegral_pos_part_sub_lintegral_neg_part hx).symm

omit [SigmaFinite μ] in
private lemma complexCase {f : X × Y → ℂ} (h : Integrable f (μ.prod ν)) :
    Integrable (fun x => ∫ y, f (x,y) ∂ν) μ ∧
    (∫ z, f z ∂μ.prod ν) = ∫ x, ∫ y, f (x,y) ∂ν ∂μ := by
  have outer : Integrable (fun x => ∫ y, f (x,y) ∂ν) μ := by
    have p := positiveAE h.aestronglyMeasurable.eNorm
    have fin := hasFiniteIntegral_iff_eNorm.mp h.2
    rw [p.2] at fin
    apply (integrable_toReal_of_lintegral_ne_top p.1 fin.ne).mono
      h.aestronglyMeasurable.integral_prod_right'
    filter_upwards with x
    rw [Real.norm_eq_abs,abs_of_nonneg ENNReal.toReal_nonneg]
    simpa only [ofReal_norm] using norm_integral_le_lintegral_norm (μ := ν) (fun y => f (x,y))
  refine ⟨outer, ?_⟩
  apply Complex.ext
  · refine (integral_re h).symm.trans ((realCase h.re).trans (Eq.trans ?_ (integral_re outer)))
    apply integral_congr_ae
    filter_upwards [inner h] with x hx using integral_re hx
  · refine (integral_im h).symm.trans ((realCase h.im).trans (Eq.trans ?_ (integral_im outer)))
    apply integral_congr_ae
    filter_upwards [inner h] with x hx using integral_im hx

/-- ana.measure.fubini.proof (c). Split real and imaginary parts into positive and negative parts. -/
theorem fubini {f : X × Y → ℂ} (h : Integrable f (μ.prod ν)) :
    (∀ᵐ x ∂μ, Integrable (fun y => f (x,y)) ν) ∧
    (∀ᵐ y ∂ν, Integrable (fun x => f (x,y)) μ) ∧
    Integrable (fun x => ∫ y, f (x,y) ∂ν) μ ∧ Integrable (fun y => ∫ x, f (x,y) ∂μ) ν ∧
    (∫ z, f z ∂μ.prod ν) = (∫ x, ∫ y, f (x,y) ∂ν ∂μ) ∧
    (∫ z, f z ∂μ.prod ν) = ∫ y, ∫ x, f (x,y) ∂μ ∂ν := by
  have sw := exchange (μ := μ) (ν := ν)
  have k := (sw.integrable_comp_emb MeasurableEquiv.prodComm.measurableEmbedding).mpr h
  exact ⟨inner h,inner k,(complexCase h).1,(complexCase k).1,(complexCase h).2,
    (sw.integral_comp MeasurableEquiv.prodComm.measurableEmbedding f).symm.trans (complexCase k).2⟩

/-- ana.measure.fubini.proof. Product measure, Tonelli and complex Fubini. -/
theorem allParts (μ : Measure X) (ν : Measure Y) [SigmaFinite μ] [SigmaFinite ν] :
    (∃! ρ : Measure (X × Y), ∀ A B, MeasurableSet A → MeasurableSet B →
      ρ (A ×ˢ B) = μ A * ν B) ∧
    (∀ f : X × Y → ℝ≥0∞, Measurable f →
      (Measurable fun x => ∫⁻ y, f (x,y) ∂ν) ∧ (Measurable fun y => ∫⁻ x, f (x,y) ∂μ) ∧
      (∫⁻ z, f z ∂μ.prod ν) = (∫⁻ x, ∫⁻ y, f (x,y) ∂ν ∂μ) ∧
      (∫⁻ z, f z ∂μ.prod ν) = ∫⁻ y, ∫⁻ x, f (x,y) ∂μ ∂ν) ∧
    (∀ f : X × Y → ℂ, Integrable f (μ.prod ν) →
      (∀ᵐ x ∂μ, Integrable (fun y => f (x,y)) ν) ∧
      (∀ᵐ y ∂ν, Integrable (fun x => f (x,y)) μ) ∧
      Integrable (fun x => ∫ y, f (x,y) ∂ν) μ ∧ Integrable (fun y => ∫ x, f (x,y) ∂μ) ν ∧
      (∫ z, f z ∂μ.prod ν) = (∫ x, ∫ y, f (x,y) ∂ν ∂μ) ∧
      (∫ z, f z ∂μ.prod ν) = ∫ y, ∫ x, f (x,y) ∂μ ∂ν) :=
  ⟨product μ ν,fun _ => tonelli μ ν,fun _ => fubini⟩

noncomputable def entry (m n : ℕ) : ℝ :=
  (if n = m then 1 else 0) - (if m = n+1 then 1 else 0)

/-- ana.measure.false-fubini.witness. Both indices start at zero. -/
theorem falseFubini :
    (∀ m, HasSum (fun n => entry m n) (if m = 0 then 1 else 0)) ∧
    (∀ n, HasSum (fun m => entry m n) 0) ∧
    HasSum (fun m => ∑' n, entry m n) 1 ∧ HasSum (fun n => ∑' m, entry m n) 0 ∧
    ¬ Summable (fun m => ∑' n, |entry m n|) := by
  have row (m : ℕ) : HasSum (fun n => entry m n) (if m = 0 then 1 else 0) := by
    cases m with
    | zero => simpa [entry] using hasSum_ite_eq 0 (1 : ℝ) (β := ℕ)
    | succ k =>
      simpa [entry, eq_comm] using (hasSum_ite_eq (k+1) (1 : ℝ)).sub (hasSum_ite_eq k 1)
  have col (n : ℕ) : HasSum (fun m => entry m n) 0 := by
    simpa [entry, eq_comm] using (hasSum_ite_eq n (1 : ℝ)).sub (hasSum_ite_eq (n+1) 1)
  refine ⟨row, col, ?_, ?_, ?_⟩
  · simp_rw [fun m => (row m).tsum_eq]
    exact hasSum_ite_eq 0 1
  · simp_rw [fun n => (col n).tsum_eq]
    exact hasSum_zero
  · intro h
    obtain ⟨m, hm⟩ := (h.tendsto_atTop_zero.eventually (gt_mem_nhds zero_lt_one)).exists
    have le := (row m).summable.abs.le_tsum m fun n _ => abs_nonneg _
    exact hm.not_ge (by simpa [entry] using le)

/-- ana.measure.false-fubini.witness, correction for nonnegative entries (infinite sums allowed). -/
theorem nonnegative (a : ℕ → ℕ → ℝ≥0∞) :
    (∑' m, ∑' n, a m n) = ∑' n, ∑' m, a m n := by
  have t := tonelli count count (f := Function.uncurry a) (measurable_of_countable _)
  simpa only [lintegral_count,Function.uncurry_apply_pair] using t.2.2.1.symm.trans t.2.2.2

private lemma sumCount {g : ℕ → ℝ} (h : Integrable g count) :
    (∫ i, g i ∂count) = ∑' i, g i := by
  simpa [Measure.real] using integral_countable h

private lemma counted {g : ℕ × ℕ → ℝ} (h : Integrable g (count.prod count)) :
    (∫ z, g z ∂count.prod count) = ∑' m, ∑' n, g (m,n) := by
  have row := ae_count_iff.mp (inner h)
  have summ : Integrable (fun m => ∫ n, g (m,n) ∂count) count := by
    apply ((parts h).1.sub (parts h.neg).1).congr
    exact Eventually.of_forall fun m =>
      (integral_eq_lintegral_pos_part_sub_lintegral_neg_part (row m)).symm
  rw [realCase h,sumCount summ]
  exact tsum_congr fun m => sumCount (row m)

/-- ana.measure.false-fubini.witness, correction for absolutely summable entries. -/
theorem absolute (a : ℕ → ℕ → ℝ) (rows : ∀ m, Summable (fun n => |a m n|))
    (total : Summable fun m => ∑' n, |a m n|) :
    (∑' m, ∑' n, a m n) = ∑' n, ∑' m, a m n := by
  have h : Integrable (Function.uncurry a) (count.prod count) := by
    refine ⟨(measurable_of_countable _).aestronglyMeasurable,hasFiniteIntegral_iff_eNorm.mpr ?_⟩
    rw [(positive (μ := count) (ν := count)
      (f := fun z => ‖Function.uncurry a z‖ₑ) (measurable_of_countable _)).2]
    simp only [lintegral_count,Function.uncurry_apply_pair,← ofReal_norm,Real.norm_eq_abs]
    simp_rw [← fun m => ENNReal.ofReal_tsum_of_nonneg (fun n => abs_nonneg (a m n)) (rows m)]
    exact total.tsum_ofReal_lt_top
  have sw := exchange (μ := (count : Measure ℕ)) (ν := (count : Measure ℕ))
  have k := (sw.integrable_comp_emb MeasurableEquiv.prodComm.measurableEmbedding).mpr h
  exact (counted h).symm.trans ((sw.integral_comp MeasurableEquiv.prodComm.measurableEmbedding
    (Function.uncurry a)).symm.trans (counted k))

end Arche.Lessons.MeasureTheory.Fubini
