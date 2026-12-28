import Arche.Lessons.Astra.GeoQuotientSurfacesPNetsOfSolids1.ThreeChains
import Arche.Lessons.Astra.GeoQuotientSurfacesPNetsOfSolids1.Divisors

set_option autoImplicit false
noncomputable section

namespace Arche.Lessons.Astra.GeoQuotientSurfacesPNetsOfSolids1.ThreeChains

open Atlas Topology TopologicalSpace Set

variable {B Q J : Type} [TopologicalSpace B] [TopologicalSpace Q]

/-- Local data on the divided blow-up before resolution. The chart d records
(wⁿ,tⁿ,wt). The index none denotes the complement of the corner origins. -/
structure Corners (B Q J : Type) [TopologicalSpace B] [TopologicalSpace Q] where
  q : B → Q
  o : Q
  proper : IsProperMap q
  onto : Function.Surjective q
  single : ∀ a b, q a ≠ o → q a = q b → a = b
  n : J → ℕ
  hn : ∀ j, 2 ≤ n j
  U : Option J → Opens B
  cover : IsOpenCover U
  sep : ∀ i j, i ≠ j → Disjoint (U (some i) : Set B) (U (some j) : Set B)
  d : ∀ j, U (some j) → Triple
  chart : ∀ j, IsEmbedding (d j)
  corner : ∀ j, 0 ∈ range (d j)
  equation : ∀ j x, (d j x).1 * (d j x).2.1 = (d j x).2.2 ^ n j
  regular : ∀ j (x : U (some j)), x.val ∈ U none ↔ d j x ≠ 0
  axis : ∀ j (x : U (some j)), q x.val = o ↔ (d j x).1 = 0

namespace Corners
variable (D : Corners B Q J)

def localY (j : J) : Set Z := Y (D.n j) ∩ proj (D.n j) ⁻¹' range (D.d j)

def space : Option J → Type
  | none => D.U none
  | some j => D.localY j

instance topo : ∀ i, TopologicalSpace (D.space i)
  | none => inferInstanceAs (TopologicalSpace (D.U none))
  | some j => inferInstanceAs (TopologicalSpace (D.localY j))

instance t2 [T2Space B] : ∀ i, T2Space (D.space i)
  | none => inferInstanceAs (T2Space (D.U none))
  | some j => inferInstanceAs (T2Space (D.localY j))

def f : ∀ i, D.space i → D.U i
  | none => id
  | some j => fun z => Classical.choose (show proj (D.n j) z.val ∈ range (D.d j) from z.property.2)

lemma df (j : J) (z : D.localY j) :
    D.d j (D.f (some j) z) = proj (D.n j) z.val :=
  Classical.choose_spec z.property.2

lemma surj (i) : Function.Surjective (D.f i) := by
  cases i with
  | none => exact Function.surjective_id
  | some j =>
    intro x
    obtain ⟨z,hz,he⟩ : ∃ z ∈ Y (D.n j), proj (D.n j) z = D.d j x := by
      by_cases h : D.d j x = 0
      · have hk : 0 < D.n j := lt_of_lt_of_le (by decide) (D.hn j)
        refine ⟨patch 0 (0,0),⟨0,hk,_,rfl⟩,?_⟩
        rw [formula hk,h]; simp
      obtain ⟨z,⟨hy,hp⟩,_⟩ := fibre (D.hn j) _ (D.equation j x) h
      exact ⟨z,hy,hp⟩
    let y : D.localY j := ⟨z,hz,x,he.symm⟩
    exact ⟨y,(D.chart j).injective ((D.df j y).trans he)⟩

lemma uniq (i) (x y : D.space i) (hx : (D.f i x).val ∈ D.U none)
    (e : D.f i x = D.f i y) : x = y := by
  cases i with
  | none => exact e
  | some j =>
    apply Subtype.ext
    apply (fibre (D.hn j) _ (D.equation j (D.f (some j) x)) ((D.regular j _).mp hx)).unique
    · exact ⟨x.property.1,(D.df j x).symm⟩
    · exact ⟨y.property.1,(D.df j y).symm.trans (congrArg (D.d j) e.symm)⟩

variable [T2Space B] [LocallyCompactSpace B]

lemma proper_piece (i) : IsProperMap (D.f i) := by
  cases i with
  | none => exact isProperMap_id
  | some j =>
    let : LocallyCompactSpace (D.U (some j)) := (D.U (some j)).isOpen.locallyCompactSpace
    refine isProperMap_iff_isCompact_preimage.mpr ⟨?_, ?_⟩
    · apply (D.chart j).isInducing.continuous_iff.mpr
      exact (continuous_proj (D.n j) |>.mono (show D.localY j ⊆ Y (D.n j) from inter_subset_left)
        |>.domRestrict).congr (fun z => (D.df j z).symm)
    intro K hK
    apply (show IsEmbedding (Subtype.val : D.localY j → Z) from IsEmbedding.subtypeVal).isCompact_iff.mpr
    convert Atlas.proper (D.hn j) _ (hK.image (D.chart j).continuous) using 1
    ext z
    constructor
    · rintro ⟨y,hy,rfl⟩
      exact ⟨y.property.1,_,hy,D.df j y⟩
    · rintro ⟨hz,x,hx,e⟩
      let y : D.localY j := ⟨z,hz,x,e⟩
      have hy : D.f (some j) y = x := (D.chart j).injective ((D.df j y).trans e.symm)
      exact ⟨y,show D.f (some j) y ∈ K by rwa [hy],rfl⟩

def glue : Pieces B (Option J) D.space where
  regular := D.U none
  U := D.U
  cover := D.cover
  overlap := by
    rintro (_|i) (_|j) h x hi hj
    · exact hi
    · exact hi
    · exact hj
    exact (Set.disjoint_left.mp (D.sep i j (fun e => h (congrArg some e))) hi hj).elim
  f := D.f
  proper := D.proper_piece
  onto := D.surj
  single := D.uniq
  opens := by
    intro i s hs
    have e : (fun y => (D.f i y).val) '' s ∩ (D.U none : Set B) =
        Subtype.val '' ((D.f i '' sᶜ)ᶜ : Set (D.U i)) ∩ (D.U none : Set B) := by
      ext x
      constructor
      · rintro ⟨⟨y,hy,rfl⟩,hr⟩
        refine ⟨⟨D.f i y,?_,rfl⟩,hr⟩
        rintro ⟨z,hz,hz'⟩
        exact hz ((D.uniq i y z hr hz'.symm) ▸ hy)
      rintro ⟨⟨x,hx,rfl⟩,hr⟩
      obtain ⟨y,rfl⟩ := D.surj i x
      exact ⟨⟨y,by by_contra hn; exact hx ⟨y,hn,rfl⟩,rfl⟩,hr⟩
    rw [e]
    exact ((D.U i).isOpen.isOpenMap_subtypeVal _
      ((D.proper_piece i).isClosedMap _ hs.isClosed_compl).isOpen_compl).inter (D.U none).isOpen

abbrev X := D.glue.X
def resolve := D.q ∘ D.glue.π

theorem resolution :
    T2Space D.X ∧ IsProperMap D.resolve ∧ Function.Surjective D.resolve ∧
    ∀ x y, D.resolve x ≠ D.o → D.resolve x = D.resolve y → x = y := by
  refine ⟨D.glue.separated, D.proper.comp D.glue.proper_projection, ?_, ?_⟩
  · intro q
    obtain ⟨b,rfl⟩ := D.onto q
    obtain ⟨i,hi⟩ := D.cover.exists_mem b
    obtain ⟨y,e⟩ := D.surj i ⟨b,hi⟩
    exact ⟨D.glue.inc i y,congrArg D.q (congrArg Subtype.val e)⟩
  intro x y hx he
  have eq := D.single (D.glue.π x) (D.glue.π y) hx he
  have hr : D.glue.π x ∈ D.U none := by
    obtain ⟨_|j,h⟩ := D.cover.exists_mem (D.glue.π x)
    · exact h
    let u : D.U (some j) := ⟨_,h⟩
    exact (D.regular j u).mpr fun e => hx ((D.axis j u).mpr (by rw [e]; rfl))
  obtain ⟨a,rfl⟩ := D.glue.lift (i := none) x hr
  obtain ⟨b,rfl⟩ := D.glue.lift (i := none) y (by rw [← eq]; exact hr)
  exact congrArg (D.glue.inc none) (D.uniq none a b hr (Subtype.ext eq))

open Divisors

def inc (j : J) : D.localY j → D.X := D.glue.inc (some j)

lemma sep_inc {i j : J} {x : D.localY i} {y : D.localY j} (h : D.inc i x = D.inc j y) :
    i = j := by
  by_contra he
  have hi : D.glue.π (D.inc i x) ∈ D.U (some i) := (D.f (some i) x).property
  rw [h] at hi
  exact Set.disjoint_left.mp (D.sep i j he) hi (D.f (some j) y).property

def central := {x : D.X | D.resolve x = D.o ∧
  ∀ j (z : D.localY j), D.inc j z = x → z.val ∈ E (D.n j) 0}

lemma central_iff (j : J) (z : D.localY j) :
    D.inc j z ∈ D.central ↔ z.val ∈ E (D.n j) 0 := by
  refine ⟨fun h => h.2 j z rfl,fun h => ⟨?_,?_⟩⟩
  · apply (D.axis j (D.f (some j) z)).mpr
    rw [(ends (D.hn j)).1] at h
    obtain ⟨b,hb⟩ := h
    rw [D.df,← hb,(ends (D.hn j)).2.2.1]
  intro i y e
  have he := D.sep_inc e
  subst i
  have : y = z := D.glue.inc_inj (some j) e
  exact this.symm ▸ h

lemma regular_central {x : D.X} (h : D.resolve x = D.o) (r : D.glue.π x ∈ D.U none) :
    x ∈ D.central := by
  refine ⟨h,?_⟩
  rintro j z rfl
  have he := (D.axis j (D.f (some j) z)).mp h
  have nz := (D.regular j (D.f (some j) z)).mp r
  rw [D.df] at he nz
  have h3 := Atlas.equation z.property.1
  rw [he,zero_mul] at h3
  have h0 := eq_zero_of_pow_eq_zero h3.symm
  have hb : (proj (D.n j) z.val).2.1 ≠ 0 := by
    intro e
    apply nz
    exact Prod.ext he (Prod.ext e h0)
  rw [(ends (D.hn j)).1]
  refine ⟨(proj (D.n j) z.val).2.1,?_⟩
  simpa [onB,h0] using inB (D.hn j) z.property.1 hb

def centreMap : D.central → D.q ⁻¹' ({D.o} : Set Q) :=
  fun x => ⟨D.glue.π x.val,x.property.1⟩

lemma centre_bijective : Function.Bijective D.centreMap := by
  constructor
  · rintro ⟨x,hx⟩ ⟨y,hy⟩ e
    have eq : D.glue.π x = D.glue.π y := congrArg Subtype.val e
    apply Subtype.ext
    obtain ⟨i,hi⟩ := D.cover.exists_mem (D.glue.π x)
    obtain ⟨a,rfl⟩ := D.glue.lift (i := i) x hi
    obtain ⟨b,rfl⟩ := D.glue.lift (i := i) y (by rw [← eq]; exact hi)
    apply congrArg (D.glue.inc i)
    cases i with
    | none => exact Subtype.ext eq
    | some j =>
      have ea := hx.2 j a rfl
      have eb := hy.2 j b rfl
      have ed := congrArg (D.d j) (show D.f (some j) a = D.f (some j) b from Subtype.ext eq)
      replace ed := (D.df j a).symm.trans (ed.trans (D.df j b))
      rw [(ends (D.hn j)).1] at ea eb
      obtain ⟨u,hu⟩ := ea
      obtain ⟨v,hv⟩ := eb
      rw [← hu,← hv,(ends (D.hn j)).2.2.1,(ends (D.hn j)).2.2.1] at ed
      have : u = v := congrArg (fun t : Triple => t.2.1) ed
      exact Subtype.ext (hu.symm.trans (this.symm ▸ hv))
  rintro ⟨x,hx⟩
  obtain ⟨_|j,hi⟩ := D.cover.exists_mem x
  · let z := D.glue.inc none ⟨x,hi⟩
    exact ⟨⟨z,D.regular_central hx hi⟩,rfl⟩
  let a : D.U (some j) := ⟨x,hi⟩
  have ea := (D.axis j a).mp hx
  have ec := D.equation j a
  rw [ea,zero_mul] at ec
  let b := (D.d j a).2.1
  have ep : proj (D.n j) (patch 0 (0,b)) = D.d j a := by
    rw [(ends (D.hn j)).2.2.1]
    exact Prod.ext ea.symm (Prod.ext rfl (eq_zero_of_pow_eq_zero ec.symm).symm)
  have he : patch 0 (0,b) ∈ E (D.n j) 0 :=
    (ends (D.hn j)).1.symm ▸ (show patch 0 (0,b) ∈ range (fun t : ℂ => patch 0 (0,t)) from ⟨b,rfl⟩)
  let z : D.localY j := ⟨_,he.1,a,ep.symm⟩
  have ef := (D.chart j).injective ((D.df j z).trans ep)
  exact ⟨⟨D.inc j z,(D.central_iff j z).mpr he⟩,Subtype.ext (congrArg (fun t : D.U (some j) => t.val) ef)⟩

lemma central_closed [T1Space Q] : IsClosed D.central := by
  apply isQuotientMap_quotient_mk'.isClosed_preimage.mp
  rw [isClosed_sigma_iff]
  rintro (_|j)
  · change IsClosed (D.glue.inc none ⁻¹' D.central)
    have he : D.glue.inc none ⁻¹' D.central = (D.resolve ∘ D.glue.inc none) ⁻¹' {D.o} := by
      ext z
      exact ⟨fun h => h.1,fun h => D.regular_central h (D.f none z).property⟩
    rw [he]
    exact isClosed_singleton.preimage (D.resolution.2.1.continuous.comp (D.glue.piece none).continuous)
  change IsClosed (D.inc j ⁻¹' D.central)
  have he : D.inc j ⁻¹' D.central =
      (Subtype.val : D.localY j → Z) ⁻¹' range (point 0) := by
    ext z
    exact (D.central_iff j z).trans (and_iff_right z.property.1)
  rw [he]
  exact (isCompact_range (param 0).1).isClosed.preimage continuous_subtypeVal

def centreHomeo [T1Space Q] : D.central ≃ₜ D.q ⁻¹' ({D.o} : Set Q) := by
  have hc : IsCompact D.central :=
    (D.resolution.2.1.isCompact_preimage (isCompact_singleton (x := D.o))).of_isClosed_subset
      D.central_closed (fun _ hx => hx.1)
  let : CompactSpace D.central := isCompact_iff_compactSpace.mp hc
  exact Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective _ D.centre_bijective)
    ((D.glue.projection.comp continuous_subtypeVal).subtype_mk _)

/-- Index i counts outwards from the middle, so the atom's m is n(j)-i. -/
def strand (j : J) (i : ℕ) : Set D.X :=
  if i = 0 then D.central else D.inc j '' {z | z.val ∈ E (D.n j) i}

lemma strand_iff (j : J) (i : ℕ) (z : D.localY j) :
    D.inc j z ∈ D.strand j i ↔ z.val ∈ E (D.n j) i := by
  by_cases h : i = 0
  · subst i; exact D.central_iff j z
  rw [strand,if_neg h]
  exact mem_image_iff_of_injective (show Function.Injective (D.inc j) from D.glue.inc_inj _) _

lemma separate_arms {j l : J} (h : j ≠ l) {i k : ℕ} (hi : 0 < i) (hk : 0 < k) :
    Disjoint (D.strand j i) (D.strand l k) := by
  rw [strand,strand,if_neg hi.ne',if_neg hk.ne',Set.disjoint_left]
  rintro _ ⟨x,_,rfl⟩ ⟨y,_,e⟩
  exact h (D.sep_inc e.symm)

lemma in_local {j : J} {i : ℕ} (hi : 0 < i) (hin : i < D.n j) {z : Z}
    (h : z ∈ E (D.n j) i) : z ∈ D.localY j := by
  have he := (exceptional (D.hn j) z).mpr ⟨i,hi,hin,h⟩
  exact ⟨he.1,show proj (D.n j) z ∈ range (D.d j) by rw [he.2]; exact D.corner j⟩

lemma arm_line (j : J) (k : ℕ) (hk : k+1 < D.n j) :
    Line (D.n j) k ∧ ∃ t : OnePoint ℂ → D.localY j,
      (∀ u, (t u).val = point (k+1) u) ∧ IsEmbedding (D.inc j ∘ t) ∧
      D.strand j (k+1) = range (D.inc j ∘ t) := by
  let t : OnePoint ℂ → D.localY j := fun u =>
    ⟨point (k+1) u, D.in_local (by omega : 0 < k+1) hk (by rw [(line hk).1]; exact ⟨u,rfl⟩)⟩
  refine ⟨line hk,t,fun _ => rfl,?_,?_⟩
  · apply (show IsOpenEmbedding (D.inc j) from D.glue.piece _).isEmbedding.comp
    exact ((param _).1.subtype_mk _).isEmbedding_of_compact
      (fun a b e => (param _).2 (congrArg Subtype.val e))
  rw [strand,if_neg (by omega : k+1 ≠ 0)]
  ext x
  constructor
  · rintro ⟨z,hz,rfl⟩
    change z.val ∈ E (D.n j) (k+1) at hz
    rw [(line hk).1] at hz
    obtain ⟨u,hu⟩ := hz
    exact ⟨u,congrArg (D.inc j) (Subtype.ext hu)⟩
  rintro ⟨u,rfl⟩
  exact ⟨t u,by change (t u).val ∈ E (D.n j) (k+1); rw [(line hk).1]; exact ⟨u,rfl⟩,rfl⟩

