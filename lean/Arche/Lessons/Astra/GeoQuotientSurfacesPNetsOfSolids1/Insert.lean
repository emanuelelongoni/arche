import Arche.Lessons.Astra.GeoQuotientSurfacesPNetsOfSolids1.ThreeChains
import Arche.Lessons.Astra.GeoQuotientSurfacesPNetsOfSolids1.Divisors
import Arche.Lessons.Astra.GeoQuotientSurfacesPNetsOfSolids1.Pencil

set_option autoImplicit false
noncomputable section

namespace Arche.Lessons.Astra.GeoQuotientSurfacesPNetsOfSolids1.Insert

open ThreeChains Atlas Topology TopologicalSpace Set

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
  neighborhood : ∀ j, ∃ V : Opens Triple, ∀ z ∈ Y (n j),
    proj (n j) z ∈ range (d j) ↔ proj (n j) z ∈ V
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
  rw [strand,ite_eq_right h]
  refine ⟨?_,fun h => ⟨z,h,rfl⟩⟩
  rintro ⟨u,hu,he⟩
  have eq : u = z := D.glue.inc_inj _ he
  subst u; exact hu

lemma separate_arms {j l : J} (h : j ≠ l) {i k : ℕ} (hi : 0 < i) (hk : 0 < k) :
    Disjoint (D.strand j i) (D.strand l k) := by
  rw [strand,strand,ite_eq_right hi.ne',ite_eq_right hk.ne',Set.disjoint_left]
  rintro _ ⟨x,_,rfl⟩ ⟨y,_,e⟩
  exact h (D.sep_inc e.symm)

omit [T2Space B] [LocallyCompactSpace B] in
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
    have ht : Continuous t := (param (k+1)).1.subtype_mk _
    exact (ht.isClosedEmbedding (fun a b e => (param (k+1)).2
      (congrArg (fun z : D.localY j => z.val) e))).isEmbedding
  rw [strand,ite_eq_right (by omega : k+1 ≠ 0)]
  ext x
  constructor
  · rintro ⟨z,hz,rfl⟩
    change z.val ∈ E (D.n j) (k+1) at hz
    rw [(line hk).1] at hz
    obtain ⟨u,hu⟩ := hz
    exact ⟨u,congrArg (D.inc j) (Subtype.ext hu)⟩
  rintro ⟨u,rfl⟩
  exact ⟨t u,by change (t u).val ∈ E (D.n j) (k+1); rw [(line hk).1]; exact ⟨u,rfl⟩,rfl⟩

lemma crossing_point (j : J) {i : ℕ} (hi : i+1 < D.n j) :
    ∃ z : D.localY j, z.val = patch i (0,0) ∧
      D.strand j i ∩ D.strand j (i+1) = {D.inc j z} := by
  have e := incidence (by omega : i < i+1) hi.le
  rw [ite_eq_left rfl] at e
  have h : patch i (0,0) ∈ E (D.n j) i ∩ E (D.n j) (i+1) := by rw [e]; exact rfl
  let z : D.localY j := ⟨_,D.in_local (by omega : 0 < i+1) hi h.2⟩
  refine ⟨z,rfl,?_⟩
  ext x
  constructor
  · rintro ⟨hx,hy⟩
    rw [strand,ite_eq_right (by omega : i+1 ≠ 0)] at hy
    obtain ⟨y,hy,rfl⟩ := hy
    have hm : y.val ∈ E (D.n j) i ∩ E (D.n j) (i+1) := ⟨(D.strand_iff _ _ _).mp hx,hy⟩
    rw [e] at hm
    exact congrArg (D.inc j) (show y = z from Subtype.ext hm)
  rintro rfl
  exact ⟨(D.strand_iff _ _ _).mpr h.1,(D.strand_iff _ _ _).mpr h.2⟩

lemma apart (j : J) {i k : ℕ} (h : i+1 < k) (hk : k < D.n j) :
    Disjoint (D.strand j i) (D.strand j k) := by
  have e := incidence (by omega : i < k) hk.le
  rw [ite_eq_right h.ne'] at e
  rw [Set.disjoint_left]
  rintro x hx hy
  rw [strand,ite_eq_right (by omega : k ≠ 0)] at hy
  obtain ⟨y,hy,rfl⟩ := hy
  have hm : y.val ∈ E (D.n j) i ∩ E (D.n j) k := ⟨(D.strand_iff _ _ _).mp hx,hy⟩
  rw [e] at hm
  exact hm

lemma crossing_axes (j : J) {i : ℕ} (hi : i+1 < D.n j) (p : P)
    (hp : patch i p ∈ D.localY j) :
    (D.inc j ⟨patch i p,hp⟩ ∈ D.strand j i ↔ p.1 = 0) ∧
    (D.inc j ⟨patch i p,hp⟩ ∈ D.strand j (i+1) ↔ p.2 = 0) := by
  simp [D.strand_iff,axes (show i < D.n j by omega)]

def branch (j : J) (m : ℕ) := D.strand j (D.n j - m)

lemma zero_fibre (x : D.X) : D.resolve x = D.o ↔ x ∈ D.central ∨
    ∃ j m, 0 < m ∧ m < D.n j ∧ x ∈ D.branch j m := by
  constructor
  · intro hx
    by_cases hr : D.glue.π x ∈ D.U none
    · exact Or.inl (D.regular_central hx hr)
    obtain ⟨_|j,h⟩ := D.cover.exists_mem (D.glue.π x)
    · contradiction
    obtain ⟨z,rfl⟩ := D.glue.lift (i := some j) x h
    have e : proj (D.n j) z.val = 0 := (D.df j z).symm.trans
      (not_ne_iff.mp (fun hn => hr ((D.regular j _).mpr hn)))
    obtain ⟨i,hi,hin,he⟩ := (exceptional (D.hn j) _).mp ⟨z.property.1,e⟩
    refine Or.inr ⟨j,D.n j - i,by omega,by omega,?_⟩
    rw [branch,show D.n j - (D.n j - i) = i by omega]
    exact (D.strand_iff j i z).mpr he
  rintro (hc|⟨j,m,hm,hmn,hx⟩)
  · exact hc.1
  rw [branch,strand,ite_eq_right (by omega : D.n j - m ≠ 0)] at hx
  obtain ⟨z,hz,rfl⟩ := hx
  apply (D.axis j (D.f (some j) z)).mpr
  rw [D.df,((exceptional (D.hn j) _).mpr ⟨D.n j - m,by omega,by omega,hz⟩).2]
  rfl

theorem net (j : J) :
    (∃ z : D.localY j, z.val = patch 0 (0,0) ∧
      D.central ∩ D.branch j (D.n j - 1) = {D.inc j z}) ∧
    (∀ m, 0 < m → m+1 < D.n j → ∃ z : D.localY j,
      z.val = patch (D.n j - (m+1)) (0,0) ∧
      D.branch j (m+1) ∩ D.branch j m = {D.inc j z}) ∧
    (∀ m, m+1 < D.n j → 0 < m → Disjoint D.central (D.branch j m)) ∧
    (∀ m l, 0 < m → m+1 < l → l < D.n j → Disjoint (D.branch j l) (D.branch j m)) ∧
    (∀ j' m l, j ≠ j' → m < D.n j → l < D.n j' → Disjoint (D.branch j m) (D.branch j' l)) := by
  have hn := D.hn j
  refine ⟨?_,?_,?_,?_,?_⟩
  · rw [branch,show D.n j - (D.n j - 1) = 1 by omega]
    exact D.crossing_point j (i := 0) hn
  · intro m hm hmn
    rw [branch,branch,show D.n j - m = D.n j - (m+1) + 1 by omega]
    exact D.crossing_point j (by omega)
  · intro m h hm
    exact D.apart j (i := 0) (k := D.n j - m) (by omega) (by omega)
  · intro m l hm h hl
    exact D.apart j (i := D.n j - l) (k := D.n j - m) (by omega) (by omega)
  intro j' m l ne hm hl
  exact D.separate_arms ne (Nat.sub_pos_of_lt hm) (Nat.sub_pos_of_lt hl)

def plane (j : J) (i : ℕ) := patch i ⁻¹' D.localY j

omit [T2Space B] [LocallyCompactSpace B] in
lemma open_plane (j : J) {i : ℕ} (hi : i < D.n j) : IsOpen (D.plane j i) := by
  obtain ⟨V,hV⟩ := D.neighborhood j
  have he : D.plane j i = (proj (D.n j) ∘ patch i) ⁻¹' (V : Set Triple) := by
    ext p
    have hy : patch i p ∈ Y (D.n j) := ⟨i,hi,p,rfl⟩
    exact (and_iff_right hy).trans (hV _ hy)
  rw [he]
  exact V.isOpen.preimage (holo i _ hi).continuous

def patchHomeo (j : J) (i : ℕ) :
    D.plane j i ≃ₜ {z : D.localY j // z.val ∈ domain i} where
  toFun p := ⟨⟨patch i p.val,p.property⟩,inside _ _⟩
  invFun z := ⟨coords i z.val.val,show patch i (coords i z.val.val) ∈ D.localY j by
    rw [inverse i z.val.property.1 z.property]; exact z.val.property⟩
  left_inv p := Subtype.ext (Atlas.recover _ _)
  right_inv z := Subtype.ext (Subtype.ext (inverse _ z.val.property.1 z.property))
  continuous_toFun := ((continuous_patch i).comp continuous_subtypeVal).subtype_mk _ |>.subtype_mk _
  continuous_invFun := by
    have hf : Continuous (fun z : {z : D.localY j // z.val ∈ domain i} =>
        (⟨z.val.val,z.property⟩ : domain i)) :=
      (continuous_subtypeVal.comp continuous_subtypeVal).subtype_mk _
    exact ((continuous_coords i).domRestrict.comp hf).subtype_mk _

def chartMap (j : J) (i : ℕ) (p : D.plane j i) := D.inc j ⟨patch i p.val,p.property⟩

lemma open_chart (j : J) (i : ℕ) : IsOpenEmbedding (D.chartMap j i) :=
  (show IsOpenEmbedding (D.inc j) from D.glue.piece _).comp
    ((IsOpen.isOpenEmbedding_subtypeVal ((open_domain i).preimage
      (continuous_subtypeVal (p := fun z => z ∈ D.localY j)))).comp
        (D.patchHomeo j i).isOpenEmbedding)

lemma chart_cover (j : J) (z : D.localY j) :
    ∃ i < D.n j, D.inc j z ∈ range (D.chartMap j i) := by
  obtain ⟨i,hi,p,he⟩ := z.property.1
  refine ⟨i,hi,⟨p,show patch i p ∈ D.localY j by rw [he]; exact z.property⟩,?_⟩
  exact congrArg (D.inc j) (Subtype.ext he)

lemma no_triple (j : J) {m l r : ℕ} (hm : 0 < m) (h : m < l)
    (hl : l < r) (hr : r ≤ D.n j) :
    D.branch j m ∩ D.branch j l ∩ D.branch j r = ∅ := by
  apply eq_empty_of_subset_empty
  intro x hx
  exact Set.disjoint_left.mp (D.apart j (i := D.n j - r) (k := D.n j - m)
    (by omega) (by omega)) hx.2 hx.1.1

abbrev knots := Option (Σ j, Fin (D.n j - 1))

omit [T2Space B] [LocallyCompactSpace B] in
lemma count [Fintype J] : Fintype.card D.knots = (∑ j, (D.n j - 1)) + 1 := by
  simp [knots,Fintype.card_sigma]

theorem regular_embedding : IsOpenEmbedding (D.glue.inc none : D.U none → D.X) :=
  D.glue.piece none

lemma cover_glued (x : D.X) : x ∈ range (D.glue.inc none) ∨
    ∃ j i, i < D.n j ∧ x ∈ range (D.chartMap j i) := by
  obtain ⟨i,hi⟩ := D.cover.exists_mem (D.glue.π x)
  obtain ⟨y,rfl⟩ := D.glue.lift (i := i) x hi
  cases i with
  | none => exact Or.inl ⟨y,rfl⟩
  | some j => exact Or.inr ⟨j,D.chart_cover j y⟩

end Corners

open Filter

/-- Holomorphic chart change, specified on the common part only. -/
def Change {S : Type} {U V : Set P} (u : U → S) (v : V → S) :=
  ∀ p q, u p = v q → ∃ F : P → P, DifferentiableAt ℂ F p.val ∧
    ∀ᶠ x in 𝓝 p.val, ∀ hx y, u ⟨x,hx⟩ = v y → F x = y.val

namespace Corners
variable (D : Corners B Q J)

/-- A regular chart and its expression near each cyclic neighbourhood in
hypersurface coordinates. On the smooth part of the hypersurface the inverse
coordinates locally extend to the ambient three-space. -/
structure Regular where
  dom : Opens P
  u : dom → D.U none
  emb : IsOpenEmbedding u
  mixed : ∀ j (p : dom) (y : D.U (some j)), (u p).val = y.val →
    ∃ (F : P → Triple) (H : Triple → P),
      DifferentiableAt ℂ F p.val ∧ DifferentiableAt ℂ H (D.d j y) ∧
      (∀ᶠ x in 𝓝 p.val, ∀ hx (z : D.U (some j)), (u ⟨x,hx⟩).val = z.val → F x = D.d j z) ∧
      (∀ᶠ x in 𝓝 (D.d j y), ∀ (z : D.U (some j)), D.d j z = x →
        ∀ w, (u w).val = z.val → H x = w.val)

variable [T2Space B] [LocallyCompactSpace B]

def reg (r : D.Regular) (x : r.dom) := D.glue.inc none (r.u x)

lemma sameCorner (j : J) (i k : ℕ) : Change (D.chartMap j i) (D.chartMap j k) := by
  intro p q e
  have he : patch i p.val = patch k q.val :=
    congrArg (fun z : D.localY j => z.val) (D.glue.inc_inj (some j) e)
  refine ⟨coords k ∘ patch i,Atlas.overlap _ _ _ (by rw [he]; exact inside _ _),?_⟩
  filter_upwards with x hx y h
  have eq : patch i x = patch k y.val :=
    congrArg (fun z : D.localY j => z.val) (D.glue.inc_inj (some j) h)
  exact (congrArg (coords k) eq).trans (Atlas.recover _ _)

lemma toRegular (j : J) (r : D.Regular) {i : ℕ} (hi : i < D.n j) :
    Change (D.chartMap j i) (D.reg r) := by
  intro p q e
  let z : D.localY j := ⟨patch i p.val,p.property⟩
  obtain ⟨_,H,_,hh,_,he⟩ := r.mixed j q (D.f (some j) z) (congrArg D.glue.π e.symm)
  rw [D.df] at hh he
  have hp := holo i _ hi p.val
  refine ⟨H ∘ proj (D.n j) ∘ patch i, hh.comp p.val hp,?_⟩
  filter_upwards [hp.continuousAt.eventually he] with x hx h y eq
  let w : D.localY j := ⟨patch i x,h⟩
  exact hx _ (D.df j w) y (congrArg D.glue.π eq.symm)

lemma fromRegular (j : J) (r : D.Regular) (i : ℕ) :
    Change (D.reg r) (D.chartMap j i) := by
  intro p q e
  let z : D.localY j := ⟨patch i q.val,q.property⟩
  have eq : (r.u p).val = (D.f (some j) z).val := congrArg D.glue.π e
  obtain ⟨F,_,hf,_,he,_⟩ := r.mixed j p (D.f (some j) z) eq
  have hp : F p.val = proj (D.n j) z.val :=
    (he.self_of_nhds p.property _ eq).trans (D.df j z)
  have hz : proj (D.n j) z.val ≠ 0 := by
    rw [← D.df]
    exact (D.regular j _).mp (by rw [← eq]; exact (r.u p).property)
  suffices ∃ (k : ℕ) (g : Triple → P), DifferentiableAt ℂ g (F p.val) ∧
      (∀ᶠ x in 𝓝 p.val, ∀ (w : D.localY j), F x = proj (D.n j) w.val →
        patch k (g (F x)) = w.val) by
    obtain ⟨k,g,hg,hw⟩ := this
    have d : patch k (g (F p.val)) ∈ domain i := by
      rw [hw.self_of_nhds z hp]; exact inside _ _
    refine ⟨(coords i ∘ patch k) ∘ (g ∘ F),
      (Atlas.overlap _ _ _ d).comp p.val (f := g ∘ F) (hg.comp _ hf),?_⟩
    filter_upwards [hw,he] with x ex ex' hx y ey
    let w : D.localY j := ⟨patch i y.val,y.property⟩
    have a := (ex' hx _ (show (r.u ⟨x,hx⟩).val = (D.f (some j) w).val from
      congrArg D.glue.π ey)).trans (D.df j w)
    exact (congrArg (coords i) (ex w a)).trans (Atlas.recover _ _)
  by_cases ha : (F p.val).1 ≠ 0
  · refine ⟨D.n j-1,onA,by unfold onA; fun_prop (disch := assumption),?_⟩
    filter_upwards [(continuousAt_fst.comp hf.continuousAt).eventually_ne ha] with x h w ew
    change (F x).1 ≠ 0 at h
    rw [ew] at h ⊢
    exact inA (D.hn j) w.property.1 h
  have hb : (F p.val).2.1 ≠ 0 := by
    rw [hp] at ha ⊢
    intro h
    have h3 := Atlas.equation z.property.1
    rw [h,mul_zero] at h3
    exact hz (Prod.ext (not_ne_iff.mp ha) (Prod.ext h (eq_zero_of_pow_eq_zero h3.symm)))
  refine ⟨0,onB,by unfold onB; fun_prop (disch := assumption),?_⟩
  filter_upwards [hf.continuousAt.snd.fst.eventually_ne hb] with x h w ew
  rw [ew] at h ⊢
  exact inB (D.hn j) w.property.1 h

/-- Combined charts, retaining both families. -/
inductive Included (R : Set D.Regular) : (U : Set P) → (U → D.X) → Prop
  | regular (r : D.Regular) (hr : r ∈ R) : Included R r.dom (D.reg r)
  | corner (j : J) (i : ℕ) (hi : i < D.n j) : Included R (D.plane j i) (D.chartMap j i)

theorem surface (R : Set D.Regular)
    (cover : ∀ b : D.U none, ∃ r ∈ R, b ∈ range r.u)
    (changes : ∀ r ∈ R, ∀ s ∈ R, Change r.u s.u) :
    T2Space D.X ∧
    (∀ x : D.X, ∃ U u, D.Included R U u ∧ x ∈ range u) ∧
    (∀ U u, D.Included R U u → IsOpen U ∧ IsOpenEmbedding u) ∧
    (∀ U u, D.Included R U u → ∀ V v, D.Included R V v → Change u v) := by
  refine ⟨D.resolution.1,?_,?_,?_⟩
  · intro x
    rcases D.cover_glued x with ⟨b,rfl⟩|⟨j,i,hi,hx⟩
    · obtain ⟨r,hr,p,rfl⟩ := cover b
      exact ⟨_,_,.regular r hr,p,rfl⟩
    exact ⟨_,_,.corner j i hi,hx⟩
  · rintro _ _ (⟨r,_⟩|⟨j,i,hi⟩)
    · exact ⟨r.dom.isOpen,D.regular_embedding.comp r.emb⟩
    exact ⟨D.open_plane j hi,D.open_chart j i⟩
  rintro _ _ (⟨r,hr⟩|⟨j,i,hi⟩) _ _ (⟨s,hs⟩|⟨l,k,hk⟩)
  · intro p q e
    obtain ⟨F,hF,h⟩ := changes r hr s hs p q (D.glue.inc_inj none e)
    refine ⟨F,hF,?_⟩
    filter_upwards [h] with x hx h' y e'
    exact hx h' y (D.glue.inc_inj none e')
  · exact D.fromRegular l r k
  · exact D.toRegular j s hi
  intro p q e
  have he : j = l := D.sep_inc (x := ⟨_,p.property⟩) (y := ⟨_,q.property⟩) e
  subst l
  exact D.sameCorner j i k p q e

abbrev sphere := D.q ⁻¹' ({D.o} : Set Q)

variable [T1Space Q]

def paramCentre (ψ : D.sphere ≃ₜ OnePoint ℂ) : OnePoint ℂ → D.X :=
  Subtype.val ∘ D.centreHomeo.symm ∘ ψ.symm

lemma centre_embedding (ψ : D.sphere ≃ₜ OnePoint ℂ) :
    IsEmbedding (D.paramCentre ψ) ∧ range (D.paramCentre ψ) = D.central ∧
    ∀ x : D.sphere, D.glue.π (D.paramCentre ψ (ψ x)) = x.val := by
  refine ⟨IsEmbedding.subtypeVal.comp (D.centreHomeo.symm.isEmbedding.comp ψ.symm.isEmbedding),
    ?_,?_⟩
  · rw [paramCentre,range_comp,range_comp,ψ.symm.surjective.range_eq,image_univ,
      D.centreHomeo.symm.surjective.range_eq,image_univ,Subtype.range_coe]
  intro x
  simp only [paramCentre,Function.comp_apply,ψ.symm_apply_apply]
  exact congrArg (fun t : D.sphere => t.val) (D.centreHomeo.apply_symm_apply x)

/-- In each corner chart the axis coordinate on the divided sphere is
unchanged by the lift. The lifted map in that coordinate has derivative (0,1). -/
lemma centre_axis (ψ : D.sphere ≃ₜ OnePoint ℂ) (j : J) (x : D.sphere)
    (hx : x.val ∈ D.U (some j)) :
    let b := (D.d j ⟨x.val,hx⟩).2.1
    (∃ h : (0,b) ∈ D.plane j 0, D.paramCentre ψ (ψ x) = D.chartMap j 0 ⟨(0,b),h⟩) ∧
      HasDerivAt (fun t : ℂ => coords 0 (patch 0 (0,t))) ((0,1) : P) b := by
  let a : D.U (some j) := ⟨x.val,hx⟩
  have hx' := (D.centre_embedding ψ).2.2 x
  obtain ⟨z,hz⟩ := D.glue.lift (i := some j) (D.paramCentre ψ (ψ x)) (by rw [hx']; exact hx)
  have he : D.f (some j) z = a := Subtype.ext ((congrArg D.glue.π hz).trans hx')
  have hc : z.val ∈ Divisors.E (D.n j) 0 :=
    (D.central_iff j z).mp (by
      change D.glue.inc (some j) z ∈ D.central
      rw [hz]; exact (D.centreHomeo.symm (ψ.symm (ψ x))).property)
  rw [(Divisors.ends (D.hn j)).1] at hc
  obtain ⟨t,ht⟩ := hc
  have hd := (congrArg (D.d j) he.symm).trans (D.df j z)
  rw [← ht,(Divisors.ends (D.hn j)).2.2.1] at hd
  have e : (D.d j a).2.1 = t := congrArg (fun u : Triple => u.2.1) hd
  have ep : patch 0 (0,(D.d j a).2.1) = z.val := by rw [e]; exact ht
  refine ⟨⟨show patch 0 (0,(D.d j a).2.1) ∈ D.localY j by rw [ep]; exact z.property,?_⟩,?_⟩
  · exact hz.symm.trans (congrArg (D.inc j) (Subtype.ext ep.symm))
  simp only [Atlas.recover]
  exact (hasDerivAt_const _ _).prodMk (hasDerivAt_id' _)

open Arche.Lessons.Invariants.KleinGroup (Pt SL)
open Arche.Lessons.RiemannSurfaces.Shared
open scoped Manifold ContDiff

theorem middle_line {G : Subgroup SL} [Finite G] {N : ℕ} (poles : OrbitForms.Poles G N)
    (a b : Pt) (ab : a ∉ OrbitForms.points G b)
    [ChartedSpace ℂ D.sphere] [IsManifold 𝓘(ℂ) ω D.sphere] [ConnectedSpace D.sphere]
    (q : Pt → D.sphere) (fibres : ∀ p r, q p = q r ↔ p ∈ OrbitForms.points G r)
    (quot : IsQuotientMap (fun x : Pencil.V₀ => q (Projectivization.mk ℂ x.val x.property)))
    (charts : ∀ p, Pencil.LocalChart q p (poles.n p)) :
    ∃ ψ : D.sphere ≃ₜ OnePoint ℂ, (∀ p, ψ (q p) = Pencil.ratio poles a b p) ∧
      Holo ψ ∧ Holo ψ.symm ∧ IsEmbedding (D.paramCentre ψ) ∧
      range (D.paramCentre ψ) = D.central ∧
      ∀ p, D.glue.π (D.paramCentre ψ (Pencil.ratio poles a b p)) = (q p).val := by
  let : CompactSpace D.sphere :=
    isCompact_iff_compactSpace.mp (D.proper.isCompact_preimage isCompact_singleton)
  obtain ⟨ψ,hψ,h,h'⟩ := Pencil.certificate poles a b ab q fibres quot charts
  obtain ⟨emb,im,e⟩ := D.centre_embedding ψ
  exact ⟨ψ,hψ,h,h',emb,im,fun p => by rw [← hψ]; exact e _⟩

end Corners

end Arche.Lessons.Astra.GeoQuotientSurfacesPNetsOfSolids1.Insert

