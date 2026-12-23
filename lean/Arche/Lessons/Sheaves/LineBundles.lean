import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Topology.UnitInterval
import Mathlib.Topology.Algebra.Group.Units
import Mathlib.Algebra.Module.TransferInstance
import Mathlib.Topology.Order.IntermediateValue
import Arche.Lessons.Sheaves.Bundles
import Arche.Lessons.Sheaves.Cech

/-! # Line bundles are cocycles -/

open TopologicalSpace Topology Set
open scoped unitInterval
noncomputable section
namespace Arche.Lessons.Sheaves.LineBundles
open Bundles

variable {K : Type} [RCLike K] {X : Type} [TopologicalSpace X]

/-! ## The trivial bundle and part (c) -/

/-- The group structure carried over by a bijection makes the bijection additive. -/
def additive {F : Type} (φ : F ≃ K) : letI := φ.addCommGroup; F ≃+ K :=
  letI := φ.addCommGroup
  { φ with map_add' := fun _ _ => φ.apply_symm_apply _ }

lemma additive_dim {F : Type} (φ : F ≃ K) : letI := φ.addCommGroup
    letI := (additive φ).module K
    Module.finrank K F = 1 := by
  let i₁ : AddCommGroup F := φ.addCommGroup
  let i₂ : Module K F := (additive φ).module K
  exact ((additive φ).linearEquiv K).finrank_eq.trans (Module.finrank_self K)

/-- A space over `X` whose fibres are identified with `K`; the vector space structures are carried
over from `K`. -/
def familyOf (L : Type) [TopologicalSpace L] (p : L → X) (hp : Continuous p)
    (φ : ∀ x, {l : L // p l = x} ≃ K) : Family K X where
  L := L
  p := p
  continuous_p := hp
  grp x := (φ x).addCommGroup
  mod x := letI := (φ x).addCommGroup; (additive (φ x)).module K
  dim x := additive_dim (φ x)

lemma familyOf_linear (L : Type) [TopologicalSpace L] (p : L → X) (hp : Continuous p)
    (φ : ∀ x, {l : L // p l = x} ≃ K) (x : X) :
    IsLinearMap (M₂ := (familyOf L p hp φ).Fibre x) K fun t : K => (φ x).symm t where
  map_add a b := congrArg (φ x).symm (congrArg₂ (· + ·) ((φ x).apply_symm_apply a).symm
    ((φ x).apply_symm_apply b).symm)
  map_smul a b := congrArg (φ x).symm (congrArg (a • ·) ((φ x).apply_symm_apply b).symm)

/-- The fibre of `X × K` is `K`. -/
def fibreEquiv (x : X) : {l : X × K // l.1 = x} ≃ K where
  toFun l := l.1.2
  invFun t := ⟨(x, t), rfl⟩
  left_inv := by rintro ⟨⟨_, t⟩, rfl⟩; rfl
  right_inv _ := rfl

variable (K X) in
/-- The trivial bundle `X × K`. -/
def trivialFamily : Family K X := familyOf (X × K) Prod.fst continuous_fst fibreEquiv

lemma trivial_sm (a : K) (x : X) (t : K) : (trivialFamily K X).sm a ((x, t) : X × K) = ((x, a * t) : X × K) := rfl

variable (K X) in
def trivialBundle : LineBundle K X where
  toFamily := trivialFamily K X
  frames _ := ⟨⊤, trivial, ⟨{
    homeo := show (⊤ : Opens X) × K ≃ₜ Prod.fst ⁻¹' ((⊤ : Opens X) : Set X) from
      { toFun := fun y => ⟨(y.1.1, y.2), trivial⟩
        invFun := fun l => (⟨(l.1 : X × K).1, trivial⟩, (l.1 : X × K).2)
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl
        continuous_toFun := ((continuous_subtypeVal.comp continuous_fst).prodMk
          continuous_snd).subtype_mk _
        continuous_invFun := ((continuous_fst.comp continuous_subtypeVal).subtype_mk _).prodMk
          (continuous_snd.comp continuous_subtypeVal) }
    proj := fun _ => rfl
    linear := fun _ => ⟨fun _ _ => rfl, fun _ _ => rfl⟩ }⟩⟩

lemma trivial_nz (x : X) {t : K} (h : t ≠ 0) : (trivialBundle K X).NZ ((x, t) : X × K) := fun h0 =>
  h (congrArg (fibreEquiv (K := K) x) h0)

/-- A continuous section without zeros. -/
def HasSection (E : LineBundle K X) : Prop :=
  ∃ (s : X → E.L) (hs : ∀ x, E.p (s x) = x), Continuous s ∧ ∀ x, (⟨s x, hs x⟩ : E.Fibre x) ≠ 0

/-- Step 4. A section `s` without zeros gives the isomorphism `(x, t) ↦ t s(x)`. -/
theorem trivial_iff (E : LineBundle K X) : Nonempty (Iso (trivialBundle K X) E) ↔ HasSection E := by
  constructor
  · rintro ⟨i⟩
    refine ⟨fun x => i.homeo ((x, 1) : X × K), fun x => i.proj _,
      i.homeo.continuous.comp (continuous_id.prodMk continuous_const), fun x => ?_⟩
    exact (nz_coe _).1 (i.nz (trivial_nz x one_ne_zero))
  · rintro ⟨s, hs, cs, nz⟩
    let s₀ : Lift (trivialBundle K X) (id : X → X) := ⟨fun x => ((x, 1) : X × K),
      continuous_id.prodMk continuous_const, fun _ => rfl, fun x => trivial_nz x one_ne_zero⟩
    let s₁ : Lift E (id : X → X) := ⟨s, cs, hs, fun x => (nz_coe (⟨s x, hs x⟩ : E.Fibre x)).2 (nz x)⟩
    refine iso_of_same IsQuotientMap.id (s := s₀) (s' := s₁) fun x y a e h => ?_
    obtain rfl : y = x := e
    rw [← ratio_unique (s₀.nz y) ((one_sm _).trans h), one_sm]

/-! ## Step 1: from bundles to cocycles -/

variable {m : ℕ} {U : Fin m → Opens X}

/-- The sheaf `𝒞*` of continuous functions without zeros; the group is written additively. -/
abbrev Cst (K : Type) [RCLike K] (X : Type) [TopologicalSpace X] : Presheaf X :=
  continuousSheaf X (Additive Kˣ)

/-- A continuous function without zeros is a section of `𝒞*`. -/
def unitSec {V : Opens X} (a : V → K) (ha : Continuous a) (h : ∀ x, a x ≠ 0) :
    (Cst K X).sec V :=
  ⟨fun x => .ofMul (Units.mk0 (a x) (h x)),
    continuous_ofMul.comp (Units.isEmbedding_val₀.continuous_iff.2 ha)⟩

/-- The value in `K` of a section of `𝒞*`. -/
def val {V : Opens X} (a : (Cst K X).sec V) (x : V) : K := ((a.1 x).toMul : K)

lemma val_ne {V : Opens X} (a : (Cst K X).sec V) (x : V) : val a x ≠ 0 := Units.ne_zero _

lemma val_add {V : Opens X} (a b : (Cst K X).sec V) (x : V) : val (a + b) x = val a x * val b x := rfl

lemma val_res {V W : Opens X} (h : W ≤ V) (a : (Cst K X).sec V) (x : W) :
    val ((Cst K X).res h a) x = val a ⟨x, h x.2⟩ := rfl

lemma val_continuous {V : Opens X} (a : (Cst K X).sec V) : Continuous (val a) :=
  Units.continuous_val.comp (continuous_toMul.comp a.2)

lemma val_ext {V : Opens X} {a b : (Cst K X).sec V} (h : ∀ x, val a x = val b x) : a = b :=
  Subtype.ext (funext fun x => congrArg Additive.ofMul (Units.ext (h x)))

/-- `e_j = c_ij e_i` on `U_i ∩ U_j`. -/
def Describes {E : LineBundle K X} (e : ∀ i, Frame E.toFamily (U i)) (c : Z1 (Cst K X) U) : Prop :=
  ∀ i j x (hx : x ∈ U i ⊓ U j),
    (e j).s ⟨x, hx.2⟩ = E.sm (val (c.1 i j) ⟨x, hx⟩) ((e i).s ⟨x, hx.1⟩)

variable {E E' : LineBundle K X}

/-- The functions `c_ij` exist, are continuous and form a cocycle. -/
lemma exists_describes (e : ∀ i, Frame E.toFamily (U i)) : ∃ c : Z1 (Cst K X) U, Describes e c := by
  have ex (i j) (x : (U i ⊓ U j : Opens X)) : ∃ a : K,
      (e j).s ⟨x, x.2.2⟩ = E.sm a ((e i).s ⟨x, x.2.1⟩) :=
    exists_ratio ((e i).nz_s _) (by rw [Frame.p_s, Frame.p_s])
  choose a ha using ex
  have ca (i j) : Continuous (a i j) :=
    continuous_ratio ((e i).continuous_s.comp (continuous_subtypeVal.subtype_mk _))
      ((e j).continuous_s.comp (continuous_subtypeVal.subtype_mk _)) (fun _ => (e i).nz_s _) (ha i j)
  have na (i j x) : a i j x ≠ 0 := ne_zero_of_nz (ha i j x ▸ (e j).nz_s _)
  refine ⟨⟨fun i j => unitSec (a i j) (ca i j) (na i j), fun i j k => val_ext fun x => ?_⟩,
    fun i j x hx => ha i j ⟨x, hx⟩⟩
  obtain ⟨x, ⟨hi, hj⟩, hk⟩ := x
  change a i j ⟨x, hi, hj⟩ * a j k ⟨x, hj, hk⟩ = a i k ⟨x, hi, hk⟩
  refine ratio_unique ((e i).nz_s ⟨x, hi⟩) ?_
  rw [mul_comm, ← sm_sm, ← ha i j ⟨x, hi, hj⟩, ← ha j k ⟨x, hj, hk⟩, ← ha i k ⟨x, hi, hk⟩]

/-- Other frames `b_i e_i` replace `c_ij` by `c_ij b_j / b_i`, so the class is the same. -/
lemma cls_frames {e e' : ∀ i, Frame E.toFamily (U i)} {c c' : Z1 (Cst K X) U} (h : Describes e c)
    (h' : Describes e' c') : cls (Cst K X) U c' = cls (Cst K X) U c := by
  have ex (i) (x : U i) : ∃ b : K, (e' i).s x = E.sm b ((e i).s x) :=
    exists_ratio ((e i).nz_s _) (by rw [Frame.p_s, Frame.p_s])
  choose b hb using ex
  have cb (i) : Continuous (b i) :=
    continuous_ratio (e i).continuous_s (e' i).continuous_s (e i).nz_s (hb i)
  have nb (i x) : b i x ≠ 0 := ne_zero_of_nz (hb i x ▸ (e' i).nz_s _)
  refine (cls_eq_iff c' c).2 ⟨fun i => unitSec (b i) (cb i) (nb i), fun i j => ?_⟩
  rw [sub_eq_sub_iff_add_eq_add]
  refine val_ext fun ⟨x, hx⟩ => ?_
  rw [val_add, val_add, val_res, val_res]
  change val (c'.1 i j) _ * b i ⟨x, hx.1⟩ = b j ⟨x, hx.2⟩ * val (c.1 i j) _
  refine ratio_unique ((e i).nz_s ⟨x, hx.1⟩) ?_
  rw [← sm_sm, ← hb, ← h' i j x hx, hb, h i j x hx, sm_sm]

/-- The frames `b_i e_i`. -/
lemma change_frames {e : ∀ i, Frame E.toFamily (U i)} {c c' : Z1 (Cst K X) U} (h : Describes e c)
    (hc : cls (Cst K X) U c' = cls (Cst K X) U c) :
    ∃ e' : ∀ i, Frame E.toFamily (U i), Describes e' c' := by
  obtain ⟨b, hb⟩ := (cls_eq_iff c' c).1 hc
  refine ⟨fun i => frameOf (fun x => E.sm (val (b i) x) ((e i).s x))
    ((val_continuous _).sm (e i).continuous_s) (fun x => by rw [p_sm, Frame.p_s])
    fun x => NZ.sm ((e i).nz_s x) (val_ne _ _), fun i j x hx => ?_⟩
  have := congrArg (fun a => val a ⟨x, hx⟩) (sub_eq_sub_iff_add_eq_add.1 (hb i j))
  simp only [val_add, val_res] at this
  rw [frameOf_s, frameOf_s, h i j x hx, sm_sm, sm_sm, this]

/-- An isomorphism carries frames to frames with the same cocycle. -/
lemma carry (i : Iso E E') {e : ∀ i, Frame E.toFamily (U i)} {c : Z1 (Cst K X) U}
    (h : Describes e c) : ∃ e' : ∀ i, Frame E'.toFamily (U i), Describes e' c := by
  refine ⟨fun a => frameOf (fun x => i.homeo ((e a).s x))
    (i.homeo.continuous.comp (e a).continuous_s) (fun x => by rw [i.proj, Frame.p_s])
    fun x => i.nz ((e a).nz_s x), fun a b x hx => ?_⟩
  rw [frameOf_s, frameOf_s, h a b x hx, i.sm]

/-- If two bundles have the same cocycle, the maps `e_i(x) ↦ e_i'(x)` fit together. -/
lemma iso_of_describes (hU : ⨆ i, U i = ⊤) {e : ∀ i, Frame E.toFamily (U i)}
    {e' : ∀ i, Frame E'.toFamily (U i)} {c : Z1 (Cst K X) U} (h : Describes e c)
    (h' : Describes e' c) : Nonempty (Iso E E') := by
  let q : (Σ i, U i) → X := fun y => y.2.1
  have hq : IsQuotientMap q := by
    refine IsOpenMap.isQuotientMap (isOpenMap_sigma.2 fun i => (U i).2.isOpenMap_subtypeVal)
      (continuous_sigma fun i => continuous_subtypeVal) fun x => ?_
    obtain ⟨i, hi⟩ := Opens.mem_iSup.1 (show x ∈ ⨆ i, U i from hU ▸ trivial)
    exact ⟨⟨i, x, hi⟩, rfl⟩
  let lift {E : LineBundle K X} (e : ∀ i, Frame E.toFamily (U i)) : Lift E q :=
    ⟨fun y => (e y.1).s y.2, continuous_sigma fun i => (e i).continuous_s,
      fun y => (e y.1).p_s y.2, fun y => (e y.1).nz_s y.2⟩
  refine iso_of_same hq (s := lift e) (s' := lift e') ?_
  rintro ⟨i, x, hi⟩ ⟨j, y, hj⟩ a r hr
  obtain rfl : y = x := r
  have := h i j y ⟨hi, hj⟩
  rw [ratio_unique ((e i).nz_s _) (hr.symm.trans this)]
  exact h' i j y ⟨hi, hj⟩

/-! ## Step 2: from cocycles to bundles -/

section Glue
variable (c : Z1 (Cst K X) U)

/-- The number `c_ij(x)`, and `1` outside `U_i ∩ U_j`. -/
def cv (i j : Fin m) (x : X) : K := by
  classical exact if h : x ∈ U i ⊓ U j then val (c.1 i j) ⟨x, h⟩ else 1

lemma cv_of {i j : Fin m} {x : X} (h : x ∈ U i ⊓ U j) : cv c i j x = val (c.1 i j) ⟨x, h⟩ :=
  dite_eq_left h

lemma cv_ne (i j : Fin m) (x : X) : cv c i j x ≠ 0 := by
  by_cases h : x ∈ U i ⊓ U j
  · rw [cv_of c h]; exact val_ne _ _
  · rw [cv, dite_eq_right h]; exact one_ne_zero

lemma cv_mul {i j k : Fin m} {x : X} (hi : x ∈ U i) (hj : x ∈ U j) (hk : x ∈ U k) :
    cv c i j x * cv c j k x = cv c i k x := by
  rw [cv_of c ⟨hi, hj⟩, cv_of c ⟨hj, hk⟩, cv_of c ⟨hi, hk⟩]
  exact congrArg (fun a : (Cst K X).sec (U i ⊓ U j ⊓ U k) => val a ⟨x, ⟨hi, hj⟩, hk⟩) (c.2 i j k)

lemma cv_self {i : Fin m} {x : X} (hi : x ∈ U i) : cv c i i x = 1 :=
  mul_left_cancel₀ (cv_ne c i i x) ((cv_mul c hi hi hi).trans (mul_one _).symm)

/-- The disjoint union of the sets `U_i × K`. -/
abbrev Pieces (K : Type) (U : Fin m → Opens X) : Type := Σ i, U i × K

/-- `(x, t) ∈ U_j × K` is identified with `(x, c_ij(x) t) ∈ U_i × K`. -/
def glueSetoid : Setoid (Pieces K U) where
  r a b := a.2.1.1 = b.2.1.1 ∧ a.2.2 = cv c a.1 b.1 b.2.1 * b.2.2
  iseqv :=
    { refl := fun a => ⟨rfl, by rw [cv_self c a.2.1.2, one_mul]⟩
      symm := by
        rintro ⟨i, ⟨x, hi⟩, t⟩ ⟨j, ⟨y, hj⟩, t'⟩ ⟨h, e⟩
        obtain rfl : x = y := h
        refine ⟨rfl, ?_⟩
        change t = cv c i j x * t' at e
        change t' = cv c j i x * t
        rw [e, ← mul_assoc, cv_mul c hj hi hj, cv_self c hj, one_mul]
      trans := by
        rintro ⟨i, ⟨x, hi⟩, t⟩ ⟨j, ⟨y, hj⟩, t'⟩ ⟨k, ⟨z, hk⟩, t''⟩ ⟨h, e⟩ ⟨h', e'⟩
        obtain rfl : x = y := h
        obtain rfl : x = z := h'
        refine ⟨rfl, ?_⟩
        change t = cv c i j x * t' at e
        change t' = cv c j k x * t'' at e'
        change t = cv c i k x * t''
        rw [e, e', ← mul_assoc, cv_mul c hi hj hk] }

/-- The glued space. -/
def Total : Type := Quotient (glueSetoid c)

instance : TopologicalSpace (Total c) := inferInstanceAs (TopologicalSpace (Quotient (glueSetoid c)))

/-- The class of `(x, t) ∈ U_i × K`. -/
def pc (i : Fin m) (y : U i × K) : Total c := Quotient.mk (glueSetoid c) ⟨i, y⟩

lemma pc_eq {i j : Fin m} (y : U i × K) (z : U j × K) :
    pc c i y = pc c j z ↔ y.1.1 = z.1.1 ∧ y.2 = cv c i j z.1 * z.2 :=
  Quotient.eq (r := glueSetoid c)

/-- The map to `X`. -/
def base : Total c → X := Quotient.lift (s := glueSetoid c) (fun a => a.2.1.1) fun _ _ h => h.1

lemma continuous_mk : Continuous (Quotient.mk (glueSetoid c)) := continuous_quot_mk

lemma continuous_pc (i : Fin m) : Continuous (pc c i) := (continuous_mk c).comp continuous_sigmaMk

lemma continuous_base : Continuous (base c) :=
  Continuous.quotient_lift (continuous_sigma fun _ => continuous_subtypeVal.comp continuous_fst) _

lemma exists_pc (l : Total c) : ∃ i y, pc c i y = l := by
  induction l using Quotient.inductionOn with
  | h a => exact ⟨a.1, a.2, rfl⟩

/-- Every element of the fibre over `x ∈ U_i` is the class of one `(x, t) ∈ U_i × K`. -/
lemma exists_pc_of (i : Fin m) (l : Total c) (h : base c l ∈ U i) :
    ∃ t, pc c i (⟨base c l, h⟩, t) = l := by
  obtain ⟨j, y, rfl⟩ := exists_pc c l
  exact ⟨cv c i j y.1 * y.2, (pc_eq c _ _).2 ⟨rfl, rfl⟩⟩

lemma pc_injective (i : Fin m) : Function.Injective (pc c i) := by
  rintro ⟨⟨x, hx⟩, t⟩ ⟨⟨y, hy⟩, t'⟩ h
  obtain ⟨e, e'⟩ := (pc_eq c _ _).1 h
  obtain rfl : x = y := e
  refine Prod.ext rfl (e'.trans ?_)
  rw [cv_self c hx, one_mul]

lemma cv_continuous (i j : Fin m) : Continuous fun x : (U i ⊓ U j : Opens X) => cv c i j x :=
  (val_continuous (c.1 i j)).congr fun x => (cv_of c x.2).symm

/-- The sets `U_i × K` are mapped to open sets. -/
lemma isOpenMap_pc (i : Fin m) : IsOpenMap (pc c i) := by
  intro W hW
  change IsOpen (Quotient.mk (glueSetoid c) ⁻¹' (pc c i '' W))
  refine isOpen_sigma_iff.2 fun j => ?_
  let O : Set (U j × K) := {z | z.1.1 ∈ U i}
  have hO : IsOpen O := (U i).2.preimage (continuous_subtypeVal.comp continuous_fst)
  let g : O → U i × K := fun z => (⟨z.1.1.1, z.2⟩, cv c i j z.1.1 * z.1.2)
  have cg : Continuous g := by
    have c₁ : Continuous fun z : O => z.1.1.1 :=
      continuous_subtypeVal.comp (continuous_fst.comp continuous_subtypeVal)
    refine (c₁.subtype_mk _).prodMk (Continuous.mul ?_ (continuous_snd.comp continuous_subtypeVal))
    exact (cv_continuous c i j).comp (c₁.subtype_mk fun z => ⟨z.2, z.1.1.2⟩)
  convert hO.isOpenMap_subtypeVal _ (hW.preimage cg) using 1
  ext z
  constructor
  · rintro ⟨w, hw, h⟩
    obtain ⟨e, e'⟩ := (pc_eq c w z).1 h
    have hz : z ∈ O := by change z.1.1 ∈ U i; rw [← e]; exact w.1.2
    refine ⟨⟨z, hz⟩, ?_, rfl⟩
    change g ⟨z, hz⟩ ∈ W
    rwa [show g ⟨z, hz⟩ = w from Prod.ext (Subtype.ext e.symm) e'.symm]
  · rintro ⟨⟨z, hz⟩, hw, rfl⟩
    exact ⟨_, hw, (pc_eq c _ _).2 ⟨rfl, rfl⟩⟩

variable (hU : ⨆ i, U i = ⊤)

/-- An index with `x ∈ U_i`. -/
def index (x : X) : Fin m := (Opens.mem_iSup.1 (show x ∈ ⨆ i, U i from hU ▸ trivial)).choose

lemma index_mem (x : X) : x ∈ U (index hU x) :=
  (Opens.mem_iSup.1 (show x ∈ ⨆ i, U i from hU ▸ trivial)).choose_spec

/-- The fibre over `x` as `K`, by one of the sets `U_i × K`. -/
def glueFibre (x : X) : {l : Total c // base c l = x} ≃ K :=
  (Equiv.ofBijective (fun t : K => (⟨pc c (index hU x) (⟨x, index_mem hU x⟩, t), rfl⟩ :
      {l : Total c // base c l = x}))
    ⟨fun a b h => congrArg Prod.snd (pc_injective c _ (congrArg Subtype.val h)), by
      rintro ⟨l, rfl⟩
      obtain ⟨t, ht⟩ := exists_pc_of c _ l (index_mem hU _)
      exact ⟨t, Subtype.ext ht⟩⟩).symm

/-- The glued family of lines. -/
def glueFamily : Family K X := familyOf (Total c) (base c) (continuous_base c) (glueFibre c hU)

/-- The sets `U_i × K` are frames: the transition to another index is linear. -/
def glueFrame (i : Fin m) : Frame (glueFamily c hU) (U i) where
  homeo :=
    ((IsOpenEmbedding.of_continuous_injective_isOpenMap (continuous_pc c i) (pc_injective c i)
      (isOpenMap_pc c i)).toIsEmbedding.toHomeomorph.trans (.setCongr (by
        ext l
        constructor
        · rintro ⟨y, rfl⟩; exact y.1.2
        · intro h
          obtain ⟨t, ht⟩ := exists_pc_of c i l h
          exact ⟨_, ht⟩)) : U i × K ≃ₜ base c ⁻¹' (U i : Set X))
  proj _ := rfl
  linear x := by
    have lin := familyOf_linear (Total c) (base c) (continuous_base c) (glueFibre c hU) x
    have e (t : K) (h) : (⟨pc c i (x, t), h⟩ : {l : Total c // base c l = x}) =
        (glueFibre c hU x).symm (cv c (index hU x) i x * t) :=
      Subtype.ext ((pc_eq c _ _).2 ⟨rfl, by
        rw [← mul_assoc, cv_mul c x.2 (index_mem hU _) x.2, cv_self c x.2, one_mul]⟩)
    refine ⟨fun a b => ?_, fun a b => ?_⟩
    · refine (e (a + b) rfl).trans ?_
      rw [mul_add]
      exact (lin.map_add _ _).trans (congrArg₂ (· + ·) (e a rfl).symm (e b rfl).symm)
    · refine (e (a * b) rfl).trans ?_
      rw [mul_left_comm]
      exact (lin.map_smul _ _).trans (congrArg (a • ·) (e b rfl).symm)

/-- The line bundle of a cocycle. -/
def glued : LineBundle K X where
  toFamily := glueFamily c hU
  frames x := ⟨_, index_mem hU x, ⟨glueFrame c hU _⟩⟩

lemma glued_describes : Describes (E := glued c hU) (glueFrame c hU) c := by
  intro i j x hx
  have e : (1 : K) = cv c j i x * val (c.1 i j) ⟨x, hx⟩ := by
    rw [← cv_of c hx, cv_mul c hx.2 hx.1 hx.2, cv_self c hx.2]
  refine Eq.trans ?_ ((glueFrame c hU i).homeo_eq ⟨x, hx.1⟩ (val (c.1 i j) ⟨x, hx⟩))
  exact (pc_eq c _ _).2 ⟨rfl, e⟩

end Glue

variable (K U) in
/-- The line bundles that have frames over all `U_i`. -/
abbrev Framed : Type 1 := {E : LineBundle K X // ∀ i, Nonempty (Frame E.toFamily (U i))}

variable (K U) in
/-- Isomorphism of line bundles. -/
def isoSetoid : Setoid (Framed K U) where
  r E E' := Nonempty (Iso E.1 E'.1)
  iseqv := ⟨fun E => ⟨.refl E.1⟩, fun ⟨i⟩ => ⟨i.symm⟩, fun ⟨i⟩ ⟨j⟩ => ⟨i.trans j⟩⟩

/-- Part (a). The isomorphism classes of line bundles with frames over all `U_i` correspond to the
elements of `Ȟ¹(U, 𝒞*)`: the class of `E` goes to the class of `c` if `e_j = c_ij e_i` for frames
`e_i` of `E`. -/
theorem classes (hU : ⨆ i, U i = ⊤) : ∃ Φ : Quotient (isoSetoid K U) ≃ H (Cst K X) U 1,
    (∀ (E : Framed K U) (e : ∀ i, Frame E.1.toFamily (U i)) (c : Z1 (Cst K X) U), Describes e c →
      Φ (Quotient.mk _ E) = cls (Cst K X) U c) ∧
    ∀ h : ∀ i, Nonempty (Frame (trivialBundle K X).toFamily (U i)),
      Φ (Quotient.mk _ ⟨trivialBundle K X, h⟩) = 0 := by
  let φ : Framed K U → H (Cst K X) U 1 := fun E =>
    cls (Cst K X) U (exists_describes fun i => (E.2 i).some).choose
  have hφ (E : Framed K U) (e : ∀ i, Frame E.1.toFamily (U i)) (c : Z1 (Cst K X) U)
      (h : Describes e c) : φ E = cls (Cst K X) U c :=
    cls_frames h (exists_describes fun i => (E.2 i).some).choose_spec
  have wd (E E' : Framed K U) (h : Nonempty (Iso E.1 E'.1)) : φ E = φ E' := by
    obtain ⟨i⟩ := h
    obtain ⟨c, hc⟩ := exists_describes fun i => (E.2 i).some
    obtain ⟨e', he'⟩ := carry i hc
    exact (hφ E _ c hc).trans (hφ E' e' c he').symm
  let Φ : Quotient (isoSetoid K U) → H (Cst K X) U 1 := Quotient.lift φ wd
  have inj : Function.Injective Φ := by
    intro a b
    induction a, b using Quotient.inductionOn₂ with
    | h E E' =>
      intro h
      obtain ⟨c, hc⟩ := exists_describes fun i => (E.2 i).some
      obtain ⟨c', hc'⟩ := exists_describes fun i => (E'.2 i).some
      obtain ⟨e, he⟩ := change_frames hc (c' := c')
        (((hφ E' _ c' hc').symm.trans h.symm).trans (hφ E _ c hc))
      exact Quotient.sound (iso_of_describes hU he hc')
  have surj : Function.Surjective Φ := fun x => by
    obtain ⟨c, rfl⟩ := cls_surjective (Cst K X) U x
    exact ⟨Quotient.mk _ ⟨glued c hU, fun i => ⟨glueFrame c hU i⟩⟩,
      hφ _ (glueFrame c hU) c (glued_describes c hU)⟩
  refine ⟨Equiv.ofBijective Φ ⟨inj, surj⟩, hφ, fun h => ?_⟩
  let e : ∀ i, Frame (trivialBundle K X).toFamily (U i) := fun i =>
    frameOf (fun x => ((x.1, 1) : X × K)) (continuous_subtypeVal.prodMk continuous_const)
      (fun _ => rfl) fun x => trivial_nz x.1 one_ne_zero
  refine (hφ ⟨trivialBundle K X, h⟩ e 0 fun i j x hx => ?_).trans (map_zero _)
  have es (i) (x : U i) : (e i).s x = ((x.1, 1) : X × K) := frameOf_s _ _ _ _ x
  exact (es j _).trans ((one_sm (E := trivialFamily K X) ((x, 1) : X × K)).symm.trans
    (congrArg ((trivialBundle K X).sm 1) (es i ⟨x, hx.1⟩).symm))

/-! ## Step 3: the circle -/

/-- On a closed interval every line bundle has a frame: a path in `X` has a lift without zeros. -/
lemma exists_lift (E : LineBundle K X) (q : C(I, X)) : Nonempty (Lift E q) := by
  choose V hV f using E.frames
  obtain ⟨t, t0, mono, ⟨N, hN⟩, ht⟩ := exists_monotone_Icc_subset_open_cover_unitInterval
    (c := fun x : X => q ⁻¹' (V x : Set X)) (fun x => (V x).2.preimage q.continuous)
    fun s _ => mem_iUnion.2 ⟨q s, hV _⟩
  have step (n : ℕ) : ∃ w : I → E.L, ContinuousOn w (Icc 0 (t n)) ∧
      ∀ s ≤ t n, E.p (w s) = q s ∧ E.NZ (w s) := by
    induction n with
    | zero =>
      let l := (f (q 0)).some.s ⟨q 0, hV _⟩
      refine ⟨fun _ => l, continuousOn_const, fun s hs => ?_⟩
      obtain rfl : s = 0 := le_antisymm (hs.trans t0.le) unitInterval.nonneg'
      exact ⟨Frame.p_s _ _, Frame.nz_s _ _⟩
    | succ n ih =>
      obtain ⟨w, cw, hw⟩ := ih
      obtain ⟨x, hx⟩ := ht n
      let e := (f x).some
      have le := mono (Nat.le_succ n)
      have m0 : t n ∈ Icc (t n) (t (n + 1)) := ⟨le_rfl, le⟩
      -- multiply the frame of the next interval by a constant, so that it agrees in the end point
      obtain ⟨a, ha⟩ := exists_ratio (e.nz_s ⟨q (t n), hx m0⟩) (l' := w (t n))
        ((hw _ le_rfl).1.trans (e.p_s ⟨q (t n), hx m0⟩).symm)
      have a0 : a ≠ 0 := ne_zero_of_nz (ha ▸ (hw _ le_rfl).2)
      classical
      let τ : I → E.L := fun s => if h : q s ∈ V x then E.sm a (e.s ⟨q s, h⟩) else w s
      have τe (s) (h : q s ∈ V x) : τ s = E.sm a (e.s ⟨q s, h⟩) := dite_eq_left h
      have cτ : ContinuousOn τ (Icc (t n) (t (n + 1))) := by
        rw [continuousOn_iff_continuous_domRestrict]
        have : Continuous fun s : Icc (t n) (t (n + 1)) => E.sm a (e.s ⟨q s, hx s.2⟩) :=
          continuous_const.sm (e.continuous_s.comp
            ((q.continuous.comp continuous_subtypeVal).subtype_mk _))
        exact this.congr fun s => (τe s (hx s.2)).symm
      let ρ : I → E.L := fun s => if s ≤ t n then w s else τ s
      have ρw (s) (h : s ≤ t n) : ρ s = w s := ite_eq_left h
      have ρτ (s) (h : t n ≤ s) : ρ s = τ s := by
        rcases h.eq_or_lt with rfl | h
        · rw [ρw _ le_rfl, τe _ (hx m0), ha]
        · exact ite_eq_right h.not_ge
      refine ⟨ρ, ?_, fun s hs => ?_⟩
      · rw [← Icc_union_Icc_eq_Icc (unitInterval.nonneg' : 0 ≤ t n) le]
        exact (cw.congr fun s hs => ρw s hs.2).union_of_isClosed
          (cτ.congr fun s hs => ρτ s hs.1) isClosed_Icc isClosed_Icc
      · rcases le_total s (t n) with h | h
        · rw [ρw s h]; exact hw s h
        · rw [ρτ s h, τe s (hx ⟨h, hs⟩), p_sm, e.p_s]
          exact ⟨rfl, NZ.sm (e.nz_s _) a0⟩
  obtain ⟨w, cw, hw⟩ := step N
  rw [hN N le_rfl] at cw hw
  have : Icc (0 : I) 1 = univ := eq_univ_of_forall fun s => ⟨unitInterval.nonneg', unitInterval.le_one'⟩
  rw [this, continuousOn_univ] at cw
  exact ⟨⟨w, cw, fun s => (hw s unitInterval.le_one').1, fun s => (hw s unitInterval.le_one').2⟩⟩

/-- The circle is `[0, 1]` with `0` and `1` glued. -/
def wrap : C(I, Circle) := ⟨fun s => Circle.exp (2 * Real.pi * s), by fun_prop⟩

lemma wrap_eq (s t : I) : wrap s = wrap t ↔ s = t ∨ (s = 0 ∧ t = 1) ∨ (s = 1 ∧ t = 0) := by
  have pi := Real.pi_pos
  constructor
  · intro h
    obtain ⟨n, hn⟩ := Circle.exp_eq_exp.1 h
    have e : (s : ℝ) = t + n := by
      have : 2 * Real.pi * ((s : ℝ) - (t + n)) = 0 := by linear_combination hn
      linarith [(mul_eq_zero.1 this).resolve_left (by positivity)]
    have h1 := s.2.1; have h2 := s.2.2; have h3 := t.2.1; have h4 := t.2.2
    have n1 : n ≤ 1 := by exact_mod_cast (show (n : ℝ) ≤ 1 by linarith)
    have n2 : -1 ≤ n := by exact_mod_cast (show (-1 : ℝ) ≤ n by linarith)
    obtain rfl | rfl | rfl : n = -1 ∨ n = 0 ∨ n = 1 := by omega
    · push_cast at e
      exact Or.inr (Or.inl ⟨Subtype.ext (by simp only [Icc.coe_zero]; linarith),
        Subtype.ext (by simp only [Icc.coe_one]; linarith)⟩)
    · exact Or.inl (Subtype.ext (by simpa using e))
    · push_cast at e
      exact Or.inr (Or.inr ⟨Subtype.ext (by simp only [Icc.coe_one]; linarith),
        Subtype.ext (by simp only [Icc.coe_zero]; linarith)⟩)
  · rintro (rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> simp [wrap]

lemma wrap_quotient : IsQuotientMap wrap := by
  refine wrap.continuous.isClosedMap.isQuotientMap wrap.continuous fun z => ?_
  have pi := Real.pi_pos
  obtain ⟨x, rfl⟩ := Circle.exp_surjective z
  refine ⟨⟨Int.fract (x / (2 * Real.pi)), Int.fract_nonneg _, (Int.fract_lt_one _).le⟩, ?_⟩
  refine Circle.exp_eq_exp.2 ⟨-⌊x / (2 * Real.pi)⌋, ?_⟩
  change 2 * Real.pi * Int.fract (x / (2 * Real.pi)) = _
  rw [Int.fract]
  push_cast
  field_simp
  ring

/-- The bundle is `[0, 1] × ℝ` with `(1, t)` glued to `(0, c t)`: there is a frame `σ` over the
interval with `σ(1) = c σ(0)`. -/
def Twist (E : LineBundle ℝ Circle) (c : ℝ) : Prop := ∃ s : Lift E wrap, s.σ 1 = E.sm c (s.σ 0)

/-- With a positive factor one gets `c = ±1`. -/
lemma twist_sign (E : LineBundle ℝ Circle) : Twist E 1 ∨ Twist E (-1) := by
  obtain ⟨s⟩ := exists_lift E wrap
  obtain ⟨c, hc⟩ := exists_ratio (s.nz 0) (l' := s.σ 1) (by
    rw [s.proj, s.proj]; exact (wrap_eq _ _).2 (Or.inr (Or.inr ⟨rfl, rfl⟩)))
  have c0 : c ≠ 0 := ne_zero_of_nz (hc ▸ s.nz 1)
  have ca : 0 < |c| := abs_pos.2 c0
  let g : I → ℝ := fun t => 1 - t + t * |c|⁻¹
  have g0 (t : I) : 0 < g t := by
    have h1 := t.2.1; have h2 := t.2.2
    have := inv_pos.2 ca
    rcases h2.eq_or_lt with h | h
    · simp only [g, h]; linarith
    · exact add_pos_of_pos_of_nonneg (by linarith) (by positivity)
  have cg : Continuous g := by fun_prop
  let s' : Lift E wrap := ⟨fun t => E.sm (g t) (s.σ t), cg.sm s.cont,
    fun t => by rw [p_sm, s.proj], fun t => NZ.sm (s.nz t) (g0 t).ne'⟩
  have e : s'.σ 1 = E.sm (|c|⁻¹ * c) (s'.σ 0) := by
    change E.sm (g 1) (s.σ 1) = E.sm _ (E.sm (g 0) (s.σ 0))
    rw [hc, sm_sm, sm_sm]
    simp [g]
  rcases abs_choice c with h | h
  · refine Or.inl ⟨s', ?_⟩
    rwa [h, inv_mul_cancel₀ c0] at e
  · refine Or.inr ⟨s', ?_⟩
    rwa [h, inv_neg, neg_mul, inv_mul_cancel₀ c0] at e

/-- Two bundles with the same `c` are isomorphic. -/
lemma iso_of_twist {E E' : LineBundle ℝ Circle} {c : ℝ} (h : Twist E c) (h' : Twist E' c) :
    Nonempty (Iso E E') := by
  obtain ⟨s, hs⟩ := h
  obtain ⟨s', hs'⟩ := h'
  refine iso_of_same wrap_quotient (s := s) (s' := s') fun t t' a e ha => ?_
  rcases (wrap_eq _ _).1 e with rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rw [← ratio_unique (s.nz _) ((one_sm _).trans ha), one_sm]
  · rw [hs, sm_sm] at ha
    have : a * c = 1 := (ratio_unique (s.nz 0) ((one_sm _).trans ha)).symm
    rw [hs', sm_sm, this, one_sm]
  · rw [← ratio_unique (s.nz 0) (hs.symm.trans ha), hs']

lemma trivial_twist : Twist (trivialBundle ℝ Circle) 1 := by
  refine ⟨⟨fun t => ((wrap t, 1) : Circle × ℝ), wrap.continuous.prodMk continuous_const,
    fun _ => rfl, fun t => trivial_nz _ one_ne_zero⟩, ?_⟩
  rw [one_sm]
  exact Prod.ext ((wrap_eq 1 0).2 (Or.inr (Or.inr ⟨rfl, rfl⟩))) rfl

/-- For `c = -1` a section is a function `a` on `[0, 1]` with `a(0) = -a(1)`, so it has a zero. -/
lemma twisted_not_trivial {E : LineBundle ℝ Circle} (h : Twist E (-1)) : ¬ HasSection E := by
  rintro ⟨r, hr, cr, nz⟩
  obtain ⟨s, hs⟩ := h
  have ex (t : I) := exists_ratio (s.nz t) (l' := r (wrap t)) (by rw [hr, s.proj])
  choose a ha using ex
  have ca : Continuous a := continuous_ratio s.cont (cr.comp wrap.continuous) s.nz ha
  have na (t) : a t ≠ 0 := by
    have h : E.NZ (r (wrap t)) := (nz_coe (⟨r _, hr (wrap t)⟩ : E.Fibre _)).2 (nz _)
    rw [ha t] at h
    exact ne_zero_of_nz h
  have e : a 0 = -a 1 := by
    refine ratio_unique (s.nz 0) ?_
    rw [← ha, ← (wrap_eq 1 0).2 (Or.inr (Or.inr ⟨rfl, rfl⟩)), ha 1, hs, sm_sm]
    congr 1; ring
  obtain ⟨t, ht⟩ : ∃ t, a t = 0 := by
    rcases le_total (a 0) 0 with h | h
    · exact mem_range_of_exists_le_of_exists_ge ca ⟨0, h⟩ ⟨1, by linarith⟩
    · exact mem_range_of_exists_le_of_exists_ge ca ⟨1, by linarith⟩ ⟨0, h⟩
  exact na t ht

/-! ### The Möbius strip -/

/-- The circle without `1` and the circle without `-1`. -/
def two (i : Fin 2) : Opens Circle := ⟨{z | z ≠ ![1, -1] i}, isOpen_ne⟩

lemma two_cover : ⨆ i, two i = ⊤ := by
  refine top_le_iff.1 fun z _ => Opens.mem_iSup.2 ?_
  by_cases h : z = 1
  · exact ⟨1, by subst h; exact (fun h => by
      have := congrArg (fun z : Circle => (z : ℂ).re) h
      norm_num at this : (1 : Circle) ≠ -1)⟩
  · exact ⟨0, h⟩

lemma im_ne {z : Circle} (h₀ : z ∈ two 0) (h₁ : z ∈ two 1) : (z : ℂ).im ≠ 0 := by
  intro h
  have e : (z : ℂ).re * (z : ℂ).re = 1 := by
    have := z.normSq_coe
    rwa [Complex.normSq_apply, h, mul_zero, add_zero] at this
  rcases mul_self_eq_one_iff.1 e with h' | h'
  · exact h₀ (Circle.ext (Complex.ext (by simpa using h') (by simpa using h)))
  · exact h₁ (Circle.ext (Complex.ext (by simpa using h') (by simpa using h)))

/-- The sign of the imaginary part. -/
def sg (z : Circle) : ℝ := (z : ℂ).im / |(z : ℂ).im|

lemma sg_sq {z : Circle} (h : (z : ℂ).im ≠ 0) : sg z * sg z = 1 := by
  rw [sg, div_mul_div_comm, abs_mul_abs_self, div_self (mul_ne_zero h h)]

/-- The transition functions: `1`, and the sign on the intersection of the two sets. -/
def tr (i j : Fin 2) (z : Circle) : ℝ := if i = j then 1 else sg z

lemma im_ne' {i j : Fin 2} (h : i ≠ j) {z : Circle} (hi : z ∈ two i) (hj : z ∈ two j) :
    (z : ℂ).im ≠ 0 := by
  fin_cases i <;> fin_cases j
  · exact (h rfl).elim
  · exact im_ne hi hj
  · exact im_ne hj hi
  · exact (h rfl).elim

/-- The cocycle of the Möbius strip. -/
def moebiusCocycle : Z1 (Cst ℝ Circle) two :=
  ⟨fun i j => unitSec (fun z => tr i j z) (by
      by_cases h : i = j
      · simp only [tr, h, ite_true]; exact continuous_const
      · simp only [tr, h, ite_false, sg]
        have c : Continuous fun z : (two i ⊓ two j : Opens Circle) => ((z : Circle) : ℂ).im :=
          Complex.continuous_im.comp (continuous_subtypeVal.comp continuous_subtypeVal)
        exact c.div c.abs fun z => abs_ne_zero.2 (im_ne' h z.2.1 z.2.2)) fun z => by
      by_cases h : i = j
      · simp [tr, h]
      · have := im_ne' h z.2.1 z.2.2
        simp [tr, h, sg, this], fun i j k => val_ext fun ⟨z, ⟨hi, hj⟩, hk⟩ => by
    change tr i j z * tr j k z = tr i k z
    by_cases h : i = j
    · subst h; simp [tr]
    · by_cases h' : j = k
      · subst h'; simp [tr, h]
      · obtain rfl : i = k := by omega
        simp only [tr, h, h', ite_false, ite_true]
        exact sg_sq (im_ne' h hi hj)⟩

/-- The Möbius strip. -/
def moebius : LineBundle ℝ Circle := glued moebiusCocycle two_cover

lemma wrap_zero : wrap 0 = 1 := by simp [wrap]

/-- The midpoint of the interval. -/
def half : I := ⟨1 / 2, by norm_num, by norm_num⟩

lemma wrap_half : wrap half = -1 := by
  refine Circle.ext ?_
  simp only [wrap, half, ContinuousMap.coe_mk, Circle.coe_exp]
  rw [show ((2 * Real.pi * (1 / 2) : ℝ) : ℂ) * Complex.I = Real.pi * Complex.I by push_cast; ring,
    Complex.exp_pi_mul_I]
  simp

lemma wrap_mem_zero {t : I} (h₀ : 0 < t) (h₁ : t < 1) : wrap t ∈ two 0 := by
  intro h
  rcases (wrap_eq _ _).1 (show wrap t = wrap 0 from h.trans wrap_zero.symm) with h | h | h
  · exact h₀.ne' h
  · exact h₀.ne' h.1
  · exact h₁.ne h.1

lemma wrap_mem_one {t : I} (h : t ≠ half) : wrap t ∈ two 1 := by
  intro h'
  rcases (wrap_eq _ _).1 (show wrap t = wrap half from h'.trans wrap_half.symm) with h' | h' | h'
  · exact h h'
  · exact absurd (congrArg Subtype.val h'.2) (by simp only [half, Icc.coe_one]; norm_num)
  · exact absurd (congrArg Subtype.val h'.2) (by simp only [half, Icc.coe_zero]; norm_num)

lemma wrap_im (t : I) : (wrap t : ℂ).im = Real.sin (2 * Real.pi * t) := by
  simp only [wrap, ContinuousMap.coe_mk, Circle.coe_exp]
  exact Complex.exp_ofReal_mul_I_im _

/-- The strip is `[0, 1] × ℝ` with `(1, t)` glued to `(0, -t)`. -/
lemma moebius_twist : Twist moebius (-1) := by
  classical
  let e : ∀ i, Frame moebius.toFamily (two i) := glueFrame moebiusCocycle two_cover
  have he : Describes e moebiusCocycle := glued_describes moebiusCocycle two_cover
  let G (i : Fin 2) (z : Circle) : moebius.L :=
    if h : z ∈ two i then (e i).s ⟨z, h⟩ else (e 0).s ⟨wrap half, wrap_mem_zero
      (Subtype.mk_lt_mk.2 (by norm_num)) (Subtype.mk_lt_mk.2 (by norm_num))⟩
  have Ge (i z) (h : z ∈ two i) : G i z = (e i).s ⟨z, h⟩ := dite_eq_left h
  have pG (i z) (h : z ∈ two i) : moebius.p (G i z) = z ∧ moebius.NZ (G i z) := by
    rw [Ge i z h]; exact ⟨(e i).p_s _, (e i).nz_s _⟩
  have cG (i) (t : I) (h : wrap t ∈ two i) : ContinuousAt (fun t => G i (wrap t)) t := by
    refine ContinuousOn.continuousAt (s := wrap ⁻¹' (two i : Set Circle)) ?_
      (((two i).2.preimage wrap.continuous).mem_nhds h)
    rw [continuousOn_iff_continuous_domRestrict]
    exact ((e i).continuous_s.comp ((wrap.continuous.comp continuous_subtypeVal).subtype_mk
      fun v => v.2)).congr fun v => (Ge i _ v.2).symm
  have rel (z) (h₀ : z ∈ two 0) (h₁ : z ∈ two 1) : G 1 z = moebius.sm (sg z) (G 0 z) := by
    rw [Ge 0 z h₀, Ge 1 z h₁]
    exact he 0 1 z ⟨h₀, h₁⟩
  have pi := Real.pi_pos
  have low (t : I) (h₀ : 0 < t) (h₁ : t < half) : G 0 (wrap t) = G 1 (wrap t) := by
    have h₁' : (t : ℝ) < 1 / 2 := h₁
    have h₀' : (0 : ℝ) < t := h₀
    rw [rel _ (wrap_mem_zero h₀ (h₁.trans (Subtype.mk_lt_mk.2 (by norm_num)))) (wrap_mem_one h₁.ne)]
    have : 0 < (wrap t : ℂ).im := by
      rw [wrap_im]; exact Real.sin_pos_of_pos_of_lt_pi (by positivity) (by nlinarith)
    rw [sg, abs_of_pos this, div_self this.ne', one_sm]
  have high (t : I) (h₀ : half < t) (h₁ : t < 1) :
      G 0 (wrap t) = moebius.sm (-1) (G 1 (wrap t)) := by
    have h₀' : (1 / 2 : ℝ) < t := h₀
    have h₁' : (t : ℝ) < 1 := h₁
    rw [rel _ (wrap_mem_zero (lt_trans (Subtype.mk_lt_mk.2 (by norm_num)) h₀) h₁)
      (wrap_mem_one h₀.ne')]
    have : (wrap t : ℂ).im < 0 := by
      rw [wrap_im, ← Real.sin_sub_two_pi]
      exact Real.sin_neg_of_neg_of_neg_pi_lt (by nlinarith) (by nlinarith)
    rw [sg, abs_of_neg this, sm_sm, div_neg, div_self this.ne]
    norm_num
  -- the frame over the interval
  let w : I → moebius.L := fun t => if (t : ℝ) ≤ 1 / 4 then G 1 (wrap t) else
    if (t : ℝ) ≤ 3 / 4 then G 0 (wrap t) else moebius.sm (-1) (G 1 (wrap t))
  have w₁ (t : I) (h : t < half) : w t = G 1 (wrap t) := by
    have h' : (t : ℝ) < 1 / 2 := h
    by_cases h₁ : (t : ℝ) ≤ 1 / 4
    · exact ite_eq_left h₁
    · refine (ite_eq_right h₁).trans ((ite_eq_left (by linarith)).trans (low t ?_ h))
      exact Subtype.coe_lt_coe.1 (by rw [Icc.coe_zero]; linarith)
  have w₃ (t : I) (h : half < t) : w t = moebius.sm (-1) (G 1 (wrap t)) := by
    have h' : (1 / 2 : ℝ) < t := h
    refine (ite_eq_right (by linarith)).trans ?_
    by_cases h₁ : (t : ℝ) ≤ 3 / 4
    · refine (ite_eq_left h₁).trans (high t h ?_)
      exact Subtype.coe_lt_coe.1 (by rw [Icc.coe_one]; linarith)
    · exact ite_eq_right h₁
  have w₂ (t : I) (h₀ : 0 < t) (h₁ : t < 1) : w t = G 0 (wrap t) := by
    by_cases h : (t : ℝ) ≤ 1 / 4
    · exact (ite_eq_left h).trans (low t h₀ (Subtype.coe_lt_coe.1 (by
        change (t : ℝ) < 1 / 2; linarith))).symm
    · by_cases h' : (t : ℝ) ≤ 3 / 4
      · exact (ite_eq_right h).trans (ite_eq_left h')
      · exact ((ite_eq_right h).trans (ite_eq_right h')).trans (high t (Subtype.coe_lt_coe.1 (by
          change 1 / 2 < (t : ℝ); linarith)) h₁).symm
  have z1 : (0 : I) < half := Subtype.mk_lt_mk.2 (by norm_num)
  have z2 : half < (1 : I) := Subtype.mk_lt_mk.2 (by norm_num)
  have cw : Continuous w := by
    refine continuous_iff_continuousAt.2 fun t => ?_
    rcases lt_trichotomy t half with h | rfl | h
    · refine (cG 1 t (wrap_mem_one h.ne)).congr ?_
      filter_upwards [isOpen_Iio.mem_nhds h] with s hs using (w₁ s hs).symm
    · refine (cG 0 half (wrap_mem_zero z1 z2)).congr ?_
      filter_upwards [isOpen_Ioo.mem_nhds ⟨z1, z2⟩] with s hs using (w₂ s hs.1 hs.2).symm
    · have c := cG 1 t (wrap_mem_one h.ne')
      have : ContinuousAt (fun t => moebius.sm (-1) (G 1 (wrap t))) t :=
        (Continuous.sm (E := moebius) (T := moebius.L) (a := fun _ => -1) (l := id)
          continuous_const continuous_id).continuousAt.comp c
      refine this.congr ?_
      filter_upwards [(isOpen_Ioi (a := half)).mem_nhds h] with s hs using (w₃ s hs).symm
  have pw (t : I) : moebius.p (w t) = wrap t ∧ moebius.NZ (w t) := by
    rcases lt_trichotomy t half with h | rfl | h
    · rw [w₁ t h]; exact pG 1 _ (wrap_mem_one h.ne)
    · rw [w₂ _ z1 z2]; exact pG 0 _ (wrap_mem_zero z1 z2)
    · have := pG 1 _ (wrap_mem_one h.ne')
      rw [w₃ t h, p_sm]; exact ⟨this.1, NZ.sm this.2 (by norm_num)⟩
  refine ⟨⟨w, cw, fun t => (pw t).1, fun t => (pw t).2⟩, ?_⟩
  change w 1 = moebius.sm (-1) (w 0)
  rw [w₃ 1 z2, w₁ 0 z1, (wrap_eq 1 0).2 (Or.inr (Or.inr ⟨rfl, rfl⟩))]

/-- `(t, r) ↦ r σ(t)` presents the total space as a quotient of `[0, 1] × ℝ`. -/
lemma strip_quotient {E : LineBundle ℝ Circle} (s : Lift E wrap) :
    IsQuotientMap fun y : I × ℝ => E.sm y.2 (s.σ y.1) := by
  have cQ : Continuous fun y : I × ℝ => E.sm y.2 (s.σ y.1) :=
    continuous_snd.sm (s.cont.comp continuous_fst)
  refine IsClosedMap.isQuotientMap ?_ cQ fun l => ?_
  · -- the pairs `(t, l)` with `l` over the image of `t` form a closed set, on which `l / σ(t)` is
    -- continuous
    let P : Set (I × E.L) := {y | E.p y.2 = wrap y.1}
    have cP : IsClosed P :=
      isClosed_eq (E.continuous_p.comp continuous_snd) (wrap.continuous.comp continuous_fst)
    have ex (y : P) := exists_ratio (s.nz y.1.1) (l' := y.1.2) (by rw [s.proj]; exact y.2)
    choose a ha using ex
    have ca : Continuous a :=
      continuous_ratio (s.cont.comp (continuous_fst.comp continuous_subtypeVal))
        (continuous_snd.comp continuous_subtypeVal) (fun _ => s.nz _) ha
    intro C hC
    have cD : IsClosed ((fun y : P => (y.1.1, a y)) ⁻¹' C) :=
      hC.preimage ((continuous_fst.comp continuous_subtypeVal).prodMk ca)
    convert isClosedMap_snd_of_compactSpace _ (cP.isClosedMap_subtypeVal _ cD) using 1
    ext l
    constructor
    · rintro ⟨⟨t, r⟩, hy, rfl⟩
      have hP : (t, E.sm r (s.σ t)) ∈ P := (p_sm _ _).trans (s.proj _)
      refine ⟨_, ⟨⟨_, hP⟩, ?_, rfl⟩, rfl⟩
      change (t, a ⟨_, hP⟩) ∈ C
      rwa [ratio_unique (s.nz t) (ha ⟨_, hP⟩).symm]
    · rintro ⟨-, ⟨y, hy, rfl⟩, rfl⟩
      exact ⟨_, hy, (ha y).symm⟩
  · obtain ⟨t, ht⟩ := wrap_quotient.surjective (E.p l)
    obtain ⟨a, ha⟩ := exists_ratio (s.nz t) (l' := l) (by rw [s.proj, ht])
    exact ⟨(t, a), ha.symm⟩

/-- `E` is the Möbius strip: `[0, 1] × ℝ` with `(1, r)` glued to `(0, -r)`, over `[0, 1]` with `1`
glued to `0`, and with the linear structure of `ℝ`. -/
def IsMoebius (E : LineBundle ℝ Circle) : Prop :=
  ∃ (Q : I × ℝ → E.L) (hQ : ∀ y, E.p (Q y) = wrap y.1), IsQuotientMap Q ∧
    (∀ t, IsLinearMap ℝ fun r : ℝ => (⟨Q (t, r), hQ _⟩ : E.Fibre (wrap t))) ∧
    ∀ t r t' r', Q (t, r) = Q (t', r') ↔ (t = t' ∧ r = r') ∨ (t = 1 ∧ t' = 0 ∧ r' = -r) ∨
      (t = 0 ∧ t' = 1 ∧ r' = -r)

lemma isMoebius {E : LineBundle ℝ Circle} (h : Twist E (-1)) : IsMoebius E := by
  obtain ⟨s, hs⟩ := h
  have hQ (y : I × ℝ) : E.p (E.sm y.2 (s.σ y.1)) = wrap y.1 := (p_sm _ _).trans (s.proj _)
  refine ⟨fun y => E.sm y.2 (s.σ y.1), hQ, strip_quotient s, fun t => ?_, fun t r t' r' => ?_⟩
  · have key (r : ℝ) (h) : (⟨E.sm r (s.σ t), h⟩ : E.Fibre (wrap t)) = r • ⟨s.σ t, s.proj t⟩ :=
      Subtype.ext (sm_coe r (⟨s.σ t, s.proj t⟩ : E.Fibre (wrap t)))
    refine ⟨fun a b => ?_, fun a b => ?_⟩
    · simp only [key, add_smul]
    · simp only [key, smul_eq_mul, mul_smul]
  · constructor
    · intro h
      have e := congrArg E.p h
      rw [hQ (t, r), hQ (t', r')] at e
      rcases (wrap_eq _ _).1 e with e | ⟨e, e'⟩ | ⟨e, e'⟩
      · change t = t' at e
        subst e
        exact Or.inl ⟨rfl, ratio_unique (s.nz t) h⟩
      · change t = 0 at e; change t' = 1 at e'
        subst e; subst e'
        change E.sm r (s.σ 0) = E.sm r' (s.σ 1) at h
        rw [hs, sm_sm] at h
        exact Or.inr (Or.inr ⟨rfl, rfl, by linarith [ratio_unique (s.nz 0) h]⟩)
      · change t = 1 at e; change t' = 0 at e'
        subst e; subst e'
        change E.sm r (s.σ 1) = E.sm r' (s.σ 0) at h
        rw [hs, sm_sm] at h
        exact Or.inr (Or.inl ⟨rfl, rfl, by linarith [ratio_unique (s.nz 0) h]⟩)
    · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩)
      · rfl
      · change E.sm r (s.σ 1) = E.sm (-r) (s.σ 0)
        rw [hs, sm_sm]; congr 1; ring
      · change E.sm r (s.σ 0) = E.sm (-r) (s.σ 1)
        rw [hs, sm_sm]; congr 1; ring

/-- Part (b). -/
theorem circle : ∃ M : LineBundle ℝ Circle, IsMoebius M ∧
    ¬ Nonempty (Iso (trivialBundle ℝ Circle) M) ∧
    ∀ E : LineBundle ℝ Circle, Nonempty (Iso E (trivialBundle ℝ Circle)) ∨ Nonempty (Iso E M) :=
  ⟨moebius, isMoebius moebius_twist,
    fun h => twisted_not_trivial moebius_twist ((trivial_iff _).1 h),
    fun E => (twist_sign E).imp (fun h => iso_of_twist h trivial_twist)
      fun h => iso_of_twist h moebius_twist⟩

/-- top.sheaves.line-bundles.proof. Parts (a), (b), (c). -/
theorem line_bundles :
    (∀ (K : Type) [RCLike K] (X : Type) [TopologicalSpace X] (m : ℕ) (U : Fin m → Opens X),
      ⨆ i, U i = ⊤ → ∃ Φ : Quotient (isoSetoid K U) ≃ H (Cst K X) U 1,
        (∀ (E : Framed K U) (e : ∀ i, Frame E.1.toFamily (U i)) (c : Z1 (Cst K X) U),
          Describes e c → Φ (Quotient.mk _ E) = cls (Cst K X) U c) ∧
        ∃ h : ∀ i, Nonempty (Frame (trivialBundle K X).toFamily (U i)),
          Φ (Quotient.mk _ ⟨trivialBundle K X, h⟩) = 0) ∧
    (∃ M : LineBundle ℝ Circle, IsMoebius M ∧ ¬ Nonempty (Iso (trivialBundle ℝ Circle) M) ∧
      ∀ E : LineBundle ℝ Circle,
        Nonempty (Iso E (trivialBundle ℝ Circle)) ∨ Nonempty (Iso E M)) ∧
    ∀ (K : Type) [RCLike K] (X : Type) [TopologicalSpace X] (E : LineBundle K X),
      Nonempty (Iso (trivialBundle K X) E) ↔ HasSection E := by
  refine ⟨fun K _ X _ m U hU => ?_, circle, fun _ _ _ _ E => trivial_iff E⟩
  obtain ⟨Φ, h₁, h₂⟩ := classes (K := K) hU
  have h (i) : Nonempty (Frame (trivialBundle K X).toFamily (U i)) :=
    ⟨frameOf (fun x => ((x.1, 1) : X × K)) (continuous_subtypeVal.prodMk continuous_const)
      (fun _ => rfl) fun x => trivial_nz x.1 one_ne_zero⟩
  exact ⟨Φ, h₁, h, h₂ h⟩

end Arche.Lessons.Sheaves.LineBundles
