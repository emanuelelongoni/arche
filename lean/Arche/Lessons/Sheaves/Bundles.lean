import Mathlib.Analysis.RCLike.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Topology.Homeomorph.Lemmas
import Mathlib.Tactic
import Arche.Lessons.Sheaves.Basic

/-! Line bundles as in the atom `top.sheaves.line-bundles`: a space `L` with a map `p : L → X`,
vector space structures on the fibres and frames. The basic facts for `LineBundles`: scalar
multiplication on `L` is continuous, quotients of sections are continuous, and lifts that satisfy the
same rule give an isomorphism. -/

open TopologicalSpace Topology Set
noncomputable section
namespace Arche.Lessons.Sheaves.Bundles

variable (K : Type) [RCLike K] (X : Type) [TopologicalSpace X]

/-- A space over `X` whose fibres are one-dimensional vector spaces. -/
structure Family where
  L : Type
  [top : TopologicalSpace L]
  p : L → X
  continuous_p : Continuous p
  [grp : ∀ x, AddCommGroup {l : L // p l = x}]
  [mod : ∀ x, Module K {l : L // p l = x}]
  dim : ∀ x, Module.finrank K {l : L // p l = x} = 1

variable {K X}

/-- The fibre over `x`. -/
abbrev Family.Fibre (E : Family K X) (x : X) : Type := {l : E.L // E.p l = x}

attribute [instance] Family.top Family.grp Family.mod

/-- A frame over `U`: a homeomorphism `U × K → p⁻¹(U)` that maps `{x} × K` linearly to the fibre
over `x`. -/
structure Frame (E : Family K X) (U : Opens X) where
  homeo : U × K ≃ₜ E.p ⁻¹' (U : Set X)
  proj : ∀ y, E.p (homeo y) = y.1
  linear : ∀ x : U, IsLinearMap K fun t : K => (⟨homeo (x, t), proj _⟩ : E.Fibre x)

variable (K X) in
/-- A line bundle: `X` is covered by open sets with frames. -/
structure LineBundle extends Family K X where
  frames : ∀ x, ∃ U : Opens X, x ∈ U ∧ Nonempty (Frame toFamily U)

/-- An isomorphism: a homeomorphism that is linear from fibre to fibre. -/
structure Iso (E E' : LineBundle K X) where
  homeo : E.L ≃ₜ E'.L
  proj : ∀ l, E'.p (homeo l) = E.p l
  linear : ∀ x, IsLinearMap K fun l : E.Fibre x =>
    (⟨homeo l.1, (proj _).trans l.2⟩ : E'.Fibre x)

/-! ### Scalar multiplication on the total space -/

section
variable (E : Family K X)

/-- `a l` in the fibre of `l`. -/
def Family.sm (a : K) (l : E.L) : E.L := (a • (⟨l, rfl⟩ : E.Fibre (E.p l))).1

/-- `l` is not the zero of its fibre. -/
def Family.NZ (l : E.L) : Prop := (⟨l, rfl⟩ : E.Fibre (E.p l)) ≠ 0

variable {E}

lemma sm_coe {x : X} (a : K) (l : E.Fibre x) : E.sm a l.1 = (a • l).1 := by
  obtain ⟨l, rfl⟩ := l; rfl

lemma nz_coe {x : X} (l : E.Fibre x) : E.NZ l.1 ↔ l ≠ 0 := by
  obtain ⟨l, rfl⟩ := l; rfl

@[simp] lemma p_sm (a : K) (l : E.L) : E.p (E.sm a l) = E.p l :=
  (a • (⟨l, rfl⟩ : E.Fibre (E.p l))).2

lemma sm_sm (a b : K) (l : E.L) : E.sm a (E.sm b l) = E.sm (a * b) l :=
  (sm_coe a (b • (⟨l, rfl⟩ : E.Fibre (E.p l)))).trans (by rw [smul_smul]; rfl)

@[simp] lemma one_sm (l : E.L) : E.sm 1 l = l := by rw [Family.sm, one_smul]

lemma NZ.sm {l : E.L} (h : E.NZ l) {a : K} (ha : a ≠ 0) : E.NZ (E.sm a l) :=
  (nz_coe (a • (⟨l, rfl⟩ : E.Fibre (E.p l)))).2 (smul_ne_zero ha h)

lemma ne_zero_of_nz {l : E.L} {a : K} (h : E.NZ (E.sm a l)) : a ≠ 0 := by
  rintro rfl
  exact (nz_coe ((0 : K) • (⟨l, rfl⟩ : E.Fibre (E.p l)))).1 h (zero_smul _ _)

/-- Each fibre has the dimension one: every element is a multiple of a nonzero one. -/
lemma exists_ratio {l l' : E.L} (h : E.NZ l) (e : E.p l' = E.p l) : ∃ a : K, l' = E.sm a l := by
  obtain ⟨a, ha⟩ := (finrank_eq_one_iff_of_ne_zero' _ h).1 (E.dim _) ⟨l', e⟩
  exact ⟨a, (congrArg Subtype.val ha).symm⟩

lemma ratio_unique {l : E.L} (h : E.NZ l) {a b : K} (e : E.sm a l = E.sm b l) : a = b :=
  smul_left_injective K h (Subtype.ext e)

lemma add_coe {x : X} (l l' : E.Fibre x) (h : l ≠ 0) : ∃ a : K, l' = a • l ∧
    l + l' = (1 + a) • l := by
  obtain ⟨a, ha⟩ := (finrank_eq_one_iff_of_ne_zero' l h).1 (E.dim x) l'
  exact ⟨a, ha.symm, by rw [add_smul, one_smul, ha]⟩

/-! ### Frames -/

variable {U : Opens X} (f : Frame E U)

/-- The value of the frame at `1`. -/
def Frame.s (x : U) : E.L := f.homeo (x, 1)

/-- The coordinate in the frame. -/
def Frame.coord (l : E.p ⁻¹' (U : Set X)) : K := (f.homeo.symm l).2

@[simp] lemma Frame.p_s (x : U) : E.p (f.s x) = x := f.proj _

lemma Frame.continuous_s : Continuous f.s :=
  continuous_subtypeVal.comp (f.homeo.continuous.comp (continuous_id.prodMk continuous_const))

lemma Frame.homeo_eq (x : U) (t : K) : (f.homeo (x, t) : E.L) = E.sm t (f.s x) := by
  have := (f.linear x).map_smul t 1
  rw [smul_eq_mul, mul_one] at this
  exact (congrArg Subtype.val this).trans (sm_coe t (⟨_, f.proj _⟩ : E.Fibre x)).symm

lemma Frame.nz_s (x : U) : E.NZ (f.s x) := by
  refine (nz_coe (⟨_, f.proj (x, 1)⟩ : E.Fibre x)).2 fun h => ?_
  have h₀ := (f.linear x).map_zero
  have := f.homeo.injective (Subtype.ext (congrArg (fun z : E.Fibre x => z.1) (h.trans h₀.symm)))
  exact one_ne_zero (congrArg Prod.snd this)

lemma Frame.coord_spec (l : E.p ⁻¹' (U : Set X)) :
    (l : E.L) = E.sm (f.coord l) (f.s ⟨E.p l, l.2⟩) := by
  have h : (f.homeo.symm l).1 = ⟨E.p l, l.2⟩ := Subtype.ext (by
    rw [← f.proj, f.homeo.apply_symm_apply])
  rw [← f.homeo_eq, Frame.coord, ← h, Prod.mk.eta, f.homeo.apply_symm_apply]

lemma Frame.continuous_coord : Continuous f.coord := continuous_snd.comp f.homeo.symm.continuous
end

variable {E E' : LineBundle K X} {T : Type} [TopologicalSpace T]

/-- Scalar multiplication on the total space is continuous. -/
lemma Continuous.sm {a : T → K} {l : T → E.L} (ha : Continuous a) (hl : Continuous l) :
    Continuous fun t => E.sm (a t) (l t) := by
  refine continuous_iff_continuousAt.2 fun t => ?_
  obtain ⟨U, hU, ⟨f⟩⟩ := E.frames (E.p (l t))
  let V : Set T := {t | E.p (l t) ∈ U}
  have oV : IsOpen V := U.2.preimage (E.continuous_p.comp hl)
  refine ContinuousOn.continuousAt (s := V) ?_ (oV.mem_nhds hU)
  rw [continuousOn_iff_continuous_domRestrict]
  have cl : Continuous fun v : V => (⟨l v, v.2⟩ : E.p ⁻¹' (U : Set X)) :=
    (hl.comp continuous_subtypeVal).subtype_mk _
  have : Continuous fun v : V => (f.homeo (⟨E.p (l v), v.2⟩, a v * f.coord ⟨l v, v.2⟩) : E.L) :=
    continuous_subtypeVal.comp (f.homeo.continuous.comp
      (((E.continuous_p.comp (hl.comp continuous_subtypeVal)).subtype_mk _).prodMk
        ((ha.comp continuous_subtypeVal).mul (f.continuous_coord.comp cl))))
  refine this.congr fun v => ?_
  rw [f.homeo_eq, ← sm_sm, ← f.coord_spec ⟨l v, v.2⟩]
  rfl

/-- The quotient of two sections is continuous where the denominator has no zeros. -/
lemma continuous_ratio {a : T → K} {l l' : T → E.L} (hl : Continuous l) (hl' : Continuous l')
    (nz : ∀ t, E.NZ (l t)) (h : ∀ t, l' t = E.sm (a t) (l t)) : Continuous a := by
  refine continuous_iff_continuousAt.2 fun t => ?_
  obtain ⟨U, hU, ⟨f⟩⟩ := E.frames (E.p (l t))
  let V : Set T := {t | E.p (l t) ∈ U}
  have oV : IsOpen V := U.2.preimage (E.continuous_p.comp hl)
  refine ContinuousOn.continuousAt (s := V) ?_ (oV.mem_nhds hU)
  rw [continuousOn_iff_continuous_domRestrict]
  have hV (v : V) : E.p (l' v) ∈ U := by rw [h, p_sm]; exact v.2
  let c : V → K := fun v => f.coord ⟨l v, v.2⟩
  let c' : V → K := fun v => f.coord ⟨l' v, hV v⟩
  have cc : Continuous c :=
    f.continuous_coord.comp ((hl.comp continuous_subtypeVal).subtype_mk _)
  have cc' : Continuous c' :=
    f.continuous_coord.comp ((hl'.comp continuous_subtypeVal).subtype_mk _)
  have e (v : V) : l v = E.sm (c v) (f.s ⟨_, v.2⟩) := f.coord_spec ⟨l v, v.2⟩
  have c0 (v : V) : c v ≠ 0 := ne_zero_of_nz (e v ▸ nz v)
  refine (cc'.div cc c0).congr fun v => ?_
  refine (div_eq_iff (c0 v)).2 ?_
  refine ratio_unique (f.nz_s ⟨_, v.2⟩) ?_
  have e' := f.coord_spec ⟨l' v, hV v⟩
  have same : (⟨E.p (l' v), hV v⟩ : U) = ⟨E.p (l v), v.2⟩ := Subtype.ext ((congrArg E.p (h v)).trans (p_sm _ _))
  simp only [same] at e'
  rw [← sm_sm, ← e v]
  exact e'.symm.trans (h v)

/-- The homeomorphism `(x, t) ↦ t s(x)` for a section over `U` without zeros. -/
def frameHomeo {U : Opens X} (s : U → E.L) (cs : Continuous s) (ps : ∀ x, E.p (s x) = x)
    (nz : ∀ x, E.NZ (s x)) : U × K ≃ₜ E.p ⁻¹' (U : Set X) := by
  have ex (l : E.p ⁻¹' (U : Set X)) : ∃ a : K, (l : E.L) = E.sm a (s ⟨E.p l, l.2⟩) :=
    exists_ratio (nz _) (ps ⟨E.p l, l.2⟩).symm
  choose r hr using ex
  have cp : Continuous fun l : E.p ⁻¹' (U : Set X) => (⟨E.p l, l.2⟩ : U) :=
    (E.continuous_p.comp continuous_subtypeVal).subtype_mk _
  have cr : Continuous r :=
    continuous_ratio (cs.comp cp) continuous_subtypeVal (fun _ => nz _) hr
  have mem (y : U × K) : E.p (E.sm y.2 (s y.1)) ∈ U := by rw [p_sm, ps]; exact y.1.2
  refine ⟨⟨fun y => ⟨E.sm y.2 (s y.1), mem y⟩, fun l => (⟨E.p l, l.2⟩, r l), fun y => ?_,
    fun l => Subtype.ext (hr l).symm⟩, ?_, cp.prodMk cr⟩
  · have e : (⟨E.p (E.sm y.2 (s y.1)), mem y⟩ : U) = y.1 := Subtype.ext ((p_sm _ _).trans (ps _))
    refine Prod.ext e (ratio_unique (nz y.1) ?_)
    exact (congrArg (fun z : U => E.sm (r _) (s z)) e.symm).trans (hr ⟨_, mem y⟩).symm
  · exact (Continuous.sm continuous_snd (cs.comp continuous_fst)).subtype_mk _

lemma frameHomeo_apply {U : Opens X} (s : U → E.L) (cs : Continuous s) (ps : ∀ x, E.p (s x) = x)
    (nz : ∀ x, E.NZ (s x)) (y : U × K) : (frameHomeo s cs ps nz y : E.L) = E.sm y.2 (s y.1) := rfl

/-- A section over `U` without zeros gives a frame over `U`. -/
def frameOf {U : Opens X} (s : U → E.L) (cs : Continuous s) (ps : ∀ x, E.p (s x) = x)
    (nz : ∀ x, E.NZ (s x)) : Frame E.toFamily U where
  homeo := frameHomeo s cs ps nz
  proj y := by rw [frameHomeo_apply, p_sm, ps]
  linear x := by
    have key (a : K) (h) : (⟨frameHomeo s cs ps nz (x, a), h⟩ : E.Fibre x) = a • ⟨s x, ps x⟩ :=
      Subtype.ext (sm_coe a (⟨s x, ps x⟩ : E.Fibre x))
    refine ⟨fun a b => ?_, fun a b => ?_⟩
    · simp only [key, add_smul]
    · simp only [key, smul_eq_mul, mul_smul]

@[simp] lemma frameOf_s {U : Opens X} (s : U → E.L) (cs : Continuous s) (ps : ∀ x, E.p (s x) = x)
    (nz : ∀ x, E.NZ (s x)) (x : U) : (frameOf s cs ps nz).s x = s x := one_sm (s x)

/-! ### Isomorphisms -/

/-- A homogeneous map between one-dimensional spaces is linear. -/
def isoOf (h : E.L ≃ₜ E'.L) (hp : ∀ l, E'.p (h l) = E.p l)
    (hs : ∀ a l, h (E.sm a l) = E'.sm a (h l)) : Iso E E' where
  homeo := h
  proj := hp
  linear x := by
    have smul (a : K) (l : E.Fibre x) : (⟨h (a • l).1, (hp _).trans (a • l).2⟩ : E'.Fibre x) =
        a • ⟨h l.1, (hp _).trans l.2⟩ := Subtype.ext (by
      refine (congrArg h (sm_coe a l).symm).trans ((hs _ _).trans ?_)
      exact sm_coe a (⟨h l.1, (hp _).trans l.2⟩ : E'.Fibre x))
    refine ⟨fun l l' => ?_, smul⟩
    by_cases h0 : l = 0
    · subst h0
      have z := smul 0 0
      simp only [zero_smul] at z
      have e : (⟨h (0 + l' : E.Fibre x).1, (hp _).trans (0 + l' : E.Fibre x).2⟩ : E'.Fibre x) =
          ⟨h l'.1, (hp _).trans l'.2⟩ :=
        Subtype.ext (congrArg (fun z : E.Fibre x => h z.1) (zero_add l'))
      exact e.trans ((zero_add _).symm.trans (congrArg (· + _) z.symm))
    · obtain ⟨a, rfl, e⟩ := add_coe l l' h0
      have e' : (⟨h (l + a • l : E.Fibre x).1, (hp _).trans (l + a • l : E.Fibre x).2⟩ :
          E'.Fibre x) = ⟨h ((1 + a) • l : E.Fibre x).1, (hp _).trans ((1 + a) • l : E.Fibre x).2⟩ :=
        Subtype.ext (congrArg (fun z : E.Fibre x => h z.1) e)
      refine (e'.trans (smul _ l)).trans (Eq.trans ?_ (congrArg (_ + ·) (smul a l).symm))
      rw [add_smul, one_smul]

lemma Iso.sm (i : Iso E E') (a : K) (l : E.L) : i.homeo (E.sm a l) = E'.sm a (i.homeo l) := by
  have := (i.linear (E.p l)).map_smul a ⟨l, rfl⟩
  exact (congrArg Subtype.val this).trans
    (sm_coe a (⟨i.homeo l, i.proj l⟩ : E'.Fibre (E.p l))).symm

lemma Iso.nz (i : Iso E E') {l : E.L} (h : E.NZ l) : E'.NZ (i.homeo l) := by
  refine (nz_coe (⟨i.homeo l, i.proj l⟩ : E'.Fibre (E.p l))).2 fun h0 => h ?_
  have := (i.linear (E.p l)).map_zero
  exact Subtype.ext (i.homeo.injective (congrArg Subtype.val (h0.trans this.symm)))

def Iso.refl (E : LineBundle K X) : Iso E E := isoOf (.refl _) (fun _ => rfl) fun _ _ => rfl

def Iso.trans {E'' : LineBundle K X} (i : Iso E E') (j : Iso E' E'') : Iso E E'' :=
  isoOf (i.homeo.trans j.homeo) (fun l => (j.proj _).trans (i.proj l)) fun a l => by
    simp only [Homeomorph.trans_apply, i.sm, j.sm]

def Iso.symm (i : Iso E E') : Iso E' E :=
  isoOf i.homeo.symm (fun l => by rw [← i.proj, i.homeo.apply_symm_apply]) fun a l => by
    apply i.homeo.injective
    rw [i.homeo.apply_symm_apply, i.sm, i.homeo.apply_symm_apply]

/-- Lifts of `q` to the total space, without zeros. -/
structure Lift (E : LineBundle K X) (q : T → X) where
  σ : T → E.L
  cont : Continuous σ
  proj : ∀ t, E.p (σ t) = q t
  nz : ∀ t, E.NZ (σ t)

/-- `σ` and `σ'` satisfy the same relations over the points of `X`. -/
def Same {q : T → X} (s : Lift E q) (s' : Lift E' q) : Prop :=
  ∀ t t' a, q t' = q t → s.σ t' = E.sm a (s.σ t) → s'.σ t' = E'.sm a (s'.σ t)

lemma Same.symm {q : T → X} {s : Lift E q} {s' : Lift E' q} (h : Same s s') : Same s' s := by
  intro t t' a e e'
  obtain ⟨b, hb⟩ := exists_ratio (s.nz t) (l' := s.σ t') (by rw [s.proj, s.proj, e])
  rw [ratio_unique (s'.nz t) (e'.symm.trans (h t t' b e hb)), hb]

/-- The map `a σ(t) ↦ a σ'(t)`. -/
lemma exists_map {q : T → X} (hq : IsQuotientMap q) {s : Lift E q} {s' : Lift E' q}
    (h : Same s s') : ∃ φ : E.L → E'.L, Continuous φ ∧ (∀ l, E'.p (φ l) = E.p l) ∧
      ∀ a t, φ (E.sm a (s.σ t)) = E'.sm a (s'.σ t) := by
  have ex (l : E.L) : ∃ (t : T) (a : K), q t = E.p l ∧ l = E.sm a (s.σ t) := by
    obtain ⟨t, ht⟩ := hq.surjective (E.p l)
    obtain ⟨a, ha⟩ := exists_ratio (s.nz t) (l' := l) (by rw [s.proj, ht])
    exact ⟨t, a, ht, ha⟩
  choose t a ht ha using ex
  let φ : E.L → E'.L := fun l => E'.sm (a l) (s'.σ (t l))
  have rule (b : K) (u : T) : φ (E.sm b (s.σ u)) = E'.sm b (s'.σ u) := by
    have e : q (t (E.sm b (s.σ u))) = q u := by rw [ht, p_sm, s.proj]
    obtain ⟨c, hc⟩ := exists_ratio (s.nz u) (l' := s.σ (t (E.sm b (s.σ u))))
      (by rw [s.proj, s.proj, e])
    have h₁ := ha (E.sm b (s.σ u))
    rw [hc, sm_sm] at h₁
    change E'.sm (a _) (s'.σ (t _)) = _
    rw [h _ _ c e hc, sm_sm, ← ratio_unique (s.nz u) h₁]
  have pφ (l) : E'.p (φ l) = E.p l := by
    change E'.p (E'.sm _ _) = _
    rw [p_sm, s'.proj, ht]
  have hom (b : K) (l : E.L) : φ (E.sm b l) = E'.sm b (φ l) := by
    conv_lhs => rw [ha l, sm_sm, rule]
    rw [← sm_sm]
  refine ⟨φ, continuous_iff_continuousAt.2 fun l => ?_, pφ, rule⟩
  -- in a frame `e` over `U` it is enough to know that `φ(e(x))` is continuous on `U`
  obtain ⟨U, hU, ⟨f⟩⟩ := E.frames (E.p l)
  have cU : Continuous fun x : U => φ (f.s x) := by
    have hq' := hq.restrictPreimage_isOpen U.2
    rw [hq'.continuous_iff]
    let W := q ⁻¹' (U : Set X)
    have cf : Continuous fun w : W => f.s ⟨q w, w.2⟩ :=
      f.continuous_s.comp ((hq.continuous.comp continuous_subtypeVal).subtype_mk _)
    have ex (w : W) := exists_ratio (s.nz w) (l' := f.s ⟨q w, w.2⟩) (by rw [f.p_s, s.proj])
    choose b hb using ex
    have cb : Continuous b :=
      continuous_ratio (s.cont.comp continuous_subtypeVal) cf (fun w => s.nz w) hb
    refine (Continuous.sm cb (s'.cont.comp continuous_subtypeVal)).congr fun w => ?_
    exact (rule (b w) w).symm.trans (congrArg φ (hb w).symm)
  refine ContinuousOn.continuousAt (s := E.p ⁻¹' (U : Set X)) ?_
    ((U.2.preimage E.continuous_p).mem_nhds hU)
  rw [continuousOn_iff_continuous_domRestrict]
  refine (Continuous.sm f.continuous_coord (cU.comp
    ((E.continuous_p.comp continuous_subtypeVal).subtype_mk fun v => v.2))).congr fun v => ?_
  exact (hom _ _).symm.trans (congrArg φ (f.coord_spec v).symm)

/-- Lifts with the same relations give an isomorphism. -/
theorem iso_of_same {q : T → X} (hq : IsQuotientMap q) {s : Lift E q} {s' : Lift E' q}
    (h : Same s s') : Nonempty (Iso E E') := by
  obtain ⟨φ, cφ, pφ, hφ⟩ := exists_map hq h
  obtain ⟨ψ, cψ, pψ, hψ⟩ := exists_map hq h.symm
  have ex {E : LineBundle K X} (s : Lift E q) (l : E.L) : ∃ (t : T) (a : K),
      l = E.sm a (s.σ t) := by
    obtain ⟨t, ht⟩ := hq.surjective (E.p l)
    obtain ⟨a, ha⟩ := exists_ratio (s.nz t) (l' := l) (by rw [s.proj, ht])
    exact ⟨t, a, ha⟩
  refine ⟨isoOf ⟨⟨φ, ψ, fun l => ?_, fun l => ?_⟩, cφ, cψ⟩ pφ fun b l => ?_⟩
  · obtain ⟨t, a, rfl⟩ := ex s l; rw [hφ, hψ]
  · obtain ⟨t, a, rfl⟩ := ex s' l; rw [hψ, hφ]
  · obtain ⟨t, a, rfl⟩ := ex s l
    change φ _ = E'.sm b (φ _)
    rw [sm_sm, hφ, hφ, sm_sm]

end Arche.Lessons.Sheaves.Bundles
