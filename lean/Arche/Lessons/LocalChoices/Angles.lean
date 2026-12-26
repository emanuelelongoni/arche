import Arche.Lessons.LocalChoices.SharedClasses
import Arche.Lessons.Sheaves.Partition
import Mathlib.Topology.Instances.AddCircle.Defs
import Mathlib.Topology.ContinuousMap.Algebra

/-! Certificate for `top.choices.angles.proof`: the maps to `ℝ/ℤ` that have a continuous angle on each
set of a cover, modulo those with an angle on the whole space, are `Ȟ¹(U, ℤ_X)`. -/

namespace Arche.Lessons.LocalChoices.Angles
open TopologicalSpace Sheaves SharedClasses

variable {X : Type} [TopologicalSpace X] {m : ℕ} {U : Fin m → Opens X}

/-- The functions `g_i` are angles of `θ` over the sets `U_i`: `θ(x) = g_i(x) + ℤ`. -/
def Local (U : Fin m → Opens X) (θ : C(X, UnitAddCircle)) (g : ∀ i, C(U i, ℝ)) : Prop :=
  ∀ i (x : U i), θ x = (g i x : UnitAddCircle)

/-- The group `M` of the maps that have an angle over each `U_i`. -/
def M (U : Fin m → Opens X) : AddSubgroup C(X, UnitAddCircle) where
  carrier := {θ | ∃ g, Local U θ g}
  zero_mem' := ⟨fun _ => 0, fun _ _ => rfl⟩
  add_mem' := fun ⟨g, hg⟩ ⟨g', hg'⟩ => ⟨fun i => g i + g' i, fun i x =>
    congrArg₂ (· + ·) (hg i x) (hg' i x)⟩
  neg_mem' := fun ⟨g, hg⟩ => ⟨fun i => -g i, fun i x => congrArg Neg.neg (hg i x)⟩

/-- The group `L` of the maps that have an angle on the whole space. -/
def L (X : Type) [TopologicalSpace X] : AddSubgroup C(X, UnitAddCircle) where
  carrier := {θ | ∃ g : C(X, ℝ), ∀ x, θ x = (g x : UnitAddCircle)}
  zero_mem' := ⟨0, fun _ => rfl⟩
  add_mem' := fun ⟨g, hg⟩ ⟨g', hg'⟩ => ⟨g + g', fun x => congrArg₂ (· + ·) (hg x) (hg' x)⟩
  neg_mem' := fun ⟨g, hg⟩ => ⟨-g, fun x => congrArg Neg.neg (hg x)⟩

/-- `L` lies in `M`: take the restrictions of the angle. -/
lemma L_le_M (U : Fin m → Opens X) : L X ≤ M U := fun _ ⟨g, hg⟩ =>
  ⟨fun _ => g.comp ⟨Subtype.val, continuous_subtypeVal⟩, fun _ x => hg x⟩

/-- `f_ij = g_j - g_i` on `U_i ∩ U_j`. -/
def Differences (g : ∀ i, C(U i, ℝ)) (f : Z1 (constantSheaf X ℤ) U) : Prop :=
  ∀ i j x (hx : x ∈ U i ⊓ U j), ((f.1 i j).1 ⟨x, hx⟩ : ℝ) = g j ⟨x, hx.2⟩ - g i ⟨x, hx.1⟩

lemma coe_eq {a b : ℝ} : (a : UnitAddCircle) = b ↔ ∃ n : ℤ, (n : ℝ) = b - a := by
  rw [eq_comm, ← sub_eq_zero, ← AddCircle.coe_sub, AddCircle.coe_eq_zero_iff]
  simp

/-- A function with integer values that is continuous as a real function is locally constant. -/
lemma locally_constant {Y : Type} [TopologicalSpace Y] {n : Y → ℤ}
    (h : Continuous fun y => (n y : ℝ)) : IsLocallyConstant n :=
  (IsLocallyConstant.iff_continuous n).2 (Int.isClosedEmbedding_coe_real.isEmbedding.continuous_iff.2 h)

/-! ### Step 1: the class is well defined -/

/-- The functions `g_j - g_i` are sections of `ℤ_X` and form a cocycle. -/
lemma exists_differences {θ : C(X, UnitAddCircle)} {g : ∀ i, C(U i, ℝ)} (hg : Local U θ g) :
    ∃ f, Differences g f := by
  have ex (i j) (x : (U i ⊓ U j : Opens X)) :
      ∃ n : ℤ, (n : ℝ) = g j ⟨x, x.2.2⟩ - g i ⟨x, x.2.1⟩ :=
    coe_eq.1 ((hg i ⟨x, x.2.1⟩).symm.trans (hg j ⟨x, x.2.2⟩))
  choose n hn using ex
  have cn (i j) : IsLocallyConstant (n i j) := by
    refine locally_constant ((continuous_congr (hn i j)).2 ?_)
    exact ((g j).continuous.comp (continuous_subtypeVal.subtype_mk _)).sub
      ((g i).continuous.comp (continuous_subtypeVal.subtype_mk _))
  refine ⟨⟨fun i j => ⟨n i j, cn i j⟩, fun i j k => Subtype.ext (funext fun x => ?_)⟩,
    fun i j x hx => hn i j ⟨x, hx⟩⟩
  obtain ⟨x, ⟨hi, hj⟩, hk⟩ := x
  change n i j ⟨x, hi, hj⟩ + n j k ⟨x, hj, hk⟩ = n i k ⟨x, hi, hk⟩
  have : ((n i j ⟨x, hi, hj⟩ + n j k ⟨x, hj, hk⟩ : ℤ) : ℝ) = n i k ⟨x, hi, hk⟩ := by
    push_cast
    rw [hn, hn, hn]
    ring
  exact_mod_cast this

/-- Other angles `g_i'` are `g_i + n_i` with `n_i ∈ ℤ_X(U_i)`, and the cocycle changes by
`n_j - n_i`. So the class depends only on `θ`. -/
lemma class_unique {θ : C(X, UnitAddCircle)} {g g' : ∀ i, C(U i, ℝ)} (hg : Local U θ g)
    (hg' : Local U θ g') {f f'} (hf : Differences g f) (hf' : Differences g' f') :
    cls _ U f' = cls _ U f := by
  have ex (i) (x : U i) : ∃ n : ℤ, (n : ℝ) = g' i x - g i x :=
    coe_eq.1 ((hg i x).symm.trans (hg' i x))
  choose n hn using ex
  have cn (i) : IsLocallyConstant (n i) :=
    locally_constant ((continuous_congr (hn i)).2 ((g' i).continuous.sub (g i).continuous))
  refine (cls_eq_iff f' f).2 ⟨fun i => ⟨n i, cn i⟩, fun i j => Subtype.ext (funext fun x => ?_)⟩
  obtain ⟨x, hx⟩ := x
  change (f'.1 i j).1 ⟨x, hx⟩ - (f.1 i j).1 ⟨x, hx⟩ = n j ⟨x, hx.2⟩ - n i ⟨x, hx.1⟩
  have : (((f'.1 i j).1 ⟨x, hx⟩ - (f.1 i j).1 ⟨x, hx⟩ : ℤ) : ℝ) =
      ((n j ⟨x, hx.2⟩ - n i ⟨x, hx.1⟩ : ℤ) : ℝ) := by
    push_cast
    rw [hf', hf, hn, hn]
    ring
  exact_mod_cast this

/-- For `θ + θ'` one can take `g_i + g_i'`. -/
lemma differences_add {g g' : ∀ i, C(U i, ℝ)} {f f'} (hf : Differences g f)
    (hf' : Differences g' f') : Differences (fun i => g i + g' i) (f + f') := by
  intro i j x hx
  change (((f.1 i j).1 ⟨x, hx⟩ + (f'.1 i j).1 ⟨x, hx⟩ : ℤ) : ℝ) =
    (g j ⟨x, hx.2⟩ + g' j ⟨x, hx.2⟩) - (g i ⟨x, hx.1⟩ + g' i ⟨x, hx.1⟩)
  push_cast
  rw [hf, hf']
  ring

/-- The map from `M` to the classes, by a choice of angles. -/
noncomputable def toClass (U : Fin m → Opens X) (θ : M U) : H (constantSheaf X ℤ) U 1 :=
  cls _ U (exists_differences θ.2.choose_spec).choose

/-- It can be computed with any angles. -/
lemma toClass_eq (θ : M U) {g : ∀ i, C(U i, ℝ)} (hg : Local U θ.1 g) {f} (hf : Differences g f) :
    toClass U θ = cls _ U f :=
  class_unique hg θ.2.choose_spec hf (exists_differences θ.2.choose_spec).choose_spec

/-- Step 1: the class gives a homomorphism from `M` to `Ȟ¹(U, ℤ_X)`. -/
noncomputable def hom (U : Fin m → Opens X) : M U →+ H (constantSheaf X ℤ) U 1 :=
  AddMonoidHom.mk' (toClass U) fun θ θ' => by
    obtain ⟨g, hg⟩ := θ.2
    obtain ⟨g', hg'⟩ := θ'.2
    obtain ⟨f, hf⟩ := exists_differences hg
    obtain ⟨f', hf'⟩ := exists_differences hg'
    rw [toClass_eq θ hg hf, toClass_eq θ' hg' hf', ← map_add]
    exact toClass_eq (θ + θ') (fun i x => congrArg₂ (· + ·) (hg i x) (hg' i x))
      (differences_add hf hf')

/-! ### Step 2: the kernel -/

/-- Continuous functions on the sets `U_i` that agree on the overlaps are glued. -/
lemma glue {Y : Type} [TopologicalSpace Y] (hU : ⨆ i, U i = ⊤) (g : ∀ i, C(U i, Y))
    (h : ∀ i j x (hi : x ∈ U i) (hj : x ∈ U j), g i ⟨x, hi⟩ = g j ⟨x, hj⟩) :
    ∃ G : C(X, Y), ∀ i (x : U i), G x = g i x := by
  have cov (x : X) : ∃ i, (U i : Set X) ∈ nhds x := by
    obtain ⟨i, hi⟩ := Opens.mem_iSup.1 (show x ∈ ⨆ i, U i from hU ▸ trivial)
    exact ⟨i, (U i).2.mem_nhds hi⟩
  exact ⟨ContinuousMap.liftCover (fun i => (U i : Set X)) g h cov, fun i x =>
    ContinuousMap.liftCover_coe (S := fun i => (U i : Set X)) (φ := g) (hφ := h) (hS := cov) x⟩

/-- Step 2: the kernel is `L`. -/
lemma kernel (hU : ⨆ i, U i = ⊤) (θ : M U) : hom U θ = 0 ↔ θ.1 ∈ L X := by
  constructor
  · intro h
    obtain ⟨g, hg⟩ := θ.2
    obtain ⟨f, hf⟩ := exists_differences hg
    obtain ⟨n, hn⟩ := (cls_eq_zero_iff f).1 ((toClass_eq θ hg hf).symm.trans h)
    have hn' (i j x) (hx : x ∈ U i ⊓ U j) :
        (f.1 i j).1 ⟨x, hx⟩ = (n j).1 ⟨x, hx.2⟩ - (n i).1 ⟨x, hx.1⟩ :=
      congrFun (congrArg Subtype.val (hn i j)) ⟨x, hx⟩
    have cn (i) : Continuous fun x : U i => ((n i).1 x : ℝ) :=
      continuous_of_discreteTopology.comp ((IsLocallyConstant.iff_continuous _).1 (n i).2)
    -- the functions `g_i - n_i` agree on the overlaps
    obtain ⟨G, hG⟩ := glue hU (fun i => g i - ⟨_, cn i⟩) fun i j x hi hj => by
      change g i ⟨x, hi⟩ - ((n i).1 ⟨x, hi⟩ : ℝ) = g j ⟨x, hj⟩ - ((n j).1 ⟨x, hj⟩ : ℝ)
      have := hf i j x ⟨hi, hj⟩
      rw [hn' i j x ⟨hi, hj⟩] at this
      push_cast at this
      linarith
    refine ⟨G, fun x => ?_⟩
    obtain ⟨i, hi⟩ := Opens.mem_iSup.1 (show x ∈ ⨆ i, U i from hU ▸ trivial)
    refine (hg i ⟨x, hi⟩).trans (coe_eq.2 ⟨-(n i).1 ⟨x, hi⟩, ?_⟩)
    rw [hG i ⟨x, hi⟩]
    change _ = g i ⟨x, hi⟩ - ((n i).1 ⟨x, hi⟩ : ℝ) - g i ⟨x, hi⟩
    push_cast
    ring
  · rintro ⟨g, hg⟩
    refine (toClass_eq θ (g := fun _ => g.comp ⟨Subtype.val, continuous_subtypeVal⟩)
      (fun i x => hg x) (f := 0) fun i j x hx => ?_).trans (map_zero _)
    change ((0 : ℤ) : ℝ) = g x - g x
    simp

/-! ### Step 3: every class occurs -/

/-- Integer functions as continuous real functions. -/
def toReal (X : Type) [TopologicalSpace X] : Hom (constantSheaf X ℤ) (continuousSheaf X ℝ) where
  app _ := AddMonoidHom.mk' (fun f => ⟨fun x => (f.1 x : ℝ),
      continuous_of_discreteTopology.comp ((IsLocallyConstant.iff_continuous _).1 f.2)⟩)
    fun f g => Subtype.ext (funext fun x => Int.cast_add (f.1 x) (g.1 x))
  naturality _ _ := rfl

/-- Step 3: every class occurs. -/
lemma surjective {X : Type} [MetricSpace X] {U : Fin m → Opens X} (hU : ⨆ i, U i = ⊤) :
    Function.Surjective (hom U) := by
  intro c
  obtain ⟨f, rfl⟩ := cls_surjective _ U c
  obtain ⟨g, hg⟩ := (cls_eq_zero_iff (mapZ (toReal X) U f)).1
    (Partition.certify (𝕜 := ℝ) hU 1 le_rfl _)
  let g' : ∀ i, C(U i, ℝ) := fun i => ⟨(g i).1, (g i).2⟩
  have hf : Differences g' f := fun i j x hx =>
    congrFun (congrArg Subtype.val (hg i j)) ⟨x, hx⟩
  -- the maps `x ↦ g_i(x) + ℤ` agree on the overlaps
  obtain ⟨θ, hθ⟩ := glue hU
    (fun i => (⟨fun t : ℝ => (t : UnitAddCircle), AddCircle.continuous_mk' 1⟩ :
      C(ℝ, UnitAddCircle)).comp (g' i))
    fun i j x hi hj => coe_eq.2 ⟨_, hf i j x ⟨hi, hj⟩⟩
  exact ⟨⟨θ, g', hθ⟩, toClass_eq ⟨θ, g', hθ⟩ hθ hf⟩

/-- `top.choices.angles.proof`. For a metric space `X` with a finite open cover the group `L` lies in
`M`; for angles `g_i` of `θ ∈ M` there is exactly one cocycle `f` in `ℤ_X` with `f_ij = g_j - g_i`;
and `M / L ≅ Ȟ¹(U, ℤ_X)` by an isomorphism that sends the class of `θ` to the class of `f`, for every
choice of angles. -/
theorem angles (X : Type) [MetricSpace X] (m : ℕ) (U : Fin m → Opens X) (hU : ⨆ i, U i = ⊤) :
    L X ≤ M U ∧
    (∀ θ g, Local U θ g → ∃! f, Differences g f) ∧
    ∃ Φ : (M U ⧸ (L X).addSubgroupOf (M U)) ≃+ H (constantSheaf X ℤ) U 1,
      ∀ (θ : M U) (g : ∀ i, C(U i, ℝ)) (f : Z1 (constantSheaf X ℤ) U), Local U θ.1 g →
        Differences g f → Φ (QuotientAddGroup.mk θ) = cls _ U f := by
  refine ⟨L_le_M U, fun θ g hg => ?_, ?_⟩
  · obtain ⟨f, hf⟩ := exists_differences hg
    refine ⟨f, hf, fun f' hf' => Subtype.ext (funext fun i => funext fun j =>
      Subtype.ext (funext fun x => ?_))⟩
    exact_mod_cast (hf' i j x.1 x.2).trans (hf i j x.1 x.2).symm
  · have hk : (L X).addSubgroupOf (M U) = (hom U).ker :=
      AddSubgroup.ext fun θ => (kernel hU θ).symm
    exact ⟨(QuotientAddGroup.quotientAddEquivOfEq hk).trans
      (QuotientAddGroup.quotientKerEquivOfSurjective _ (surjective hU)),
      fun θ g f hg hf => toClass_eq θ hg hf⟩

end Arche.Lessons.LocalChoices.Angles
