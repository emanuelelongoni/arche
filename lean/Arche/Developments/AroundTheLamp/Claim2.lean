import Arche.Lessons.Sheaves.Exact
import Mathlib.Topology.Instances.AddCircle.Defs

set_option autoImplicit false

namespace Arche.Developments.AroundTheLamp.Claim2

open TopologicalSpace Arche.Lessons.Sheaves

/-!
Certificate for the claim `m2` of `dev.top.sheaves.exact.around-the-lamp`, stated in the section
"What the friends have in common". Directions are the elements of `AddCircle 360`, the group of the
real numbers modulo the multiples of `360`.
-/

/-- The group of directions: numbers of degrees up to whole turns. -/
abbrev Directions : Type := AddCircle (360 : ℝ)

/-- A number has the direction `0` exactly if it is a whole number of turns. -/
theorem coe_eq_zero_iff {t : ℝ} : (t : Directions) = 0 ↔ ∃ n : ℤ, t = 360 * n := by
  rw [AddCircle.coe_eq_zero_iff]
  refine exists_congr fun n => ?_
  rw [zsmul_eq_mul, mul_comm]
  exact eq_comm

/-- A continuous function has the direction `0` everywhere exactly if it is `360 n` with a locally
constant `n`. -/
theorem kernel {X : Type*} [TopologicalSpace X] {g : X → ℝ} (hg : Continuous g) :
    (∀ x, (g x : Directions) = 0) ↔ ∃ n : X → ℤ, IsLocallyConstant n ∧ ∀ x, g x = 360 * n x := by
  constructor
  · intro h
    choose n hn using fun x => coe_eq_zero_iff.1 (h x)
    refine ⟨n, (IsLocallyConstant.iff_continuous n).2
      (Int.isClosedEmbedding_coe_real.isEmbedding.continuous_iff.2 ?_), hn⟩
    refine (hg.div_const 360).congr fun x => ?_
    change g x / 360 = (n x : ℝ)
    rw [hn x]; ring
  · rintro ⟨n, -, hn⟩ x
    exact coe_eq_zero_iff.2 ⟨n x, hn x⟩

/-- Near each point a continuous function of directions is given by continuous numbers. -/
theorem local_numbers {X : Type*} [TopologicalSpace X] {h : X → Directions} (hh : Continuous h)
    (x : X) : ∃ V : Set X, IsOpen V ∧ x ∈ V ∧ ∃ g : V → ℝ, Continuous g ∧
      ∀ y : V, (g y : Directions) = h y := by
  have : Fact ((0 : ℝ) < 360) := ⟨by norm_num⟩
  obtain ⟨t, ht⟩ := QuotientAddGroup.mk_surjective (h x)
  -- cut the circle at the direction opposite to that of `x`
  let a : ℝ := t - 180
  have ne : h x ≠ (a : Directions) := by
    intro e
    have e' : ((t - a : ℝ) : Directions) = 0 := by
      rw [AddCircle.coe_sub, ← e, sub_eq_zero]; exact ht
    obtain ⟨n, hn⟩ := coe_eq_zero_iff.1 e'
    have h1 : (360 * n : ℝ) = 180 := by rw [← hn]; simp only [a]; ring
    have h2 : ((2 * n : ℤ) : ℝ) = (1 : ℤ) := by push_cast; linarith
    have h3 : 2 * n = 1 := by exact_mod_cast h2
    omega
  refine ⟨h ⁻¹' {(a : Directions)}ᶜ, isOpen_compl_singleton.preimage hh, ne,
    fun y => (AddCircle.equivIco 360 a (h y) : ℝ), ?_, fun y => AddCircle.coe_equivIco⟩
  refine continuous_subtypeVal.comp (continuous_iff_continuousAt.2 fun y => ?_)
  exact (AddCircle.continuousAt_equivIco 360 a y.2).comp (f := fun y : (h ⁻¹' {(a : Directions)}ᶜ : Set X) => h y.1)
    (hh.comp continuous_subtypeVal).continuousAt

/-! ### The three sheaves -/

variable (X : Type) [TopologicalSpace X]

/-- The map `ι` from the sheaf of whole turns to the sheaf of numbers: `n ↦ 360 n`. -/
def turns : Hom (constantSheaf X ℤ) (continuousSheaf X ℝ) where
  app _ := AddMonoidHom.mk' (fun n => ⟨fun x => 360 * (n.1 x : ℝ),
      continuous_const.mul
        (Int.isClosedEmbedding_coe_real.continuous.comp
          ((IsLocallyConstant.iff_continuous n.1).1 n.2))⟩)
    fun a b => Subtype.ext (funext fun x => by
      change 360 * ((a.1 x + b.1 x : ℤ) : ℝ) = 360 * (a.1 x : ℝ) + 360 * (b.1 x : ℝ)
      push_cast; ring)
  naturality _ _ := rfl

/-- The map `π` from the sheaf of numbers to the sheaf of directions. -/
def direction : Hom (continuousSheaf X ℝ) (continuousSheaf X Directions) where
  app _ := AddMonoidHom.mk' (fun g => ⟨fun x => (g.1 x : Directions),
      (AddCircle.continuous_mk' 360).comp g.2⟩) fun _ _ => rfl
  naturality _ _ := rfl

theorem turns_injective (U : Opens X) : Function.Injective ((turns X).app U) := fun a b h =>
  Subtype.ext (funext fun x => by
    have h1 : (360 * (a.1 x : ℝ)) = 360 * (b.1 x : ℝ) := congrFun (congrArg Subtype.val h) x
    have h2 : (a.1 x : ℝ) = b.1 x := by linarith
    exact_mod_cast h2)

/-- The sequence of the three sheaves is exact on the germs at each point. -/
theorem exact : Exact.ShortExact (turns X) (direction X) where
  inj := Stalks.stalk_injective _ (turns_injective X)
  mid x g := by
    constructor
    · intro hg
      obtain ⟨U, hU, f, rfl⟩ := (continuousSheaf X ℝ).exists_germ g
      rw [Hom.stalk_germ, Presheaf.germ_eq_zero_iff] at hg
      obtain ⟨W, hW, k, e⟩ := hg
      rw [← Hom.naturality] at e
      obtain ⟨n, hn, h⟩ := (kernel ((continuousSheaf X ℝ).res k f).2).1
        fun y => congrFun (congrArg Subtype.val e) y
      let n' : (constantSheaf X ℤ).sec W := ⟨n, hn⟩
      refine ⟨(constantSheaf X ℤ).germ hW n', ?_⟩
      rw [Hom.stalk_germ, ← (continuousSheaf X ℝ).germ_res k hW]
      exact congrArg _ (Subtype.ext (funext fun y => (h y).symm))
    · rintro ⟨n, rfl⟩
      obtain ⟨U, hU, n, rfl⟩ := (constantSheaf X ℤ).exists_germ n
      rw [Hom.stalk_germ, Hom.stalk_germ]
      refine (congrArg ((continuousSheaf X Directions).germ hU) ?_).trans (map_zero _)
      exact Subtype.ext (funext fun u => coe_eq_zero_iff.2 ⟨n.1 u, rfl⟩)
  surj x g := by
    obtain ⟨U, hU, h, rfl⟩ := (continuousSheaf X Directions).exists_germ g
    refine (Stalks.mem_range_stalk _ hU h).2 ?_
    obtain ⟨V, hV, hx, f, hf, e⟩ := local_numbers h.2 ⟨x, hU⟩
    have hW : ∀ y ∈ Subtype.val '' V, y ∈ U := by
      rintro _ ⟨y, -, rfl⟩
      exact y.2
    have hW' (y : X) (hy : y ∈ Subtype.val '' V) : (⟨y, hW y hy⟩ : U) ∈ V := by
      obtain ⟨y, hy, rfl⟩ := hy
      exact hy
    exact ⟨⟨Subtype.val '' V, U.2.isOpenMap_subtypeVal V hV⟩, ⟨_, hx, rfl⟩, hW,
      ⟨fun y => f ⟨⟨y.1, hW _ y.2⟩, hW' _ y.2⟩,
        hf.comp ((continuous_subtypeVal.subtype_mk _).subtype_mk _)⟩,
      Subtype.ext (funext fun y => e ⟨⟨y.1, hW _ y.2⟩, hW' _ y.2⟩)⟩

universe u

/-- The claim `m2`. -/
theorem certificate :
    -- a continuous function of numbers has the direction 0 everywhere exactly if it is `360 n` with
    -- a locally constant `n`
    (∀ (X : Type u) [TopologicalSpace X] (g : X → ℝ), Continuous g →
      ((∀ x, (g x : Directions) = 0) ↔
        ∃ n : X → ℤ, IsLocallyConstant n ∧ ∀ x, g x = 360 * n x)) ∧
    -- each continuous function of directions is near each point given by continuous numbers
    (∀ (X : Type u) [TopologicalSpace X] (h : X → Directions), Continuous h →
      ∀ x, ∃ V : Set X, IsOpen V ∧ x ∈ V ∧ ∃ g : V → ℝ, Continuous g ∧
        ∀ y : V, (g y : Directions) = h y) ∧
    -- `n ↦ 360 n` is one-to-one
    (∀ (X : Type u) (n m : X → ℤ), (∀ x, (360 * n x : ℝ) = 360 * m x) → n = m) ∧
    -- the three presheaves are sheaves, and their sequence is exact on all germs
    ∀ (X : Type) [TopologicalSpace X], (constantSheaf X ℤ).IsSheaf ∧ (continuousSheaf X ℝ).IsSheaf ∧
      (continuousSheaf X Directions).IsSheaf ∧ Exact.ShortExact (turns X) (direction X) := by
  refine ⟨fun X _ g hg => kernel hg, fun X _ h hh => local_numbers hh, fun X n m h => ?_,
    fun X _ => ⟨functions_isSheaf _, functions_isSheaf _, functions_isSheaf _, exact X⟩⟩
  funext x
  have h2 : (n x : ℝ) = m x := by linarith [h x]
  exact_mod_cast h2

end Arche.Developments.AroundTheLamp.Claim2
