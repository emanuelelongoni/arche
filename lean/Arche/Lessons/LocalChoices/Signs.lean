import Arche.Lessons.LocalChoices.SharedClasses
import Arche.Lessons.Sheaves.Partition
import Arche.Lessons.Sheaves.LineBundles
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! Certificate for `top.choices.signs.proof`: over a metric space the real line bundles are given by
locally constant signs on the overlaps. -/

noncomputable section
namespace Arche.Lessons.LocalChoices.Signs
open TopologicalSpace SharedClasses Sheaves.LineBundles Sheaves.Bundles
open Sheaves hiding val val_of_mem val_of_notMem

variable {X : Type} [TopologicalSpace X] {m : ℕ} {U : Fin m → Opens X}

/-- The constant sheaf `{±1}_X`; the group is written additively. -/
abbrev Sgn (X : Type) [TopologicalSpace X] : Presheaf X := constantSheaf X (Additive ℤˣ)

/-- The value of a sign as a real number. -/
def sval {V : Opens X} (s : (Sgn X).sec V) (x : V) : ℝ := (((s.1 x).toMul : ℤˣ) : ℤ)

/-- The inclusion of the signs in the functions without zeros. -/
def incl (X : Type) [TopologicalSpace X] : Hom (Sgn X) (Cst ℝ X) where
  app V := AddMonoidHom.mk' (fun s => ⟨fun x => .ofMul (Units.map (Int.castRingHom ℝ : ℤ →* ℝ) (s.1 x).toMul), by
      let _ : TopologicalSpace (Additive ℤˣ) := ⊥
      have _ : DiscreteTopology (Additive ℤˣ) := ⟨rfl⟩
      exact (continuous_of_discreteTopology (f := fun a : Additive ℤˣ =>
        Additive.ofMul (Units.map (Int.castRingHom ℝ : ℤ →* ℝ) a.toMul))).comp
          ((IsLocallyConstant.iff_continuous _).1 s.2)⟩)
    fun s t => Subtype.ext (funext fun x => congrArg Additive.ofMul
      (map_mul (Units.map (Int.castRingHom ℝ : ℤ →* ℝ)) (s.1 x).toMul (t.1 x).toMul))
  naturality _ _ := rfl

lemma val_incl {V : Opens X} (s : (Sgn X).sec V) (x : V) : val ((incl X).app V s) x = sval s x := rfl

lemma abs_sval {V : Opens X} (s : (Sgn X).sec V) (x : V) : |sval s x| = 1 := by
  rcases Int.units_eq_one_or (s.1 x).toMul with h | h <;> simp [sval, h]

lemma incl_injective (V : Opens X) : Function.Injective ((incl X).app V) := by
  intro s t h
  refine Subtype.ext (funext fun x => ?_)
  have : sval s x = sval t x := congrArg (fun a => val a x) h
  exact Additive.toMul.injective (Units.ext (Int.cast_injective (α := ℝ) this))

/-- The sign `c / |c|` of a function without zeros, as a homomorphism to `{±1}_X`. -/
lemma exists_sign {V : Opens X} (c : (Cst ℝ X).sec V) :
    ∃ s : (Sgn X).sec V, ∀ x, sval s x = val c x / |val c x| := by
  classical
  let s : V → Additive ℤˣ := fun x => .ofMul (if 0 < val c x then 1 else -1)
  have hs (x : V) : (((s x).toMul : ℤˣ) : ℤ) = val c x / |val c x| := by
    rcases (val_ne c x).lt_or_gt with h | h
    · simp only [s, toMul_ofMul, ite_eq_right h.not_gt]
      rw [abs_of_neg h, div_neg, div_self h.ne]; simp
    · simp only [s, toMul_ofMul, ite_eq_left h]
      rw [abs_of_pos h, div_self h.ne']; simp
  -- it is continuous with the values `1` and `-1`, so it is locally constant
  have cs : Continuous fun x => val c x / |val c x| :=
    (val_continuous c).div (val_continuous c).abs fun x => abs_ne_zero.2 (val_ne c x)
  have ls : IsLocallyConstant fun x => (((s x).toMul : ℤˣ) : ℤ) :=
    (IsLocallyConstant.iff_continuous _).2
      (Int.isClosedEmbedding_coe_real.isEmbedding.continuous_iff.2 ((continuous_congr hs).2 cs))
  exact ⟨⟨s, ls.desc s (fun a : Additive ℤˣ => ((a.toMul : ℤˣ) : ℤ))
    (Units.val_injective.comp Additive.toMul.injective)⟩, hs⟩

lemma sval_ext {V : Opens X} {s t : (Sgn X).sec V} (h : ∀ x, sval s x = sval t x) : s = t :=
  incl_injective V (val_ext h)

lemma sval_add {V : Opens X} (s t : (Sgn X).sec V) (x : V) : sval (s + t) x = sval s x * sval t x :=
  val_add ((incl X).app V s) ((incl X).app V t) x |>.symm ▸ congrArg (fun a => val a x)
    (map_add ((incl X).app V) s t)

/-- The cocycle rule for functions without zeros. -/
lemma cocycle_val (c : Z1 (Cst ℝ X) U) (i j k x) (hi : x ∈ U i) (hj : x ∈ U j) (hk : x ∈ U k) :
    val (c.1 i j) ⟨x, hi, hj⟩ * val (c.1 j k) ⟨x, hj, hk⟩ = val (c.1 i k) ⟨x, hi, hk⟩ :=
  congrArg (fun a : (Cst ℝ X).sec (U i ⊓ U j ⊓ U k) => val a ⟨x, ⟨hi, hj⟩, hk⟩) (c.2 i j k)

/-- The signs of a cocycle are a cocycle. -/
lemma sign_cocycle (c : Z1 (Cst ℝ X) U) : ∃ ε : Z1 (Sgn X) U, ∀ i j x,
    sval (ε.1 i j) x = val (c.1 i j) x / |val (c.1 i j) x| := by
  choose ε hε using fun i j => exists_sign (c.1 i j)
  refine ⟨⟨ε, fun i j k => sval_ext fun x => ?_⟩, hε⟩
  obtain ⟨x, ⟨hi, hj⟩, hk⟩ := x
  rw [sval_add]
  change sval (ε i j) ⟨x, hi, hj⟩ * sval (ε j k) ⟨x, hj, hk⟩ = sval (ε i k) ⟨x, hi, hk⟩
  rw [hε, hε, hε, ← cocycle_val c i j k x hi hj hk, abs_mul, mul_div_mul_comm]

/-- The functions `ln |c_ij|` are a cocycle of continuous real functions. -/
def logCocycle (c : Z1 (Cst ℝ X) U) : Z1 (continuousSheaf X ℝ) U :=
  ⟨fun i j => ⟨fun x => Real.log |val (c.1 i j) x|,
    (val_continuous _).abs.log fun x => abs_ne_zero.2 (val_ne _ x)⟩, fun i j k => by
    refine Subtype.ext (funext fun x => ?_)
    obtain ⟨x, ⟨hi, hj⟩, hk⟩ := x
    change Real.log |val (c.1 i j) ⟨x, hi, hj⟩| + Real.log |val (c.1 j k) ⟨x, hj, hk⟩| =
      Real.log |val (c.1 i k) ⟨x, hi, hk⟩|
    rw [← cocycle_val c i j k x hi hj hk, abs_mul,
      Real.log_mul (abs_ne_zero.2 (val_ne _ _)) (abs_ne_zero.2 (val_ne _ _))]⟩

/-- Step 1: every cocycle with values in `𝒞*` has the class of a cocycle of signs. -/
lemma step1 {X : Type} [MetricSpace X] {U : Fin m → Opens X} (hU : ⨆ i, U i = ⊤)
    (c : Z1 (Cst ℝ X) U) :
    ∃ ε : Z1 (Sgn X) U, cls (Cst ℝ X) U (mapZ (incl X) U ε) = cls (Cst ℝ X) U c := by
  obtain ⟨ε, hε⟩ := sign_cocycle c
  obtain ⟨g, hg⟩ := (cls_eq_zero_iff (logCocycle c)).1
    (Partition.certify (𝕜 := ℝ) hU 1 le_rfl _)
  refine ⟨ε, Eq.symm ((cls_eq_iff c _).2 ⟨fun i => unitSec (fun x => Real.exp ((g i).1 x))
    (Real.continuous_exp.comp (g i).2) fun x => Real.exp_ne_zero _, fun i j => ?_⟩)⟩
  rw [sub_eq_sub_iff_add_eq_add]
  refine val_ext fun ⟨x, hx⟩ => ?_
  rw [val_add, val_add, val_res, val_res]
  change val (c.1 i j) ⟨x, hx⟩ * Real.exp ((g i).1 ⟨x, hx.1⟩) =
    Real.exp ((g j).1 ⟨x, hx.2⟩) * sval (ε.1 i j) ⟨x, hx⟩
  have h : Real.log |val (c.1 i j) ⟨x, hx⟩| = (g j).1 ⟨x, hx.2⟩ - (g i).1 ⟨x, hx.1⟩ :=
    congrFun (congrArg Subtype.val (hg i j)) ⟨x, hx⟩
  have pos := abs_pos.2 (val_ne (c.1 i j) ⟨x, hx⟩)
  have h' : Real.exp ((g j).1 ⟨x, hx.2⟩) =
      |val (c.1 i j) ⟨x, hx⟩| * Real.exp ((g i).1 ⟨x, hx.1⟩) := by
    rw [← Real.exp_log pos, ← Real.exp_add, h, sub_add_cancel]
  rw [h', hε]
  field_simp

/-- Step 2: if a cocycle of signs is `b_j / b_i` with functions without zeros, it is `β_j / β_i` with
the signs `β_i` of the `b_i`. -/
lemma step2 (ε : Z1 (Sgn X) U) (h : cls (Cst ℝ X) U (mapZ (incl X) U ε) = 0) :
    cls (Sgn X) U ε = 0 := by
  obtain ⟨b, hb⟩ := (cls_eq_zero_iff _).1 h
  choose β hβ using fun i => exists_sign (b i)
  refine (cls_eq_zero_iff ε).2 ⟨β, fun i j => ?_⟩
  rw [eq_sub_iff_add_eq]
  refine sval_ext fun ⟨x, hx⟩ => ?_
  rw [sval_add]
  change sval (ε.1 i j) ⟨x, hx⟩ * sval (β i) ⟨x, hx.1⟩ = sval (β j) ⟨x, hx.2⟩
  have e : sval (ε.1 i j) ⟨x, hx⟩ * val (b i) ⟨x, hx.1⟩ = val (b j) ⟨x, hx.2⟩ :=
    congrArg (fun a => val a ⟨x, hx⟩) (eq_sub_iff_add_eq.1 (hb i j))
  have a : |val (b i) ⟨x, hx.1⟩| = |val (b j) ⟨x, hx.2⟩| := by
    rw [← e, abs_mul, abs_sval, one_mul]
  rw [hβ, hβ, ← a, ← e, mul_div_assoc]

/-- `top.choices.signs.proof`. For a metric space and a finite open cover the inclusion of the signs
induces an isomorphism `Ȟ¹(U, {±1}_X) ≅ Ȟ¹(U, 𝒞*)`. The isomorphism classes of real line bundles
with frames over all `U_i` correspond to the elements of `Ȟ¹(U, {±1}_X)`: a bundle goes to the class
of `ε` if it has frames with `e_j = ε_ij e_i`, and every bundle has such frames; the trivial bundle
goes to `0`. If the group has only one element, every such line bundle is trivial. -/
theorem signs (X : Type) [MetricSpace X] (m : ℕ) (U : Fin m → Opens X) (hU : ⨆ i, U i = ⊤) :
    (∃ e : H (Sgn X) U 1 ≃+ H (Cst ℝ X) U 1,
      ∀ ε : Z1 (Sgn X) U, e (cls _ U ε) = cls _ U (mapZ (incl X) U ε)) ∧
    (∃ Ψ : Quotient (isoSetoid ℝ U) ≃ H (Sgn X) U 1,
      (∀ (E : Framed ℝ U) (f : ∀ i, Frame E.1.toFamily (U i)) (ε : Z1 (Sgn X) U),
        Describes f (mapZ (incl X) U ε) → Ψ (Quotient.mk _ E) = cls _ U ε) ∧
      (∀ E : Framed ℝ U, ∃ (f : ∀ i, Frame E.1.toFamily (U i)) (ε : Z1 (Sgn X) U),
        Describes f (mapZ (incl X) U ε)) ∧
      ∃ h, Ψ (Quotient.mk _ ⟨trivialBundle ℝ X, h⟩) = 0) ∧
    (Subsingleton (H (Sgn X) U 1) → ∀ E : LineBundle ℝ X,
      (∀ i, Nonempty (Frame E.toFamily (U i))) → Nonempty (Iso E (trivialBundle ℝ X))) := by
  let φ : Z1 (Sgn X) U →+ H (Cst ℝ X) U 1 := (cls _ U).comp (mapZ (incl X) U)
  have surj : Function.Surjective φ := fun x => by
    obtain ⟨c, rfl⟩ := cls_surjective _ U x
    exact step1 hU c
  have ker (ε) : cls _ U ε = 0 ↔ φ ε = 0 := by
    refine ⟨fun h => ?_, step2 ε⟩
    obtain ⟨β, hβ⟩ := (cls_eq_zero_iff ε).1 h
    refine (cls_eq_zero_iff _).2 ⟨fun i => (incl X).app _ (β i), fun i j => ?_⟩
    rw [mapZ_apply, hβ, map_sub, (incl X).naturality, (incl X).naturality]
  let e := equivOf φ surj ker
  have he (ε) : e (cls _ U ε) = cls _ U (mapZ (incl X) U ε) := equivOf_cls φ surj ker ε
  obtain ⟨Φ, h₁, h, h₂⟩ := LineBundles.line_bundles.1 ℝ X m U hU
  have triv : (Φ.trans e.symm.toEquiv) (Quotient.mk _ ⟨trivialBundle ℝ X, h⟩) = 0 :=
    (congrArg e.symm h₂).trans (map_zero _)
  refine ⟨⟨e, he⟩, ⟨Φ.trans e.symm.toEquiv, fun E f ε hf => ?_, fun E => ?_, h, triv⟩,
    fun one E hE => ?_⟩
  · exact (congrArg e.symm (h₁ E f _ hf)).trans (e.symm_apply_eq.2 (he ε).symm)
  · obtain ⟨c, hc⟩ := exists_describes fun i => (E.2 i).some
    obtain ⟨ε, hε⟩ := step1 hU c
    obtain ⟨f, hf⟩ := change_frames hc hε
    exact ⟨f, ε, hf⟩
  · exact Quotient.exact (s := isoSetoid ℝ U) ((Φ.trans e.symm.toEquiv).injective
      (one.elim _ _) : (Quotient.mk _ ⟨E, hE⟩ : Quotient (isoSetoid ℝ U)) = Quotient.mk _ ⟨_, h⟩)

end Arche.Lessons.LocalChoices.Signs
